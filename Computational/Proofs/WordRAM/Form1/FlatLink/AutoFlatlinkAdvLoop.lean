/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep -- proof-setup: allow-public-import reg_ne_of_val and register value lemmas appear in public helper signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import FlatHybMPrimEnv, flatCtrl, flatSlot, fAAdv, embFlatR1, embFlatR2, fc*, ramRunHaltsFlat appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets -- proof-setup: allow-public-import flatAdvQBridgeCode, flatAdvQRetCode, flatR1GameQCode, flatR1GameRetCode appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import GlobalStateInv, BankGeom, IsSavedAbove, IsSavedMemAbove, bankSz, rChain, hubBuf1Addr, hubBuf2Addr appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLink -- proof-setup: allow-public-import HubCtx, IsHubSavedReg, writeWords_packBits_lt appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStep -- proof-setup: allow-public-import CoupPureQB, upGQSlot appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import RAMDataFits, CapMode, ModeSpec, queryDispatchLen, capReg, sysReg, linkRegs appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import ProgAt, ramExec, liftPred appear in public signatures
public import Computational.Proofs.WordRAM.Link.TransducerCompose -- proof-setup: allow-public-import idxTableCode, regHubCaller appear in public signatures
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import compileAdvUnit, advDispBasePC, advDispFuel, advQuerySitesAux appear in public signatures
import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight

/-!
# Shared Adversary-Loop, Bank-Execution & Primitive-Dispatch Library (`AutoFlatlinkAdvLoop`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Consolidates `RAMKindBudgetAt`, `ramStepWithin` spec-change/`RAMDataFits` helpers, register
disjointness/`GlobalStateInv`/bank-write lemmas, micro-gadget executors, `R₁` primitive/game-return
steps, and the shared adversary query bridge/return and loop combinator.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA mprimAnsBudget)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMCond RAMData RAMInstr
  RAMMacros RAMProgram RAMSnapshot RAMStep ShortAnsAt evalRAMPhase packBits ramCanonQueriesWhere
  ramInstrPreCost ramLoad ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin
  restrictAnsAt specAnsAt supportAnsAt unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec liftPred
  ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits capReg
  capReg_ne_fA capReg_ne_fR capReg_ne_sys exec_bin exec_branch_eq_false exec_branch_eq_true
  exec_const exec_copy exec_jump exec_load fA fR fR_injective fR_ne_fA linkRegs packBits_length
  queryDispatchLen ramDataFits_ramStep regALen regAOut regAPtr regBank regCur regOne regOutLen
  regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero sysReg
  sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr unpackWords_getElem unpackWords_length
  wordsFor_mono wordsFor_succ writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg isHubSavedReg_regRetIdx
  writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.TransducerCompose (idxTableCode idxTableCode_exec
  regHubCaller)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispBasePC advDispFuel advDispLeaves
  advQuerySitesAux adv_step_classify_at compileAdvBodyAux_length compileAdvUnit
  compileHaltStubs_length compileQueryStubsAux_length le_two_pow_advDispFuel
  ramCanonQueriesAt_at_query unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv IsSavedAbove
  IsSavedMemAbove bankSz hrChain hubBuf1Addr hubBuf2Addr isSavedAbove_ne_fA rChain slotBase)
open Computational.Proofs.WordRAM.Link.BankedChainStep (CoupPureQB upGQSlot)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (fAShift_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (capReg_val fA_val fR_val
  reg_ne_of_val reg_not_mem_of_val sysReg_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (FlatHybMPrimEnv
  embFlatR1 embFlatR1_ne_fAAdv embFlatR1_ne_flatCtrl embFlatR1_ne_sys embFlatR2 embFlatR2_ne_fAAdv
  embFlatR2_ne_flatCtrl embFlatR2_ne_sys fAAdv fAAdv_injective fcAdvSaveOut fcAdvSaveQLen
  fcAdvSaveRet fcBank1 fcBank2 fcBit1 fcBit2 fcFuel1A fcFuel1P fcFuel2P fcHybOwner fcHybSaveOut
  fcPaused fcR1SaveOut fcR1SavePh fcR1SaveQLen fcR1SaveRet fcR2SaveOut fcR2SavePh fcR2SaveQLen
  fcR2SaveRet flatCtrl flatCtrl_ne_fAAdv flatCtrl_ne_flatCtrl flatCtrl_ne_sys flatHybCallCode
  flatRShift flatSlot flatSlot_ge_three_bank isHubSavedReg_flatCtrl ramRunHaltsFlat
  ramRunHaltsFlat_mono)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatAdvQBridgeCode
  flatAdvQBridgeCode_exec_pos_at flatAdvQRetCode flatAdvQRetCode_exec_at flatR1GameQCode
  flatR1GameQCode_exec_mprim flatR1GameRetCode flatR1GameRetCode_exec)

local notation "FG" => Fin (linkRegs rChain (flatRShift + _))
local notation "FCfg" => RAMCfg (linkRegs rChain (flatRShift + _))
local notation "FProg" => RAMProgram (linkRegs rChain (flatRShift + _))

/-! ## §1. Per-Kind Budget (`RAMKindBudgetAt`) & `ramStepWithin` Helpers -/

/-- Inductive per-kind query budget along `ramRunWithin`. -/
@[expose] def RAMKindBudgetAt {ιG : Type} (G : OracleSpec ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A K : ℕ} (w : ℕ) (p_A : RAMProgram r_A) (T_A : ℕ) (ansG : G.Domain → ℕ)
    (kindOf : G.Domain → Fin K) :
    ℕ → (Fin K → ℕ) → RAMCfg r_A → Prop
  | 0, _, _ => True
  | fuel + 1, rem, c =>
      match p_A[c.pc]? with
      | some (.query ptr len outR outLen) =>
          if c.time + 1 + wordsFor w (c.data.regs len) ≤ T_A then
            if Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) then
              match BitCodec.decode (α := G.Domain)
                  (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
              | some (gq, _) =>
                  0 < rem (kindOf gq) ∧
                  ∀ ans : G.Range gq, ShortAnsAt G ansG gq ans →
                    let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
                    let ws := packBits w bits
                    let c' : RAMCfg r_A :=
                      { pc := c.pc + 1
                        data := ⟨Function.update c.data.regs outLen bits.length,
                                 writeWords c.data.mem (c.data.regs outR) ws⟩
                        time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
                        queries := c.queries + 1
                        touched := c.touched ∪
                          Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                          Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
                    Fits w bits.length → Fits w (c.data.regs outR + ws.length) → c'.time ≤ T_A →
                    RAMKindBudgetAt G w p_A T_A ansG kindOf fuel
                      (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) c'
              | none => True
            else True
          else True
      | _ =>
          ∀ c', RAMStep.next c' ∈ support (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c) →
            RAMKindBudgetAt G w p_A T_A ansG kindOf fuel rem c'

section StepSpecChange

variable {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
  [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
  [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]

private theorem pure_ne_queryBind_fl {ι : Type} {S : OracleSpec ι} {α : Type}
    (a : α) (q : S.Domain) (k : S.Range q → OracleComp S α) :
    (pure a : OracleComp S α) ≠ (liftM (OracleSpec.query (spec := S) q) >>= k) := by
  intro h
  have h0 : OracleComp.IsQueryBoundP (pure a : OracleComp S α) (fun _ => True) 0 := by simp
  rw [h, isQueryBoundP_query_bind_iff] at h0
  rcases h0.1 with hF | hGt
  · exact hF trivial
  · omega

private theorem not_query_of_ramStepWithin_pure_fl {r w T : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (hSW : ramStepWithin (spec := S₁) w RAMMacros.none T p c = pure (.next c')) :
    ∀ ptr len o ol, p[c.pc]? ≠ some (.query ptr len o ol) := by
  intro ptr len o ol hpQ
  unfold ramStepWithin ramStep at hSW
  rw [hpQ] at hSW
  dsimp only [ramInstrPreCost] at hSW
  by_cases hPre : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T
  · simp only [hPre, ↓reduceIte] at hSW
    by_cases hFit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
    · simp only [hFit, ↓reduceIte] at hSW
      cases hD : BitCodec.decode (α := S₁.Domain)
          (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
      | none => simp [hD] at hSW
      | some qr =>
          simp only [hD, bind_assoc] at hSW
          exact absurd hSW.symm (pure_ne_queryBind_fl _ _ _)
    · simp [hFit] at hSW
  · simp [hPre] at hSW

private theorem ramStepWithin_nonquery_nonrand_pure {r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    {instr : RAMInstr r} (hp : p[c.pc]? = some instr)
    (hNQ : ∀ ptr len o ol, instr ≠ .query ptr len o ol) (hNR : ∀ d s, instr ≠ .rand d s) :
    ∃ st : RAMStep r,
      ramStepWithin (spec := S₁) w RAMMacros.none T p c = pure st ∧
      ramStepWithin (spec := S₂) w RAMMacros.none T p c = pure st := by
  have hStep : ∃ st₀ : RAMStep r,
      ramStep (spec := S₁) w RAMMacros.none p c = pure st₀ ∧
      ramStep (spec := S₂) w RAMMacros.none p c = pure st₀ := by
    unfold ramStep
    rw [hp]
    cases instr with
    | query ptr len o ol => exact absurd rfl (hNQ ptr len o ol)
    | rand d s => exact absurd rfl (hNR d s)
    | const _ _ | bin _ _ _ _ | halt _ _ => dsimp only; split_ifs <;> exact ⟨_, rfl, rfl⟩
    | «macro» _ _ _ _ _ => dsimp only; split_ifs <;> simp [RAMMacros.none]
    | copy _ _ | load _ _ | store _ _ | jump _ => exact ⟨_, rfl, rfl⟩
    | branch cnd _ => cases cnd <;> (dsimp only; split_ifs <;> exact ⟨_, rfl, rfl⟩)
  obtain ⟨st₀, h1, h2⟩ := hStep
  unfold ramStepWithin
  rw [hp]
  dsimp only
  split_ifs with hP
  · simp only [h1, h2, pure_bind]
    cases st₀ with
    | fault => exact ⟨.fault, rfl, rfl⟩
    | next c' | halt _ c' => by_cases hT : c'.time ≤ T <;> simp [hT]
  · exact ⟨.fault, rfl, rfl⟩

private theorem ramStepWithin_nonquery_pure_change {r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    {st : RAMStep r} (hNoQ : ∀ ptr len o ol, p[c.pc]? ≠ some (.query ptr len o ol))
    (h : ramStepWithin (spec := S₁) w RAMMacros.none T p c = pure st) :
    ramStepWithin (spec := S₂) w RAMMacros.none T p c = pure st := by
  cases hp : p[c.pc]? with
  | none =>
      unfold ramStepWithin at h ⊢
      simp only [hp] at h ⊢
      exact congrArg pure (by injection h)
  | some instr =>
      cases instr with
      | query ptr len o ol => exact absurd hp (hNoQ ptr len o ol)
      | rand _ _ =>
          unfold ramStepWithin ramStep at h ⊢
          rw [hp] at h ⊢
          dsimp only [ramInstrPreCost] at h ⊢
          by_cases hPre : c.time + 1 ≤ T
          · simp only [hPre, ↓reduceIte, bind_assoc] at h
            exact absurd h.symm (pure_ne_queryBind_fl _ _ _)
          · simp only [hPre, ↓reduceIte] at h ⊢
            exact congrArg pure (by injection h)
      | _ =>
          obtain ⟨st', h1, h2⟩ := ramStepWithin_nonquery_nonrand_pure (S₁ := S₁) (S₂ := S₂) hp
            (fun _ _ _ _ heq => by cases heq) (fun _ _ heq => by cases heq)
          rw [h1] at h
          injection h with hEq
          rw [h2, hEq]

theorem ramStepWithin_det_spec_change_fl {r w T : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (hNoQ : ∀ ptr len o ol, p[c.pc]? ≠ some (.query ptr len o ol))
    (h : ramStepWithin (spec := S₁) w RAMMacros.none T p c = pure (.next c')) :
    ramStepWithin (spec := S₂) w RAMMacros.none T p c = pure (.next c') :=
  ramStepWithin_nonquery_pure_change hNoQ h

theorem ramStepWithin_halt_spec_change_fl {r w T : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    {out : List Bool} {ptr len : Fin r} (hp : p[c.pc]? = some (.halt ptr len))
    (h : ramStepWithin (spec := S₁) w RAMMacros.none T p c = pure (.halt out c')) :
    ramStepWithin (spec := S₂) w RAMMacros.none T p c = pure (.halt out c') :=
  ramStepWithin_nonquery_pure_change (fun _ _ _ _ hq => by rw [hp] at hq; cases hq) h

theorem ramStepWithin_rand_spec_change_fl {r w T bnd : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    {c_next : Fin (bnd + 1) → RAMCfg r}
    (hNoQ : ∀ ptr len o ol, p[c.pc]? ≠ some (.query ptr len o ol))
    (h : ramStepWithin (spec := S₁) w RAMMacros.none T p c =
      ((OracleSpec.query (spec := unifSpec + S₁) (.inl bnd) :
          OracleComp (unifSpec + S₁) (Fin (bnd + 1))) >>= fun v => pure (.next (c_next v)))) :
    ramStepWithin (spec := S₂) w RAMMacros.none T p c =
      ((OracleSpec.query (spec := unifSpec + S₂) (.inl bnd) :
          OracleComp (unifSpec + S₂) (Fin (bnd + 1))) >>= fun v => pure (.next (c_next v))) := by
  cases hp : p[c.pc]? with
  | none =>
      unfold ramStepWithin at h
      simp only [hp] at h
      exact absurd h (pure_ne_queryBind_fl _ _ _)
  | some instr =>
      cases instr with
      | query ptr len o ol => exact absurd hp (hNoQ ptr len o ol)
      | rand d s =>
          unfold ramStepWithin ramStep at h ⊢
          rw [hp] at h ⊢
          dsimp only [ramInstrPreCost] at h ⊢
          by_cases hPre : c.time + 1 ≤ T
          · simp only [hPre, ↓reduceIte, bind_assoc] at h ⊢
            change OracleComp.queryBind (spec := unifSpec + S₁) (Sum.inl (c.data.regs s))
              (fun v => (pure (if Fits w v.val then
                  RAMStep.next { pc := c.pc + 1, data := c.data.set d v.val, time := c.time + 1,
                                 queries := c.queries, touched := c.touched }
                else RAMStep.fault) : OracleComp (unifSpec + S₁) (RAMStep r)) >>= fun
                | RAMStep.next c' => if c'.time ≤ T then pure (RAMStep.next c') else pure RAMStep.fault
                | RAMStep.halt out c' => if c'.time ≤ T then pure (RAMStep.halt out c') else pure RAMStep.fault
                | RAMStep.fault => pure RAMStep.fault) =
              OracleComp.queryBind (spec := unifSpec + S₁) (Sum.inl bnd)
                (fun v => pure (RAMStep.next (c_next v))) at h
            injection h with hQ hCont
            cases hQ
            refine bind_congr fun v => ?_
            have hv := congrFun (eq_of_heq hCont) v
            simp only [pure_bind] at hv ⊢
            by_cases hFit : Fits w v.val
            · simp only [hFit, hPre, ↓reduceIte] at hv ⊢
              injection hv with hSt
              rw [hSt]
            · simp only [hFit, ↓reduceIte] at hv
              injection hv with hSt
              cases hSt
          · simp only [hPre, ↓reduceIte] at h
            exact absurd h (pure_ne_queryBind_fl _ _ _)
      | _ =>
          obtain ⟨_, h1, _⟩ := ramStepWithin_nonquery_nonrand_pure (S₁ := S₁) (S₂ := S₂) hp
            (fun _ _ _ _ heq => by cases heq) (fun _ _ heq => by cases heq)
          rw [h1] at h
          exact absurd h (pure_ne_queryBind_fl _ _ _)

private theorem ramDataFits_of_stepWithin_mem {r w maxTime : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    {st : RAMStep r} (hFits : RAMDataFits w c.data)
    (hMem : st ∈ support (ramStepWithin (spec := S₁) w RAMMacros.none maxTime p c)) :
    (∀ c', st = .next c' → RAMDataFits w c'.data) ∧
    (∀ out c', st = .halt out c' → RAMDataFits w c'.data) := by
  have hFault : (∀ c', (RAMStep.fault : RAMStep r) = .next c' → RAMDataFits w c'.data) ∧
      (∀ out c', (RAMStep.fault : RAMStep r) = .halt out c' → RAMDataFits w c'.data) :=
    ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  unfold ramStepWithin at hMem
  cases hp : p[c.pc]? with
  | none => simp only [hp, support_pure, Set.mem_singleton_iff] at hMem; subst hMem; exact hFault
  | some instr =>
      rw [hp] at hMem; dsimp only at hMem
      split_ifs at hMem with hPre
      · obtain ⟨st₀, hst₀, hPost⟩ := (mem_support_bind_iff _ _ _).1 hMem
        have hDF := ramDataFits_ramStep hFits hst₀
        cases st₀ with
        | fault => simp only [support_pure, Set.mem_singleton_iff] at hPost; subst hPost; exact hFault
        | next c₁ =>
            dsimp only at hPost
            split_ifs at hPost <;> simp only [support_pure, Set.mem_singleton_iff] at hPost <;> subst hPost
            · exact ⟨fun _ h => by cases h; exact hDF.1 _ rfl, fun _ _ h => by cases h⟩
            · exact hFault
        | halt o₁ c₁ =>
            dsimp only at hPost
            split_ifs at hPost <;> simp only [support_pure, Set.mem_singleton_iff] at hPost <;> subst hPost
            · exact ⟨fun _ h => (by cases h), fun _ _ h => by cases h; exact hDF.2 _ _ rfl⟩
            · exact hFault
      · simp only [support_pure, Set.mem_singleton_iff] at hMem; subst hMem; exact hFault

theorem ramDataFits_of_stepWithin_next_fl {r w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (hFits : RAMDataFits w c.data)
    (hMem : RAMStep.next c' ∈ support (ramStepWithin (spec := S₁) w RAMMacros.none maxTime p c)) :
    RAMDataFits w c'.data :=
  (ramDataFits_of_stepWithin_mem hFits hMem).1 c' rfl

theorem ramDataFits_of_stepWithin_halt_fl {r w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    {out : List Bool} (hFits : RAMDataFits w c.data)
    (hMem : RAMStep.halt out c' ∈ support (ramStepWithin (spec := S₁) w RAMMacros.none maxTime p c)) :
    RAMDataFits w c'.data :=
  (ramDataFits_of_stepWithin_mem hFits hMem).2 out c' rfl

private theorem mem_eq_of_rand_stepWithin_fl {r w T : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    {d s : Fin r} (hpR : p[c.pc]? = some (.rand d s))
    (hM : RAMStep.next c' ∈ support (ramStepWithin (spec := S₁) w RAMMacros.none T p c)) :
    c'.data.mem = c.data.mem := by
  unfold ramStepWithin ramStep at hM
  rw [hpR] at hM; dsimp only [ramInstrPreCost] at hM
  by_cases hP : c.time + 1 ≤ T
  · simp only [hP, ↓reduceIte, bind_assoc] at hM
    obtain ⟨u, _, hu⟩ := (mem_support_bind_iff _ _ _).1 hM
    simp only [pure_bind] at hu
    split_ifs at hu with hF
    · simp only [hP, ↓reduceIte, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hu
      rw [hu]; rfl
    · simp only [support_pure, Set.mem_singleton_iff] at hu; cases hu
  · simp only [hP, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hM; cases hM

end StepSpecChange

/-! ## §2. Register Value, Disjointness & `GlobalStateInv` / Bank Helpers -/

theorem embFlatR1_val {r₁ r_A : ℕ} (hr₁ : r₁ ≤ 256) (i : Fin r₁) :
    (embFlatR1 (r_A := r_A) hr₁ i).val = 22 + rChain + i.val := by
  simp [embFlatR1, fA_val]

theorem embFlatR2_val {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256) (i : Fin r₂) :
    (embFlatR2 (r_A := r_A) hr₂ i).val = 22 + rChain + 256 + i.val := by
  simp [embFlatR2, fA_val]; omega

theorem flatCtrl_val {r_A : ℕ} (k : ℕ) (hk : k < 32) :
    (flatCtrl (r_A := r_A) k hk).val = 22 + rChain + 512 + k := by
  simp [flatCtrl, fA_val]; omega

theorem fAAdv_val {r_A : ℕ} (k : Fin r_A) :
    (fAAdv k).val = 22 + rChain + flatRShift + k.val := by
  simp [fAAdv, fAShift_val]

theorem regHubCaller_val {r_A : ℕ} :
    (regHubCaller (r_R := rChain) (r_A := flatRShift + r_A) hrChain).val = 22 := by
  simp [regHubCaller, fR_val]

theorem fAAdv_ne_sysReg {r_A : ℕ} (j : Fin r_A) (k : ℕ) (hk : k < 22) :
    fAAdv j ≠ sysReg k hk :=
  (sysReg_ne_fA k hk _).symm

theorem fAAdv_ne_capReg {r_A : ℕ} (j : Fin r_A) (cls : Fin 4) :
    fAAdv j ≠ capReg cls :=
  (capReg_ne_fA cls _).symm

local macro "fsp_val_tactic" : tactic =>
  `(tactic| (
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      regZero, regOne, regW, regBank, regStage, regAPtr, regALen, regAOut, regRetIdx,
      regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      fcHybSaveOut, fcHybOwner, fcPaused, fcBit2, fcBit1, fcBank1, fcBank2,
      fcFuel1A, fcFuel1P, fcFuel2P, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen,
      fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR1SavePh,
      fcR2SaveOut, fcR2SaveRet, fcR2SaveQLen, fcR2SavePh,
      embFlatR1_val, embFlatR2_val, flatCtrl_val, fAAdv_val, regHubCaller_val,
      sysReg_val, capReg_val, fA_val, fR_val, rChain, flatRShift, Fin.val_mk]
    first | decide | ((repeat' apply And.intro) <;> omega)))

theorem fsp_isSavedAbove0_ne_fA_or_sys {r_A : ℕ} {rg : Fin (linkRegs rChain (flatRShift + r_A))}
    (h : IsSavedAbove 0 0 rg) :
    (∀ k : Fin (flatRShift + r_A), rg ≠ fA k) ∧
    (rg ≠ regAPtr ∧ rg ≠ regALen ∧ rg ≠ regAOut ∧ rg ≠ regRetIdx ∧
     rg ≠ regOutPtr ∧ rg ≠ regOutLen ∧ rg ≠ regSrcB ∧ rg ≠ regTmp1 ∧ rg ≠ regTmp2 ∧
     rg ≠ regTmp3 ∧ rg ≠ regHubCaller hrChain) := by
  refine ⟨fun k => isSavedAbove_ne_fA h k, ?_⟩
  rcases h with rfl | rfl | rfl | ⟨cls, _, rfl⟩ | ⟨i, hi, rfl⟩
  · simp [sysReg_ne, regHubCaller, sysReg_ne_fR]
  · simp [sysReg_ne, regHubCaller, sysReg_ne_fR]
  · simp [sysReg_ne, regHubCaller, sysReg_ne_fR]
  · simp [capReg_ne_sys, capReg_ne_fR, regHubCaller]
  · refine ⟨(sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
      (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
      (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
      (sysReg_ne_fR _ _ _).symm, fun hEq => ?_⟩
    have := congrArg Fin.val (fR_injective hEq)
    dsimp [regHubCaller] at this
    rcases hi with ⟨h1, _⟩ | h1 <;> omega

theorem fsp_isSavedMemAbove0_not_lt4 {w slotWords a : ℕ}
    (h : IsSavedMemAbove w slotWords 0 a) : 4 * bankSz w ≤ a := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> (try unfold slotBase at h1) <;> omega

theorem fsp_isSavedMemAbove0_not_upGQ0 {w slotWords a : ℕ}
    (h : IsSavedMemAbove w slotWords 0 a) :
    a < upGQSlot w slotWords 0 ∨ upGQSlot w slotWords 0 + slotWords ≤ a := by
  rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
  · left; unfold upGQSlot slotBase; omega
  · left; unfold upGQSlot slotBase; unfold slotBase at h2; omega
  · right; unfold upGQSlot slotBase; unfold slotBase at h1; omega

theorem fsp_notMem5_sys {r_A k : ℕ} (hk : k < 22)
    (h10 : k ≠ 10) (h11 : k ≠ 11) (h12 : k ≠ 12) (h13 : k ≠ 13) (h16 : k ≠ 16) :
    (sysReg k hk : Fin (linkRegs rChain (flatRShift + r_A))) ∉
      ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) :=
  reg_not_mem_of_val (by fsp_val_tactic)

theorem fsp_notMem5_cap {r_A : ℕ} (cls : Fin 4) :
    (capReg cls : Fin (linkRegs rChain (flatRShift + r_A))) ∉
      ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) :=
  reg_not_mem_of_val (by fsp_val_tactic)

theorem fsp_notMem5_fA {r_A : ℕ} (j : Fin (flatRShift + r_A)) :
    (fA (r_R := rChain) j) ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) :=
  reg_not_mem_of_val (by fsp_val_tactic)

theorem fsp_notMem5_abv {r_A : ℕ} {rg : Fin (linkRegs rChain (flatRShift + r_A))}
    (hA : IsSavedAbove 0 0 rg) :
    rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) := by
  obtain ⟨_, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hA
  simp [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.2.2.2.1]

theorem fsp_mkGInv_frame {r_A w : ℕ} {W : List (Fin (linkRegs rChain (flatRShift + r_A)))}
    {c c' : RAMCfg (linkRegs rChain (flatRShift + r_A))} (hG : GlobalStateInv w c)
    (hFr : ∀ rg, rg ∉ W → c'.data.regs rg = c.data.regs rg)
    (hZ : regZero ∉ W) (hO : regOne ∉ W) (hW : regW ∉ W)
    (hCap : ∀ cls : Fin 4, capReg cls ∉ W)
    (hMem : ∀ a, c'.data.mem a < 2 ^ w) (hTc : ∀ a ∈ c'.touched, a < 15 * bankSz w) :
    GlobalStateInv w c' :=
  ⟨(hFr regZero hZ).trans hG.hZero, (hFr regOne hO).trans hG.hOne, (hFr regW hW).trans hG.hW,
   hMem, hTc, fun cls => by rw [hFr (capReg cls) (hCap cls)]; exact hG.hCapsFit cls⟩

theorem fsp_mkGInv_bank {r_A w bankBase : ℕ} {c : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    {mem₀ : ℕ → ℕ} (hZ : c.data.regs regZero = 0) (hO : c.data.regs regOne = 1)
    (hW : c.data.regs regW = w)
    (hMF_out : ∀ a, (a < bankBase ∨ bankBase + bankSz w ≤ a) → c.data.mem a < 2 ^ w)
    (hMemBank : ∀ u < bankSz w, c.data.mem (bankBase + u) = mem₀ u)
    (hFitsBank : ∀ u, mem₀ u < 2 ^ w) (hTc : ∀ a ∈ c.touched, a < 15 * bankSz w)
    (hCF : ∀ cls : Fin 4, c.data.regs (capReg cls) < 2 ^ w) :
    GlobalStateInv w c :=
  ⟨hZ, hO, hW, fun a => by
    by_cases ha : bankBase ≤ a ∧ a < bankBase + bankSz w
    · rw [show a = bankBase + (a - bankBase) by omega, hMemBank (a - bankBase) (by omega)]
      exact hFitsBank _
    · exact hMF_out a (by omega),
   hTc, hCF⟩

theorem flatBank_mkGInv {r_A w bankBase : ℕ} {mem₀ : ℕ → ℕ}
    {c : RAMCfg (linkRegs rChain (flatRShift + r_A))} (hMemFits₀ : ∀ a, mem₀ a < 2 ^ w)
    (hMemBank : ∀ u < bankSz w, c.data.mem (bankBase + u) = mem₀ u)
    (hZ : c.data.regs regZero = 0) (hO : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hMF : ∀ a, (a < bankBase ∨ bankBase + bankSz w ≤ a) → c.data.mem a < 2 ^ w)
    (hTc : ∀ a ∈ c.touched, a < 15 * bankSz w)
    (hCF : ∀ cls : Fin 4, Fits w (c.data.regs (capReg cls))) :
    GlobalStateInv w c :=
  fsp_mkGInv_bank hZ hO hW hMF hMemBank hMemFits₀ hTc hCF

theorem globalStateInv_of_data_eq {r_A w : ℕ} {c c' : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (hG : GlobalStateInv w c) (hdata : c'.data = c.data) (htc : c'.touched = c.touched) :
    GlobalStateInv w c' :=
  fsp_mkGInv_frame (W := []) hG (fun _ _ => by rw [hdata]) (by simp) (by simp) (by simp)
    (fun _ => by simp) (by rw [hdata]; exact hG.hMemFits) (by rw [htc]; exact hG.hTouched)

theorem fsp_bit0_of_unpack_cons {w addr len : ℕ} {mem : ℕ → ℕ} {b : Bool} {tl : List Bool}
    (hw : 0 < w) (h : unpackWords w mem addr len = b :: tl) :
    mem addr % 2 = if b then 1 else 0 := by
  have hLen : len = tl.length + 1 := by
    have := unpackWords_length hw mem addr len; rw [h] at this; simp at this; omega
  have h0 := congrArg (fun l => l[0]?) h
  rw [List.getElem?_eq_getElem (by rw [unpackWords_length hw]; omega),
    unpackWords_getElem hw mem addr len 0 (by omega)] at h0
  simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.zero_div, Nat.add_zero, Nat.zero_mod] at h0
  cases b <;> simp at h0 ⊢ <;> omega

theorem flatOutR_lt_of_ico_cons {w bankSize outR : ℕ} {b : Bool} {tl : List Bool} (hw : 0 < w)
    (hIco : ∀ x ∈ Finset.Ico outR (outR + (packBits w (b :: tl)).length), x < bankSize) :
    outR < bankSize := by
  have hPos : 1 ≤ (packBits w (b :: tl)).length := by
    rw [packBits_length hw, List.length_cons, wordsFor_succ hw]; exact Nat.succ_pos _
  exact hIco outR (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)

theorem flatOutR_end_le_of_ico {bankSize outR wsLen : ℕ} (hOutLt : outR < bankSize)
    (hIco : ∀ x ∈ Finset.Ico outR (outR + wsLen), x < bankSize) :
    outR + wsLen ≤ bankSize := by
  by_cases h0 : wsLen = 0
  · omega
  · have := hIco (outR + wsLen - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩); omega

theorem fsp_bank_outEnd_le {w bankBase outR n : ℕ}
    (hIco : ∀ x ∈ Finset.Ico outR (outR + n), x < bankSz w) :
    (if outR < bankSz w then bankBase + outR else bankBase) + n ≤ bankBase + bankSz w := by
  by_cases h0 : n = 0
  · rw [h0]; split_ifs <;> omega
  · have hOutLt : outR < bankSz w := hIco outR (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    have := flatOutR_end_le_of_ico hOutLt hIco
    simp only [hOutLt, ↓reduceIte]; omega

theorem fsp_bank_outGe (w bankBase outR : ℕ) :
    bankBase ≤ (if outR < bankSz w then bankBase + outR else bankBase) := by
  split_ifs <;> omega

theorem fsp_bank_writeWords_mem {w bankBase outR dst : ℕ} {mem' mem₁ mem₀ : ℕ → ℕ} {ws : List ℕ}
    (hDst : dst = if outR < bankSz w then bankBase + outR else bankBase)
    (hIco : ∀ x ∈ Finset.Ico outR (outR + ws.length), x < bankSz w)
    (hMemIn : ∀ j (hj : j < ws.length), mem' (dst + j) = ws[j]'hj)
    (hMemOut : ∀ u < bankSz w, (bankBase + u < dst ∨ dst + ws.length ≤ bankBase + u) →
      mem' (bankBase + u) = mem₁ (bankBase + u))
    (hOldBank : ∀ u < bankSz w, mem₁ (bankBase + u) = mem₀ u) :
    ∀ u < bankSz w, mem' (bankBase + u) = writeWords mem₀ outR ws u := fun u hu => by
  by_cases hIn : outR ≤ u ∧ u < outR + ws.length
  · have hOutLt : outR < bankSz w := hIco outR (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    have hDstEq : dst = bankBase + outR := by rw [hDst]; simp [hOutLt]
    have hj : u - outR < ws.length := by omega
    rw [show bankBase + u = dst + (u - outR) by omega, hMemIn (u - outR) hj]
    simpa [show outR + (u - outR) = u by omega] using (writeWords_in mem₀ outR ws (u - outR) hj).symm
  · rw [writeWords_out mem₀ outR ws u (by omega)]
    have hOut : bankBase + u < dst ∨ dst + ws.length ≤ bankBase + u := by
      rw [hDst]
      by_cases h0 : ws.length = 0
      · rw [h0]; split_ifs <;> omega
      · have hOutLt : outR < bankSz w := hIco outR (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
        simp only [hOutLt, ↓reduceIte]; omega
    exact (hMemOut u hu hOut).trans (hOldBank u hu)

theorem fsp_bank_writeWords_mem_eq {w bankBase outR dst : ℕ} {mem₁ mem₀ : ℕ → ℕ} {ws : List ℕ}
    (hDst : dst = if outR < bankSz w then bankBase + outR else bankBase)
    (hIco : ∀ x ∈ Finset.Ico outR (outR + ws.length), x < bankSz w)
    (hOldBank : ∀ u < bankSz w, mem₁ (bankBase + u) = mem₀ u) :
    ∀ u < bankSz w, writeWords mem₁ dst ws (bankBase + u) = writeWords mem₀ outR ws u :=
  fsp_bank_writeWords_mem hDst hIco
    (fun j hj => writeWords_in mem₁ dst ws j hj)
    (fun u _ hOut => writeWords_out mem₁ dst ws (bankBase + u) hOut) hOldBank

theorem flatRamLoad_props {r w : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) :
    c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧
      c₀.data.regs = snap.data.regs ∧
      c₀.data.mem = writeWords snap.data.mem 0 (bs.length :: packBits w bs) := by
  simp only [ramLoad] at hLoad; split_ifs at hLoad
  injection hLoad with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem flatEvalRAMPhase_eq_runWithin {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) :
    evalRAMPhase (spec := spec) w RAMMacros.none p T snap bs =
      (ramRunWithin (spec := spec) w RAMMacros.none p T T c₀ >>= fun res => match res with
        | some (out, c') => pure (out, ⟨c'.data, c'.touched⟩)
        | none => pure ([], RAMSnapshot.empty r)) := by
  unfold evalRAMPhase ramRunPhase; simp only [hLoad]
  exact bind_congr fun res => by cases res <;> simp

theorem flatR1GameQ_mem_props {w slotWords : ℕ} {mem_q mem_rq mem₂ : ℕ → ℕ} {qBits : List Bool}
    (hw0 : 0 < w)
    (hMemRq : mem_rq = writeWords (writeWords (writeWords mem_q
        (flatSlot w slotWords 2) (packBits w (true :: qBits)))
        (flatSlot w slotWords 4) (packBits w qBits))
      (2 * bankSz w) (qBits.length :: packBits w qBits))
    (hM2 : ∀ u < bankSz w, mem_q (2 * bankSz w + u) = mem₂ u) :
    (∀ u < bankSz w, mem_rq (2 * bankSz w + u) =
      writeWords mem₂ 0 (qBits.length :: packBits w qBits) u) ∧
    (∀ u < bankSz w, mem_rq (bankSz w + u) = mem_q (bankSz w + u)) ∧
    (1 + wordsFor w qBits.length ≤ bankSz w → wordsFor w (qBits.length + 1) ≤ slotWords →
      unpackWords w mem_rq (flatSlot w slotWords 2) (qBits.length + 1) = true :: qBits) := by
  have hS2G := flatSlot_ge_three_bank w slotWords 2
  have hS4G := flatSlot_ge_three_bank w slotWords 4
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun hBank hSlot => ?_⟩
  · rw [hMemRq]
    let wsG := qBits.length :: packBits w qBits
    by_cases hIn : u < wsG.length
    · rw [writeWords_in _ (2 * bankSz w) wsG u hIn]
      conv_rhs => rw [show u = 0 + u from (Nat.zero_add u).symm]
      rw [writeWords_in _ 0 wsG u hIn]
    · rw [writeWords_out _ (2 * bankSz w) wsG (2 * bankSz w + u) (Or.inr (by omega)),
        writeWords_out _ (flatSlot w slotWords 4) _ (2 * bankSz w + u) (Or.inl (by omega)),
        writeWords_out _ (flatSlot w slotWords 2) _ (2 * bankSz w + u) (Or.inl (by omega)),
        hM2 u hu, writeWords_out _ 0 wsG u (Or.inr (by omega))]
  · rw [hMemRq,
      writeWords_out _ (2 * bankSz w) _ (bankSz w + u) (Or.inl (by omega)),
      writeWords_out _ (flatSlot w slotWords 4) _ (bankSz w + u) (Or.inl (by omega)),
      writeWords_out _ (flatSlot w slotWords 2) _ (bankSz w + u) (Or.inl (by omega))]
  · have hCong : unpackWords w mem_rq (flatSlot w slotWords 2) (qBits.length + 1) =
        unpackWords w (writeWords mem_q (flatSlot w slotWords 2) (packBits w (true :: qBits)))
          (flatSlot w slotWords 2) (true :: qBits).length := by
      refine unpackWords_congr w (flatSlot w slotWords 2) (qBits.length + 1) fun j hj => ?_
      rw [hMemRq,
        writeWords_out _ (2 * bankSz w) _ _ (Or.inr (by simp [packBits_length hw0]; omega)),
        writeWords_out _ (flatSlot w slotWords 4) _ _ (Or.inl (by unfold flatSlot; omega))]
    exact hCong.trans (unpackWords_writeWords_packBits hw0 _ _ _)

theorem fsp_ramRunHaltsFlat_with_qG_le {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q Sp : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ} {tcOK : Finset ℕ → Prop} :
    ∀ {fuel qP qG wP : ℕ} {c : RAMCfg r}
      {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop},
      ramRunHaltsFlat spec w p T Q Sp ansB tcOK post fuel qP qG wP c →
      ramRunHaltsFlat spec w p T Q Sp ansB tcOK
        (fun o sn t qP' qG' wP' => post o sn t qP' qG' wP' ∧ qG' ≤ qG + fuel) fuel qP qG wP c
  | 0, _, _, _, _, _, h => False.elim h
  | fuel + 1, qP, qG, wP, c, post, ⟨ht, hq, htc, hm, hpre, hst⟩ =>
      ⟨ht, hq, htc, hm, hpre, fun st hmem => by
        have h := hst st hmem
        cases st with
        | fault => exact h
        | next c' =>
            exact ramRunHaltsFlat_mono
              (fun _ _ _ _ _ _ h1 => ⟨h1.1, by have h2 := h1.2; split_ifs at h2 <;> omega⟩)
              (fsp_ramRunHaltsFlat_with_qG_le h)
        | halt out c' => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, by omega⟩⟩

/-! ## §3. Shared Micro-Gadget Execution Lemmas -/

section MicroGadgets

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r_A w maxTime : ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}

theorem fsp_bit0Router_exec {routerPC targetPC : ℕ} (hw1 : 1 ≤ w)
    (hp0 : p[routerPC]? = some (.load regTmp1 regAPtr))
    (hp1 : p[routerPC + 1]? = some (.bin .and regTmp1 regTmp1 regOne))
    (hp2 : p[routerPC + 2]? = some (.branch (.eq regTmp1 regZero) targetPC))
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A))) (hG : GlobalStateInv w c)
    (hpc : c.pc = routerPC) (b : Bool)
    (hBit0 : c.data.mem (c.data.regs regAPtr) % 2 = if b then 1 else 0)
    (hAPtrLt : c.data.regs regAPtr < 15 * bankSz w) (hT : c.time + 3 ≤ maxTime) :
    ∃ s3 : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime s3 ∧
      GlobalStateInv w s3 ∧ s3.pc = (if b then routerPC + 3 else targetPC) ∧
      s3.time = c.time + 3 ∧ s3.data.mem = c.data.mem ∧ s3.queries = c.queries ∧
      s3.touched = insert (c.data.regs regAPtr) c.touched ∧
      ∀ rg, rg ≠ regTmp1 → s3.data.regs rg = c.data.regs rg := by
  let s1 := RAMCfg.mk (routerPC + 1) (c.data.set regTmp1 (c.data.mem (c.data.regs regAPtr)))
    (c.time + 1) c.queries (insert (c.data.regs regAPtr) c.touched)
  let s2 := RAMCfg.mk (routerPC + 2) (s1.data.set regTmp1 (if b then 1 else 0))
    (s1.time + 1) s1.queries s1.touched
  let s3 := RAMCfg.mk (if b then routerPC + 3 else targetPC) s2.data
    (s2.time + 1) s2.queries s2.touched
  have hFitB : Fits w (if b then 1 else 0) := by
    unfold Fits; have := Nat.lt_two_pow_self (n := w); cases b <;> dsimp <;> omega
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime s1 := by
    simpa [s1, hpc] using exec_load (spec := spec) (maxTime := maxTime) c
      (by rw [hpc]; exact hp0) rfl rfl (by omega)
  have e1 : ramExec (spec := spec) w p maxTime s1 = ramExec w p maxTime s2 :=
    exec_bin s1 hp1
      (by simp [s1, RAMData.set, RAMBinOp.eval,
        Function.update_of_ne (reg_ne_of_val (by fsp_val_tactic) : (regOne : Fin _) ≠ regTmp1),
        hG.hOne, Nat.and_one_is_mod, hBit0]) hFitB (by dsimp [s1]; omega)
  have e2 : ramExec (spec := spec) w p maxTime s2 = ramExec w p maxTime s3 := by
    have hZ : s2.data.regs regZero = 0 := by
      simp [s2, s1, RAMData.set,
        Function.update_of_ne (reg_ne_of_val (by fsp_val_tactic) : (regZero : Fin _) ≠ regTmp1), hG.hZero]
    cases b
    · exact exec_branch_eq_true s2 hp2 (by rw [hZ]; simp [s2, RAMData.set]) (by dsimp [s2, s1]; omega)
    · exact exec_branch_eq_false s2 hp2 (by rw [hZ]; simp [s2, RAMData.set]) (by dsimp [s2, s1]; omega)
  have hFr : ∀ rg, rg ≠ regTmp1 → s3.data.regs rg = c.data.regs rg :=
    fun rg hne => by simp [s3, s2, s1, RAMData.set, Function.update_of_ne hne]
  have hGs3 := fsp_mkGInv_frame (W := [regTmp1]) hG (fun rg h => hFr rg (by simpa using h))
    (reg_not_mem_of_val (by fsp_val_tactic)) (reg_not_mem_of_val (by fsp_val_tactic))
    (reg_not_mem_of_val (by fsp_val_tactic)) (fun _ => reg_not_mem_of_val (by fsp_val_tactic))
    hG.hMemFits (fun a ha => (Finset.mem_insert.1 ha).elim (fun h => h ▸ hAPtrLt) (hG.hTouched a))
  exact ⟨s3, (e0.trans e1).trans e2, hGs3, rfl, rfl, rfl, rfl, rfl, hFr⟩

theorem fsp_abortSub_exec {abortSubPC addr hDonePC : ℕ}
    (hProg : ProgAt p abortSubPC [.const regAPtr addr, .const regALen 0, .jump hDonePC])
    (hFitAddr : Fits w addr)
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A))) (hG : GlobalStateInv w c)
    (hpc : c.pc = abortSubPC) (hT : c.time + 3 ≤ maxTime) :
    ∃ c_done : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_done ∧
      GlobalStateInv w c_done ∧ c_done.pc = hDonePC ∧
      c_done.data.regs regAPtr = addr ∧ c_done.data.regs regALen = 0 ∧
      c_done.data.mem = c.data.mem ∧ c_done.queries = c.queries ∧
      c_done.touched = c.touched ∧ c_done.time = c.time + 3 ∧
      ∀ rg, rg ≠ regAPtr → rg ≠ regALen → c_done.data.regs rg = c.data.regs rg := by
  let s1 := RAMCfg.mk (abortSubPC + 1) (c.data.set regAPtr addr) (c.time + 1) c.queries c.touched
  let s2 := RAMCfg.mk (abortSubPC + 2) (s1.data.set regALen 0) (s1.time + 1) s1.queries s1.touched
  let s3 := RAMCfg.mk hDonePC s2.data (s2.time + 1) s2.queries s2.touched
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime s1 := by
    simpa [s1, hpc] using exec_const (spec := spec) (maxTime := maxTime) c
      (by rw [hpc]; simpa using hProg 0 (by simp)) hFitAddr (by omega)
  have e1 : ramExec (spec := spec) w p maxTime s1 = ramExec w p maxTime s2 :=
    exec_const s1 (hProg 1 (by simp)) (Nat.two_pow_pos w) (by dsimp [s1]; omega)
  have e2 : ramExec (spec := spec) w p maxTime s2 = ramExec w p maxTime s3 :=
    exec_jump s2 (hProg 2 (by simp)) (by dsimp [s2, s1]; omega)
  have hFr : ∀ rg, rg ≠ regAPtr → rg ≠ regALen → s3.data.regs rg = c.data.regs rg :=
    fun rg n1 n2 => by simp [s3, s2, s1, RAMData.set, Function.update_of_ne n2, Function.update_of_ne n1]
  have hGs3 := fsp_mkGInv_frame (W := [regAPtr, regALen]) (c' := s3) hG
    (fun rg h => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; exact hFr rg h.1 h.2)
    (reg_not_mem_of_val (by fsp_val_tactic)) (reg_not_mem_of_val (by fsp_val_tactic))
    (reg_not_mem_of_val (by fsp_val_tactic)) (fun _ => reg_not_mem_of_val (by fsp_val_tactic))
    hG.hMemFits hG.hTouched
  exact ⟨s3, (e0.trans e1).trans e2, hGs3, rfl,
    by simp [s3, s2, s1, RAMData.set, Function.update_of_ne (reg_ne_of_val (by fsp_val_tactic) : (regAPtr : Fin _) ≠ regALen)],
    by simp [s3, s2, RAMData.set], rfl, rfl, rfl, rfl, hFr⟩

theorem fsp_copyRetJumpIdx_exec {copyPC idxPC faultPC phIdx k : ℕ}
    {saveRet phReg : Fin (linkRegs rChain (flatRShift + r_A))} {dispPCs : List ℕ}
    (hw64 : 64 ≤ w) (hPhNeT1 : phReg ≠ regTmp1) (hPhNeRet : phReg ≠ regRetIdx)
    (hPhLt : phIdx < dispPCs.length) (hPhLe3 : phIdx < 3)
    (hpCopy : p[copyPC]? = some (.copy regRetIdx saveRet)) (hpJmp : p[copyPC + 1]? = some (.jump idxPC))
    (hProgIdx : ProgAt p idxPC (idxTableCode phReg regTmp1 0 dispPCs faultPC))
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A))) (hpc : c.pc = copyPC)
    (hSR : c.data.regs saveRet = k) (hPh : c.data.regs phReg = phIdx)
    (hT : c.time + (2 + 2 * (phIdx + 1)) ≤ maxTime) :
    ∃ c_d : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_d ∧
      c_d.pc = dispPCs[phIdx]'hPhLt ∧ c_d.data.regs regRetIdx = k ∧
      c_d.data.mem = c.data.mem ∧ c_d.queries = c.queries ∧ c_d.touched = c.touched ∧
      c_d.time ≤ c.time + (2 + 2 * (phIdx + 1)) ∧
      ∀ rg, rg ≠ regRetIdx → rg ≠ regTmp1 → c_d.data.regs rg = c.data.regs rg := by
  let c1 := RAMCfg.mk (copyPC + 1) (c.data.set regRetIdx k) (c.time + 1) c.queries c.touched
  let c2 := RAMCfg.mk idxPC c1.data (c1.time + 1) c1.queries c1.touched
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime c1 := by
    simpa [c1, hpc] using exec_copy (spec := spec) (maxTime := maxTime) c
      (by rw [hpc]; exact hpCopy) hSR (by omega)
  have e1 : ramExec (spec := spec) w p maxTime c1 = ramExec w p maxTime c2 :=
    exec_jump c1 hpJmp (by dsimp [c1]; omega)
  obtain ⟨c_d, eIdx, hpcD, hFrD, hmemD, hqD, htcD, htD⟩ :=
    idxTableCode_exec (spec := spec) (w := w) (maxTime := maxTime) hPhNeT1 0 phIdx idxPC faultPC
      dispPCs hPhLt hProgIdx c2 rfl
      (by dsimp [c2, c1, RAMData.set]; rw [Function.update_of_ne hPhNeRet]; simpa using hPh)
      (by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw64; omega)
      (by dsimp [c2, c1]; omega)
  exact ⟨c_d, (e0.trans e1).trans eIdx, hpcD,
    by rw [hFrD regRetIdx (reg_ne_of_val (by fsp_val_tactic))]; simp [c2, c1, RAMData.set],
    hmemD, hqD, htcD, by dsimp [c2, c1] at htD; omega,
    fun rg nRet nT1 => by rw [hFrD rg nT1]; simp [c2, c1, RAMData.set, Function.update_of_ne nRet]⟩

theorem fsp_capDec_zero_exec {pc abortPC : ℕ}
    {capR : Fin (linkRegs rChain (flatRShift + r_A))}
    (hp0 : p[pc]? = some (.branch (.eq capR regZero) abortPC))
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A))) (hG : GlobalStateInv w c)
    (hpc : c.pc = pc) (hCap : c.data.regs capR = 0) (hT : c.time + 1 ≤ maxTime) :
    ∃ c_ab : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_ab ∧
      GlobalStateInv w c_ab ∧ c_ab.pc = abortPC ∧ c_ab.data = c.data ∧
      c_ab.queries = c.queries ∧ c_ab.touched = c.touched ∧ c_ab.time = c.time + 1 := by
  let c_ab := RAMCfg.mk abortPC c.data (c.time + 1) c.queries c.touched
  exact ⟨c_ab,
    (by
      simpa [c_ab] using exec_branch_eq_true (spec := spec) (maxTime := maxTime) c
        (by rw [hpc]; exact hp0) (by rw [hCap, hG.hZero]) hT),
    globalStateInv_of_data_eq hG rfl rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fsp_capDec_succ_exec {pc abortPC nextPC capV' : ℕ}
    {capR : Fin (linkRegs rChain (flatRShift + r_A))}
    (hCapNeZ : regZero ≠ capR) (hCapNeO : regOne ≠ capR) (hCapNeW : regW ≠ capR)
    (hCapNeCap : ∀ cls : Fin 4, capReg cls ≠ capR)
    (hp0 : p[pc]? = some (.branch (.eq capR regZero) abortPC))
    (hp1 : p[pc + 1]? = some (.bin .sub capR capR regOne))
    (hNext : pc + 2 = nextPC) (hFit : Fits w capV')
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A))) (hG : GlobalStateInv w c)
    (hpc : c.pc = pc) (hCap : c.data.regs capR = capV' + 1) (hT : c.time + 2 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = nextPC ∧ c'.data.regs capR = capV' ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧
      c'.time = c.time + 2 ∧ ∀ rg, rg ≠ capR → c'.data.regs rg = c.data.regs rg := by
  let c1 := RAMCfg.mk (pc + 1) c.data (c.time + 1) c.queries c.touched
  let c2 := RAMCfg.mk nextPC (c1.data.set capR capV') (c1.time + 1) c1.queries c1.touched
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec w p maxTime c1 := by
    simpa [c1, hpc] using exec_branch_eq_false (spec := spec) (maxTime := maxTime) c
      (by rw [hpc]; exact hp0) (by rw [hCap, hG.hZero]; omega) (by omega)
  have e1 : ramExec (spec := spec) w p maxTime c1 = ramExec w p maxTime c2 := by
    simpa [c2, c1, hNext, Nat.add_assoc] using exec_bin (spec := spec) (maxTime := maxTime) c1 hp1
      (by simp [c1, RAMBinOp.eval, hCap, hG.hOne]) hFit (by dsimp [c1]; omega)
  have hFr : ∀ rg, rg ≠ capR → c2.data.regs rg = c.data.regs rg :=
    fun rg hne => by simp [c2, c1, RAMData.set, Function.update_of_ne hne]
  have hG2 := fsp_mkGInv_frame (W := [capR]) hG (fun rg h => hFr rg (by simpa using h))
    (by simpa using hCapNeZ) (by simpa using hCapNeO) (by simpa using hCapNeW)
    (fun cls => by simpa using hCapNeCap cls) hG.hMemFits hG.hTouched
  exact ⟨c2, e0.trans e1, hG2, rfl, by simp [c2, RAMData.set], rfl, rfl, rfl, rfl, hFr⟩

end MicroGadgets

/-! ## §4. Unified `R₁` `MPrimGA` Dispatch & Game-Return Bank-Write Steps -/

theorem flatR1MPrim_step {ιG1 ιOut : Type} {G₁ : OracleSpec ιG1} {spec_out : OracleSpec ιOut}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {Pt : Type} [BitCodec Pt]
    {ℓ r_A w slotWords r2PhVal maxTime abortPC dPC faultPC : ℕ}
    {r1QRouterPC r1PrimCallPC fuelZeroPC primCallPC hybRetPC r1DispIdxPC callerID dispPC : ℕ}
    {retTargets r1DispPCs : List ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {fuelReg : Fin (linkRegs rChain (flatRShift + r_A))}
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (G_geom : BankGeom w slotWords) (hMode : ModeSpec mode spec_out w clsP)
    (hCallerLt : callerID < retTargets.length)
    (hRetTarget : retTargets[callerID]'hCallerLt = primCallPC + 1 + 34)
    (hCallerFit : Fits w callerID)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      retTargets faultPC p)
    (hProgRouter : ProgAt p r1QRouterPC
      (flatR1GameQCode w slotWords r2PhVal r1QRouterPC r1PrimCallPC fuelZeroPC fuelReg))
    (hProgR1Prim : ProgAt p r1PrimCallPC [.const fcHybOwner 0, .jump primCallPC])
    (hpSetCaller : p[primCallPC]? = some (.const (regHubCaller hrChain) callerID))
    (hPHyb : ProgAt p (primCallPC + 1)
      (flatHybCallCode HE.isCoin w (dPC + queryDispatchLen mode) (primCallPC + 1) hybRetPC))
    (hpHybBr : p[hybRetPC]? = some (.branch (.eq fcHybOwner regZero) r1DispIdxPC))
    (hPIdxR1 : ProgAt p r1DispIdxPC (idxTableCode fcR1SavePh regTmp1 0 r1DispPCs faultPC))
    (phIdx : Fin 3) (hR1DispLen : r1DispPCs.length = 3)
    (hR1DispAt : r1DispPCs[phIdx.val]'(by omega) = dispPC)
    (pq : (MPrimGA ℓ Pt).Domain) (rem : List Bool)
    {c₀_len outR k cap0' : ℕ} {mem₀ : ℕ → ℕ}
    (c_q : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hG_q : GlobalStateInv w c_q) (hpcQ : c_q.pc = r1QRouterPC)
    (hC0 : c_q.data.regs (capReg 0) = cap0') (hCap0Pos : 0 < cap0')
    (hPh1 : c_q.data.regs fcR1SavePh = phIdx.val) (hALQ : c_q.data.regs regALen = c₀_len)
    (hAPEnd : c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ 2 * bankSz w)
    (hUnpQCons : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
      false :: BitCodec.encode pq)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain)
      (unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen)) = some (.inl pq, rem))
    (hAOQ : c_q.data.regs regAOut = if outR < bankSz w then bankSz w + outR else bankSz w)
    (hRTQ : c_q.data.regs regRetIdx = k)
    (hMem1Q : ∀ u < bankSz w, c_q.data.mem (bankSz w + u) = mem₀ u) (hOutLt : outR < bankSz w)
    (hFitQ : Fits w (w + c₀_len)) (hBankQ : 1 + wordsFor w c₀_len ≤ bankSz w)
    (hPreTime : c_q.time + 76 + 2 * (callerID + 1) + 12 * wordsFor w c₀_len ≤ maxTime)
    (hAnsBounds : ∀ (a : (MPrimGA ℓ Pt).Range pq)
        (_ : ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a),
      let bits := BitCodec.encode (⟨.inl pq, a⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
      let ws := packBits w bits
      Fits w (w + bits.length) ∧ 1 + ws.length ≤ bankSz w ∧
      (∀ x ∈ Finset.Ico outR (outR + ws.length), x < bankSz w) ∧
      c_q.time + 76 + 2 * (callerID + 1) + 2 * (phIdx.val + 1) +
        12 * wordsFor w c₀_len + 12 * ws.length ≤ maxTime) :
    ∃ nextD : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } →
        RAMCfg (linkRegs rChain (flatRShift + r_A)),
      simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_q) =
        (HE.simMPrim pq >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime (nextD ans))) ∧
      ∀ ans,
        let c_d := nextD ans
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
        let ws := packBits w bits
        GlobalStateInv w c_d ∧ c_d.pc = dispPC ∧
        c_d.data.regs regOutLen = bits.length ∧ c_d.data.regs regRetIdx = k ∧
        c_d.data.regs (capReg 0) = cap0' - 1 ∧ c_d.data.regs fcR1SavePh = phIdx.val ∧
        (∀ u < bankSz w, c_d.data.mem (bankSz w + u) = writeWords mem₀ outR ws u) ∧
        (∀ a, (a < bankSz w ∨ 2 * bankSz w ≤ a) →
          (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) → c_d.data.mem a = c_q.data.mem a) ∧
        (∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
          IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → rg ≠ fcHybOwner →
          rg ≠ regHubCaller hrChain → c_d.data.regs rg = c_q.data.regs rg) ∧
        c_d.queries = c_q.queries + 1 ∧
        c_d.time ≤ c_q.time + 69 + 2 * (callerID + 1) + 2 * (phIdx.val + 1) +
          12 * wordsFor w c₀_len + 12 * ws.length := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hHubNotT1 : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      IsHubSavedReg hrChain 0 rg → rg ≠ regTmp1 := fun rg hH hEq => by subst hEq; exact hH (by simp)
  have hAPtrLt : c_q.data.regs regAPtr < 15 * bankSz w := by
    have hL1 : 1 ≤ c_q.data.regs regALen := by
      have := unpackWords_length hw0 c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen)
      rw [hUnpQCons] at this; simp at this; omega
    have hW1 : 1 ≤ wordsFor w (c_q.data.regs regALen) := by
      cases hL : c_q.data.regs regALen with
      | zero => omega
      | succ m => rw [wordsFor_succ hw0]; exact Nat.succ_pos _
    omega
  obtain ⟨c_r1p, eR1p, hG_r1p, hpc_r1p, hmem_r1p, hq_r1p, ht_r1p, hFr_r1p⟩ :=
    flatR1GameQCode_exec_mprim (spec := spec_out) (maxTime := maxTime) G_geom hProgRouter
      (BitCodec.encode pq) c_q hG_q hpcQ hUnpQCons hAPtrLt (by omega)
  let c_ow := RAMCfg.mk (r1PrimCallPC + 1) (c_r1p.data.set fcHybOwner 0) (c_r1p.time + 1) c_r1p.queries c_r1p.touched
  let c_jp := RAMCfg.mk primCallPC c_ow.data (c_ow.time + 1) c_ow.queries c_ow.touched
  let c_hc := RAMCfg.mk (primCallPC + 1) (c_jp.data.set (regHubCaller hrChain) callerID)
    (c_jp.time + 1) c_jp.queries c_jp.touched
  have eOw : ramExec (spec := spec_out) w p maxTime c_r1p = ramExec w p maxTime c_ow := by
    simpa [c_ow, hpc_r1p] using exec_const (spec := spec_out) c_r1p
      (by rw [hpc_r1p]; exact hProgR1Prim 0 (by simp)) (Nat.two_pow_pos w) (by omega)
  have eJp : ramExec (spec := spec_out) w p maxTime c_ow = ramExec w p maxTime c_jp :=
    exec_jump c_ow (hProgR1Prim 1 (by simp)) (by dsimp [c_ow]; omega)
  have eHc : ramExec (spec := spec_out) w p maxTime c_jp = ramExec w p maxTime c_hc :=
    exec_const c_jp hpSetCaller hCallerFit (by dsimp [c_jp, c_ow]; omega)
  have hFrHc : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      rg ∉ ([regTmp1, fcHybOwner, regHubCaller hrChain] : List _) →
      c_hc.data.regs rg = c_q.data.regs rg := fun rg h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp only [c_hc, c_jp, c_ow, RAMData.set, Function.update_of_ne h.2.2, Function.update_of_ne h.2.1]
    exact hFr_r1p rg h.1
  have hOwEq : c_hc.data.regs fcHybOwner = 0 := by
    simp [c_hc, c_jp, c_ow, RAMData.set,
      Function.update_of_ne (reg_ne_of_val (by fsp_val_tactic) : (fcHybOwner : Fin _) ≠ regHubCaller hrChain)]
  have hG_hc := fsp_mkGInv_frame (W := [regTmp1, fcHybOwner, regHubCaller hrChain]) hG_q hFrHc
    (reg_not_mem_of_val (by fsp_val_tactic)) (reg_not_mem_of_val (by fsp_val_tactic))
    (reg_not_mem_of_val (by fsp_val_tactic)) (fun _ => reg_not_mem_of_val (by fsp_val_tactic))
    hG_r1p.hMemFits hG_r1p.hTouched
  have hCap0_hc : c_hc.data.regs (capReg 0) = cap0' :=
    (hFrHc (capReg 0) (reg_not_mem_of_val (by fsp_val_tactic))).trans hC0
  have hAO_hc : c_hc.data.regs regAOut = bankSz w + outR := by
    rw [hFrHc regAOut (reg_not_mem_of_val (by fsp_val_tactic)), hAOQ]; simp only [hOutLt, ↓reduceIte]
  have hAL_hc : c_hc.data.regs regALen = c₀_len :=
    (hFrHc regALen (reg_not_mem_of_val (by fsp_val_tactic))).trans hALQ
  have hAP_hc : c_hc.data.regs regAPtr = c_q.data.regs regAPtr :=
    hFrHc regAPtr (reg_not_mem_of_val (by fsp_val_tactic))
  obtain ⟨nextC, hSimEq, hNextSpec⟩ := HE.exec_mprim (G_other := G₁) G_geom hMode
    hCallerLt hRetTarget H hPHyb pq rem c_hc hG_hc rfl (by simp [c_hc, RAMData.set])
    (by rw [hCap0_hc]; exact hCap0Pos) (by rw [hAP_hc, hAL_hc, ← hALQ]; omega)
    (by rw [hAL_hc]; exact hFitQ) (by rw [hAL_hc]; exact hBankQ)
    (by change BitCodec.decode (unpackWords w c_r1p.data.mem (c_hc.data.regs regAPtr) (c_hc.data.regs regALen)) = _
        rw [hmem_r1p, hAP_hc, hAL_hc, ← hALQ]; exact hDec)
    (fun a ha => by
      obtain ⟨hFA1, hBA1, hIcoOut, hTm⟩ := hAnsBounds a ha
      have hOutEnd := flatOutR_end_le_of_ico hOutLt hIcoOut
      exact ⟨hFA1, hBA1, by rw [hAO_hc]; omega, by rw [hAL_hc]; dsimp [c_hc, c_jp, c_ow]; omega⟩)
    (by rw [hAL_hc]; dsimp [c_hc, c_jp, c_ow]; omega)
  have hPost : ∀ ans : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a },
      ∃ c_d : RAMCfg (linkRegs rChain (flatRShift + r_A)),
        let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
        let ws := packBits w bits
        ramExec (spec := spec_out) w p maxTime (nextC ans) = ramExec w p maxTime c_d ∧
        GlobalStateInv w c_d ∧ c_d.pc = dispPC ∧
        c_d.data.regs regOutLen = bits.length ∧ c_d.data.regs regRetIdx = k ∧
        c_d.data.regs (capReg 0) = cap0' - 1 ∧ c_d.data.regs fcR1SavePh = phIdx.val ∧
        (∀ u < bankSz w, c_d.data.mem (bankSz w + u) = writeWords mem₀ outR ws u) ∧
        (∀ a, (a < bankSz w ∨ 2 * bankSz w ≤ a) →
          (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) → c_d.data.mem a = c_q.data.mem a) ∧
        (∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
          IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → rg ≠ fcHybOwner →
          rg ≠ regHubCaller hrChain → c_d.data.regs rg = c_q.data.regs rg) ∧
        c_d.queries = c_q.queries + 1 ∧
        c_d.time ≤ c_q.time + 69 + 2 * (callerID + 1) + 2 * (phIdx.val + 1) +
          12 * wordsFor w c₀_len + 12 * ws.length := fun ans => by
    obtain ⟨hG_n, hpc_n, hOL_n, _, _, hC0_n, hHub_n, hMemW_n, hMemF_n, hQ_n, hT_n⟩ := hNextSpec ans
    obtain ⟨_, _, hIcoOut, hTm⟩ := hAnsBounds ans.1 ans.2
    let bits := BitCodec.encode (⟨.inl pq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
    let ws := packBits w bits
    have hOw_n : (nextC ans).data.regs fcHybOwner = 0 :=
      (hHub_n fcHybOwner (isHubSavedReg_flatCtrl 0 1 (by decide)) (reg_ne_of_val (by fsp_val_tactic))).trans hOwEq
    let c_br := RAMCfg.mk r1DispIdxPC (nextC ans).data ((nextC ans).time + 1) (nextC ans).queries (nextC ans).touched
    have eBr : ramExec (spec := spec_out) w p maxTime (nextC ans) = ramExec w p maxTime c_br := by
      simpa [c_br, hpc_n] using exec_branch_eq_true (spec := spec_out) (nextC ans)
        (by rw [hpc_n]; exact hpHybBr) (by rw [hOw_n, hG_n.hZero])
        (by rw [hAL_hc] at hT_n; dsimp [c_hc, c_jp, c_ow] at hT_n; omega)
    have hPh_n : (nextC ans).data.regs fcR1SavePh = phIdx.val :=
      (hHub_n fcR1SavePh (isHubSavedReg_flatCtrl 0 16 (by decide)) (reg_ne_of_val (by fsp_val_tactic))).trans
        ((hFrHc fcR1SavePh (reg_not_mem_of_val (by fsp_val_tactic))).trans hPh1)
    obtain ⟨c_d, eIdx, hpc_d, hFrIdx, hMem_d, hQ_d, hTc_d, ht_d⟩ :=
      idxTableCode_exec (spec := spec_out) (w := w) (maxTime := maxTime)
        (reg_ne_of_val (by fsp_val_tactic)) 0 phIdx.val r1DispIdxPC faultPC r1DispPCs
        (by omega) hPIdxR1 c_br rfl (by dsimp [c_br]; simpa [fcR1SavePh] using hPh_n)
        (by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) G_geom.hw_lo; have := phIdx.isLt; omega)
        (by dsimp [c_br]; rw [hAL_hc] at hT_n; dsimp [c_hc, c_jp, c_ow] at hT_n; omega)
    rw [hR1DispAt] at hpc_d
    have hOutEnd := flatOutR_end_le_of_ico hOutLt hIcoOut
    have hMemOut : ∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
        (a < bankSz w + outR ∨ bankSz w + outR + ws.length ≤ a) → c_d.data.mem a = c_q.data.mem a :=
      fun a hH hO => by
        rw [hMem_d]; dsimp [c_br]; rw [hMemF_n a hH (by rw [hAO_hc]; exact hO)]
        dsimp [c_hc, c_jp, c_ow]; exact congrFun hmem_r1p a
    have hBW1 := fsp_bank_writeWords_mem (w := w) (bankBase := bankSz w) (outR := outR)
      (dst := bankSz w + outR) (mem' := c_d.data.mem) (mem₁ := c_q.data.mem) (mem₀ := mem₀) (ws := ws)
      (by simp [hOutLt]) hIcoOut
      (fun j hj => by rw [hMem_d]; dsimp [c_br]; have hW := hMemW_n j hj; rw [hAO_hc] at hW; exact hW)
      (fun u hu hO => hMemOut (bankSz w + u) (Or.inl (by unfold hubBuf1Addr; omega)) hO) hMem1Q
    have hGD := fsp_mkGInv_frame (W := [regTmp1]) hG_n (fun rg h => hFrIdx rg (by simpa using h))
      (reg_not_mem_of_val (by fsp_val_tactic)) (reg_not_mem_of_val (by fsp_val_tactic))
      (reg_not_mem_of_val (by fsp_val_tactic)) (fun _ => reg_not_mem_of_val (by fsp_val_tactic))
      (fun a => by rw [hMem_d]; exact hG_n.hMemFits a) (fun a ha => by rw [hTc_d] at ha; exact hG_n.hTouched a ha)
    have hFrD : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        IsHubSavedReg hrChain 0 rg → rg ≠ fcHybSaveOut → rg ≠ fcHybOwner →
        rg ≠ regHubCaller hrChain → c_d.data.regs rg = c_q.data.regs rg := fun rg hH hSO hOw hHC => by
      rw [hFrIdx rg (hHubNotT1 rg hH)]; dsimp [c_br]
      exact (hHub_n rg hH hSO).trans (hFrHc rg (by simp [hHubNotT1 rg hH, hOw, hHC]))
    refine ⟨c_d, eBr.trans eIdx, hGD, hpc_d,
      (hFrIdx regOutLen (reg_ne_of_val (by fsp_val_tactic))).trans hOL_n,
      (hFrD regRetIdx (isHubSavedReg_regRetIdx hrChain 0) (reg_ne_of_val (by fsp_val_tactic))
        (reg_ne_of_val (by fsp_val_tactic)) (reg_ne_of_val (by fsp_val_tactic))).trans hRTQ,
      (hFrIdx (capReg 0) (reg_ne_of_val (by fsp_val_tactic))).trans (by dsimp [c_br]; rw [hC0_n, hCap0_hc]),
      (hFrIdx fcR1SavePh (reg_ne_of_val (by fsp_val_tactic))).trans hPh_n,
      hBW1,
      fun a hB hH => hMemOut a hH (by change outR + ws.length ≤ bankSz w at hOutEnd; rcases hB with h1 | h2 <;> [left; right] <;> omega),
      hFrD,
      by rw [hQ_d]; dsimp [c_br]; rw [hQ_n]; dsimp [c_hc, c_jp, c_ow]; rw [hq_r1p],
      by dsimp [c_br] at ht_d; rw [hAL_hc] at hT_n; dsimp [c_hc, c_jp, c_ow] at hT_n; omega⟩
  refine ⟨fun ans => Classical.choose (hPost ans), ?_, fun ans => (Classical.choose_spec (hPost ans)).2⟩
  rw [eR1p, eOw, eJp, eHc, hSimEq]
  exact bind_congr fun ans => congrArg (simulateQ (restrictAnsAt (spec := spec_out) ansOut))
    (Classical.choose_spec (hPost ans)).1

theorem flatR1GameRet_bankStep {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime basePC faultPC dispPC outR : ℕ}
    {r1DispPCs : List ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords) (hR1DispLen : r1DispPCs.length = 3)
    (hProg : ProgAt p basePC (flatR1GameRetCode w slotWords basePC
      (r1DispPCs[0]'(by omega)) (r1DispPCs[1]'(by omega)) (r1DispPCs[2]'(by omega)) faultPC))
    (ph : Fin 3) (hR1DispAt : r1DispPCs[ph.val]'(by omega) = dispPC)
    {rawQBits respBits fullBits : List Bool} {k : ℕ} {mem₀ : ℕ → ℕ}
    (c : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hPairFull : fullBits = rawQBits ++ respBits) (hNonEmpty : 1 ≤ fullBits.length)
    (hGInv : GlobalStateInv w c) (hpc : c.pc = basePC) (hPh : c.data.regs fcR1SavePh = ph.val)
    (hSO : c.data.regs fcR1SaveOut = bankSz w + outR) (hSR : c.data.regs fcR1SaveRet = k)
    (hSL : c.data.regs fcR1SaveQLen = rawQBits.length) (hAL : c.data.regs regALen = respBits.length)
    (hRawQ : unpackWords w c.data.mem (flatSlot w slotWords 2) rawQBits.length = rawQBits)
    (hResp : unpackWords w c.data.mem (c.data.regs regAPtr) respBits.length = respBits)
    (hMem1 : ∀ u < bankSz w, c.data.mem (bankSz w + u) = mem₀ u)
    (hIco : ∀ x ∈ Finset.Ico outR (outR + (packBits w fullBits).length), x < bankSz w)
    (hQLenSlot : wordsFor w rawQBits.length ≤ slotWords)
    (hRespGe : 2 * bankSz w ≤ c.data.regs regAPtr)
    (hRespEnd : c.data.regs regAPtr + wordsFor w respBits.length ≤ 4 * bankSz w)
    (hFitTot : Fits w (rawQBits.length + respBits.length))
    (hTime : c.time + (21 * (rawQBits.length + respBits.length) + 18) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = dispPC ∧
      c'.data.regs regOutLen = fullBits.length ∧ c'.data.regs regRetIdx = k ∧
      (∀ u < bankSz w, c'.data.mem (bankSz w + u) = writeWords mem₀ outR (packBits w fullBits) u) ∧
      (∀ a, a < bankSz w ∨ 2 * bankSz w ≤ a → c'.data.mem a = c.data.mem a) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (21 * (rawQBits.length + respBits.length) + 18) ∧
      ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
        rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
               regCur, regTmp1, regTmp2, regTmp3, regRetIdx] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hLenFull : fullBits.length = rawQBits.length + respBits.length := by rw [hPairFull, List.length_append]
  have hWsPos : 1 ≤ (packBits w fullBits).length := by
    rw [packBits_length hw0]
    cases hL : fullBits.length with
    | zero => omega
    | succ m => rw [wordsFor_succ hw0]; exact Nat.succ_pos _
  have hOutLt : outR < bankSz w := hIco outR (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
  have hOutEndWs := flatOutR_end_le_of_ico hOutLt hIco
  have hOutEnd : bankSz w + outR + wordsFor w (rawQBits.length + respBits.length) ≤ 2 * bankSz w := by
    rw [packBits_length hw0, hLenFull] at hOutEndWs; omega
  obtain ⟨c', eRet, hG', hpc', hOL', hRT', hmem', hq', ht', hFr'⟩ :=
    flatR1GameRetCode_exec (spec := spec) (maxTime := maxTime) G_geom hProg ph c hGInv hpc hPh
      (by rw [hSL]; exact hQLenSlot) hRespGe (by rw [hAL]; exact hRespEnd)
      (by rw [hSO, hSL, hAL]; exact hOutEnd) (by rw [hSL, hAL]; exact hFitTot)
      (by rw [hSL, hAL]; exact hTime)
  have hDispAt3 : ([r1DispPCs[0]'(by omega), r1DispPCs[1]'(by omega),
      r1DispPCs[2]'(by omega)][ph.val]'(by simp [ph.isLt])) = dispPC := by
    rcases ph with ⟨v, hv⟩
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl <;> simpa using hR1DispAt
  rw [hDispAt3] at hpc'; rw [hSL, hAL, hRawQ, hResp, ← hPairFull] at hOL' hmem'
  rw [hSO] at hmem'; rw [hSR] at hRT'; rw [hSL, hAL] at ht'
  refine ⟨c', eRet, hG', hpc', hOL', hRT',
    fun u hu => by rw [hmem']; exact fsp_bank_writeWords_mem_eq (by simp [hOutLt]) hIco hMem1 u hu,
    fun a ha => by rw [hmem']; exact writeWords_out _ (bankSz w + outR) _ a (by rcases ha with h1 | h2 <;> [left; right] <;> omega),
    hq', ht', hFr'⟩

/-! ## §5. Adversary Dispatch, Query Bridge/Return & Master Loop Combinator -/

private theorem advSysNodup {r_A : ℕ} :
    List.Nodup ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs rChain (flatRShift + r_A)))) := by
  simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
    not_or, not_false_eq_true, and_true, ← ne_eq]
  exact ⟨⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩,
    ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩, sysReg_ne (by decide)⟩

private theorem fAAdv_not_mem_advSys {r_A : ℕ} (j : Fin r_A) :
    fAAdv j ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs rChain (flatRShift + r_A)))) :=
  reg_not_mem_of_val (by fsp_val_tactic)

theorem progAt_advDisp_of_compileAdvUnit {r_A advBasePC advQBridgePC advHaltPC faultPC : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))} {p_A : RAMProgram r_A}
    (hProgAdv : ProgAt p advBasePC
      (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        advBasePC advQBridgePC advHaltPC faultPC p_A)) :
    ProgAt p (advDispBasePC advBasePC p_A)
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p_A).length) 0
        (advDispBasePC advBasePC p_A) (advDispLeaves (fAAdv (r_A := r_A)) advBasePC (advQuerySitesAux 0 p_A))) := by
  obtain ⟨_, hPDisp⟩ := ProgAt.split_append hProgAdv
  simpa [advDispBasePC, compileAdvBodyAux_length, compileQueryStubsAux_length,
    compileHaltStubs_length, Nat.add_assoc] using hPDisp

private theorem advHalt_aptr_lt {r_A w advLim : ℕ} {c_A : RAMCfg r_A}
    {c_h : RAMCfg (linkRegs rChain (flatRShift + r_A))} {ptr len : Fin r_A} {outBits : List Bool}
    (hw0 : 0 < w) (hAdvLim : advLim ≤ 15 * bankSz w)
    (hAPH : c_h.data.regs regAPtr = c_A.data.regs ptr)
    (hOutEq : outBits = unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len))
    (hIcoH : ∀ a ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)),
      a < advLim)
    (hPostH : ∃ y remB, BitCodec.decode (α := Bool) outBits = some (y, remB)) :
    c_h.data.regs regAPtr < 15 * bankSz w := by
  rw [hAPH]; obtain ⟨_, _, hDecB⟩ := hPostH
  have hLenPos : 0 < outBits.length := by cases outBits <;> simp [BitCodec.decode] at hDecB ⊢
  have hRegLenPos : 0 < c_A.data.regs len := by rw [hOutEq, unpackWords_length hw0] at hLenPos; exact hLenPos
  have hWPos : 0 < wordsFor w (c_A.data.regs len) := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]; exact Nat.div_pos (by omega) hw0
  have := hIcoH (c_A.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩); omega

theorem flatAdvQBridge_exec_pos_clean {ιG ιOut : Type}
    {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r₀ r_A w slotWords dstBank phaseVal maxTime basePC fuelZeroPC fuel advEnd fuelIdx phIdx : ℕ}
    {hFuelIdx : fuelIdx < 32} {hPhIdx : phIdx < 32}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords) (hAdvEnd : advEnd ≤ 3 * bankSz w)
    (hFuelNeSave : fuelIdx ≠ 10 ∧ fuelIdx ≠ 11 ∧ fuelIdx ≠ 12)
    (hPhNeSave : phIdx ≠ 10 ∧ phIdx ≠ 11 ∧ phIdx ≠ 12)
    (hPhNeFuel : phIdx ≠ fuelIdx) (hDstBank : dstBank + bankSz w ≤ 3 * bankSz w)
    (hProgQB : ProgAt p basePC
      (flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC
        (flatCtrl fuelIdx hFuelIdx) (flatCtrl phIdx hPhIdx)))
    {c_A : RAMCfg r_A} {ptr len outR _outLen : Fin r_A} {k : ℕ} {gq : G.Domain}
    {snap : RAMSnapshot r₀} {c₀ : RAMCfg r₀}
    {c_L c_q : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (hLoad : ramLoad w snap (BitCodec.encode gq) = some c₀)
    (hGQ : GlobalStateInv w c_q) (hpcQ : c_q.pc = basePC) (hmemQ : c_q.data.mem = c_L.data.mem)
    (hAPQ : c_q.data.regs regAPtr = c_A.data.regs ptr) (hALQ : c_q.data.regs regALen = c_A.data.regs len)
    (hAOQ : c_q.data.regs regAOut = c_A.data.regs outR) (hRTQ : c_q.data.regs regRetIdx = k)
    (hFrQ : ∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List _) → c_q.data.regs rg = c_L.data.regs rg)
    (hUnpLQ : unpackWords w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) =
      unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len))
    (hUnpEqG : unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = BitCodec.encode gq)
    (hLenEqG : c_A.data.regs len = (BitCodec.encode gq).length)
    (hFuelL : c_L.data.regs (flatCtrl fuelIdx hFuelIdx) = fuel + 1)
    (hFitFuel : Fits w fuel) (hFitPh : Fits w phaseVal)
    (hSrcEnd : c_A.data.regs ptr + wordsFor w (c_A.data.regs len) ≤ advEnd)
    (hQLenSlot : wordsFor w (c_A.data.regs len) ≤ slotWords)
    (hQLenBank : 1 + wordsFor w (c_A.data.regs len) ≤ bankSz w)
    (hFitQLen : Fits w (c_A.data.regs len))
    (hMemSnap : ∀ u < bankSz w, c_L.data.mem (dstBank + u) = snap.data.mem u)
    (hTime : c_q.time + (42 * c_A.data.regs len + 17) ≤ maxTime) :
    ∃ c_br : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec_out) w p maxTime c_q = ramExec (spec := spec_out) w p maxTime c_br ∧
      GlobalStateInv w c_br ∧ c_br.pc = basePC + 56 ∧
      c_br.data.regs (flatCtrl fuelIdx hFuelIdx) = fuel ∧
      c_br.data.regs fcAdvSaveOut = c_A.data.regs outR ∧
      c_br.data.regs fcAdvSaveRet = k ∧
      c_br.data.regs fcAdvSaveQLen = c_A.data.regs len ∧
      c_br.data.regs (flatCtrl phIdx hPhIdx) = phaseVal ∧
      c₀.data.regs = snap.data.regs ∧
      (∀ u < bankSz w, c_br.data.mem (dstBank + u) = c₀.data.mem u) ∧
      (∀ a, (a < dstBank ∨ (dstBank + bankSz w ≤ a ∧ a < flatSlot w slotWords 0) ∨
          flatSlot w slotWords 0 + slotWords ≤ a) → c_br.data.mem a = c_L.data.mem a) ∧
      unpackWords w c_br.data.mem (flatSlot w slotWords 0) (c_A.data.regs len) = BitCodec.encode gq ∧
      c_br.queries = c_q.queries ∧
      c_br.time ≤ c_q.time + (42 * c_A.data.regs len + 17) ∧
      (∀ ci (hci : ci < 32), ci ≠ fuelIdx → ci ≠ phIdx → ci ≠ 10 → ci ≠ 11 → ci ≠ 12 →
        c_br.data.regs (flatCtrl ci hci) = c_L.data.regs (flatCtrl ci hci)) ∧
      (∀ cls, c_br.data.regs (capReg cls) = c_L.data.regs (capReg cls)) ∧
      (∀ {r₁ : ℕ} (hr₁ : r₁ ≤ 256) (i : Fin r₁),
        c_br.data.regs (embFlatR1 hr₁ i) = c_L.data.regs (embFlatR1 hr₁ i)) ∧
      (∀ {r₂ : ℕ} (hr₂ : r₂ ≤ 256) (i : Fin r₂),
        c_br.data.regs (embFlatR2 hr₂ i) = c_L.data.regs (embFlatR2 hr₂ i)) ∧
      (∀ j : Fin r_A, c_br.data.regs (fAAdv j) = c_L.data.regs (fAAdv j)) ∧
      (∀ i : Fin rChain, c_br.data.regs (fR i) = c_L.data.regs (fR i)) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  obtain ⟨c_br, eBr, hGBr, hpcBr, hFuelBr, hSOBr, hSRBr, hSLBr, hPhBr, hmemBr, hqBr, htBr, hFrBr⟩ :=
    flatAdvQBridgeCode_exec_pos_at (spec := spec_out) (maxTime := maxTime) (fuel := fuel)
      G_geom hAdvEnd (flatCtrl_ne_sys fuelIdx hFuelIdx)
      ⟨flatCtrl_ne_flatCtrl hFuelIdx (by decide) hFuelNeSave.1,
       flatCtrl_ne_flatCtrl hFuelIdx (by decide) hFuelNeSave.2.1,
       flatCtrl_ne_flatCtrl hFuelIdx (by decide) hFuelNeSave.2.2⟩
      (flatCtrl_ne_sys phIdx hPhIdx)
      ⟨flatCtrl_ne_flatCtrl hPhIdx (by decide) hPhNeSave.1,
       flatCtrl_ne_flatCtrl hPhIdx (by decide) hPhNeSave.2.1,
       flatCtrl_ne_flatCtrl hPhIdx (by decide) hPhNeSave.2.2⟩
      (flatCtrl_ne_flatCtrl hPhIdx hFuelIdx hPhNeFuel)
      hDstBank hProgQB c_q hGQ hpcQ
      ((hFrQ (flatCtrl fuelIdx hFuelIdx) (reg_not_mem_of_val (by fsp_val_tactic))).trans hFuelL)
      hFitFuel hFitPh (by rw [hAPQ, hALQ]; exact hSrcEnd)
      (by rw [hALQ]; exact hQLenSlot) (by rw [hALQ]; exact hQLenBank)
      (by rw [hALQ]; exact hFitQLen) (by rw [hALQ]; exact hTime)
  have hQBitsEq : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) = BitCodec.encode gq := by
    rw [hmemQ, hAPQ, hALQ, hUnpLQ]; exact hUnpEqG
  rw [hQBitsEq] at hmemBr
  obtain ⟨_, _, _, hRegsC0, hMemC0⟩ := flatRamLoad_props hLoad
  have hLenB : 1 + wordsFor w (BitCodec.encode gq).length ≤ bankSz w := by rw [← hLenEqG]; exact hQLenBank
  have hLenS : wordsFor w (BitCodec.encode gq).length ≤ slotWords := by rw [← hLenEqG]; exact hQLenSlot
  have hS0G := flatSlot_ge_three_bank w slotWords 0
  refine ⟨c_br, eBr, hGBr, hpcBr, hFuelBr, hSOBr.trans hAOQ, hSRBr.trans hRTQ, hSLBr.trans hALQ, hPhBr,
    hRegsC0, ?_, ?_, ?_, hqBr, by rw [hALQ] at htBr; exact htBr,
    fun ci hci nF nP n10 n11 n12 => (hFrBr _ (reg_not_mem_of_val (by fsp_val_tactic))).trans (hFrQ _ (reg_not_mem_of_val (by fsp_val_tactic))),
    fun cls => (hFrBr _ (reg_not_mem_of_val (by fsp_val_tactic))).trans (hFrQ _ (reg_not_mem_of_val (by fsp_val_tactic))),
    fun hr₁ i => (hFrBr _ (reg_not_mem_of_val (by fsp_val_tactic))).trans (hFrQ _ (reg_not_mem_of_val (by fsp_val_tactic))),
    fun hr₂ i => (hFrBr _ (reg_not_mem_of_val (by fsp_val_tactic))).trans (hFrQ _ (reg_not_mem_of_val (by fsp_val_tactic))),
    fun j => (hFrBr _ (reg_not_mem_of_val (by fsp_val_tactic))).trans (hFrQ _ (reg_not_mem_of_val (by fsp_val_tactic))),
    fun i => (hFrBr _ (reg_not_mem_of_val (by fsp_val_tactic))).trans (hFrQ _ (reg_not_mem_of_val (by fsp_val_tactic)))⟩
  · intro u hu; rw [hmemBr, hMemC0]
    let ws0 := (BitCodec.encode gq).length :: packBits w (BitCodec.encode gq)
    by_cases hIn : u < ws0.length
    · rw [writeWords_in _ dstBank ws0 u hIn]; conv_rhs => rw [show u = 0 + u from (Nat.zero_add u).symm]
      rw [writeWords_in _ 0 ws0 u hIn]
    · rw [writeWords_out _ dstBank ws0 (dstBank + u) (Or.inr (by omega)),
        writeWords_out _ (flatSlot w slotWords 0) _ (dstBank + u) (Or.inl (by omega)),
        hmemQ, hMemSnap u hu, writeWords_out _ 0 ws0 u (Or.inr (by omega))]
  · intro a ha
    rw [hmemBr,
      writeWords_out _ dstBank _ a (by simp only [List.length_cons, packBits_length hw0]; rcases ha with h1 | ⟨h1, _⟩ | h1 <;> [left; right; right] <;> omega),
      writeWords_out _ (flatSlot w slotWords 0) _ a (by simp only [packBits_length hw0]; rcases ha with h1 | ⟨_, h2⟩ | h1 <;> [left; left; right] <;> omega),
      hmemQ]
  · rw [hLenEqG]
    refine (unpackWords_congr w (flatSlot w slotWords 0) (BitCodec.encode gq).length fun j hj => by
      rw [hmemBr]; exact writeWords_out _ dstBank _ _ (Or.inr (by simp only [List.length_cons, packBits_length hw0]; omega))).trans
      (unpackWords_writeWords_packBits hw0 _ _ _)

/-- Next adversary configuration after an oracle query step. -/
abbrev AdvQueryNextCfg {ιG : Type} {G : OracleSpec ιG} [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A : ℕ} (w : ℕ) (c_A : RAMCfg r_A) (ptr len outR outLen : Fin r_A)
    (gq : G.Domain) (ans : G.Range gq) : RAMCfg r_A :=
  let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
  let ws := packBits w bits
  { pc := c_A.pc + 1
    data := ⟨Function.update c_A.data.regs outLen bits.length, writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
    time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length
    queries := c_A.queries + 1
    touched := c_A.touched ∪
      Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
      Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }

theorem flatAdvQRet_disp_exec {ιG ιOut : Type}
    {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r_A w slotWords maxTime advBasePC advQRetPC advEnd : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))} {p_A : RAMProgram r_A}
    (G_geom : BankGeom w slotWords) (hAdvEnd : advEnd ≤ 3 * bankSz w)
    (hASitesFit : (advQuerySitesAux 0 p_A).length < 2 ^ w)
    (hProgQR : ProgAt p advQRetPC (flatAdvQRetCode w slotWords advQRetPC (advDispBasePC advBasePC p_A)))
    (hDispAdvProg : ProgAt p (advDispBasePC advBasePC p_A)
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p_A).length) 0
        (advDispBasePC advBasePC p_A) (advDispLeaves (fAAdv (r_A := r_A)) advBasePC (advQuerySitesAux 0 p_A))))
    {c_A : RAMCfg r_A} {ptr len outR outLen : Fin r_A} {k : ℕ}
    {gq : G.Domain} {ans : G.Range gq} {respBits : List Bool}
    {c_ex : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (hFitsA : RAMDataFits w c_A.data) (hkSite : k < (advQuerySitesAux 0 p_A).length)
    (hSiteEq : (advQuerySitesAux 0 p_A)[k]'hkSite = (c_A.pc, ptr, len, outR, outLen))
    (hPairEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ respBits)
    (hFitBits : Fits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')).length)
    (hOutIco : ∀ a ∈ Finset.Ico (c_A.data.regs outR)
      (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length),
      a < advEnd)
    (hPosQ : 0 < (BitCodec.encode gq).length)
    (hGEx : GlobalStateInv w c_ex) (hpcEx : c_ex.pc = advQRetPC)
    (hSO_ex : c_ex.data.regs fcAdvSaveOut = c_A.data.regs outR)
    (hSR_ex : c_ex.data.regs fcAdvSaveRet = k)
    (hSL_ex : c_ex.data.regs fcAdvSaveQLen = (BitCodec.encode gq).length)
    (hALEx : c_ex.data.regs regALen = respBits.length)
    (hQLenSlot : wordsFor w (BitCodec.encode gq).length ≤ slotWords)
    (hAPGeEx : advEnd ≤ c_ex.data.regs regAPtr)
    (hAPEndEx : c_ex.data.regs regAPtr + wordsFor w respBits.length ≤ 4 * bankSz w)
    (hSlot0Ex : unpackWords w c_ex.data.mem (flatSlot w slotWords 0) (BitCodec.encode gq).length =
      BitCodec.encode gq)
    (hRespEx : unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) respBits.length = respBits)
    (hAdvRegsEx : ∀ j : Fin r_A, c_ex.data.regs (fAAdv j) = c_A.data.regs j)
    (hMemAdvEx : ∀ u < advEnd, c_ex.data.mem u = c_A.data.mem u)
    (hTime : c_ex.time + (21 * ((BitCodec.encode gq).length + respBits.length) + 12) +
      (2 * advDispFuel (advQuerySitesAux 0 p_A).length + 2) ≤ maxTime) :
    let c_A' := AdvQueryNextCfg w c_A ptr len outR outLen gq ans
    ∃ c_next : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec_out) w p maxTime c_ex = ramExec (spec := spec_out) w p maxTime c_next ∧
      RAMDataFits w c_A'.data ∧ GlobalStateInv w c_next ∧
      c_next.pc = advBasePC + c_A'.pc ∧
      (∀ j : Fin r_A, c_next.data.regs (fAAdv j) = c_A'.data.regs j) ∧
      (∀ u < advEnd, c_next.data.mem u = c_A'.data.mem u) ∧
      (∀ a, advEnd ≤ a → c_next.data.mem a = c_ex.data.mem a) ∧
      (∀ rg, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
        regCur, regTmp1, regTmp2, regTmp3, regRetIdx, fAAdv outLen] : List _) →
        c_next.data.regs rg = c_ex.data.regs rg) ∧
      c_next.queries = c_ex.queries ∧
      c_next.time ≤ c_ex.time + (21 * ((BitCodec.encode gq).length + respBits.length) + 12) +
        (2 * advDispFuel (advQuerySitesAux 0 p_A).length + 2) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
  let ws := packBits w bits
  let c_A' := AdvQueryNextCfg w c_A ptr len outR outLen gq ans
  have hLenPair : bits.length = (BitCodec.encode gq).length + respBits.length := by
    dsimp only [bits]; rw [hPairEnc, List.length_append]
  have hWsLen : ws.length = wordsFor w ((BitCodec.encode gq).length + respBits.length) := by
    dsimp only [ws]; rw [packBits_length hw0, hLenPair]
  have hOutEnd : c_A.data.regs outR + wordsFor w ((BitCodec.encode gq).length + respBits.length) ≤ advEnd := by
    have hWPos : 1 ≤ wordsFor w ((BitCodec.encode gq).length + respBits.length) := by
      cases hL : (BitCodec.encode gq).length + respBits.length with
      | zero => omega
      | succ m => rw [wordsFor_succ hw0]; exact Nat.succ_pos _
    have hLast := hOutIco (c_A.data.regs outR + ws.length - 1)
      (Finset.mem_Ico.2 ⟨by rw [hWsLen]; omega, by rw [hWsLen]; omega⟩)
    rw [hWsLen] at hLast; omega
  obtain ⟨c_qr, eQR, hGQR, hpcQR, hSBQR, hRTQR, hmemQR, hqQR, htQR, hFrQR⟩ :=
    flatAdvQRetCode_exec_at (spec := spec_out) (maxTime := maxTime) G_geom hAdvEnd hProgQR
      c_ex hGEx hpcEx (by rw [hSL_ex]; exact hQLenSlot) hAPGeEx (by rw [hALEx]; exact hAPEndEx)
      (by rw [hSO_ex, hSL_ex, hALEx]; exact hOutEnd)
      (by rw [hSL_ex, hALEx, ← hLenPair]; exact hFitBits) (by rw [hSL_ex, hALEx]; omega)
  rw [hSL_ex, hALEx, hSlot0Ex, hRespEx, ← hPairEnc] at hSBQR hmemQR
  rw [hSO_ex] at hmemQR; rw [hSR_ex] at hRTQR
  have hLeafK : (advDispLeaves (fAAdv (r_A := r_A)) advBasePC (advQuerySitesAux 0 p_A))[k]'(by
      simp [advDispLeaves, hkSite]) = (fAAdv outLen, advBasePC + c_A.pc + 1) := by
    simp [advDispLeaves, List.getElem_map, hSiteEq]
  obtain ⟨c_next, eDisp, hpcN, hmemN, hqN, htcN, htN, hOLN, hFrN⟩ :=
    binTreeAux_exec (spec := spec_out) (w := w) (maxTime := maxTime)
      regRetIdx regTmp1 regSrcB (sysReg_ne (by decide)) (sysReg_ne (by decide))
      (advDispFuel (advQuerySitesAux 0 p_A).length) 0 (advDispBasePC advBasePC p_A)
      (advDispLeaves (fAAdv (r_A := r_A)) advBasePC (advQuerySitesAux 0 p_A))
      k (by simp [advDispLeaves, hkSite])
      (by simp [advDispLeaves]; exact le_two_pow_advDispFuel _)
      (by unfold Fits; simp only [advDispLeaves, List.length_map, Nat.zero_add]; exact hASitesFit)
      hDispAdvProg c_qr hpcQR (by simpa using hRTQR) (by rw [hSL_ex, hALEx] at htQR; omega)
  rw [hLeafK] at hpcN hOLN hFrN; dsimp only at hpcN hOLN hFrN
  have hFitsA' : RAMDataFits w c_A'.data :=
    ⟨fun j => by
        by_cases hj : j = outLen
        · subst hj; simpa [c_A', AdvQueryNextCfg, Fits] using hFitBits
        · simp [c_A', hj, hFitsA.1 j],
     writeWords_packBits_lt hFitsA.2 _ _⟩
  have hGN := fsp_mkGInv_frame (W := [regTmp1, fAAdv outLen]) hGQR
    (fun rg h => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; exact hFrN rg h.1 h.2)
    (reg_not_mem_of_val (by fsp_val_tactic)) (reg_not_mem_of_val (by fsp_val_tactic))
    (reg_not_mem_of_val (by fsp_val_tactic)) (fun _ => reg_not_mem_of_val (by fsp_val_tactic))
    (fun a => by rw [hmemN]; exact hGQR.hMemFits a) (fun a ha => by rw [htcN] at ha; exact hGQR.hTouched a ha)
  refine ⟨c_next, eQR.trans eDisp, hFitsA', hGN, by dsimp [c_A', AdvQueryNextCfg]; omega, ?_, ?_, ?_, ?_,
    hqN.trans hqQR, by rw [hSL_ex, hALEx] at htQR; omega⟩
  · intro j
    by_cases hj : j = outLen
    · subst hj; simpa [c_A', AdvQueryNextCfg, bits] using hOLN.trans hSBQR
    · simp only [Function.update_of_ne hj]
      exact (hFrN (fAAdv j) (fAAdv_ne_sysReg j 16 (by decide)) (fAAdv_injective.ne hj)).trans
        ((hFrQR (fAAdv j) (reg_not_mem_of_val (by fsp_val_tactic))).trans (hAdvRegsEx j))
  · intro u hu; rw [hmemN, hmemQR]
    by_cases hIn : c_A.data.regs outR ≤ u ∧ u < c_A.data.regs outR + ws.length
    · have hj : u - c_A.data.regs outR < ws.length := by omega
      have h1 := writeWords_in c_ex.data.mem (c_A.data.regs outR) ws (u - c_A.data.regs outR) hj
      have h2 := writeWords_in c_A.data.mem (c_A.data.regs outR) ws (u - c_A.data.regs outR) hj
      simpa [c_A', AdvQueryNextCfg, show c_A.data.regs outR + (u - c_A.data.regs outR) = u by omega] using h1.trans h2.symm
    · dsimp only [c_A', AdvQueryNextCfg]
      rw [writeWords_out c_ex.data.mem (c_A.data.regs outR) ws u (by omega),
        writeWords_out c_A.data.mem (c_A.data.regs outR) ws u (by omega)]
      exact hMemAdvEx u hu
  · intro a ha; rw [hmemN, hmemQR]
    exact writeWords_out _ (c_A.data.regs outR) _ a (Or.inr (by rw [packBits_length hw0, hLenPair]; omega))
  · intro rg hrg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩
    exact (hFrN rg n8 n12).trans (hFrQR rg (by simp [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11]))

/-- Shared adversary-loop invariant and coupling statement used by `flatAdvLoop_exec_gen`. -/
abbrev AdvLoopStep {ιG ιOut : Type} (G : OracleSpec ιG) (spec_out : OracleSpec ιOut)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    (ansOut : spec_out.Domain → ℕ) (clsP : Fin 4 → spec_out.Domain → Bool)
    {r_A K : ℕ} (w T_A Q_A Sp_A n_A maxTime advBasePC advLim : ℕ)
    (ans_A : G.Domain → ℕ) (p : RAMProgram (linkRegs rChain (flatRShift + r_A)))
    (p_A : RAMProgram r_A) (kindOf : G.Domain → Fin K) {σ β : Type}
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop)
    (ExtraInv : σ → (Fin K → ℕ) → ℕ → ℕ → RAMCfg r_A →
      RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop)
    (RHS : ℕ → RAMCfg r_A → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (fuel : ℕ) : Prop :=
  ∀ (s : σ) (rem : Fin K → ℕ) (cap0 cap1 : ℕ) (c_A : RAMCfg r_A)
    (c_L : RAMCfg (linkRegs rChain (flatRShift + r_A))),
    RAMDataFits w c_A.data →
    ramRunHaltsAt G w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < advLim)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c_A →
    ramCanonQueriesWhere G w
      (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
      p_A T_A ans_A fuel c_A →
    RAMKindBudgetAt G w p_A T_A ans_A kindOf fuel rem c_A →
    GlobalStateInv w c_L → c_L.pc = advBasePC + c_A.pc →
    (∀ j : Fin r_A, c_L.data.regs (fAAdv j) = c_A.data.regs j) →
    (∀ u < advLim, c_L.data.mem u = c_A.data.mem u) →
    ExtraInv s rem cap0 cap1 c_A c_L →
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_L))
      (RHS fuel c_A s)

theorem flatAdvLoop_exec_gen {ιG ιOut : Type}
    {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {clsP : Fin 4 → spec_out.Domain → Bool}
    {r_A K w slotWords T_A Q_A Sp_A n_A maxTime advBasePC advQBridgePC advHaltPC faultPC advLim : ℕ}
    {ans_A : G.Domain → ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))} {p_A : RAMProgram r_A}
    {kindOf : G.Domain → Fin K} {σ β : Type}
    (G_geom : BankGeom w slotWords) (hAdvLim : advLim ≤ 15 * bankSz w)
    (hLawG : LawfulBitCodec G.Domain) (hASitesFit : (advQuerySitesAux 0 p_A).length < 2 ^ w)
    (hGameQPos : ∀ gq : G.Domain, 0 < (BitCodec.encode gq).length)
    (hProgAdv : ProgAt p advBasePC
      (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        advBasePC advQBridgePC advHaltPC faultPC p_A))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop)
    (ExtraInv : σ → (Fin K → ℕ) → ℕ → ℕ → RAMCfg r_A →
      RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop)
    (RHS : ℕ → RAMCfg r_A → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (hDetBudget : ∀ {s rem cap0 cap1 c_A c_L} {c_A' : RAMCfg r_A},
      ExtraInv s rem cap0 cap1 c_A c_L → c_A'.time ≤ T_A → c_A.time ≤ c_A'.time →
      c_A'.queries = c_A.queries → c_L.time + (c_A'.time - c_A.time) ≤ maxTime)
    (hRandBudget : ∀ {s rem cap0 cap1 c_A c_L},
      ExtraInv s rem cap0 cap1 c_A c_L → c_A.time < T_A → c_L.time + 1 ≤ maxTime)
    (hHaltBudget : ∀ {s rem cap0 cap1 c_A c_L},
      ExtraInv s rem cap0 cap1 c_A c_L → c_L.time + 4 ≤ maxTime)
    (hQueryBudget : ∀ {s rem cap0 cap1 c_A c_L},
      ExtraInv s rem cap0 cap1 c_A c_L → c_L.time + 6 ≤ maxTime)
    (hExtraStep : ∀ {s rem cap0 cap1 c_A c_L} {c_A' : RAMCfg r_A}
      {c_L' : RAMCfg (linkRegs rChain (flatRShift + r_A))},
      ExtraInv s rem cap0 cap1 c_A c_L → c_A.time ≤ c_A'.time → c_A'.time ≤ T_A →
      c_A'.queries = c_A.queries →
      (∀ rg, (∀ j : Fin r_A, rg ≠ fAAdv j) → c_L'.data.regs rg = c_L.data.regs rg) →
      (∀ a, advLim ≤ a → c_L'.data.mem a = c_L.data.mem a) →
      c_L'.queries = c_L.queries → c_L'.time ≤ c_L.time + (c_A'.time - c_A.time) →
      ExtraInv s rem cap0 cap1 c_A' c_L')
    (hRHS_det : ∀ {f : ℕ} {c_A c_A' : RAMCfg r_A} {s : σ},
      (∀ ptr len o ol, p_A[c_A.pc]? ≠ some (.query ptr len o ol)) →
      ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.next c_A') →
      RHS (f + 1) c_A s = RHS f c_A' s)
    (hRHS_rand : ∀ {f : ℕ} {c_A : RAMCfg r_A} {s : σ} {bnd : ℕ}
      {c_A_next : Fin (bnd + 1) → RAMCfg r_A} {d rs : Fin r_A},
      p_A[c_A.pc]? = some (.rand d rs) → bnd = c_A.data.regs rs →
      ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
        ((OracleSpec.query (spec := unifSpec + G) (.inl bnd) :
          OracleComp (unifSpec + G) (Fin (bnd + 1))) >>= fun v => pure (.next (c_A_next v))) →
      RHS (f + 1) c_A s =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl bnd) :
          OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (bnd + 1))) >>=
          fun v => RHS f (c_A_next v) s))
    (hOnHalt : ∀ (f : ℕ) (s : σ) (rem : Fin K → ℕ) (cap0 cap1 : ℕ)
      (c_A : RAMCfg r_A) (c_L c_h : RAMCfg (linkRegs rChain (flatRShift + r_A)))
      (ptr len : Fin r_A) (outBits : List Bool) (c_A' : RAMCfg r_A),
      RAMDataFits w c_A.data → ExtraInv s rem cap0 cap1 c_A c_L →
      GlobalStateInv w c_L → GlobalStateInv w c_h →
      c_A.time ≤ T_A → c_A.queries ≤ Q_A → p_A[c_A.pc]? = some (.halt ptr len) →
      ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.halt outBits c_A') →
      outBits = unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len) →
      unpackWords w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen) = outBits →
      c_h.pc = advHaltPC → c_h.data.mem = c_L.data.mem → c_h.queries = c_L.queries →
      c_h.time ≤ c_L.time + 4 → c_h.data.regs regAPtr = c_A.data.regs ptr →
      c_h.data.regs regALen = c_A.data.regs len → c_h.data.regs regAPtr < 15 * bankSz w →
      (∀ rg, rg ∉ ([regAPtr, regALen] : List _) → c_h.data.regs rg = c_L.data.regs rg) →
      (∀ j : Fin r_A, c_L.data.regs (fAAdv j) = c_A.data.regs j) →
      (∀ u < advLim, c_L.data.mem u = c_A.data.mem u) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_h))
        (RHS (f + 1) c_A s))
    (hOnQuery : ∀ (f : ℕ),
      AdvLoopStep G spec_out ansOut clsP w T_A Q_A Sp_A n_A maxTime advBasePC advLim ans_A p p_A kindOf Rel_final ExtraInv RHS f →
      ∀ (s : σ) (rem : Fin K → ℕ) (cap0 cap1 : ℕ)
      (c_A : RAMCfg r_A) (c_L c_q : RAMCfg (linkRegs rChain (flatRShift + r_A)))
      (ptr len outR outLen : Fin r_A) (k : ℕ) (gq : G.Domain) (remQ : List Bool),
      RAMDataFits w c_A.data → ExtraInv s rem cap0 cap1 c_A c_L →
      GlobalStateInv w c_L → GlobalStateInv w c_q →
      c_A.time ≤ T_A → c_A.queries ≤ Q_A → p_A[c_A.pc]? = some (.query ptr len outR outLen) →
      (∃ hk : k < (advQuerySitesAux 0 p_A).length,
        (advQuerySitesAux 0 p_A)[k]'hk = (c_A.pc, ptr, len, outR, outLen)) →
      c_A.queries + 1 ≤ Q_A → c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A →
      Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) →
      (∀ a ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)), a < advLim) →
      unpackWords w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) =
        unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len) →
      BitCodec.decode (α := G.Domain)
        (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, remQ) →
      c_A.data.regs len ≤ n_A →
      unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = BitCodec.encode gq →
      c_A.data.regs len = (BitCodec.encode gq).length →
      0 < rem (kindOf gq) → c_A.data.regs ptr + wordsFor w (c_A.data.regs len) ≤ advLim →
      (∀ ans : G.Range gq, ShortAnsAt G ans_A gq ans →
        let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
        let wsB := packBits w bits
        let c_A' := AdvQueryNextCfg w c_A ptr len outR outLen gq ans
        Fits w bits.length ∧ Fits w (c_A.data.regs outR + wsB.length) ∧ c_A'.time ≤ T_A ∧
        (∀ a ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + wsB.length), a < advLim) ∧
        ramRunHaltsAt G w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < advLim)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) f c_A' ∧
        ramCanonQueriesWhere G w
          (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q) p_A T_A ans_A f c_A' ∧
        RAMKindBudgetAt G w p_A T_A ans_A kindOf f
          (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) c_A') →
      c_q.pc = advQBridgePC → c_q.data.mem = c_L.data.mem → c_q.queries = c_L.queries →
      c_q.time ≤ c_L.time + 6 → c_q.data.regs regAPtr = c_A.data.regs ptr →
      c_q.data.regs regALen = c_A.data.regs len → c_q.data.regs regAOut = c_A.data.regs outR →
      c_q.data.regs regRetIdx = k →
      (∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List _) → c_q.data.regs rg = c_L.data.regs rg) →
      (∀ j : Fin r_A, c_L.data.regs (fAAdv j) = c_A.data.regs j) →
      (∀ u < advLim, c_L.data.mem u = c_A.data.mem u) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_q))
        (RHS (f + 1) c_A s)) :
    ∀ fuelA, AdvLoopStep G spec_out ansOut clsP w T_A Q_A Sp_A n_A maxTime advBasePC advLim ans_A p p_A kindOf Rel_final ExtraInv RHS fuelA := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hMkGAdv : ∀ {c_L c_L' : RAMCfg (linkRegs rChain (flatRShift + r_A))},
      GlobalStateInv w c_L → (∀ rg, (∀ j : Fin r_A, rg ≠ fAAdv j) → c_L'.data.regs rg = c_L.data.regs rg) →
      (∀ a, c_L'.data.mem a < 2 ^ w) → (∀ a ∈ c_L'.touched, a < 15 * bankSz w) →
      GlobalStateInv w c_L' := fun hGL hFr hM hTc =>
    ⟨(hFr regZero fun j => (fAAdv_ne_sysReg j 0 (by decide)).symm).trans hGL.hZero,
     (hFr regOne fun j => (fAAdv_ne_sysReg j 1 (by decide)).symm).trans hGL.hOne,
     (hFr regW fun j => (fAAdv_ne_sysReg j 2 (by decide)).symm).trans hGL.hW,
     hM, hTc, fun cls => by rw [hFr (capReg cls) fun j => (fAAdv_ne_capReg j cls).symm]; exact hGL.hCapsFit cls⟩
  intro fuelA
  induction fuelA with
  | zero => intro _ _ _ _ _ _ _ hH; exact False.elim hH
  | succ f ih =>
      intro s rem cap0 cap1 c_A c_L hFitsA hHaltsA hCanonA hKindA hGL hpcL hAdvRegs hMem0 hExtra
      have hTA : c_A.time ≤ T_A := hHaltsA.1
      have hQA : c_A.queries ≤ Q_A := hHaltsA.2.1
      cases adv_step_classify_at G spec_out (maxTime_L := maxTime) (fAAdv (r_A := r_A)) fAAdv_injective
        regAPtr regALen regAOut regRetIdx regTmp1 regSrcB advSysNodup fAAdv_not_mem_advSys
        hProgAdv hHaltsA hpcL hAdvRegs hMem0 with
      | detStep c_A' hSW hH' htA' hqA' hExecL =>
          have hNoQ := not_query_of_ramStepWithin_pure_fl hSW
          have hFitsA' := ramDataFits_of_stepWithin_next_fl hFitsA (by rw [hSW]; exact Set.mem_singleton _)
          have hTA' : c_A'.time ≤ T_A := by cases f with | zero => exact False.elim hH' | succ _ => exact hH'.1
          obtain ⟨c_L', eL, hpcL', hAdv', hFrL', hMem0', hMemOut', htL', hqL', htcL'⟩ :=
            hExecL (by have := hDetBudget hExtra hTA' (by omega) hqA'; omega)
          have hCanonA' := hCanonA.2 (.next c_A') (by rw [hSW]; simp [supportAnsAt])
          have hKindA' : RAMKindBudgetAt G w p_A T_A ans_A kindOf f rem c_A' := by
            unfold RAMKindBudgetAt at hKindA; split at hKindA
            · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
            · exact hKindA c_A' (by rw [hSW]; exact Set.mem_singleton _)
          have hGL' := hMkGAdv hGL hFrL'
            (fun a => if ha : a < advLim then hMem0' a ha ▸ hFitsA'.2 a else hMemOut' a (by omega) ▸ hGL.hMemFits a)
            (fun a ha => (Finset.mem_union.1 (htcL' ha)).elim (hGL.hTouched a) (fun hB => by rw [Finset.mem_Ico] at hB; omega))
          rw [eL, hRHS_det hNoQ hSW]
          exact ih s rem cap0 cap1 c_A' c_L' hFitsA' hH' hCanonA' hKindA' hGL' hpcL' hAdv' hMem0'
            (hExtraStep hExtra (by omega) hTA' hqA' hFrL' hMemOut' hqL' (by omega))
      | randStep d rs c_A_next hpR _ hSW hH_next htq_next hExecL =>
          have hNoQ : ∀ ptr len o ol, p_A[c_A.pc]? ≠ some (.query ptr len o ol) :=
            fun _ _ _ _ hpQ => by rw [hpR] at hpQ; cases hpQ
          have hTA_lt : c_A.time < T_A := by
            have h0 : Fin (c_A.data.regs rs + 1) := ⟨0, Nat.succ_pos _⟩
            have hTAv : (c_A_next h0).time ≤ T_A := by
              cases f with | zero => exact False.elim (hH_next h0) | succ _ => exact (hH_next h0).1
            have := (htq_next h0).1; omega
          obtain ⟨c_L_next, eL, hNextL⟩ := hExecL (hRandBudget hExtra hTA_lt)
          rw [eL, hRHS_rand hpR rfl hSW, simulateQ_bind]
          simp only [restrictAnsAt, simulateQ_spec_query]
          refine CoupPureQB.query_inl (c_A.data.regs rs) (by simp [liftPred]) (by simp [liftPred]) _ _ fun v => ?_
          obtain ⟨hpcV, hAdvV, hFrV, hMemV, htV, hqV, htcV⟩ := hNextL v
          have hMemSupV : RAMStep.next (c_A_next v) ∈
              support (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A) := by
            rw [hSW]; exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp, by simp⟩
          have hMemEqV := mem_eq_of_rand_stepWithin_fl hpR hMemSupV
          have hFitsAV := ramDataFits_of_stepWithin_next_fl hFitsA hMemSupV
          have hTAv : (c_A_next v).time ≤ T_A := by
            cases f with | zero => exact False.elim (hH_next v) | succ _ => exact (hH_next v).1
          have hCanonAV := hCanonA.2 (.next (c_A_next v)) (by
            rw [hSW]; unfold supportAnsAt; rw [simulateQ_bind]
            exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp [restrictAnsAt], by simp⟩)
          have hKindAV : RAMKindBudgetAt G w p_A T_A ans_A kindOf f rem (c_A_next v) := by
            unfold RAMKindBudgetAt at hKindA; split at hKindA
            · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
            · exact hKindA (c_A_next v) hMemSupV
          have hGLV := hMkGAdv hGL hFrV (fun a => hMemV ▸ hGL.hMemFits a) (fun a ha => hGL.hTouched a (htcV ▸ ha))
          have hTQ := htq_next v
          exact ih s rem cap0 cap1 (c_A_next v) (c_L_next v) hFitsAV (hH_next v) hCanonAV hKindAV
            hGLV hpcV hAdvV (fun u hu => by rw [hMemV, hMemEqV]; exact hMem0 u hu)
            (hExtraStep hExtra (by omega) hTAv hTQ.2 hFrV (fun _ _ => by rw [hMemV]) hqV (by omega))
      | haltSite ptr len outBits c_A' hpH hSW hOutEq hUnpL _ _ hIcoH hPostH hExecH =>
          obtain ⟨c_h, eH, hpcH, hmemH, hqH, htcH, htH, hAPH, hALH, hFrH⟩ := hExecH (hHaltBudget hExtra)
          have hGH := fsp_mkGInv_frame (W := [regAPtr, regALen]) hGL hFrH
            (reg_not_mem_of_val (by fsp_val_tactic)) (reg_not_mem_of_val (by fsp_val_tactic))
            (reg_not_mem_of_val (by fsp_val_tactic)) (fun _ => reg_not_mem_of_val (by fsp_val_tactic))
            (fun a => hmemH ▸ hGL.hMemFits a) (fun a ha => hGL.hTouched a (htcH ▸ ha))
          rw [eH]
          exact hOnHalt f s rem cap0 cap1 c_A c_L c_h ptr len outBits c_A' hFitsA hExtra hGL hGH
            hTA hQA hpH hSW hOutEq (by rw [hmemH, hAPH, hALH]; exact hUnpL) hpcH hmemH hqH htH
            hAPH hALH (advHalt_aptr_lt hw0 hAdvLim hAPH hOutEq hIcoH hPostH) hFrH hAdvRegs hMem0
      | querySite ptr len outR outLen k gq remQ hpQ hSiteEx hQA1 hPreT hFitQ hIcoQ hUnpLQ hDecQ
          hAnsA hExecQ =>
          obtain ⟨hkSite, hSiteEq⟩ := hSiteEx
          obtain ⟨hLenLeA, hUnpEqG, _, hCanonNext⟩ := ramCanonQueriesAt_at_query hLawG hCanonA hpQ hPreT hFitQ hDecQ
          have hKindStep := hKindA
          unfold RAMKindBudgetAt at hKindStep
          simp only [hpQ, hPreT, hFitQ, hDecQ, ↓reduceIte] at hKindStep
          obtain ⟨hRemPos, hKindNext⟩ := hKindStep
          have hLenEqG : c_A.data.regs len = (BitCodec.encode gq).length := by
            have h1 := unpackWords_length hw0 c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
            rw [hUnpEqG] at h1; exact h1.symm
          have hSrcEndQ : c_A.data.regs ptr + wordsFor w (c_A.data.regs len) ≤ advLim := by
            have hLenPos : 0 < c_A.data.regs len := by rw [hLenEqG]; exact hGameQPos gq
            have hWPos : 0 < wordsFor w (c_A.data.regs len) := by
              unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]; exact Nat.div_pos (by omega) hw0
            have := hIcoQ (c_A.data.regs ptr + wordsFor w (c_A.data.regs len) - 1)
              (Finset.mem_Ico.2 ⟨by omega, by omega⟩); omega
          obtain ⟨c_q, eQStub, hpcQ, hmemQ, hqQ, htcQ, htQ, hAPQ, hALQ, hAOQ, hRTQ, hFrQ⟩ :=
            hExecQ (lt_trans hkSite hASitesFit) (hQueryBudget hExtra)
          have hGQ := fsp_mkGInv_frame (W := [regAPtr, regALen, regAOut, regRetIdx]) hGL hFrQ
            (reg_not_mem_of_val (by fsp_val_tactic)) (reg_not_mem_of_val (by fsp_val_tactic))
            (reg_not_mem_of_val (by fsp_val_tactic)) (fun _ => reg_not_mem_of_val (by fsp_val_tactic))
            (fun a => hmemQ ▸ hGL.hMemFits a) (fun a ha => hGL.hTouched a (htcQ ▸ ha))
          rw [eQStub]
          exact hOnQuery f ih s rem cap0 cap1 c_A c_L c_q ptr len outR outLen k gq remQ
            hFitsA hExtra hGL hGQ hTA hQA hpQ ⟨hkSite, hSiteEq⟩ hQA1 hPreT hFitQ hIcoQ hUnpLQ
            hDecQ hLenLeA hUnpEqG hLenEqG hRemPos hSrcEndQ
            (fun ans hSh => by
              obtain ⟨hF1, hF2, hTA', hOutIco, hH'⟩ := hAnsA ans hSh
              exact ⟨hF1, hF2, hTA', hOutIco, hH', hCanonNext ans hSh hF1 hF2 hTA',
                hKindNext ans hSh hF1 hF2 hTA'⟩)
            hpcQ hmemQ hqQ htQ hAPQ hALQ hAOQ hRTQ hFrQ hAdvRegs hMem0

end Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop
