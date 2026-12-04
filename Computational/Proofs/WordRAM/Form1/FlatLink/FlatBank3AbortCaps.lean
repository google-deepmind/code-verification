/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore -- proof-setup: allow-public-import FB3AParams, FB3ACapCls, fb3aCapPred appear in public signatures
import Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Unconditional Syntactic 6-Cap `QueryBounded` & `AllGameQueriesFit` (`FlatBank3AbortCaps`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Establishes the unconditional syntactic `CfgQueryBudget` across all 6 query classes
(`mp`, `tot`, `ro`, `send`, `recv`, `on`) and unconditional `AllGameQueriesFit P.n_ki` on
`FB3AParams.prog`, culminating in `FB3AParams.queryBounded_and_fit_prog`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCaps

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits OracleRAMTransducer RAMBinOp RAMCfg
  RAMCond RAMData RAMInstr RAMMacros RAMProgram RAMSnapshot RAMStep evalOracleRAM ramInstrPreCost
  ramLoad ramRunPhase ramRunWithin ramStep ramStepWithin unpackWords)
open _root_.SignalPqxdh (KeyIndAdversary KeyIndQuery QueryBounded QueryBudget Setup isGameQuery
  isKeyIndOnlineQuery isKeyIndRecvQuery isKeyIndRoQuery isKeyIndSendQuery keyIndSpec primImpl)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle simMPrimAdv)
open Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit (AllQ allQ_bind allQ_liftM_probComp
  allQ_query allQ_query_bind_iff allQ_simulateQ)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (CfgQueryBudget ProgAt ProgAt.split_append
  binTreeAux isQueryBoundP_evalOracleRAM_of_cfgBudget liftPred)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (concatPackToACode fA fR fR_injective
  linkRegs queryAddrPre queryAddrPre_length ramLoadAtBankCode regALen regAOut regAPtr regBank
  regBankSz regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2
  regTmp3 regW regZero relocHaltCode streamAppendCode sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR
  unpackWords_getElem unpackWords_length)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed advDispBasePC
  advDispFuel advHaltSitesAux advQuerySitesAux binTreeAux_progAllowed compileAdvUnit
  compileAdvUnit_progAllowed concatPackToACode_progAllowed progAllowed_append progAllowed_cons
  progAllowed_nil ramLoadAtBankCode_progAllowed streamAppendCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (compileCallHStub compileCallHStubsAux
  compileCallQStub compileCallQStubsAux extractBoolBitCode idxTableCode idxTableCode_progAllowed
  loadBoolAtBankCode qRouter2Code regHubCaller wordShiftLeft1Code wordShiftRight1PackCode)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz embStage hrChain rChain
  regAdvSaveOut regAdvSaveQLen regAdvSaveRet sBit sFuel1 sSaveOut sSavePh sSaveQLen sSaveRet)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callDispLeaves2 callOff2
  compileCallBodyAux2 compileCallInstr2 relocCallDispPC2 relocCallUnit2)
open Computational.Proofs.WordRAM.Link.BankedChainStages (sBank stagePhaseRouterCode)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (FB3ACapCls FB3AParams
  MPrimBlock decodeEncodeLenLe_keyIndQuery fb3aCapPred fb3aJ0 fb3aJ1 fbBhTot fbCapOn fbCapR1Mp
  fbCapR2Mp fbCapRecv fbCapRo fbCapSend fbCapTot fbKindCnt0 fbKindCnt1 fbKindGuardCode fbMaxKiLen
  isAnyProtectedReg isAnyProtectedReg_fA isAnyProtectedReg_fR_of_range isAnyProtectedReg_sys_of_ge3
  isCapGuardReg isGuardConstReg kiCapHubCore kiSubCls ki_mask_classify mprimGuardQueryCode
  mprimGuardQueryCode_length r2MPrimBlocksAux r2MPrimBlocksAux_mem_bounds relocR2Body
  relocR2BodyAux relocR2BodyLen relocR2Body_length relocR2Disp relocR2DispLeaves relocR2DispPC
  relocR2Instr relocR2InstrLen relocR2InstrLen_pos relocR2Instr_length relocR2QueryCode
  relocR2Target relocR2Unit relocR2UnitLen)

/-! ## §1. Local Step Inversion & Bit-0 Sum Decode -/

section StepHelpers

private def evalCond {r : ℕ} : RAMCond r → (Fin r → ℕ) → Bool
  | .eq i j, regs => decide (regs i = regs j)
  | .lt i j, regs => decide (regs i < regs j)

private theorem next_of_ramStepWithin {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {instr : RAMInstr r}
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c))
    (hp : p[c.pc]? = some instr) :
    match instr with
    | .const d v => Fits w v ∧ c'.pc = c.pc + 1 ∧ c'.data = c.data.set d v
    | .copy d s => c'.pc = c.pc + 1 ∧ c'.data = c.data.set d (c.data.regs s)
    | .bin op d i j =>
        Fits w (op.eval (c.data.regs i) (c.data.regs j)) ∧
        c'.pc = c.pc + 1 ∧ c'.data = c.data.set d (op.eval (c.data.regs i) (c.data.regs j))
    | .load d a =>
        c'.pc = c.pc + 1 ∧ c'.data = c.data.set d (c.data.mem (c.data.regs a))
    | .store a s =>
        c'.pc = c.pc + 1 ∧ c'.data.regs = c.data.regs ∧
        c'.data.mem = Function.update c.data.mem (c.data.regs a) (c.data.regs s)
    | .jump t => c'.pc = t ∧ c'.data = c.data
    | .branch cnd t =>
        c'.pc = (if evalCond cnd c.data.regs then t else c.pc + 1) ∧ c'.data = c.data
    | .rand d _ => ∃ v, Fits w v ∧ c'.pc = c.pc + 1 ∧ c'.data = c.data.set d v
    | .query ptr len _ outLen =>
        ∃ q rem nBits m',
          BitCodec.decode (α := spec.Domain)
            (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem) ∧
          c'.pc = c.pc + 1 ∧
          c'.data = ⟨Function.update c.data.regs outLen nBits, m'⟩
    | .macro _ _ _ _ _ => False
    | .halt _ _ => False := by
  unfold ramStepWithin at hst; simp only [hp] at hst
  split_ifs at hst with hpre
  · rw [mem_support_bind_iff] at hst
    obtain ⟨s, hs0, hs1⟩ := hst
    unfold ramStep at hs0; rw [hp] at hs0
    cases instr with
    | const d v | bin op d i j =>
        dsimp only at hs0 ⊢
        split_ifs at hs0 with hF
        · simp only [support_pure, Set.mem_singleton_iff] at hs0; subst hs0
          dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
          cases hs1; exact ⟨hF, rfl, rfl⟩
        · simp at hs0; subst hs0; simp at hs1
    | copy d src | load d a | jump t =>
        dsimp only at hs0 ⊢
        simp only [support_pure, Set.mem_singleton_iff] at hs0; subst hs0
        dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
        cases hs1; exact ⟨rfl, rfl⟩
    | store a src =>
        dsimp only at hs0 ⊢
        simp only [support_pure, Set.mem_singleton_iff] at hs0; subst hs0
        dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
        cases hs1; exact ⟨rfl, rfl, rfl⟩
    | branch cnd t =>
        cases cnd <;> {
          dsimp only [evalCond] at hs0 ⊢
          split_ifs at hs0 with hcnd <;> {
            simp only [support_pure, Set.mem_singleton_iff] at hs0; subst hs0
            dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
            cases hs1; exact ⟨by simp [hcnd], rfl⟩
          }
        }
    | rand d src =>
        dsimp only at hs0 ⊢
        rw [mem_support_bind_iff] at hs0; obtain ⟨v, -, hv⟩ := hs0
        split_ifs at hv with hF
        · simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv
          dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
          cases hs1; exact ⟨v.val, hF, rfl, rfl⟩
        · simp at hv; subst hv; simp at hs1
    | query ptr len outR outLen =>
        dsimp only at hs0 ⊢
        split_ifs at hs0 with hFA
        · cases hDec : BitCodec.decode (α := spec.Domain)
              (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
          | none => rw [hDec] at hs0; simp at hs0; subst hs0; simp at hs1
          | some qr =>
              rw [hDec, mem_support_bind_iff] at hs0
              obtain ⟨ans, -, hans⟩ := hs0
              split_ifs at hans with hFO
              · simp only [support_pure, Set.mem_singleton_iff] at hans; subst hans
                dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
                cases hs1; exact ⟨qr.1, qr.2, _, _, by simp, rfl, rfl⟩
              · simp at hans; subst hans; simp at hs1
        · simp at hs0; subst hs0; simp at hs1
    | «macro» _ _ _ _ _ =>
        dsimp only at hs0
        split_ifs at hs0 <;> simp [RAMMacros.none] at hs0 <;> subst hs0 <;> simp at hs1
    | halt _ _ =>
        dsimp only at hs0
        split_ifs at hs0 with hH
        · simp at hs0; subst hs0; dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
        · simp at hs0; subst hs0; simp at hs1
  · simp at hst

private theorem and_one_eq_zero_iff (x : ℕ) : x &&& 1 = 0 ↔ x.testBit 0 = false := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero]; simp only [decide_eq_false_iff_not]; omega

private theorem and_one_eq_zero_of_ne_one (x : ℕ) (h : x &&& 1 ≠ 1) : x &&& 1 = 0 := by
  rw [Nat.and_one_is_mod] at h ⊢; omega

private theorem decode_sum_and_one {α β : Type} [BitCodec α] [BitCodec β]
    {w : ℕ} (hw : 1 ≤ w) {mem : ℕ → ℕ} {addr len : ℕ} {q : α ⊕ β} {rem : List Bool}
    (hDec : BitCodec.decode (α := α ⊕ β) (unpackWords w mem addr len) = some (q, rem)) :
    1 ≤ len ∧
    (∀ a, q = .inl a → mem addr &&& 1 = 0 ∧
      ∃ rest, unpackWords w mem addr len = false :: rest ∧
        BitCodec.decode (α := α) rest = some (a, rem)) ∧
    (∀ b, q = .inr b → mem addr &&& 1 ≠ 0 ∧
      ∃ rest, unpackWords w mem addr len = true :: rest ∧
        BitCodec.decode (α := β) rest = some (b, rem)) := by
  rcases hbs : unpackWords w mem addr len with _ | ⟨b0, rest⟩
  · rw [hbs] at hDec; simp [BitCodec.decode] at hDec
  have hLenEq : (b0 :: rest).length = len :=
    hbs ▸ unpackWords_length (w := w) (by omega) mem addr len
  have hPos : 1 ≤ len := by simp at hLenEq; omega
  have hBit0 : (mem addr).testBit 0 = b0 := by
    have hG := unpackWords_getElem (w := w) (by omega) mem addr len 0 hPos
    simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod, hbs, List.getElem_cons_zero] at hG
    exact hG.symm
  rw [hbs] at hDec
  cases b0
  · have hAnd0 : mem addr &&& 1 = 0 := (and_one_eq_zero_iff _).2 hBit0
    change ((BitCodec.decode (α := α) rest).map fun (a, t) => (Sum.inl a, t)) = some (q, rem) at hDec
    rw [Option.map_eq_some_iff] at hDec
    obtain ⟨⟨a0, rem0⟩, hSub, hEq⟩ := hDec
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨hPos, (fun a ha => by cases ha; exact ⟨hAnd0, rest, rfl, hSub⟩), (fun _ hb => by cases hb)⟩
  · have hAndNe : mem addr &&& 1 ≠ 0 := fun h0 => by
      have := (and_one_eq_zero_iff _).1 h0; rw [hBit0] at this; cases this
    change ((BitCodec.decode (α := β) rest).map fun (b, t) => (Sum.inr b, t)) = some (q, rem) at hDec
    rw [Option.map_eq_some_iff] at hDec
    obtain ⟨⟨b1, rem1⟩, hSub, hEq⟩ := hDec
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨hPos, (fun _ ha => by cases ha), (fun b hb => by cases hb; exact ⟨hAndNe, rest, rfl, hSub⟩)⟩

private theorem set_regs_eq {r : ℕ} (d : RAMData r) (rg : Fin r) (v : ℕ) :
    (d.set rg v).regs = Function.update d.regs rg v := rfl

private theorem set_mem_eq {r : ℕ} (d : RAMData r) (rg : Fin r) (v : ℕ) :
    (d.set rg v).mem = d.mem := rfl

private theorem upd_ne_val {r : ℕ} {regs : Fin r → ℕ} {a b : Fin r} {v : ℕ}
    (h : b.val ≠ a.val) : Function.update regs a v b = regs b :=
  Function.update_of_ne (fun heq => h (congrArg Fin.val heq)) v regs

private theorem update_not_prot {r_A : ℕ} {regs : Fin (linkRegs rChain r_A) → ℕ}
    {d rg : Fin (linkRegs rChain r_A)} {v : ℕ}
    (hNP : isAnyProtectedReg d = false) (hP : isAnyProtectedReg rg = true) :
    Function.update regs d v rg = regs rg :=
  Function.update_of_ne (fun h => by rw [h] at hP; rw [hP] at hNP; cases hNP) v regs

private theorem isAnyProtectedReg_false_of_val {r_A : ℕ} (rg : Fin (linkRegs rChain r_A))
    (h : 3 ≤ rg.val ∧ (rg.val < 62 ∨ 70 ≤ rg.val)) : isAnyProtectedReg rg = false := by
  simp only [isAnyProtectedReg, isGuardConstReg, isCapGuardReg, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, not_or]
  have hne : ∀ (x : Fin (linkRegs rChain r_A)), x.val ≠ rg.val → rg ≠ x :=
    fun x hx hEq => hx (congrArg Fin.val hEq).symm
  refine ⟨⟨hne _ (by simp [regZero, sysReg]; omega),
    hne _ (by simp [regOne, sysReg]; omega),
    hne _ (by simp [regW, sysReg]; omega),
    hne _ (by simp [fbMaxKiLen, fR]; omega)⟩,
    hne _ (by simp [fbCapR1Mp, fR]; omega),
    hne _ (by simp [fbCapR2Mp, fR]; omega),
    hne _ (by simp [fbCapRo, fR]; omega),
    hne _ (by simp [fbCapSend, fR]; omega),
    hne _ (by simp [fbCapRecv, fR]; omega),
    hne _ (by simp [fbCapOn, fR]; omega),
    hne _ (by simp [fbCapTot, fR]; omega)⟩

private theorem upd_consts_of_not_prot (P : FB3AParams) {regs : Fin P.regs → ℕ}
    {d : Fin P.regs} {v : ℕ} (hNP : isAnyProtectedReg d = false)
    (hZ : regs regZero = 0) (h1 : regs regOne = 1) (hW : regs regW = P.w)
    (hM : regs fbMaxKiLen = min (P.n_ki + 1) (2 ^ P.w - 1)) :
    Function.update regs d v regZero = 0 ∧
    Function.update regs d v regOne = 1 ∧
    Function.update regs d v regW = P.w ∧
    Function.update regs d v fbMaxKiLen = min (P.n_ki + 1) (2 ^ P.w - 1) :=
  ⟨(update_not_prot hNP (by simp [isAnyProtectedReg, isGuardConstReg])).trans hZ,
   (update_not_prot hNP (by simp [isAnyProtectedReg, isGuardConstReg])).trans h1,
   (update_not_prot hNP (by simp [isAnyProtectedReg, isGuardConstReg])).trans hW,
   (update_not_prot hNP (by simp [isAnyProtectedReg, isGuardConstReg])).trans hM⟩

end StepHelpers

/-! ## §2. Program-Wide PC Classification (`classify_pc`) -/

section ProgramClassification

private theorem binTreeAux_progAllowed_range {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (regRet regTmp regVal : Fin r) (hTmp : regOK regTmp = true) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)),
      (∀ p ∈ leaves, regOK p.1 = true ∧ tgtOK p.2) →
      (∀ t, basePC ≤ t → t < basePC + (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length →
        tgtOK t) →
      ProgAllowed regOK tgtOK (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves)
  | 0, _, _, [], _, _ | _ + 1, _, _, [], _, _ => by simp [binTreeAux, InstrAllowed]
  | 0, _, _, [(o, t)], hL, _ | _ + 1, _, _, [(o, t)], hL, _ => by
      have := hL (o, t) (by simp); simp [binTreeAux, InstrAllowed, this.1, this.2]
  | 0, _, _, _ :: _ :: _, _, _ => by simp [binTreeAux, InstrAllowed]
  | fuel + 1, idxBase, basePC, a :: b :: rest, hL, hRange => by
      let ls := a :: b :: rest
      let m := ls.length / 2
      let codeR := binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2) (ls.drop m)
      let leftPC := basePC + 2 + codeR.length
      let codeL := binTreeAux regRet regTmp regVal fuel idxBase leftPC (ls.take m)
      have hEq : binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC ls =
          [.const regTmp (idxBase + m), .branch (.lt regRet regTmp) leftPC] ++ codeR ++ codeL := rfl
      have hLenEq : (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC ls).length =
          2 + codeR.length + codeL.length := by
        rw [hEq]; simp [List.length_append]; omega
      have hCodeLPos : 0 < codeL.length := by
        dsimp only [codeL]
        cases hT : ls.take m with
        | nil => simp [binTreeAux]
        | cons _ xs =>
            cases xs with
            | nil => cases fuel <;> simp [binTreeAux]
            | cons _ _ => cases fuel <;> simp [binTreeAux, List.length_append]
      have hLeftOK : tgtOK leftPC :=
        hRange leftPC (by dsimp [leftPC]; omega) (by rw [hLenEq]; dsimp [leftPC]; omega)
      change ProgAllowed regOK tgtOK (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC ls)
      rw [hEq]
      refine progAllowed_append (progAllowed_append ?_ ?_) ?_
      · simp [ProgAllowed, InstrAllowed, hTmp, hLeftOK]
      · exact binTreeAux_progAllowed_range regRet regTmp regVal hTmp fuel (idxBase + m) (basePC + 2)
          (ls.drop m) (fun p hp => hL p (List.mem_of_mem_drop hp))
          (fun t ht1 ht2 => hRange t (by omega)
            (by rw [hLenEq]; change t < basePC + 2 + codeR.length at ht2; omega))
      · exact binTreeAux_progAllowed_range regRet regTmp regVal hTmp fuel idxBase leftPC
          (ls.take m) (fun p hp => hL p (List.mem_of_mem_take hp))
          (fun t ht1 ht2 => hRange t (by dsimp [leftPC] at ht1; omega)
            (by rw [hLenEq]; change t < leftPC + codeL.length at ht2; dsimp [leftPC] at ht2; omega))

private theorem compileCallBodyAux2_progAllowed_gen {r₀ r_R r_A : ℕ}
    {regOK : Fin (linkRegs r_R r_A) → Bool} {tgtOK : ℕ → Prop}
    (emb : Fin r₀ → Fin r_R) (bankReg : Fin (linkRegs r_R r_A))
    (basePC qStubsBase hStubsBase faultPC : ℕ) (p₀ : RAMProgram r₀)
    (hEmb : ∀ i, regOK (fR (emb i)) = true) (hT1 : regOK regTmp1 = true)
    (hFault : tgtOK faultPC) (hQGe : basePC ≤ qStubsBase) (hHGe : basePC ≤ hStubsBase)
    (hGe : ∀ t, basePC ≤ t → tgtOK t) :
    ∀ (qIdx hIdx : ℕ) (rem : RAMProgram r₀),
      ProgAllowed regOK tgtOK
        (compileCallBodyAux2 (r_A := r_A) emb bankReg basePC qStubsBase hStubsBase faultPC
          p₀ qIdx hIdx rem)
  | _, _, [] => by simp [compileCallBodyAux2, InstrAllowed, hFault]
  | qIdx, hIdx, instr :: rest => by
      have recCall := fun q' h' =>
        compileCallBodyAux2_progAllowed_gen emb bankReg basePC qStubsBase hStubsBase faultPC p₀
          hEmb hT1 hFault hQGe hHGe hGe q' h' rest
      cases instr with
      | const d _ | copy d _ | bin _ d _ _ | rand d _ =>
          exact progAllowed_append (by simp [compileCallInstr2, InstrAllowed, hEmb d]) (recCall qIdx hIdx)
      | load d _ =>
          exact progAllowed_append (by simp [compileCallInstr2, InstrAllowed, hT1, hEmb d]) (recCall qIdx hIdx)
      | store _ _ =>
          exact progAllowed_append (by simp [compileCallInstr2, InstrAllowed, hT1]) (recCall qIdx hIdx)
      | «macro» _ _ _ _ _ =>
          exact progAllowed_append (by simp [compileCallInstr2, InstrAllowed, hFault]) (recCall qIdx hIdx)
      | jump t | branch _ t =>
          have hT : tgtOK (if t < p₀.length then basePC + callOff2 p₀ t else faultPC) := by
            split_ifs with ht <;> [exact hGe _ (by omega); exact hFault]
          exact progAllowed_append (by simp [compileCallInstr2, InstrAllowed, hT]) (recCall qIdx hIdx)
      | query _ _ _ _ =>
          exact progAllowed_append
            (by simp [compileCallInstr2, InstrAllowed, hGe (qStubsBase + 11 * qIdx) (by omega)])
            (recCall (qIdx + 1) hIdx)
      | halt _ _ =>
          exact progAllowed_append
            (by simp [compileCallInstr2, InstrAllowed, hGe (hStubsBase + 5 * hIdx) (by omega)])
            (recCall qIdx (hIdx + 1))

private theorem compileCallQStubsAux_progAllowed_gen {r₀ r_R r_A : ℕ}
    {regOK : Fin (linkRegs r_R r_A) → Bool} {tgtOK : ℕ → Prop}
    (emb : Fin r₀ → Fin r_R) (bankBase bankSize qCallPC : ℕ)
    (hAP : regOK regAPtr = true) (hAL : regOK regALen = true)
    (hAO : regOK regAOut = true) (hRI : regOK regRetIdx = true) (hT1 : regOK regTmp1 = true)
    (hQCall : tgtOK qCallPC) :
    ∀ (stubPC k : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)),
      (∀ t, stubPC ≤ t → tgtOK t) →
      ProgAllowed regOK tgtOK
        (compileCallQStubsAux (r_A := r_A) emb bankBase bankSize qCallPC stubPC k sites)
  | _, _, [], _ => by simp [compileCallQStubsAux]
  | stubPC, k, (_, _, _, _, _) :: rest, hGe => by
      simp only [compileCallQStubsAux]
      refine progAllowed_append ?_
        (compileCallQStubsAux_progAllowed_gen emb bankBase bankSize qCallPC hAP hAL hAO hRI hT1 hQCall
          (stubPC + 11) (k + 1) rest fun t ht => hGe t (by omega))
      simp [compileCallQStub, InstrAllowed, hAP, hAL, hAO, hRI, hT1, hQCall,
        hGe (stubPC + 4) (by omega), hGe (stubPC + 8) (by omega), hGe (stubPC + 9) (by omega)]

private theorem compileCallHStubsAux_progAllowed_gen {r₀ r_R r_A : ℕ}
    {regOK : Fin (linkRegs r_R r_A) → Bool} {tgtOK : ℕ → Prop}
    (emb : Fin r₀ → Fin r_R) (bankBase exitPC : ℕ)
    (hAP : regOK regAPtr = true) (hAL : regOK regALen = true) (hExit : tgtOK exitPC) :
    ∀ (stubPC : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀)),
      (∀ t, stubPC ≤ t → tgtOK t) →
      ProgAllowed regOK tgtOK (compileCallHStubsAux (r_A := r_A) emb bankBase exitPC stubPC sites)
  | _, [], _ => by simp [compileCallHStubsAux]
  | stubPC, (_, _, _) :: rest, hGe => by
      simp only [compileCallHStubsAux]
      refine progAllowed_append ?_
        (compileCallHStubsAux_progAllowed_gen emb bankBase exitPC hAP hAL hExit (stubPC + 5) rest
          fun t ht => hGe t (by omega))
      simp [compileCallHStub, InstrAllowed, hAP, hAL, hExit, hGe (stubPC + 4) (by omega)]

private theorem relocCallUnit2_progAllowed_gen {r₀ r_R r_A : ℕ}
    {regOK : Fin (linkRegs r_R r_A) → Bool} {tgtOK : ℕ → Prop}
    (emb : Fin r₀ → Fin r_R) (bankReg : Fin (linkRegs r_R r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    (hEmb : ∀ i, regOK (fR (emb i)) = true)
    (hAP : regOK regAPtr = true) (hAL : regOK regALen = true)
    (hAO : regOK regAOut = true) (hRI : regOK regRetIdx = true) (hT1 : regOK regTmp1 = true)
    (hQCall : tgtOK qCallPC) (hExit : tgtOK exitPC) (hFault : tgtOK faultPC)
    (hGe : ∀ t, basePC ≤ t → tgtOK t) :
    ProgAllowed regOK tgtOK
      (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀) := by
  dsimp only [relocCallUnit2]
  refine progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_
  · exact compileCallBodyAux2_progAllowed_gen emb bankReg basePC _ _ faultPC p₀
      hEmb hT1 hFault (by omega) (by omega) hGe 0 0 p₀
  · exact compileCallQStubsAux_progAllowed_gen emb bankBase bankSize qCallPC
      hAP hAL hAO hRI hT1 hQCall _ 0 _ fun t ht => hGe t (by omega)
  · exact compileCallHStubsAux_progAllowed_gen emb bankBase exitPC
      hAP hAL hExit _ _ fun t ht => hGe t (by omega)
  · refine binTreeAux_progAllowed regRetIdx regTmp1 regOutLen hT1 _ 0 _ _ ?_
      fun t ht => hGe t (by omega)
    intro x hx; dsimp only [callDispLeaves2] at hx
    obtain ⟨⟨pc, _, _, _, outLen⟩, _, rfl⟩ := List.mem_map.1 hx
    exact ⟨hEmb outLen, hGe _ (by omega)⟩

private theorem not_prot_sys {r_A : ℕ} (k : ℕ) (hk : k < 22) (h3 : 3 ≤ k) :
    (!isAnyProtectedReg (sysReg (r_R := rChain) (r_A := r_A) k hk)) = true := by
  simp [isAnyProtectedReg_sys_of_ge3 k hk h3]

private theorem not_prot_fR {r_A : ℕ} (j : Fin rChain) (hj : j.val < 40 ∨ 48 ≤ j.val) :
    (!isAnyProtectedReg (fR (r_A := r_A) j)) = true := by
  simp [isAnyProtectedReg_fR_of_range j hj]

private theorem not_prot_fA {r_A : ℕ} (j : Fin r_A) :
    (!isAnyProtectedReg (fA (r_R := rChain) j)) = true := by
  simp [isAnyProtectedReg_fA j]

private theorem progAllowed_getElem {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    {prog seg : RAMProgram r} {basePC pc : ℕ}
    (hAt : ProgAt prog basePC seg) (hAll : ProgAllowed regOK tgtOK seg)
    (hlo : basePC ≤ pc) (hhi : pc < basePC + seg.length) :
    ∃ ins, prog[pc]? = some ins ∧ InstrAllowed regOK tgtOK ins := by
  have hk : pc - basePC < seg.length := by omega
  have h0 := hAt (pc - basePC) hk
  rw [show basePC + (pc - basePC) = pc by omega] at h0
  exact ⟨seg[pc - basePC]'hk, h0, hAll _ (List.getElem_mem hk)⟩

private theorem relocR2BodyLen_le_unitLen {r : ℕ} (hr : r ≤ 256) (p : RAMProgram r) :
    relocR2BodyLen p ≤ relocR2UnitLen hr p := by
  unfold relocR2UnitLen relocR2Unit; rw [List.length_append, relocR2Body_length]; omega

private theorem allMPrimBlocks_mem_cases (P : FB3AParams) {b : MPrimBlock P.r_A}
    (hb : b ∈ P.allMPrimBlocks) :
    b.startPC = 22 ∨
    (P.r2InitPC + 7 ≤ b.startPC ∧ b.startPC + 14 ≤ P.r2InitPC + relocR2BodyLen P.R₂.initP) ∨
    (P.r2HandlePC + 7 ≤ b.startPC ∧ b.startPC + 14 ≤ P.r2HandlePC + relocR2BodyLen P.R₂.handleP) ∨
    (P.r2FinPC + 7 ≤ b.startPC ∧ b.startPC + 14 ≤ P.r2FinPC + relocR2BodyLen P.R₂.finishP) := by
  have hPC := P.pcEqs
  simp only [FB3AParams.allMPrimBlocks, List.mem_cons, List.mem_append, List.mem_map] at hb
  rcases hb with rfl | (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
  · left; rfl
  · right; left; exact r2MPrimBlocksAux_mem_bounds P.r2InitPC P.R₂.initP x hx
  · right; right; left; exact r2MPrimBlocksAux_mem_bounds P.r2HandlePC P.R₂.handleP x hx
  · right; right; right; exact r2MPrimBlocksAux_mem_bounds P.r2FinPC P.R₂.finishP x hx

/-- Every instruction inside a `relocR2BodyAux` outside `allMPrimBlocks` is `InstrAllowed`. -/
private theorem relocR2BodyAux_nonBlock_ok (P : FB3AParams) {r₂ : ℕ} (hr₂ : r₂ ≤ 256)
    (p₂ : RAMProgram r₂) (phIdx basePC exitPC : ℕ)
    (h80 : 80 ≤ basePC) (hEx : P.SafeJumpTarget exitPC)
    (hTgt : ∀ t, P.SafeJumpTarget (relocR2Target p₂ basePC P.abortPC t))
    (hOther : ∀ b ∈ P.allMPrimBlocks,
      (b.startPC < basePC ∧ b.startPC + 6 < basePC) ∨
      basePC + relocR2BodyLen p₂ ≤ b.startPC ∨
      ∃ x ∈ r2MPrimBlocksAux basePC p₂, b.startPC = x.1) :
    ∀ (curPC qIdx : ℕ) (rem : RAMProgram r₂) (pc : ℕ),
      basePC ≤ curPC →
      curPC + (rem.map relocR2InstrLen).sum = basePC + relocR2BodyLen p₂ →
      (∀ y ∈ r2MPrimBlocksAux basePC p₂, y.1 + 14 ≤ curPC ∨ y ∈ r2MPrimBlocksAux curPC rem) →
      (∀ y ∈ r2MPrimBlocksAux curPC rem, ∃ b ∈ P.allMPrimBlocks, b.startPC = y.1) →
      ProgAt P.prog curPC
        (relocR2BodyAux hr₂ p₂ phIdx basePC exitPC P.kiCapHubPC P.abortPC curPC qIdx rem) →
      curPC ≤ pc → pc < curPC + (rem.map relocR2InstrLen).sum →
      P.findMPrimBlock pc = none →
      ∃ ins, P.prog[pc]? = some ins ∧
        InstrAllowed (fun rg => !isAnyProtectedReg rg) P.SafeJumpTarget ins := by
  intro curPC qIdx rem
  induction rem generalizing curPC qIdx with
  | nil => intro pc _ _ _ _ _ h1 h2; simp at h2; omega
  | cons x xs ih =>
      intro pc hBaseLe hEndEq hSub hInAll hAt hlo hhi hNone
      have hEmbF : ∀ i : Fin r₂,
          isAnyProtectedReg (fR (r_A := P.r_A) (embStage fb3aJ1 hr₂ i)) = false := fun i =>
        isAnyProtectedReg_fR_of_range _ (Or.inr (by simp [embStage, fb3aJ1]; omega))
      dsimp only [relocR2BodyAux] at hAt
      obtain ⟨hHead, hTail⟩ := ProgAt.split_append hAt
      rw [relocR2Instr_length] at hTail
      simp only [List.map_cons, List.sum_cons] at hhi hEndEq
      by_cases hInHead : pc < curPC + relocR2InstrLen x
      · have hNoCur : ∀ y ∈ r2MPrimBlocksAux (curPC + relocR2InstrLen x) xs,
            curPC + relocR2InstrLen x + 7 ≤ y.1 := fun y hy =>
          (r2MPrimBlocksAux_mem_bounds (curPC + relocR2InstrLen x) xs y hy).1
        cases x with
        | const d _ | copy d _ | bin _ d _ _ | rand d _ =>
            have hPC0 : pc = curPC := by simp [relocR2InstrLen] at hInHead; omega
            subst hPC0; have h0 := hHead 0 (by simp [relocR2Instr]); rw [Nat.add_zero] at h0
            exact ⟨_, h0, by simp [relocR2Instr, InstrAllowed, hEmbF d]⟩
        | load d _ =>
            refine progAllowed_getElem hHead ?_ hlo (by rw [relocR2Instr_length]; exact hInHead)
            simp [relocR2Instr, ProgAllowed, InstrAllowed, hEmbF d, regTmp1,
              isAnyProtectedReg_sys_of_ge3 16 (by decide) (by decide)]
        | store _ _ =>
            refine progAllowed_getElem hHead ?_ hlo (by rw [relocR2Instr_length]; exact hInHead)
            simp [relocR2Instr, ProgAllowed, InstrAllowed, regTmp1,
              isAnyProtectedReg_sys_of_ge3 16 (by decide) (by decide)]
        | jump t | branch _ t =>
            have hPC0 : pc = curPC := by simp [relocR2InstrLen] at hInHead; omega
            subst hPC0; have h0 := hHead 0 (by simp [relocR2Instr]); rw [Nat.add_zero] at h0
            exact ⟨_, h0, by simp [relocR2Instr, InstrAllowed, hTgt t]⟩
        | «macro» _ _ _ _ _ =>
            have hPC0 : pc = curPC := by simp [relocR2InstrLen] at hInHead; omega
            subst hPC0; have h0 := hHead 0 (by simp [relocR2Instr]); rw [Nat.add_zero] at h0
            exact ⟨_, h0, by simp [relocR2Instr, InstrAllowed]⟩
        | halt _ _ =>
            have hSafe3 : P.SafeJumpTarget (curPC + 3) := by
              refine ⟨by omega, by omega, fun b hb hIn => ?_⟩
              rcases hOther b hb with ⟨_, hlt⟩ | hge | ⟨y, hy, hyEq⟩
              · omega
              · simp [relocR2InstrLen] at hEndEq; omega
              · rw [hyEq] at hIn
                rcases hSub y hy with hB | hH
                · omega
                · simp [r2MPrimBlocksAux] at hH
                  have := hNoCur y hH; simp [relocR2InstrLen] at this; omega
            refine progAllowed_getElem hHead ?_ hlo (by rw [relocR2Instr_length]; exact hInHead)
            simp [relocR2Instr, relocHaltCode, ProgAllowed, InstrAllowed, hEx, hSafe3,
              regOutPtr, regOutLen,
              isAnyProtectedReg_sys_of_ge3 14 (by decide) (by decide),
              isAnyProtectedReg_sys_of_ge3 15 (by decide) (by decide)]
        | query ptr len outR outLen =>
            simp only [relocR2InstrLen] at hInHead hEndEq
            have hMemCur : (curPC + 7, len, outLen) ∈
                r2MPrimBlocksAux curPC (.query ptr len outR outLen :: xs) := by
              simp [r2MPrimBlocksAux]
            obtain ⟨bCur, hbCurMem, hbCurStart⟩ := hInAll _ hMemCur
            have hNotInMp : ¬ (curPC + 7 ≤ pc ∧ pc ≤ curPC + 13) := fun hMp => by
              have hEq := P.findMPrimBlock_eq_some_of_mem hbCurMem (pc := pc) (by omega) (by omega)
              rw [hNone] at hEq; simp at hEq
            have hSafeWithin : ∀ t, (t = curPC + 3 ∨ t = curPC + 6 ∨ t = curPC + 7 ∨ t = curPC + 21) →
                P.SafeJumpTarget t := fun t ht => by
              refine ⟨by omega, by omega, fun b hb hIn => ?_⟩
              rcases hOther b hb with ⟨_, hlt⟩ | hge | ⟨y, hy, hyEq⟩
              · omega
              · omega
              · rw [hyEq] at hIn
                rcases hSub y hy with hB | hH
                · omega
                · simp only [r2MPrimBlocksAux, List.mem_cons] at hH
                  rcases hH with rfl | hTl
                  · rcases ht with rfl | rfl | rfl | rfl <;> omega
                  · have := hNoCur y hTl; simp [relocR2InstrLen] at this
                    rcases ht with rfl | rfl | rfl | rfl <;> omega
            dsimp only [relocR2Instr, relocR2QueryCode] at hHead
            obtain ⟨h12, hTailQ⟩ := ProgAt.split_append hHead
            obtain ⟨hPre, _⟩ := ProgAt.split_append h12
            rw [List.length_append, queryAddrPre_length, mprimGuardQueryCode_length] at hTailQ
            by_cases hPreCase : pc < curPC + 7
            · refine progAllowed_getElem hPre ?_ hlo (by rw [queryAddrPre_length]; exact hPreCase)
              simp [queryAddrPre, ProgAllowed, InstrAllowed, regTmp1, regTmp2,
                isAnyProtectedReg_sys_of_ge3 16 (by decide) (by decide),
                isAnyProtectedReg_sys_of_ge3 17 (by decide) (by decide),
                hSafeWithin _ (Or.inl rfl), hSafeWithin _ (Or.inr (Or.inl rfl)),
                hSafeWithin _ (Or.inr (Or.inr (Or.inl rfl)))]
            · refine progAllowed_getElem hTailQ ?_ (by omega) (by simp; omega)
              simp [ProgAllowed, InstrAllowed, hSafeWithin _ (Or.inr (Or.inr (Or.inr rfl))),
                P.safeJumpTarget_kiCapHub, regAPtr, regALen, regAOut, regRetIdx, regHubCaller,
                isAnyProtectedReg_sys_of_ge3 10 (by decide) (by decide),
                isAnyProtectedReg_sys_of_ge3 11 (by decide) (by decide),
                isAnyProtectedReg_sys_of_ge3 12 (by decide) (by decide),
                isAnyProtectedReg_sys_of_ge3 13 (by decide) (by decide),
                isAnyProtectedReg_fR_of_range (j := (0 : Fin rChain)) (Or.inl (by decide))]
      · have hSub' : ∀ y ∈ r2MPrimBlocksAux basePC p₂,
            y.1 + 14 ≤ curPC + relocR2InstrLen x ∨
            y ∈ r2MPrimBlocksAux (curPC + relocR2InstrLen x) xs := fun y hy => by
          rcases hSub y hy with hB | hH
          · left; omega
          · cases x with
            | query _ _ _ _ =>
                simp only [r2MPrimBlocksAux, List.mem_cons, relocR2InstrLen] at hH ⊢
                rcases hH with rfl | hTl
                · left; omega
                · exact Or.inr hTl
            | _ => exact Or.inr hH
        have hInAll' : ∀ y ∈ r2MPrimBlocksAux (curPC + relocR2InstrLen x) xs,
            ∃ b ∈ P.allMPrimBlocks, b.startPC = y.1 := fun y hy => by
          apply hInAll y
          cases x with
          | query _ _ _ _ => exact List.mem_cons_of_mem _ (by simpa [relocR2InstrLen] using hy)
          | _ => simpa [r2MPrimBlocksAux, relocR2InstrLen] using hy
        cases x with
        | query _ _ _ _ =>
            exact ih (curPC + 21) (qIdx + 1) pc (by omega) (by simp only [relocR2InstrLen] at hEndEq; omega)
              hSub' hInAll' (by simpa [relocR2InstrLen] using hTail)
              (by simp [relocR2InstrLen] at hInHead; omega) (by simp [relocR2InstrLen] at hhi; omega) hNone
        | _ =>
            exact ih (curPC + relocR2InstrLen _) qIdx pc (by omega) (by omega)
              hSub' hInAll' hTail (by omega) (by omega) hNone

private theorem safeJumpTarget_in_r2Disp (P : FB3AParams) (basePC unitLen : ℕ)
    (p₂ : RAMProgram P.R₂.r) (h80 : 80 ≤ basePC)
    (hNoBlockIn : ∀ b ∈ P.allMPrimBlocks,
      b.startPC + 6 < basePC + relocR2BodyLen p₂ ∨ basePC + unitLen ≤ b.startPC)
    {t : ℕ} (hlo : basePC + relocR2BodyLen p₂ ≤ t) (hhi : t < basePC + unitLen) :
    P.SafeJumpTarget t := by
  refine ⟨by omega, by omega, fun b hb hIn => ?_⟩
  rcases hNoBlockIn b hb with h1 | h2 <;> omega

private theorem r2Disp_noBlockIn (P : FB3AParams) :
    (∀ b ∈ P.allMPrimBlocks,
      b.startPC + 6 < P.r2InitPC + relocR2BodyLen P.R₂.initP ∨ P.r2HandlePC ≤ b.startPC) ∧
    (∀ b ∈ P.allMPrimBlocks,
      b.startPC + 6 < P.r2HandlePC + relocR2BodyLen P.R₂.handleP ∨ P.r2FinPC ≤ b.startPC) ∧
    (∀ b ∈ P.allMPrimBlocks,
      b.startPC + 6 < P.r2FinPC + relocR2BodyLen P.R₂.finishP ∨ P.r1InitPC ≤ b.startPC) := by
  have hPC := P.pcEqs
  have hL0 : relocR2BodyLen P.R₂.initP ≤ P.u2Init := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.initP
  have hL1 : relocR2BodyLen P.R₂.handleP ≤ P.u2Handle := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.handleP
  have hL2 : relocR2BodyLen P.R₂.finishP ≤ P.u2Fin := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.finishP
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_⟩ <;>
    rcases allMPrimBlocks_mem_cases P hb with h | h | h | h <;> first | left; omega | right; omega

/-- Complete PC classification for every `19 ≤ pc < P.prog.length`:
either inside `kiCapHubCore` (`36..72`), inside a unique `MPrimBlock`, or an inert instruction
(`InstrAllowed (fun rg => !isAnyProtectedReg rg) P.SafeJumpTarget`). -/
theorem classify_pc (P : FB3AParams) {pc : ℕ} (h19 : 19 ≤ pc) (hlt : pc < P.prog.length) :
    (36 ≤ pc ∧ pc ≤ 72 ∧ P.findMPrimBlock pc = none) ∨
    (∃ b, P.findMPrimBlock pc = some b) ∨
    (¬ (36 ≤ pc ∧ pc ≤ 72) ∧ P.findMPrimBlock pc = none ∧
      ∃ ins, P.prog[pc]? = some ins ∧
        InstrAllowed (fun rg => !isAnyProtectedReg rg) P.SafeJumpTarget ins) := by
  by_cases hKi : 36 ≤ pc ∧ pc ≤ 72
  · exact Or.inl ⟨hKi.1, hKi.2, P.findMPrimBlock_none_of_kiHub hKi.1 hKi.2⟩
  · cases hMp : P.findMPrimBlock pc with
    | some b => exact Or.inr (Or.inl ⟨b, rfl⟩)
    | none =>
        right; right; refine ⟨hKi, rfl, ?_⟩
        obtain ⟨hAbPC, hR1HubPC, hKiHubPC, hR2IPC, hR2HPC, hR2FPC, hR1IPC, hR1HPC, hR1FPC,
          hAdvQPC, hAdvQRetPC, hAdvHaltPC, hR1HaltPC, hR1QPC, hR1InitQPC, hR1HandleQPC, hR1FinQPC,
          hR1GameQPC, hR1GameRetPC, hFinHaltPC, hAdvBasePC⟩ := P.pcEqs
        have hProgLen := P.prog_length_eq
        obtain ⟨_, hAbP, hR1HubP, hKiHubP, hR2IP, hR2HP, hR2FP,
          hR1IP, hR1HP, hR1FP, hAdvQP, hAdvQRetP, hAdvHaltP, hR1HaltP,
          hR1QP, hR1GameQP, hR1GameRetP, hFinHaltP, hAdvP⟩ := P.prog_segments
        obtain ⟨hSp0, hSp1, hSp2⟩ := P.r2MPrimBlocks_split
        obtain ⟨hNo0, hNo1, hNo2⟩ := r2Disp_noBlockIn P
        have hSAb := P.safeJumpTarget_abort
        have hSR1H := P.safeJumpTarget_r1MPrimHub
        have hSGe : ∀ t, P.r1InitPC ≤ t → P.SafeJumpTarget t := fun _ ht => P.safeJumpTarget_of_ge_r1InitPC ht
        have hEmb1 : ∀ i : Fin P.R₁.r,
            (!isAnyProtectedReg (fR (r_A := P.r_A) (embStage fb3aJ0 P.hr₁ i))) = true := fun i =>
          not_prot_fR _ (Or.inr (by simp [embStage, fb3aJ0]; omega))
        have hEmb2 : ∀ i : Fin P.R₂.r,
            (!isAnyProtectedReg (fR (r_A := P.r_A) (embStage fb3aJ1 P.hr₂ i))) = true := fun i =>
          not_prot_fR _ (Or.inr (by simp [embStage, fb3aJ1]; omega))
        have hNotProt := @isAnyProtectedReg_false_of_val P.r_A
        have hL0 : relocR2BodyLen P.R₂.initP ≤ P.u2Init := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.initP
        have hL1 : relocR2BodyLen P.R₂.handleP ≤ P.u2Handle := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.handleP
        have hL2 : relocR2BodyLen P.R₂.finishP ≤ P.u2Fin := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.finishP
        have r2UnitOk : ∀ (phIdx basePC exitPC unitLen : ℕ) (p₂ : RAMProgram P.R₂.r),
            80 ≤ basePC → P.SafeJumpTarget exitPC →
            (∀ b ∈ P.allMPrimBlocks,
              (b.startPC < basePC ∧ b.startPC + 6 < basePC) ∨
              basePC + relocR2BodyLen p₂ ≤ b.startPC ∨
              ∃ x ∈ r2MPrimBlocksAux basePC p₂, b.startPC = x.1) →
            (∀ y ∈ r2MPrimBlocksAux basePC p₂, ∃ b ∈ P.allMPrimBlocks, b.startPC = y.1) →
            (∀ b ∈ P.allMPrimBlocks,
              b.startPC + 6 < basePC + relocR2BodyLen p₂ ∨ basePC + unitLen ≤ b.startPC) →
            ProgAt P.prog basePC (relocR2Unit (r_A := P.r_A) P.hr₂ phIdx basePC exitPC P.kiCapHubPC P.abortPC p₂) →
            (relocR2Unit (r_A := P.r_A) P.hr₂ phIdx basePC exitPC P.kiCapHubPC P.abortPC p₂).length = unitLen →
            basePC ≤ pc → pc < basePC + unitLen →
            ∃ ins, P.prog[pc]? = some ins ∧
              InstrAllowed (fun rg => !isAnyProtectedReg rg) P.SafeJumpTarget ins := by
          intro phIdx basePC exitPC unitLen p₂ h80 hEx hSp hInAll hNo hUnit hLen hlo hhi
          unfold relocR2Unit at hUnit hLen
          obtain ⟨hBody, hDisp⟩ := ProgAt.split_append hUnit
          rw [relocR2Body_length] at hDisp; rw [List.length_append, relocR2Body_length] at hLen
          by_cases hb : pc < basePC + relocR2BodyLen p₂
          · exact relocR2BodyAux_nonBlock_ok P P.hr₂ p₂ phIdx basePC exitPC h80 hEx
              (P.safeJumpTarget_r2Target_aux basePC p₂ h80 hSp) hSp basePC 0 p₂ pc le_rfl rfl
              (fun _ hy => Or.inr hy) hInAll hBody hlo (by unfold relocR2BodyLen at hb; omega) hMp
          · refine progAllowed_getElem hDisp ?_ (by omega) (by omega)
            refine binTreeAux_progAllowed_range regRetIdx regTmp1 regOutLen
              (not_prot_sys 16 (by decide) (by decide)) _ 0 _ _ ?_ fun t ht1 ht2 => ?_
            · intro x hx; simp only [relocR2DispLeaves, List.mem_map] at hx
              obtain ⟨site, _, rfl⟩ := hx
              exact ⟨hEmb2 _, P.safeJumpTarget_r2Target_aux basePC p₂ h80 hSp (site.1 + 1)⟩
            · exact safeJumpTarget_in_r2Disp P basePC unitLen p₂ h80 hNo ht1
                (by unfold relocR2Disp at hLen; dsimp only [relocR2DispPC] at hLen ht2; omega)
        have r1UnitOk : ∀ {basePC qCallPC exitPC segLen : ℕ} {p₁ : RAMProgram P.R₁.r},
            P.r1InitPC ≤ basePC → P.r1InitPC ≤ qCallPC → P.r1InitPC ≤ exitPC →
            ProgAt P.prog basePC
              (relocCallUnit2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
                (bankSz P.w) (bankSz P.w) basePC qCallPC exitPC P.abortPC p₁) →
            (relocCallUnit2 (r_A := P.r_A) (embStage fb3aJ0 P.hr₁) (sBank fb3aJ0)
              (bankSz P.w) (bankSz P.w) basePC qCallPC exitPC P.abortPC p₁).length = segLen →
            basePC ≤ pc → pc < basePC + segLen →
            ∃ ins, P.prog[pc]? = some ins ∧
              InstrAllowed (fun rg => !isAnyProtectedReg rg) P.SafeJumpTarget ins :=
          fun hB hQ hE hP hLen hlo hhi =>
            progAllowed_getElem hP
              (relocCallUnit2_progAllowed_gen _ _ _ _ _ _ _ _ _ hEmb1
                (not_prot_sys 10 (by decide) (by decide)) (not_prot_sys 11 (by decide) (by decide))
                (not_prot_sys 12 (by decide) (by decide)) (not_prot_sys 13 (by decide) (by decide))
                (not_prot_sys 16 (by decide) (by decide)) (hSGe _ hQ) (hSGe _ hE) hSAb
                fun t ht => hSGe t (by omega))
              hlo (by rw [hLen]; exact hhi)
        by_cases c1 : pc < 22
        · refine progAllowed_getElem hAbP ?_ (by omega) (by rw [P.abortSeg_length]; omega)
          simp [FB3AParams.abortSeg, ProgAllowed, InstrAllowed, hNotProt regAPtr (by simp [regAPtr, sysReg])]
        · by_cases c2 : pc < 36
          · have hNot28 : ¬ pc ≤ 28 := fun hle => by
              have hMem : ⟨P.r1MPrimHubPC, regAPtr, regALen, regAOut, regOutLen, fbCapR1Mp, P.abortPC⟩ ∈
                  P.allMPrimBlocks := by simp [FB3AParams.allMPrimBlocks]
              have hEq := P.findMPrimBlock_eq_some_of_mem hMem (pc := pc) (by dsimp; omega) (by dsimp; omega)
              rw [hMp] at hEq; simp at hEq
            unfold FB3AParams.r1MPrimHubSeg at hR1HubP
            obtain ⟨_, hIdx⟩ := ProgAt.split_append hR1HubP
            refine progAllowed_getElem hIdx ?_ (by simp; omega) (by simp; omega)
            refine idxTableCode_progAllowed _ _ (not_prot_sys 16 (by decide) (by decide)) hSAb _ _ ?_
            intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl <;>
              exact hSGe _ (by
                dsimp only [FB3AParams.r1InitDisp, FB3AParams.r1HandleDisp, FB3AParams.r1FinDisp]
                unfold relocCallDispPC2; omega)
          · by_cases c3 : pc < 80
            · unfold FB3AParams.kiCapHubSeg at hKiHubP
              obtain ⟨_, hIdx⟩ := ProgAt.split_append hKiHubP
              refine progAllowed_getElem hIdx ?_ (by simp; omega) (by simp; omega)
              refine idxTableCode_progAllowed _ _ (not_prot_sys 16 (by decide) (by decide)) hSAb _ _ ?_
              intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl | rfl <;>
                refine ⟨by dsimp [FB3AParams.r2InitDisp, FB3AParams.r2HandleDisp, FB3AParams.r2FinDisp, relocR2DispPC]; omega,
                  by dsimp [FB3AParams.r2InitDisp, FB3AParams.r2HandleDisp, FB3AParams.r2FinDisp, relocR2DispPC]; omega,
                  fun b hb hIn => ?_⟩
              · rcases hNo0 b hb with h1 | h2 <;> (dsimp [FB3AParams.r2InitDisp, relocR2DispPC] at hIn; omega)
              · rcases hNo1 b hb with h1 | h2 <;> (dsimp [FB3AParams.r2HandleDisp, relocR2DispPC] at hIn; omega)
              · rcases hNo2 b hb with h1 | h2 <;> (dsimp [FB3AParams.r2FinDisp, relocR2DispPC] at hIn; omega)
            · by_cases c4 : pc < P.r2HandlePC
              · exact r2UnitOk 0 P.r2InitPC P.r1InitPC P.u2Init P.R₂.initP (by omega) (hSGe _ le_rfl) hSp0
                  (fun y hy => ⟨_, by simp only [FB3AParams.allMPrimBlocks, List.mem_cons, List.mem_append, List.mem_map]; exact Or.inr (Or.inl (Or.inl ⟨y, hy, rfl⟩)), rfl⟩)
                  (fun b hb => by rcases hNo0 b hb with h1 | h2 <;> [exact Or.inl h1; exact Or.inr (by omega)])
                  hR2IP P.r2InitSeg_length (by omega) (by omega)
              · by_cases c5 : pc < P.r2FinPC
                · exact r2UnitOk 1 P.r2HandlePC P.r1GameRetPC P.u2Handle P.R₂.handleP (by omega) (hSGe _ (by omega)) hSp1
                    (fun y hy => ⟨_, by simp only [FB3AParams.allMPrimBlocks, List.mem_cons, List.mem_append, List.mem_map]; exact Or.inr (Or.inl (Or.inr ⟨y, hy, rfl⟩)), rfl⟩)
                    (fun b hb => by rcases hNo1 b hb with h1 | h2 <;> [exact Or.inl h1; exact Or.inr (by omega)])
                    hR2HP P.r2HandleSeg_length (by omega) (by omega)
                · by_cases c6 : pc < P.r1InitPC
                  · exact r2UnitOk 2 P.r2FinPC P.finalHaltPC P.u2Fin P.R₂.finishP (by omega) (hSGe _ (by omega)) hSp2
                      (fun y hy => ⟨_, by simp only [FB3AParams.allMPrimBlocks, List.mem_cons, List.mem_append, List.mem_map]; exact Or.inr (Or.inr ⟨y, hy, rfl⟩), rfl⟩)
                      (fun b hb => by rcases hNo2 b hb with h1 | h2 <;> [exact Or.inl h1; exact Or.inr (by omega)])
                      hR2FP P.r2FinSeg_length (by omega) (by omega)
                  · by_cases c7 : pc < P.r1HandlePC
                    · exact r1UnitOk le_rfl (by omega) (by omega) hR1IP P.r1InitSeg_length (by omega) (by omega)
                    · by_cases c8 : pc < P.r1FinPC
                      · exact r1UnitOk (by omega) (by omega) (by omega) hR1HP P.r1HandleSeg_length (by omega) (by omega)
                      · by_cases c9 : pc < P.advQPC
                        · exact r1UnitOk (by omega) (by omega) (by omega) hR1FP P.r1FinSeg_length (by omega) (by omega)
                        · by_cases c10 : pc < P.advQRetPC
                          · refine progAllowed_getElem hAdvQP ?_ (by omega) (by rw [P.advQSeg_length]; omega)
                            unfold FB3AParams.advQSeg
                            refine progAllowed_append (progAllowed_append (progAllowed_append
                              (progAllowed_append ?_ ?_) ?_) ?_) ?_
                            · simp [ProgAllowed, InstrAllowed, hSAb,
                                hNotProt (sFuel1 fb3aJ0) (by simp [sFuel1, fb3aJ0, fR]),
                                hNotProt regAdvSaveOut (by simp [regAdvSaveOut, fR]),
                                hNotProt regAdvSaveRet (by simp [regAdvSaveRet, fR]),
                                hNotProt regAdvSaveQLen (by simp [regAdvSaveQLen, fR]),
                                hNotProt regOutPtr (by simp [regOutPtr, sysReg]),
                                hNotProt regSrcB (by simp [regSrcB, sysReg])]
                            · exact streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ _
                                (not_prot_sys 20 (by decide) (by decide)) (not_prot_sys 19 (by decide) (by decide))
                                (not_prot_sys 16 (by decide) (by decide)) (not_prot_sys 17 (by decide) (by decide))
                                (not_prot_sys 18 (by decide) (by decide))
                                (hSGe _ (by omega)) (hSGe _ (by omega)) (hSGe _ (by omega)) (hSGe _ (by omega))
                            · simp [ProgAllowed, InstrAllowed, hNotProt regBank (by simp [regBank, sysReg])]
                            · exact ramLoadAtBankCode_progAllowed _ _ _
                                (not_prot_sys 20 (by decide) (by decide)) (not_prot_sys 15 (by decide) (by decide))
                                (not_prot_sys 19 (by decide) (by decide)) (not_prot_sys 16 (by decide) (by decide))
                                (not_prot_sys 17 (by decide) (by decide)) (not_prot_sys 18 (by decide) (by decide))
                                fun t ht _ => hSGe t (by omega)
                            · simp [ProgAllowed, InstrAllowed, hSGe P.r1HandlePC (by omega)]
                          · by_cases c11 : pc < P.advHaltPC
                            · refine progAllowed_getElem hAdvQRetP ?_ (by omega) (by rw [P.advQRetSeg_length]; omega)
                              unfold FB3AParams.advQRetSeg
                              refine progAllowed_append (progAllowed_append ?_ ?_) ?_
                              · simp [ProgAllowed, InstrAllowed, hSAb,
                                  hNotProt regTmp1 (by simp [regTmp1, sysReg]),
                                  hNotProt regOutPtr (by simp [regOutPtr, sysReg]),
                                  hNotProt regOutLen (by simp [regOutLen, sysReg]),
                                  hNotProt regStage (by simp [regStage, sysReg]),
                                  hNotProt regALen (by simp [regALen, sysReg]),
                                  hNotProt regAOut (by simp [regAOut, sysReg])]
                              · exact concatPackToACode_progAllowed _
                                  (not_prot_sys 20 (by decide) (by decide)) (not_prot_sys 19 (by decide) (by decide))
                                  (not_prot_sys 16 (by decide) (by decide)) (not_prot_sys 17 (by decide) (by decide))
                                  (not_prot_sys 18 (by decide) (by decide)) fun t ht _ => hSGe t (by omega)
                              · simp [ProgAllowed, InstrAllowed, hNotProt regRetIdx (by simp [regRetIdx, sysReg]),
                                  hSGe P.advDispPC (by dsimp only [FB3AParams.advDispPC]; unfold advDispBasePC; omega)]
                            · by_cases c12 : pc < P.r1HaltPC
                              · refine progAllowed_getElem hAdvHaltP ?_ (by omega) (by rw [P.advHaltSeg_length]; omega)
                                unfold FB3AParams.advHaltSeg extractBoolBitCode loadBoolAtBankCode
                                simp [ProgAllowed, InstrAllowed,
                                  hSGe (P.advHaltPC + 5) (by omega), hSGe P.r1FinPC (by omega),
                                  hNotProt regBank (by simp [regBank, sysReg]),
                                  hNotProt regTmp1 (by simp [regTmp1, sysReg]),
                                  hNotProt (sBit fb3aJ0) (by simp [sBit, fb3aJ0, fR])]
                              · by_cases c13 : pc < P.r1QPC
                                · refine progAllowed_getElem hR1HaltP ?_ (by omega) (by rw [P.r1HaltSeg_length]; omega)
                                  unfold FB3AParams.r1HaltSeg extractBoolBitCode loadBoolAtBankCode
                                  have hSF : P.SafeJumpTarget P.r2FinPC :=
                                    ⟨by omega, by omega, fun b hb hIn => by rcases hNo1 b hb with h1 | h2 <;> omega⟩
                                  simp [ProgAllowed, InstrAllowed, hSGe (P.r1HaltPC + 5) (by omega), hSF,
                                    hNotProt regBank (by simp [regBank, sysReg]),
                                    hNotProt regTmp1 (by simp [regTmp1, sysReg]),
                                    hNotProt (sBit fb3aJ1) (by simp [sBit, fb3aJ1, fR])]
                                · by_cases c14 : pc < P.r1GameQPC
                                  · refine progAllowed_getElem hR1QP ?_ (by omega) (by rw [P.r1QSeg_length]; omega)
                                    unfold FB3AParams.r1QSeg stagePhaseRouterCode qRouter2Code
                                    simp [ProgAllowed, InstrAllowed, hSR1H, hSGe P.r1GameQPC (by omega),
                                      hNotProt regTmp1 (by simp [regTmp1, sysReg]),
                                      hNotProt (sSavePh fb3aJ0) (by simp [sSavePh, fb3aJ0, fR]),
                                      hNotProt (regHubCaller hrChain) (by simp [regHubCaller, fR])]
                                  · by_cases c15 : pc < P.r1GameRetPC
                                    · refine progAllowed_getElem hR1GameQP ?_ (by omega) (by rw [P.r1GameQSeg_length]; omega)
                                      have hSR2H : P.SafeJumpTarget P.r2HandlePC :=
                                        ⟨by omega, by omega, fun b hb hIn => by rcases hNo0 b hb with h1 | h2 <;> omega⟩
                                      unfold FB3AParams.r1GameQSeg wordShiftRight1PackCode fbKindGuardCode
                                      refine progAllowed_append (progAllowed_append (progAllowed_append
                                        (progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_) ?_) ?_) ?_
                                      · simp [ProgAllowed, InstrAllowed,
                                          hNotProt (sSaveOut fb3aJ0) (by simp [sSaveOut, fb3aJ0, fR]),
                                          hNotProt (sSaveRet fb3aJ0) (by simp [sSaveRet, fb3aJ0, fR]),
                                          hNotProt regOutPtr (by simp [regOutPtr, sysReg]),
                                          hNotProt regOutLen (by simp [regOutLen, sysReg]),
                                          hNotProt regStage (by simp [regStage, sysReg])]
                                      · simp [ProgAllowed, InstrAllowed,
                                          hSGe (P.r1GameQPC + 5 + 5) (by omega),
                                          hSGe (P.r1GameQPC + 5 + 16) (by omega),
                                          hSGe (P.r1GameQPC + 5 + 24) (by omega),
                                          hNotProt regSrcB (by simp [regSrcB, sysReg]),
                                          hNotProt regCur (by simp [regCur, sysReg]),
                                          hNotProt regPaused (by simp [regPaused, sysReg]),
                                          hNotProt regOutPtr (by simp [regOutPtr, sysReg]),
                                          hNotProt regTmp1 (by simp [regTmp1, sysReg]),
                                          hNotProt regTmp2 (by simp [regTmp2, sysReg]),
                                          hNotProt regTmp3 (by simp [regTmp3, sysReg])]
                                      · simp [ProgAllowed, InstrAllowed, hSAb,
                                          hNotProt (sSaveQLen fb3aJ0) (by simp [sSaveQLen, fb3aJ0, fR]),
                                          hNotProt regTmp1 (by simp [regTmp1, sysReg])]
                                      · simp [ProgAllowed, InstrAllowed, hSAb,
                                          hSGe (P.r1GameQPC + 32 + 10) (by omega),
                                          hSGe (P.r1GameQPC + 32 + 12) (by omega),
                                          hNotProt regCur (by simp [regCur, sysReg]),
                                          hNotProt regTmp3 (by simp [regTmp3, sysReg]),
                                          hNotProt regTmp1 (by simp [regTmp1, sysReg]),
                                          hNotProt fbBhTot (by simp [fbBhTot, fR]),
                                          hNotProt fbKindCnt0 (by simp [fbKindCnt0, fR]),
                                          hNotProt fbKindCnt1 (by simp [fbKindCnt1, fR])]
                                      · simp [ProgAllowed, InstrAllowed, hNotProt regBank (by simp [regBank, sysReg])]
                                      · exact ramLoadAtBankCode_progAllowed _ _ _
                                          (not_prot_sys 20 (by decide) (by decide)) (not_prot_sys 15 (by decide) (by decide))
                                          (not_prot_sys 19 (by decide) (by decide)) (not_prot_sys 16 (by decide) (by decide))
                                          (not_prot_sys 17 (by decide) (by decide)) (not_prot_sys 18 (by decide) (by decide))
                                          fun t ht _ => hSGe t (by omega)
                                      · simp [ProgAllowed, InstrAllowed, hSR2H]
                                    · by_cases c16 : pc < P.finalHaltPC
                                      · refine progAllowed_getElem hR1GameRetP ?_ (by omega) (by rw [P.r1GameRetSeg_length]; omega)
                                        unfold FB3AParams.r1GameRetSeg wordShiftLeft1Code
                                        refine progAllowed_append (progAllowed_append (progAllowed_append
                                          (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_) ?_) ?_
                                        · simp [ProgAllowed, InstrAllowed, hSAb,
                                            hNotProt regTmp1 (by simp [regTmp1, sysReg]),
                                            hNotProt regStage (by simp [regStage, sysReg]),
                                            hNotProt regALen (by simp [regALen, sysReg]),
                                            hNotProt regAOut (by simp [regAOut, sysReg])]
                                        · exact concatPackToACode_progAllowed _
                                            (not_prot_sys 20 (by decide) (by decide)) (not_prot_sys 19 (by decide) (by decide))
                                            (not_prot_sys 16 (by decide) (by decide)) (not_prot_sys 17 (by decide) (by decide))
                                            (not_prot_sys 18 (by decide) (by decide)) fun t ht _ => hSGe t (by omega)
                                        · simp [ProgAllowed, InstrAllowed,
                                            hNotProt regOutPtr (by simp [regOutPtr, sysReg]),
                                            hNotProt regOutLen (by simp [regOutLen, sysReg]),
                                            hNotProt regStage (by simp [regStage, sysReg]),
                                            hNotProt regPaused (by simp [regPaused, sysReg])]
                                        · simp [ProgAllowed, InstrAllowed,
                                            hSGe (P.r1GameRetPC + 55 + 5) (by omega),
                                            hSGe (P.r1GameRetPC + 55 + 16) (by omega),
                                            hSGe (P.r1GameRetPC + 55 + 24) (by omega),
                                            hNotProt regSrcB (by simp [regSrcB, sysReg]),
                                            hNotProt regCur (by simp [regCur, sysReg]),
                                            hNotProt regPaused (by simp [regPaused, sysReg]),
                                            hNotProt regOutPtr (by simp [regOutPtr, sysReg]),
                                            hNotProt regTmp1 (by simp [regTmp1, sysReg]),
                                            hNotProt regTmp2 (by simp [regTmp2, sysReg]),
                                            hNotProt regTmp3 (by simp [regTmp3, sysReg])]
                                        · simp [ProgAllowed, InstrAllowed,
                                            hNotProt regOutLen (by simp [regOutLen, sysReg]),
                                            hNotProt regRetIdx (by simp [regRetIdx, sysReg])]
                                        · refine idxTableCode_progAllowed _ _ (not_prot_sys 16 (by decide) (by decide)) hSAb _ _ ?_
                                          intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                                          rcases ht with rfl | rfl | rfl <;>
                                            exact hSGe _ (by
                                              dsimp only [FB3AParams.r1InitDisp, FB3AParams.r1HandleDisp,
                                                FB3AParams.r1FinDisp]
                                              unfold relocCallDispPC2; omega)
                                      · by_cases c17 : pc < P.advBasePC
                                        · refine progAllowed_getElem hFinHaltP ?_ (by omega) (by rw [P.finalHaltSeg_length]; omega)
                                          simp [FB3AParams.finalHaltSeg, ProgAllowed, InstrAllowed, hSAb]
                                        · refine progAllowed_getElem hAdvP ?_ (by omega) (by omega)
                                          exact compileAdvUnit_progAllowed _ _ _ _ _ _ _ _ _ _ _ _
                                            not_prot_fA
                                            (not_prot_sys 10 (by decide) (by decide))
                                            (not_prot_sys 11 (by decide) (by decide))
                                            (not_prot_sys 12 (by decide) (by decide))
                                            (not_prot_sys 13 (by decide) (by decide))
                                            (not_prot_sys 16 (by decide) (by decide))
                                            (hSGe _ (by omega)) (hSGe _ (by omega)) hSAb
                                            fun t ht => hSGe t (by omega)

end ProgramClassification

/-! ## §3. 6-Class Syntactic Budget Invariant & Step Preservation -/

section CapInvariant

@[expose] def capInit (P : FB3AParams) : FB3ACapCls → ℕ
  | .mp => P.c_R1_cap + P.c_R2_cap
  | .tot => P.q_tot_cap
  | .ro => P.q_ro_cap
  | .send => P.q_send_cap
  | .recv => P.q_recv_cap
  | .on => P.q_on_cap

@[expose] def capLive (P : FB3AParams) (cls : FB3ACapCls) (regs : Fin P.regs → ℕ) : ℕ :=
  match cls with
  | .mp => regs fbCapR1Mp + regs fbCapR2Mp
  | .tot => regs fbCapTot
  | .ro => regs fbCapRo
  | .send => regs fbCapSend
  | .recv => regs fbCapRecv
  | .on => regs fbCapOn

@[expose] def pendingKiHub (cls : FB3ACapCls) (off w0 : ℕ) : ℕ :=
  match cls with
  | .mp => 0
  | .tot => if 14 ≤ off then 1 else 0
  | .ro => if off = 35 ∨ (off = 36 ∧ w0 &&& 2047 = 431) then 1 else 0
  | .on => if (20 ≤ off ∧ off ≤ 32) ∨ (off = 36 ∧ w0 &&& 2047 ≠ 431) then 1 else 0
  | .send => if off = 29 ∨ (off = 36 ∧ w0 &&& 2047 ≠ 431 ∧ w0 &&& 507 = 107) then 1 else 0
  | .recv => if off = 32 ∨ (off = 36 ∧ w0 &&& 2047 ≠ 431 ∧ w0 &&& 507 = 123) then 1 else 0

@[expose] def pendingAt (P : FB3AParams) (cls : FB3ACapCls) (pc : ℕ)
    (regs : Fin P.regs → ℕ) : ℕ :=
  if 36 ≤ pc ∧ pc ≤ 72 then
    pendingKiHub cls (pc - 36) (regs regCur)
  else match P.findMPrimBlock pc with
    | some b => if cls = .mp ∧ pc = b.startPC + 6 then 1 else 0
    | none => 0

@[expose] def cfgCapB (P : FB3AParams) (cls : FB3ACapCls) (c : RAMCfg P.regs) : ℕ :=
  if c.pc < 19 then capInit P cls
  else capLive P cls c.data.regs + pendingAt P cls c.pc c.data.regs

/-- Per-offset invariant inside a 7-instruction MPrimGA block (`off = pc - b.startPC ∈ 0..6`). -/
@[expose] def MPrimBlkInv (P : FB3AParams) (b : MPrimBlock P.r_A) (off : ℕ)
    (d : RAMData P.regs) : Prop :=
  match off with
  | 0 => True
  | 1 => d.regs b.rLen ≠ 0
  | 2 => d.regs b.rLen ≠ 0 ∧ d.regs regCur = d.mem (d.regs b.rPtr)
  | 3 => d.regs b.rLen ≠ 0 ∧ d.regs regCur = d.mem (d.regs b.rPtr) ∧
         d.regs regTmp3 = d.regs regCur &&& 1
  | 4 => d.regs b.rLen ≠ 0 ∧ d.regs regCur = d.mem (d.regs b.rPtr) ∧ d.regs regCur &&& 1 = 0
  | 5 => d.regs b.rLen ≠ 0 ∧ d.regs regCur = d.mem (d.regs b.rPtr) ∧ d.regs regCur &&& 1 = 0 ∧
         1 ≤ d.regs b.capR
  | 6 => d.regs b.rLen ≠ 0 ∧ d.regs regCur = d.mem (d.regs b.rPtr) ∧ d.regs regCur &&& 1 = 0
  | _ => False

/-- Core verified `KeyIndQuery` header invariant inside `kiCapHubCore` (`off ≥ 12`). -/
@[expose] def KiBase12 (P : FB3AParams) (d : RAMData P.regs) : Prop :=
  d.regs regALen ≠ 0 ∧
  d.regs regCur = d.mem (d.regs regAPtr) ∧
  d.regs regCur &&& 1 ≠ 0 ∧
  d.regs regALen ≤ min (P.n_ki + 1) (2 ^ P.w - 1) ∧
  d.regs regCur &&& 682 ≠ 682 ∧
  d.regs regCur &&& 426 ≠ 170

/-- Per-offset invariant inside the 37-instruction `kiCapHubCore` (`off = pc - 36 ∈ 0..36`). -/
@[expose] def KiHubBlkInv (P : FB3AParams) (off : ℕ) (d : RAMData P.regs) : Prop :=
  let b4 := d.regs regALen ≠ 0 ∧ d.regs regCur = d.mem (d.regs regAPtr) ∧
            d.regs regCur &&& 1 ≠ 0 ∧ d.regs regALen ≤ min (P.n_ki + 1) (2 ^ P.w - 1)
  let b8 := b4 ∧ d.regs regCur &&& 682 ≠ 682
  let b12 := KiBase12 P d
  let bOn := b12 ∧ d.regs regCur &&& 2047 ≠ 431
  match off with
  | 0 => True
  | 1 => d.regs regALen ≠ 0
  | 2 => d.regs regALen ≠ 0 ∧ d.regs regCur = d.mem (d.regs regAPtr)
  | 3 => d.regs regALen ≠ 0 ∧ d.regs regCur = d.mem (d.regs regAPtr) ∧
         d.regs regTmp3 = d.regs regCur &&& 1
  | 4 => d.regs regALen ≠ 0 ∧ d.regs regCur = d.mem (d.regs regAPtr) ∧ d.regs regCur &&& 1 ≠ 0
  | 5 => b4
  | 6 => b4 ∧ d.regs regTmp3 = 682
  | 7 => b4 ∧ d.regs regTmp3 = 682 ∧ d.regs regSrcB = d.regs regCur &&& 682
  | 8 => b8
  | 9 => b8 ∧ d.regs regTmp3 = 426
  | 10 => b8 ∧ d.regs regSrcB = d.regs regCur &&& 426
  | 11 => b8 ∧ d.regs regSrcB = d.regs regCur &&& 426 ∧ d.regs regTmp3 = 170
  | 12 => b12
  | 13 => b12 ∧ 1 ≤ d.regs fbCapTot
  | 14 => b12
  | 15 => b12 ∧ d.regs regTmp3 = 2047
  | 16 => b12 ∧ d.regs regSrcB = d.regs regCur &&& 2047
  | 17 => b12 ∧ d.regs regSrcB = d.regs regCur &&& 2047 ∧ d.regs regTmp3 = 431
  | 18 => bOn
  | 19 => bOn ∧ 1 ≤ d.regs fbCapOn
  | 20 => bOn
  | 21 => bOn ∧ d.regs regTmp3 = 507
  | 22 => bOn ∧ d.regs regSrcB = d.regs regCur &&& 507
  | 23 => bOn ∧ d.regs regSrcB = d.regs regCur &&& 507 ∧ d.regs regTmp3 = 107
  | 24 => bOn ∧ d.regs regSrcB = d.regs regCur &&& 507 ∧ d.regs regCur &&& 507 ≠ 107
  | 25 => bOn ∧ d.regs regSrcB = d.regs regCur &&& 507 ∧ d.regs regCur &&& 507 ≠ 107 ∧
          d.regs regTmp3 = 123
  | 26 => bOn ∧ d.regs regCur &&& 507 ≠ 107 ∧ d.regs regCur &&& 507 ≠ 123
  | 27 => bOn ∧ d.regs regCur &&& 507 = 107
  | 28 => bOn ∧ d.regs regCur &&& 507 = 107 ∧ 1 ≤ d.regs fbCapSend
  | 29 => bOn ∧ d.regs regCur &&& 507 = 107
  | 30 => bOn ∧ d.regs regCur &&& 507 = 123
  | 31 => bOn ∧ d.regs regCur &&& 507 = 123 ∧ 1 ≤ d.regs fbCapRecv
  | 32 => bOn ∧ d.regs regCur &&& 507 = 123
  | 33 => b12 ∧ d.regs regCur &&& 2047 = 431
  | 34 => b12 ∧ d.regs regCur &&& 2047 = 431 ∧ 1 ≤ d.regs fbCapRo
  | 35 => b12 ∧ d.regs regCur &&& 2047 = 431
  | 36 => b12
  | _ => False

/-- Syntactic configuration invariant for `P.prog`. -/
@[expose] def CapInv (P : FB3AParams) (c : RAMCfg P.regs) : Prop :=
  if c.pc < 19 then
    (1 ≤ c.pc → c.data.regs regZero = 0) ∧
    (2 ≤ c.pc → c.data.regs regOne = 1) ∧
    (3 ≤ c.pc → c.data.regs regW = P.w) ∧
    (8 ≤ c.pc → c.data.regs fbMaxKiLen = min (P.n_ki + 1) (2 ^ P.w - 1)) ∧
    (9 ≤ c.pc → c.data.regs fbCapR1Mp ≤ P.c_R1_cap) ∧
    (10 ≤ c.pc → c.data.regs fbCapR2Mp ≤ P.c_R2_cap) ∧
    (11 ≤ c.pc → c.data.regs fbCapRo ≤ P.q_ro_cap) ∧
    (12 ≤ c.pc → c.data.regs fbCapSend ≤ P.q_send_cap) ∧
    (13 ≤ c.pc → c.data.regs fbCapRecv ≤ P.q_recv_cap) ∧
    (14 ≤ c.pc → c.data.regs fbCapOn ≤ P.q_on_cap) ∧
    (15 ≤ c.pc → c.data.regs fbCapTot ≤ P.q_tot_cap)
  else
    c.data.regs regZero = 0 ∧
    c.data.regs regOne = 1 ∧
    c.data.regs regW = P.w ∧
    c.data.regs fbMaxKiLen = min (P.n_ki + 1) (2 ^ P.w - 1) ∧
    (36 ≤ c.pc ∧ c.pc ≤ 72 → KiHubBlkInv P (c.pc - 36) c.data) ∧
    (∀ b, P.findMPrimBlock c.pc = some b → MPrimBlkInv P b (c.pc - b.startPC) c.data)

private theorem capLive_update_not_prot (P : FB3AParams) (cls : FB3ACapCls)
    (regs : Fin P.regs → ℕ) (d : Fin P.regs) (v : ℕ) (hNP : isAnyProtectedReg d = false) :
    capLive P cls (Function.update regs d v) = capLive P cls regs := by
  have hU : ∀ rg : Fin P.regs, isAnyProtectedReg rg = true → Function.update regs d v rg = regs rg :=
    fun _ hP => update_not_prot hNP hP
  cases cls <;> simp only [capLive]
  · rw [hU fbCapR1Mp (by simp [isAnyProtectedReg, isCapGuardReg]),
        hU fbCapR2Mp (by simp [isAnyProtectedReg, isCapGuardReg])]
  all_goals exact hU _ (by simp [isAnyProtectedReg, isCapGuardReg])

/-- Unified cap-decrement accounting across all 7 cap guard registers (`fbCap*`). -/
private theorem capLive_update_sub1 (P : FB3AParams) (regs : Fin P.regs → ℕ)
    (capCls : FB3ACapCls) (capR : Fin P.regs) (hPos : 1 ≤ regs capR)
    (hCap : match capCls with
      | .mp => capR = fbCapR1Mp ∨ capR = fbCapR2Mp
      | .tot => capR = fbCapTot
      | .ro => capR = fbCapRo
      | .send => capR = fbCapSend
      | .recv => capR = fbCapRecv
      | .on => capR = fbCapOn) :
    ∀ cls, capLive P cls (Function.update regs capR (regs capR - 1)) +
      (if cls = capCls then 1 else 0) = capLive P cls regs := by
  intro cls
  cases capCls
  · rcases hCap with rfl | rfl <;>
      (cases cls <;> simp only [capLive, reduceCtorEq, ↓reduceIte, Function.update_self] <;>
        (repeat rw [upd_ne_val (by simp [fbCapR1Mp, fbCapR2Mp, fbCapTot, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fR])]) <;>
        omega)
  all_goals
    subst hCap
    cases cls <;> simp only [capLive, reduceCtorEq, ↓reduceIte, Function.update_self] <;>
      (repeat rw [upd_ne_val (by simp [fbCapR1Mp, fbCapR2Mp, fbCapTot, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fR])]) <;>
      omega

private theorem kiBase12_set_of_val (P : FB3AParams) {d : RAMData P.regs}
    {rg : Fin P.regs} {v : ℕ} (hB : KiBase12 P d)
    (h10 : rg.val ≠ 10) (h11 : rg.val ≠ 11) (h19 : rg.val ≠ 19) :
    KiBase12 P (d.set rg v) := by
  unfold KiBase12 at hB ⊢
  rw [set_regs_eq, set_mem_eq,
    upd_ne_val (b := regALen) (by simp [regALen, sysReg]; omega),
    upd_ne_val (b := regAPtr) (by simp [regAPtr, sysReg]; omega),
    upd_ne_val (b := regCur) (by simp [regCur, sysReg]; omega)]
  exact hB

private theorem postBoot_at_safeTarget (P : FB3AParams) {t : ℕ} (hT : P.SafeJumpTarget t)
    (d : RAMData P.regs)
    (hZ : d.regs regZero = 0) (h1 : d.regs regOne = 1) (hW : d.regs regW = P.w)
    (hM : d.regs fbMaxKiLen = min (P.n_ki + 1) (2 ^ P.w - 1)) :
    CapInv P ⟨t, d, 0, 0, ∅⟩ ∧ ∀ cls, pendingAt P cls t d.regs = 0 := by
  obtain ⟨h19, hNoKi, hNoMp⟩ := hT
  have hGe19 : ¬ t < 19 := by omega
  refine ⟨?_, fun cls => ?_⟩
  · unfold CapInv; simp only [hGe19, ↓reduceIte]
    refine ⟨hZ, h1, hW, hM, fun hKi => ?_, fun b hb => ?_⟩
    · have ht36 : t = 36 := by omega
      subst ht36; simp [KiHubBlkInv]
    · obtain ⟨hMem, _, _⟩ := P.findMPrimBlock_some_mem hb
      have h0 : t = b.startPC := by have := hNoMp b hMem; omega
      rw [h0, Nat.sub_self]; simp [MPrimBlkInv]
  · unfold pendingAt
    split_ifs with hKi
    · have ht36 : t = 36 := by omega
      subst ht36; cases cls <;> simp [pendingKiHub]
    · cases hF : P.findMPrimBlock t with
      | none => rfl
      | some b =>
          obtain ⟨hMem, _, _⟩ := P.findMPrimBlock_some_mem hF
          have h0 : t = b.startPC := by have := hNoMp b hMem; omega
          simp [h0]

private theorem capInv_of_eq_pc_data (P : FB3AParams) {c₁ c₂ : RAMCfg P.regs}
    (h : CapInv P c₁) (hpc : c₁.pc = c₂.pc) (hd : c₁.data = c₂.data) :
    CapInv P c₂ := by
  unfold CapInv at h ⊢; rwa [← hpc, ← hd]

private theorem cfgCapB_ge19 (P : FB3AParams) (cls : FB3ACapCls) {c : RAMCfg P.regs}
    (h : 19 ≤ c.pc) :
    cfgCapB P cls c = capLive P cls c.data.regs + pendingAt P cls c.pc c.data.regs := by
  unfold cfgCapB; simp [show ¬ c.pc < 19 by omega]

/-- Step preservation inside `bootSeg` (`c.pc < 19`), polymorphic over `spec`. -/
private theorem boot_step_capInv {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : FB3AParams) {maxTime : ℕ} {c c' : RAMCfg P.regs}
    (hpc19 : c.pc < 19) (hInv : CapInv P c)
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec)
      P.w RAMMacros.none maxTime P.prog c)) :
    CapInv P c' ∧ ∀ cls, cfgCapB P cls c' ≤ cfgCapB P cls c := by
  have hPC := P.pcEqs
  obtain ⟨hBootP, _⟩ := P.prog_segments
  have hAt : ∀ k (hk : k < 19), P.prog[k]? = some (P.bootSeg[k]'hk) := fun k hk => by
    have := hBootP k hk; rwa [Nat.zero_add] at this
  unfold CapInv at hInv; simp only [hpc19, ↓reduceIte] at hInv
  obtain ⟨hZ, h1, hW, hM, hR1, hR2, hRo, hSe, hRe, hOn, hTo⟩ := hInv
  have hB0 : ∀ cls, cfgCapB P cls c = capInit P cls := fun cls => by unfold cfgCapB; simp [hpc19]
  by_cases h18 : c.pc = 18
  · have hp : P.prog[c.pc]? = some (.jump P.r2InitPC) := by
      rw [h18]; simpa [FB3AParams.bootSeg] using hAt 18 (by decide)
    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
    have hSafe80 : P.SafeJumpTarget P.r2InitPC :=
      ⟨by omega, by omega, fun b hb hIn => by
        rcases allMPrimBlocks_mem_cases P hb with h | h | h | h <;> omega⟩
    obtain ⟨hCI, hP0⟩ := postBoot_at_safeTarget P hSafe80 c.data
      (hZ (by omega)) (h1 (by omega)) (hW (by omega)) (hM (by omega))
    refine ⟨capInv_of_eq_pc_data P hCI hpc'.symm hd'.symm, fun cls => ?_⟩
    rw [hB0 cls, cfgCapB_ge19 P cls (by rw [hpc']; omega), hpc', hd', hP0 cls, Nat.add_zero]
    cases cls <;> simp only [capLive, capInit]
    · have := hR1 (by omega); have := hR2 (by omega); omega
    · exact hTo (by omega)
    · exact hRo (by omega)
    · exact hSe (by omega)
    · exact hRe (by omega)
    · exact hOn (by omega)
  · have hlt18 : c.pc < 18 := by omega
    have stepC : ∀ (k : ℕ) (_ : k < 18) {d : Fin P.regs} {v : ℕ},
        c.pc = k → P.prog[k]? = some (.const d v) →
        (let r' := Function.update c.data.regs d v
         (1 ≤ k + 1 → r' regZero = 0) ∧ (2 ≤ k + 1 → r' regOne = 1) ∧
         (3 ≤ k + 1 → r' regW = P.w) ∧
         (8 ≤ k + 1 → r' fbMaxKiLen = min (P.n_ki + 1) (2 ^ P.w - 1)) ∧
         (9 ≤ k + 1 → r' fbCapR1Mp ≤ P.c_R1_cap) ∧ (10 ≤ k + 1 → r' fbCapR2Mp ≤ P.c_R2_cap) ∧
         (11 ≤ k + 1 → r' fbCapRo ≤ P.q_ro_cap) ∧ (12 ≤ k + 1 → r' fbCapSend ≤ P.q_send_cap) ∧
         (13 ≤ k + 1 → r' fbCapRecv ≤ P.q_recv_cap) ∧ (14 ≤ k + 1 → r' fbCapOn ≤ P.q_on_cap) ∧
         (15 ≤ k + 1 → r' fbCapTot ≤ P.q_tot_cap)) →
        CapInv P c' ∧ ∀ cls, cfgCapB P cls c' ≤ cfgCapB P cls c := by
      intro k hk d v hck hp hBody
      obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst (hck ▸ hp)
      have hlt19 : c'.pc < 19 := by omega
      refine ⟨?_, fun cls => by rw [hB0 cls]; unfold cfgCapB; simp [hlt19]⟩
      unfold CapInv; simp only [hlt19, ↓reduceIte]; rw [hpc', hck, hd', set_regs_eq]
      exact hBody
    rcases hpc : c.pc with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n18
    all_goals
      first
      | omega
      | ( have hp := hAt c.pc hpc19
          simp only [hpc, FB3AParams.bootSeg, List.getElem_cons_succ, List.getElem_cons_zero] at hp
          refine stepC _ (by decide) hpc hp ?_
          dsimp only
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
            first
            | omega
            | (rw [Function.update_self]; try exact Nat.min_le_left _ _; done)
            | (rw [upd_ne_val (by dsimp only [regZero, regOne, regW, regBank, regBankSz, sBank, sFuel1,
                  fb3aJ0, fbMaxKiLen, fbCapR1Mp, fbCapR2Mp, fbCapRo, fbCapSend, fbCapRecv, fbCapOn,
                  fbCapTot, fbBhTot, fbKindCnt0, fbKindCnt1, sysReg, fR]; decide)];
               first | exact hZ (by omega) | exact h1 (by omega) | exact hW (by omega)
                     | exact hM (by omega) | exact hR1 (by omega) | exact hR2 (by omega)
                     | exact hRo (by omega) | exact hSe (by omega) | exact hRe (by omega)
                     | exact hOn (by omega) | exact hTo (by omega)))

/-- Step preservation for any inert instruction (`19 ≤ pc`, outside `36..72` and `allMPrimBlocks`),
polymorphic over `spec`. -/
private theorem inert_step_capInv {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : FB3AParams) {maxTime : ℕ} {c c' : RAMCfg P.regs} {ins : RAMInstr P.regs}
    (h19 : 19 ≤ c.pc) (hNotKi : ¬ (36 ≤ c.pc ∧ c.pc ≤ 72))
    (hNone : P.findMPrimBlock c.pc = none) (hp : P.prog[c.pc]? = some ins)
    (hAll : InstrAllowed (fun rg => !isAnyProtectedReg rg) P.SafeJumpTarget ins)
    (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1) (hW : c.data.regs regW = P.w)
    (hM : c.data.regs fbMaxKiLen = min (P.n_ki + 1) (2 ^ P.w - 1))
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec)
      P.w RAMMacros.none maxTime P.prog c)) :
    CapInv P c' ∧ ∀ cls, cfgCapB P cls c' ≤ cfgCapB P cls c := by
  have hPendC : ∀ cls, pendingAt P cls c.pc c.data.regs = 0 := fun cls => by
    unfold pendingAt; simp [hNotKi, hNone]
  have hNextSafe : P.SafeJumpTarget (c.pc + 1) :=
    ⟨by omega, by omega, fun b hb hIn => by
      have hEq := P.findMPrimBlock_eq_some_of_mem hb (pc := c.pc) (by omega) (by omega)
      rw [hNone] at hEq; simp at hEq⟩
  have mkNext : ∀ {t : ℕ} {d' : RAMData P.regs},
      c'.pc = t → c'.data = d' → P.SafeJumpTarget t →
      d'.regs regZero = 0 → d'.regs regOne = 1 → d'.regs regW = P.w →
      d'.regs fbMaxKiLen = min (P.n_ki + 1) (2 ^ P.w - 1) →
      (∀ cls, capLive P cls d'.regs = capLive P cls c.data.regs) →
      CapInv P c' ∧ ∀ cls, cfgCapB P cls c' ≤ cfgCapB P cls c := by
    intro t d' hpc' hd' hST hZ' h1' hW' hM' hLive
    obtain ⟨hCI, hP0⟩ := postBoot_at_safeTarget P hST d' hZ' h1' hW' hM'
    refine ⟨capInv_of_eq_pc_data P hCI hpc'.symm hd'.symm, fun cls => ?_⟩
    rw [cfgCapB_ge19 P cls (by rw [hpc']; exact hST.1), cfgCapB_ge19 P cls h19,
      hpc', hd', hP0 cls, hPendC cls, hLive cls]
  have mkSet : ∀ {d : Fin P.regs} {v : ℕ}, (!isAnyProtectedReg d) = true →
      c'.pc = c.pc + 1 → c'.data = c.data.set d v →
      CapInv P c' ∧ ∀ cls, cfgCapB P cls c' ≤ cfgCapB P cls c := by
    intro d v hOK hpc' hd'
    have hNP : isAnyProtectedReg d = false := by cases h : isAnyProtectedReg d <;> simp [h] at hOK ⊢
    obtain ⟨hZ', h1', hW', hM'⟩ := upd_consts_of_not_prot P (v := v) hNP hZ h1 hW hM
    exact mkNext hpc' hd' hNextSafe hZ' h1' hW' hM' (fun cls => capLive_update_not_prot P cls _ _ _ hNP)
  cases ins with
  | const _ _ | bin _ _ _ _ => obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp; exact mkSet hAll hpc' hd'
  | copy _ _ | load _ _ => obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp; exact mkSet hAll hpc' hd'
  | store _ _ =>
      obtain ⟨hpc', hregs', _⟩ := next_of_ramStepWithin hst hp
      exact mkNext hpc' rfl hNextSafe (by rw [hregs']; exact hZ) (by rw [hregs']; exact h1)
        (by rw [hregs']; exact hW) (by rw [hregs']; exact hM) (fun _ => by rw [hregs'])
  | jump _ =>
      obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
      exact mkNext hpc' hd' hAll hZ h1 hW hM (fun _ => rfl)
  | branch cnd _ =>
      obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
      by_cases hC : evalCond cnd c.data.regs = true
      · simp only [hC, ↓reduceIte] at hpc'; exact mkNext hpc' hd' hAll hZ h1 hW hM (fun _ => rfl)
      · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hpc'
        exact mkNext hpc' hd' hNextSafe hZ h1 hW hM (fun _ => rfl)
  | rand _ _ => obtain ⟨_, _, hpc', hd'⟩ := next_of_ramStepWithin hst hp; exact mkSet hAll hpc' hd'
  | query _ _ _ _ => exact False.elim hAll
  | «macro» _ _ _ _ _ | halt _ _ => exact False.elim (next_of_ramStepWithin hst hp)

private theorem r2MPrimBlocksAux_gap {r₂ : ℕ} :
    ∀ (curPC : ℕ) (rem : RAMProgram r₂) (b₁ b₂ : ℕ × Fin r₂ × Fin r₂),
      b₁ ∈ r2MPrimBlocksAux curPC rem → b₂ ∈ r2MPrimBlocksAux curPC rem →
      b₁.1 = b₂.1 ∨ b₁.1 + 21 ≤ b₂.1 ∨ b₂.1 + 21 ≤ b₁.1 := by
  intro curPC rem b₁ b₂ h1 h2
  induction rem generalizing curPC with
  | nil => simp [r2MPrimBlocksAux] at h1
  | cons x xs ih =>
      cases x with
      | query _ _ _ _ =>
          simp only [r2MPrimBlocksAux, List.mem_cons] at h1 h2
          rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
          · exact Or.inl rfl
          · have := (r2MPrimBlocksAux_mem_bounds (curPC + 21) xs b₂ h2').1; right; left; omega
          · have := (r2MPrimBlocksAux_mem_bounds (curPC + 21) xs b₁ h1').1; right; right; omega
          · exact ih (curPC + 21) h1' h2'
      | _ => exact ih (curPC + relocR2InstrLen _) h1 h2

private theorem allMPrimBlocks_gap (P : FB3AParams) {b₁ b₂ : MPrimBlock P.r_A}
    (h1 : b₁ ∈ P.allMPrimBlocks) (h2 : b₂ ∈ P.allMPrimBlocks) :
    b₁.startPC = b₂.startPC ∨ b₁.startPC + 14 ≤ b₂.startPC ∨ b₂.startPC + 14 ≤ b₁.startPC := by
  have hPC := P.pcEqs
  have hL0 : relocR2BodyLen P.R₂.initP ≤ P.u2Init := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.initP
  have hL1 : relocR2BodyLen P.R₂.handleP ≤ P.u2Handle := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.handleP
  have hL2 : relocR2BodyLen P.R₂.finishP ≤ P.u2Fin := relocR2BodyLen_le_unitLen P.hr₂ P.R₂.finishP
  simp only [FB3AParams.allMPrimBlocks, List.mem_cons, List.mem_append, List.mem_map] at h1 h2
  rcases h1 with rfl | (⟨x1, hx1, rfl⟩ | ⟨x1, hx1, rfl⟩) | ⟨x1, hx1, rfl⟩ <;>
    rcases h2 with rfl | (⟨x2, hx2, rfl⟩ | ⟨x2, hx2, rfl⟩) | ⟨x2, hx2, rfl⟩
  · exact Or.inl rfl
  · have := r2MPrimBlocksAux_mem_bounds P.r2InitPC P.R₂.initP x2 hx2; right; left; dsimp; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2HandlePC P.R₂.handleP x2 hx2; right; left; dsimp; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2FinPC P.R₂.finishP x2 hx2; right; left; dsimp; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2InitPC P.R₂.initP x1 hx1; right; right; dsimp; omega
  · rcases r2MPrimBlocksAux_gap P.r2InitPC P.R₂.initP x1 x2 hx1 hx2 with h | h | h <;>
      [exact Or.inl h; exact Or.inr (Or.inl (by dsimp; omega)); exact Or.inr (Or.inr (by dsimp; omega))]
  · have := r2MPrimBlocksAux_mem_bounds P.r2InitPC P.R₂.initP x1 hx1
    have := r2MPrimBlocksAux_mem_bounds P.r2HandlePC P.R₂.handleP x2 hx2; right; left; dsimp [relocR2BodyLen] at *; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2InitPC P.R₂.initP x1 hx1
    have := r2MPrimBlocksAux_mem_bounds P.r2FinPC P.R₂.finishP x2 hx2; right; left; dsimp [relocR2BodyLen] at *; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2HandlePC P.R₂.handleP x1 hx1; right; right; dsimp; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2HandlePC P.R₂.handleP x1 hx1
    have := r2MPrimBlocksAux_mem_bounds P.r2InitPC P.R₂.initP x2 hx2; right; right; dsimp [relocR2BodyLen] at *; omega
  · rcases r2MPrimBlocksAux_gap P.r2HandlePC P.R₂.handleP x1 x2 hx1 hx2 with h | h | h <;>
      [exact Or.inl h; exact Or.inr (Or.inl (by dsimp; omega)); exact Or.inr (Or.inr (by dsimp; omega))]
  · have := r2MPrimBlocksAux_mem_bounds P.r2HandlePC P.R₂.handleP x1 hx1
    have := r2MPrimBlocksAux_mem_bounds P.r2FinPC P.R₂.finishP x2 hx2; right; left; dsimp [relocR2BodyLen] at *; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2FinPC P.R₂.finishP x1 hx1; right; right; dsimp; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2FinPC P.R₂.finishP x1 hx1
    have := r2MPrimBlocksAux_mem_bounds P.r2InitPC P.R₂.initP x2 hx2; right; right; dsimp [relocR2BodyLen] at *; omega
  · have := r2MPrimBlocksAux_mem_bounds P.r2FinPC P.R₂.finishP x1 hx1
    have := r2MPrimBlocksAux_mem_bounds P.r2HandlePC P.R₂.handleP x2 hx2; right; right; dsimp [relocR2BodyLen] at *; omega
  · rcases r2MPrimBlocksAux_gap P.r2FinPC P.R₂.finishP x1 x2 hx1 hx2 with h | h | h <;>
      [exact Or.inl h; exact Or.inr (Or.inl (by dsimp; omega)); exact Or.inr (Or.inr (by dsimp; omega))]

/-- Step preservation and MPrimGA query invariants inside ANY 7-instruction MPrim block,
polymorphic over `spec`. -/
private theorem mprimBlk_step_capInv {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : FB3AParams) {maxTime : ℕ} {c : RAMCfg P.regs} {b : MPrimBlock P.r_A}
    (hFM : P.findMPrimBlock c.pc = some b)
    (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1) (hW : c.data.regs regW = P.w)
    (hM : c.data.regs fbMaxKiLen = min (P.n_ki + 1) (2 ^ P.w - 1))
    (hBInv : MPrimBlkInv P b (c.pc - b.startPC) c.data) :
    (∀ {c' : RAMCfg P.regs},
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) P.w RAMMacros.none maxTime P.prog c) →
      CapInv P c' ∧ ∀ cls, cfgCapB P cls c' ≤ cfgCapB P cls c) ∧
    (∀ {qPtr qLen qOut qOutLen : Fin P.regs},
      P.prog[c.pc]? = some (.query qPtr qLen qOut qOutLen) →
      qPtr = b.rPtr ∧ qLen = b.rLen ∧ 19 ≤ c.pc ∧
      c.data.regs regCur = c.data.mem (c.data.regs b.rPtr) ∧
      c.data.regs regCur &&& 1 = 0 ∧
      pendingAt P .mp c.pc c.data.regs = 1 ∧
      ∀ {c' : RAMCfg P.regs},
        RAMStep.next c' ∈ support (ramStepWithin (spec := spec) P.w RAMMacros.none maxTime P.prog c) →
        cfgCapB P .mp c' = capLive P .mp c.data.regs) := by
  obtain ⟨hbMem, hlo, hhi⟩ := P.findMPrimBlock_some_mem hFM
  obtain ⟨hAtB, hCapDisj, hPtrZ, hPtr1, hPtrCur, hPtrT3, hPtrMp1, hPtrMp2,
    hLenZ, hLen1, hLenCur, hLenT3, hLenMp1, hLenMp2,
    hOLZ, hOL1, hOLW, hOLM, hOLNP, hElseDisj⟩ := P.allMPrimBlocks_progAt hbMem
  have hPC := P.pcEqs
  have hb19 : 19 ≤ b.startPC := by
    rcases allMPrimBlocks_mem_cases P hbMem with h | h | h | h <;> omega
  have hNotKiRange : ∀ u, u ≤ 7 → ¬ (36 ≤ b.startPC + u ∧ b.startPC + u ≤ 72) := fun u hu hIn => by
    rcases allMPrimBlocks_mem_cases P hbMem with h | h | h | h <;> omega
  have hNotKiC : ¬ (36 ≤ c.pc ∧ c.pc ≤ 72) := by
    have := hNotKiRange (c.pc - b.startPC) (by omega)
    rwa [show b.startPC + (c.pc - b.startPC) = c.pc by omega] at this
  have hSafe7 : P.SafeJumpTarget (b.startPC + 7) :=
    ⟨by omega, fun h => hNotKiRange 7 le_rfl ⟨by omega, h.2⟩, fun b' hb' hIn => by
      rcases allMPrimBlocks_gap P hbMem hb' with h | h | h <;> omega⟩
  have hElseSafe : P.SafeJumpTarget b.elsePC := by
    rcases hElseDisj with hAb | ⟨h80, hEq8⟩
    · rw [hAb]; exact P.safeJumpTarget_abort
    · exact ⟨by omega, by omega, fun b' hb' hIn => by
        rcases allMPrimBlocks_gap P hbMem hb' with h | h | h <;> omega⟩
  have hPendC : ∀ cls, pendingAt P cls c.pc c.data.regs =
      if cls = .mp ∧ c.pc = b.startPC + 6 then 1 else 0 := fun cls => by
    unfold pendingAt; simp [hNotKiC, hFM]
  have mkSafe : ∀ {c' : RAMCfg P.regs} {t : ℕ}, c'.pc = t → c'.data = c.data → P.SafeJumpTarget t →
      CapInv P c' ∧ ∀ cls, cfgCapB P cls c' ≤ cfgCapB P cls c := by
    intro c' t hpc' hd' hST
    obtain ⟨hCI, hP0⟩ := postBoot_at_safeTarget P hST c.data hZ h1 hW hM
    refine ⟨capInv_of_eq_pc_data P hCI hpc'.symm hd'.symm, fun cls => ?_⟩
    rw [cfgCapB_ge19 P cls (by rw [hpc']; exact hST.1), cfgCapB_ge19 P cls (by omega),
      hpc', hd', hP0 cls, hPendC cls]; omega
  have stepMp : ∀ {c' : RAMCfg P.regs} (u : ℕ) (_ : u ≤ 6), c'.pc = b.startPC + u →
      c'.data.regs regZero = 0 → c'.data.regs regOne = 1 → c'.data.regs regW = P.w →
      c'.data.regs fbMaxKiLen = min (P.n_ki + 1) (2 ^ P.w - 1) →
      MPrimBlkInv P b u c'.data →
      (∀ cls, capLive P cls c'.data.regs + (if cls = .mp ∧ u = 6 then 1 else 0) ≤
        capLive P cls c.data.regs + (if cls = .mp ∧ c.pc = b.startPC + 6 then 1 else 0)) →
      CapInv P c' ∧ ∀ cls, cfgCapB P cls c' ≤ cfgCapB P cls c := by
    intro c' u hu hpc' hz' h1' hw' hm' hMI' hLe
    have hFMU := P.findMPrimBlock_eq_some_of_mem hbMem (pc := b.startPC + u) (by omega) (by omega)
    have hNKU := hNotKiRange u (by omega)
    have hGe19U : ¬ b.startPC + u < 19 := by omega
    have hCI : CapInv P ⟨b.startPC + u, c'.data, 0, 0, ∅⟩ := by
      unfold CapInv; simp only [hGe19U, ↓reduceIte]
      refine ⟨hz', h1', hw', hm', fun h => absurd h hNKU, fun b' hb' => ?_⟩
      rw [hFMU] at hb'; obtain ⟨rfl⟩ := Option.some.inj hb'
      simpa [Nat.add_sub_cancel_left] using hMI'
    refine ⟨capInv_of_eq_pc_data P hCI hpc'.symm rfl, fun cls => ?_⟩
    rw [cfgCapB_ge19 P cls (by omega), cfgCapB_ge19 P cls (by omega), hpc',
      show pendingAt P cls (b.startPC + u) c'.data.regs = if cls = .mp ∧ u = 6 then 1 else 0 by
        unfold pendingAt; simp [hNKU, hFMU], hPendC cls]
    exact hLe cls
  let QGoal : Prop :=
    ∀ {qPtr qLen qOut qOutLen : Fin P.regs},
      P.prog[c.pc]? = some (.query qPtr qLen qOut qOutLen) →
      qPtr = b.rPtr ∧ qLen = b.rLen ∧ 19 ≤ c.pc ∧
      c.data.regs regCur = c.data.mem (c.data.regs b.rPtr) ∧
      c.data.regs regCur &&& 1 = 0 ∧ pendingAt P .mp c.pc c.data.regs = 1 ∧
      ∀ {c' : RAMCfg P.regs},
        RAMStep.next c' ∈ support (ramStepWithin (spec := spec) P.w RAMMacros.none maxTime P.prog c) →
        cfgCapB P .mp c' = capLive P .mp c.data.regs
  have noQ : ∀ {ins : RAMInstr P.regs}, P.prog[c.pc]? = some ins →
      (∀ p l o ol, ins ≠ .query p l o ol) → QGoal := fun hp hne p l o ol hpQ => by
    rw [hp] at hpQ; exact False.elim (hne p l o ol (Option.some.inj hpQ))
  have hNPCur : isAnyProtectedReg (regCur (r_R := rChain) (r_A := P.r_A)) = false :=
    isAnyProtectedReg_sys_of_ge3 19 (by decide) (by decide)
  have hNPT3 : isAnyProtectedReg (regTmp3 (r_R := rChain) (r_A := P.r_A)) = false :=
    isAnyProtectedReg_sys_of_ge3 18 (by decide) (by decide)
  have stepBranch : ∀ (u : ℕ) (_ : u ≤ 4) (cnd : RAMCond P.regs) (tgt : ℕ),
      c.pc = b.startPC + u → P.prog[c.pc]? = some (.branch cnd tgt) → P.SafeJumpTarget tgt →
      (evalCond cnd c.data.regs = false → MPrimBlkInv P b (u + 1) c.data) →
      (∀ {c' : RAMCfg P.regs},
        RAMStep.next c' ∈ support (ramStepWithin (spec := spec) P.w RAMMacros.none maxTime P.prog c) →
        CapInv P c' ∧ ∀ cls, cfgCapB P cls c' ≤ cfgCapB P cls c) ∧ QGoal := by
    intro u hu cnd tgt hpcU hp hST hNext
    refine ⟨fun {c'} hst => ?_, noQ hp (by simp)⟩
    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
    by_cases hC : evalCond cnd c.data.regs = true
    · simp only [hC, ↓reduceIte] at hpc'; exact mkSafe hpc' hd' hST
    · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hpc'
      exact stepMp (u + 1) (by omega) (by omega) (by rw [hd']; exact hZ) (by rw [hd']; exact h1)
        (by rw [hd']; exact hW) (by rw [hd']; exact hM)
        (by rw [hd']; exact hNext (Bool.eq_false_iff.mpr hC))
        (fun cls => by rw [hd']; simp [show u + 1 ≠ 6 by omega])
  let off := c.pc - b.startPC
  have hpcEq : c.pc = b.startPC + off := by omega
  rcases hoff : off with _ | _ | _ | _ | _ | _ | _ | n7
  · have hpc0 : c.pc = b.startPC + 0 := by omega
    have hp := hAtB 0 (by simp); rw [← hpc0] at hp
    simp only [mprimGuardQueryCode, List.getElem_cons_zero] at hp
    exact stepBranch 0 (by decide) _ _ hpc0 hp P.safeJumpTarget_abort fun hC => by
      simpa [MPrimBlkInv, evalCond, hZ] using hC
  · have hpc1 : c.pc = b.startPC + 1 := by omega
    have hp := hAtB 1 (by simp); rw [← hpc1] at hp
    simp only [mprimGuardQueryCode, List.getElem_cons_succ, List.getElem_cons_zero] at hp
    refine ⟨fun {c'} hst => ?_, noQ hp (by simp)⟩
    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
    change MPrimBlkInv P b off c.data at hBInv; rw [hoff] at hBInv; simp only [MPrimBlkInv] at hBInv
    obtain ⟨hZ', h1', hW', hM'⟩ := upd_consts_of_not_prot P (v := c.data.mem (c.data.regs b.rPtr)) hNPCur hZ h1 hW hM
    exact stepMp 2 (by decide) (by omega) (by rw [hd', set_regs_eq]; exact hZ') (by rw [hd', set_regs_eq]; exact h1')
      (by rw [hd', set_regs_eq]; exact hW') (by rw [hd', set_regs_eq]; exact hM')
      (by simp only [MPrimBlkInv]; rw [hd', set_regs_eq, set_mem_eq,
            Function.update_of_ne hLenCur, Function.update_of_ne hPtrCur, Function.update_self]
          exact ⟨hBInv, rfl⟩)
      (fun cls => by rw [hd', set_regs_eq, capLive_update_not_prot P cls _ _ _ hNPCur]; simp)
  · have hpc2 : c.pc = b.startPC + 2 := by omega
    have hp := hAtB 2 (by simp); rw [← hpc2] at hp
    simp only [mprimGuardQueryCode, List.getElem_cons_succ, List.getElem_cons_zero] at hp
    refine ⟨fun {c'} hst => ?_, noQ hp (by simp)⟩
    obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp
    change MPrimBlkInv P b off c.data at hBInv; rw [hoff] at hBInv; simp only [MPrimBlkInv] at hBInv
    obtain ⟨hZ', h1', hW', hM'⟩ := upd_consts_of_not_prot P (v := RAMBinOp.and.eval (c.data.regs regCur) (c.data.regs regOne)) hNPT3 hZ h1 hW hM
    exact stepMp 3 (by decide) (by omega) (by rw [hd', set_regs_eq]; exact hZ') (by rw [hd', set_regs_eq]; exact h1')
      (by rw [hd', set_regs_eq]; exact hW') (by rw [hd', set_regs_eq]; exact hM')
      (by simp only [MPrimBlkInv]; rw [hd', set_regs_eq, set_mem_eq,
            Function.update_of_ne hLenT3, Function.update_of_ne hPtrT3,
            Function.update_of_ne (sysReg_ne (by decide)), Function.update_self, RAMBinOp.eval, h1]
          exact ⟨hBInv.1, hBInv.2, rfl⟩)
      (fun cls => by rw [hd', set_regs_eq, capLive_update_not_prot P cls _ _ _ hNPT3]; simp)
  · have hpc3 : c.pc = b.startPC + 3 := by omega
    have hp := hAtB 3 (by simp); rw [← hpc3] at hp
    simp only [mprimGuardQueryCode, List.getElem_cons_succ, List.getElem_cons_zero] at hp
    change MPrimBlkInv P b off c.data at hBInv; rw [hoff] at hBInv; simp only [MPrimBlkInv] at hBInv
    exact stepBranch 3 (by decide) _ _ hpc3 hp hElseSafe fun hC =>
      ⟨hBInv.1, hBInv.2.1, and_one_eq_zero_of_ne_one _ (by
        have : c.data.regs regTmp3 ≠ 1 := by simpa [evalCond, h1] using hC
        rwa [← hBInv.2.2])⟩
  · have hpc4 : c.pc = b.startPC + 4 := by omega
    have hp := hAtB 4 (by simp); rw [← hpc4] at hp
    simp only [mprimGuardQueryCode, List.getElem_cons_succ, List.getElem_cons_zero] at hp
    change MPrimBlkInv P b off c.data at hBInv; rw [hoff] at hBInv; simp only [MPrimBlkInv] at hBInv
    exact stepBranch 4 (by decide) _ _ hpc4 hp P.safeJumpTarget_abort fun hC =>
      ⟨hBInv.1, hBInv.2.1, hBInv.2.2, Nat.one_le_iff_ne_zero.mpr (by simpa [evalCond, hZ] using hC)⟩
  · have hpc5 : c.pc = b.startPC + 5 := by omega
    have hp := hAtB 5 (by simp); rw [← hpc5] at hp
    simp only [mprimGuardQueryCode, List.getElem_cons_succ, List.getElem_cons_zero] at hp
    refine ⟨fun {c'} hst => ?_, noQ hp (by simp)⟩
    obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp
    change MPrimBlkInv P b off c.data at hBInv; rw [hoff] at hBInv; simp only [MPrimBlkInv] at hBInv
    have hCapVal : b.capR.val = 63 ∨ b.capR.val = 64 := by
      rcases hCapDisj with h | h <;> (rw [h]; simp [fbCapR1Mp, fbCapR2Mp, fR])
    have hLenNeCap : b.rLen ≠ b.capR := by rcases hCapDisj with h | h <;> rw [h] <;> assumption
    have hPtrNeCap : b.rPtr ≠ b.capR := by rcases hCapDisj with h | h <;> rw [h] <;> assumption
    exact stepMp 6 (by decide) (by omega)
      (by rw [hd', set_regs_eq, upd_ne_val (by simp [regZero, sysReg]; omega)]; exact hZ)
      (by rw [hd', set_regs_eq, upd_ne_val (by simp [regOne, sysReg]; omega)]; exact h1)
      (by rw [hd', set_regs_eq, upd_ne_val (by simp [regW, sysReg]; omega)]; exact hW)
      (by rw [hd', set_regs_eq, upd_ne_val (by simp [fbMaxKiLen, fR]; omega)]; exact hM)
      (by simp only [MPrimBlkInv]; rw [hd', set_regs_eq, set_mem_eq,
            Function.update_of_ne hLenNeCap, Function.update_of_ne hPtrNeCap,
            upd_ne_val (by simp [regCur, sysReg]; omega)]
          exact ⟨hBInv.1, hBInv.2.1, hBInv.2.2.1⟩)
      (fun cls => by
        rw [hd', set_regs_eq, RAMBinOp.eval, h1]
        have hSub := capLive_update_sub1 P c.data.regs .mp b.capR hBInv.2.2.2 hCapDisj cls
        simp only [and_true, show c.pc ≠ b.startPC + 6 by omega, and_false, ↓reduceIte, Nat.add_zero]
        exact le_of_eq hSub)
  · have hpc6 : c.pc = b.startPC + 6 := by omega
    have hp := hAtB 6 (by simp); rw [← hpc6] at hp
    simp only [mprimGuardQueryCode, List.getElem_cons_succ, List.getElem_cons_zero] at hp
    change MPrimBlkInv P b off c.data at hBInv; rw [hoff] at hBInv; simp only [MPrimBlkInv] at hBInv
    have hStep6 : ∀ {c' : RAMCfg P.regs},
        RAMStep.next c' ∈ support (ramStepWithin (spec := spec) P.w RAMMacros.none maxTime P.prog c) →
        CapInv P c' ∧ ∀ cls, cfgCapB P cls c' = capLive P cls c.data.regs := by
      intro c' hst
      obtain ⟨_, _, _, _, _, hpc', hd'⟩ := next_of_ramStepWithin hst hp
      obtain ⟨hCI, hP0⟩ := postBoot_at_safeTarget P hSafe7 c'.data
        (by rw [hd']; exact (Function.update_of_ne hOLZ.symm _ _).trans hZ)
        (by rw [hd']; exact (Function.update_of_ne hOL1.symm _ _).trans h1)
        (by rw [hd']; exact (Function.update_of_ne hOLW.symm _ _).trans hW)
        (by rw [hd']; exact (Function.update_of_ne hOLM.symm _ _).trans hM)
      have hpc7 : c'.pc = b.startPC + 7 := by omega
      refine ⟨capInv_of_eq_pc_data P hCI hpc7.symm rfl, fun cls => ?_⟩
      rw [cfgCapB_ge19 P cls (by omega), hpc7, hP0 cls, Nat.add_zero, hd']
      exact capLive_update_not_prot P cls _ _ _ hOLNP
    refine ⟨fun {c'} hst => ⟨(hStep6 hst).1, fun cls => by
        rw [(hStep6 hst).2 cls, cfgCapB_ge19 P cls (by omega), hPendC cls]; omega⟩,
      fun {qPtr qLen qOut qOutLen} hpQ => by
        rw [hp] at hpQ
        obtain ⟨rfl, rfl, rfl, rfl⟩ := RAMInstr.query.inj (Option.some.inj hpQ).symm
        exact ⟨rfl, rfl, by omega, hBInv.2.1, hBInv.2.2,
          by rw [hPendC .mp, hpc6]; simp, fun hst => (hStep6 hst).2 .mp⟩⟩
  · omega

/-- Unified step preservation and KeyInd query invariants across all 37 offsets (`0..36`)
of `kiCapHubCore` (`PC 36..72`), polymorphic over `spec`. -/
private theorem kiHub_step_capInv {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : FB3AParams) {maxTime : ℕ} {c : RAMCfg P.regs}
    (off : ℕ) (hoff37 : off < 37) (hpcEq : c.pc = 36 + off)
    (hZ : c.data.regs regZero = 0) (h1 : c.data.regs regOne = 1) (hW : c.data.regs regW = P.w)
    (hM : c.data.regs fbMaxKiLen = min (P.n_ki + 1) (2 ^ P.w - 1))
    (hKInv : KiHubBlkInv P off c.data) :
    (∀ {c' : RAMCfg P.regs},
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) P.w RAMMacros.none maxTime P.prog c) →
      CapInv P c' ∧ ∀ cls, cfgCapB P cls c' ≤ cfgCapB P cls c) ∧
    (∀ {qPtr qLen qOut qOutLen : Fin P.regs},
      P.prog[c.pc]? = some (.query qPtr qLen qOut qOutLen) →
      qPtr = regAPtr ∧ qLen = regALen ∧ 19 ≤ c.pc ∧ KiBase12 P c.data ∧
      (∀ cls, pendingAt P cls c.pc c.data.regs = pendingKiHub cls 36 (c.data.regs regCur)) ∧
      ∀ {c' : RAMCfg P.regs},
        RAMStep.next c' ∈ support (ramStepWithin (spec := spec) P.w RAMMacros.none maxTime P.prog c) →
        ∀ cls, cfgCapB P cls c' = capLive P cls c.data.regs) := by
  obtain ⟨_, _, _, hKiSeg, _⟩ := P.prog_segments
  unfold FB3AParams.kiCapHubSeg at hKiSeg
  obtain ⟨hCore, _⟩ := ProgAt.split_append hKiSeg
  have hAt : ∀ (u : ℕ) (hu : u < 37), off = u →
      P.prog[c.pc]? = some ((kiCapHubCore P.abortPC 36)[u]'hu) :=
    fun u hu h => by rw [hpcEq, h]; exact hCore u hu
  have hPendC : ∀ cls, pendingAt P cls c.pc c.data.regs = pendingKiHub cls off (c.data.regs regCur) :=
    fun cls => by unfold pendingAt; simp [hpcEq, show 36 ≤ 36 + off ∧ 36 + off ≤ 72 by omega]
  have mkAb : ∀ {c' : RAMCfg P.regs}, c'.pc = P.abortPC → c'.data = c.data →
      CapInv P c' ∧ ∀ cls, cfgCapB P cls c' ≤ cfgCapB P cls c := by
    intro c' hpc' hd'
    obtain ⟨hCI, hP0⟩ := postBoot_at_safeTarget P P.safeJumpTarget_abort c.data hZ h1 hW hM
    refine ⟨capInv_of_eq_pc_data P hCI hpc'.symm hd'.symm, fun cls => ?_⟩
    rw [cfgCapB_ge19 P cls (by have := P.safeJumpTarget_abort.1; omega),
      cfgCapB_ge19 P cls (by omega), hpc', hd', hP0 cls, hPendC cls]; omega
  have stepKH : ∀ {c' : RAMCfg P.regs} (u : ℕ) (_ : u < 37), c'.pc = 36 + u →
      c'.data.regs regZero = 0 → c'.data.regs regOne = 1 → c'.data.regs regW = P.w →
      c'.data.regs fbMaxKiLen = min (P.n_ki + 1) (2 ^ P.w - 1) →
      KiHubBlkInv P u c'.data →
      (∀ cls, capLive P cls c'.data.regs + pendingKiHub cls u (c'.data.regs regCur) ≤
        capLive P cls c.data.regs + pendingKiHub cls off (c.data.regs regCur)) →
      CapInv P c' ∧ ∀ cls, cfgCapB P cls c' ≤ cfgCapB P cls c := by
    intro c' u hu hpc' hz' h1' hw' hm' hKI' hLe
    have hGe19 : ¬ 36 + u < 19 := by omega
    have hNone := P.findMPrimBlock_none_of_kiHub (pc := 36 + u) (by omega) (by omega)
    have hCI : CapInv P ⟨36 + u, c'.data, 0, 0, ∅⟩ := by
      unfold CapInv; simp only [hGe19, ↓reduceIte]
      refine ⟨hz', h1', hw', hm', fun _ => by simpa [Nat.add_sub_cancel_left] using hKI',
        fun b hb => by rw [hNone] at hb; cases hb⟩
    refine ⟨capInv_of_eq_pc_data P hCI hpc'.symm rfl, fun cls => ?_⟩
    rw [cfgCapB_ge19 P cls (by omega), cfgCapB_ge19 P cls (by omega), hpc',
      show pendingAt P cls (36 + u) c'.data.regs = pendingKiHub cls u (c'.data.regs regCur) by
        unfold pendingAt; simp [show 36 ≤ 36 + u ∧ 36 + u ≤ 72 by omega], hPendC cls]
    exact hLe cls
  let QGoal : Prop :=
    ∀ {qPtr qLen qOut qOutLen : Fin P.regs},
      P.prog[c.pc]? = some (.query qPtr qLen qOut qOutLen) →
      qPtr = regAPtr ∧ qLen = regALen ∧ 19 ≤ c.pc ∧ KiBase12 P c.data ∧
      (∀ cls, pendingAt P cls c.pc c.data.regs = pendingKiHub cls 36 (c.data.regs regCur)) ∧
      ∀ {c' : RAMCfg P.regs},
        RAMStep.next c' ∈ support (ramStepWithin (spec := spec) P.w RAMMacros.none maxTime P.prog c) →
        ∀ cls, cfgCapB P cls c' = capLive P cls c.data.regs
  let FullGoal : Prop :=
    (∀ {c' : RAMCfg P.regs},
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) P.w RAMMacros.none maxTime P.prog c) →
      CapInv P c' ∧ ∀ cls, cfgCapB P cls c' ≤ cfgCapB P cls c) ∧ QGoal
  have noQ : ∀ {ins : RAMInstr P.regs}, P.prog[c.pc]? = some ins →
      (∀ p l o ol, ins ≠ .query p l o ol) → QGoal := fun hp hne p l o ol hpQ => by
    rw [hp] at hpQ; exact False.elim (hne p l o ol (Option.some.inj hpQ))
  have hNPCur : isAnyProtectedReg (regCur (r_R := rChain) (r_A := P.r_A)) = false :=
    isAnyProtectedReg_sys_of_ge3 19 (by decide) (by decide)
  have hNPT3 : isAnyProtectedReg (regTmp3 (r_R := rChain) (r_A := P.r_A)) = false :=
    isAnyProtectedReg_sys_of_ge3 18 (by decide) (by decide)
  have hNPSB : isAnyProtectedReg (regSrcB (r_R := rChain) (r_A := P.r_A)) = false :=
    isAnyProtectedReg_sys_of_ge3 20 (by decide) (by decide)
  have stepUnprot : ∀ (u : ℕ) (_ : u < 37) {d : Fin P.regs} {v : ℕ} {ins : RAMInstr P.regs},
      P.prog[c.pc]? = some ins → (∀ p l o ol, ins ≠ .query p l o ol) →
      isAnyProtectedReg d = false →
      (∀ {c' : RAMCfg P.regs},
        RAMStep.next c' ∈ support (ramStepWithin (spec := spec) P.w RAMMacros.none maxTime P.prog c) →
        c'.pc = 36 + u ∧ c'.data = c.data.set d v) →
      KiHubBlkInv P u (c.data.set d v) →
      (∀ cls, pendingKiHub cls u ((c.data.set d v).regs regCur) ≤
        pendingKiHub cls off (c.data.regs regCur)) →
      FullGoal := by
    intro u hu d v ins hp hne hNP hStep hKI' hPend
    refine ⟨fun {c'} hst => ?_, noQ hp hne⟩
    obtain ⟨hpc', hd'⟩ := hStep hst
    obtain ⟨hZ', h1', hW', hM'⟩ := upd_consts_of_not_prot P (v := v) hNP hZ h1 hW hM
    exact stepKH u hu hpc' (by rw [hd', set_regs_eq]; exact hZ') (by rw [hd', set_regs_eq]; exact h1')
      (by rw [hd', set_regs_eq]; exact hW') (by rw [hd', set_regs_eq]; exact hM') (hd' ▸ hKI')
      (fun cls => by
        rw [hd', set_regs_eq, capLive_update_not_prot P cls _ _ _ hNP]
        exact Nat.add_le_add_left (hPend cls) _)
  have stepConst : ∀ (u : ℕ) (_ : u < 37) (d : Fin P.regs) (v : ℕ),
      off + 1 = u → P.prog[c.pc]? = some (.const d v) → isAnyProtectedReg d = false →
      KiHubBlkInv P u (c.data.set d v) →
      (∀ cls, pendingKiHub cls u ((c.data.set d v).regs regCur) ≤
        pendingKiHub cls off (c.data.regs regCur)) → FullGoal :=
    fun u hu d v hU hp hNP hKI' hPend =>
      stepUnprot u hu hp (by simp) hNP (fun hst => by
        obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp; exact ⟨by omega, hd'⟩) hKI' hPend
  have stepAnd : ∀ (u : ℕ) (_ : u < 37) (d i j : Fin P.regs),
      off + 1 = u → P.prog[c.pc]? = some (.bin .and d i j) → isAnyProtectedReg d = false →
      KiHubBlkInv P u (c.data.set d (c.data.regs i &&& c.data.regs j)) →
      (∀ cls, pendingKiHub cls u ((c.data.set d (c.data.regs i &&& c.data.regs j)).regs regCur) ≤
        pendingKiHub cls off (c.data.regs regCur)) → FullGoal :=
    fun u hu d i j hU hp hNP hKI' hPend =>
      stepUnprot u hu hp (by simp) hNP (fun hst => by
        obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp; exact ⟨by omega, hd'⟩) hKI' hPend
  have stepBranchAb : ∀ (u : ℕ) (_ : u < 37) (cnd : RAMCond P.regs),
      off + 1 = u → P.prog[c.pc]? = some (.branch cnd P.abortPC) →
      (evalCond cnd c.data.regs = false → KiHubBlkInv P u c.data) →
      (∀ cls, pendingKiHub cls u (c.data.regs regCur) ≤ pendingKiHub cls off (c.data.regs regCur)) → FullGoal := by
    intro u hu cnd hU hp hKI' hPend
    refine ⟨fun {c'} hst => ?_, noQ hp (by simp)⟩
    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
    by_cases hC : evalCond cnd c.data.regs = true
    · simp only [hC, ↓reduceIte] at hpc'; exact mkAb hpc' hd'
    · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hpc'
      exact stepKH u hu (by omega) (by rw [hd']; exact hZ) (by rw [hd']; exact h1)
        (by rw [hd']; exact hW) (by rw [hd']; exact hM) (hd' ▸ hKI' (Bool.eq_false_iff.mpr hC))
        (fun cls => by rw [hd']; exact Nat.add_le_add_left (hPend cls) _)
  have stepBranchInt : ∀ (tgt u : ℕ) (_ : tgt < 37) (_ : u < 37),
      off + 1 = u → P.prog[c.pc]? = some (.branch (.eq regSrcB regTmp3) (36 + tgt)) →
      (c.data.regs regSrcB = c.data.regs regTmp3 → KiHubBlkInv P tgt c.data) →
      (c.data.regs regSrcB ≠ c.data.regs regTmp3 → KiHubBlkInv P u c.data) →
      (∀ cls, pendingKiHub cls tgt (c.data.regs regCur) ≤ pendingKiHub cls off (c.data.regs regCur)) →
      (∀ cls, pendingKiHub cls u (c.data.regs regCur) ≤ pendingKiHub cls off (c.data.regs regCur)) → FullGoal := by
    intro tgt u htgt hu hU hp hT hF hPT hPF
    refine ⟨fun {c'} hst => ?_, noQ hp (by simp)⟩
    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
    by_cases hC : evalCond (.eq regSrcB regTmp3) c.data.regs = true
    · simp only [hC, ↓reduceIte] at hpc'
      exact stepKH tgt htgt hpc' (by rw [hd']; exact hZ) (by rw [hd']; exact h1)
        (by rw [hd']; exact hW) (by rw [hd']; exact hM) (hd' ▸ hT (by simpa [evalCond] using hC))
        (fun cls => by rw [hd']; exact Nat.add_le_add_left (hPT cls) _)
    · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hpc'
      exact stepKH u hu (by omega) (by rw [hd']; exact hZ) (by rw [hd']; exact h1)
        (by rw [hd']; exact hW) (by rw [hd']; exact hM) (hd' ▸ hF (by simpa [evalCond] using hC))
        (fun cls => by rw [hd']; exact Nat.add_le_add_left (hPF cls) _)
  have stepCapDec : ∀ (u : ℕ) (_ : u < 37) (capCls : FB3ACapCls) (capR : Fin P.regs),
      off + 1 = u → P.prog[c.pc]? = some (.bin .sub capR capR regOne) →
      1 ≤ c.data.regs capR →
      (match capCls with
        | .mp => capR = fbCapR1Mp ∨ capR = fbCapR2Mp
        | .tot => capR = fbCapTot | .ro => capR = fbCapRo
        | .send => capR = fbCapSend | .recv => capR = fbCapRecv | .on => capR = fbCapOn) →
      63 ≤ capR.val ∧ capR.val ≤ 69 →
      KiHubBlkInv P u (c.data.set capR (c.data.regs capR - 1)) →
      (∀ cls, pendingKiHub cls u (c.data.regs regCur) ≤
        pendingKiHub cls off (c.data.regs regCur) + (if cls = capCls then 1 else 0)) → FullGoal := by
    intro u hu capCls capR hU hp hPos hCap hVal hKI' hPend
    refine ⟨fun {c'} hst => ?_, noQ hp (by simp)⟩
    obtain ⟨_, hpc', hd'⟩ := next_of_ramStepWithin hst hp
    exact stepKH u hu (by omega)
      (by rw [hd', set_regs_eq, upd_ne_val (by simp [regZero, sysReg]; omega)]; exact hZ)
      (by rw [hd', set_regs_eq, upd_ne_val (by simp [regOne, sysReg]; omega)]; exact h1)
      (by rw [hd', set_regs_eq, upd_ne_val (by simp [regW, sysReg]; omega)]; exact hW)
      (by rw [hd', set_regs_eq, upd_ne_val (by simp [fbMaxKiLen, fR]; omega)]; exact hM)
      (by rw [hd', RAMBinOp.eval, h1]; exact hKI')
      (fun cls => by
        rw [hd', set_regs_eq, RAMBinOp.eval, h1, upd_ne_val (by simp [regCur, sysReg]; omega)]
        have hSub := capLive_update_sub1 P c.data.regs capCls capR hPos hCap cls
        have hP := hPend cls; omega)
  have stepJump36 : P.prog[c.pc]? = some (.jump (36 + 36)) → KiBase12 P c.data →
      (∀ cls, pendingKiHub cls 36 (c.data.regs regCur) ≤ pendingKiHub cls off (c.data.regs regCur)) → FullGoal := by
    intro hp hBase hPend
    refine ⟨fun {c'} hst => ?_, noQ hp (by simp)⟩
    obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp
    exact stepKH 36 (by decide) hpc' (by rw [hd']; exact hZ) (by rw [hd']; exact h1)
      (by rw [hd']; exact hW) (by rw [hd']; exact hM) (by rw [hd']; exact hBase)
      (fun cls => by rw [hd']; exact Nat.add_le_add_left (hPend cls) _)
  by_cases h12 : off < 12
  · rcases hoff : off with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n12
    · subst hoff; have hp := hAt 0 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_zero] at hp
      exact stepBranchAb 1 (by decide) _ rfl hp (fun hC => by simpa [KiHubBlkInv, evalCond, hZ] using hC)
        (fun cls => by cases cls <;> simp [pendingKiHub])
    · subst hoff; have hp := hAt 1 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
      simp only [KiHubBlkInv] at hKInv
      exact stepUnprot 2 (by decide) hp (by simp) hNPCur
        (fun hst => by obtain ⟨hpc', hd'⟩ := next_of_ramStepWithin hst hp; exact ⟨by omega, hd'⟩)
        (by simp only [KiHubBlkInv, set_regs_eq, set_mem_eq, Function.update_self]
            repeat rw [upd_ne_val (by dsimp only [regALen, regAPtr, regCur, regTmp3, regSrcB, sysReg]; decide)]
            exact ⟨hKInv, rfl⟩)
        (fun cls => by cases cls <;> simp [pendingKiHub])
    · subst hoff; have hp := hAt 2 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
      simp only [KiHubBlkInv] at hKInv
      exact stepAnd 3 (by decide) _ _ _ rfl hp hNPT3
        (by simp only [KiHubBlkInv, set_regs_eq, set_mem_eq, Function.update_self, h1]
            repeat rw [upd_ne_val (by dsimp only [regALen, regAPtr, regCur, regTmp3, regSrcB, sysReg]; decide)]
            exact ⟨hKInv.1, hKInv.2, rfl⟩)
        (fun cls => by cases cls <;> simp [pendingKiHub])
    · subst hoff; have hp := hAt 3 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
      simp only [KiHubBlkInv] at hKInv
      exact stepBranchAb 4 (by decide) _ rfl hp (fun hC =>
        ⟨hKInv.1, hKInv.2.1, by have : c.data.regs regTmp3 ≠ 0 := by simpa [evalCond, hZ] using hC
                                rwa [← hKInv.2.2]⟩)
        (fun cls => by cases cls <;> simp [pendingKiHub])
    · subst hoff; have hp := hAt 4 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
      simp only [KiHubBlkInv] at hKInv
      exact stepBranchAb 5 (by decide) _ rfl hp (fun hC =>
        ⟨hKInv.1, hKInv.2.1, hKInv.2.2, by
          have : ¬ c.data.regs fbMaxKiLen < c.data.regs regALen := by simpa [evalCond] using hC
          omega⟩)
        (fun cls => by cases cls <;> simp [pendingKiHub])
    · subst hoff; have hp := hAt 5 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
      simp only [KiHubBlkInv] at hKInv
      exact stepConst 6 (by decide) _ _ rfl hp hNPT3
        (by simp only [KiHubBlkInv, set_regs_eq, set_mem_eq, Function.update_self]
            repeat rw [upd_ne_val (by dsimp only [regALen, regAPtr, regCur, regTmp3, regSrcB, sysReg]; decide)]
            exact ⟨hKInv, trivial⟩)
        (fun cls => by cases cls <;> simp [pendingKiHub])
    · subst hoff; have hp := hAt 6 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
      simp only [KiHubBlkInv] at hKInv
      exact stepAnd 7 (by decide) _ _ _ rfl hp hNPSB
        (by simp only [KiHubBlkInv, set_regs_eq, set_mem_eq, Function.update_self, hKInv.2]
            repeat rw [upd_ne_val (by dsimp only [regALen, regAPtr, regCur, regTmp3, regSrcB, sysReg]; decide)]
            exact ⟨hKInv.1, hKInv.2, rfl⟩)
        (fun cls => by cases cls <;> simp [pendingKiHub])
    · subst hoff; have hp := hAt 7 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
      simp only [KiHubBlkInv] at hKInv
      exact stepBranchAb 8 (by decide) _ rfl hp (fun hC =>
        ⟨hKInv.1, by have : c.data.regs regSrcB ≠ c.data.regs regTmp3 := by simpa [evalCond] using hC
                     rwa [hKInv.2.1, hKInv.2.2] at this⟩)
        (fun cls => by cases cls <;> simp [pendingKiHub])
    · subst hoff; have hp := hAt 8 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
      simp only [KiHubBlkInv] at hKInv
      exact stepConst 9 (by decide) _ _ rfl hp hNPT3
        (by simp only [KiHubBlkInv, set_regs_eq, set_mem_eq, Function.update_self]
            repeat rw [upd_ne_val (by dsimp only [regALen, regAPtr, regCur, regTmp3, regSrcB, sysReg]; decide)]
            exact ⟨hKInv, trivial⟩)
        (fun cls => by cases cls <;> simp [pendingKiHub])
    · subst hoff; have hp := hAt 9 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
      simp only [KiHubBlkInv] at hKInv
      exact stepAnd 10 (by decide) _ _ _ rfl hp hNPSB
        (by simp only [KiHubBlkInv, set_regs_eq, set_mem_eq, Function.update_self, hKInv.2]
            repeat rw [upd_ne_val (by dsimp only [regALen, regAPtr, regCur, regTmp3, regSrcB, sysReg]; decide)]
            exact ⟨hKInv.1, rfl⟩)
        (fun cls => by cases cls <;> simp [pendingKiHub])
    · subst hoff; have hp := hAt 10 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
      simp only [KiHubBlkInv] at hKInv
      exact stepConst 11 (by decide) _ _ rfl hp hNPT3
        (by simp only [KiHubBlkInv, set_regs_eq, set_mem_eq, Function.update_self]
            repeat rw [upd_ne_val (by dsimp only [regALen, regAPtr, regCur, regTmp3, regSrcB, sysReg]; decide)]
            exact ⟨hKInv.1, hKInv.2, trivial⟩)
        (fun cls => by cases cls <;> simp [pendingKiHub])
    · subst hoff; have hp := hAt 11 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
      simp only [KiHubBlkInv] at hKInv
      exact stepBranchAb 12 (by decide) _ rfl hp (fun hC =>
        ⟨hKInv.1.1.1, hKInv.1.1.2.1, hKInv.1.1.2.2.1, hKInv.1.1.2.2.2, hKInv.1.2, by
          have : c.data.regs regSrcB ≠ c.data.regs regTmp3 := by simpa [evalCond] using hC
          rwa [hKInv.2.1, hKInv.2.2] at this⟩)
        (fun cls => by cases cls <;> simp [pendingKiHub])
    · omega
  · by_cases h24 : off < 24
    · rcases hj : off - 12 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n12
      · have hv : off = 12 := by omega
        subst hv; have hp := hAt 12 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        exact stepBranchAb 13 (by decide) _ rfl hp (fun hC =>
          ⟨hKInv, Nat.one_le_iff_ne_zero.mpr (by simpa [evalCond, hZ] using hC)⟩)
          (fun cls => by cases cls <;> simp [pendingKiHub])
      · have hv : off = 13 := by omega
        subst hv; have hp := hAt 13 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        simp only [KiHubBlkInv] at hKInv
        exact stepCapDec 14 (by decide) .tot fbCapTot rfl hp hKInv.2 rfl (by simp [fbCapTot, fR])
          (kiBase12_set_of_val P hKInv.1 (by simp [fbCapTot, fR]) (by simp [fbCapTot, fR]) (by simp [fbCapTot, fR]))
          (fun cls => by cases cls <;> simp [pendingKiHub])
      · have hv : off = 14 := by omega
        subst hv; have hp := hAt 14 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        exact stepConst 15 (by decide) _ _ rfl hp hNPT3
          ⟨kiBase12_set_of_val P hKInv (by simp [regTmp3, sysReg]) (by simp [regTmp3, sysReg]) (by simp [regTmp3, sysReg]),
           by simp [set_regs_eq]⟩
          (fun cls => by cases cls <;> simp [pendingKiHub])
      · have hv : off = 15 := by omega
        subst hv; have hp := hAt 15 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        simp only [KiHubBlkInv] at hKInv
        exact stepAnd 16 (by decide) _ _ _ rfl hp hNPSB
          ⟨kiBase12_set_of_val P hKInv.1 (by simp [regSrcB, sysReg]) (by simp [regSrcB, sysReg]) (by simp [regSrcB, sysReg]),
           by rw [set_regs_eq, Function.update_self, Function.update_of_ne (sysReg_ne (by decide)), hKInv.2]⟩
          (fun cls => by cases cls <;> simp [pendingKiHub])
      · have hv : off = 16 := by omega
        subst hv; have hp := hAt 16 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        simp only [KiHubBlkInv] at hKInv
        exact stepConst 17 (by decide) _ _ rfl hp hNPT3
          ⟨kiBase12_set_of_val P hKInv.1 (by simp [regTmp3, sysReg]) (by simp [regTmp3, sysReg]) (by simp [regTmp3, sysReg]),
           by rw [set_regs_eq, Function.update_of_ne (sysReg_ne (by decide)),
                Function.update_of_ne (sysReg_ne (by decide))]; exact hKInv.2,
           by simp [set_regs_eq]⟩
          (fun cls => by cases cls <;> simp [pendingKiHub])
      · have hv : off = 17 := by omega
        subst hv; have hp := hAt 17 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        simp only [KiHubBlkInv] at hKInv
        exact stepBranchInt 33 18 (by decide) (by decide) rfl hp
          (fun hEq => ⟨hKInv.1, by rwa [hKInv.2.1, hKInv.2.2] at hEq⟩)
          (fun hNe => ⟨hKInv.1, by rwa [hKInv.2.1, hKInv.2.2] at hNe⟩)
          (fun cls => by cases cls <;> simp [pendingKiHub])
          (fun cls => by cases cls <;> simp [pendingKiHub])
      · have hv : off = 18 := by omega
        subst hv; have hp := hAt 18 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        exact stepBranchAb 19 (by decide) _ rfl hp (fun hC =>
          ⟨hKInv, Nat.one_le_iff_ne_zero.mpr (by simpa [evalCond, hZ] using hC)⟩)
          (fun cls => by cases cls <;> simp [pendingKiHub])
      · have hv : off = 19 := by omega
        subst hv; have hp := hAt 19 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        simp only [KiHubBlkInv] at hKInv
        exact stepCapDec 20 (by decide) .on fbCapOn rfl hp hKInv.2 rfl (by simp [fbCapOn, fR])
          ⟨kiBase12_set_of_val P hKInv.1.1 (by simp [fbCapOn, fR]) (by simp [fbCapOn, fR]) (by simp [fbCapOn, fR]),
           by rw [set_regs_eq, upd_ne_val (by simp [regCur, fbCapOn, sysReg, fR])]; exact hKInv.1.2⟩
          (fun cls => by cases cls <;> simp [pendingKiHub])
      · have hv : off = 20 := by omega
        subst hv; have hp := hAt 20 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        simp only [KiHubBlkInv] at hKInv
        exact stepConst 21 (by decide) _ _ rfl hp hNPT3
          ⟨⟨kiBase12_set_of_val P hKInv.1 (by simp [regTmp3, sysReg]) (by simp [regTmp3, sysReg]) (by simp [regTmp3, sysReg]),
            by rw [set_regs_eq, Function.update_of_ne (sysReg_ne (by decide))]; exact hKInv.2⟩,
           by simp [set_regs_eq]⟩
          (fun cls => by cases cls <;> simp [pendingKiHub])
      · have hv : off = 21 := by omega
        subst hv; have hp := hAt 21 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        simp only [KiHubBlkInv] at hKInv
        exact stepAnd 22 (by decide) _ _ _ rfl hp hNPSB
          ⟨⟨kiBase12_set_of_val P hKInv.1.1 (by simp [regSrcB, sysReg]) (by simp [regSrcB, sysReg]) (by simp [regSrcB, sysReg]),
            by rw [set_regs_eq, Function.update_of_ne (sysReg_ne (by decide))]; exact hKInv.1.2⟩,
           by rw [set_regs_eq, Function.update_self, Function.update_of_ne (sysReg_ne (by decide)), hKInv.2]⟩
          (fun cls => by cases cls <;> simp [pendingKiHub])
      · have hv : off = 22 := by omega
        subst hv; have hp := hAt 22 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        simp only [KiHubBlkInv] at hKInv
        exact stepConst 23 (by decide) _ _ rfl hp hNPT3
          ⟨⟨kiBase12_set_of_val P hKInv.1.1 (by simp [regTmp3, sysReg]) (by simp [regTmp3, sysReg]) (by simp [regTmp3, sysReg]),
            by rw [set_regs_eq, Function.update_of_ne (sysReg_ne (by decide))]; exact hKInv.1.2⟩,
           by rw [set_regs_eq, Function.update_of_ne (sysReg_ne (by decide)),
                Function.update_of_ne (sysReg_ne (by decide))]; exact hKInv.2,
           by simp [set_regs_eq]⟩
          (fun cls => by cases cls <;> simp [pendingKiHub])
      · have hv : off = 23 := by omega
        subst hv; have hp := hAt 23 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        simp only [KiHubBlkInv] at hKInv
        exact stepBranchInt 27 24 (by decide) (by decide) rfl hp
          (fun hEq => ⟨hKInv.1, by rwa [hKInv.2.1, hKInv.2.2] at hEq⟩)
          (fun hNe => ⟨hKInv.1, hKInv.2.1, by rwa [hKInv.2.1, hKInv.2.2] at hNe⟩)
          (fun cls => by cases cls <;> simp [pendingKiHub])
          (fun cls => by cases cls <;> simp [pendingKiHub])
      · omega
    · rcases hj : off - 24 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n13
      · have hv : off = 24 := by omega
        subst hv; have hp := hAt 24 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        simp only [KiHubBlkInv] at hKInv
        exact stepConst 25 (by decide) _ _ rfl hp hNPT3
          ⟨⟨kiBase12_set_of_val P hKInv.1.1 (by simp [regTmp3, sysReg]) (by simp [regTmp3, sysReg]) (by simp [regTmp3, sysReg]),
            by rw [set_regs_eq, Function.update_of_ne (sysReg_ne (by decide))]; exact hKInv.1.2⟩,
           by rw [set_regs_eq, Function.update_of_ne (sysReg_ne (by decide)),
                Function.update_of_ne (sysReg_ne (by decide))]; exact hKInv.2.1,
           by rw [set_regs_eq, Function.update_of_ne (sysReg_ne (by decide))]; exact hKInv.2.2,
           by simp [set_regs_eq]⟩
          (fun cls => by cases cls <;> simp [pendingKiHub])
      · have hv : off = 25 := by omega
        subst hv; have hp := hAt 25 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        simp only [KiHubBlkInv] at hKInv
        exact stepBranchInt 30 26 (by decide) (by decide) rfl hp
          (fun hEq => ⟨hKInv.1, by rwa [hKInv.2.1, hKInv.2.2.2] at hEq⟩)
          (fun hNe => ⟨hKInv.1, hKInv.2.2.1, by rwa [hKInv.2.1, hKInv.2.2.2] at hNe⟩)
          (fun cls => by cases cls <;> simp [pendingKiHub])
          (fun cls => by cases cls <;> simp [pendingKiHub])
      · have hv : off = 26 := by omega
        subst hv; have hp := hAt 26 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        simp only [KiHubBlkInv] at hKInv
        exact stepJump36 hp hKInv.1.1 (fun cls => by cases cls <;> simp [pendingKiHub, hKInv.1.2, hKInv.2.1, hKInv.2.2])
      · have hv : off = 27 := by omega
        subst hv; have hp := hAt 27 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        exact stepBranchAb 28 (by decide) _ rfl hp (fun hC =>
          ⟨hKInv.1, hKInv.2, Nat.one_le_iff_ne_zero.mpr (by simpa [evalCond, hZ] using hC)⟩)
          (fun cls => by cases cls <;> simp [pendingKiHub])
      · have hv : off = 28 := by omega
        subst hv; have hp := hAt 28 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        simp only [KiHubBlkInv] at hKInv
        exact stepCapDec 29 (by decide) .send fbCapSend rfl hp hKInv.2.2 rfl (by simp [fbCapSend, fR])
          ⟨⟨kiBase12_set_of_val P hKInv.1.1 (by simp [fbCapSend, fR]) (by simp [fbCapSend, fR]) (by simp [fbCapSend, fR]),
            by rw [set_regs_eq, upd_ne_val (by simp [regCur, fbCapSend, sysReg, fR])]; exact hKInv.1.2⟩,
           by rw [set_regs_eq, upd_ne_val (by simp [regCur, fbCapSend, sysReg, fR])]; exact hKInv.2.1⟩
          (fun cls => by cases cls <;> simp [pendingKiHub])
      · have hv : off = 29 := by omega
        subst hv; have hp := hAt 29 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        simp only [KiHubBlkInv] at hKInv
        exact stepJump36 hp hKInv.1.1 (fun cls => by cases cls <;> simp [pendingKiHub, hKInv.1.2, hKInv.2])
      · have hv : off = 30 := by omega
        subst hv; have hp := hAt 30 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        exact stepBranchAb 31 (by decide) _ rfl hp (fun hC =>
          ⟨hKInv.1, hKInv.2, Nat.one_le_iff_ne_zero.mpr (by simpa [evalCond, hZ] using hC)⟩)
          (fun cls => by cases cls <;> simp [pendingKiHub])
      · have hv : off = 31 := by omega
        subst hv; have hp := hAt 31 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        simp only [KiHubBlkInv] at hKInv
        exact stepCapDec 32 (by decide) .recv fbCapRecv rfl hp hKInv.2.2 rfl (by simp [fbCapRecv, fR])
          ⟨⟨kiBase12_set_of_val P hKInv.1.1 (by simp [fbCapRecv, fR]) (by simp [fbCapRecv, fR]) (by simp [fbCapRecv, fR]),
            by rw [set_regs_eq, upd_ne_val (by simp [regCur, fbCapRecv, sysReg, fR])]; exact hKInv.1.2⟩,
           by rw [set_regs_eq, upd_ne_val (by simp [regCur, fbCapRecv, sysReg, fR])]; exact hKInv.2.1⟩
          (fun cls => by cases cls <;> simp [pendingKiHub])
      · have hv : off = 32 := by omega
        subst hv; have hp := hAt 32 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        simp only [KiHubBlkInv] at hKInv
        exact stepJump36 hp hKInv.1.1 (fun cls => by cases cls <;> simp [pendingKiHub, hKInv.1.2, hKInv.2])
      · have hv : off = 33 := by omega
        subst hv; have hp := hAt 33 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        exact stepBranchAb 34 (by decide) _ rfl hp (fun hC =>
          ⟨hKInv.1, hKInv.2, Nat.one_le_iff_ne_zero.mpr (by simpa [evalCond, hZ] using hC)⟩)
          (fun cls => by cases cls <;> simp [pendingKiHub])
      · have hv : off = 34 := by omega
        subst hv; have hp := hAt 34 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        simp only [KiHubBlkInv] at hKInv
        exact stepCapDec 35 (by decide) .ro fbCapRo rfl hp hKInv.2.2 rfl (by simp [fbCapRo, fR])
          ⟨kiBase12_set_of_val P hKInv.1 (by simp [fbCapRo, fR]) (by simp [fbCapRo, fR]) (by simp [fbCapRo, fR]),
           by rw [set_regs_eq, upd_ne_val (by simp [regCur, fbCapRo, sysReg, fR])]; exact hKInv.2.1⟩
          (fun cls => by cases cls <;> simp [pendingKiHub])
      · have hv : off = 35 := by omega
        subst hv; have hp := hAt 35 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        simp only [KiHubBlkInv] at hKInv
        exact stepJump36 hp hKInv.1 (fun cls => by cases cls <;> simp [pendingKiHub, hKInv.2])
      · have hv : off = 36 := by omega
        subst hv; have hp := hAt 36 (by decide) rfl; simp only [kiCapHubCore, List.getElem_cons_succ, List.getElem_cons_zero] at hp
        simp only [KiHubBlkInv] at hKInv
        have hSafe73 : P.SafeJumpTarget 73 := by
          have hPC := P.pcEqs
          exact ⟨by decide, by decide, fun b hb hIn => by
            rcases allMPrimBlocks_mem_cases P hb with h | h | h | h <;> omega⟩
        have hNPOL : isAnyProtectedReg (regOutLen (r_R := rChain) (r_A := P.r_A)) = false :=
          isAnyProtectedReg_sys_of_ge3 15 (by decide) (by decide)
        have hStep36 : ∀ {c' : RAMCfg P.regs},
            RAMStep.next c' ∈ support (ramStepWithin (spec := spec) P.w RAMMacros.none maxTime P.prog c) →
            CapInv P c' ∧ ∀ cls, cfgCapB P cls c' = capLive P cls c.data.regs := by
          intro c' hst
          obtain ⟨_, _, nBits, _, _, hpc', hd'⟩ := next_of_ramStepWithin hst hp
          obtain ⟨hZ', h1', hW', hM'⟩ := upd_consts_of_not_prot P (v := nBits) hNPOL hZ h1 hW hM
          obtain ⟨hCI, hP0⟩ := postBoot_at_safeTarget P hSafe73 c'.data
            (by rw [hd']; exact hZ') (by rw [hd']; exact h1') (by rw [hd']; exact hW') (by rw [hd']; exact hM')
          have hpc73 : c'.pc = 73 := by omega
          refine ⟨capInv_of_eq_pc_data P hCI hpc73.symm rfl, fun cls => ?_⟩
          rw [cfgCapB_ge19 P cls (by omega), hpc73, hP0 cls, Nat.add_zero, hd']
          exact capLive_update_not_prot P cls _ _ _ hNPOL
        refine ⟨fun {c'} hst => ⟨(hStep36 hst).1, fun cls => by
            rw [(hStep36 hst).2 cls, cfgCapB_ge19 P cls (by omega)]; omega⟩,
          fun {qPtr qLen qOut qOutLen} hpQ => by
            rw [hp] at hpQ
            obtain ⟨rfl, rfl, rfl, rfl⟩ := RAMInstr.query.inj (Option.some.inj hpQ).symm
            exact ⟨rfl, rfl, by omega, hKInv, hPendC, fun hst => (hStep36 hst).2⟩⟩
      · omega

/-- Master step theorem for `FB3AParams.prog` across ALL configurations! -/
theorem step_capInv_and_budget {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (P : FB3AParams) (hw11 : 11 ≤ P.w) (maxTime : ℕ) :
    (∀ {c c' : RAMCfg P.regs}, CapInv P c →
      RAMStep.next c' ∈ support (ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none maxTime P.prog c) →
      CapInv P c' ∧ ∀ cls, cfgCapB P cls c' ≤ cfgCapB P cls c) ∧
    (∀ {c : RAMCfg P.regs} {ptr len outR outLen : Fin P.regs} {q : (MPrimGA ℓ Pt + keyIndSpec S).Domain} {rem : List Bool},
      CapInv P c →
      P.prog[c.pc]? = some (.query ptr len outR outLen) →
      BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain)
        (unpackWords P.w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem) →
      (∀ kq, q = .inr kq → (BitCodec.encode kq).length ≤ P.n_ki) ∧
      ∀ cls, fb3aCapPred S ℓ Pt cls q = true →
        1 ≤ cfgCapB P cls c ∧
        ∀ {c' : RAMCfg P.regs},
          RAMStep.next c' ∈ support (ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none maxTime P.prog c) →
          cfgCapB P cls c' + 1 ≤ cfgCapB P cls c) := by
  have hBoth : ∀ {c : RAMCfg P.regs}, CapInv P c →
      (∀ {c' : RAMCfg P.regs},
        RAMStep.next c' ∈ support (ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none maxTime P.prog c) →
        CapInv P c' ∧ ∀ cls, cfgCapB P cls c' ≤ cfgCapB P cls c) ∧
      (∀ {ptr len outR outLen : Fin P.regs} {q : (MPrimGA ℓ Pt + keyIndSpec S).Domain} {rem : List Bool},
        P.prog[c.pc]? = some (.query ptr len outR outLen) →
        BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain)
          (unpackWords P.w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem) →
        (∀ kq, q = .inr kq → (BitCodec.encode kq).length ≤ P.n_ki) ∧
        ∀ cls, fb3aCapPred S ℓ Pt cls q = true →
          1 ≤ cfgCapB P cls c ∧
          ∀ {c' : RAMCfg P.regs},
            RAMStep.next c' ∈ support (ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none maxTime P.prog c) →
            cfgCapB P cls c' + 1 ≤ cfgCapB P cls c) := by
    intro c hInv
    by_cases hpc19 : c.pc < 19
    · refine ⟨fun hst => boot_step_capInv P hpc19 hInv hst, fun hpQ _ => ?_⟩
      obtain ⟨hBootP, _⟩ := P.prog_segments
      have hp := hBootP c.pc (by simp; exact hpc19); rw [Nat.zero_add, hpQ] at hp
      have hMem : RAMInstr.query _ _ _ _ ∈ P.bootSeg := Option.some.inj hp ▸ List.getElem_mem _
      simp [FB3AParams.bootSeg] at hMem
    · by_cases hpcLt : c.pc < P.prog.length
      · unfold CapInv at hInv; simp only [hpc19, ↓reduceIte] at hInv
        obtain ⟨hZ, h1, hW, hM, hKH, hMP⟩ := hInv
        rcases classify_pc P (by omega) hpcLt with
          ⟨h36, h72, _⟩ | ⟨b, hFM⟩ | ⟨hNotKi, hNone, ins, hpIns, hAll⟩
        · obtain ⟨hN, hQ36⟩ := kiHub_step_capInv (spec := MPrimGA ℓ Pt + keyIndSpec S)
            P (c.pc - 36) (by omega) (by omega) hZ h1 hW hM (hKH ⟨h36, h72⟩)
          refine ⟨hN, fun {ptr len outR outLen q rem} hpQ hDec => ?_⟩
          obtain ⟨rfl, rfl, h19c, hBase, hPend36, hCapDrop⟩ := hQ36 hpQ
          obtain ⟨_, hInl, hInr⟩ := decode_sum_and_one (by omega) hDec
          obtain ⟨_, hCurEq, hBit1, hLenLe, h682, h426⟩ := hBase
          have hNotInl : ∀ mp, q ≠ .inl mp := fun mp hq => by
            obtain ⟨h0, _⟩ := hInl mp hq; rw [← hCurEq] at h0; exact hBit1 h0
          have hFitKi : ∀ kq, q = .inr kq → (BitCodec.encode kq).length ≤ P.n_ki := by
            intro kq hq
            obtain ⟨_, rest, hbs, hSub⟩ := hInr kq hq
            have hLenN : c.data.regs regALen ≤ P.n_ki + 1 := hLenLe.trans (Nat.min_le_left _ _)
            have hRestLen : rest.length + 1 = c.data.regs regALen := by
              have := unpackWords_length (w := P.w) (by omega) c.data.mem
                (c.data.regs regAPtr) (c.data.regs regALen)
              rw [hbs] at this; simpa using this
            have hEnc := decodeEncodeLenLe_keyIndQuery S hSub; omega
          refine ⟨hFitKi, fun cls hPr => ?_⟩
          rcases q with mp | kq
          · exact absurd rfl (hNotInl mp)
          · have h682m : c.data.mem (c.data.regs regAPtr) &&& 682 ≠ 682 := by rwa [← hCurEq]
            have h426m : c.data.mem (c.data.regs regAPtr) &&& 426 ≠ 170 := by rwa [← hCurEq]
            obtain ⟨hRoIff, hSendIff, hRecvIff⟩ := ki_mask_classify hw11 hDec h682m h426m
            rw [← hCurEq] at hRoIff hSendIff hRecvIff
            have hDrop : ∀ {cls}, pendingAt P cls c.pc c.data.regs = 1 →
                1 ≤ cfgCapB P cls c ∧
                ∀ {c' : RAMCfg P.regs},
                  RAMStep.next c' ∈ support (ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none maxTime P.prog c) →
                  cfgCapB P cls c' + 1 ≤ cfgCapB P cls c := fun hP1 =>
              ⟨by rw [cfgCapB_ge19 P _ h19c, hP1]; omega, fun hst => by
                rw [hCapDrop hst _, cfgCapB_ge19 P _ h19c, hP1]⟩
            cases cls <;> simp only [fb3aCapPred, decide_eq_true_eq] at hPr
            · cases hPr
            · exact hDrop (by rw [hPend36 .tot]; simp [pendingKiHub])
            · exact hDrop (by rw [hPend36 .ro]; simp [pendingKiHub, hRoIff.2 hPr])
            · have hNe431 : c.data.regs regCur &&& 2047 ≠ 431 := fun h => by have := hRoIff.1 h; omega
              exact hDrop (by rw [hPend36 .send]; simp [pendingKiHub, hNe431, hSendIff.2 hPr])
            · have hNe431 : c.data.regs regCur &&& 2047 ≠ 431 := fun h => by have := hRoIff.1 h; omega
              exact hDrop (by rw [hPend36 .recv]; simp [pendingKiHub, hNe431, hRecvIff.2 hPr])
            · have hNe431 : c.data.regs regCur &&& 2047 ≠ 431 := fun h => hPr (hRoIff.1 h)
              exact hDrop (by rw [hPend36 .on]; simp [pendingKiHub, hNe431])
        · obtain ⟨hN, hQM⟩ := mprimBlk_step_capInv (spec := MPrimGA ℓ Pt + keyIndSpec S)
            P hFM hZ h1 hW hM (hMP b hFM)
          refine ⟨hN, fun {ptr len outR outLen q rem} hpQ hDec => ?_⟩
          obtain ⟨rfl, rfl, h19c, hCurEq, hBit0, hPend1, hCapDrop⟩ := hQM hpQ
          obtain ⟨_, _, hInr⟩ := decode_sum_and_one (by omega) hDec
          have hNotInr : ∀ kq, q ≠ .inr kq := fun kq hq => by
            obtain ⟨hNe0, _⟩ := hInr kq hq; rw [← hCurEq] at hNe0; exact hNe0 hBit0
          refine ⟨fun kq hq => absurd hq (hNotInr kq), fun cls hPr => ?_⟩
          rcases q with mp | kq
          · cases cls <;> simp only [fb3aCapPred, beq_iff_eq] at hPr
            · exact ⟨by rw [cfgCapB_ge19 P .mp h19c, hPend1]; omega, fun hst => by
                rw [hCapDrop hst, cfgCapB_ge19 P .mp h19c, hPend1]⟩
            all_goals cases hPr
          · exact absurd rfl (hNotInr kq)
        · refine ⟨fun hst => inert_step_capInv P (by omega) hNotKi hNone hpIns hAll hZ h1 hW hM hst,
            fun hpQ _ => by rw [hpIns] at hpQ; obtain ⟨rfl⟩ := Option.some.inj hpQ; exact False.elim hAll⟩
      · have hpNone : P.prog[c.pc]? = none := List.getElem?_eq_none (by omega)
        refine ⟨fun hst => by unfold ramStepWithin at hst; simp [hpNone] at hst,
          fun hpQ _ => by rw [hpNone] at hpQ; cases hpQ⟩
  exact ⟨fun hI hst => (hBoth hI).1 hst, fun hI hpQ hDec => (hBoth hI).2 hpQ hDec⟩

/-- **Parametric `CfgQueryBudget` for all 6 `FB3ACapCls` classes on `P.prog`.** -/
theorem cfgQueryBudget_prog {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (P : FB3AParams) (hw11 : 11 ≤ P.w) (maxTime : ℕ) (cls : FB3ACapCls) :
    CfgQueryBudget (MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime
      (fb3aCapPred S ℓ Pt cls) (CapInv P) (cfgCapB P cls) := by
  obtain ⟨hNext, hQ⟩ := step_capInv_and_budget P (S := S) (ℓ := ℓ) (Pt := Pt) hw11 maxTime
  exact
    { inv_next := fun hI hst => (hNext hI hst).1
      budget_mono := fun hI hst => (hNext hI hst).2 cls
      query_dec := fun hI hp _ _ hDec hPr => (hQ hI hp hDec).2 cls hPr }

theorem isQueryBoundP_evalOracleRAM_cls {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    {In Out : Type} [BitCodec In] [BitCodec Out]
    (P : FB3AParams) (hw11 : 11 ≤ P.w) (maxTime : ℕ) (cls : FB3ACapCls)
    (dOut : Out) (x : In) :
    IsQueryBoundP (evalOracleRAM (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none P.prog
      dOut maxTime x)
      (fun t => liftPred (fb3aCapPred S ℓ Pt cls) t = true) (capInit P cls) := by
  refine isQueryBoundP_evalOracleRAM_of_cfgBudget (cfgQueryBudget_prog P hw11 maxTime cls) ?_
  intro c₀ hL
  unfold ramLoad at hL; dsimp only at hL; split_ifs at hL; cases hL
  have h0 : (0 : ℕ) < 19 := by decide
  refine ⟨?_, by simp [cfgCapB, h0]⟩
  unfold CapInv; simp only [h0, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; omega)

/-! ## §4. Unconditional `AllGameQueriesFit P.n_ki` & Master `queryBounded_and_fit_prog` -/

private def fitKi2 (S : Setup) (ι₁ : Type) (n : ℕ) : ℕ ⊕ (ι₁ ⊕ KeyIndQuery S) → Prop
  | .inr (.inr kq) => (BitCodec.encode kq).length ≤ n
  | _ => True

private def fitKi1 (S : Setup) (n : ℕ) : ℕ ⊕ KeyIndQuery S → Prop
  | .inr kq => (BitCodec.encode kq).length ≤ n
  | .inl _ => True

private theorem allGameQueriesFit_of_allQ_fitKi1 {S : Setup} (n : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (h : AllQ (fitKi1 S n) oa) :
    AllGameQueriesFit n oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind t k ih =>
      have ⟨ht, hk⟩ := (allQ_query_bind_iff (fitKi1 S n) t k).1 h
      rcases t with u | kq
      · exact fun v => ih v (hk v)
      · exact ⟨ht, fun v => ih v (hk v)⟩

private theorem allQ_evalOracleRAM_of_step_inv {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {In Out : Type} [BitCodec In] [BitCodec Out] {x : In}
    {w maxTime : ℕ} {p : RAMProgram r} {Inv : RAMCfg r → Prop}
    {Pr : ℕ ⊕ spec.Domain → Prop}
    (hCoin : ∀ u, Pr (.inl u))
    (hInit : ∀ c₀, ramLoad w (RAMSnapshot.empty r) (BitCodec.encode (α := In) x) = some c₀ → Inv c₀)
    (hNext : ∀ {c c' : RAMCfg r}, Inv c →
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) → Inv c')
    (hQ : ∀ {c : RAMCfg r} {ptr len outR outLen : Fin r} {q : spec.Domain} {rem : List Bool},
      Inv c → p[c.pc]? = some (.query ptr len outR outLen) →
      BitCodec.decode (α := spec.Domain)
        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem) →
      Pr (.inr q))
    (dOut : Out) :
    AllQ Pr (evalOracleRAM (spec := spec) w RAMMacros.none p dOut maxTime x) := by
  have hRun : ∀ (fuel : ℕ) {c : RAMCfg r}, Inv c →
      AllQ Pr (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c) := by
    intro fuel
    induction fuel with
    | zero => intro _ _; simp [ramRunWithin]
    | succ fuel ih =>
        intro c hInv
        simp only [ramRunWithin]
        have hCont : ∀ c' : RAMCfg r,
            RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
            AllQ Pr (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c') :=
          fun _ hst => ih (hNext hInv hst)
        unfold ramStepWithin
        rcases hp : p[c.pc]? with _ | instr
        · simp
        · dsimp only
          split_ifs with hpre
          · cases instr with
            | const _ _ | bin _ _ _ _ =>
                rw [bind_assoc]; unfold ramStep; simp only [hp]
                split_ifs with hF
                · simp only [pure_bind]; split_ifs with hT
                  · simp only [pure_bind]; apply hCont; unfold ramStepWithin ramStep; simp [hp, hpre, hF, hT]
                  · simp
                · simp
            | copy _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
                rw [bind_assoc]; unfold ramStep; simp only [hp, pure_bind]
                by_cases hT : c.time + 1 ≤ maxTime
                · simp only [hT, ↓reduceIte, pure_bind]; apply hCont; unfold ramStepWithin ramStep; simp [hp, hpre, hT]
                · simp [hT]
            | rand _ _ =>
                rw [bind_assoc]; unfold ramStep; simp only [hp, bind_assoc]
                refine (allQ_query_bind_iff Pr (.inl _) _).2 ⟨hCoin _, fun v => ?_⟩
                split_ifs with hF
                · simp only [pure_bind]; split_ifs with hT
                  · simp only [pure_bind]; apply hCont
                    unfold ramStepWithin ramStep
                    simp only [hp, hpre, ↓reduceIte, bind_assoc, mem_support_bind_iff]
                    exact ⟨v, by simp, by simp [hF, hT]⟩
                  · simp
                · simp
            | query ptr len _ _ =>
                rw [bind_assoc]; unfold ramStep; simp only [hp]
                split_ifs with hFA
                · cases hDec : BitCodec.decode (α := spec.Domain)
                      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                  | none => simp
                  | some qr =>
                      simp only [bind_assoc]
                      refine (allQ_query_bind_iff Pr (.inr qr.1) _).2 ⟨hQ hInv hp hDec, fun ans => ?_⟩
                      split_ifs with hFO
                      · simp only [pure_bind]; split_ifs with hT
                        · simp only [pure_bind]; apply hCont
                          unfold ramStepWithin ramStep
                          simp only [hp, hpre, ↓reduceIte, hFA, hDec, bind_assoc, mem_support_bind_iff]
                          exact ⟨ans, by simp, by simp [hFO, hT]⟩
                        · simp
                      · simp
                · simp
            | «macro» _ _ _ _ _ =>
                rw [bind_assoc]; unfold ramStep; simp only [hp]; split_ifs <;> simp [RAMMacros.none]
            | halt _ _ =>
                rw [bind_assoc]; unfold ramStep; simp only [hp]
                split_ifs with hFA
                · simp only [pure_bind]; split_ifs <;> simp
                · simp
          · simp
  unfold evalOracleRAM ramRunPhase
  refine allQ_bind Pr _ _ ?_ fun o => by cases o with | none => simp | some oc => dsimp; split <;> simp
  cases hL : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) with
  | none => simp
  | some c₀ => exact hRun maxTime (hInit c₀ hL)

private theorem allQ_fitKi2_evalOracleRAM {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    {In Out : Type} [BitCodec In] [BitCodec Out]
    (P : FB3AParams) (hw11 : 11 ≤ P.w) (maxTime : ℕ) (dOut : Out) (x : In) :
    AllQ (fitKi2 S (MPrimGA ℓ Pt).Domain P.n_ki)
      (evalOracleRAM (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none P.prog
        dOut maxTime x) := by
  obtain ⟨hNext, hQ⟩ := step_capInv_and_budget P (S := S) (ℓ := ℓ) (Pt := Pt) hw11 maxTime
  refine allQ_evalOracleRAM_of_step_inv (x := x) (Inv := CapInv P) (fun _ => trivial) (fun c₀ hL => ?_)
    (fun hI hst => (hNext hI hst).1) (fun {c ptr len outR outLen q rem} hI hp hDec => ?_) dOut
  · unfold ramLoad at hL; dsimp only at hL; split_ifs at hL; cases hL
    have h0 : (0 : ℕ) < 19 := by decide
    unfold CapInv; simp only [h0, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; omega)
  · rcases hq : q with _ | kq
    · trivial
    · exact (hQ hI hp hDec).1 kq hq

private theorem isQueryBoundP_liftM_probComp_zero {ι : Type} {G : OracleSpec ι}
    {Pr : ℕ ⊕ ι → Prop} [DecidablePred Pr] (hCoin : ∀ u, ¬ Pr (.inl u))
    {α : Type} (mx : ProbComp α) (n : ℕ) :
    IsQueryBoundP (liftM mx : OracleComp (unifSpec + G) α) Pr n := by
  induction mx using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u k ih =>
      change IsQueryBoundP ((liftM ((unifSpec + G).query (.inl u)) :
        OracleComp (unifSpec + G) _) >>= fun v => liftM (k v)) Pr n
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (hCoin u), fun v => by simp [hCoin u, ih v]⟩

private theorem isQueryBoundP_mono_nat {ι : Type} {T : OracleSpec ι} {α : Type}
    {X : OracleComp T α} {p : ι → Prop} [DecidablePred p] {n m : ℕ}
    (h : IsQueryBoundP X p n) (hnm : n ≤ m) : IsQueryBoundP X p m := by
  induction X using OracleComp.inductionOn generalizing n m with
  | pure _ => simp
  | query_bind t k ih =>
      rw [isQueryBoundP_query_bind_iff] at h ⊢
      refine ⟨h.1.imp_right fun hp => by omega, fun u => ?_⟩
      by_cases hp : p t
      · simp only [hp, ↓reduceIte] at h ⊢; exact ih u (by simpa [hp] using h.2 u) (by omega)
      · simp only [hp, ↓reduceIte] at h ⊢; exact ih u (by simpa [hp] using h.2 u) hnm

private theorem isQueryBoundP_simMPrimAdv_of_cls {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimBundle ℓ Pt)
    {cls : FB3ACapCls} {Pr : ℕ ⊕ KeyIndQuery S → Prop} [DecidablePred Pr]
    (hCoin : ∀ u, ¬ Pr (.inl u))
    (hMp : ∀ mp, fb3aCapPred S ℓ Pt cls (.inl mp) = false)
    (hKi : ∀ kq, Pr (.inr kq) ↔ fb3aCapPred S ℓ Pt cls (.inr kq) = true)
    {α : Type} (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α) {cap : ℕ}
    (hB : IsQueryBoundP X (fun t => liftPred (fb3aCapPred S ℓ Pt cls) t = true) cap) :
    IsQueryBoundP (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) X) Pr cap := by
  induction X using OracleComp.inductionOn generalizing cap with
  | pure _ => simp
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hB
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
      rcases t with u | (mp | kq)
      · change IsQueryBoundP ((liftM ((unifSpec + keyIndSpec S).query (.inl u)) :
            OracleComp (unifSpec + keyIndSpec S) _) >>= _) Pr cap
        rw [isQueryBoundP_query_bind_iff]
        have hLiftU : liftPred (fb3aCapPred S ℓ Pt cls) (.inl u) = false := rfl
        refine ⟨Or.inl (hCoin u), fun v => ?_⟩
        simp only [hCoin u, ↓reduceIte]
        exact ih v (by simpa only [hLiftU, Bool.false_eq_true, ↓reduceIte] using hB.2 v)
      · have hLiftM : liftPred (fb3aCapPred S ℓ Pt cls) (.inr (.inl mp)) = false := hMp mp
        rcases mp with p | p <;> {
          dsimp only [simMPrimAdv]
          refine isQueryBoundP_mono_nat
            (isQueryBoundP_bind (n := 0) (m := cap)
              (isQueryBoundP_liftM_probComp_zero hCoin _ 0) fun v _ => ?_)
            (Nat.zero_add cap).le
          exact ih v (by simpa only [hLiftM, Bool.false_eq_true, ↓reduceIte] using hB.2 v)
        }
      · change IsQueryBoundP ((liftM ((unifSpec + keyIndSpec S).query (.inr kq)) :
            OracleComp (unifSpec + keyIndSpec S) _) >>= _) Pr cap
        rw [isQueryBoundP_query_bind_iff]
        have hIff := hKi kq
        refine ⟨hB.1.imp_left fun hNot hp => hNot (hIff.1 hp), fun v => ?_⟩
        by_cases hp : Pr (.inr kq)
        · have hTrue : liftPred (fb3aCapPred S ℓ Pt cls) (.inr (.inr kq)) = true := hIff.1 hp
          simp only [hp, ↓reduceIte]; exact ih v (by simpa only [hTrue, ↓reduceIte] using hB.2 v)
        · have hFalse : ¬ liftPred (fb3aCapPred S ℓ Pt cls) (.inr (.inr kq)) = true := fun ht => hp (hIff.2 ht)
          simp only [hp, ↓reduceIte]; exact ih v (by simpa only [hFalse, Bool.false_eq_true, ↓reduceIte] using hB.2 v)

/-- **Master unconditional syntactic 6-cap `QueryBounded` + `AllGameQueriesFit` +
`(b_ki.q_total, c_R1_cap + c_R2_cap)` certificate for `FB3AParams.prog`!** -/
theorem queryBounded_and_fit_prog {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (MP : ModelPrimBundle ℓ Pt) (b_ki : QueryBudget)
    (hw11 : 11 ≤ P.w)
    (hCaps : P.q_ro_cap ≤ b_ki.q_ro ∧ P.q_send_cap ≤ S.N_send_tot ∧
      P.q_recv_cap ≤ S.N_recv_tot ∧ P.q_tot_cap ≤ b_ki.q_total ∧ P.q_on_cap ≤ b_ki.q_on)
    (maxTime : ℕ) :
    let g : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool :=
      fun x => evalOracleRAM P.w RAMMacros.none P.prog false maxTime x
    let oa := simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (g ())
    QueryBounded (⟨oa⟩ : KeyIndAdversary S) b_ki ∧
    AllGameQueriesFit P.n_ki oa ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) b_ki.q_total ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) (P.c_R1_cap + P.c_R2_cap) := by
  intro g oa
  have hCls := fun cls => isQueryBoundP_evalOracleRAM_cls P (S := S) (ℓ := ℓ) (Pt := Pt) hw11 maxTime cls false ()
  have mkKi : ∀ (cls : FB3ACapCls) {Pr : ℕ ⊕ KeyIndQuery S → Prop} [DecidablePred Pr] {cap : ℕ},
      (∀ u, ¬ Pr (.inl u)) → (∀ mp, fb3aCapPred S ℓ Pt cls (.inl mp) = false) →
      (∀ kq, Pr (.inr kq) ↔ fb3aCapPred S ℓ Pt cls (.inr kq) = true) →
      capInit P cls ≤ cap → IsQueryBoundP oa Pr cap := by
    intro cls _ _ _ hC hM hK hLe
    exact isQueryBoundP_mono_nat
      (isQueryBoundP_simMPrimAdv_of_cls MP (cls := cls) hC hM hK (g ()) (hCls cls)) hLe
  have hRo : IsQueryBoundP oa isKeyIndRoQuery b_ki.q_ro :=
    mkKi .ro (fun _ h => h) (fun _ => rfl) (fun kq => by cases kq <;> simp [isKeyIndRoQuery, fb3aCapPred, kiSubCls]) hCaps.1
  have hSend : IsQueryBoundP oa isKeyIndSendQuery S.N_send_tot :=
    mkKi .send (fun _ h => h) (fun _ => rfl) (fun kq => by cases kq <;> simp [isKeyIndSendQuery, fb3aCapPred, kiSubCls]) hCaps.2.1
  have hRecv : IsQueryBoundP oa isKeyIndRecvQuery S.N_recv_tot :=
    mkKi .recv (fun _ h => h) (fun _ => rfl) (fun kq => by cases kq <;> simp [isKeyIndRecvQuery, fb3aCapPred, kiSubCls]) hCaps.2.2.1
  have hTot : IsQueryBoundP oa (fun q => isGameQuery q = true) b_ki.q_total :=
    mkKi .tot (fun _ h => by simp [isGameQuery] at h) (fun _ => rfl) (fun _ => by simp [isGameQuery, fb3aCapPred]) hCaps.2.2.2.1
  have hOn : IsQueryBoundP oa isKeyIndOnlineQuery b_ki.q_on :=
    mkKi .on (fun _ h => h) (fun _ => rfl) (fun kq => by cases kq <;> simp [isKeyIndOnlineQuery, fb3aCapPred, kiSubCls]) hCaps.2.2.2.2
  have hFit : AllGameQueriesFit P.n_ki oa := by
    refine allGameQueriesFit_of_allQ_fitKi1 P.n_ki oa ?_
    refine allQ_simulateQ (fitKi2 S (MPrimGA ℓ Pt).Domain P.n_ki) (fitKi1 S P.n_ki) _
      (fun t ht => ?_) (g ()) (allQ_fitKi2_evalOracleRAM P hw11 maxTime false ())
    rcases t with u | (p | p) | kq
    · simpa [simMPrimAdv] using allQ_query (T := unifSpec + keyIndSpec S) (fitKi1 S P.n_ki) (.inl u) trivial
    · simpa [simMPrimAdv] using allQ_liftM_probComp (W := keyIndSpec S) (fitKi1 S P.n_ki) (fun _ => trivial) (primImpl MP.P p)
    · simpa [simMPrimAdv] using allQ_liftM_probComp (W := keyIndSpec S) (fitKi1 S P.n_ki) (fun _ => trivial) _
    · simpa [simMPrimAdv] using allQ_query (T := unifSpec + keyIndSpec S) (fitKi1 S P.n_ki) (.inr kq) ht
  have hQKi : IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) b_ki.q_total := by
    refine isQueryBoundP_mono_nat ?_ hCaps.2.2.2.1
    convert hCls .tot using 2
    · rename_i t; rcases t with _ | (_ | _) <;> rfl
    · rfl
  have hQMp : IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) (P.c_R1_cap + P.c_R2_cap) := by
    convert hCls .mp using 2
    · rename_i t; rcases t with _ | (_ | _) <;> rfl
    · rfl
  exact ⟨⟨hRo, hSend, hRecv, hTot, hOn⟩, hFit, hQKi, hQMp⟩

end CapInvariant

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCaps
