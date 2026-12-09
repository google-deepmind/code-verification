/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.CompCli.Defs -- proof-setup: allow-public-import smDefaultResp appears in public theorems
public import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets -- proof-setup: allow-public-import emb8, proj8, s0..s7, shiftLift8 appear in public defs/theorems
public import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec -- proof-setup: allow-public-import PureExec appears in public theorems
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose -- proof-setup: allow-public-import flatPrefixQBufOK2 appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import SessHonestAns appears in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import ramRunHaltsFlat, RAMPhaseHaltsFlat appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst -- proof-setup: allow-public-import MPrimSessHonestBoth appears in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocPhaseBitsTight appears in public signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Hardware Query-Site Forward-Secrecy Guard for Stage-2 Prefix Wrapper (`HndlPrefixFsGuard`)

Untrusted, proofs only (`0` `sorry`, `std3` axioms only).

Rewrites every `.query ptr len outR outLen` instruction of a `RAMProgram r` into a jump to a
70-instruction per-query trampoline (`fsGuardTrampoline`) using fresh scratch registers `s0..s7`:
* `s6`: per-`handlePostP` call flag (`0` → `1` on the first `SessGA` query; a second `SessGA`
  query in the same call jumps to the 2-instruction `[]` abort stub `fsGuardAbortStub`, unreachable
  on honest runs where `handlePost` issues `≤ 1` `SessGA` query).
* `s7`: persistent across Stage-2 `handlePostP` calls (`0` at Stage-2 entry; set to `1` immediately
  whenever a `SessGA.corr P` oracle answer has bit 3 = `1`, i.e., `ans = some st`).
* When `s7 = 1` and the wrapped program attempts a non-`corr` `SessGA` query (`bit 0 = 1, bit 1 = 0`),
  the trampoline skips the oracle call and synthesizes `BitCodec.encode ⟨q, none⟩ = BitCodec.encode q ++ [false]`
  directly into `mem[outR..]` and `regs[outLen] := len + 1` (handling both `outR ≤ ptr` forward copy
  and `ptr < outR` backward copy, with zero new touched memory addresses).

This simultaneously delivers:
1. **`RAMPhaseHaltsFlat` + `RAMPhaseCanonQueriesWhere`** at `qPredSess := fun _ => True` and tight
   extra time `≤ 9 * qP + nIO + 88` (`tStep = 10 * T₀ + nIO + 100`).
2. **`FlatModelNoAbortPred`** (`hPostNoAbort`) unconditionally for ALL `gq` and both `s7 = 0` and
   `s7 = 1` (since synthesized `none` is an honest `SessHonestAns ℓ` answer!).
3. **Exact honest `evalRAMPhase` equality** when `s7 = 0` or on `TargetFsGuarded` runs.
4. **Hardware `SmFsGuardedShort` guarantee** on ALL short answers `≤ nAns` (even dishonest ones!),
   so `flatCliStage2Comp ... o` satisfies `eqOnAnsAt (fun _ => nAns) (guardPostCorrSm A) A`!
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuard

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMCond RAMData RAMInstr
  RAMMacros RAMPhaseCanonQueriesWhere RAMProgram RAMSnapshot RAMStep ShortAnsAt ansBudgetSum
  bitsToNat evalRAMPhase natFieldBits natToBits packBits ramCanonQueriesWhere ramInstrBits
  ramInstrPreCost ramLoad ramProgramBits ramQueryPreOK ramRunHaltsAt ramRunPhase ramRunWithin
  ramStep ramStepWithin restrictAnsAt supportAnsAt unpackWords wordsFor writeWords)
open CryptoVerification.E2E.Abstract (MPrimGA SessGA mprimAnsBudget)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (CfgLiftRel advHaltSitesAux_append
  advHaltSitesAux_len_shift advQuerySitesAux_append advQuerySitesAux_len_shift emb8 emb8_injective
  getD_unpackWords natFieldBits_add_le packBits_getD packBits_getD_lt_two_pow proj8 proj8Data
  proj8Data_set_emb8 proj8Data_set_hi proj8_empty s0 s1 s2 s3 s4 s5 s6 s7 shiftLift8
  shiftLift8_haltSites_len shiftLift8_instrSum_le shiftLift8_length shiftLift8_querySites_len
  shiftLiftInstr8 testBit_bitsToNat testBit_packBits_getD)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec (PureExec)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  shortAnsAt_singleOracleSigma_iff shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (restrictAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose (flatPrefixQBufOK2)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (SessHonestAns)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (RAMPhaseHaltsFlat
  ramRunHaltsFlat ramRunHaltsFlat_mono)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst (MPrimSessHonestBoth)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (packBits_length packBits_mem_lt
  unpackWords_length wordsFor_zero writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)

/-! ## §1. Universal Word-Width Data Invariant (`RAMDataFits`) -/

section RamDataFits

/-- Every register and memory cell fits in `w` bits (`< 2 ^ w`). -/
@[expose] def RAMDataFits {r : ℕ} (w : ℕ) (d : RAMData r) : Prop :=
  (∀ i : Fin r, Fits w (d.regs i)) ∧ (∀ a : ℕ, Fits w (d.mem a))

theorem ramDataFits_empty {r w : ℕ} :
    RAMDataFits w (RAMSnapshot.empty r).data := by
  have h0 : Fits w 0 := Nat.two_pow_pos w
  exact ⟨fun _ => h0, fun _ => h0⟩

theorem ramDataFits_set {r w : ℕ} {d : RAMData r} (h : RAMDataFits w d) (i : Fin r) {v : ℕ}
    (hv : Fits w v) : RAMDataFits w (d.set i v) := by
  refine ⟨fun j => ?_, h.2⟩
  dsimp only [RAMData.set]
  by_cases hj : j = i
  · subst hj; simpa using hv
  · simp [Function.update, hj, h.1 j]

theorem ramDataFits_writeWords {r w : ℕ} {regs : Fin r → ℕ} {mem : ℕ → ℕ}
    (hR : ∀ i, Fits w (regs i)) (hM : ∀ a, Fits w (mem a))
    (base : ℕ) {ws : List ℕ} (hW : ∀ u ∈ ws, Fits w u) :
    RAMDataFits w ⟨regs, writeWords mem base ws⟩ := by
  refine ⟨hR, fun a => ?_⟩
  dsimp only
  by_cases ha : base ≤ a ∧ a < base + ws.length
  · have hj : a - base < ws.length := by omega
    rw [show a = base + (a - base) by omega, writeWords_in mem base ws (a - base) hj]
    exact hW _ (List.getElem_mem hj)
  · rw [writeWords_out mem base ws a (by omega)]
    exact hM a

theorem ramDataFits_ramLoad {r w : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c : RAMCfg r}
    (hD : RAMDataFits w snap.data) (hLoad : ramLoad w snap bs = some c) :
    RAMDataFits w c.data := by
  unfold ramLoad at hLoad
  dsimp only at hLoad
  split_ifs at hLoad with hFit
  cases hLoad
  refine ramDataFits_writeWords hD.1 hD.2 0 fun u hu => ?_
  simp only [List.mem_cons] at hu
  rcases hu with rfl | hu
  · exact hFit.1
  · exact packBits_mem_lt bs hu

private theorem mem_supportAnsAt_pure_fg {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} (a x : α) :
    x ∈ supportAnsAt (spec := W) ansW (pure a) ↔ x = a := by
  simp [supportAnsAt]

theorem ramDataFits_ramStepWithin {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ} {c : RAMCfg r}
    (hD : RAMDataFits w c.data) :
    ∀ {st : RAMStep r},
      st ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none maxTime p c) →
      match st with
      | .fault => True
      | .halt _ c' => RAMDataFits w c'.data
      | .next c' => RAMDataFits w c'.data := by
  have hCheck : ∀ {st0 st : RAMStep r},
      (match st0 with
        | .fault => True
        | .halt _ c' => RAMDataFits w c'.data
        | .next c' => RAMDataFits w c'.data) →
      st ∈ supportAnsAt (spec := W) ansW
        (match st0 with
          | .next c' => if c'.time ≤ maxTime then pure (.next c') else pure .fault
          | .halt out c' => if c'.time ≤ maxTime then pure (.halt out c') else pure .fault
          | .fault => pure .fault) →
      match st with
      | .fault => True
      | .halt _ c' => RAMDataFits w c'.data
      | .next c' => RAMDataFits w c'.data := by
    intro st0 st h0 hst
    cases st0 with
    | fault => dsimp only at hst; rw [mem_supportAnsAt_pure_fg] at hst; subst hst; trivial
    | halt out c' =>
        dsimp only at h0 hst
        split_ifs at hst <;> (rw [mem_supportAnsAt_pure_fg] at hst; subst hst)
        · exact h0
        · trivial
    | next c' =>
        dsimp only at h0 hst
        split_ifs at hst <;> (rw [mem_supportAnsAt_pure_fg] at hst; subst hst)
        · exact h0
        · trivial
  intro st hst
  unfold ramStepWithin at hst
  cases hpc : p[c.pc]? with
  | none =>
      rw [hpc, mem_supportAnsAt_pure_fg] at hst; subst hst; trivial
  | some ins =>
      rw [hpc] at hst; dsimp only at hst
      split_ifs at hst with hPre
      · simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hst
        obtain ⟨st0, hst0, hFin⟩ := hst
        refine hCheck ?_ hFin
        cases ins with
        | const d v =>
            simp only [ramStep, hpc] at hst0
            split_ifs at hst0 with hf
            · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst0
              subst hst0; exact ramDataFits_set hD d hf
            · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst0
              subst hst0; trivial
        | copy d s =>
            simp only [ramStep, hpc, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst0
            subst hst0; exact ramDataFits_set hD d (hD.1 s)
        | bin op d a b =>
            simp only [ramStep, hpc] at hst0
            split_ifs at hst0 with hf
            · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst0
              subst hst0; exact ramDataFits_set hD d hf
            · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst0
              subst hst0; trivial
        | load d a =>
            simp only [ramStep, hpc, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst0
            subst hst0; exact ramDataFits_set hD d (hD.2 (c.data.regs a))
        | store a s =>
            simp only [ramStep, hpc, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst0
            subst hst0
            refine ⟨hD.1, fun x => ?_⟩
            by_cases hx : x = c.data.regs a
            · subst hx; simpa using hD.1 s
            · simp [Function.update, hx, hD.2 x]
        | jump t =>
            simp only [ramStep, hpc, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst0
            subst hst0; exact hD
        | branch cnd t =>
            simp only [ramStep, hpc, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst0
            subst hst0; exact hD
        | rand d hi =>
            simp only [ramStep, hpc, simulateQ_bind, mem_support_bind_iff] at hst0
            obtain ⟨v, _, hv⟩ := hst0
            split_ifs at hv with hf
            · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv
              subst hv; exact ramDataFits_set hD d hf
            · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv
              subst hv; trivial
        | query ptr len outR outLen =>
            simp only [ramStep, hpc] at hst0
            split_ifs at hst0 with hFA
            · cases hDec : BitCodec.decode (α := W.Domain)
                  (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
              | none =>
                  rw [hDec] at hst0
                  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst0
                  subst hst0; trivial
              | some qr =>
                  rw [hDec] at hst0
                  simp only [simulateQ_bind, mem_support_bind_iff] at hst0
                  obtain ⟨ans, _, hans⟩ := hst0
                  split_ifs at hans with hFB
                  · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hans
                    subst hans
                    exact ramDataFits_set
                      (ramDataFits_writeWords hD.1 hD.2 (c.data.regs outR)
                        (fun u hu => packBits_mem_lt _ hu))
                      outLen hFB.1
                  · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hans
                    subst hans; trivial
            · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst0
              subst hst0; trivial
        | «macro» _ _ _ _ _ =>
            simp only [ramStep, hpc, RAMMacros.none] at hst0
            split_ifs at hst0 <;>
              (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst0
               subst hst0; trivial)
        | halt ptr len =>
            simp only [ramStep, hpc] at hst0
            split_ifs at hst0 with hFA
            · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst0
              subst hst0; exact hD
            · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst0
              subst hst0; trivial
      · rw [mem_supportAnsAt_pure_fg] at hst; subst hst; trivial

theorem ramDataFits_ramRunWithin {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ} :
    ∀ (fuel : ℕ) {c : RAMCfg r},
      RAMDataFits w c.data →
      ∀ {out : List Bool} {c' : RAMCfg r},
        some (out, c') ∈ supportAnsAt (spec := W) ansW
          (ramRunWithin (spec := W) w RAMMacros.none p maxTime fuel c) →
        RAMDataFits w c'.data
  | 0, _, _, _, _, h => by simp [ramRunWithin, supportAnsAt] at h
  | fuel + 1, c, hD, out, c', h => by
      simp only [ramRunWithin, supportAnsAt, simulateQ_bind, mem_support_bind_iff] at h
      obtain ⟨st, hst, hRest⟩ := h
      have hStep := ramDataFits_ramStepWithin (W := W) (ansW := ansW) hD hst
      cases st with
      | fault => simp at hRest
      | halt out' c₁ =>
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq,
            Prod.mk.injEq] at hRest
          obtain ⟨rfl, rfl⟩ := hRest
          exact hStep
      | next c₁ =>
          exact ramDataFits_ramRunWithin fuel hStep hRest

theorem ramDataFits_evalRAMPhase {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hD : RAMDataFits w snap.data)
    {out : List Bool} {snap' : RAMSnapshot r}
    (hMem : (out, snap') ∈ supportAnsAt (spec := W) ansW
      (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs)) :
    RAMDataFits w snap'.data := by
  unfold evalRAMPhase ramRunPhase at hMem
  cases hL : ramLoad w snap bs with
  | none =>
      rw [hL] at hMem
      simp only [pure_bind, supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hMem
      obtain ⟨rfl, rfl⟩ := hMem
      exact ramDataFits_empty
  | some c₀ =>
      rw [hL] at hMem
      simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hMem
      obtain ⟨o, ho, hEq⟩ := hMem
      cases o with
      | none =>
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hEq
          obtain ⟨rfl, rfl⟩ := hEq
          exact ramDataFits_empty
      | some oc =>
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hEq
          obtain ⟨rfl, rfl⟩ := hEq
          exact ramDataFits_ramRunWithin T (ramDataFits_ramLoad hD hL) ho

end RamDataFits

/-! ## §2. Word-Copy + Tail-Bit Clear & Query/Answer Bit Classification -/

section BitPackingAndClassification

/-- Helper: `wordsFor w L = (L - 1) / w + 1` whenever `0 < w` and `1 ≤ L`. -/
theorem wordsFor_eq_sub_div_succ {w L : ℕ} (hw : 0 < w) (hL : 1 ≤ L) :
    wordsFor w L = (L - 1) / w + 1 := by
  unfold wordsFor
  simp only [Nat.ne_of_gt hw, ↓reduceIte]
  have hEq : L + w - 1 = (L - 1) + w := by omega
  rw [hEq, Nat.add_div_right _ hw]

/-- Helper: when `0 < w` and `1 ≤ L`, `(L - 1) / w` equals `L / w - 1` if `L % w = 0`, else `L / w`. -/
private theorem sub_one_div_eq {w L : ℕ} (hw : 0 < w) (hL : 1 ≤ L) :
    (L - 1) / w = if L % w = 0 then L / w - 1 else L / w := by
  have hDM : w * (L / w) + L % w = L := Nat.div_add_mod L w
  have hModLt : L % w < w := Nat.mod_lt L hw
  split_ifs with hMod
  · have hq : 1 ≤ L / w := by
      rcases Nat.eq_zero_or_pos (L / w) with h0 | hPos
      · rw [h0, Nat.mul_zero, hMod] at hDM; omega
      · exact hPos
    have hL1 : L - 1 = w * (L / w - 1) + (w - 1) := by
      have : w * (L / w) = w * (L / w - 1) + w := by
        calc w * (L / w) = w * ((L / w - 1) + 1) := by rw [Nat.sub_add_cancel hq]
          _ = w * (L / w - 1) + w := by rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hL1, Nat.mul_add_div hw, Nat.div_eq_of_lt (by omega : w - 1 < w), Nat.add_zero]
  · have hModPos : 1 ≤ L % w := Nat.pos_of_ne_zero hMod
    have hL1 : L - 1 = w * (L / w) + (L % w - 1) := by omega
    rw [hL1, Nat.mul_add_div hw, Nat.div_eq_of_lt (by omega : L % w - 1 < w), Nat.add_zero]

/-- `wordsFor w (L + 1)` splits cleanly by `L % w = 0`. -/
theorem wordsFor_succ_eq {w L : ℕ} (hw : 0 < w) (hL : 1 ≤ L) :
    wordsFor w (L + 1) = if L % w = 0 then wordsFor w L + 1 else wordsFor w L := by
  rw [wordsFor_eq_sub_div_succ hw (by omega : 1 ≤ L + 1), wordsFor_eq_sub_div_succ hw hL,
    Nat.add_sub_cancel, sub_one_div_eq hw hL]
  have hDM : w * (L / w) + L % w = L := Nat.div_add_mod L w
  split_ifs with hMod
  · have hq : 1 ≤ L / w := by
      rcases Nat.eq_zero_or_pos (L / w) with h0 | hPos
      · rw [h0, Nat.mul_zero, hMod] at hDM; omega
      · exact hPos
    omega
  · rfl

/-- Copying `mem[ptr .. ptr + nw - 1]` to `mem[outR .. outR + nw - 1]` and zeroing bit `L % w`
(and higher bits of word `nw - 1`, or word `nw` when `L % w = 0`) produces the **exact** memory
state `writeWords mem outR (packBits w (unpackWords w mem ptr L ++ [false]))`. -/
theorem writeWords_copy_and_clear_eq_packBits_append_false {w ptr outR L : ℕ}
    (hw : 0 < w) (hL : 1 ≤ L) {mem : ℕ → ℕ} (hMemFits : ∀ a, Fits w (mem a)) :
    let nw := wordsFor w L
    let mem₁ : ℕ → ℕ := fun a =>
      if outR ≤ a ∧ a < outR + nw then mem (ptr + (a - outR)) else mem a
    let mem₂ : ℕ → ℕ :=
      if L % w = 0 then Function.update mem₁ (outR + nw) 0
      else Function.update mem₁ (outR + nw - 1) (mem₁ (outR + nw - 1) &&& ((1 <<< (L % w)) - 1))
    mem₂ = writeWords mem outR (packBits w (unpackWords w mem ptr L ++ [false])) := by
  intro nw mem₁ mem₂
  let bs := unpackWords w mem ptr L
  let ws := packBits w (bs ++ [false])
  have hBsLen : bs.length = L := unpackWords_length hw mem ptr L
  have hWsLen : ws.length = if L % w = 0 then nw + 1 else nw := by
    dsimp only [ws]
    rw [packBits_length hw, List.length_append, hBsLen, List.length_singleton]
    exact wordsFor_succ_eq hw hL
  have hNwDef : nw = (L - 1) / w + 1 := wordsFor_eq_sub_div_succ hw hL
  have hNwPos : 1 ≤ nw := by rw [hNwDef]; exact Nat.succ_pos _
  have hDM : w * (L / w) + L % w = L := Nat.div_add_mod L w
  have hSubDiv := sub_one_div_eq hw hL
  have hGetBit : ∀ pos, (bs ++ [false]).getD pos false =
      if pos < L then (mem (ptr + pos / w)).testBit (pos % w) else false := fun pos => by
    by_cases hlt : pos < L
    · have h1 : bs.getD pos false = (mem (ptr + pos / w)).testBit (pos % w) :=
        getD_unpackWords hw mem ptr L pos hlt
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : pos < bs.length),
        ← List.getD_eq_getElem?_getD]
      simpa [hlt] using h1
    · simp only [hlt, ↓reduceIte]
      by_cases heq : pos = L
      · rw [heq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : bs.length ≤ L)]
        simp [hBsLen]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hBsLen]; omega)]
        rfl
  have hPackWord : ∀ k < nw,
      ws.getD k 0 =
        if L % w ≠ 0 ∧ k = nw - 1 then
          mem (ptr + k) &&& ((1 <<< (L % w)) - 1)
        else mem (ptr + k) := by
    intro k hk
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < w
    · have hDiv : (w * k + j) / w = k := by
        rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hj, Nat.add_zero]
      have hMod : (w * k + j) % w = j := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      have hWsJ : (ws.getD k 0).testBit j = (bs ++ [false]).getD (w * k + j) false := by
        have hLhs := testBit_packBits_getD hw (bs ++ [false]) (w * k + j)
        rw [hDiv, hMod] at hLhs
        exact hLhs
      rw [hWsJ, hGetBit (w * k + j), hDiv, hMod]
      by_cases hLast : L % w ≠ 0 ∧ k = nw - 1
      · rcases hLast with ⟨hModNe, rfl⟩
        simp only [hModNe, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        have hNwEq : nw - 1 = L / w := by simp [hModNe] at hSubDiv; omega
        rw [hNwEq, Nat.testBit_and]
        have hMask : ((1 <<< (L % w)) - 1).testBit j = decide (j < L % w) := by
          rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
        rw [hMask]
        by_cases hjr : j < L % w
        · simp [show w * (L / w) + j < L by omega, hjr]
        · simp [show ¬ w * (L / w) + j < L by omega, hjr]
      · simp only [hLast, ↓reduceIte]
        have hLtL : w * k + j < L := by
          by_cases hMod0 : L % w = 0
          · have hq : 1 ≤ L / w := by
              rcases Nat.eq_zero_or_pos (L / w) with h0 | hPos
              · rw [h0, Nat.mul_zero, hMod0] at hDM; omega
              · exact hPos
            have hNwEq : nw = L / w := by simp [hMod0] at hSubDiv; omega
            have hkLe : k + 1 ≤ L / w := by omega
            have hMul : w * (k + 1) ≤ w * (L / w) := Nat.mul_le_mul_left w hkLe
            rw [Nat.mul_add, Nat.mul_one] at hMul
            omega
          · have hNwEq : nw - 1 = L / w := by simp [hMod0] at hSubDiv; omega
            have hkLe : k + 1 ≤ L / w := by omega
            have hMul : w * (k + 1) ≤ w * (L / w) := Nat.mul_le_mul_left w hkLe
            rw [Nat.mul_add, Nat.mul_one] at hMul
            omega
        simp [hLtL]
    · have hjGe : w ≤ j := Nat.le_of_not_lt hj
      have hL0 : (ws.getD k 0).testBit j = false :=
        Nat.testBit_lt_two_pow ((packBits_getD_lt_two_pow hw (bs ++ [false]) k).trans_le
          (Nat.pow_le_pow_right (by decide) hjGe))
      have hM0 : (mem (ptr + k)).testBit j = false :=
        Nat.testBit_lt_two_pow ((hMemFits (ptr + k)).trans_le
          (Nat.pow_le_pow_right (by decide) hjGe))
      rw [hL0]
      split_ifs
      · rw [Nat.testBit_and, hM0, Bool.false_and]
      · rw [hM0]
  have hPackLast : L % w = 0 → ws.getD nw 0 = 0 := fun hMod0 => by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit]
    by_cases hj : j < w
    · have hDiv : (w * nw + j) / w = nw := by
        rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hj, Nat.add_zero]
      have hMod : (w * nw + j) % w = j := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      have hWsJ : (ws.getD nw 0).testBit j = (bs ++ [false]).getD (w * nw + j) false := by
        have hLhs := testBit_packBits_getD hw (bs ++ [false]) (w * nw + j)
        rw [hDiv, hMod] at hLhs
        exact hLhs
      rw [hWsJ, hGetBit]
      have hq : 1 ≤ L / w := by
        rcases Nat.eq_zero_or_pos (L / w) with h0 | hPos
        · rw [h0, Nat.mul_zero, hMod0] at hDM; omega
        · exact hPos
      have hNwEq : nw = L / w := by simp [hMod0] at hSubDiv; omega
      have hMul : w * nw = L := by rw [hNwEq]; omega
      simp [show ¬ w * nw + j < L by omega]
    · exact Nat.testBit_lt_two_pow ((packBits_getD_lt_two_pow hw (bs ++ [false]) nw).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj)))
  funext a
  change mem₂ a = if outR ≤ a ∧ a < outR + ws.length then ws.getD (a - outR) 0 else mem a
  dsimp only [mem₂]
  by_cases hMod0 : L % w = 0
  · simp only [hMod0, ↓reduceIte] at hWsLen ⊢
    by_cases ha : a = outR + nw
    · subst ha
      have hIn2 : outR ≤ outR + nw ∧ outR + nw < outR + ws.length := by omega
      simp only [Function.update_self, hIn2, Nat.add_sub_cancel_left]
      exact (hPackLast hMod0).symm
    · rw [Function.update_of_ne ha]
      dsimp only [mem₁]
      by_cases hIn : outR ≤ a ∧ a < outR + nw
      · have hIn2 : outR ≤ a ∧ a < outR + ws.length := by omega
        simp only [hIn, hIn2]
        have hPW := hPackWord (a - outR) (by omega)
        simp only [hMod0, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hPW
        exact hPW.symm
      · have hOut2 : ¬ (outR ≤ a ∧ a < outR + ws.length) := by omega
        simp only [hIn, hOut2, ↓reduceIte]
  · simp only [hMod0, ↓reduceIte] at hWsLen ⊢
    by_cases ha : a = outR + nw - 1
    · subst ha
      have hIn1 : outR ≤ outR + nw - 1 ∧ outR + nw - 1 < outR + nw := by omega
      have hIn2 : outR ≤ outR + nw - 1 ∧ outR + nw - 1 < outR + ws.length := by omega
      simp only [Function.update_self, hIn2]
      dsimp only [mem₁]
      simp only [hIn1]
      have hSub : outR + nw - 1 - outR = nw - 1 := by omega
      rw [hSub]
      have hPW := hPackWord (nw - 1) (by omega)
      simp only [hMod0, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hPW
      exact hPW.symm
    · rw [Function.update_of_ne ha]
      dsimp only [mem₁]
      by_cases hIn : outR ≤ a ∧ a < outR + nw
      · have hIn2 : outR ≤ a ∧ a < outR + ws.length := by omega
        simp only [hIn, hIn2]
        have hPW := hPackWord (a - outR) (by omega)
        have hNeLast : a - outR ≠ nw - 1 := by omega
        simp only [hNeLast, and_false, ↓reduceIte] at hPW
        exact hPW.symm
      · have hOut2 : ¬ (outR ≤ a ∧ a < outR + ws.length) := by omega
        simp only [hIn, hOut2, ↓reduceIte]

/-- Bit 0 of `mem[ptr]` equals `0` iff the first bit of `unpackWords w mem ptr L` is `false`. -/
theorem mem_and_one_eq_of_unpackWords_cons {w L : ℕ} (hw : 0 < w) {mem : ℕ → ℕ} {ptr : ℕ}
    {b : Bool} {tl : List Bool}
    (hU : unpackWords w mem ptr L = b :: tl) :
    (mem ptr &&& 1) = if b then 1 else 0 := by
  have hLen : L = (b :: tl).length := by
    rw [← hU]; exact (unpackWords_length hw mem ptr L).symm
  have hPos : 0 < L := by simp [hLen]
  have h0 := getD_unpackWords hw mem ptr L 0 hPos
  rw [hU] at h0
  simp only [List.getD_cons_zero, Nat.zero_div, Nat.add_zero, Nat.zero_mod] at h0
  have hBit0 : (mem ptr &&& 1) = if (mem ptr).testBit 0 then 1 else 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    cases i with
    | zero => cases htb : (mem ptr).testBit 0 <;> simp
    | succ i' =>
        have h1 : (1 : ℕ).testBit (i' + 1) = false := by
          exact Nat.testBit_lt_two_pow (by have : 2 ≤ 2 ^ (i' + 1) := Nat.le_self_pow (by omega) 2; omega)
        rw [h1, Bool.and_false]
        split_ifs
        · exact h1.symm
        · simp
  rw [hBit0, ← h0]

/-- Bit 1 of `mem[ptr]` equals `2` iff the second bit of `unpackWords w mem ptr L` is `true`
(assuming `2 ≤ w`). -/
theorem mem_and_two_eq_of_unpackWords_cons2 {w L : ℕ} (hw : 2 ≤ w) {mem : ℕ → ℕ} {ptr : ℕ}
    {b0 b1 : Bool} {tl : List Bool}
    (hU : unpackWords w mem ptr L = b0 :: b1 :: tl) :
    (mem ptr &&& 2) = if b1 then 2 else 0 := by
  have hw0 : 0 < w := by omega
  have hLen : L = (b0 :: b1 :: tl).length := by
    rw [← hU]; exact (unpackWords_length hw0 mem ptr L).symm
  have hPos : 1 < L := by simp [hLen]
  have h1 := getD_unpackWords hw0 mem ptr L 1 hPos
  rw [hU] at h1
  simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.div_eq_of_lt (by omega : 1 < w),
    Nat.add_zero, Nat.mod_eq_of_lt (by omega : 1 < w)] at h1
  have hBit1 : (mem ptr &&& 2) = if (mem ptr).testBit 1 then 2 else 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    match i with
    | 0 => split_ifs <;> simp
    | 1 => cases htb : (mem ptr).testBit 1 <;> simp
    | i' + 2 =>
        have h2 : (2 : ℕ).testBit (i' + 2) = false := by
          exact Nat.testBit_lt_two_pow (by
            have : 4 ≤ 2 ^ (i' + 2) := by
              calc (4 : ℕ) = 2 ^ 2 := by decide
                _ ≤ 2 ^ (i' + 2) := Nat.pow_le_pow_right (by decide) (by omega)
            omega)
        rw [h2, Bool.and_false]
        split_ifs
        · exact h2.symm
        · simp
  rw [hBit1, ← h1]

/-- For `q = .inr (.inr P)` (`SessGA.corr P`) and any answer `ans`, bit 3 of word 0 of
`packBits w (BitCodec.encode ⟨q, ans⟩)` equals `8` iff `ans.isSome = true` (`4 ≤ w`). -/
theorem sess_corr_resp_and_eight_eq {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw : 4 ≤ w)
    (P : CryptoGames.Party) (ans : (MPrimGA ℓ Pt + SessGA ℓ).Range (.inr (.inr P))) :
    let bits := BitCodec.encode (⟨.inr (.inr P), ans⟩ :
      Σ q : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q)
    ((packBits w bits).getD 0 0 &&& 8) = if ans.isSome then 8 else 0 := by
  intro bits
  have hBits : ∃ bP : Bool, bits = true :: true :: bP ::
      BitCodec.encode (α := Option (CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes)) ans := by
    cases P with
    | A => exact ⟨false, rfl⟩
    | B => exact ⟨true, rfl⟩
  obtain ⟨bP, hEq⟩ := hBits
  have hBit3 : ((packBits w bits).getD 0 0).testBit 3 = ans.isSome := by
    have hT := testBit_packBits_getD (by omega : 0 < w) bits 3
    rw [Nat.div_eq_of_lt (by omega : 3 < w), Nat.mod_eq_of_lt (by omega : 3 < w)] at hT
    rw [hT, hEq]
    cases ans with
    | none => rfl
    | some st => rfl
  have hAnd8 : ((packBits w bits).getD 0 0 &&& 8) =
      if ((packBits w bits).getD 0 0).testBit 3 then 8 else 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    match i with
    | 0 => split_ifs <;> simp
    | 1 =>
        have h81 : Nat.testBit 8 1 = false := by decide
        rw [h81, Bool.and_false]; split_ifs <;> simp [h81]
    | 2 =>
        have h82 : Nat.testBit 8 2 = false := by decide
        rw [h82, Bool.and_false]; split_ifs <;> simp [h82]
    | 3 => cases htb : ((packBits w bits).getD 0 0).testBit 3 <;> simp
    | i' + 4 =>
        have h8 : (8 : ℕ).testBit (i' + 4) = false := by
          exact Nat.testBit_lt_two_pow (by
            have : 16 ≤ 2 ^ (i' + 4) := by
              calc (16 : ℕ) = 2 ^ 4 := by decide
                _ ≤ 2 ^ (i' + 4) := Nat.pow_le_pow_right (by decide) (by omega)
            omega)
        rw [h8, Bool.and_false]
        split_ifs
        · exact h8.symm
        · simp
  rw [hAnd8, hBit3]

/-- For any non-`corr` `SessGA ℓ` query `sq = .inl sqL`, `smDefaultResp (.inl sqL) = none`
encodes in `BitCodec` as `BitCodec.encode (.inr (.inl sqL)) ++ [false]`. -/
theorem encode_mprimSess_nonCorr_none {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (sqL : _root_.Sum (_root_.Sum (_root_.Sum
      (CryptoGames.Party × CryptoGames.CBC.Plain ℓ × Option (BitVec 512))
      (CryptoGames.Party × CryptoGames.CBC.Plain ℓ × CryptoGames.CBC.Plain ℓ × Option (BitVec 512)))
      (CryptoGames.Party × CryptoVerification.E2E.Bytes))
      (CryptoGames.Party × CryptoVerification.E2E.Bytes)) :
    BitCodec.encode
        (⟨.inr (.inl sqL),
          Computational.Proofs.Hndl.CompCli.Defs.smDefaultResp
            (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes) (.inl sqL)⟩ :
          Σ q : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q) =
      BitCodec.encode (.inr (.inl sqL) : (MPrimGA ℓ Pt + SessGA ℓ).Domain) ++ [false] := by
  rcases sqL with ((_ | _) | _) | _ <;> rfl

/-- `smDefaultResp (.inl sqL)` satisfies `ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansW` whenever
`1 ≤ nAns`. -/
theorem shortAnsAt_mprimSess_nonCorr_none {Pt : Type} [BitCodec Pt] {ℓ nAns : ℕ} (hn : 1 ≤ nAns)
    (sqL : _root_.Sum (_root_.Sum (_root_.Sum
      (CryptoGames.Party × CryptoGames.CBC.Plain ℓ × Option (BitVec 512))
      (CryptoGames.Party × CryptoGames.CBC.Plain ℓ × CryptoGames.CBC.Plain ℓ × Option (BitVec 512)))
      (CryptoGames.Party × CryptoVerification.E2E.Bytes))
      (CryptoGames.Party × CryptoVerification.E2E.Bytes)) :
    ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => nAns))
      (.inr (.inl sqL))
      (Computational.Proofs.Hndl.CompCli.Defs.smDefaultResp
        (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes) (.inl sqL)) := by
  rw [shortAnsAt_sum_inr_iff]
  have hSumSm : (fun _ : (SessGA ℓ).Domain => nAns) =
      ansBudgetSum (ansBudgetSum (ansBudgetSum (ansBudgetSum
        (fun _ => nAns) (fun _ => nAns)) (fun _ => nAns)) (fun _ => nAns)) (fun _ => nAns) := by
    funext x; rcases x with (((_ | _) | _) | _) | _ <;> rfl
  rw [hSumSm]
  rcases sqL with ((_ | _) | _) | _
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff,
      shortAnsAt_sum_inl_iff, shortAnsAt_singleOracleSigma_iff]
    dsimp [Computational.Proofs.Hndl.CompCli.Defs.smDefaultResp]
    rw [encode_option_none_len]; exact hn
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff,
      shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    dsimp [Computational.Proofs.Hndl.CompCli.Defs.smDefaultResp]
    rw [encode_option_none_len]; exact hn
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff,
      shortAnsAt_singleOracleSigma_iff]
    dsimp [Computational.Proofs.Hndl.CompCli.Defs.smDefaultResp]
    rw [encode_option_none_len]; exact hn
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    dsimp [Computational.Proofs.Hndl.CompCli.Defs.smDefaultResp]
    rw [encode_option_none_len]; exact hn

/-- `smDefaultResp (.inl sqL)` satisfies `MPrimSessHonestBoth ℓ` for every non-`corr` `SessGA ℓ`
query! -/
theorem mprimSessHonestBoth_nonCorr_none {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (sqL : _root_.Sum (_root_.Sum (_root_.Sum
      (CryptoGames.Party × CryptoGames.CBC.Plain ℓ × Option (BitVec 512))
      (CryptoGames.Party × CryptoGames.CBC.Plain ℓ × CryptoGames.CBC.Plain ℓ × Option (BitVec 512)))
      (CryptoGames.Party × CryptoVerification.E2E.Bytes))
      (CryptoGames.Party × CryptoVerification.E2E.Bytes)) :
    MPrimSessHonestBoth (Pt := Pt) ℓ (.inr (.inl sqL))
      (Computational.Proofs.Hndl.CompCli.Defs.smDefaultResp
        (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes) (.inl sqL)) := by
  have hEq : Computational.Proofs.Hndl.CompCli.Defs.smDefaultResp
        (St := CryptoGames.LibsignalSession.GhostState CryptoVerification.E2E.Bytes) (.inl sqL) =
      Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker.sessNoneDflt ℓ (.inl sqL) := by
    rcases sqL with ((_ | _) | _) | _ <;> rfl
  rw [hEq]
  exact Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker.sessNoneDflt_honest ℓ (.inl sqL)

end BitPackingAndClassification

/-! ## §3. Program Definitions & Static Bounds (`wrapSessFsGuard`) -/

section ProgramDefs

/-- Fixed stride (70 instructions) of each per-query FS-guard trampoline. -/
@[expose] def fsTrampStride : ℕ := 70

/-- 12-instruction Stage-1 prologue: intercepts `.inl (.inl .revealDhSecrets)` (`mem[0] == 12`,
`mem[1] == 884`) to `revDhPC`, forwarding all other queries (including `SM.corr`!) to PC `12`.
Never touches `s7`. -/
@[expose] def hndlPrefixPrePrologue {r : ℕ} (revDhPC : ℕ) : RAMProgram (r + 8) :=
  [ .const s0 0,
    .load s1 s0,
    .const s2 1,
    .load s3 s2,
    .bin .and s4 s3 s2,
    .branch (.eq s4 s2) 12,
    .const s4 12,
    .branch (.eq s1 s4) 9,
    .jump 12,
    .const s4 884,
    .branch (.eq s3 s4) revDhPC,
    .jump 12 ]

@[simp] theorem hndlPrefixPrePrologue_length {r : ℕ} (revDhPC : ℕ) :
    (hndlPrefixPrePrologue (r := r) revDhPC).length = 12 := rfl

theorem hndlPrefixPrePrologue_querySites {r : ℕ} (revDhPC pc : ℕ) :
    (advQuerySitesAux pc (hndlPrefixPrePrologue (r := r) revDhPC)).length = 0 := rfl

theorem hndlPrefixPrePrologue_haltSites {r : ℕ} (revDhPC pc : ℕ) :
    (advHaltSitesAux pc (hndlPrefixPrePrologue (r := r) revDhPC)).length = 0 := rfl

/-- 13-instruction Stage-2 prologue: resets per-call `s6 := 0` (preserving persistent `s7`!),
intercepts `.inl (.inl .revealDhSecrets)` to `revDhPC`, and forwards all other queries to PC `13`. -/
@[expose] def hndlPrefixPostPrologue {r : ℕ} (revDhPC : ℕ) : RAMProgram (r + 8) :=
  [ .const s6 0,
    .const s0 0,
    .load s1 s0,
    .const s2 1,
    .load s3 s2,
    .bin .and s4 s3 s2,
    .branch (.eq s4 s2) 13,
    .const s4 12,
    .branch (.eq s1 s4) 10,
    .jump 13,
    .const s4 884,
    .branch (.eq s3 s4) revDhPC,
    .jump 13 ]

@[simp] theorem hndlPrefixPostPrologue_length {r : ℕ} (revDhPC : ℕ) :
    (hndlPrefixPostPrologue (r := r) revDhPC).length = 13 := rfl

theorem hndlPrefixPostPrologue_querySites {r : ℕ} (revDhPC pc : ℕ) :
    (advQuerySitesAux pc (hndlPrefixPostPrologue (r := r) revDhPC)).length = 0 := rfl

theorem hndlPrefixPostPrologue_haltSites {r : ℕ} (revDhPC pc : ℕ) :
    (advHaltSitesAux pc (hndlPrefixPostPrologue (r := r) revDhPC)).length = 0 := rfl

/-- Shared 2-instruction Catch-C abort stub (`[]` output, 0 queries, 1 halt site). -/
@[expose] def fsGuardAbortStub {r : ℕ} : RAMProgram (r + 8) :=
  [ .const s0 0,
    .halt s0 s0 ]

@[simp] theorem fsGuardAbortStub_length {r : ℕ} :
    (fsGuardAbortStub (r := r)).length = 2 := rfl

theorem fsGuardAbortStub_querySites {r : ℕ} (pc : ℕ) :
    (advQuerySitesAux pc (fsGuardAbortStub (r := r))).length = 0 := rfl

theorem fsGuardAbortStub_haltSites {r : ℕ} (pc : ℕ) :
    (advHaltSitesAux pc (fsGuardAbortStub (r := r))).length = 1 := rfl

/-- 70-instruction per-query FS-guard trampoline at `base` returning to `retPC`. -/
@[expose] def fsGuardTrampoline {r : ℕ} (w abortPC base retPC : ℕ)
    (ptr len outR outLen : Fin r) : RAMProgram (r + 8) :=
  let p' := emb8 ptr
  let l' := emb8 len
  let o' := emb8 outR
  let ol' := emb8 outLen
  [ -- Dispatch (0..12)
    .load s0 p',
    .const s1 1,
    .bin .and s2 s0 s1,
    .const s3 0,
    .branch (.eq s2 s3) (base + 13),
    .branch (.eq s6 s3) (base + 7),
    .jump abortPC,
    .const s6 1,
    .const s1 2,
    .bin .and s2 s0 s1,
    .branch (.eq s2 s1) (base + 68),
    .branch (.eq s7 s3) (base + 13),
    .jump (base + 24),
    -- Oracle query + corr bit-3 check (13..23)
    .query p' l' o' ol',
    .const s1 2,
    .branch (.eq s2 s1) (base + 17),
    .jump retPC,
    .load s0 s5,
    .const s1 8,
    .bin .and s2 s0 s1,
    .branch (.eq s2 s1) (base + 22),
    .jump retPC,
    .const s7 1,
    .jump retPC,
    -- None-synthesizer setup (24..29)
    .const s1 1,
    .bin .sub s2 l' s1,
    .const s4 w,
    .bin .div s2 s2 s4,
    .bin .add s2 s2 s1,
    .branch (.lt p' o') (base + 40),
    -- Forward copy (30..39): outR ≤ ptr
    .copy s4 p',
    .copy s5 o',
    .branch (.lt s3 s2) (base + 34),
    .jump (base + 52),
    .load s0 s4,
    .store s5 s0,
    .bin .add s4 s4 s1,
    .bin .add s5 s5 s1,
    .bin .add s3 s3 s1,
    .jump (base + 32),
    -- Backward copy (40..51): ptr < outR
    .copy s3 s2,
    .bin .add s4 p' s2,
    .bin .add s5 o' s2,
    .const s0 0,
    .branch (.lt s0 s3) (base + 46),
    .jump (base + 52),
    .bin .sub s4 s4 s1,
    .bin .sub s5 s5 s1,
    .load s0 s4,
    .store s5 s0,
    .bin .sub s3 s3 s1,
    .jump (base + 43),
    -- Tail-bit fixup & ol' := L + 1 (52..67)
    .const s4 w,
    .bin .mod s3 l' s4,
    .const s0 0,
    .branch (.eq s3 s0) (base + 64),
    .bin .shiftLeft s4 s1 s3,
    .bin .sub s4 s4 s1,
    .bin .add s5 o' s2,
    .bin .sub s5 s5 s1,
    .load s0 s5,
    .bin .and s0 s0 s4,
    .store s5 s0,
    .jump (base + 66),
    .bin .add s5 o' s2,
    .store s5 s0,
    .bin .add ol' l' s1,
    .jump retPC,
    -- SessGA.corr pre-query `outR` snapshot into `s5` (68..69; safe even if `outR = outLen`)
    .copy s5 o',
    .jump (base + 13) ]

@[simp] theorem fsGuardTrampoline_length {r : ℕ} (w abortPC base retPC : ℕ)
    (ptr len outR outLen : Fin r) :
    (fsGuardTrampoline w abortPC base retPC ptr len outR outLen).length = fsTrampStride := rfl

theorem fsGuardTrampoline_querySites {r : ℕ} (w abortPC base retPC : ℕ)
    (ptr len outR outLen : Fin r) (pc : ℕ) :
    (advQuerySitesAux pc (fsGuardTrampoline w abortPC base retPC ptr len outR outLen)).length = 1 := rfl

theorem fsGuardTrampoline_haltSites {r : ℕ} (w abortPC base retPC : ℕ)
    (ptr len outR outLen : Fin r) (pc : ℕ) :
    (advHaltSitesAux pc (fsGuardTrampoline w abortPC base retPC ptr len outR outLen)).length = 0 := rfl

/-- Count of `.query` instructions in a `RAMProgram r`. -/
@[expose] def qCountAux {r : ℕ} : List (RAMInstr r) → ℕ
  | [] => 0
  | .query _ _ _ _ :: rest => qCountAux rest + 1
  | _ :: rest => qCountAux rest

theorem qCountAux_eq_advQuerySitesAux {r : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r)),
      qCountAux xs = (advQuerySitesAux pc xs).length
  | _, [] => rfl
  | pc, i :: rest => by
      have ih := qCountAux_eq_advQuerySitesAux (pc + 1) rest
      cases i <;> simp [qCountAux, advQuerySitesAux, ih]

/-- Body rewriter: shifts jump/branch targets by `shift`, replaces the `qIdx`-th `.query` with
`.jump (trampBase + fsTrampStride * qIdx)`, and lifts all other instructions via `shiftLiftInstr8`. -/
@[expose] def fsGuardBodyAux {r : ℕ} (shift trampBase : ℕ) :
    ℕ → List (RAMInstr r) → RAMProgram (r + 8)
  | _, [] => []
  | qIdx, ins :: rest =>
      match ins with
      | .query _ _ _ _ =>
          .jump (trampBase + fsTrampStride * qIdx) ::
            fsGuardBodyAux shift trampBase (qIdx + 1) rest
      | i =>
          shiftLiftInstr8 shift i ::
            fsGuardBodyAux shift trampBase qIdx rest

@[simp] theorem fsGuardBodyAux_length {r : ℕ} (shift trampBase : ℕ) :
    ∀ (qIdx : ℕ) (xs : List (RAMInstr r)),
      (fsGuardBodyAux shift trampBase qIdx xs).length = xs.length
  | _, [] => rfl
  | qIdx, i :: rest => by cases i <;> simp [fsGuardBodyAux, fsGuardBodyAux_length]

theorem fsGuardBodyAux_querySites {r : ℕ} (shift trampBase : ℕ) :
    ∀ (pc qIdx : ℕ) (xs : List (RAMInstr r)),
      (advQuerySitesAux pc (fsGuardBodyAux shift trampBase qIdx xs)).length = 0
  | _, _, [] => rfl
  | pc, qIdx, i :: rest => by
      cases i <;> simp [fsGuardBodyAux, shiftLiftInstr8, advQuerySitesAux, fsGuardBodyAux_querySites]

theorem fsGuardBodyAux_haltSites {r : ℕ} (shift trampBase : ℕ) :
    ∀ (pc qIdx : ℕ) (xs : List (RAMInstr r)),
      (advHaltSitesAux pc (fsGuardBodyAux shift trampBase qIdx xs)).length =
        (advHaltSitesAux pc xs).length
  | _, _, [] => rfl
  | pc, qIdx, i :: rest => by
      cases i <;> simp [fsGuardBodyAux, shiftLiftInstr8, advHaltSitesAux, fsGuardBodyAux_haltSites]

/-- Emit one 70-instruction `fsGuardTrampoline` per `.query` instruction in `xs`. -/
@[expose] def fsGuardTrampsAux {r : ℕ} (w abortPC trampBase shift : ℕ) :
    ℕ → ℕ → List (RAMInstr r) → RAMProgram (r + 8)
  | _, _, [] => []
  | pc, qIdx, ins :: rest =>
      match ins with
      | .query ptr len outR outLen =>
          fsGuardTrampoline w abortPC (trampBase + fsTrampStride * qIdx) (shift + pc + 1)
            ptr len outR outLen ++
            fsGuardTrampsAux w abortPC trampBase shift (pc + 1) (qIdx + 1) rest
      | _ =>
          fsGuardTrampsAux w abortPC trampBase shift (pc + 1) qIdx rest

theorem fsGuardTrampsAux_length {r : ℕ} (w abortPC trampBase shift : ℕ) :
    ∀ (pc qIdx : ℕ) (xs : List (RAMInstr r)),
      (fsGuardTrampsAux w abortPC trampBase shift pc qIdx xs).length =
        fsTrampStride * qCountAux xs
  | _, _, [] => rfl
  | pc, qIdx, i :: rest => by
      cases i with
      | query ptr len outR outLen =>
          simp only [fsGuardTrampsAux, List.length_append, fsGuardTrampoline_length, qCountAux]
          rw [fsGuardTrampsAux_length w abortPC trampBase shift (pc + 1) (qIdx + 1) rest,
            Nat.mul_add, Nat.mul_one]
          omega
      | _ =>
          simp only [fsGuardTrampsAux, qCountAux]
          exact fsGuardTrampsAux_length w abortPC trampBase shift (pc + 1) qIdx rest

theorem fsGuardTrampsAux_querySites {r : ℕ} (w abortPC trampBase shift : ℕ) :
    ∀ (pc0 pc qIdx : ℕ) (xs : List (RAMInstr r)),
      (advQuerySitesAux pc0 (fsGuardTrampsAux w abortPC trampBase shift pc qIdx xs)).length =
        qCountAux xs
  | _, _, _, [] => rfl
  | pc0, pc, qIdx, i :: rest => by
      cases i with
      | query ptr len outR outLen =>
          simp only [fsGuardTrampsAux, qCountAux]
          rw [advQuerySitesAux_append, fsGuardTrampoline_querySites,
            fsGuardTrampsAux_querySites]
          omega
      | _ =>
          simpa [fsGuardTrampsAux, qCountAux] using
            fsGuardTrampsAux_querySites w abortPC trampBase shift pc0 (pc + 1) qIdx rest

theorem fsGuardTrampsAux_haltSites {r : ℕ} (w abortPC trampBase shift : ℕ) :
    ∀ (pc0 pc qIdx : ℕ) (xs : List (RAMInstr r)),
      (advHaltSitesAux pc0 (fsGuardTrampsAux w abortPC trampBase shift pc qIdx xs)).length = 0
  | _, _, _, [] => rfl
  | pc0, pc, qIdx, i :: rest => by
      cases i with
      | query ptr len outR outLen =>
          simp only [fsGuardTrampsAux]
          rw [advHaltSitesAux_append, fsGuardTrampoline_haltSites,
            fsGuardTrampsAux_haltSites]
      | _ =>
          simpa [fsGuardTrampsAux] using
            fsGuardTrampsAux_haltSites w abortPC trampBase shift pc0 (pc + 1) qIdx rest

/-- Complete wrapped Stage-2 `handlePostP` program:
13-instr prologue + `fsGuardBodyAux` + `shiftLift8 revDhPC postRev` + 2-instr abort stub +
per-query 70-instr `fsGuardTrampsAux`. -/
@[expose] def wrapSessFsGuardProg {r : ℕ} (w : ℕ) (p₀ postRev : RAMProgram r) : RAMProgram (r + 8) :=
  let revDhPC := 13 + p₀.length
  let abortPC := revDhPC + postRev.length
  let trampBase := abortPC + 2
  hndlPrefixPostPrologue revDhPC ++
    fsGuardBodyAux 13 trampBase 0 p₀ ++
    shiftLift8 revDhPC postRev ++
    fsGuardAbortStub ++
    fsGuardTrampsAux w abortPC trampBase 13 0 0 p₀

theorem wrapSessFsGuardProg_length {r : ℕ} (w : ℕ) (p₀ postRev : RAMProgram r) :
    (wrapSessFsGuardProg w p₀ postRev).length =
      15 + p₀.length + postRev.length + fsTrampStride * qCountAux p₀ := by
  unfold wrapSessFsGuardProg
  simp only [List.length_append, hndlPrefixPostPrologue_length, fsGuardBodyAux_length,
    shiftLift8_length, fsGuardAbortStub_length, fsGuardTrampsAux_length]
  omega

/-- Index lookup inside `fsGuardBodyAux`: non-query instructions map to `shiftLiftInstr8 shift`,
query instructions map to `.jump (trampBase + fsTrampStride * qIdx)`. -/
theorem fsGuardBodyAux_getElem? {r : ℕ} (shift trampBase : ℕ) :
    ∀ (qIdx : ℕ) (xs : List (RAMInstr r)) (k : ℕ),
      k < xs.length →
      (fsGuardBodyAux shift trampBase qIdx xs)[k]? =
        match xs[k]? with
        | some (.query _ _ _ _) =>
            some (.jump (trampBase + fsTrampStride * (qIdx + qCountAux (xs.take k))))
        | some ins => some (shiftLiftInstr8 shift ins)
        | none => none
  | _, [], _, hk => by simp at hk
  | qIdx, i :: rest, 0, _ => by
      cases i <;> simp [fsGuardBodyAux, qCountAux]
  | qIdx, i :: rest, k + 1, hk => by
      have hk' : k < rest.length := by simp at hk; omega
      cases i with
      | query ptr len outR outLen =>
          simp only [fsGuardBodyAux, List.getElem?_cons_succ, List.take_succ_cons, qCountAux]
          rw [fsGuardBodyAux_getElem? shift trampBase (qIdx + 1) rest k hk']
          cases h : rest[k]? with
          | none => rfl
          | some ins =>
              cases ins <;> simp [Nat.add_assoc, Nat.add_comm]
      | _ =>
          simp only [fsGuardBodyAux, List.getElem?_cons_succ, List.take_succ_cons, qCountAux]
          exact fsGuardBodyAux_getElem? shift trampBase qIdx rest k hk'

/-- Index lookup inside `fsGuardTrampsAux`: if `xs[k]? = some (.query ptr len outR outLen)`,
the 70-instruction trampoline sits at offset `fsTrampStride * qCountAux (xs.take k)`. -/
theorem fsGuardTrampsAux_getElem? {r : ℕ} (w abortPC trampBase shift : ℕ) :
    ∀ (pc qIdx : ℕ) (xs : List (RAMInstr r)) (k : ℕ)
      {ptr len outR outLen : Fin r} (j : ℕ),
      xs[k]? = some (.query ptr len outR outLen) →
      j < fsTrampStride →
      (fsGuardTrampsAux w abortPC trampBase shift pc qIdx xs)[fsTrampStride * qCountAux (xs.take k) + j]? =
        (fsGuardTrampoline w abortPC
          (trampBase + fsTrampStride * (qIdx + qCountAux (xs.take k)))
          (shift + (pc + k) + 1) ptr len outR outLen)[j]?
  | _, _, [], _, _, _, _, _, _, h, _ => by simp at h
  | pc, qIdx, i :: rest, 0, ptr, len, outR, outLen, j, h, hj => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [fsGuardTrampsAux, List.take_zero, qCountAux, Nat.mul_zero, Nat.zero_add,
        Nat.add_zero]
      rw [List.getElem?_append_left (by simp [hj])]
  | pc, qIdx, i :: rest, k + 1, ptr, len, outR, outLen, j, h, hj => by
      simp only [List.getElem?_cons_succ] at h
      cases i with
      | query ptr0 len0 outR0 outLen0 =>
          simp only [fsGuardTrampsAux, List.take_succ_cons, qCountAux]
          have hOff : fsTrampStride * (qCountAux (rest.take k) + 1) + j =
              fsTrampStride + (fsTrampStride * qCountAux (rest.take k) + j) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          rw [hOff, List.getElem?_append_right (by simp)]
          simp only [fsGuardTrampoline_length, Nat.add_sub_cancel_left]
          have ih := fsGuardTrampsAux_getElem? w abortPC trampBase shift (pc + 1) (qIdx + 1) rest k j h hj
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih
      | _ =>
          simp only [fsGuardTrampsAux, List.take_succ_cons, qCountAux]
          have ih := fsGuardTrampsAux_getElem? w abortPC trampBase shift (pc + 1) qIdx rest k j h hj
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

/-! ### Tight Relocation-Bit Bounds -/

private theorem natToBits_len_le_22 (n off : ℕ) (hoff : off < 2 ^ 22) :
    (natToBits (n + off)).length ≤ (natToBits n).length + 23 := by
  have hLen : ∀ k m, m < 2 ^ k → (natToBits m).length ≤ k := by
    intro k; induction k with
    | zero => intro m hm; have hm0 : m = 0 := by simpa using hm
              subst hm0; simp [natToBits]
    | succ k ih =>
        intro m hm
        cases m with
        | zero => simp [natToBits]
        | succ m' =>
            simp only [natToBits, List.length_cons]
            exact Nat.succ_le_succ (ih _ (by rw [Nat.pow_succ] at hm; omega))
  have hPow : ∀ m, m < 2 ^ (natToBits m).length := by
    intro m; induction m using Nat.strong_induction_on with
    | h m ih =>
        cases m with
        | zero => simp [natToBits]
        | succ m' =>
            simp only [natToBits, List.length_cons, Nat.pow_succ]
            have := ih _ (Nat.div_lt_self (Nat.succ_pos _) (by decide : 1 < 2)); omega
  refine hLen ((natToBits n).length + 23) (n + off) ?_
  have hn := hPow n
  have h1 : 1 ≤ 2 ^ (natToBits n).length := Nat.one_le_pow _ _ (by decide)
  rw [Nat.pow_add, show (2 : ℕ) ^ 23 = 2 * 2 ^ 22 by decide]
  have hMul : 2 ^ 22 ≤ 2 ^ (natToBits n).length * 2 ^ 22 := Nat.le_mul_of_pos_left _ h1
  omega

private theorem shiftLift8_instrSum_le22_fg {r : ℕ} {off : ℕ} (hoff : off < 2 ^ 22)
    (p : RAMProgram r) :
    ((shiftLift8 off p).map ramInstrBits).sum ≤ (p.map ramInstrBits).sum + 46 * p.length := by
  induction p with
  | nil => simp [shiftLift8]
  | cons i rest ih =>
      simp only [shiftLift8, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      have hAdd : ∀ t, natFieldBits (t + off) ≤ natFieldBits t + 46 := fun t => by
        unfold natFieldBits; have := natToBits_len_le_22 t off hoff; omega
      have hi : ramInstrBits (shiftLiftInstr8 off i) ≤ ramInstrBits i + 46 := by
        cases i with
        | jump t => dsimp only [shiftLiftInstr8, ramInstrBits]; have := hAdd t; omega
        | branch c t =>
            cases c <;>
              (dsimp only [shiftLiftInstr8, RamGadgets.liftCond8, ramInstrBits, emb8]
               have := hAdd t; omega)
        | _ => dsimp only [shiftLiftInstr8, ramInstrBits, emb8]; omega
      omega

private theorem list_instrSum_le_of_forall {r : ℕ} (B : ℕ) (p : RAMProgram r)
    (h : ∀ ins ∈ p, ramInstrBits ins ≤ B) :
    (p.map ramInstrBits).sum ≤ B * p.length := by
  induction p with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := h hd (by simp)
      have h2 := ih (fun x hx => h x (by simp [hx]))
      rw [Nat.mul_add, Nat.mul_one]
      omega

theorem hndlPrefixPrePrologue_instrSum_le {r : ℕ} (hr : r ≤ 248) {revDhPC : ℕ}
    (hRev : revDhPC < 2 ^ 22) :
    ((hndlPrefixPrePrologue (r := r) revDhPC).map ramInstrBits).sum ≤ 2400 := by
  have hBnd : ∀ x < 2 ^ 22, natFieldBits x ≤ 46 := fun x hx =>
    (natFieldBits_le_of_lt_pow (k := 22) hx).trans (by decide)
  have hSum := list_instrSum_le_of_forall 200 (hndlPrefixPrePrologue (r := r) revDhPC) (fun ins hins => by
    have hs0 := hBnd (r + 0) (by omega)
    have hs1 := hBnd (r + 1) (by omega)
    have hs2 := hBnd (r + 2) (by omega)
    have hs3 := hBnd (r + 3) (by omega)
    have hs4 := hBnd (r + 4) (by omega)
    have h0 := hBnd 0 (by decide)
    have h1 := hBnd 1 (by decide)
    have h9 := hBnd 9 (by decide)
    have h12 := hBnd 12 (by decide)
    have h884 := hBnd 884 (by decide)
    have hR := hBnd revDhPC hRev
    unfold hndlPrefixPrePrologue at hins
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [ramInstrBits, s0, s1, s2, s3, s4]; omega))
  rw [hndlPrefixPrePrologue_length] at hSum; omega

theorem hndlPrefixPostPrologue_instrSum_le {r : ℕ} (hr : r ≤ 248) {revDhPC : ℕ}
    (hRev : revDhPC < 2 ^ 22) :
    ((hndlPrefixPostPrologue (r := r) revDhPC).map ramInstrBits).sum ≤ 2600 := by
  have hBnd : ∀ x < 2 ^ 22, natFieldBits x ≤ 46 := fun x hx =>
    (natFieldBits_le_of_lt_pow (k := 22) hx).trans (by decide)
  have hSum := list_instrSum_le_of_forall 200 (hndlPrefixPostPrologue (r := r) revDhPC) (fun ins hins => by
    have hs0 := hBnd (r + 0) (by omega)
    have hs1 := hBnd (r + 1) (by omega)
    have hs2 := hBnd (r + 2) (by omega)
    have hs3 := hBnd (r + 3) (by omega)
    have hs4 := hBnd (r + 4) (by omega)
    have hs6 := hBnd (r + 6) (by omega)
    have h0 := hBnd 0 (by decide)
    have h1 := hBnd 1 (by decide)
    have h10 := hBnd 10 (by decide)
    have h12 := hBnd 12 (by decide)
    have h13 := hBnd 13 (by decide)
    have h884 := hBnd 884 (by decide)
    have hR := hBnd revDhPC hRev
    unfold hndlPrefixPostPrologue at hins
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [ramInstrBits, s0, s1, s2, s3, s4, s6]; omega))
  rw [hndlPrefixPostPrologue_length] at hSum; omega

private theorem fsGuardTrampoline_instrSum_le {r : ℕ} (hr : r ≤ 248) {w abortPC base retPC : ℕ}
    (hw : w ≤ 192) (hAb : abortPC < 2 ^ 22) (hBase : base + 70 < 2 ^ 22) (hRet : retPC < 2 ^ 22)
    (ptr len outR outLen : Fin r) :
    ((fsGuardTrampoline w abortPC base retPC ptr len outR outLen).map ramInstrBits).sum ≤
      70 * 120 := by
  have hReg : ∀ x < 256, natFieldBits x ≤ 20 := fun x hx =>
    (natFieldBits_le_of_lt_pow (k := 9) (by omega)).trans (by decide)
  have hPc : ∀ x < 2 ^ 22, natFieldBits x ≤ 46 := fun x hx =>
    (natFieldBits_le_of_lt_pow (k := 22) hx).trans (by decide)
  have hSum := list_instrSum_le_of_forall 120
    (fsGuardTrampoline w abortPC base retPC ptr len outR outLen) (fun ins hins => by
      have hp' := hReg ptr.val (by omega)
      have hl' := hReg len.val (by omega)
      have ho' := hReg outR.val (by omega)
      have hol' := hReg outLen.val (by omega)
      have hs0 := hReg (r + 0) (by omega)
      have hs1 := hReg (r + 1) (by omega)
      have hs2 := hReg (r + 2) (by omega)
      have hs3 := hReg (r + 3) (by omega)
      have hs4 := hReg (r + 4) (by omega)
      have hs5 := hReg (r + 5) (by omega)
      have hs6 := hReg (r + 6) (by omega)
      have hs7 := hReg (r + 7) (by omega)
      have h0 := hReg 0 (by decide)
      have h1 := hReg 1 (by decide)
      have h2 := hReg 2 (by decide)
      have h8 := hReg 8 (by decide)
      have hW := hReg w (by omega)
      have hA := hPc abortPC hAb
      have hR := hPc retPC hRet
      have hT : ∀ d ≤ 69, natFieldBits (base + d) ≤ 46 := fun d hd => hPc (base + d) (by omega)
      unfold fsGuardTrampoline at hins
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [ramInstrBits, emb8, s0, s1, s2, s3, s4, s5, s6, s7]
         try (have := hT 7 (by decide))
         try (have := hT 13 (by decide))
         try (have := hT 17 (by decide))
         try (have := hT 22 (by decide))
         try (have := hT 24 (by decide))
         try (have := hT 32 (by decide))
         try (have := hT 34 (by decide))
         try (have := hT 40 (by decide))
         try (have := hT 43 (by decide))
         try (have := hT 46 (by decide))
         try (have := hT 52 (by decide))
         try (have := hT 64 (by decide))
         try (have := hT 66 (by decide))
         try (have := hT 68 (by decide))
         omega))
  rw [fsGuardTrampoline_length] at hSum
  dsimp only [fsTrampStride] at hSum; exact hSum

private theorem fsGuardBodyAux_instrSum_le {r : ℕ} {shift trampBase : ℕ}
    (hShift : shift < 128) :
    ∀ (qIdx : ℕ) (xs : List (RAMInstr r)),
      trampBase + fsTrampStride * (qIdx + qCountAux xs) < 2 ^ 22 →
      ((fsGuardBodyAux shift trampBase qIdx xs).map ramInstrBits).sum ≤
        (xs.map ramInstrBits).sum + 16 * xs.length + 50 * qCountAux xs
  | _, [], _ => by simp [fsGuardBodyAux, qCountAux]
  | qIdx, ins :: rest, hLt => by
      by_cases hQ : ∃ ptr len outR outLen, ins = .query ptr len outR outLen
      · rcases hQ with ⟨ptr, len, outR, outLen, rfl⟩
        simp only [fsGuardBodyAux, List.map_cons, List.sum_cons, List.length_cons, qCountAux]
        have hTgt : trampBase + fsTrampStride * qIdx < 2 ^ 22 := by
          simp only [qCountAux] at hLt
          dsimp only [fsTrampStride] at hLt ⊢; omega
        have hJ : ramInstrBits (RAMInstr.jump (r := r + 8) (trampBase + fsTrampStride * qIdx)) ≤ 50 := by
          dsimp only [ramInstrBits]
          have := (natFieldBits_le_of_lt_pow (k := 22) hTgt).trans (by decide : 2 * 22 + 2 ≤ 46)
          omega
        have ih := fsGuardBodyAux_instrSum_le (shift := shift) (trampBase := trampBase) hShift
          (qIdx + 1) rest (by
            simp only [qCountAux] at hLt; dsimp only [fsTrampStride] at hLt ⊢; omega)
        omega
      · have hBodyEq : fsGuardBodyAux shift trampBase qIdx (ins :: rest) =
            shiftLiftInstr8 shift ins :: fsGuardBodyAux shift trampBase qIdx rest := by
          cases ins with
          | query ptr len outR outLen => exact absurd ⟨ptr, len, outR, outLen, rfl⟩ hQ
          | _ => rfl
        have hQEq : qCountAux (ins :: rest) = qCountAux rest := by
          cases ins with
          | query ptr len outR outLen => exact absurd ⟨ptr, len, outR, outLen, rfl⟩ hQ
          | _ => rfl
        rw [hBodyEq, hQEq]
        rw [hQEq] at hLt
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hi := RamGadgets.shiftLiftInstr8_bits_le (r := r) hShift ins
        have ih := fsGuardBodyAux_instrSum_le (shift := shift) (trampBase := trampBase) hShift
          qIdx rest hLt
        omega

private theorem fsGuardTrampsAux_instrSum_le {r : ℕ} (hr : r ≤ 248) {w abortPC trampBase shift : ℕ}
    (hw : w ≤ 192) (hAb : abortPC < 2 ^ 22) :
    ∀ (pc qIdx : ℕ) (xs : List (RAMInstr r)),
      shift + pc + xs.length + 1 < 2 ^ 22 →
      trampBase + fsTrampStride * (qIdx + qCountAux xs) < 2 ^ 22 →
      ((fsGuardTrampsAux w abortPC trampBase shift pc qIdx xs).map ramInstrBits).sum ≤
        8400 * qCountAux xs
  | _, _, [], _, _ => by simp [fsGuardTrampsAux, qCountAux]
  | pc, qIdx, ins :: rest, hRet, hTr => by
      cases ins with
      | query ptr len outR outLen =>
          simp only [fsGuardTrampsAux, List.map_append, List.sum_append, qCountAux]
          have hB : trampBase + fsTrampStride * qIdx + 70 < 2 ^ 22 := by
            simp only [qCountAux] at hTr; dsimp only [fsTrampStride] at hTr ⊢; omega
          have h1 := fsGuardTrampoline_instrSum_le (retPC := shift + pc + 1) hr hw hAb hB
            (by simp at hRet; omega) ptr len outR outLen
          have ih := fsGuardTrampsAux_instrSum_le (w := w) (abortPC := abortPC)
            (trampBase := trampBase) (shift := shift) hr hw hAb (pc + 1) (qIdx + 1) rest
            (by simp at hRet; omega)
            (by simp only [qCountAux] at hTr; dsimp only [fsTrampStride] at hTr ⊢; omega)
          omega
      | _ =>
          simp only [fsGuardTrampsAux, qCountAux]
          exact fsGuardTrampsAux_instrSum_le (w := w) (abortPC := abortPC)
            (trampBase := trampBase) (shift := shift) hr hw hAb (pc + 1) qIdx rest
            (by simp at hRet; omega) (by simp only [qCountAux] at hTr; exact hTr)

/-- Tight `relocPhaseBitsTight` bound for `wrapSessFsGuardProg w p₀ postRev`. -/
theorem relocPhaseBitsTight_wrapSessFsGuardProg_le {r : ℕ} (hr : r ≤ 248) {w : ℕ} (hw : w ≤ 192)
    (p₀ postRev : RAMProgram r)
    (hp0Len : p₀.length ≤ 2320000) (hqCap : qCountAux p₀ ≤ 2012)
    (hpRevLen : postRev.length ≤ 2000)
    (hpRevQ : (advQuerySitesAux 0 postRev).length = 0)
    (hpRevH : (advHaltSitesAux 0 postRev).length = 1)
    (hpRevBits : (postRev.map ramInstrBits).sum ≤ 1300000) :
    relocPhaseBitsTight (wrapSessFsGuardProg w p₀ postRev) ≤
      relocPhaseBitsTight p₀ + 16 * p₀.length + 40000 * qCountAux p₀ + 2350000 := by
  let revDhPC := 13 + p₀.length
  let abortPC := revDhPC + postRev.length
  let trampBase := abortPC + 2
  have hRevLt : revDhPC < 2 ^ 22 := by dsimp [revDhPC]; omega
  have hAbLt : abortPC < 2 ^ 22 := by dsimp [abortPC, revDhPC]; omega
  have hTotLt : trampBase + fsTrampStride * (0 + qCountAux p₀) < 2 ^ 22 := by
    dsimp [trampBase, abortPC, revDhPC, fsTrampStride]; omega
  have hRetLt : 13 + 0 + p₀.length + 1 < 2 ^ 22 := by omega
  have hPreB := hndlPrefixPostPrologue_instrSum_le hr hRevLt
  have hBodyB := fsGuardBodyAux_instrSum_le (shift := 13) (trampBase := trampBase) (by decide)
    0 p₀ hTotLt
  have hRevB := shiftLift8_instrSum_le22_fg hRevLt postRev
  have hAbB : ((fsGuardAbortStub (r := r)).map ramInstrBits).sum ≤ 100 := by
    have hs0 : natFieldBits r ≤ 20 :=
      (natFieldBits_le_of_lt_pow (k := 9) (by omega)).trans (by decide)
    have h0 : natFieldBits 0 ≤ 20 := (natFieldBits_le_of_lt_pow (k := 9) (by decide)).trans (by decide)
    simp [fsGuardAbortStub, ramInstrBits, s0]; omega
  have hTrB := fsGuardTrampsAux_instrSum_le hr hw hAbLt 0 0 p₀ hRetLt hTotLt
  have hQ : (advQuerySitesAux 0 (wrapSessFsGuardProg w p₀ postRev)).length =
      (advQuerySitesAux 0 p₀).length := by
    unfold wrapSessFsGuardProg
    rw [advQuerySitesAux_append, advQuerySitesAux_append, advQuerySitesAux_append,
      advQuerySitesAux_append,
      hndlPrefixPostPrologue_querySites,
      advQuerySitesAux_len_shift _ 0 (fsGuardBodyAux _ _ _ _), fsGuardBodyAux_querySites,
      advQuerySitesAux_len_shift _ 0 (shiftLift8 _ _), shiftLift8_querySites_len, hpRevQ,
      advQuerySitesAux_len_shift _ 0 fsGuardAbortStub, fsGuardAbortStub_querySites,
      advQuerySitesAux_len_shift _ 0 (fsGuardTrampsAux _ _ _ _ _ _ _),
      fsGuardTrampsAux_querySites, qCountAux_eq_advQuerySitesAux 0 p₀]
    omega
  have hH : (advHaltSitesAux 0 (wrapSessFsGuardProg w p₀ postRev)).length =
      (advHaltSitesAux 0 p₀).length + 2 := by
    unfold wrapSessFsGuardProg
    rw [advHaltSitesAux_append, advHaltSitesAux_append, advHaltSitesAux_append,
      advHaltSitesAux_append,
      hndlPrefixPostPrologue_haltSites,
      advHaltSitesAux_len_shift _ 0 (fsGuardBodyAux _ _ _ _), fsGuardBodyAux_haltSites,
      advHaltSitesAux_len_shift _ 0 (shiftLift8 _ _), shiftLift8_haltSites_len, hpRevH,
      advHaltSitesAux_len_shift _ 0 fsGuardAbortStub, fsGuardAbortStub_haltSites,
      advHaltSitesAux_len_shift _ 0 (fsGuardTrampsAux _ _ _ _ _ _ _),
      fsGuardTrampsAux_haltSites]
    omega
  have hr8 : natFieldBits (r + 8) ≤ 20 :=
    (natFieldBits_le_of_lt_pow (k := 9) (by omega)).trans (by decide)
  have hLenF : natFieldBits (wrapSessFsGuardProg w p₀ postRev).length ≤ 46 := by
    refine (natFieldBits_le_of_lt_pow (k := 22) ?_).trans (by decide)
    rw [wrapSessFsGuardProg_length]; dsimp [fsTrampStride]; omega
  unfold relocPhaseBitsTight ramProgramBits
  rw [hQ, hH, wrapSessFsGuardProg_length]
  have hMapSum : ((wrapSessFsGuardProg w p₀ postRev).map ramInstrBits).sum =
      ((hndlPrefixPostPrologue (r := r) revDhPC).map ramInstrBits).sum +
      ((fsGuardBodyAux 13 trampBase 0 p₀).map ramInstrBits).sum +
      ((shiftLift8 revDhPC postRev).map ramInstrBits).sum +
      ((fsGuardAbortStub (r := r)).map ramInstrBits).sum +
      ((fsGuardTrampsAux w abortPC trampBase 13 0 0 p₀).map ramInstrBits).sum := by
    unfold wrapSessFsGuardProg
    simp only [List.map_append, List.sum_append, revDhPC, abortPC, trampBase]
  rw [hMapSum]
  rw [wrapSessFsGuardProg_length] at hLenF
  dsimp only [fsTrampStride] at hLenF ⊢
  clear * - hPreB hBodyB hRevB hAbB hTrB hpRevLen hpRevBits hr8 hLenF
  omega

/-- Tight `relocPhaseBitsTight` bound for the 12-instr Stage-1 wrapper
`hndlPrefixPrePrologue ++ shiftLift8 12 p₀ ++ shiftLift8 (12 + p₀.length) preRev`. -/
theorem relocPhaseBitsTight_wrapPre_le {r : ℕ} (hr : r ≤ 248)
    (p₀ preRev : RAMProgram r) (hp0Len : p₀.length ≤ 2320000)
    (hpRevLen : preRev.length ≤ 2000)
    (hpRevQ : (advQuerySitesAux 0 preRev).length = 0)
    (hpRevH : (advHaltSitesAux 0 preRev).length = 1)
    (hpRevBits : (preRev.map ramInstrBits).sum ≤ 1300000) :
    relocPhaseBitsTight (hndlPrefixPrePrologue (12 + p₀.length) ++
        shiftLift8 12 p₀ ++ shiftLift8 (12 + p₀.length) preRev) ≤
      relocPhaseBitsTight p₀ + 16 * p₀.length + 2350000 := by
  have hr8 : natFieldBits (r + 8) ≤ 20 :=
    (natFieldBits_le_of_lt_pow (k := 9) (by omega)).trans (by decide)
  have hOff22 : 12 + p₀.length < 2 ^ 22 := by omega
  have hLenF : natFieldBits (12 + p₀.length + preRev.length) ≤ 46 :=
    (natFieldBits_le_of_lt_pow (k := 22) (by omega)).trans (by decide)
  have hPreB := hndlPrefixPrePrologue_instrSum_le hr hOff22
  have hSum0 := shiftLift8_instrSum_le (off := 12) (by decide) p₀
  have hSumRev := shiftLift8_instrSum_le22_fg hOff22 preRev
  have hQ : (advQuerySitesAux 0 (hndlPrefixPrePrologue (12 + p₀.length) ++
      shiftLift8 12 p₀ ++ shiftLift8 (12 + p₀.length) preRev)).length =
      (advQuerySitesAux 0 p₀).length := by
    rw [advQuerySitesAux_append, advQuerySitesAux_append, hndlPrefixPrePrologue_querySites,
      advQuerySitesAux_len_shift _ 0 (shiftLift8 12 p₀), shiftLift8_querySites_len,
      advQuerySitesAux_len_shift _ 0 (shiftLift8 (12 + p₀.length) preRev),
      shiftLift8_querySites_len, hpRevQ]
    omega
  have hH : (advHaltSitesAux 0 (hndlPrefixPrePrologue (12 + p₀.length) ++
      shiftLift8 12 p₀ ++ shiftLift8 (12 + p₀.length) preRev)).length =
      (advHaltSitesAux 0 p₀).length + 1 := by
    rw [advHaltSitesAux_append, advHaltSitesAux_append, hndlPrefixPrePrologue_haltSites,
      advHaltSitesAux_len_shift _ 0 (shiftLift8 12 p₀), shiftLift8_haltSites_len,
      advHaltSitesAux_len_shift _ 0 (shiftLift8 (12 + p₀.length) preRev),
      shiftLift8_haltSites_len, hpRevH]
    omega
  unfold relocPhaseBitsTight ramProgramBits
  simp only [List.length_append, hndlPrefixPrePrologue_length, shiftLift8_length,
    List.map_append, List.sum_append]
  rw [hQ, hH]
  omega

end ProgramDefs

/-! ## §4. Pure Execution of Trampoline Dispatch, Copy Loops & Tail-Bit Fixup -/

section PureExecTramp

theorem pureExec_const_fg {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {d : Fin r} {v : ℕ}
    (hpc : p[c.pc]? = some (.const d v))
    (hf : Fits w v) (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c { c with pc := c.pc + 1, data := c.data.set d v, time := c.time + 1 } :=
  PureExec.step (c₁ := { c with pc := c.pc + 1, data := c.data.set d v, time := c.time + 1 })
    (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm rfl
    (by simp [ramStepWithin, hpc, ramInstrPreCost, ht, ramStep, hf])
    (PureExec.refl _)

theorem pureExec_copy_fg {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {d s : Fin r}
    (hpc : p[c.pc]? = some (.copy d s))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with pc := c.pc + 1, data := c.data.set d (c.data.regs s), time := c.time + 1 } :=
  PureExec.step (c₁ := { c with pc := c.pc + 1, data := c.data.set d (c.data.regs s), time := c.time + 1 })
    (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm rfl
    (by simp [ramStepWithin, hpc, ramInstrPreCost, ht, ramStep])
    (PureExec.refl _)

theorem pureExec_bin_fg {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {op : RAMBinOp} {d a b : Fin r}
    (hpc : p[c.pc]? = some (.bin op d a b))
    (hf : Fits w (op.eval (c.data.regs a) (c.data.regs b)))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with
        pc := c.pc + 1,
        data := c.data.set d (op.eval (c.data.regs a) (c.data.regs b)),
        time := c.time + 1 } :=
  PureExec.step (c₁ := { c with pc := c.pc + 1, data := c.data.set d (op.eval (c.data.regs a) (c.data.regs b)), time := c.time + 1 })
    (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm rfl
    (by simp [ramStepWithin, hpc, ramInstrPreCost, ht, ramStep, hf])
    (PureExec.refl _)

theorem pureExec_load_fg {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {d a : Fin r}
    (hpc : p[c.pc]? = some (.load d a))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with
        pc := c.pc + 1,
        data := c.data.set d (c.data.mem (c.data.regs a)),
        time := c.time + 1,
        touched := insert (c.data.regs a) c.touched } :=
  PureExec.step (c₁ := { c with pc := c.pc + 1, data := c.data.set d (c.data.mem (c.data.regs a)), time := c.time + 1, touched := insert (c.data.regs a) c.touched })
    (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm rfl
    (by simp [ramStepWithin, hpc, ramInstrPreCost, ht, ramStep])
    (PureExec.refl _)

theorem pureExec_store_fg {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {a s : Fin r}
    (hpc : p[c.pc]? = some (.store a s))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with
        pc := c.pc + 1,
        data := ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩,
        time := c.time + 1,
        touched := insert (c.data.regs a) c.touched } :=
  PureExec.step (c₁ := { c with pc := c.pc + 1, data := ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩, time := c.time + 1, touched := insert (c.data.regs a) c.touched })
    (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm rfl
    (by simp [ramStepWithin, hpc, ramInstrPreCost, ht, ramStep])
    (PureExec.refl _)

theorem pureExec_jump_fg {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {tgt : ℕ}
    (hpc : p[c.pc]? = some (.jump tgt))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c { c with pc := tgt, time := c.time + 1 } :=
  PureExec.step (c₁ := { c with pc := tgt, time := c.time + 1 })
    (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm rfl
    (by simp [ramStepWithin, hpc, ramInstrPreCost, ht, ramStep])
    (PureExec.refl _)

theorem pureExec_branchEq_fg {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {a b : Fin r} {tgt : ℕ}
    (hpc : p[c.pc]? = some (.branch (.eq a b) tgt))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with
        pc := if c.data.regs a = c.data.regs b then tgt else c.pc + 1,
        time := c.time + 1 } :=
  PureExec.step (c₁ := { c with pc := if c.data.regs a = c.data.regs b then tgt else c.pc + 1, time := c.time + 1 })
    (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm rfl
    (by simp [ramStepWithin, hpc, ramInstrPreCost, ht, ramStep])
    (PureExec.refl _)

theorem pureExec_branchLt_fg {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c : RAMCfg r} {a b : Fin r} {tgt : ℕ}
    (hpc : p[c.pc]? = some (.branch (.lt a b) tgt))
    (ht : c.time + 1 ≤ T) (hs : c.touched.card ≤ S) (hm : memOK c.touched) :
    PureExec w T S memOK p 1 c
      { c with
        pc := if c.data.regs a < c.data.regs b then tgt else c.pc + 1,
        time := c.time + 1 } :=
  PureExec.step (c₁ := { c with pc := if c.data.regs a < c.data.regs b then tgt else c.pc + 1, time := c.time + 1 })
    (fun _ _ _ _ h => by rw [hpc] at h; cases h) (by omega) hs hm rfl
    (by simp [ramStepWithin, hpc, ramInstrPreCost, ht, ramStep])
    (PureExec.refl _)

theorem pureExec_thenConst {r w T S k : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c₀ : RAMCfg r} {pc time queries : ℕ} {data : RAMData r} {touched : Finset ℕ}
    (h : PureExec w T S memOK p k c₀ ⟨pc, data, time, queries, touched⟩) (d : Fin r) (v : ℕ)
    (hpc : p[pc]? = some (.const d v)) (hf : Fits w v) (ht : time + 1 ≤ T)
    (hs : touched.card ≤ S) (hm : memOK touched) :
    PureExec w T S memOK p (k + 1) c₀ ⟨pc + 1, data.set d v, time + 1, queries, touched⟩ :=
  h.trans (pureExec_const_fg hpc hf ht hs hm)

theorem pureExec_thenCopy {r w T S k : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c₀ : RAMCfg r} {pc time queries : ℕ} {data : RAMData r} {touched : Finset ℕ}
    (h : PureExec w T S memOK p k c₀ ⟨pc, data, time, queries, touched⟩) (d s : Fin r)
    (hpc : p[pc]? = some (.copy d s)) (ht : time + 1 ≤ T)
    (hs : touched.card ≤ S) (hm : memOK touched) :
    PureExec w T S memOK p (k + 1) c₀
      ⟨pc + 1, data.set d (data.regs s), time + 1, queries, touched⟩ :=
  h.trans (pureExec_copy_fg hpc ht hs hm)

theorem pureExec_thenCopyV {r w T S k : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c₀ : RAMCfg r} {pc time queries : ℕ} {data : RAMData r} {touched : Finset ℕ}
    (h : PureExec w T S memOK p k c₀ ⟨pc, data, time, queries, touched⟩) (d s : Fin r) (val : ℕ)
    (hpc : p[pc]? = some (.copy d s)) (hval : data.regs s = val) (ht : time + 1 ≤ T)
    (hs : touched.card ≤ S) (hm : memOK touched) :
    PureExec w T S memOK p (k + 1) c₀ ⟨pc + 1, data.set d val, time + 1, queries, touched⟩ :=
  hval ▸ h.trans (pureExec_copy_fg hpc ht hs hm)

theorem pureExec_thenBin {r w T S k : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c₀ : RAMCfg r} {pc time queries : ℕ} {data : RAMData r} {touched : Finset ℕ}
    (h : PureExec w T S memOK p k c₀ ⟨pc, data, time, queries, touched⟩) (op : RAMBinOp) (d a b : Fin r)
    (hpc : p[pc]? = some (.bin op d a b))
    (hf : Fits w (op.eval (data.regs a) (data.regs b))) (ht : time + 1 ≤ T)
    (hs : touched.card ≤ S) (hm : memOK touched) :
    PureExec w T S memOK p (k + 1) c₀
      ⟨pc + 1, data.set d (op.eval (data.regs a) (data.regs b)), time + 1, queries, touched⟩ :=
  h.trans (pureExec_bin_fg hpc hf ht hs hm)

theorem pureExec_thenBinV {r w T S k : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c₀ : RAMCfg r} {pc time queries : ℕ} {data : RAMData r} {touched : Finset ℕ}
    (h : PureExec w T S memOK p k c₀ ⟨pc, data, time, queries, touched⟩)
    (op : RAMBinOp) (d a b : Fin r) (val : ℕ)
    (hpc : p[pc]? = some (.bin op d a b))
    (hval : op.eval (data.regs a) (data.regs b) = val)
    (hf : Fits w val) (ht : time + 1 ≤ T)
    (hs : touched.card ≤ S) (hm : memOK touched) :
    PureExec w T S memOK p (k + 1) c₀ ⟨pc + 1, data.set d val, time + 1, queries, touched⟩ :=
  hval ▸ h.trans (pureExec_bin_fg hpc (hval.symm ▸ hf) ht hs hm)

theorem pureExec_thenLoad {r w T S k : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c₀ : RAMCfg r} {pc time queries : ℕ} {data : RAMData r} {touched : Finset ℕ}
    (h : PureExec w T S memOK p k c₀ ⟨pc, data, time, queries, touched⟩) (d a : Fin r)
    (hpc : p[pc]? = some (.load d a)) (ht : time + 1 ≤ T)
    (hs : touched.card ≤ S) (hm : memOK touched) :
    PureExec w T S memOK p (k + 1) c₀
      ⟨pc + 1, data.set d (data.mem (data.regs a)), time + 1, queries, insert (data.regs a) touched⟩ :=
  h.trans (pureExec_load_fg hpc ht hs hm)

theorem pureExec_thenLoadV {r w T S k : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c₀ : RAMCfg r} {pc time queries : ℕ} {data : RAMData r} {touched : Finset ℕ}
    (h : PureExec w T S memOK p k c₀ ⟨pc, data, time, queries, touched⟩) (d a : Fin r) (addr : ℕ)
    (hpc : p[pc]? = some (.load d a)) (haddr : data.regs a = addr) (ht : time + 1 ≤ T)
    (hs : touched.card ≤ S) (hm : memOK touched) :
    PureExec w T S memOK p (k + 1) c₀
      ⟨pc + 1, data.set d (data.mem addr), time + 1, queries, insert addr touched⟩ :=
  haddr ▸ h.trans (pureExec_load_fg hpc ht hs hm)

theorem pureExec_thenStore {r w T S k : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c₀ : RAMCfg r} {pc time queries : ℕ} {data : RAMData r} {touched : Finset ℕ}
    (h : PureExec w T S memOK p k c₀ ⟨pc, data, time, queries, touched⟩) (a s : Fin r)
    (hpc : p[pc]? = some (.store a s)) (ht : time + 1 ≤ T)
    (hs : touched.card ≤ S) (hm : memOK touched) :
    PureExec w T S memOK p (k + 1) c₀
      ⟨pc + 1, ⟨data.regs, Function.update data.mem (data.regs a) (data.regs s)⟩, time + 1, queries,
        insert (data.regs a) touched⟩ :=
  h.trans (pureExec_store_fg hpc ht hs hm)

theorem pureExec_thenStoreV {r w T S k : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c₀ : RAMCfg r} {pc time queries : ℕ} {data : RAMData r} {touched : Finset ℕ}
    (h : PureExec w T S memOK p k c₀ ⟨pc, data, time, queries, touched⟩) (a s : Fin r) (addr val : ℕ)
    (hpc : p[pc]? = some (.store a s)) (haddr : data.regs a = addr) (hval : data.regs s = val)
    (ht : time + 1 ≤ T) (hs : touched.card ≤ S) (hm : memOK touched) :
    PureExec w T S memOK p (k + 1) c₀
      ⟨pc + 1, ⟨data.regs, Function.update data.mem addr val⟩, time + 1, queries, insert addr touched⟩ :=
  haddr ▸ hval ▸ h.trans (pureExec_store_fg hpc ht hs hm)

theorem pureExec_thenJump {r w T S k : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c₀ : RAMCfg r} {pc time queries : ℕ} {data : RAMData r} {touched : Finset ℕ}
    (h : PureExec w T S memOK p k c₀ ⟨pc, data, time, queries, touched⟩) (tgt : ℕ)
    (hpc : p[pc]? = some (.jump tgt)) (ht : time + 1 ≤ T)
    (hs : touched.card ≤ S) (hm : memOK touched) :
    PureExec w T S memOK p (k + 1) c₀ ⟨tgt, data, time + 1, queries, touched⟩ :=
  h.trans (pureExec_jump_fg hpc ht hs hm)

theorem pureExec_thenBranchEq {r w T S k : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c₀ : RAMCfg r} {pc time queries : ℕ} {data : RAMData r} {touched : Finset ℕ}
    (h : PureExec w T S memOK p k c₀ ⟨pc, data, time, queries, touched⟩) (a b : Fin r) (tgt : ℕ)
    (hpc : p[pc]? = some (.branch (.eq a b) tgt)) (ht : time + 1 ≤ T)
    (hs : touched.card ≤ S) (hm : memOK touched) :
    PureExec w T S memOK p (k + 1) c₀
      ⟨if data.regs a = data.regs b then tgt else pc + 1, data, time + 1, queries, touched⟩ :=
  h.trans (pureExec_branchEq_fg hpc ht hs hm)

theorem pureExec_thenBranchEqV {r w T S k : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c₀ : RAMCfg r} {pc time queries : ℕ} {data : RAMData r} {touched : Finset ℕ}
    (h : PureExec w T S memOK p k c₀ ⟨pc, data, time, queries, touched⟩) (a b : Fin r) (tgt pc' : ℕ)
    (hpc : p[pc]? = some (.branch (.eq a b) tgt))
    (hpc' : (if data.regs a = data.regs b then tgt else pc + 1) = pc')
    (ht : time + 1 ≤ T) (hs : touched.card ≤ S) (hm : memOK touched) :
    PureExec w T S memOK p (k + 1) c₀ ⟨pc', data, time + 1, queries, touched⟩ :=
  hpc' ▸ h.trans (pureExec_branchEq_fg hpc ht hs hm)

theorem pureExec_thenBranchLt {r w T S k : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c₀ : RAMCfg r} {pc time queries : ℕ} {data : RAMData r} {touched : Finset ℕ}
    (h : PureExec w T S memOK p k c₀ ⟨pc, data, time, queries, touched⟩) (a b : Fin r) (tgt : ℕ)
    (hpc : p[pc]? = some (.branch (.lt a b) tgt)) (ht : time + 1 ≤ T)
    (hs : touched.card ≤ S) (hm : memOK touched) :
    PureExec w T S memOK p (k + 1) c₀
      ⟨if data.regs a < data.regs b then tgt else pc + 1, data, time + 1, queries, touched⟩ :=
  h.trans (pureExec_branchLt_fg hpc ht hs hm)

theorem pureExec_thenBranchLtV {r w T S k : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c₀ : RAMCfg r} {pc time queries : ℕ} {data : RAMData r} {touched : Finset ℕ}
    (h : PureExec w T S memOK p k c₀ ⟨pc, data, time, queries, touched⟩) (a b : Fin r) (tgt pc' : ℕ)
    (hpc : p[pc]? = some (.branch (.lt a b) tgt))
    (hpc' : (if data.regs a < data.regs b then tgt else pc + 1) = pc')
    (ht : time + 1 ≤ T) (hs : touched.card ≤ S) (hm : memOK touched) :
    PureExec w T S memOK p (k + 1) c₀ ⟨pc', data, time + 1, queries, touched⟩ :=
  hpc' ▸ h.trans (pureExec_branchLt_fg hpc ht hs hm)

private abbrev peTarget {r w T S k : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {c₀ c₁ : RAMCfg r} (_ : PureExec w T S memOK p k c₀ c₁) : RAMCfg r := c₁

/-- Forward copy loop (`+32..+39`) executing `rem = nw - i` iterations when `outR ≤ ptr`. -/
private theorem fsGuard_fwdLoop_exec {r w abortPC base retPC T S : ℕ}
    {ptr len outR outLen : Fin r} {p : RAMProgram (r + 8)}
    {memOK : Finset ℕ → Prop}
    (hTramp : ∀ j < fsTrampStride, p[base + j]? =
      (fsGuardTrampoline w abortPC base retPC ptr len outR outLen)[j]?)
    (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (nw ptrV outV : ℕ) (hLe : outV ≤ ptrV)
    (hFitPtr : Fits w (ptrV + nw)) (hFitOut : Fits w (outV + nw))
    (hFitNw : Fits w nw) (mem₀ : ℕ → ℕ) (tchCap : Finset ℕ)
    (hTchS : tchCap.card ≤ S) (hTchOK : memOK tchCap)
    (hTchPtr : Finset.Ico ptrV (ptrV + nw) ⊆ tchCap)
    (hTchOut : Finset.Ico outV (outV + nw) ⊆ tchCap) :
    ∀ (rem i : ℕ) (c : RAMCfg (r + 8)),
      i + rem = nw →
      c.pc = base + 32 →
      c.data.regs s1 = 1 →
      c.data.regs s2 = nw →
      c.data.regs s3 = i →
      c.data.regs s4 = ptrV + i →
      c.data.regs s5 = outV + i →
      c.data.mem = (fun a => if outV ≤ a ∧ a < outV + i then mem₀ (ptrV + (a - outV)) else mem₀ a) →
      c.touched ⊆ tchCap →
      c.time + 7 * rem + 2 ≤ T →
      ∃ c' : RAMCfg (r + 8),
        PureExec w T S memOK p (7 * rem + 2) c c' ∧
        c'.pc = base + 52 ∧
        c'.time = c.time + 7 * rem + 2 ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ tchCap ∧
        (∀ x : Fin r, c'.data.regs (emb8 x) = c.data.regs (emb8 x)) ∧
        c'.data.regs s1 = 1 ∧ c'.data.regs s2 = nw ∧
        c'.data.regs s6 = c.data.regs s6 ∧ c'.data.regs s7 = c.data.regs s7 ∧
        c'.data.mem = (fun a => if outV ≤ a ∧ a < outV + nw then mem₀ (ptrV + (a - outV)) else mem₀ a)
  | 0, i, c, hSum, hpc, hs1, hs2, hs3, hs4, hs5, hMem, hTch, hTime => by
      have hiEq : i = nw := by omega
      subst hiEq
      have hS1 : c.touched.card ≤ S := (Finset.card_le_card hTch).trans hTchS
      have hM1 : memOK c.touched := hMemSub _ _ hTch hTchOK
      have e1 := pureExec_thenBranchLtV
        (PureExec.refl (w := w) (T := T) (S := S) (memOK := memOK) (p := p) c)
        s3 s2 (base + 34) (base + 33)
        (by rw [hpc]; exact hTramp 32 (by decide))
        (by simp only [hs3, hs2, lt_irrefl, ↓reduceIte, hpc])
        (by omega) hS1 hM1
      have e2 := pureExec_thenJump e1 (base + 52)
        (hTramp 33 (by decide)) (by omega) hS1 hM1
      refine ⟨_, e2, rfl, by dsimp, rfl, hTch, fun _ => rfl, hs1, hs2, rfl, rfl, hMem⟩
  | rem + 1, i, c, hSum, hpc, hs1, hs2, hs3, hs4, hs5, hMem, hTch, hTime => by
      dsimp only [s1] at hs1; dsimp only [s2] at hs2; dsimp only [s3] at hs3
      dsimp only [s4] at hs4; dsimp only [s5] at hs5
      have hS0 : c.touched.card ≤ S := (Finset.card_le_card hTch).trans hTchS
      have hM0 : memOK c.touched := hMemSub _ _ hTch hTchOK
      have e1 := pureExec_thenBranchLtV
        (PureExec.refl (w := w) (T := T) (S := S) (memOK := memOK) (p := p) c)
        s3 s2 (base + 34) (base + 34)
        (by rw [hpc]; exact hTramp 32 (by decide))
        (by simp only [s3, s2, hs3, hs2, show i < nw by omega, ↓reduceIte])
        (by omega) hS0 hM0
      have e2 := pureExec_thenLoadV e1 s0 s4 (ptrV + i)
        (hTramp 34 (by decide)) hs4 (by omega) hS0 hM0
      have hTch1 : insert (ptrV + i) c.touched ⊆ tchCap :=
        Finset.insert_subset (hTchPtr (Finset.mem_Ico.2 ⟨by omega, by omega⟩)) hTch
      have hS1 : (insert (ptrV + i) c.touched).card ≤ S := (Finset.card_le_card hTch1).trans hTchS
      have hM1 : memOK (insert (ptrV + i) c.touched) := hMemSub _ _ hTch1 hTchOK
      have e3 := pureExec_thenStoreV e2 s5 s0 (outV + i) (c.data.mem (ptrV + i))
        (by rw [show base + 34 + 1 = base + 35 by omega]; exact hTramp 35 (by decide))
        (by simp [RAMData.set, s0, s5, hs5, Function.update, Fin.ext_iff])
        (by simp [RAMData.set, Function.update])
        (by omega) hS1 hM1
      have hTch2 : insert (outV + i) (insert (ptrV + i) c.touched) ⊆ tchCap :=
        Finset.insert_subset (hTchOut (Finset.mem_Ico.2 ⟨by omega, by omega⟩)) hTch1
      have hS2 : (insert (outV + i) (insert (ptrV + i) c.touched)).card ≤ S :=
        (Finset.card_le_card hTch2).trans hTchS
      have hM2 : memOK (insert (outV + i) (insert (ptrV + i) c.touched)) := hMemSub _ _ hTch2 hTchOK
      have e4 := pureExec_thenBinV e3 .add s4 s4 s1 (ptrV + (i + 1))
        (by rw [show base + 34 + 1 + 1 = base + 36 by omega]; exact hTramp 36 (by decide))
        (by simp [RAMData.set, RAMBinOp.eval, s0, s1, s4, hs4, hs1, Function.update, Fin.ext_iff]; omega)
        (lt_of_le_of_lt (by omega : ptrV + (i + 1) ≤ ptrV + nw) hFitPtr)
        (by omega) hS2 hM2
      have e5 := pureExec_thenBinV e4 .add s5 s5 s1 (outV + (i + 1))
        (by rw [show base + 34 + 1 + 1 + 1 = base + 37 by omega]; exact hTramp 37 (by decide))
        (by simp [RAMData.set, RAMBinOp.eval, s0, s1, s4, s5, hs5, hs1, Function.update, Fin.ext_iff]; omega)
        (lt_of_le_of_lt (by omega : outV + (i + 1) ≤ outV + nw) hFitOut)
        (by omega) hS2 hM2
      have e6 := pureExec_thenBinV e5 .add s3 s3 s1 (i + 1)
        (by rw [show base + 34 + 1 + 1 + 1 + 1 = base + 38 by omega]; exact hTramp 38 (by decide))
        (by simp [RAMData.set, RAMBinOp.eval, s0, s1, s3, s4, s5, hs3, hs1, Function.update, Fin.ext_iff])
        (lt_of_le_of_lt (by omega : i + 1 ≤ nw) hFitNw)
        (by omega) hS2 hM2
      have hStep := pureExec_thenJump e6 (base + 32)
        (by rw [show base + 34 + 1 + 1 + 1 + 1 + 1 = base + 39 by omega]; exact hTramp 39 (by decide))
        (by omega) hS2 hM2
      have hMemNext : Function.update c.data.mem (outV + i) (c.data.mem (ptrV + i)) =
          (fun a => if outV ≤ a ∧ a < outV + (i + 1) then mem₀ (ptrV + (a - outV)) else mem₀ a) := by
        funext a
        by_cases ha : a = outV + i
        · subst ha
          rw [Function.update_self, hMem]
          have hNotLt : ¬ (outV ≤ ptrV + i ∧ ptrV + i < outV + i) := by omega
          simp only [hNotLt, ↓reduceIte, show outV ≤ outV + i ∧ outV + i < outV + (i + 1) by omega,
            and_self, Nat.add_sub_cancel_left]
        · rw [Function.update_of_ne ha, hMem]
          by_cases hIn : outV ≤ a ∧ a < outV + i
          · simp only [hIn, show outV ≤ a ∧ a < outV + (i + 1) by omega]
          · simp only [hIn, show ¬ (outV ≤ a ∧ a < outV + (i + 1)) by omega]
      obtain ⟨c', hRest, hpc', ht', hq', hTch', hEmb', hs1', hs2', hs6', hs7', hMem'⟩ :=
        fsGuard_fwdLoop_exec (T := T) hTramp hMemSub nw ptrV outV hLe hFitPtr hFitOut hFitNw mem₀ tchCap
          hTchS hTchOK hTchPtr hTchOut rem (i + 1) (peTarget hStep) (by omega) rfl
          (by simp [RAMData.set, s0, s1, s3, s4, s5, hs1, Function.update, Fin.ext_iff])
          (by simp [RAMData.set, s0, s2, s3, s4, s5, hs2, Function.update, Fin.ext_iff])
          (by simp [RAMData.set, s0, s3, s4, s5, Function.update])
          (by simp [RAMData.set, s0, s3, s4, s5, Function.update, Fin.ext_iff])
          (by simp [RAMData.set, s0, s3, s4, s5, Function.update, Fin.ext_iff])
          hMemNext hTch2 (by dsimp [peTarget]; omega)
      refine ⟨c', ?_, hpc', by dsimp [peTarget] at ht'; omega, hq', hTch', fun x => ?_, hs1', hs2', ?_, ?_, hMem'⟩
      · have hEq : 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (7 * rem + 2) = 7 * (rem + 1) + 2 := by omega
        exact hEq ▸ hStep.trans hRest
      · rw [hEmb' x]
        have hLt := x.isLt
        simp [RAMData.set, Function.update, Fin.ext_iff, emb8, s0, s3, s4, s5,
          Nat.ne_of_lt hLt, show x.val ≠ r + 3 by omega, show x.val ≠ r + 4 by omega,
          show x.val ≠ r + 5 by omega]
      · rw [hs6']; simp [RAMData.set, s0, s3, s4, s5, s6, Function.update, Fin.ext_iff]
      · rw [hs7']; simp [RAMData.set, s0, s3, s4, s5, s7, Function.update, Fin.ext_iff]

/-- Backward copy loop (`+43..+51`) executing `i` iterations when `ptrV < outV`. -/
private theorem fsGuard_bwdLoop_exec {r w abortPC base retPC T S : ℕ}
    {ptr len outR outLen : Fin r} {p : RAMProgram (r + 8)}
    {memOK : Finset ℕ → Prop}
    (hTramp : ∀ j < fsTrampStride, p[base + j]? =
      (fsGuardTrampoline w abortPC base retPC ptr len outR outLen)[j]?)
    (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (hw : 0 < w) (nw ptrV outV : ℕ) (hLt : ptrV < outV)
    (hFitPtr : Fits w (ptrV + nw)) (hFitOut : Fits w (outV + nw))
    (hFitNw : Fits w nw) (mem₀ : ℕ → ℕ) (tchCap : Finset ℕ)
    (hTchS : tchCap.card ≤ S) (hTchOK : memOK tchCap)
    (hTchPtr : Finset.Ico ptrV (ptrV + nw) ⊆ tchCap)
    (hTchOut : Finset.Ico outV (outV + nw) ⊆ tchCap) :
    ∀ (i : ℕ) (c : RAMCfg (r + 8)),
      i ≤ nw →
      c.pc = base + 43 →
      c.data.regs s1 = 1 →
      c.data.regs s2 = nw →
      c.data.regs s3 = i →
      c.data.regs s4 = ptrV + i →
      c.data.regs s5 = outV + i →
      c.data.mem = (fun a => if outV + i ≤ a ∧ a < outV + nw then mem₀ (ptrV + (a - outV)) else mem₀ a) →
      c.touched ⊆ tchCap →
      c.time + 8 * i + 3 ≤ T →
      ∃ c' : RAMCfg (r + 8),
        PureExec w T S memOK p (8 * i + 3) c c' ∧
        c'.pc = base + 52 ∧
        c'.time = c.time + 8 * i + 3 ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ tchCap ∧
        (∀ x : Fin r, c'.data.regs (emb8 x) = c.data.regs (emb8 x)) ∧
        c'.data.regs s1 = 1 ∧ c'.data.regs s2 = nw ∧
        c'.data.regs s6 = c.data.regs s6 ∧ c'.data.regs s7 = c.data.regs s7 ∧
        c'.data.mem = (fun a => if outV ≤ a ∧ a < outV + nw then mem₀ (ptrV + (a - outV)) else mem₀ a)
  | 0, c, _, hpc, hs1, hs2, hs3, hs4, hs5, hMem, hTch, hTime => by
      dsimp only [s1] at hs1; dsimp only [s2] at hs2; dsimp only [s3] at hs3
      have hS0 : c.touched.card ≤ S := (Finset.card_le_card hTch).trans hTchS
      have hM0 : memOK c.touched := hMemSub _ _ hTch hTchOK
      have e1 := pureExec_thenConst
        (PureExec.refl (w := w) (T := T) (S := S) (memOK := memOK) (p := p) c)
        s0 0 (by rw [hpc]; exact hTramp 43 (by decide)) (Nat.two_pow_pos w) (by omega) hS0 hM0
      have e2 := pureExec_thenBranchLtV e1 s0 s3 (base + 46) (base + 45)
        (by rw [hpc, show base + 43 + 1 = base + 44 by omega]; exact hTramp 44 (by decide))
        (by simp [RAMData.set, s0, s3, hs3, Function.update, Fin.ext_iff, hpc])
        (by omega) hS0 hM0
      have e3 := pureExec_thenJump e2 (base + 52)
        (hTramp 45 (by decide)) (by omega) hS0 hM0
      refine ⟨_, e3, rfl, by dsimp, rfl, hTch, fun x => ?_,
        by simp [RAMData.set, s0, s1, hs1, Function.update, Fin.ext_iff],
        by simp [RAMData.set, s0, s2, hs2, Function.update, Fin.ext_iff],
        by simp [RAMData.set, s0, s6, Function.update, Fin.ext_iff],
        by simp [RAMData.set, s0, s7, Function.update, Fin.ext_iff],
        by simpa using hMem⟩
      have hne : emb8 x ≠ s0 := fun h => by have := congrArg Fin.val h; dsimp [emb8, s0] at this; omega
      simp [RAMData.set, Function.update, hne]
  | i + 1, c, hiLe, hpc, hs1, hs2, hs3, hs4, hs5, hMem, hTch, hTime => by
      dsimp only [s1] at hs1; dsimp only [s2] at hs2; dsimp only [s3] at hs3
      dsimp only [s4] at hs4; dsimp only [s5] at hs5
      have hS0 : c.touched.card ≤ S := (Finset.card_le_card hTch).trans hTchS
      have hM0 : memOK c.touched := hMemSub _ _ hTch hTchOK
      have e1 := pureExec_thenConst
        (PureExec.refl (w := w) (T := T) (S := S) (memOK := memOK) (p := p) c)
        s0 0 (by rw [hpc]; exact hTramp 43 (by decide)) (Nat.two_pow_pos w) (by omega) hS0 hM0
      have e2 := pureExec_thenBranchLtV e1 s0 s3 (base + 46) (base + 46)
        (by rw [hpc, show base + 43 + 1 = base + 44 by omega]; exact hTramp 44 (by decide))
        (by simp [RAMData.set, s0, s3, hs3, Function.update, Fin.ext_iff])
        (by omega) hS0 hM0
      have e3 := pureExec_thenBinV e2 .sub s4 s4 s1 (ptrV + i)
        (hTramp 46 (by decide))
        (by simp [RAMData.set, RAMBinOp.eval, s0, s1, s4, hs4, hs1, Function.update, Fin.ext_iff])
        (lt_of_le_of_lt (by omega : ptrV + i ≤ ptrV + nw) hFitPtr)
        (by omega) hS0 hM0
      have e4 := pureExec_thenBinV e3 .sub s5 s5 s1 (outV + i)
        (by rw [show base + 46 + 1 = base + 47 by omega]; exact hTramp 47 (by decide))
        (by simp [RAMData.set, RAMBinOp.eval, s0, s1, s4, s5, hs5, hs1, Function.update, Fin.ext_iff])
        (lt_of_le_of_lt (by omega : outV + i ≤ outV + nw) hFitOut)
        (by omega) hS0 hM0
      have e5 := pureExec_thenLoadV e4 s0 s4 (ptrV + i)
        (by rw [show base + 46 + 1 + 1 = base + 48 by omega]; exact hTramp 48 (by decide))
        (by simp [RAMData.set, s0, s4, s5, Function.update, Fin.ext_iff])
        (by omega) hS0 hM0
      have hTch1 : insert (ptrV + i) c.touched ⊆ tchCap :=
        Finset.insert_subset (hTchPtr (Finset.mem_Ico.2 ⟨by omega, by omega⟩)) hTch
      have hS1 : (insert (ptrV + i) c.touched).card ≤ S := (Finset.card_le_card hTch1).trans hTchS
      have hM1 : memOK (insert (ptrV + i) c.touched) := hMemSub _ _ hTch1 hTchOK
      have e6 := pureExec_thenStoreV e5 s5 s0 (outV + i) (c.data.mem (ptrV + i))
        (by rw [show base + 46 + 1 + 1 + 1 = base + 49 by omega]; exact hTramp 49 (by decide))
        (by simp [RAMData.set, s0, s5, Function.update, Fin.ext_iff])
        (by simp [RAMData.set, s0, Function.update])
        (by omega) hS1 hM1
      have hTch2 : insert (outV + i) (insert (ptrV + i) c.touched) ⊆ tchCap :=
        Finset.insert_subset (hTchOut (Finset.mem_Ico.2 ⟨by omega, by omega⟩)) hTch1
      have hS2 : (insert (outV + i) (insert (ptrV + i) c.touched)).card ≤ S :=
        (Finset.card_le_card hTch2).trans hTchS
      have hM2 : memOK (insert (outV + i) (insert (ptrV + i) c.touched)) := hMemSub _ _ hTch2 hTchOK
      have e7 := pureExec_thenBinV e6 .sub s3 s3 s1 i
        (by rw [show base + 46 + 1 + 1 + 1 + 1 = base + 50 by omega]; exact hTramp 50 (by decide))
        (by simp [RAMData.set, RAMBinOp.eval, s0, s1, s3, s4, s5, hs3, hs1, Function.update, Fin.ext_iff])
        (lt_of_le_of_lt (by omega : i ≤ nw) hFitNw)
        (by omega) hS2 hM2
      have hStep := pureExec_thenJump e7 (base + 43)
        (by rw [show base + 46 + 1 + 1 + 1 + 1 + 1 = base + 51 by omega]; exact hTramp 51 (by decide))
        (by omega) hS2 hM2
      have hMemNext : Function.update c.data.mem (outV + i) (c.data.mem (ptrV + i)) =
          (fun a => if outV + i ≤ a ∧ a < outV + nw then mem₀ (ptrV + (a - outV)) else mem₀ a) := by
        funext a
        by_cases ha : a = outV + i
        · subst ha
          rw [Function.update_self, hMem]
          have hNotGe : ¬ (outV + (i + 1) ≤ ptrV + i ∧ ptrV + i < outV + nw) := by omega
          simp only [hNotGe, ↓reduceIte, show outV + i ≤ outV + i ∧ outV + i < outV + nw by omega,
            and_self, Nat.add_sub_cancel_left]
        · rw [Function.update_of_ne ha, hMem]
          by_cases hIn : outV + (i + 1) ≤ a ∧ a < outV + nw
          · simp only [hIn, show outV + i ≤ a ∧ a < outV + nw by omega]
          · simp only [hIn, show ¬ (outV + i ≤ a ∧ a < outV + nw) by omega]
      obtain ⟨c', hRest, hpc', ht', hq', hTch', hEmb', hs1', hs2', hs6', hs7', hMem'⟩ :=
        fsGuard_bwdLoop_exec (T := T) hTramp hMemSub hw nw ptrV outV hLt hFitPtr hFitOut hFitNw mem₀ tchCap
          hTchS hTchOK hTchPtr hTchOut i (peTarget hStep) (by omega) rfl
          (by simp [RAMData.set, s0, s1, s3, s4, s5, hs1, Function.update, Fin.ext_iff])
          (by simp [RAMData.set, s0, s2, s3, s4, s5, hs2, Function.update, Fin.ext_iff])
          (by simp [RAMData.set, s0, s3, s4, s5, Function.update])
          (by simp [RAMData.set, s0, s3, s4, s5, Function.update, Fin.ext_iff])
          (by simp [RAMData.set, s0, s3, s4, s5, Function.update, Fin.ext_iff])
          hMemNext hTch2 (by dsimp [peTarget]; omega)
      refine ⟨c', ?_, hpc', by dsimp [peTarget] at ht'; omega, hq', hTch', fun x => ?_, hs1', hs2', ?_, ?_, hMem'⟩
      · have hEq : 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (8 * i + 3) = 8 * (i + 1) + 3 := by omega
        exact hEq ▸ hStep.trans hRest
      · rw [hEmb' x]
        have hLt := x.isLt
        simp [RAMData.set, Function.update, Fin.ext_iff, emb8, s0, s3, s4, s5,
          Nat.ne_of_lt hLt, show x.val ≠ r + 3 by omega, show x.val ≠ r + 4 by omega,
          show x.val ≠ r + 5 by omega]
      · rw [hs6']; simp [RAMData.set, s0, s3, s4, s5, s6, Function.update, Fin.ext_iff]
      · rw [hs7']; simp [RAMData.set, s0, s3, s4, s5, s7, Function.update, Fin.ext_iff]

/-- Full `PureExec` of the `none`-synthesizer (`base + 24 .. retPC`), producing the exact
`RAMSnapshot` (modulo `proj8`) that `.query` would produce on answer `none`, touching only
addresses in `c.touched ∪ Ico ptr (ptr + nw) ∪ Ico outR (outR + ws.length)` and taking at most
`8 * nw + 26` steps from `base + 24`! -/
theorem fsGuard_noneSynth_exec {r w abortPC base retPC T S : ℕ}
    {ptr len outR outLen : Fin r} {p : RAMProgram (r + 8)}
    {memOK : Finset ℕ → Prop}
    (hTramp : ∀ j < fsTrampStride, p[base + j]? =
      (fsGuardTrampoline w abortPC base retPC ptr len outR outLen)[j]?)
    (hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (hwLo : 64 ≤ w) (hwHi : w ≤ 192)
    {c : RAMCfg (r + 8)}
    (hpc : c.pc = base + 24)
    (hs3 : c.data.regs s3 = 0)
    (hDFits : RAMDataFits w c.data)
    (hLPos : 1 ≤ c.data.regs (emb8 len))
    (hFitPtr : Fits w (c.data.regs (emb8 ptr) + wordsFor w (c.data.regs (emb8 len))))
    (hFitLen1 : Fits w (c.data.regs (emb8 len) + 1))
    (hFitOut : Fits w (c.data.regs (emb8 outR) + wordsFor w (c.data.regs (emb8 len) + 1)))
    (hTchCapS : (c.touched ∪ Finset.Ico (c.data.regs (emb8 ptr))
        (c.data.regs (emb8 ptr) + wordsFor w (c.data.regs (emb8 len))) ∪
      Finset.Ico (c.data.regs (emb8 outR))
        (c.data.regs (emb8 outR) + wordsFor w (c.data.regs (emb8 len) + 1))).card ≤ S)
    (hTchCapOK : memOK (c.touched ∪ Finset.Ico (c.data.regs (emb8 ptr))
        (c.data.regs (emb8 ptr) + wordsFor w (c.data.regs (emb8 len))) ∪
      Finset.Ico (c.data.regs (emb8 outR))
        (c.data.regs (emb8 outR) + wordsFor w (c.data.regs (emb8 len) + 1))))
    (hTime : c.time + 8 * wordsFor w (c.data.regs (emb8 len)) + 26 ≤ T) :
    let L := c.data.regs (emb8 len)
    let ptrV := c.data.regs (emb8 ptr)
    let outV := c.data.regs (emb8 outR)
    let nw := wordsFor w L
    let ws := packBits w (unpackWords w c.data.mem ptrV L ++ [false])
    ∃ (steps : ℕ) (c' : RAMCfg (r + 8)),
      steps ≤ 8 * nw + 26 ∧
      PureExec w T S memOK p steps c c' ∧
      c'.pc = retPC ∧
      c'.time = c.time + steps ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length) ∧
      proj8Data c'.data = (⟨(proj8Data c.data).regs, writeWords c.data.mem outV ws⟩ : RAMData r).set outLen (L + 1) ∧
      c'.data.regs s6 = c.data.regs s6 ∧
      c'.data.regs s7 = c.data.regs s7 ∧
      RAMDataFits w c'.data := by
  intro L ptrV outV nw ws
  have hw0 : 0 < w := by omega
  have hWsLen : ws.length = wordsFor w (L + 1) := by
    dsimp only [ws]; rw [packBits_length hw0, List.length_append, unpackWords_length hw0]; rfl
  have hWsSucc : wordsFor w (L + 1) = if L % w = 0 then nw + 1 else nw :=
    wordsFor_succ_eq hw0 hLPos
  have hTimeNw : c.time + 8 * nw + 26 ≤ T := hTime
  have hNwEq : (L - 1) / w + 1 = nw := (wordsFor_eq_sub_div_succ hw0 hLPos).symm
  have hNwPos : 1 ≤ nw := by rw [← hNwEq]; exact Nat.succ_le_succ (Nat.zero_le _)
  have hNwLeWs : nw ≤ ws.length := by rw [hWsLen, hWsSucc]; split_ifs <;> omega
  have hFitW : Fits w w := by
    have h64 : w < 2 ^ 64 := by omega
    exact h64.trans_le (Nat.pow_le_pow_right (by decide) hwLo)
  have hFit1 : Fits w 1 := by
    have : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
    exact this
  have hFitL : Fits w L := hDFits.1 (emb8 len)
  have hFitNw : Fits w nw := by
    have hLe : nw ≤ L := by
      rw [← hNwEq]; have := Nat.div_le_self (L - 1) w; omega
    exact lt_of_le_of_lt hLe hFitL
  have hFitOutNw : Fits w (outV + nw) := lt_of_le_of_lt (Nat.add_le_add_left (hWsLen ▸ hNwLeWs) outV) hFitOut
  let tchCap := c.touched ∪ Finset.Ico ptrV (ptrV + nw) ∪ Finset.Ico outV (outV + ws.length)
  have hTchCapS' : tchCap.card ≤ S := by simpa only [tchCap, hWsLen] using hTchCapS
  have hTchCapOK' : memOK tchCap := by simpa only [tchCap, hWsLen] using hTchCapOK
  have hTch0 : c.touched ⊆ tchCap :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hTchPtr : Finset.Ico ptrV (ptrV + nw) ⊆ tchCap :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have hTchOut : Finset.Ico outV (outV + nw) ⊆ tchCap :=
    (Finset.Ico_subset_Ico_right (by omega : outV + nw ≤ outV + ws.length)).trans Finset.subset_union_right
  have hS0 : c.touched.card ≤ S := (Finset.card_le_card hTch0).trans hTchCapS'
  have hM0 : memOK c.touched := hMemSub _ _ hTch0 hTchCapOK'
  have hEmbNe : ∀ (x : Fin r) (k : ℕ) (hk : k < 8), emb8 x ≠ (⟨r + k, by omega⟩ : Fin (r + 8)) :=
    fun x k _ h => by have := congrArg Fin.val h; dsimp [emb8] at this; omega
  have hEmbNe0 : ∀ (x : Fin r), emb8 x ≠ (⟨r, by omega⟩ : Fin (r + 8)) :=
    fun x h => by have := congrArg Fin.val h; dsimp [emb8] at this; omega
  -- Setup 24..28 (5 steps)
  have e24 := pureExec_thenConst
    (PureExec.refl (w := w) (T := T) (S := S) (memOK := memOK) (p := p) c)
    s1 1 (by rw [hpc]; exact hTramp 24 (by decide)) hFit1 (by omega) hS0 hM0
  have e25 := pureExec_thenBinV e24 .sub s2 (emb8 len) s1 (L - 1)
    (by rw [hpc, show base + 24 + 1 = base + 25 by omega]; exact hTramp 25 (by decide))
    (by simp [RAMData.set, RAMBinOp.eval, s1, Function.update, hEmbNe len 1 (by decide), L])
    (lt_of_le_of_lt (Nat.sub_le _ _) hFitL) (by omega) hS0 hM0
  have e26 := pureExec_thenConst e25 s4 w
    (by rw [hpc, show base + 24 + 1 + 1 = base + 26 by omega]; exact hTramp 26 (by decide))
    hFitW (by omega) hS0 hM0
  have e27 := pureExec_thenBinV e26 .div s2 s2 s4 ((L - 1) / w)
    (by rw [hpc, show base + 24 + 1 + 1 + 1 = base + 27 by omega]; exact hTramp 27 (by decide))
    (by simp [RAMData.set, RAMBinOp.eval, s2, s4, Function.update, Fin.ext_iff])
    (lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) hFitL) (by omega) hS0 hM0
  have e28 := pureExec_thenBinV e27 .add s2 s2 s1 nw
    (by rw [hpc, show base + 24 + 1 + 1 + 1 + 1 = base + 28 by omega]; exact hTramp 28 (by decide))
    (by simp [RAMData.set, RAMBinOp.eval, s1, s2, s4, Function.update, Fin.ext_iff, hNwEq])
    hFitNw (by omega) hS0 hM0
  -- Copy phase: produces `cMid` at `base + 52` with `mem₁`
  let mem₁ : ℕ → ℕ := fun a =>
    if outV ≤ a ∧ a < outV + nw then c.data.mem (ptrV + (a - outV)) else c.data.mem a
  have hCopy : ∃ (kCopy : ℕ) (cMid : RAMCfg (r + 8)),
      kCopy ≤ 8 * nw + 12 ∧
      PureExec w T S memOK p kCopy c cMid ∧
      cMid.pc = base + 52 ∧
      cMid.time = c.time + kCopy ∧
      cMid.queries = c.queries ∧
      cMid.touched ⊆ tchCap ∧
      (∀ x : Fin r, cMid.data.regs (emb8 x) = c.data.regs (emb8 x)) ∧
      cMid.data.regs s1 = 1 ∧ cMid.data.regs s2 = nw ∧
      cMid.data.regs s6 = c.data.regs s6 ∧ cMid.data.regs s7 = c.data.regs s7 ∧
      cMid.data.mem = mem₁ := by
    by_cases hLtPO : ptrV < outV
    · -- Backward copy: 29, 40..42 (4 steps) + bwdLoop (`8 * nw + 3` steps)
      have hSetup := pureExec_thenBranchLtV e28 (emb8 ptr) (emb8 outR) (base + 40) (base + 40)
        (by rw [hpc, show base + 24 + 1 + 1 + 1 + 1 + 1 = base + 29 by omega]; exact hTramp 29 (by decide))
        (by simp [RAMData.set, s1, s2, s4, Function.update,
              hEmbNe ptr 1 (by decide), hEmbNe ptr 2 (by decide), hEmbNe ptr 4 (by decide),
              hEmbNe outR 1 (by decide), hEmbNe outR 2 (by decide), hEmbNe outR 4 (by decide),
              show c.data.regs (emb8 ptr) < c.data.regs (emb8 outR) from hLtPO])
        (by omega) hS0 hM0
      have e40 := pureExec_thenCopyV hSetup s3 s2 nw
        (hTramp 40 (by decide))
        (by simp [RAMData.set, Function.update])
        (by omega) hS0 hM0
      have e41 := pureExec_thenBinV e40 .add s4 (emb8 ptr) s2 (ptrV + nw)
        (by rw [show base + 40 + 1 = base + 41 by omega]; exact hTramp 41 (by decide))
        (by simp [RAMData.set, RAMBinOp.eval, s1, s2, s3, s4, Function.update, Fin.ext_iff,
              hEmbNe ptr 1 (by decide), hEmbNe ptr 2 (by decide), hEmbNe ptr 3 (by decide),
              hEmbNe ptr 4 (by decide), ptrV])
        hFitPtr (by omega) hS0 hM0
      have hPre := pureExec_thenBinV e41 .add s5 (emb8 outR) s2 (outV + nw)
        (by rw [show base + 40 + 1 + 1 = base + 42 by omega]; exact hTramp 42 (by decide))
        (by simp [RAMData.set, RAMBinOp.eval, s1, s2, s3, s4, Function.update, Fin.ext_iff,
              hEmbNe outR 1 (by decide), hEmbNe outR 2 (by decide), hEmbNe outR 3 (by decide),
              hEmbNe outR 4 (by decide), outV])
        hFitOutNw (by omega) hS0 hM0
      obtain ⟨cMid, hLoop, hpcM, htM, hqM, hTchM, hEmbM, hs1M, hs2M, hs6M, hs7M, hMemM⟩ :=
        fsGuard_bwdLoop_exec (T := T) hTramp hMemSub hw0 nw ptrV outV hLtPO hFitPtr hFitOutNw hFitNw
          c.data.mem tchCap hTchCapS' hTchCapOK' hTchPtr hTchOut nw (peTarget hPre) le_rfl
          (by dsimp [peTarget])
          (by simp [RAMData.set, s1, s2, s3, s4, s5, Function.update, Fin.ext_iff])
          (by simp [RAMData.set, s1, s2, s3, s4, s5, Function.update, Fin.ext_iff])
          (by simp [RAMData.set, s1, s2, s3, s4, s5, Function.update, Fin.ext_iff])
          (by simp [RAMData.set, s1, s2, s3, s4, s5, Function.update, Fin.ext_iff])
          (by simp [RAMData.set, s1, s2, s3, s4, s5, Function.update])
          (by funext a; simp [show ¬ (outV + nw ≤ a ∧ a < outV + nw) by omega])
          hTch0 (by dsimp [peTarget]; omega)
      refine ⟨0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (8 * nw + 3), cMid, by omega,
        hPre.trans hLoop, hpcM, by dsimp [peTarget] at htM; omega, hqM, hTchM, fun x => ?_, hs1M, hs2M, ?_, ?_, hMemM⟩
      · rw [hEmbM x]
        simp [RAMData.set, s1, s2, s3, s4, s5, Function.update, hEmbNe x 1 (by decide),
          hEmbNe x 2 (by decide), hEmbNe x 3 (by decide), hEmbNe x 4 (by decide), hEmbNe x 5 (by decide)]
      · rw [hs6M]; simp [RAMData.set, s1, s2, s3, s4, s5, s6, Function.update, Fin.ext_iff]
      · rw [hs7M]; simp [RAMData.set, s1, s2, s3, s4, s5, s7, Function.update, Fin.ext_iff]
    · -- Forward copy: 29, 30..31 (3 steps) + fwdLoop (`7 * nw + 2` steps)
      have hLeOP : outV ≤ ptrV := Nat.le_of_not_lt hLtPO
      have hSetup := pureExec_thenBranchLtV e28 (emb8 ptr) (emb8 outR) (base + 40) (base + 30)
        (by rw [hpc, show base + 24 + 1 + 1 + 1 + 1 + 1 = base + 29 by omega]; exact hTramp 29 (by decide))
        (by simp [RAMData.set, s1, s2, s4, Function.update, hpc,
              hEmbNe ptr 1 (by decide), hEmbNe ptr 2 (by decide), hEmbNe ptr 4 (by decide),
              hEmbNe outR 1 (by decide), hEmbNe outR 2 (by decide), hEmbNe outR 4 (by decide),
              show ¬ (c.data.regs (emb8 ptr) < c.data.regs (emb8 outR)) from hLtPO])
        (by omega) hS0 hM0
      have e30 := pureExec_thenCopyV hSetup s4 (emb8 ptr) ptrV
        (hTramp 30 (by decide))
        (by simp [RAMData.set, s1, s2, s4, Function.update,
              hEmbNe ptr 1 (by decide), hEmbNe ptr 2 (by decide), hEmbNe ptr 4 (by decide), ptrV])
        (by omega) hS0 hM0
      have hPre := pureExec_thenCopyV e30 s5 (emb8 outR) outV
        (by rw [show base + 30 + 1 = base + 31 by omega]; exact hTramp 31 (by decide))
        (by simp [RAMData.set, s1, s2, s4, Function.update,
              hEmbNe outR 1 (by decide), hEmbNe outR 2 (by decide), hEmbNe outR 4 (by decide), outV])
        (by omega) hS0 hM0
      obtain ⟨cMid, hLoop, hpcM, htM, hqM, hTchM, hEmbM, hs1M, hs2M, hs6M, hs7M, hMemM⟩ :=
        fsGuard_fwdLoop_exec (T := T) hTramp hMemSub nw ptrV outV hLeOP hFitPtr hFitOutNw hFitNw
          c.data.mem tchCap hTchCapS' hTchCapOK' hTchPtr hTchOut nw 0 (peTarget hPre) (by omega)
          (by dsimp [peTarget])
          (by simp [RAMData.set, s1, s2, s4, s5, Function.update, Fin.ext_iff])
          (by simp [RAMData.set, s1, s2, s4, s5, Function.update, Fin.ext_iff])
          (by dsimp only [s3] at hs3; simp [RAMData.set, s1, s2, s3, s4, s5, hs3, Function.update, Fin.ext_iff])
          (by simp [RAMData.set, s1, s2, s4, s5, Function.update, Fin.ext_iff])
          (by simp [RAMData.set, s1, s2, s4, s5, Function.update])
          (by funext a; simp)
          hTch0 (by dsimp [peTarget]; omega)
      refine ⟨0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (7 * nw + 2), cMid, by omega,
        hPre.trans hLoop, hpcM, by dsimp [peTarget] at htM; omega, hqM, hTchM, fun x => ?_, hs1M, hs2M, ?_, ?_, hMemM⟩
      · rw [hEmbM x]
        simp [RAMData.set, s1, s2, s4, s5, Function.update, hEmbNe x 1 (by decide),
          hEmbNe x 2 (by decide), hEmbNe x 4 (by decide), hEmbNe x 5 (by decide)]
      · rw [hs6M]; simp [RAMData.set, s1, s2, s4, s5, s6, Function.update, Fin.ext_iff]
      · rw [hs7M]; simp [RAMData.set, s1, s2, s4, s5, s7, Function.update, Fin.ext_iff]
  obtain ⟨kCopy, cMid, hkCopy, hExecMid, hpcM, htM, hqM, hTchM, hEmbM, hs1M, hs2M, hs6M, hs7M, hMemM⟩ := hCopy
  dsimp only [s1] at hs1M; dsimp only [s2] at hs2M
  have hs6M' : cMid.data.regs ⟨r + 6, by omega⟩ = c.data.regs ⟨r + 6, by omega⟩ := hs6M
  have hs7M' : cMid.data.regs ⟨r + 7, by omega⟩ = c.data.regs ⟨r + 7, by omega⟩ := hs7M
  have hF6 : Fits w (c.data.regs ⟨r + 6, by omega⟩) := hDFits.1 s6
  have hF7 : Fits w (c.data.regs ⟨r + 7, by omega⟩) := hDFits.1 s7
  have hSM : cMid.touched.card ≤ S := (Finset.card_le_card hTchM).trans hTchCapS'
  have hMM : memOK cMid.touched := hMemSub _ _ hTchM hTchCapOK'
  have hModFit : Fits w (L % w) := (Nat.mod_lt L hw0).trans hFitW
  -- Tail-bit fixup (52..67): at most 14 steps!
  have e52 := pureExec_thenConst hExecMid s4 w
    (by rw [hpcM]; exact hTramp 52 (by decide)) hFitW (by omega) hSM hMM
  have e53 := pureExec_thenBinV e52 .mod s3 (emb8 len) s4 (L % w)
    (by rw [hpcM, show base + 52 + 1 = base + 53 by omega]; exact hTramp 53 (by decide))
    (by simp [RAMData.set, RAMBinOp.eval, s4, Function.update, hEmbNe len 4 (by decide), hEmbM len, L])
    hModFit (by omega) hSM hMM
  have e54 := pureExec_thenConst e53 s0 0
    (by rw [hpcM, show base + 52 + 1 + 1 = base + 54 by omega]; exact hTramp 54 (by decide))
    (Nat.two_pow_pos w) (by omega) hSM hMM
  have hMemEqFinal :=
    writeWords_copy_and_clear_eq_packBits_append_false (ptr := ptrV) (outR := outV) hw0 hLPos hDFits.2
  -- Branch on `L % w = 0`
  by_cases hMod0 : L % w = 0
  · -- +55, +64..+67 (5 steps)
    have hTailPre := pureExec_thenBranchEqV e54 s3 s0 (base + 64) (base + 64)
      (by rw [hpcM, show base + 52 + 1 + 1 + 1 = base + 55 by omega]; exact hTramp 55 (by decide))
      (by simp [RAMData.set, s0, s3, hMod0, Function.update, Fin.ext_iff])
      (by omega) hSM hMM
    have e64 := pureExec_thenBinV hTailPre .add s5 (emb8 outR) s2 (outV + nw)
      (hTramp 64 (by decide))
      (by simp [RAMData.set, RAMBinOp.eval, s0, s2, s3, s4, Function.update, Fin.ext_iff,
            hEmbNe0 outR, hEmbNe outR 3 (by decide), hEmbNe outR 4 (by decide),
            hEmbM outR, hs2M, outV])
      hFitOutNw (by omega) hSM hMM
    have e65 := pureExec_thenStoreV e64 s5 s0 (outV + nw) 0
      (by rw [show base + 64 + 1 = base + 65 by omega]; exact hTramp 65 (by decide))
      (by simp [RAMData.set, Function.update])
      (by simp [RAMData.set, s0, s5, Function.update, Fin.ext_iff])
      (by omega) hSM hMM
    have hTchOutNw : insert (outV + nw) cMid.touched ⊆ tchCap :=
      Finset.insert_subset
        (Finset.subset_union_right (Finset.mem_Ico.2 ⟨by omega, by rw [hWsLen, hWsSucc]; simp [hMod0]⟩))
        hTchM
    have hS65 : (insert (outV + nw) cMid.touched).card ≤ S := (Finset.card_le_card hTchOutNw).trans hTchCapS'
    have hM65 : memOK (insert (outV + nw) cMid.touched) := hMemSub _ _ hTchOutNw hTchCapOK'
    have e66 := pureExec_thenBinV e65 .add (emb8 outLen) (emb8 len) s1 (L + 1)
      (by rw [show base + 64 + 1 + 1 = base + 66 by omega]; exact hTramp 66 (by decide))
      (by simp [RAMData.set, RAMBinOp.eval, s0, s1, s3, s4, s5, Function.update, Fin.ext_iff,
            hEmbNe0 len, hEmbNe len 3 (by decide), hEmbNe len 4 (by decide),
            hEmbNe len 5 (by decide), hEmbM len, hs1M, L])
      hFitLen1 (by omega) hS65 hM65
    have hAll := pureExec_thenJump e66 retPC
      (by rw [show base + 64 + 1 + 1 + 1 = base + 67 by omega]; exact hTramp 67 (by decide))
      (by omega) hS65 hM65
    refine ⟨kCopy + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, _, by omega, hAll, rfl,
      by dsimp; omega, hqM, hTchOutNw, ?_, ?_, ?_, ?_⟩
    · dsimp only [proj8Data, RAMData.set]
      congr 1
      · funext j
        by_cases hj : j = outLen
        · subst hj
          simp [Function.update]
        · have hne : emb8 j ≠ emb8 outLen := fun h => hj (emb8_injective h)
          simp [s0, s3, s4, s5, Function.update, hj, hne, hEmbNe0 j, hEmbNe j 3 (by decide),
            hEmbNe j 4 (by decide), hEmbNe j 5 (by decide), hEmbM j]
      · rw [hMemM]; simpa [hMod0, mem₁, ws, L, ptrV, outV, nw] using hMemEqFinal
    · simp only [RAMData.set, s6, Function.update_of_ne (hEmbNe outLen 6 (by decide)).symm]
      simp [s0, s3, s4, s5, Function.update, Fin.ext_iff, hs6M']
    · simp only [RAMData.set, s7, Function.update_of_ne (hEmbNe outLen 7 (by decide)).symm]
      simp [s0, s3, s4, s5, Function.update, Fin.ext_iff, hs7M']
    · have hMemOut : ∀ a, Fits w (writeWords c.data.mem outV ws a) :=
        (ramDataFits_writeWords hDFits.1 hDFits.2 outV (fun u hu => packBits_mem_lt _ hu)).2
      refine ⟨fun i => ?_, fun a => ?_⟩
      · by_cases hi : i.val < r
        · let j : Fin r := ⟨i.val, hi⟩
          have hij : i = emb8 j := Fin.ext rfl
          rw [hij]
          by_cases hj : j = outLen
          · subst hj; simp [RAMData.set, Function.update]; exact hFitLen1
          · have hne : emb8 j ≠ emb8 outLen := fun h => hj (emb8_injective h)
            simp [RAMData.set, s0, s3, s4, s5, Function.update, hne, hEmbNe0 j,
              hEmbNe j 3 (by decide), hEmbNe j 4 (by decide), hEmbNe j 5 (by decide), hEmbM j,
              hDFits.1 (emb8 j)]
        · have hneO : i ≠ emb8 outLen := fun h => by have := congrArg Fin.val h; dsimp [emb8] at this; omega
          simp only [RAMData.set, Function.update_of_ne hneO]
          by_cases hi0 : i = s0
          · subst hi0; simp [s0, s5, Function.update, Fin.ext_iff]; exact Nat.two_pow_pos w
          · by_cases hi3 : i = s3
            · subst hi3; simp [s0, s3, s5, Function.update, Fin.ext_iff, hModFit]
            · by_cases hi4 : i = s4
              · subst hi4; simp [s0, s3, s4, s5, Function.update, Fin.ext_iff, hFitW]
              · by_cases hi5 : i = s5
                · subst hi5; simp [s5, Function.update, hFitOutNw]
                · by_cases hi1 : i = s1
                  · subst hi1; simp [s0, s1, s3, s4, s5, Function.update, Fin.ext_iff, hs1M, hFit1]
                  · by_cases hi2 : i = s2
                    · subst hi2; simp [s0, s2, s3, s4, s5, Function.update, Fin.ext_iff, hs2M, hFitNw]
                    · by_cases hi6 : i = s6
                      · subst hi6; simp [s0, s3, s4, s5, s6, Function.update, Fin.ext_iff, hs6M', hF6]
                      · have hi7 : i = s7 := Fin.ext (by
                          have hlt := i.isLt
                          have : i.val ≠ r + 0 := fun h => hi0 (Fin.ext h)
                          have : i.val ≠ r + 1 := fun h => hi1 (Fin.ext h)
                          have : i.val ≠ r + 2 := fun h => hi2 (Fin.ext h)
                          have : i.val ≠ r + 3 := fun h => hi3 (Fin.ext h)
                          have : i.val ≠ r + 4 := fun h => hi4 (Fin.ext h)
                          have : i.val ≠ r + 5 := fun h => hi5 (Fin.ext h)
                          have : i.val ≠ r + 6 := fun h => hi6 (Fin.ext h)
                          dsimp [s7]; omega)
                        subst hi7; simp [s0, s3, s4, s5, s7, Function.update, Fin.ext_iff, hs7M', hF7]
      · dsimp only [RAMData.set]
        rw [hMemM]
        have hEq := congrFun hMemEqFinal a
        simp only [show c.data.regs (emb8 len) % w = 0 from hMod0, ↓reduceIte] at hEq
        simpa [mem₁, ws, L, ptrV, outV, nw, hEq] using hMemOut a
  · -- `L % w ≠ 0`: +55, +56..+63 (8 steps) + 66..67 (2 steps)
    have hModPos : 0 < L % w := Nat.pos_of_ne_zero hMod0
    have hModLt : L % w < w := Nat.mod_lt L hw0
    have hFitShift : Fits w (1 <<< (L % w)) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_lt_pow_right (by decide) hModLt
    have hFitMask : Fits w ((1 <<< (L % w)) - 1) :=
      lt_of_le_of_lt (Nat.sub_le _ _) hFitShift
    have hTailPre := pureExec_thenBranchEqV e54 s3 s0 (base + 64) (base + 56)
      (by rw [hpcM, show base + 52 + 1 + 1 + 1 = base + 55 by omega]; exact hTramp 55 (by decide))
      (by simp [RAMData.set, s0, s3, hMod0, hpcM, Function.update, Fin.ext_iff])
      (by omega) hSM hMM
    have e56 := pureExec_thenBinV hTailPre .shiftLeft s4 s1 s3 (1 <<< (L % w))
      (hTramp 56 (by decide))
      (by simp [RAMData.set, RAMBinOp.eval, s0, s1, s3, s4, hs1M, Function.update, Fin.ext_iff])
      hFitShift (by omega) hSM hMM
    have e57 := pureExec_thenBinV e56 .sub s4 s4 s1 ((1 <<< (L % w)) - 1)
      (by rw [show base + 56 + 1 = base + 57 by omega]; exact hTramp 57 (by decide))
      (by simp [RAMData.set, RAMBinOp.eval, s0, s1, s3, s4, hs1M, Function.update, Fin.ext_iff])
      hFitMask (by omega) hSM hMM
    have e58 := pureExec_thenBinV e57 .add s5 (emb8 outR) s2 (outV + nw)
      (by rw [show base + 56 + 1 + 1 = base + 58 by omega]; exact hTramp 58 (by decide))
      (by simp [RAMData.set, RAMBinOp.eval, s0, s2, s3, s4, Function.update, Fin.ext_iff,
            hEmbNe0 outR, hEmbNe outR 3 (by decide), hEmbNe outR 4 (by decide),
            hEmbM outR, hs2M, outV])
      hFitOutNw (by omega) hSM hMM
    have e59 := pureExec_thenBinV e58 .sub s5 s5 s1 (outV + nw - 1)
      (by rw [show base + 56 + 1 + 1 + 1 = base + 59 by omega]; exact hTramp 59 (by decide))
      (by simp [RAMData.set, RAMBinOp.eval, s0, s1, s3, s4, s5, hs1M, Function.update, Fin.ext_iff])
      (lt_of_le_of_lt (Nat.sub_le _ _) hFitOutNw) (by omega) hSM hMM
    have e60 := pureExec_thenLoadV e59 s0 s5 (outV + nw - 1)
      (by rw [show base + 56 + 1 + 1 + 1 + 1 = base + 60 by omega]; exact hTramp 60 (by decide))
      (by simp [RAMData.set, Function.update])
      (by omega) hSM hMM
    have hTchLast : insert (outV + nw - 1) cMid.touched ⊆ tchCap :=
      Finset.insert_subset (hTchOut (Finset.mem_Ico.2 ⟨by omega, by omega⟩)) hTchM
    have hS60 : (insert (outV + nw - 1) cMid.touched).card ≤ S := (Finset.card_le_card hTchLast).trans hTchCapS'
    have hM60 : memOK (insert (outV + nw - 1) cMid.touched) := hMemSub _ _ hTchLast hTchCapOK'
    have hFitAnd : Fits w (cMid.data.mem (outV + nw - 1) &&& ((1 <<< (L % w)) - 1)) :=
      lt_of_le_of_lt Nat.and_le_right hFitMask
    have e61 := pureExec_thenBinV e60 .and s0 s0 s4 (cMid.data.mem (outV + nw - 1) &&& ((1 <<< (L % w)) - 1))
      (by rw [show base + 56 + 1 + 1 + 1 + 1 + 1 = base + 61 by omega]; exact hTramp 61 (by decide))
      (by simp [RAMData.set, RAMBinOp.eval, s0, s4, s5, Function.update, Fin.ext_iff])
      hFitAnd (by omega) hS60 hM60
    have e62 := pureExec_thenStoreV e61 s5 s0 (outV + nw - 1) (cMid.data.mem (outV + nw - 1) &&& ((1 <<< (L % w)) - 1))
      (by rw [show base + 56 + 1 + 1 + 1 + 1 + 1 + 1 = base + 62 by omega]; exact hTramp 62 (by decide))
      (by simp [RAMData.set, s0, s5, Function.update, Fin.ext_iff])
      (by simp [RAMData.set, Function.update])
      (by omega) hS60 hM60
    have hTch62 : insert (outV + nw - 1) (insert (outV + nw - 1) cMid.touched) =
        insert (outV + nw - 1) cMid.touched := Finset.insert_idem _ _
    have e63 := pureExec_thenJump e62 (base + 66)
      (by rw [show base + 56 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = base + 63 by omega]; exact hTramp 63 (by decide))
      (by omega) (hTch62.symm ▸ hS60) (hTch62.symm ▸ hM60)
    have e66 := pureExec_thenBinV e63 .add (emb8 outLen) (emb8 len) s1 (L + 1)
      (hTramp 66 (by decide))
      (by simp [RAMData.set, RAMBinOp.eval, s0, s1, s3, s4, s5, Function.update, Fin.ext_iff,
            hEmbNe0 len, hEmbNe len 3 (by decide), hEmbNe len 4 (by decide),
            hEmbNe len 5 (by decide), hEmbM len, hs1M, L])
      hFitLen1 (by omega) (hTch62.symm ▸ hS60) (hTch62.symm ▸ hM60)
    have hAll := pureExec_thenJump e66 retPC
      (by rw [show base + 66 + 1 = base + 67 by omega]; exact hTramp 67 (by decide))
      (by omega) (hTch62.symm ▸ hS60) (hTch62.symm ▸ hM60)
    refine ⟨kCopy + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, _, by omega, hAll, rfl,
      by dsimp; omega, hqM, hTch62.symm ▸ hTchLast, ?_, ?_, ?_, ?_⟩
    · dsimp only [proj8Data, RAMData.set]
      congr 1
      · funext j
        by_cases hj : j = outLen
        · subst hj; simp [Function.update]
        · have hne : emb8 j ≠ emb8 outLen := fun h => hj (emb8_injective h)
          simp [s0, s3, s4, s5, Function.update, hj, hne, hEmbNe0 j, hEmbNe j 3 (by decide),
            hEmbNe j 4 (by decide), hEmbNe j 5 (by decide), hEmbM j]
      · rw [hMemM]; simpa [hMod0, mem₁, ws, L, ptrV, outV, nw] using hMemEqFinal
    · simp only [RAMData.set, s6, Function.update_of_ne (hEmbNe outLen 6 (by decide)).symm]
      simp [s0, s3, s4, s5, Function.update, Fin.ext_iff, hs6M']
    · simp only [RAMData.set, s7, Function.update_of_ne (hEmbNe outLen 7 (by decide)).symm]
      simp [s0, s3, s4, s5, Function.update, Fin.ext_iff, hs7M']
    · have hMemOut : ∀ a, Fits w (writeWords c.data.mem outV ws a) :=
        (ramDataFits_writeWords hDFits.1 hDFits.2 outV (fun u hu => packBits_mem_lt _ hu)).2
      refine ⟨fun i => ?_, fun a => ?_⟩
      · by_cases hi : i.val < r
        · let j : Fin r := ⟨i.val, hi⟩
          have hij : i = emb8 j := Fin.ext rfl
          rw [hij]
          by_cases hj : j = outLen
          · subst hj; simp [RAMData.set, Function.update]; exact hFitLen1
          · have hne : emb8 j ≠ emb8 outLen := fun h => hj (emb8_injective h)
            simp [RAMData.set, s0, s3, s4, s5, Function.update, hne, hEmbNe0 j,
              hEmbNe j 3 (by decide), hEmbNe j 4 (by decide), hEmbNe j 5 (by decide), hEmbM j,
              hDFits.1 (emb8 j)]
        · have hneO : i ≠ emb8 outLen := fun h => by have := congrArg Fin.val h; dsimp [emb8] at this; omega
          simp only [RAMData.set, Function.update_of_ne hneO]
          by_cases hi0 : i = s0
          · subst hi0; simp [s0, Function.update, hFitAnd]
          · by_cases hi3 : i = s3
            · subst hi3; simp [s0, s3, s4, s5, Function.update, Fin.ext_iff, hModFit]
            · by_cases hi4 : i = s4
              · subst hi4; simp [s0, s4, s5, Function.update, Fin.ext_iff, hFitMask]
              · by_cases hi5 : i = s5
                · subst hi5
                  simp [s0, s5, Function.update, Fin.ext_iff]
                  exact lt_of_le_of_lt (Nat.sub_le _ _) hFitOutNw
                · by_cases hi1 : i = s1
                  · subst hi1; simp [s0, s1, s3, s4, s5, Function.update, Fin.ext_iff, hs1M, hFit1]
                  · by_cases hi2 : i = s2
                    · subst hi2; simp [s0, s2, s3, s4, s5, Function.update, Fin.ext_iff, hs2M, hFitNw]
                    · by_cases hi6 : i = s6
                      · subst hi6; simp [s0, s3, s4, s5, s6, Function.update, Fin.ext_iff, hs6M', hF6]
                      · have hi7 : i = s7 := Fin.ext (by
                          have hlt := i.isLt
                          have : i.val ≠ r + 0 := fun h => hi0 (Fin.ext h)
                          have : i.val ≠ r + 1 := fun h => hi1 (Fin.ext h)
                          have : i.val ≠ r + 2 := fun h => hi2 (Fin.ext h)
                          have : i.val ≠ r + 3 := fun h => hi3 (Fin.ext h)
                          have : i.val ≠ r + 4 := fun h => hi4 (Fin.ext h)
                          have : i.val ≠ r + 5 := fun h => hi5 (Fin.ext h)
                          have : i.val ≠ r + 6 := fun h => hi6 (Fin.ext h)
                          dsimp [s7]; omega)
                        subst hi7; simp [s0, s3, s4, s5, s7, Function.update, Fin.ext_iff, hs7M', hF7]
      · dsimp only [RAMData.set]
        rw [hMemM]
        have hM2 : Function.update mem₁ (outV + nw - 1)
            (mem₁ (outV + nw - 1) &&& ((1 <<< (L % w)) - 1)) = writeWords c.data.mem outV ws := by
          simpa [hMod0, mem₁, ws, L, ptrV, outV, nw] using hMemEqFinal
        rw [hM2]
        exact hMemOut a

end PureExecTramp

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuard
