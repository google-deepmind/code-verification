/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortDefs
public import VerifiedLibraries.RustStd.Generated.Sort.QuicksortU16Decomp

import VerifiedLibraries.RustStd.Proofs.Pure.IpnsortPure
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open ProofLib.Arm64.V5 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.V4 ProofLib.V4.L2
open AtomSep AtomSep.IPM VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Generated.Sort.QuicksortU16Decomp

/-! ## Section 1: Pure `BufReaches` → Tier-0 `wpBlockTerm` Bridge (`Mem2RegPlan.empty`) -/

private theorem planFieldsRes_empty_qsort {Prop_ : Type} (L : IpmLogic Prop_)
    (ab : AllocaId → BitVec 64) (regs : RegEnv) :
    planFieldsRes L quicksortU16_l2.allocas Mem2RegPlan.empty ab regs = L.emp := by
  have hall : quicksortU16_l2.allocas = [{ size := 64, align := 8 }] := rfl
  rw [hall]
  have hp : allSlotPartitions [{ size := 64, align := 8 }] Mem2RegPlan.empty = [(0, [.pad 0 64])] :=
    rfl
  simp only [planFieldsRes, hp, List.foldr_cons, List.foldr_nil, slotFieldsRes, L.emp_sepConj]

private theorem absEnvMatches_empty (ab : AllocaId → BitVec 64) (blkId : BlockId) (vs : List Val) :
    AbsEnvMatches ab (entryAbsAt Mem2RegPlan.empty blkId).reverse vs.reverse := by
  intro v
  simp [entryAbsAt, Mem2RegPlan.empty_entryAbs, absEnvGet, AbsPtr.matches]

/-- Lift a call-free `BufReaches` execution of `quicksortU16_l2` under `Mem2RegPlan.empty` directly
    into Tier-0 `wpBlockTerm` for any `V4Arch` with syscall framing (including `progArchN`). -/
private theorem wpBlockTerm_of_bufReaches_empty
    {Prop_ : Type} (A : V4Arch Prop_) [hSys : HasSyscallFrame A .erased]
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (Stop : StepOutcome → BufMem → Prop) (F : Prop_)
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (hWf : RegEnvWf Mem2RegPlan.empty.fields rs)
    (hReach : BufReaches (promoteFn quicksortU16_l2 Mem2RegPlan.empty) (A.symAddr envCtx) ab
      (A.tlsBase cfg) Stop b vs rs m)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m') F)
        (wpBlockTerm A .erased envCtx cfg quicksortU16_l2 ab post tailPost onExit nb nvs))
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m') F) (post vals)) :
    A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m) F)
      (wpBlockTerm A .erased envCtx cfg quicksortU16_l2 ab post tailPost onExit b vs) := by
  let L := A.logic
  induction hReach with
  | done _ _ _ _ h => exact hJump _ _ _ _ h
  | stepMid b' vs' rs' m' Mid hStep hR _ ih =>
      refine L.entails_trans ?_
        (wpBlockTerm_unfold A .erased envCtx cfg quicksortU16_l2 ab post tailPost onExit b' vs')
      have hSound := mem2reg_blockStep_sound A envCtx cfg ab onExit
        (hSys.frame_l cfg onExit)
        quicksortU16_l2 Mem2RegPlan.empty (checkMem2Reg_empty quicksortU16_l2)
        (wpBlockTerm A .erased envCtx cfg quicksortU16_l2 ab post tailPost onExit) post tailPost
        b' vs' rs' hWf (absEnvMatches_empty ab b' vs')
      rw [planFieldsRes_empty_qsort, L.emp_sepConj] at hSound
      refine L.entails_trans (wpFuncM_of_bufFuncMReaches A envCtx cfg onExit hStep ?_) hSound
      rintro (⟨nb, nvs, nrs⟩ | ⟨vals, nrs⟩) m₁ hM
      · refine L.sepImp_intro ?_
        rw [L.sepConj_comm]
        refine L.pure_sepConj_elim_left fun ⟨hWf', _⟩ => L.sepImp_intro ?_
        rw [planFieldsRes_empty_qsort, L.sepConj_comm, L.emp_sepConj]
        exact ih nb nvs nrs m₁ hM hWf'
      · refine L.sepImp_intro ?_
        rw [planFieldsRes_empty_qsort, L.sepConj_comm, L.emp_sepConj]
        exact hRet vals nrs m₁ (hR vals nrs m₁ hM)

private theorem progArchN_hasSyscallFrame (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop) (d : Nat) :
    HasSyscallFrame (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased :=
  ⟨fun c o => (instHasSyscallFrameArm64 .erased).frame_l c o⟩

private theorem wpBlockTerm_progArchN_of_bufReaches
    (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop) (d : Nat)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (Stop : StepOutcome → BufMem → Prop) (F : SepProp)
    {b : BlockId} {vs : List Val} {m : BufMem}
    (hReach : BufReaches (promoteFn quicksortU16_l2 Mem2RegPlan.empty) ext.symAddr ab
      cfg.tlsBase Stop b vs [] m)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU16_l2 ab post tailPost onExit nb nvs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ post vals) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
    wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
      quicksortU16_l2 ab post tailPost onExit b vs := by
  letI := progArchN_hasSyscallFrame P ext cfg onExit d
  exact wpBlockTerm_of_bufReaches_empty (progArchN arm64V4Arch .erased P ext cfg onExit d)
    ext cfg ab post tailPost onExit Stop F (regEnvWf_init Mem2RegPlan.empty) hReach hJump hRet

/-! ## Section 2: Reflected Sorting-Network Verifier (`blk 4` = `sort13`, `blk 6` = `sort9`) -/

private theorem bv16_cmin_comm (a b : BitVec 16) :
    cmin BitVec.toNat a b = cmin BitVec.toNat b a := by
  simp only [cmin]
  split <;> split
  · omega
  · rfl
  · rfl
  · exact BitVec.eq_of_toNat_eq (by omega)

private theorem bv16_cmax_comm (a b : BitVec 16) :
    cmax BitVec.toNat a b = cmax BitVec.toNat b a := by
  simp only [cmax]
  split <;> split
  · omega
  · rfl
  · rfl
  · exact BitVec.eq_of_toNat_eq (by omega)

private theorem bv32_zext16_ugt_select (a b : BitVec 16) :
    (if (BitVec.ult (BitVec.zeroExtend 32 b) (BitVec.zeroExtend 32 a)) then
      BitVec.zeroExtend 32 a else BitVec.zeroExtend 32 b) =
    BitVec.zeroExtend 32 (cmax BitVec.toNat a b) := by
  simp only [cmax, BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth, decide_eq_true_eq]
  have ha : a.toNat % 2 ^ 32 = a.toNat := Nat.mod_eq_of_lt (by omega)
  have hb : b.toNat % 2 ^ 32 = b.toNat := Nat.mod_eq_of_lt (by omega)
  rw [ha, hb]
  by_cases h : b.toNat < a.toNat
  · simp [h]
  · simp [h]

private theorem bv32_zext16_ult_select (a b : BitVec 16) :
    (if (BitVec.ult (BitVec.zeroExtend 32 a) (BitVec.zeroExtend 32 b)) then
      BitVec.zeroExtend 32 a else BitVec.zeroExtend 32 b) =
    BitVec.zeroExtend 32 (cmin BitVec.toNat a b) := by
  simp only [cmin, BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth, decide_eq_true_eq]
  have ha : a.toNat % 2 ^ 32 = a.toNat := Nat.mod_eq_of_lt (by omega)
  have hb : b.toNat % 2 ^ 32 = b.toNat := Nat.mod_eq_of_lt (by omega)
  rw [ha, hb]
  by_cases h : b.toNat < a.toNat
  · have h' : ¬ a.toNat < b.toNat := by omega
    simp [h, h']
  · by_cases h2 : a.toNat < b.toNat
    · simp [h, h2]
    · have heq : a = b := BitVec.eq_of_toNat_eq (by omega)
      simp [heq]

private theorem bv32_zext16_ugt_select_swap (a b : BitVec 16) :
    (if (BitVec.ult (BitVec.zeroExtend 32 b) (BitVec.zeroExtend 32 a)) then
      BitVec.zeroExtend 32 b else BitVec.zeroExtend 32 a) =
    BitVec.zeroExtend 32 (cmin BitVec.toNat a b) := by
  simp only [cmin, BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth, decide_eq_true_eq]
  have ha : a.toNat % 2 ^ 32 = a.toNat := Nat.mod_eq_of_lt (by omega)
  have hb : b.toNat % 2 ^ 32 = b.toNat := Nat.mod_eq_of_lt (by omega)
  rw [ha, hb]
  by_cases h : b.toNat < a.toNat <;> simp [h]

private theorem bv32_zext16_ult_select_swap (a b : BitVec 16) :
    (if (BitVec.ult (BitVec.zeroExtend 32 a) (BitVec.zeroExtend 32 b)) then
      BitVec.zeroExtend 32 b else BitVec.zeroExtend 32 a) =
    BitVec.zeroExtend 32 (cmax BitVec.toNat a b) := by
  simp only [cmax, BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth, decide_eq_true_eq]
  have ha : a.toNat % 2 ^ 32 = a.toNat := Nat.mod_eq_of_lt (by omega)
  have hb : b.toNat % 2 ^ 32 = b.toNat := Nat.mod_eq_of_lt (by omega)
  rw [ha, hb]
  by_cases h : a.toNat < b.toNat
  · have h' : ¬ b.toNat < a.toNat := by omega
    simp [h, h']
  · simp only [h, ↓reduceIte]
    by_cases h2 : b.toNat < a.toNat
    · simp [h2]
    · have heq : a = b := BitVec.eq_of_toNat_eq (by omega)
      simp [heq]

private theorem leBytes32_insertBits16 (lo hi : BitVec 16) :
    Arm64.leBytes32
      ((BitVec.zeroExtend 32 lo &&& ~~~((BitVec.allOnes 32 >>> 16) <<< 16)) |||
        ((BitVec.zeroExtend 32 hi &&& (BitVec.allOnes 32 >>> 16)) <<< 16)) =
    Arm64.leBytes16 lo ++ Arm64.leBytes16 hi := by
  have hlo : (BitVec.zeroExtend 32 lo &&& ~~~((BitVec.allOnes 32 >>> 16) <<< 16)) =
      BitVec.zeroExtend 32 lo := by
    apply BitVec.eq_of_getLsbD_eq; intro k
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    by_cases hk : k < 16
    · simp [hk, show k < 32 by omega]
    · simp [BitVec.getLsbD_of_ge lo k (show 16 ≤ k by omega)]
  have hhi : (BitVec.zeroExtend 32 hi &&& (BitVec.allOnes 32 >>> 16)) =
      BitVec.zeroExtend 32 hi := by
    apply BitVec.eq_of_getLsbD_eq; intro k
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    by_cases hk : k < 16
    · simp [show 16 + k < 32 by omega]
    · simp [BitVec.getLsbD_of_ge hi k (show 16 ≤ k by omega)]
  rw [hlo, hhi]
  simp only [Arm64.leBytes32, Arm64.leBytes16, List.cons_append, List.nil_append, List.cons.injEq,
    and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro k
    by_cases hk : k < 8
    · simp [BitVec.zeroExtend, hk, show k < 32 by omega, show ¬(16 ≤ k) by omega]
    · simp [hk]
  · apply BitVec.eq_of_getLsbD_eq; intro k
    by_cases hk : k < 8
    · simp [BitVec.zeroExtend, hk, show 8 + k < 32 by omega, show ¬(16 ≤ 8 + k) by omega]
    · simp [hk]
  · apply BitVec.eq_of_getLsbD_eq; intro k
    by_cases hk : k < 8
    · simp [BitVec.zeroExtend, hk, show 16 + k < 32 by omega]
    · simp [hk]
  · apply BitVec.eq_of_getLsbD_eq; intro k
    by_cases hk : k < 8
    · simp [BitVec.zeroExtend, hk, show 24 + k < 32 by omega, show 16 ≤ 24 + k by omega,
        show 24 + k - 16 = 8 + k by omega]
    · simp [hk]

private theorem updateBytes_u16List_pair (xs : List (BitVec 16)) {i : Nat}
    (hi : i + 1 < xs.length) (lo hv : BitVec 16) :
    updateBytes (u16ListBytes xs) (2 * i) (Arm64.leBytes16 lo ++ Arm64.leBytes16 hv) =
      u16ListBytes ((xs.set i lo).set (i + 1) hv) := by
  have h1 : updateBytes (u16ListBytes xs) (2 * i) (Arm64.leBytes16 lo) =
      u16ListBytes (xs.set i lo) := updateBytes_u16ListBytes xs (by omega) lo
  have h2 : updateBytes (u16ListBytes (xs.set i lo)) (2 * (i + 1)) (Arm64.leBytes16 hv) =
      u16ListBytes ((xs.set i lo).set (i + 1) hv) :=
    updateBytes_u16ListBytes (xs.set i lo) (by simp; omega) hv
  rw [← h2, ← h1]
  simp only [updateBytes, Arm64.leBytes16, List.length_append, List.length_cons, List.length_nil]
  have hlen : (u16ListBytes xs).length = 2 * xs.length := u16ListBytes_length xs
  have htake : ((u16ListBytes xs).take (2 * i)).length = 2 * i := by
    rw [List.length_take]; omega
  let pref := (u16ListBytes xs).take (2 * i) ++ [lo.extractLsb' 0 8, lo.extractLsb' 8 8]
  have hprefLen : pref.length = 2 * (i + 1) := by simp [pref, htake]; omega
  change (u16ListBytes xs).take (2 * i) ++
      ([lo.extractLsb' 0 8, lo.extractLsb' 8 8] ++ [hv.extractLsb' 0 8, hv.extractLsb' 8 8]) ++
      (u16ListBytes xs).drop (2 * i + (0 + 1 + 1 + (0 + 1 + 1))) =
    (pref ++ (u16ListBytes xs).drop (2 * i + (0 + 1 + 1))).take (2 * (i + 1)) ++
      [hv.extractLsb' 0 8, hv.extractLsb' 8 8] ++
      (pref ++ (u16ListBytes xs).drop (2 * i + (0 + 1 + 1))).drop (2 * (i + 1) + (0 + 1 + 1))
  rw [List.take_left' hprefLen, List.drop_append,
    List.drop_eq_nil_of_le (by omega : pref.length ≤ 2 * (i + 1) + (0 + 1 + 1)),
    List.nil_append, List.drop_drop, hprefLen]
  have ha1 : 2 * i + (0 + 1 + 1 + (0 + 1 + 1)) =
      2 * i + (0 + 1 + 1) + (2 * (i + 1) + (0 + 1 + 1) - 2 * (i + 1)) := by omega
  rw [ha1]
  simp [pref, List.append_assoc]

private theorem bufCell_write_u16List_pair (base addr : BitVec 64) (xs : List (BitVec 16))
    {i : Nat} (lo hv : BitVec 16)
    (hAddr : addr = base + BitVec.ofNat 64 (2 * i))
    (hi : i + 1 < xs.length) (hBound : 2 * xs.length ≤ 2 ^ 64) :
    let v : BitVec 32 :=
      ((BitVec.zeroExtend 32 lo &&& ~~~((BitVec.allOnes 32 >>> 16) <<< 16)) |||
        ((BitVec.zeroExtend 32 hv &&& (BitVec.allOnes 32 >>> 16)) <<< 16))
    (BufCell.init base .full (u16ListBytes xs)).write addr .w32 (.int .w32 v) =
      some [BufCell.init base .full (u16ListBytes ((xs.set i lo).set (i + 1) hv))] := by
  intro v
  subst hAddr
  have hsub : ((base + BitVec.ofNat 64 (2 * i)) - base).toNat = 2 * i :=
    bv64_sub_base_stride_mul base (stride := 2) (by omega)
  simp only [BufCell.write, hsub, u16ListBytes_length, MemW.bytes, val_encodeLE_w32]
  have hle : 2 * i + 4 ≤ 2 * xs.length := by omega
  rw [leBytes32_insertBits16 lo hv, updateBytes_u16List_pair xs hi lo hv]
  simp [hBound, hle]

private inductive NetNode where
  | inp (i : Nat)
  | cmin (a b : Nat)
  | cmax (a b : Nat)
  deriving DecidableEq, Repr

private def buildNetDagStep (st : List NetNode × List Nat) (p : Nat × Nat) : List NetNode × List Nat :=
  let (dag, wires) := st
  let (i, j) := p
  let a := wires[i]?.getD 0
  let b := wires[j]?.getD 0
  let lo := min a b
  let hi := max a b
  let idMin := dag.length
  let idMax := dag.length + 1
  (dag ++ [.cmin lo hi, .cmax lo hi], (wires.set i idMin).set j idMax)

private def buildNetDag (n : Nat) (pairs : List (Nat × Nat)) : List NetNode × List Nat :=
  pairs.foldl buildNetDagStep ((List.range n).map NetNode.inp, List.range n)

private def evalDagStep (xs : List (BitVec 16)) (vals : List (BitVec 16)) (nd : NetNode) : BitVec 16 :=
  match nd with
  | .inp i => xs[i]?.getD 0#16
  | .cmin a b => cmin BitVec.toNat (vals[a]?.getD 0#16) (vals[b]?.getD 0#16)
  | .cmax a b => cmax BitVec.toNat (vals[a]?.getD 0#16) (vals[b]?.getD 0#16)

private def evalDag (dag : List NetNode) (xs : List (BitVec 16)) : List (BitVec 16) :=
  dag.foldl (fun vals nd => vals ++ [evalDagStep xs vals nd]) []

private theorem evalDag_length (dag : List NetNode) (xs : List (BitVec 16)) :
    (evalDag dag xs).length = dag.length := by
  suffices ∀ acc, (dag.foldl (fun vals nd => vals ++ [evalDagStep xs vals nd]) acc).length =
      acc.length + dag.length by
    simpa [evalDag] using this []
  induction dag with
  | nil => intro acc; simp
  | cons nd rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem evalDag_append (dag₁ dag₂ : List NetNode) (xs : List (BitVec 16)) :
    evalDag (dag₁ ++ dag₂) xs =
      dag₂.foldl (fun vals nd => vals ++ [evalDagStep xs vals nd]) (evalDag dag₁ xs) := by
  simp only [evalDag, List.foldl_append]

private theorem evalDag_foldl_prefix (dag : List NetNode) (xs acc : List (BitVec 16))
    {k : Nat} (hk : k < acc.length) :
    (dag.foldl (fun vals nd => vals ++ [evalDagStep xs vals nd]) acc)[k]? = acc[k]? := by
  induction dag generalizing acc with
  | nil => rfl
  | cons nd rest ih =>
      simp only [List.foldl_cons]
      rw [ih (acc ++ [evalDagStep xs acc nd]) (by simp; omega)]
      rw [List.getElem?_append_left hk]

private theorem evalDag_getElem? (dag : List NetNode) (xs : List (BitVec 16))
    {k : Nat} {nd : NetNode} (h : dag[k]? = some nd) :
    (evalDag dag xs)[k]? = some (evalDagStep xs ((evalDag dag xs).take k) nd) := by
  have hk : k < dag.length :=
    Nat.lt_of_not_le fun hge => by rw [List.getElem?_eq_none hge] at h; cases h
  have hsplit : dag = dag.take k ++ nd :: dag.drop (k + 1) := by
    have := List.take_append_drop k dag
    have hdrop : dag.drop k = nd :: dag.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons hk]
      have heq : dag[k] = nd := by
        have := List.getElem?_eq_getElem hk; rw [this] at h; exact Option.some.inj h
      rw [heq]
    rw [← hdrop, this]
  conv => lhs; rw [hsplit, evalDag_append]
  simp only [List.foldl_cons]
  have hlen : (evalDag (dag.take k) xs).length = k := by
    rw [evalDag_length, List.length_take]; omega
  rw [evalDag_foldl_prefix (dag.drop (k + 1)) xs _ (by simp [hlen])]
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_cons_zero]
  congr 2
  conv => rhs; rw [hsplit, evalDag_append]
  simp only [List.foldl_cons]
  have htake :
      ((dag.drop (k + 1)).foldl (fun vals nd => vals ++ [evalDagStep xs vals nd])
        (evalDag (dag.take k) xs ++ [evalDagStep xs (evalDag (dag.take k) xs) nd])).take k =
      evalDag (dag.take k) xs := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < k
    · rw [List.getElem?_take_of_lt hj,
        evalDag_foldl_prefix _ _ _ (by simp [hlen]; omega),
        List.getElem?_append_left (by omega)]
    · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
        List.getElem?_eq_none (by omega)]
  rw [htake]

private theorem evalDag_cmin (dag : List NetNode) (xs : List (BitVec 16))
    {k a b : Nat} (h : dag[k]? = some (.cmin a b)) (ha : a < k) (hb : b < k) :
    (evalDag dag xs)[k]?.getD 0#16 =
      cmin BitVec.toNat ((evalDag dag xs)[a]?.getD 0#16) ((evalDag dag xs)[b]?.getD 0#16) := by
  rw [evalDag_getElem? dag xs h]
  simp only [Option.getD_some, evalDagStep, List.getElem?_take_of_lt ha, List.getElem?_take_of_lt hb]

private theorem evalDag_cmax (dag : List NetNode) (xs : List (BitVec 16))
    {k a b : Nat} (h : dag[k]? = some (.cmax a b)) (ha : a < k) (hb : b < k) :
    (evalDag dag xs)[k]?.getD 0#16 =
      cmax BitVec.toNat ((evalDag dag xs)[a]?.getD 0#16) ((evalDag dag xs)[b]?.getD 0#16) := by
  rw [evalDag_getElem? dag xs h]
  simp only [Option.getD_some, evalDagStep, List.getElem?_take_of_lt ha, List.getElem?_take_of_lt hb]

private theorem evalDag_inp (dag : List NetNode) (xs : List (BitVec 16))
    {k i : Nat} (h : dag[k]? = some (.inp i)) :
    (evalDag dag xs)[k]?.getD 0#16 = xs[i]?.getD 0#16 := by
  rw [evalDag_getElem? dag xs h]
  simp only [Option.getD_some, evalDagStep]

/-- Check every node in `dag` only references strictly smaller node IDs. -/
private def dagWf (dag : List NetNode) : Bool :=
  (dag.zipIdx).all fun (nd, k) =>
    match nd with
    | .inp _ => true
    | .cmin a b | .cmax a b => a < k && b < k

private theorem dagWf_getElem {dag : List NetNode} (hwf : dagWf dag = true)
    {k : Nat} {nd : NetNode} (h : dag[k]? = some nd) :
    match nd with
    | .inp _ => True
    | .cmin a b | .cmax a b => a < k ∧ b < k := by
  have hk : k < dag.length :=
    Nat.lt_of_not_le fun hge => by rw [List.getElem?_eq_none hge] at h; cases h
  have hmem : (nd, k) ∈ dag.zipIdx := by
    have heq : (dag.zipIdx)[k]'(by simp; omega) = (nd, k) := by
      simp only [List.getElem_zipIdx, Nat.zero_add]
      have := List.getElem?_eq_getElem hk; rw [this] at h
      exact Prod.ext (Option.some.inj h) rfl
    rw [← heq]; exact List.getElem_mem _
  have hall := List.all_eq_true.mp hwf (nd, k) hmem
  cases nd with
  | inp _ => trivial
  | cmin a b => simpa [Bool.and_eq_true] using hall
  | cmax a b => simpa [Bool.and_eq_true] using hall

private theorem applyCompNet_cons {α : Type} (key : α → Nat) (p : Nat × Nat)
    (rest : List (Nat × Nat)) (xs : List α) :
    applyCompNet key (p :: rest) xs = applyCompNet key rest (cswapAt key xs p.1 p.2) := rfl

/-- `buildNetDag` faithfully computes `applyCompNet BitVec.toNat pairs xs`. -/
private theorem evalDag_buildNetDag (n : Nat) (pairs : List (Nat × Nat))
    (hin : ∀ p ∈ pairs, p.1 < n ∧ p.2 < n)
    (xs : List (BitVec 16)) (hlen : xs.length = n) :
    let res := buildNetDag n pairs
    res.2.map (fun id => (evalDag res.1 xs)[id]?.getD 0#16) =
      applyCompNet BitVec.toNat pairs xs := by
  suffices ∀ (ps : List (Nat × Nat)) (dag : List NetNode) (wires : List Nat) (cur : List (BitVec 16)),
      (∀ p ∈ ps, p.1 < n ∧ p.2 < n) →
      wires.length = n → cur.length = n →
      (∀ w ∈ wires, w < dag.length) →
      wires.map (fun id => (evalDag dag xs)[id]?.getD 0#16) = cur →
      let res := ps.foldl buildNetDagStep (dag, wires)
      res.2.map (fun id => (evalDag res.1 xs)[id]?.getD 0#16) =
        applyCompNet BitVec.toNat ps cur by
    refine this pairs ((List.range n).map NetNode.inp) (List.range n) xs hin
      (by simp) hlen (by intro w hw; simp at hw ⊢; omega) ?_
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      have hnd : ((List.range n).map NetNode.inp)[i]? = some (.inp i) := by
        rw [List.getElem?_map, List.getElem?_range (by omega)]; rfl
      rw [evalDag_inp _ _ hnd, List.getElem?_eq_getElem h2, Option.getD_some]
  intro ps
  induction ps with
  | nil =>
      intro dag wires cur _ _ _ _ hmap
      simpa [applyCompNet] using hmap
  | cons p rest ih =>
      rcases p with ⟨i, j⟩
      intro dag wires cur hps hwlen hclen hwb hmap
      have ⟨hi, hj⟩ := hps (i, j) (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, q.1 < n ∧ q.2 < n := fun q hq => hps q (List.mem_cons_of_mem _ hq)
      simp only [List.foldl_cons, buildNetDagStep, applyCompNet_cons]
      let a := wires[i]?.getD 0
      let b := wires[j]?.getD 0
      let dag' := dag ++ [.cmin (min a b) (max a b), .cmax (min a b) (max a b)]
      let wires' := (wires.set i dag.length).set j (dag.length + 1)
      have ha_lt : a < dag.length := by
        have : wires[i]? = some (wires[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
        simp only [a, this, Option.getD_some]
        exact hwb _ (List.getElem_mem _)
      have hb_lt : b < dag.length := by
        have : wires[j]? = some (wires[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
        simp only [b, this, Option.getD_some]
        exact hwb _ (List.getElem_mem _)
      refine ih dag' wires' (cswapAt BitVec.toNat cur i j) hrest (by simp [wires', hwlen])
        (by rw [cswapAt_length]; exact hclen) ?_ ?_
      · intro w hw
        have hlen' : dag'.length = dag.length + 2 := by simp [dag']
        rw [hlen']
        rcases List.getElem_of_mem hw with ⟨idx, hidx, rfl⟩
        by_cases hj' : idx = j
        · subst hj'; simp [wires']
        · by_cases hi' : idx = i
          · subst hi'; simp [wires', List.getElem_set_ne (Ne.symm hj')]
          · simp only [wires', List.getElem_set_ne (Ne.symm hj'), List.getElem_set_ne (Ne.symm hi')]
            have := hwb _ (List.getElem_mem (show idx < wires.length by simp [wires'] at hidx; exact hidx))
            omega
      · have hpref : ∀ id < dag.length, (evalDag dag' xs)[id]? = (evalDag dag xs)[id]? := by
          intro id hid
          rw [evalDag_append]
          exact evalDag_foldl_prefix _ xs _ (by rw [evalDag_length]; exact hid)
        have ha_val : (evalDag dag xs)[a]?.getD 0#16 = cur[i]'(by omega) := by
          have := congrArg (fun l => l[i]?) hmap
          rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)] at this
          simp only [a, List.getElem?_eq_getElem (show i < wires.length by omega), Option.getD_some]
          simpa [List.getElem?_eq_getElem (show i < cur.length by omega)] using this
        have hb_val : (evalDag dag xs)[b]?.getD 0#16 = cur[j]'(by omega) := by
          have := congrArg (fun l => l[j]?) hmap
          rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)] at this
          simp only [b, List.getElem?_eq_getElem (show j < wires.length by omega), Option.getD_some]
          simpa [List.getElem?_eq_getElem (show j < cur.length by omega)] using this
        have hmin_nd : dag'[dag.length]? = some (.cmin (min a b) (max a b)) := by
          simp [dag']
        have hmax_nd : dag'[dag.length + 1]? = some (.cmax (min a b) (max a b)) := by
          simp [dag']
        have hmin_eval : (evalDag dag' xs)[dag.length]?.getD 0#16 =
            cmin BitVec.toNat (cur[i]'(by omega)) (cur[j]'(by omega)) := by
          rw [evalDag_cmin dag' xs hmin_nd (by omega) (by omega),
            hpref _ (by omega), hpref _ (by omega)]
          by_cases hab : a ≤ b
          · simp [Nat.min_eq_left hab, Nat.max_eq_right hab, ha_val, hb_val]
          · simp [Nat.min_eq_right (Nat.le_of_not_le hab),
              Nat.max_eq_left (Nat.le_of_not_le hab), ha_val, hb_val, bv16_cmin_comm]
        have hmax_eval : (evalDag dag' xs)[dag.length + 1]?.getD 0#16 =
            cmax BitVec.toNat (cur[i]'(by omega)) (cur[j]'(by omega)) := by
          rw [evalDag_cmax dag' xs hmax_nd (by omega) (by omega),
            hpref _ (by omega), hpref _ (by omega)]
          by_cases hab : a ≤ b
          · simp [Nat.min_eq_left hab, Nat.max_eq_right hab, ha_val, hb_val]
          · simp [Nat.min_eq_right (Nat.le_of_not_le hab),
              Nat.max_eq_left (Nat.le_of_not_le hab), ha_val, hb_val, bv16_cmax_comm]
        apply List.ext_getElem
        · simp [wires', hwlen, cswapAt_length, hclen]
        · intro k hk1 hk2
          simp only [List.getElem_map]
          have hkn : k < n := by simp [wires', hwlen] at hk1; exact hk1
          simp only [cswapAt, show i < cur.length by omega, show j < cur.length by omega, ↓reduceDIte]
          by_cases hkj : k = j
          · subst hkj
            simp only [wires', List.getElem_set_self, hmax_eval, cmax]
            split
            · rw [listSwap_getElem cur (by omega) (by omega) (by omega)]; simp
            · rfl
          · by_cases hki : k = i
            · subst hki
              simp only [wires', List.getElem_set_ne (Ne.symm hkj), List.getElem_set_self, hmin_eval, cmin]
              split
              · rw [listSwap_getElem cur (by omega) (by omega) (by omega)]; simp [hkj]
              · rfl
            · simp only [wires', List.getElem_set_ne (Ne.symm hkj), List.getElem_set_ne (Ne.symm hki)]
              rw [hpref _ (hwb _ (List.getElem_mem _))]
              have hvalk : (evalDag dag xs)[wires[k]'(by omega)]?.getD 0#16 = cur[k]'(by omega) := by
                have := congrArg (fun l => l[k]?) hmap
                rw [List.getElem?_map, List.getElem?_eq_getElem (by omega),
                  List.getElem?_eq_getElem (show k < cur.length by omega)] at this
                simpa using this
              rw [hvalk]
              split
              · rw [listSwap_getElem cur (by omega) (by omega) (by omega)]; simp [hkj, hki]
              · rfl

private inductive SVal where
  | param (idx : Nat)
  | baseOff (off : Nat)
  | const64 (v : BitVec 64)
  | elem16 (id : Nat)
  | elem32 (id : Nat)
  | pair32 (lo hi : Nat)
  | cmpUgt (a b : Nat)
  | cmpUlt (a b : Nat)
  deriving DecidableEq, Repr

private def findNode (dag : List NetNode) (nd : NetNode) : Option Nat :=
  dag.findIdx? (· == nd)

private theorem findNode_spec {dag : List NetNode} {nd : NetNode} {id : Nat}
    (h : findNode dag nd = some id) : dag[id]? = some nd := by
  unfold findNode at h
  have ⟨hlt, hpred, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  rw [List.getElem?_eq_getElem hlt, beq_iff_eq.mp hpred]

private def simNetStep (dag : List NetNode) (st : List SVal × List Nat) (op : Op) :
    Option (List SVal × List Nat) :=
  let (env, mem) := st
  match op with
  | .pure (.const .w64 v) [] => some (.const64 v :: env, mem)
  | .pure (.bin .add .w64) [a, b] =>
      match env[a]?, env[b]? with
      | some (.baseOff off), some (.const64 v) => some (.baseOff (off + v.toNat) :: env, mem)
      | some (.const64 v), some (.baseOff off) => some (.baseOff (off + v.toNat) :: env, mem)
      | _, _ => none
  | .load .w16 a =>
      match env[a]? with
      | some (.baseOff off) =>
          if off % 2 == 0 && off / 2 < mem.length then
            some (.elem16 (mem[off / 2]?.getD 0) :: env, mem)
          else none
      | _ => none
  | .pure (.zext .w16 .w32) [a] =>
      match env[a]? with
      | some (.elem16 id) => some (.elem32 id :: env, mem)
      | _ => none
  | .pure (.trunc .w32 .w16) [a] =>
      match env[a]? with
      | some (.elem32 id) => some (.elem16 id :: env, mem)
      | _ => none
  | .pure (.cmp .ugt .w32) [a, b] =>
      match env[a]?, env[b]? with
      | some (.elem32 ia), some (.elem32 ib) => some (.cmpUgt ia ib :: env, mem)
      | _, _ => none
  | .pure (.cmp .ult .w32) [a, b] =>
      match env[a]?, env[b]? with
      | some (.elem32 ia), some (.elem32 ib) => some (.cmpUlt ia ib :: env, mem)
      | _, _ => none
  | .pure (.select (.int .w32)) [c, t, f] =>
      match env[c]?, env[t]?, env[f]? with
      | some (.cmpUgt ia ib), some (.elem32 it), some (.elem32 if_) =>
          if ia == it && ib == if_ then
            (findNode dag (.cmax (min ia ib) (max ia ib))).map fun id => (.elem32 id :: env, mem)
          else if ia == if_ && ib == it then
            (findNode dag (.cmin (min ia ib) (max ia ib))).map fun id => (.elem32 id :: env, mem)
          else none
      | some (.cmpUlt ia ib), some (.elem32 it), some (.elem32 if_) =>
          if ia == it && ib == if_ then
            (findNode dag (.cmin (min ia ib) (max ia ib))).map fun id => (.elem32 id :: env, mem)
          else if ia == if_ && ib == it then
            (findNode dag (.cmax (min ia ib) (max ia ib))).map fun id => (.elem32 id :: env, mem)
          else none
      | _, _, _ => none
  | .pure (.insertBits .w32 16 16) [a, b] =>
      match env[a]?, env[b]? with
      | some (.elem32 lo), some (.elem32 hi) => some (.pair32 lo hi :: env, mem)
      | _, _ => none
  | .store .w16 a v =>
      match env[a]?, env[v]? with
      | some (.baseOff off), some (.elem16 id) =>
          if off % 2 == 0 && off / 2 < mem.length then
            some (env, mem.set (off / 2) id)
          else none
      | _, _ => none
  | .store .w32 a v =>
      match env[a]?, env[v]? with
      | some (.baseOff off), some (.pair32 lo hi) =>
          if off % 2 == 0 && off / 2 + 1 < mem.length then
            some (env, (mem.set (off / 2) lo).set (off / 2 + 1) hi)
          else none
      | _, _ => none
  | _ => none

private def simNetOps (dag : List NetNode) :
    List Op → List SVal × List Nat → Option (List SVal × List Nat)
  | [], st => some st
  | op :: rest, st =>
      match simNetStep dag st op with
      | some st' => simNetOps dag rest st'
      | none => none

private def svalEval (dagVals : List (BitVec 16)) (base : BitVec 64) (params : List Val) :
    SVal → Val
  | .param i => params[i]?.getD (.int .w64 0#64)
  | .baseOff off => .int .w64 (base + BitVec.ofNat 64 off)
  | .const64 c => .int .w64 c
  | .elem16 id => .int .w16 (dagVals[id]?.getD 0#16)
  | .elem32 id => .int .w32 (BitVec.zeroExtend 32 (dagVals[id]?.getD 0#16))
  | .pair32 lo hi =>
      .int .w32
        ((BitVec.zeroExtend 32 (dagVals[lo]?.getD 0#16) &&& ~~~((BitVec.allOnes 32 >>> 16) <<< 16)) |||
          ((BitVec.zeroExtend 32 (dagVals[hi]?.getD 0#16) &&& (BitVec.allOnes 32 >>> 16)) <<< 16))
  | .cmpUgt ia ib =>
      .bool (BitVec.ult (BitVec.zeroExtend 32 (dagVals[ib]?.getD 0#16))
        (BitVec.zeroExtend 32 (dagVals[ia]?.getD 0#16)))
  | .cmpUlt ia ib =>
      .bool (BitVec.ult (BitVec.zeroExtend 32 (dagVals[ia]?.getD 0#16))
        (BitVec.zeroExtend 32 (dagVals[ib]?.getD 0#16)))

private def MemMatches (dagVals xs0 cur : List (BitVec 16)) (mem : List Nat) : Prop :=
  cur.length = xs0.length ∧
  cur.drop mem.length = xs0.drop mem.length ∧
  ∀ i, i < mem.length → cur[i]?.getD 0#16 = dagVals[mem[i]?.getD 0]?.getD 0#16

private theorem envGet_map_svalEval {dagVals : List (BitVec 16)} {base : BitVec 64}
    {params : List Val} {senv : List SVal} {a : VarId} {sv : SVal}
    (h : senv[a]? = some sv) :
    envGet (senv.map (svalEval dagVals base params)) a = svalEval dagVals base params sv := by
  simp [envGet, List.getElem?_map, h]

private theorem evalCorePureOp_bin_add64 (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls x y : BitVec 64) :
    evalCorePureOp symAddr ab tls (.bin .add .w64) [.int .w64 x, .int .w64 y] =
      .int .w64 (x + y) := rfl

private theorem evalCorePureOp_select32 (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls : BitVec 64) (b : Bool) (t f : BitVec 32) :
    evalCorePureOp symAddr ab tls (.select (.int .w32)) [.bool b, .int .w32 t, .int .w32 f] =
      .int .w32 (if b then t else f) := by
  cases b <;> rfl

private theorem simNetStep_sound (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (dag : List NetNode) (hwf : dagWf dag = true)
    (n : Nat) (xs0 : List (BitVec 16)) (base : BitVec 64) (params : List Val)
    (hn : n ≤ xs0.length) (hBound : 2 * xs0.length ≤ 2 ^ 64)
    {op : Op} {senv senv' : List SVal} {mem mem' : List Nat} {cur : List (BitVec 16)}
    (hmlen : mem.length = n)
    (hStep : simNetStep dag (senv, mem) op = some (senv', mem'))
    (hMem : MemMatches (evalDag dag (xs0.take n)) xs0 cur mem)
    {rest : List PromotedOp} {regs : RegEnv} {k : List Val → RegEnv → FuncM StepOutcome}
    {Q : StepOutcome → BufMem → Prop}
    (hCont : ∀ cur', mem'.length = n →
      MemMatches (evalDag dag (xs0.take n)) xs0 cur' mem' →
      BufFuncMReaches [BufCell.init base .full (u16ListBytes cur')]
        (evalPromotedOps symAddr ab tls rest
          (senv'.map (svalEval (evalDag dag (xs0.take n)) base params)) regs k) Q) :
    BufFuncMReaches [BufCell.init base .full (u16ListBytes cur)]
      (evalPromotedOps symAddr ab tls (.orig op :: rest)
        (senv.map (svalEval (evalDag dag (xs0.take n)) base params)) regs k) Q := by
  have hcurLen : cur.length = xs0.length := hMem.1
  have hcurBound : 2 * cur.length ≤ 2 ^ 64 := by omega
  cases op with
  | pure cpop argVars =>
      cases cpop with
      | const w v =>
          cases w <;> cases argVars <;> simp [simNetStep] at hStep
          rcases hStep with ⟨rfl, rfl⟩
          exact hCont cur hmlen hMem
      | bin bop w =>
          cases bop <;> cases w <;> simp [simNetStep] at hStep
          rcases argVars with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hStep
          cases ha : senv[a]? <;> cases hb : senv[b]? <;> simp [ha, hb] at hStep
          rename_i sva svb
          cases sva <;> cases svb <;> simp at hStep
          · rename_i off c
            rcases hStep with ⟨rfl, rfl⟩
            have hadd : base + BitVec.ofNat 64 off + c = base + BitVec.ofNat 64 (off + c.toNat) := by
              rw [BitVec.add_assoc]; congr 1
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]
            simpa [evalPromotedOps, envGetList, envGet, List.getElem?_map, ha, hb,
              svalEval, evalCorePureOp, evalBinOp, Val.asInt, hadd] using hCont cur hmlen hMem
          · rename_i c off
            rcases hStep with ⟨rfl, rfl⟩
            have hadd : c + (base + BitVec.ofNat 64 off) = base + BitVec.ofNat 64 (off + c.toNat) := by
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_add, Nat.add_comm, Nat.add_left_comm]
            simpa [evalPromotedOps, envGetList, envGet, List.getElem?_map, ha, hb,
              svalEval, evalCorePureOp, evalBinOp, Val.asInt, hadd] using hCont cur hmlen hMem
      | zext w1 w2 =>
          cases w1 <;> cases w2 <;> simp [simNetStep] at hStep
          rcases argVars with _ | ⟨a, _ | _⟩ <;> simp at hStep
          cases ha : senv[a]? <;> simp [ha] at hStep
          rename_i sva; cases sva <;> simp at hStep
          rcases hStep with ⟨rfl, rfl⟩
          simpa [evalPromotedOps, envGetList, envGet, List.getElem?_map, ha,
            svalEval, evalCorePureOp, Val.asInt] using hCont cur hmlen hMem
      | trunc w1 w2 =>
          cases w1 <;> cases w2 <;> simp [simNetStep] at hStep
          rcases argVars with _ | ⟨a, _ | _⟩ <;> simp at hStep
          cases ha : senv[a]? <;> simp [ha] at hStep
          rename_i sva; cases sva <;> simp at hStep
          rcases hStep with ⟨rfl, rfl⟩
          have htr : BitVec.truncate 16
              (BitVec.zeroExtend 32 ((evalDag dag (xs0.take n))[‹Nat›]?.getD 0#16)) =
              (evalDag dag (xs0.take n))[‹Nat›]?.getD 0#16 := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, BitVec.truncate]
          simpa [evalPromotedOps, envGetList, envGet, List.getElem?_map, ha,
            svalEval, evalCorePureOp, Val.asInt, htr] using hCont cur hmlen hMem
      | cmp pred w =>
          cases pred <;> cases w <;> simp [simNetStep] at hStep
          · rcases argVars with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hStep
            cases ha : senv[a]? <;> cases hb : senv[b]? <;> simp [ha, hb] at hStep
            rename_i sva svb; cases sva <;> cases svb <;> simp at hStep
            rcases hStep with ⟨rfl, rfl⟩
            simpa [evalPromotedOps, envGetList, envGet, List.getElem?_map, ha, hb,
              svalEval, evalCorePureOp, evalCmpPred, Val.asInt] using hCont cur hmlen hMem
          · rcases argVars with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hStep
            cases ha : senv[a]? <;> cases hb : senv[b]? <;> simp [ha, hb] at hStep
            rename_i sva svb; cases sva <;> cases svb <;> simp at hStep
            rcases hStep with ⟨rfl, rfl⟩
            simpa [evalPromotedOps, envGetList, envGet, List.getElem?_map, ha, hb,
              svalEval, evalCorePureOp, evalCmpPred, Val.asInt] using hCont cur hmlen hMem
      | select ty =>
          cases ty with
          | int w =>
              cases w <;> simp [simNetStep] at hStep
              rcases argVars with _ | ⟨c, _ | ⟨t, _ | ⟨f, _ | _⟩⟩⟩ <;> simp at hStep
              cases hc : senv[c]? <;> cases ht : senv[t]? <;> cases hf : senv[f]? <;>
                simp [hc, ht, hf] at hStep
              rename_i svc svt svf
              cases svc <;> cases svt <;> cases svf <;> simp at hStep
              · rename_i ia ib it if_
                split at hStep
                · rename_i heq
                  rcases heq with ⟨rfl, rfl⟩
                  cases hfn : findNode dag (.cmax (min ia ib) (max ia ib)) with
                  | none => simp [hfn] at hStep
                  | some id =>
                      simp [hfn] at hStep; rcases hStep with ⟨rfl, rfl⟩
                      have hnd := findNode_spec hfn
                      have ⟨hlo, hhi⟩ := dagWf_getElem hwf hnd
                      have hev : (evalDag dag (xs0.take n))[id]?.getD 0#16 =
                          cmax BitVec.toNat ((evalDag dag (xs0.take n))[ia]?.getD 0#16)
                            ((evalDag dag (xs0.take n))[ib]?.getD 0#16) := by
                        rw [evalDag_cmax dag (xs0.take n) hnd hlo hhi]
                        by_cases hle : ia ≤ ib
                        · simp [Nat.min_eq_left hle, Nat.max_eq_right hle]
                        · simp [Nat.min_eq_right (Nat.le_of_not_le hle),
                            Nat.max_eq_left (Nat.le_of_not_le hle), bv16_cmax_comm]
                      have hsel := bv32_zext16_ugt_select
                        ((evalDag dag (xs0.take n))[ia]?.getD 0#16)
                        ((evalDag dag (xs0.take n))[ib]?.getD 0#16)
                      have hcond := hCont cur hmlen hMem
                      simp only [evalPromotedOps, envGetList, List.map_cons, List.map_nil,
                        envGet_map_svalEval hc, envGet_map_svalEval ht, envGet_map_svalEval hf,
                        svalEval, evalCorePureOp_select32, hsel, ← hev]
                      simpa [List.map_cons, svalEval] using hcond
                · split at hStep
                  · rename_i heq
                    rcases heq with ⟨rfl, rfl⟩
                    cases hfn : findNode dag (.cmin (min ia ib) (max ia ib)) with
                    | none => simp [hfn] at hStep
                    | some id =>
                        simp [hfn] at hStep; rcases hStep with ⟨rfl, rfl⟩
                        have hnd := findNode_spec hfn
                        have ⟨hlo, hhi⟩ := dagWf_getElem hwf hnd
                        have hev : (evalDag dag (xs0.take n))[id]?.getD 0#16 =
                            cmin BitVec.toNat ((evalDag dag (xs0.take n))[ia]?.getD 0#16)
                              ((evalDag dag (xs0.take n))[ib]?.getD 0#16) := by
                          rw [evalDag_cmin dag (xs0.take n) hnd hlo hhi]
                          by_cases hle : ia ≤ ib
                          · simp [Nat.min_eq_left hle, Nat.max_eq_right hle]
                          · simp [Nat.min_eq_right (Nat.le_of_not_le hle),
                              Nat.max_eq_left (Nat.le_of_not_le hle), bv16_cmin_comm]
                        have hsel := bv32_zext16_ugt_select_swap
                          ((evalDag dag (xs0.take n))[ia]?.getD 0#16)
                          ((evalDag dag (xs0.take n))[ib]?.getD 0#16)
                        have hcond := hCont cur hmlen hMem
                        simp only [evalPromotedOps, envGetList, List.map_cons, List.map_nil,
                          envGet_map_svalEval hc, envGet_map_svalEval ht, envGet_map_svalEval hf,
                          svalEval, evalCorePureOp_select32, hsel, ← hev]
                        simpa [List.map_cons, svalEval] using hcond
                  · simp at hStep
              · rename_i ia ib it if_
                split at hStep
                · rename_i heq
                  rcases heq with ⟨rfl, rfl⟩
                  cases hfn : findNode dag (.cmin (min ia ib) (max ia ib)) with
                  | none => simp [hfn] at hStep
                  | some id =>
                      simp [hfn] at hStep; rcases hStep with ⟨rfl, rfl⟩
                      have hnd := findNode_spec hfn
                      have ⟨hlo, hhi⟩ := dagWf_getElem hwf hnd
                      have hev : (evalDag dag (xs0.take n))[id]?.getD 0#16 =
                          cmin BitVec.toNat ((evalDag dag (xs0.take n))[ia]?.getD 0#16)
                            ((evalDag dag (xs0.take n))[ib]?.getD 0#16) := by
                        rw [evalDag_cmin dag (xs0.take n) hnd hlo hhi]
                        by_cases hle : ia ≤ ib
                        · simp [Nat.min_eq_left hle, Nat.max_eq_right hle]
                        · simp [Nat.min_eq_right (Nat.le_of_not_le hle),
                            Nat.max_eq_left (Nat.le_of_not_le hle), bv16_cmin_comm]
                      have hsel := bv32_zext16_ult_select
                        ((evalDag dag (xs0.take n))[ia]?.getD 0#16)
                        ((evalDag dag (xs0.take n))[ib]?.getD 0#16)
                      have hcond := hCont cur hmlen hMem
                      simp only [evalPromotedOps, envGetList, List.map_cons, List.map_nil,
                        envGet_map_svalEval hc, envGet_map_svalEval ht, envGet_map_svalEval hf,
                        svalEval, evalCorePureOp_select32, hsel, ← hev]
                      simpa [List.map_cons, svalEval] using hcond
                · split at hStep
                  · rename_i heq
                    rcases heq with ⟨rfl, rfl⟩
                    cases hfn : findNode dag (.cmax (min ia ib) (max ia ib)) with
                    | none => simp [hfn] at hStep
                    | some id =>
                        simp [hfn] at hStep; rcases hStep with ⟨rfl, rfl⟩
                        have hnd := findNode_spec hfn
                        have ⟨hlo, hhi⟩ := dagWf_getElem hwf hnd
                        have hev : (evalDag dag (xs0.take n))[id]?.getD 0#16 =
                            cmax BitVec.toNat ((evalDag dag (xs0.take n))[ia]?.getD 0#16)
                              ((evalDag dag (xs0.take n))[ib]?.getD 0#16) := by
                          rw [evalDag_cmax dag (xs0.take n) hnd hlo hhi]
                          by_cases hle : ia ≤ ib
                          · simp [Nat.min_eq_left hle, Nat.max_eq_right hle]
                          · simp [Nat.min_eq_right (Nat.le_of_not_le hle),
                              Nat.max_eq_left (Nat.le_of_not_le hle), bv16_cmax_comm]
                        have hsel := bv32_zext16_ult_select_swap
                          ((evalDag dag (xs0.take n))[ia]?.getD 0#16)
                          ((evalDag dag (xs0.take n))[ib]?.getD 0#16)
                        have hcond := hCont cur hmlen hMem
                        simp only [evalPromotedOps, envGetList, List.map_cons, List.map_nil,
                          envGet_map_svalEval hc, envGet_map_svalEval ht, envGet_map_svalEval hf,
                          svalEval, evalCorePureOp_select32, hsel, ← hev]
                        simpa [List.map_cons, svalEval] using hcond
                  · simp at hStep
          | _ => simp [simNetStep] at hStep
      | insertBits w s l =>
          cases w <;> simp [simNetStep] at hStep
          by_cases hsl : s = 16 ∧ l = 16
          · rcases hsl with ⟨rfl, rfl⟩
            rcases argVars with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hStep
            cases ha : senv[a]? <;> cases hb : senv[b]? <;> simp [ha, hb] at hStep
            rename_i sva svb; cases sva <;> cases svb <;> simp at hStep
            rcases hStep with ⟨rfl, rfl⟩
            have hIB : ∀ (x y : BitVec 32),
                evalCorePureOp symAddr ab tls (.insertBits .w32 16 16) [.int .w32 x, .int .w32 y] =
                  .int .w32 ((x &&& ~~~((BitVec.allOnes 32 >>> 16) <<< 16)) |||
                    ((y &&& (BitVec.allOnes 32 >>> 16)) <<< 16)) := fun _ _ => rfl
            simp only [evalPromotedOps, envGetList, List.map_cons, List.map_nil,
              envGet_map_svalEval ha, envGet_map_svalEval hb, svalEval, hIB]
            simpa [List.map_cons, svalEval] using hCont cur hmlen hMem
          · cases s with
            | zero => simp at hStep
            | succ s' => split at hStep <;> simp_all
      | _ => simp [simNetStep] at hStep
  | load w a =>
      cases w <;> simp [simNetStep] at hStep
      cases ha : senv[a]? <;> simp [ha] at hStep
      rename_i sva; cases sva <;> simp at hStep
      rename_i off
      rcases hStep with ⟨⟨hmod', hlt'⟩, rfl, rfl⟩
      have hoff : off = 2 * (off / 2) := by omega
      have hRd := bufCell_read_u16List_addr base (base + BitVec.ofNat 64 off) .full cur
        (i := off / 2) (by congr 2) (by omega) hcurBound
      have hval : cur[off / 2]'(by omega) =
          (evalDag dag (xs0.take n))[mem[off / 2]?.getD 0]?.getD 0#16 := by
        have := hMem.2.2 (off / 2) hlt'
        simpa [List.getElem?_eq_getElem (show off / 2 < cur.length by omega)] using this
      simp only [evalPromotedOps, envGet_map_svalEval ha, svalEval, Val.as64]
      refine BufFuncMReaches.load_at (idx := 0) rfl hRd ?_
      simpa [hval, svalEval] using hCont cur hmlen hMem
  | store w a v =>
      cases w <;> simp [simNetStep] at hStep
      · cases ha : senv[a]? <;> cases hv : senv[v]? <;> simp [ha, hv] at hStep
        rename_i sva svv; cases sva <;> cases svv <;> simp at hStep
        rename_i off id
        rcases hStep with ⟨⟨hmod', hlt'⟩, rfl, rfl⟩
        have hoff : off = 2 * (off / 2) := by omega
        have hWr := bufCell_write_u16List_addr base (base + BitVec.ofNat 64 off) cur
          (i := off / 2) ((evalDag dag (xs0.take n))[id]?.getD 0#16)
          (by congr 2) (by omega) hcurBound
        simp only [evalPromotedOps, envGet_map_svalEval ha, envGet_map_svalEval hv, svalEval,
          Val.as64]
        refine BufFuncMReaches.store_at (idx := 0) rfl hWr ?_
        simp only [BufMem.replaceAt_singleton_zero]
        refine hCont (cur.set (off / 2) ((evalDag dag (xs0.take n))[id]?.getD 0#16))
          (by simp [hmlen]) ?_
        refine ⟨by simp [hcurLen], ?_, ?_⟩
        · rw [List.length_set]
          apply List.ext_getElem
          · simp [hcurLen]
          · intro j hj1 hj2
            simp only [List.getElem_drop, List.getElem_set_ne (show off / 2 ≠ mem.length + j by omega)]
            have := congrArg (fun l => l[j]?) hMem.2.1
            rw [List.getElem?_eq_getElem (by simpa [List.length_drop, hcurLen] using hj2),
              List.getElem?_eq_getElem hj2] at this
            simpa [List.getElem_drop] using this
        · intro i hi
          rw [List.length_set] at hi
          by_cases hieq : i = off / 2
          · subst hieq
            simp [List.getElem?_eq_getElem (show off / 2 < (cur.set (off / 2) _).length by simp; omega),
              List.getElem?_eq_getElem (show off / 2 < (mem.set (off / 2) id).length by simp; omega)]
          · simp only [List.getElem?_set_ne (Ne.symm hieq)]
            exact hMem.2.2 i hi
      · cases ha : senv[a]? <;> cases hv : senv[v]? <;> simp [ha, hv] at hStep
        rename_i sva svv; cases sva <;> cases svv <;> simp at hStep
        rename_i off lo hi
        rcases hStep with ⟨⟨hmod', hlt'⟩, rfl, rfl⟩
        have hoff : off = 2 * (off / 2) := by omega
        have hWr := bufCell_write_u16List_pair base (base + BitVec.ofNat 64 off) cur
          (i := off / 2) ((evalDag dag (xs0.take n))[lo]?.getD 0#16)
          ((evalDag dag (xs0.take n))[hi]?.getD 0#16) (by congr 2) (by omega) hcurBound
        simp only [evalPromotedOps, envGet_map_svalEval ha, envGet_map_svalEval hv, svalEval,
          Val.as64]
        refine BufFuncMReaches.store_at (idx := 0) rfl hWr ?_
        simp only [BufMem.replaceAt_singleton_zero]
        refine hCont
          ((cur.set (off / 2) ((evalDag dag (xs0.take n))[lo]?.getD 0#16)).set (off / 2 + 1)
            ((evalDag dag (xs0.take n))[hi]?.getD 0#16))
          (by simp [hmlen]) ?_
        refine ⟨by simp [hcurLen], ?_, ?_⟩
        · simp only [List.length_set]
          apply List.ext_getElem
          · simp [hcurLen]
          · intro j hj1 hj2
            simp only [List.getElem_drop,
              List.getElem_set_ne (show off / 2 + 1 ≠ mem.length + j by omega),
              List.getElem_set_ne (show off / 2 ≠ mem.length + j by omega)]
            have := congrArg (fun l => l[j]?) hMem.2.1
            rw [List.getElem?_eq_getElem (by simpa [List.length_drop, hcurLen] using hj2),
              List.getElem?_eq_getElem hj2] at this
            simpa [List.getElem_drop] using this
        · intro i hi'
          simp only [List.length_set] at hi'
          by_cases h1 : i = off / 2 + 1
          · subst h1
            simp [List.getElem?_eq_getElem (show off / 2 + 1 < ((cur.set _ _).set _ _).length by simp; omega),
              List.getElem?_eq_getElem (show off / 2 + 1 < ((mem.set _ _).set _ _).length by simp; omega)]
          · by_cases h0 : i = off / 2
            · subst h0
              simp only [List.getElem?_set_ne (Ne.symm h1)]
              simp [List.getElem?_eq_getElem (show off / 2 < (cur.set _ _).length by simp; omega),
                List.getElem?_eq_getElem (show off / 2 < (mem.set _ _).length by simp; omega)]
            · simp only [List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (Ne.symm h0)]
              exact hMem.2.2 i hi'
  | _ => simp [simNetStep] at hStep

private theorem simNetOps_sound (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (dag : List NetNode) (hwf : dagWf dag = true)
    (n : Nat) (xs0 : List (BitVec 16)) (base : BitVec 64) (params : List Val)
    (hn : n ≤ xs0.length) (hBound : 2 * xs0.length ≤ 2 ^ 64) :
    ∀ (ops : List Op) (senv senv' : List SVal) (mem mem' : List Nat) (cur : List (BitVec 16)),
      mem.length = n →
      simNetOps dag ops (senv, mem) = some (senv', mem') →
      MemMatches (evalDag dag (xs0.take n)) xs0 cur mem →
      ∀ (regs : RegEnv) (k : List Val → RegEnv → FuncM StepOutcome) (Q : StepOutcome → BufMem → Prop),
        (∀ cur', mem'.length = n →
          MemMatches (evalDag dag (xs0.take n)) xs0 cur' mem' →
          BufFuncMReaches [BufCell.init base .full (u16ListBytes cur')]
            (k (senv'.map (svalEval (evalDag dag (xs0.take n)) base params)) regs) Q) →
        BufFuncMReaches [BufCell.init base .full (u16ListBytes cur)]
          (evalPromotedOps symAddr ab tls (ops.map PromotedOp.orig)
            (senv.map (svalEval (evalDag dag (xs0.take n)) base params)) regs k) Q := by
  intro ops
  induction ops with
  | nil =>
      intro senv senv' mem mem' cur hmlen hSim hMem regs k Q hCont
      simp only [simNetOps, Option.some.injEq, Prod.mk.injEq] at hSim
      rcases hSim with ⟨rfl, rfl⟩
      exact hCont cur hmlen hMem
  | cons op rest ih =>
      intro senv senv' mem mem' cur hmlen hSim hMem regs k Q hCont
      simp only [simNetOps] at hSim
      cases h1 : simNetStep dag (senv, mem) op with
      | none => simp [h1] at hSim
      | some st1 =>
          rcases st1 with ⟨senv1, mem1⟩
          simp only [h1] at hSim
          simp only [List.map_cons]
          refine simNetStep_sound symAddr ab tls dag hwf n xs0 base params hn hBound hmlen h1 hMem ?_
          intro cur1 hlen1 hMem1
          exact ih senv1 senv' mem1 mem' cur1 hlen1 hSim hMem1 regs k Q hCont

private def checkNetBlock (fn : V4Fn) (blkId n nParams : Nat) (pairs : List (Nat × Nat))
    (baseParamIdx targetBlk : Nat) (expectedArgs : List SVal) : Bool :=
  let (dag, expMem) := buildNetDag n pairs
  if !dagWf dag then false
  else
    match fn.blocks[blkId]? with
    | none => false
    | some blk =>
        if blk.params.length != nParams then false
        else
          let initEnv := ((List.range blk.params.length).map fun i =>
            if i == baseParamIdx then SVal.baseOff 0 else SVal.param i).reverse
          match simNetOps dag blk.ops (initEnv, List.range n) with
          | none => false
          | some (outEnv, outMem) =>
              outMem == expMem &&
              match blk.term with
              | .br tgt argVars =>
                  tgt == targetBlk &&
                  argVars.map (fun v => outEnv[v]?.getD (.const64 0#64)) == expectedArgs
              | _ => false

private theorem checkNetBlock_blk4 :
    checkNetBlock quicksortU16_l2 4 13 6 sort13Pairs 2 8
      [.param 0, .param 1, .baseOff 0, .param 3, .const64 13#64, .param 4, .param 5] = true := by
  decide +kernel

private theorem checkNetBlock_blk6 :
    checkNetBlock quicksortU16_l2 6 9 6 sort9Pairs 2 8
      [.param 0, .param 1, .baseOff 0, .param 3, .const64 9#64, .param 4, .param 5] = true := by
  decide +kernel

private theorem bufReaches_of_checkNetBlock
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {fn : V4Fn} {blkId n nParams : Nat} {pairs : List (Nat × Nat)}
    {baseParamIdx targetBlk : Nat} {expectedArgs : List SVal}
    (hCheck : checkNetBlock fn blkId n nParams pairs baseParamIdx targetBlk expectedArgs = true)
    (hin : ∀ p ∈ pairs, p.1 < n ∧ p.2 < n)
    {base : BitVec 64} {params : List Val} {xs : List (BitVec 16)} {rs : RegEnv}
    (hBase : params[baseParamIdx]? = some (.int .w64 base))
    (hParamLen : params.length = nParams)
    (hn : n ≤ xs.length) (hBound : 2 * xs.length ≤ 2 ^ 64)
    (hNext :
      let ys := applyCompNet BitVec.toNat pairs (xs.take n) ++ xs.drop n
      ∀ dv : List (BitVec 16),
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop targetBlk
        (expectedArgs.map (svalEval dv base params))
        rs [BufCell.init base .full (u16ListBytes ys)]) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop blkId params rs
      [BufCell.init base .full (u16ListBytes xs)] := by
  unfold checkNetBlock at hCheck
  rcases hdag : buildNetDag n pairs with ⟨dag, expMem⟩
  rw [hdag] at hCheck
  cases hwf : dagWf dag with
  | false => simp [hwf] at hCheck
  | true =>
      simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCheck
      cases hBlk : fn.blocks[blkId]? with
      | none => simp [hBlk] at hCheck
      | some blk =>
          simp only [hBlk] at hCheck
          have hPLenEq : blk.params.length = nParams := by
            by_cases h : blk.params.length = nParams
            · exact h
            · simp [bne_iff_ne, h] at hCheck
          simp only [hPLenEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hCheck
          let initEnv := ((List.range nParams).map fun i =>
            if i == baseParamIdx then SVal.baseOff 0 else SVal.param i).reverse
          cases hSim : simNetOps dag blk.ops (initEnv, List.range n) with
          | none =>
              dsimp only [initEnv] at hSim; rw [hSim] at hCheck; simp at hCheck
          | some res =>
              rcases res with ⟨outEnv, outMem⟩
              dsimp only [initEnv] at hSim; rw [hSim] at hCheck
              cases hTerm : blk.term with
              | br tgt argVars =>
                  simp only [hTerm, Bool.and_eq_true, beq_iff_eq] at hCheck
                  rcases hCheck with ⟨hMemEq, hTgtEq, hArgsEq⟩
                  subst hMemEq; subst hTgtEq
                  have hOps : (promoteBlock Mem2RegPlan.empty blkId blk).ops =
                      blk.ops.map PromotedOp.orig :=
                    promoteBlock_ops_empty Mem2RegPlan.empty blkId blk rfl rfl
                  refine BufReaches.step_blk_eq hBlk hOps ?_
                  have hInitMap : initEnv.map (svalEval (evalDag dag (xs.take n)) base params) =
                      params.reverse := by
                    simp only [initEnv, List.map_reverse, List.map_map]
                    apply congrArg List.reverse
                    apply List.ext_getElem
                    · simp [hParamLen]
                    · intro i h1 h2
                      simp only [List.getElem_map, Function.comp_apply, List.getElem_range]
                      by_cases hi : i = baseParamIdx
                      · subst hi
                        simp only [beq_self_eq_true, ↓reduceIte, svalEval, BitVec.add_zero]
                        have := List.getElem?_eq_getElem h2
                        rw [hBase] at this
                        exact Option.some.inj this
                      · have hne : (i == baseParamIdx) = false := beq_false_of_ne hi
                        simp only [hne, Bool.false_eq_true, ↓reduceIte, svalEval,
                          List.getElem?_eq_getElem h2, Option.getD_some]
                  have hInitMem : MemMatches (evalDag dag (xs.take n)) xs xs (List.range n) := by
                    refine ⟨rfl, rfl, ?_⟩
                    intro i hi
                    simp only [List.length_range] at hi
                    simp only [List.getElem?_range hi, Option.getD_some]
                    have hnd : dag[i]? = some (.inp i) := by
                      have hpref : ∀ (ps : List (Nat × Nat)) (d : List NetNode) (w : List Nat),
                          d[i]? = some (.inp i) →
                          (ps.foldl buildNetDagStep (d, w)).1[i]? = some (.inp i) := by
                        intro ps
                        induction ps with
                        | nil => intro d w h; exact h
                        | cons p rest ih =>
                            intro d w h
                            simp only [List.foldl_cons, buildNetDagStep]
                            apply ih
                            have hilt : i < d.length :=
                              Nat.lt_of_not_le fun hge => by rw [List.getElem?_eq_none hge] at h; cases h
                            rw [List.getElem?_append_left hilt]; exact h
                      have h0 : ((List.range n).map NetNode.inp)[i]? = some (.inp i) := by
                        rw [List.getElem?_map, List.getElem?_range hi]; rfl
                      have hdag1 : (buildNetDag n pairs).1 = dag := by rw [hdag]
                      rw [← hdag1]
                      exact hpref pairs ((List.range n).map NetNode.inp) (List.range n) h0
                    rw [evalDag_inp dag (xs.take n) hnd,
                      List.getElem?_take_of_lt hi]
                  rw [← hInitMap]
                  refine simNetOps_sound symAddr ab tls dag hwf n xs base params hn hBound
                    blk.ops initEnv outEnv (List.range n) outMem xs (List.length_range) hSim hInitMem
                    rs (fun env' regs' => evalPromotedTerm blk.term env' regs') _ ?_
                  intro cur' hlen' hMem'
                  have hCurEq : cur' = applyCompNet BitVec.toNat pairs (xs.take n) ++ xs.drop n := by
                    have hTakeLen : (xs.take n).length = n := by rw [List.length_take]; omega
                    have hEval := evalDag_buildNetDag n pairs hin (xs.take n) hTakeLen
                    rw [hdag] at hEval
                    have hTakeCur : cur'.take n = applyCompNet BitVec.toNat pairs (xs.take n) := by
                      rw [← hEval]
                      apply List.ext_getElem
                      · simp [List.length_take, hMem'.1, hlen']; omega
                      · intro i h1 h2
                        have hi : i < n := by simp [List.length_take, hMem'.1] at h1; omega
                        have hcur_i := hMem'.2.2 i (by omega)
                        simp only [List.getElem_take, List.getElem_map]
                        have hci : cur'[i]? = some (cur'[i]'(by rw [hMem'.1]; omega)) :=
                          List.getElem?_eq_getElem (by rw [hMem'.1]; omega)
                        have hmi : outMem[i]? = some (outMem[i]'(by omega)) :=
                          List.getElem?_eq_getElem (by omega)
                        simpa [hci, hmi] using hcur_i
                    rw [← List.take_append_drop n cur', hTakeCur]
                    have hDrop : cur'.drop n = xs.drop n := by simpa [hlen'] using hMem'.2.1
                    rw [hDrop]
                  rw [hCurEq, hTerm]
                  refine BufFuncMReaches.ret ?_
                  have hArgsVal :
                      envGetList (outEnv.map (svalEval (evalDag dag (xs.take n)) base params)) argVars =
                      expectedArgs.map (svalEval (evalDag dag (xs.take n)) base params) := by
                    simp only [envGetList, ← hArgsEq, List.map_map]
                    apply List.map_congr_left
                    intro v _
                    simp only [Function.comp_apply, envGet]
                    cases hv : outEnv[v]? <;> simp [hv, svalEval]
                  dsimp only
                  rw [hArgsVal]
                  exact hNext (evalDag dag (xs.take n))
              | _ => simp [hTerm] at hCheck

/-! ## Section 3: Insertion Sort & Subslice Sort (`blk 3 .. blk 21 → blk 10`) in `BufReaches` -/

private theorem bv64_add_two_mul_sub_two (base : BitVec 64) {k : Nat} (hk : 0 < k) :
    (base + BitVec.ofNat 64 (2 * k)) + 0xfffffffffffffffe#64 =
      base + BitVec.ofNat 64 (2 * (k - 1)) := by
  have h1 : BitVec.ofNat 64 (2 * k) = BitVec.ofNat 64 (2 * (k - 1)) + 2#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : 2 * k = 2 * (k - 1) + 2 := by omega
    rw [this]; omega
  rw [h1, BitVec.add_assoc, BitVec.add_assoc]
  have h2 : (2#64 : BitVec 64) + 0xfffffffffffffffe#64 = 0#64 := by decide
  rw [h2, BitVec.add_zero]

private theorem bv64_add_two_mul_sub_four (base : BitVec 64) {k : Nat} (hk : 2 ≤ k) :
    (base + BitVec.ofNat 64 (2 * k)) + 0xfffffffffffffffc#64 =
      base + BitVec.ofNat 64 (2 * (k - 2)) := by
  have h1 : BitVec.ofNat 64 (2 * k) = BitVec.ofNat 64 (2 * (k - 2)) + 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : 2 * k = 2 * (k - 2) + 4 := by omega
    rw [this]; omega
  rw [h1, BitVec.add_assoc, BitVec.add_assoc]
  have h2 : (4#64 : BitVec 64) + 0xfffffffffffffffc#64 = 0#64 := by decide
  rw [h2, BitVec.add_zero]

private theorem bv64_add_two_mul_add_two (base : BitVec 64) (k : Nat) :
    (base + BitVec.ofNat 64 (2 * k)) + 2#64 = base + BitVec.ofNat 64 (2 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv64_ofNat_two_mul_sub_two {k : Nat} (hk : 0 < k) (hhi : 2 * k < 2 ^ 64) :
    BitVec.ofNat 64 (2 * k) - 2#64 = BitVec.ofNat 64 (2 * (k - 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem bv64_ofNat_two_mul_add_two (k : Nat) :
    BitVec.ofNat 64 (2 * k) + 2#64 = BitVec.ofNat 64 (2 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv32_zext16_ule_iff (a b : BitVec 16) :
    BitVec.ule (BitVec.zeroExtend 32 a) (BitVec.zeroExtend 32 b) =
      decide (a.toNat ≤ b.toNat) := by
  simp only [BitVec.ule, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have ha : a.toNat % 2 ^ 32 = a.toNat := Nat.mod_eq_of_lt (by omega)
  have hb : b.toNat % 2 ^ 32 = b.toNat := Nat.mod_eq_of_lt (by omega)
  rw [ha, hb]

private theorem bv32_trunc64_zext16_ult_iff (a b : BitVec 16) :
    BitVec.ult (BitVec.truncate 32 (BitVec.zeroExtend 64 a)) (BitVec.zeroExtend 32 b) =
      decide (a.toNat < b.toNat) := by
  simp only [BitVec.ult, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have ha1 : a.toNat % 2 ^ 64 = a.toNat := Nat.mod_eq_of_lt (by omega)
  have ha2 : a.toNat % 2 ^ 32 = a.toNat := Nat.mod_eq_of_lt (by omega)
  have hb : b.toNat % 2 ^ 32 = b.toNat := Nat.mod_eq_of_lt (by omega)
  rw [ha1, ha2, hb]

private theorem bv16_trunc64_zext16 (a : BitVec 16) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 a) = a := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.zeroExtend]

private theorem bv64_add_ofNat_eq_iff (base : BitVec 64) {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (base + BitVec.ofNat 64 a == base + BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have hdiff : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
      have := congrArg (fun x => x - base) heq
      simpa using this
    have hto := congrArg BitVec.toNat hdiff
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hto
    exact h hto

/-- Inner shift-hole loop of `insertion_sort_shift_left` (`blk 19` → `blk 16`).
    Enters `blk 19` with hole at `h` (`1 ≤ h ≤ stop`), `prev = cur[h - 1]` with `x < prev`,
    and either `h = stop` (fresh from `blk 17`/`blk 18`) or `InsShiftHoleInv ... cur x h stop`.
    Exits cleanly to `blk 16` with `cur'` having `cur'.Perm xs0` and `SortedByKey (cur'.take (stop + 1))`. -/
private theorem insertionSort_inner_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (ptr lenV subPtr midV halfPtr : BitVec 64)
    (xs0 : List (BitVec 16)) (stop : Nat) (x : BitVec 16)
    (hLen : xs0.length < 33) (hStop : 0 < stop) (hStopLt : stop < xs0.length)
    (hAfter16 : ∀ ys : List (BitVec 16),
      ys.Perm xs0 → Driftsort.SortedByKey BitVec.toNat (ys.take (stop + 1)) →
      BufReaches (promoteFn quicksortU16_l2 Mem2RegPlan.empty) symAddr ab tls Stop 16
        [.int .w64 ptr, .int .w64 lenV, .int .w64 subPtr,
         .int .w64 (subPtr + BitVec.ofNat 64 (2 * xs0.length)),
         .int .w64 (BitVec.ofNat 64 (2 * stop)),
         .int .w64 (subPtr + BitVec.ofNat 64 (2 * stop)),
         .int .w64 midV, .int .w64 halfPtr]
        [] [BufCell.init subPtr .full (u16ListBytes ys)]) :
    ∀ (h : Nat) (cur : List (BitVec 16)) (prev : BitVec 16)
      (_hPos : 0 < h) (_hLe : h ≤ stop) (_hCurLen : cur.length = xs0.length),
      prev = cur[h - 1]'(by omega) →
      x.toNat < prev.toNat →
      InsShiftHoleInv BitVec.toNat xs0 (cur.set h prev) x (h - 1) stop →
      BufReaches (promoteFn quicksortU16_l2 Mem2RegPlan.empty) symAddr ab tls Stop 19
        [.int .w64 ptr, .int .w64 lenV, .int .w64 subPtr,
         .int .w64 (subPtr + BitVec.ofNat 64 (2 * xs0.length)),
         .int .w64 (BitVec.ofNat 64 (2 * stop)),
         .int .w64 (subPtr + BitVec.ofNat 64 (2 * stop)),
         .int .w64 (BitVec.zeroExtend 64 x),
         .int .w64 (BitVec.zeroExtend 64 prev),
         .int .w64 (BitVec.ofNat 64 (2 * h)),
         .int .w64 midV, .int .w64 halfPtr]
        [] [BufCell.init subPtr .full (u16ListBytes cur)] := by
  intro h
  induction h with
  | zero => intro _ _ h0; omega
  | succ k ih =>
      intro cur prev _ hkLe hCurLen hPrev hLt hInv'
      have hCurBound : 2 * cur.length ≤ 2 ^ 64 := by omega
      -- Step blk 19: stores `prev` at `subPtr + 2 * (k + 1)`
      buf_enter
      buf_pure
      buf_store 0
      · exact bufCell_write_u16List_addr subPtr (subPtr + BitVec.ofNat 64 (2 * (k + 1))) cur
          (i := k + 1) prev rfl (by omega) hCurBound
      buf_branch
      · -- k = 0: hole reached 0 → blk 14 → blk 15 (store x at subPtr) → blk 16
        rename_i hEq2
        have hk0 : k = 0 := by
          have := congrArg BitVec.toNat (beq_iff_eq.mp hEq2)
          simp only [BitVec.toNat_ofNat] at this; omega
        subst hk0
        buf_enter; buf_pure
        buf_enter; buf_pure
        buf_store 0
        · exact bufCell_write_u16List_addr subPtr subPtr (cur.set 1 prev)
            (i := 0) x (by simp) (by simp; omega) (by simp; omega)
        buf_br
        have hFin := insShiftHole_finish hInv' (Or.inl rfl)
        exact hAfter16 ((cur.set 1 prev).set 0 x) hFin.1 hFin.2
      · -- k > 0: blk 20 loads cur'[k - 1] at (subPtr + 2*(k+1)) - 4 = subPtr + 2*(k-1)
        rename_i hNe2
        have hkPos : 0 < k := by
          cases k with
          | zero => simp at hNe2
          | succ _ => omega
        buf_enter; buf_pure
        buf_load 0
        · exact bufCell_read_u16List_addr subPtr
            ((subPtr + BitVec.ofNat 64 (2 * (k + 1))) + 0xfffffffffffffffc#64) .full
            (cur.set (k + 1) prev) (i := k - 1)
            (bv64_add_two_mul_sub_four subPtr (k := k + 1) (by omega))
            (by simp; omega) (by simp; omega)
        buf_pure
        buf_branch
        · -- x < prev' → loop back to blk 19 with h = k
          rename_i hCmp
          rw [bv32_trunc64_zext16_ult_iff, decide_eq_true_eq] at hCmp
          have hStep := insShiftHole_step hInv' hkPos hCmp
          have hOff : BitVec.ofNat 64 (2 * (k + 1)) - 2#64 = BitVec.ofNat 64 (2 * k) :=
            bv64_ofNat_two_mul_sub_two (k := k + 1) (by omega) (by omega)
          rw [hOff]
          exact ih (cur.set (k + 1) prev) ((cur.set (k + 1) prev)[k - 1]'(by simp; omega))
            hkPos (by omega) (by simp [hCurLen]) rfl hCmp hStep
        · -- prev' ≤ x → blk 21 → blk 15 (store x at subPtr + 2*k) → blk 16
          rename_i hCmp
          rw [bv32_trunc64_zext16_ult_iff, decide_eq_true_eq] at hCmp
          buf_enter; buf_pure
          buf_enter; buf_pure
          have hOff : BitVec.ofNat 64 (2 * (k + 1)) - 2#64 = BitVec.ofNat 64 (2 * k) :=
            bv64_ofNat_two_mul_sub_two (k := k + 1) (by omega) (by omega)
          buf_store 0
          · exact bufCell_write_u16List_addr subPtr (subPtr + (BitVec.ofNat 64 (2 * (k + 1)) - 2#64))
              (cur.set (k + 1) prev) (i := k) x (by rw [hOff]) (by simp; omega) (by simp; omega)
          buf_br
          have hFin := insShiftHole_finish hInv' (Or.inr fun _ => Nat.le_of_not_lt hCmp)
          exact hAfter16 ((cur.set (k + 1) prev).set k x) hFin.1 hFin.2

/-- Outer loop of `insertion_sort_shift_left` (`blk 17` → `blk 10`). -/
private theorem insertionSort_outer_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (ptr lenV subPtr midV halfPtr : BitVec 64)
    (xs0 : List (BitVec 16)) (hLen : xs0.length < 33)
    (hAfter10 : ∀ ys : List (BitVec 16),
      UnstableSortedByKey BitVec.toNat xs0 ys →
      BufReaches (promoteFn quicksortU16_l2 Mem2RegPlan.empty) symAddr ab tls Stop 10
        [.int .w64 ptr, .int .w64 lenV, .int .w64 subPtr, .int .w64 midV, .int .w64 halfPtr]
        [] [BufCell.init subPtr .full (u16ListBytes ys)]) :
    ∀ (rem stop : Nat) (cur : List (BitVec 16)),
      rem = xs0.length - stop → 0 < stop → stop < xs0.length →
      cur.Perm xs0 → Driftsort.SortedByKey BitVec.toNat (cur.take stop) →
      BufReaches (promoteFn quicksortU16_l2 Mem2RegPlan.empty) symAddr ab tls Stop 17
        [.int .w64 ptr, .int .w64 lenV, .int .w64 subPtr,
         .int .w64 (subPtr + BitVec.ofNat 64 (2 * xs0.length)),
         .int .w64 (BitVec.ofNat 64 (2 * stop)),
         .int .w64 (subPtr + BitVec.ofNat 64 (2 * stop)),
         .int .w64 midV, .int .w64 halfPtr]
        [] [BufCell.init subPtr .full (u16ListBytes cur)] := by
  intro rem
  induction rem with
  | zero => intro stop _ hRem _ hLt; omega
  | succ r ih =>
      intro stop cur hRem hStop hStopLt hPerm hPref
      have hCurLen : cur.length = xs0.length := hPerm.length_eq
      have hCurBound : 2 * cur.length ≤ 2 ^ 64 := by omega
      -- Helper for continuing from blk 16 after stop is sorted
      have hFrom16 : ∀ ys : List (BitVec 16),
          ys.Perm xs0 → Driftsort.SortedByKey BitVec.toNat (ys.take (stop + 1)) →
          BufReaches (promoteFn quicksortU16_l2 Mem2RegPlan.empty) symAddr ab tls Stop 16
            [.int .w64 ptr, .int .w64 lenV, .int .w64 subPtr,
             .int .w64 (subPtr + BitVec.ofNat 64 (2 * xs0.length)),
             .int .w64 (BitVec.ofNat 64 (2 * stop)),
             .int .w64 (subPtr + BitVec.ofNat 64 (2 * stop)),
             .int .w64 midV, .int .w64 halfPtr]
            [] [BufCell.init subPtr .full (u16ListBytes ys)] := by
        intro ys hYPerm hYPref
        buf_enter; buf_pure
        have hPtrInc := bv64_add_two_mul_add_two subPtr stop
        have hOffInc := bv64_ofNat_two_mul_add_two stop
        buf_branch
        · rename_i hDone
          rw [hPtrInc, bv64_add_ofNat_eq_iff subPtr (by omega) (by omega), decide_eq_true_eq] at hDone
          have hEq : stop + 1 = xs0.length := by omega
          have hYSort : Driftsort.SortedByKey BitVec.toNat ys := by
            have hYLen : ys.length = xs0.length := hYPerm.length_eq
            simpa [hEq, ← hYLen] using hYPref
          exact hAfter10 ys ⟨hYPerm, hYSort⟩
        · rename_i hMore
          rw [hPtrInc, bv64_add_ofNat_eq_iff subPtr (by omega) (by omega),
            decide_eq_true_eq] at hMore
          rw [hPtrInc, hOffInc]
          exact ih (stop + 1) ys (by omega) (by omega) (by omega) hYPerm hYPref
      -- Enter blk 17
      buf_enter
      buf_load 0
      · exact bufCell_read_u16List_addr subPtr (subPtr + BitVec.ofNat 64 (2 * stop)) .full cur
          (i := stop) rfl (by omega) hCurBound
      buf_pure
      buf_load 0
      · exact bufCell_read_u16List_addr subPtr
          ((subPtr + BitVec.ofNat 64 (2 * stop)) + 0xfffffffffffffffe#64) .full cur
          (i := stop - 1) (bv64_add_two_mul_sub_two subPtr hStop) (by omega) hCurBound
      buf_pure
      buf_branch
      · -- prev ≤ x → skip inner loop (blk 16)
        rename_i hGe
        rw [bv32_zext16_ule_iff, decide_eq_true_eq] at hGe
        exact hFrom16 cur hPerm (insShift_outer_skip hStop (by omega) hPref hGe)
      · -- x < prev → blk 18 → blk 19 (inner loop)
        rename_i hLt
        rw [bv32_zext16_ule_iff, decide_eq_true_eq] at hLt
        have hLt' : (cur[stop]'(by omega)).toNat < (cur[stop - 1]'(by omega)).toNat := by omega
        buf_enter; buf_pure
        have hInit := insShiftHole_init hPerm hStop (by omega) hPref hLt'
        exact insertionSort_inner_buf ptr lenV subPtr midV halfPtr xs0 stop (cur[stop]'(by omega))
          hLen hStop hStopLt hFrom16 stop cur (cur[stop - 1]'(by omega))
          hStop (Nat.le_refl _) hCurLen rfl hLt' hInit

/-- From `blk 8` (after `sort13`/`sort9`/trivial prefix `sorted`), run `insertion_sort_shift_left`
    if `sorted < xs0.length` and land at `blk 10` with `xs0` completely sorted. -/
private theorem from_blk8_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (ptr lenV subPtr midV halfPtr : BitVec 64)
    (xs0 cur : List (BitVec 16)) (sorted : Nat)
    (hLen : xs0.length < 33) (hSortedPos : 0 < sorted) (hSortedLe : sorted ≤ xs0.length)
    (hPerm : cur.Perm xs0) (hPref : Driftsort.SortedByKey BitVec.toNat (cur.take sorted))
    (hAfter10 : ∀ ys : List (BitVec 16),
      UnstableSortedByKey BitVec.toNat xs0 ys →
      BufReaches (promoteFn quicksortU16_l2 Mem2RegPlan.empty) symAddr ab tls Stop 10
        [.int .w64 ptr, .int .w64 lenV, .int .w64 subPtr, .int .w64 midV, .int .w64 halfPtr]
        [] [BufCell.init subPtr .full (u16ListBytes ys)]) :
    BufReaches (promoteFn quicksortU16_l2 Mem2RegPlan.empty) symAddr ab tls Stop 8
      [.int .w64 ptr, .int .w64 lenV, .int .w64 subPtr,
       .int .w64 (BitVec.ofNat 64 xs0.length), .int .w64 (BitVec.ofNat 64 sorted),
       .int .w64 midV, .int .w64 halfPtr]
      [] [BufCell.init subPtr .full (u16ListBytes cur)] := by
  buf_enter; buf_pure
  buf_branch
  · -- dead branch: sorted > xs0.length
    rename_i hGt
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hGt
    omega
  · -- blk 9: sorted == xs0.length?
    buf_enter; buf_branch
    · rename_i hEq
      have hEqN : sorted = xs0.length := by
        have := congrArg BitVec.toNat (beq_iff_eq.mp hEq)
        simp only [BitVec.toNat_ofNat] at this; omega
      have hCurSort : Driftsort.SortedByKey BitVec.toNat cur := by
        have hCurLen := hPerm.length_eq
        simpa [hEqN, ← hCurLen] using hPref
      exact hAfter10 cur ⟨hPerm, hCurSort⟩
    · rename_i hNe
      have hLt : sorted < xs0.length :=
        Nat.lt_of_le_of_ne hSortedLe fun hEqN => hNe (by subst hEqN; simp)
      -- blk 13 → blk 17
      buf_enter; buf_pure
      rw [bv64_ofNat_shl1 (by omega), bv64_ofNat_shl1 (by omega)]
      exact insertionSort_outer_buf ptr lenV subPtr midV halfPtr xs0 hLen hAfter10
        (xs0.length - sorted) sorted cur rfl hSortedPos hLt hPerm hPref

private theorem sortedByKey_take_one {xs : List (BitVec 16)} :
    Driftsort.SortedByKey BitVec.toNat (xs.take 1) := by
  cases xs with
  | nil => simp
  | cons a rest => simp

private theorem sort9Pairs_in : ∀ p ∈ sort9Pairs, p.1 < 9 ∧ p.2 < 9 := by decide
private theorem sort13Pairs_in : ∀ p ∈ sort13Pairs, p.1 < 13 ∧ p.2 < 13 := by decide

/-- Sort any subslice of length `2 ≤ xs.length < 33` starting at `blk 3` (`sort13` / `sort9` /
    `insertion_sort_shift_left`), landing at `blk 10` with `ys` unstable-sorted. -/
private theorem sortSubslice_buf
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    (ptr lenV subPtr midV halfPtr : BitVec 64)
    (xs : List (BitVec 16)) (hGe2 : 2 ≤ xs.length) (hLt33 : xs.length < 33)
    (hAfter10 : ∀ ys : List (BitVec 16),
      UnstableSortedByKey BitVec.toNat xs ys →
      BufReaches (promoteFn quicksortU16_l2 Mem2RegPlan.empty) symAddr ab tls Stop 10
        [.int .w64 ptr, .int .w64 lenV, .int .w64 subPtr, .int .w64 midV, .int .w64 halfPtr]
        [] [BufCell.init subPtr .full (u16ListBytes ys)]) :
    BufReaches (promoteFn quicksortU16_l2 Mem2RegPlan.empty) symAddr ab tls Stop 3
      [.int .w64 ptr, .int .w64 lenV, .int .w64 subPtr,
       .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 midV, .int .w64 halfPtr]
      [] [BufCell.init subPtr .full (u16ListBytes xs)] := by
  buf_enter; buf_pure; buf_branch
  · -- xs.length ≤ 12 → blk 5
    rename_i hLe12
    have hLe12' : xs.length ≤ 12 := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq] at hLe12; omega
    buf_enter; buf_pure; buf_branch
    · -- xs.length ≤ 8 → blk 7 (sorted = 1) → blk 8
      rename_i hLe8
      buf_enter; buf_pure
      exact from_blk8_buf ptr lenV subPtr midV halfPtr xs xs 1 hLt33 (by omega) (by omega)
        (List.Perm.refl xs) sortedByKey_take_one hAfter10
    · -- 9 ≤ xs.length ≤ 12 → blk 6 (sort9) → blk 8
      rename_i hGt8
      have hGe9 : 9 ≤ xs.length := by
        simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq] at hGt8; omega
      refine bufReaches_of_checkNetBlock checkNetBlock_blk6 sort9Pairs_in
        (base := subPtr) rfl rfl hGe9 (by omega) fun _ => ?_
      simp only [List.map_cons, List.map_nil, svalEval, BitVec.add_zero, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      have hTakeLen : (xs.take 9).length = 9 := by rw [List.length_take]; omega
      have hNet := sort9Net_unstable BitVec.toNat hTakeLen
      have hlen9 : (applyCompNet BitVec.toNat sort9Pairs (xs.take 9)).length = 9 := by
        rw [applyCompNet_length, hTakeLen]
      generalize applyCompNet BitVec.toNat sort9Pairs (xs.take 9) = ys9 at hNet hlen9 ⊢
      have hPerm : (ys9 ++ xs.drop 9).Perm xs := by
        have := hNet.1.append_right (xs.drop 9)
        rwa [List.take_append_drop] at this
      have hPref : Driftsort.SortedByKey BitVec.toNat ((ys9 ++ xs.drop 9).take 9) := by
        rw [List.take_left' hlen9]; exact hNet.2
      exact from_blk8_buf ptr lenV subPtr midV halfPtr xs (ys9 ++ xs.drop 9) 9 hLt33 (by omega) hGe9
        hPerm hPref hAfter10
  · -- 13 ≤ xs.length → blk 4 (sort13) → blk 8
    rename_i hGt12
    have hGe13 : 13 ≤ xs.length := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq] at hGt12; omega
    refine bufReaches_of_checkNetBlock checkNetBlock_blk4 sort13Pairs_in
      (base := subPtr) rfl rfl hGe13 (by omega) fun _ => ?_
    simp only [List.map_cons, List.map_nil, svalEval, BitVec.add_zero, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    have hTakeLen : (xs.take 13).length = 13 := by rw [List.length_take]; omega
    have hNet := sort13Net_unstable BitVec.toNat hTakeLen
    have hlen13 : (applyCompNet BitVec.toNat sort13Pairs (xs.take 13)).length = 13 := by
      rw [applyCompNet_length, hTakeLen]
    generalize applyCompNet BitVec.toNat sort13Pairs (xs.take 13) = ys13 at hNet hlen13 ⊢
    have hPerm : (ys13 ++ xs.drop 13).Perm xs := by
      have := hNet.1.append_right (xs.drop 13)
      rwa [List.take_append_drop] at this
    have hPref : Driftsort.SortedByKey BitVec.toNat ((ys13 ++ xs.drop 13).take 13) := by
      rw [List.take_left' hlen13]; exact hNet.2
    exact from_blk8_buf ptr lenV subPtr midV halfPtr xs (ys13 ++ xs.drop 13) 13 hLt33 (by omega) hGe13
      hPerm hPref hAfter10

/-! ## Section 4: Bidirectional Merge (`blk 46 .. blk 51 → blk 52`) -/

private theorem fwdMerge_bounds {α : Type} (key : α → Nat) (xs ys : List α) :
    ∀ k, k ≤ xs.length → k ≤ ys.length →
      let r := Driftsort.fwdMerge key xs ys k
      r.1 + r.2.1 = k ∧ r.2.2.length = k := by
  intro k
  induction k with
  | zero => intro _ _; simp [Driftsort.fwdMerge]
  | succ k ih =>
      intro hkx hky
      have ⟨hsum, hlen⟩ := ih (by omega) (by omega)
      rcases hres : Driftsort.fwdMerge key xs ys k with ⟨l, r, acc⟩
      simp only [hres] at hsum hlen
      simp only [Driftsort.fwdMerge, hres,
        List.getElem?_eq_getElem (show l < xs.length by omega),
        List.getElem?_eq_getElem (show r < ys.length by omega)]
      split <;> simp <;> omega

private theorem bwdMerge_bounds {α : Type} (key : α → Nat) (xs ys : List α) :
    ∀ k, k ≤ xs.length → k ≤ ys.length →
      let r := Driftsort.bwdMerge key xs ys k
      r.1 ≤ xs.length ∧ r.2.1 ≤ ys.length ∧
      (xs.length - r.1) + (ys.length - r.2.1) = k ∧ r.2.2.length = k := by
  intro k
  induction k with
  | zero => intro _ _; simp [Driftsort.bwdMerge]
  | succ k ih =>
      intro hkx hky
      have ⟨hl, hr, hsum, hlen⟩ := ih (by omega) (by omega)
      rcases hres : Driftsort.bwdMerge key xs ys k with ⟨l, r, acc⟩
      simp only [hres] at hl hr hsum hlen
      have hlpos : 0 < l := by omega
      have hrpos : 0 < r := by omega
      simp only [Driftsort.bwdMerge, hres,
        List.getElem?_eq_getElem (show l - 1 < xs.length by omega),
        List.getElem?_eq_getElem (show r - 1 < ys.length by omega)]
      split <;> simp <;> omega

private theorem bufCell_write_uninit_w16_head (base addr : BitVec 64) {len : Nat} (v : BitVec 16)
    (hAddr : addr = base) (hGe : 2 < len) (hBound : len ≤ 2 ^ 64) :
    (BufCell.uninit base len).write addr .w16 (.int .w16 v) =
      some [BufCell.init base .full (Arm64.leBytes16 v),
            BufCell.uninit (base + 2#64) (len - 2)] := by
  rw [hAddr]
  have := BufCell.write_uninit_zero_gt base len .w16 (.int .w16 v) hBound (by simpa [MemW.bytes] using hGe)
  simpa only [MemW.bytes, val_encodeLE_w16] using this

private theorem bufCell_write_uninit_w16_exact (base addr : BitVec 64) (v : BitVec 16)
    (hAddr : addr = base) :
    (BufCell.uninit base 2).write addr .w16 (.int .w16 v) =
      some [BufCell.init base .full (Arm64.leBytes16 v)] := by
  rw [hAddr]
  have := BufCell.write_uninit_zero_eq base .w16 (.int .w16 v)
  simpa only [MemW.bytes, val_encodeLE_w16] using this

private theorem bufCell_write_uninit_w16_tail (base addr : BitVec 64) {len : Nat} (v : BitVec 16)
    (hGe : 2 < len) (hBound : len ≤ 2 ^ 64)
    (hAddr : addr = base + BitVec.ofNat 64 (len - 2)) :
    (BufCell.uninit base len).write addr .w16 (.int .w16 v) =
      some [BufCell.uninit base (len - 2),
            BufCell.init (base + BitVec.ofNat 64 (len - 2)) .full (Arm64.leBytes16 v)] := by
  rw [hAddr]
  have := BufCell.write_uninit_at_tail base (len - 2) .w16 (.int .w16 v) (by omega)
    (by simp [MemW.bytes]; omega)
  simpa only [MemW.bytes, show len - 2 + 2 = len by omega, val_encodeLE_w16] using this

private theorem bv32_zext16_ult_iff (a b : BitVec 16) :
    BitVec.ult (BitVec.zeroExtend 32 a) (BitVec.zeroExtend 32 b) =
      decide (a.toNat < b.toNat) := by
  simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have ha : a.toNat % 2 ^ 32 = a.toNat := Nat.mod_eq_of_lt (by omega)
  have hb : b.toNat % 2 ^ 32 = b.toNat := Nat.mod_eq_of_lt (by omega)
  rw [ha, hb]

private theorem bv16_bwd_select_hi (y x : BitVec 16) :
    BitVec.truncate 16 (if BitVec.ult (BitVec.zeroExtend 32 x) (BitVec.zeroExtend 32 y) then
      BitVec.zeroExtend 32 y else BitVec.zeroExtend 32 x) =
    if y.toNat < x.toNat then x else y := by
  rw [bv32_zext16_ult_iff]
  by_cases h1 : y.toNat < x.toNat
  · have h2 : ¬(x.toNat < y.toNat) := by omega
    simp [h1, h2, BitVec.truncate, BitVec.zeroExtend]
  · by_cases h2 : x.toNat < y.toNat
    · simp [h1, h2, BitVec.truncate, BitVec.zeroExtend]
    · have heq : x = y := BitVec.eq_of_toNat_eq (by omega)
      simp [heq, BitVec.truncate, BitVec.zeroExtend]

private theorem bv16_fwd_select_lo (y x : BitVec 16) :
    BitVec.truncate 16 (if BitVec.ult (BitVec.zeroExtend 32 y) (BitVec.zeroExtend 32 x) then
      BitVec.zeroExtend 32 y else BitVec.zeroExtend 32 x) =
    if y.toNat < x.toNat then y else x := by
  rw [bv32_zext16_ult_iff]
  by_cases h : y.toNat < x.toNat <;> simp [h, BitVec.truncate, BitVec.zeroExtend]

private theorem bv64_bwd_step (base : BitVec 64) {idx : Nat} (hpos : 0 < idx) (cond : Bool) :
    ((base + BitVec.ofNat 64 (2 * idx) - 2#64) +
      ((if cond then 0xffffffffffffffff#64 else 0#64) <<< 1)) =
    base + BitVec.ofNat 64 (2 * (if cond then idx - 1 else idx)) - 2#64 := by
  cases cond
  · simp
  · simp only [↓reduceIte]
    have hsh : ((0xffffffffffffffff#64 : BitVec 64) <<< 1) = (-2#64 : BitVec 64) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [hsh]
    have h1 : BitVec.ofNat 64 (2 * idx) = BitVec.ofNat 64 (2 * (idx - 1)) + 2#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : 2 * idx = 2 * (idx - 1) + 2 := by omega
      rw [this]; omega
    rw [h1, ← BitVec.add_assoc, BitVec.add_sub_cancel, ← BitVec.sub_eq_add_neg]

private theorem bv64_fwd_step (base : BitVec 64) (idx : Nat) (cond : Bool) :
    (base + BitVec.ofNat 64 (2 * idx)) +
      (BitVec.zeroExtend 64 (if cond then 1#32 else 0#32) <<< 1) =
    base + BitVec.ofNat 64 (2 * (if cond then idx + 1 else idx)) := by
  cases cond
  · simp
  · simp only [↓reduceIte]
    have h2 : (BitVec.zeroExtend 64 (1#32) <<< 1) = 2#64 := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [h2, bv64_add_two_mul_add_two]

private theorem bv64_ptr_ult_iff {ptr : BitVec 64} {a b bound : Nat}
    (hva : ptr.toNat + bound ≤ 2 ^ 48) (ha : a ≤ bound) (hb : b ≤ bound) :
    BitVec.ult (ptr + BitVec.ofNat 64 a) (ptr + BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat]
  have ha1 : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
  have hb1 : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by omega)
  rw [ha1, hb1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [Nat.add_lt_add_iff_left]

/-- Bidirectional merge loop (`blk 47` → `blk 48`), executing `mid` iterations of `fwdMerge` and
    `bwdMerge` into `ab 0[0..2*len)` while reading from `ptr[0..2*len)`. -/
private theorem bimerge_loop_wp
    (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop) (d : Nat)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (ptr : BitVec 64) (ls rs : List (BitVec 16)) (R : SepProp)
    (hMidPos : 0 < ls.length) (hHalf : rs.length = ls.length ∨ rs.length = ls.length + 1)
    (hLen33 : ls.length + rs.length < 33)
    (hAfter48 :
      let len := ls.length + rs.length
      let mid := ls.length
      let f := Driftsort.fwdMerge BitVec.toNat ls rs mid
      let b := Driftsort.bwdMerge BitVec.toNat ls rs mid
      (ptsTo ptr .full (u16ListBytes (ls ++ rs)) ∗
       ptsTo (ab 0) .full (u16ListBytes f.2.2) ∗
       ptsToUninit (ab 0 + BitVec.ofNat 64 (2 * mid)) (2 * (len - 2 * mid)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (2 * (len - mid))) .full (u16ListBytes b.2.2) ∗ R) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU16_l2 ab post tailPost onExit 48
        [.int .w64 (BitVec.ofNat 64 (2 * len)),
         .int .w64 (ptr + BitVec.ofNat 64 (2 * (mid + f.2.1))),
         .int .w64 (ptr + BitVec.ofNat 64 (2 * (mid + b.2.1)) - 2#64),
         .int .w64 (ptr + BitVec.ofNat 64 (2 * f.1)),
         .int .w64 (BitVec.ofNat 64 mid),
         .int .w64 (ptr + BitVec.ofNat 64 (2 * b.1) - 2#64),
         .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 len)]) :
    ∀ (rem k : Nat), rem = ls.length - k → k < ls.length →
      let len := ls.length + rs.length
      let mid := ls.length
      let f := Driftsort.fwdMerge BitVec.toNat ls rs k
      let b := Driftsort.bwdMerge BitVec.toNat ls rs k
      (ptsTo ptr .full (u16ListBytes (ls ++ rs)) ∗
       ptsTo (ab 0) .full (u16ListBytes f.2.2) ∗
       ptsToUninit (ab 0 + BitVec.ofNat 64 (2 * k)) (2 * (len - 2 * k)) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (2 * (len - k))) .full (u16ListBytes b.2.2) ∗ R) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU16_l2 ab post tailPost onExit 47
        [.int .w64 (BitVec.ofNat 64 (2 * len)),
         .int .w64 (ptr + BitVec.ofNat 64 (2 * (mid + f.2.1))),
         .int .w64 (BitVec.ofNat 64 mid),
         .int .w64 (ptr + BitVec.ofNat 64 (2 * (mid + b.2.1)) - 2#64),
         .int .w64 (ptr + BitVec.ofNat 64 (2 * f.1)),
         .int .w64 (BitVec.ofNat 64 k),
         .int .w64 (BitVec.ofNat 64 (2 * (len - 1 - k))),
         .int .w64 (ptr + BitVec.ofNat 64 (2 * b.1) - 2#64),
         .int .w64 (ab 0),
         .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 len)] := by
  letI := progArchN_hasSyscallFrame P ext cfg onExit d
  intro rem
  induction rem with
  | zero => intro k hRem hk; omega
  | succ r ih =>
      intro k hRem hk
      let len := ls.length + rs.length
      let mid := ls.length
      have hMidLeR : mid ≤ rs.length := by omega
      have ⟨hFSum, hFLen⟩ := fwdMerge_bounds BitVec.toNat ls rs k (by omega) (by omega)
      have ⟨hBL, hBR, hBSum, hBLen⟩ := bwdMerge_bounds BitVec.toNat ls rs k (by omega) (by omega)
      rcases hf : Driftsort.fwdMerge BitVec.toNat ls rs k with ⟨lf, rf, fOut⟩
      rcases hb : Driftsort.bwdMerge BitVec.toNat ls rs k with ⟨lb, rb, bOut⟩
      simp only [hf] at hFSum hFLen ⊢
      simp only [hb] at hBL hBR hBSum hBLen ⊢
      have hlf_lt : lf < ls.length := by omega
      have hrf_lt : rf < rs.length := by omega
      have hlb_pos : 0 < lb := by omega
      have hrb_pos : 0 < rb := by omega
      have hArrLen : (ls ++ rs).length = len := List.length_append
      have hArrBound : 2 * (ls ++ rs).length ≤ 2 ^ 64 := by rw [hArrLen]; omega
      let xF := ls[lf]
      let yF := rs[rf]
      let xB := ls[lb - 1]'(by omega)
      let yB := rs[rb - 1]'(by omega)
      have hGetRF : (ls ++ rs)[mid + rf]'(by rw [hArrLen]; omega) = yF := by
        rw [List.getElem_append_right (by omega)]; simp [yF, mid]
      have hGetLF : (ls ++ rs)[lf]'(by rw [hArrLen]; omega) = xF := by
        rw [List.getElem_append_left hlf_lt]
      have hGetRB : (ls ++ rs)[mid + rb - 1]'(by rw [hArrLen]; omega) = yB := by
        rw [List.getElem_append_right (by omega)]; congr 1; omega
      have hGetLB : (ls ++ rs)[lb - 1]'(by rw [hArrLen]; omega) = xB := by
        rw [List.getElem_append_left (by omega)]
      have hRBAddr : ptr + BitVec.ofNat 64 (2 * (mid + rb)) - 2#64 =
          ptr + BitVec.ofNat 64 (2 * (mid + rb - 1)) := by
        have h1 : BitVec.ofNat 64 (2 * (mid + rb)) = BitVec.ofNat 64 (2 * (mid + rb - 1)) + 2#64 := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          have : 2 * (mid + rb) = 2 * (mid + rb - 1) + 2 := by omega
          rw [this]; omega
        rw [h1, ← BitVec.add_assoc, BitVec.add_sub_cancel]
      have hLBAddr : ptr + BitVec.ofNat 64 (2 * lb) - 2#64 =
          ptr + BitVec.ofNat 64 (2 * (lb - 1)) := by
        have h1 : BitVec.ofNat 64 (2 * lb) = BitVec.ofNat 64 (2 * (lb - 1)) + 2#64 := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          have : 2 * lb = 2 * (lb - 1) + 2 := by omega
          rw [this]; omega
        rw [h1, ← BitVec.add_assoc, BitVec.add_sub_cancel]
      let F : SepProp :=
        ptsTo (ab 0) .full (u16ListBytes fOut) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (2 * (len - k))) .full (u16ListBytes bOut) ∗ R
      let m0 : BufMem :=
        [BufCell.init ptr .full (u16ListBytes (ls ++ rs)),
         BufCell.uninit (ab 0 + BitVec.ofNat 64 (2 * k)) (2 * (len - 2 * k))]
      have hPreEq :
          (ptsTo ptr .full (u16ListBytes (ls ++ rs)) ∗
           ptsTo (ab 0) .full (u16ListBytes fOut) ∗
           ptsToUninit (ab 0 + BitVec.ofNat 64 (2 * k)) (2 * (len - 2 * k)) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (2 * (len - k))) .full (u16ListBytes bOut) ∗ R) ⊢
          (interpBufMem arm64V4Arch.logic m0 ∗ F) := by
        simp only [m0, F, interpBufMem_arm64_init, interpBufMem_arm64_uninit, interpBufMem_arm64_nil]
        sep_perm
      refine Entails.trans hPreEq ?_
      let vF := if yF.toNat < xF.toNat then yF else xF
      let vB := if yB.toNat < xB.toNat then xB else yB
      let lf' := if yF.toNat < xF.toNat then lf else lf + 1
      let rf' := if yF.toNat < xF.toNat then rf + 1 else rf
      let lb' := if yB.toNat < xB.toNat then lb - 1 else lb
      let rb' := if yB.toNat < xB.toNat then rb else rb - 1
      have hFwdSucc : Driftsort.fwdMerge BitVec.toNat ls rs (k + 1) = (lf', rf', fOut ++ [vF]) := by
        simp only [Driftsort.fwdMerge, hf,
          List.getElem?_eq_getElem hlf_lt, List.getElem?_eq_getElem hrf_lt]
        by_cases h : yF.toNat < xF.toNat <;> simp [h, xF, yF, lf', rf', vF]
      have hBwdSucc : Driftsort.bwdMerge BitVec.toNat ls rs (k + 1) = (lb', rb', vB :: bOut) := by
        simp only [Driftsort.bwdMerge, hb,
          List.getElem?_eq_getElem (show lb - 1 < ls.length by omega),
          List.getElem?_eq_getElem (show rb - 1 < rs.length by omega)]
        by_cases h : yB.toNat < xB.toNat <;> simp [h, xB, yB, lb', rb', vB]
      let remUninit : List BufCell :=
        if 2 * (k + 1) < len then
          [BufCell.uninit (ab 0 + BitVec.ofNat 64 (2 * (k + 1))) (2 * (len - 2 * (k + 1)))]
        else []
      let m1 : BufMem :=
        [BufCell.init ptr .full (u16ListBytes (ls ++ rs)),
         BufCell.init (ab 0 + BitVec.ofNat 64 (2 * k)) .full (Arm64.leBytes16 vF)] ++
        remUninit ++
        [BufCell.init (ab 0 + BitVec.ofNat 64 (2 * (len - 1 - k))) .full (Arm64.leBytes16 vB)]
      let nextBlk := if k + 1 < mid then 47 else 48
      let nextArgs : List Val :=
        if k + 1 < mid then
          [.int .w64 (BitVec.ofNat 64 (2 * len)),
           .int .w64 (ptr + BitVec.ofNat 64 (2 * (mid + rf'))),
           .int .w64 (BitVec.ofNat 64 mid),
           .int .w64 (ptr + BitVec.ofNat 64 (2 * (mid + rb')) - 2#64),
           .int .w64 (ptr + BitVec.ofNat 64 (2 * lf')),
           .int .w64 (BitVec.ofNat 64 (k + 1)),
           .int .w64 (BitVec.ofNat 64 (2 * (len - 1 - (k + 1)))),
           .int .w64 (ptr + BitVec.ofNat 64 (2 * lb') - 2#64),
           .int .w64 (ab 0),
           .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 len)]
        else
          [.int .w64 (BitVec.ofNat 64 (2 * len)),
           .int .w64 (ptr + BitVec.ofNat 64 (2 * (mid + rf'))),
           .int .w64 (ptr + BitVec.ofNat 64 (2 * (mid + rb')) - 2#64),
           .int .w64 (ptr + BitVec.ofNat 64 (2 * lf')),
           .int .w64 (BitVec.ofNat 64 (k + 1)),
           .int .w64 (ptr + BitVec.ofNat 64 (2 * lb') - 2#64),
           .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 len)]
      refine wpBlockTerm_progArchN_of_bufReaches P ext cfg onExit d ab post tailPost
        (fun out m' => out = .jump nextBlk nextArgs [] ∧ m' = m1) F ?_ ?_ (fun _ _ _ h => nomatch h.1)
      · -- Pure 1-step `BufReaches` of `blk 47`
        buf_enter
        buf_load 0
        · exact bufCell_read_u16List_addr ptr (ptr + BitVec.ofNat 64 (2 * (mid + rf))) .full
            (ls ++ rs) (i := mid + rf) rfl (by rw [hArrLen]; omega) hArrBound
        buf_load 0
        · exact bufCell_read_u16List_addr ptr (ptr + BitVec.ofNat 64 (2 * lf)) .full
            (ls ++ rs) (i := lf) rfl (by rw [hArrLen]; omega) hArrBound
        buf_load 0
        · exact bufCell_read_u16List_addr ptr (ptr + BitVec.ofNat 64 (2 * (mid + rb)) - 2#64) .full
            (ls ++ rs) (i := mid + rb - 1) hRBAddr (by rw [hArrLen]; omega) hArrBound
        buf_load 0
        · exact bufCell_read_u16List_addr ptr (ptr + BitVec.ofNat 64 (2 * lb) - 2#64) .full
            (ls ++ rs) (i := lb - 1) hLBAddr (by rw [hArrLen]; omega) hArrBound
        rw [hGetRF, hGetLF, hGetRB, hGetLB]
        buf_pure
        have hStoreFAddr : ab 0 + (BitVec.ofNat 64 k <<< 1) = ab 0 + BitVec.ofNat 64 (2 * k) := by
          rw [bv64_ofNat_shl1 (by omega)]
        buf_store 1
        · rw [bv16_fwd_select_lo yF xF]
          exact bufCell_write_uninit_w16_head (ab 0 + BitVec.ofNat 64 (2 * k))
            (ab 0 + (BitVec.ofNat 64 k <<< 1)) vF hStoreFAddr (by omega) (by omega)
        buf_pure
        have hCell2Addr : (ab 0 + BitVec.ofNat 64 (2 * k)) + 2#64 =
            ab 0 + BitVec.ofNat 64 (2 * (k + 1)) := bv64_add_two_mul_add_two (ab 0) k
        have hCell2Bwd : ab 0 + BitVec.ofNat 64 (2 * (len - 1 - k)) =
            (ab 0 + BitVec.ofNat 64 (2 * (k + 1))) +
              BitVec.ofNat 64 (2 * (len - 2 * k) - 2 - 2) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          have : 2 * (len - 1 - k) = 2 * (k + 1) + (2 * (len - 2 * k) - 2 - 2) := by omega
          rw [this]; omega
        have hRF' : ptr + BitVec.ofNat 64 (2 * (ls.length + rf)) +
            (BitVec.setWidth 64 (if BitVec.ule (BitVec.setWidth 32 xF) (BitVec.setWidth 32 yF)
              then 0#32 else 1#32) <<< 1) =
            ptr + BitVec.ofNat 64 (2 * (mid + rf')) := by
          change ptr + BitVec.ofNat 64 (2 * (mid + rf)) +
            (BitVec.zeroExtend 64 (if BitVec.ule (BitVec.zeroExtend 32 xF) (BitVec.zeroExtend 32 yF)
              then 0#32 else 1#32) <<< 1) = _
          rw [bv32_zext16_ule_iff]
          by_cases h : yF.toNat < xF.toNat
          · have hnot : ¬(xF.toNat ≤ yF.toNat) := by omega
            have := bv64_fwd_step ptr (mid + rf) true
            simpa [h, hnot, rf', Nat.add_assoc] using this
          · have hle : xF.toNat ≤ yF.toNat := by omega
            simp [h, hle, rf']
        have hLF' : ptr + BitVec.ofNat 64 (2 * lf) +
            (BitVec.setWidth 64 (if BitVec.ult (BitVec.setWidth 32 yF) (BitVec.setWidth 32 xF)
              then 0#32 else 1#32) <<< 1) =
            ptr + BitVec.ofNat 64 (2 * lf') := by
          change ptr + BitVec.ofNat 64 (2 * lf) +
            (BitVec.zeroExtend 64 (if BitVec.ult (BitVec.zeroExtend 32 yF) (BitVec.zeroExtend 32 xF)
              then 0#32 else 1#32) <<< 1) = _
          rw [bv32_zext16_ult_iff]
          by_cases h : yF.toNat < xF.toNat
          · simp [h, lf']
          · have := bv64_fwd_step ptr lf true
            simpa [h, lf'] using this
        have hRB' : (ptr + BitVec.ofNat 64 (2 * (ls.length + rb)) - 2#64) +
            ((if BitVec.ult (BitVec.setWidth 32 yB) (BitVec.setWidth 32 xB)
              then 0#64 else 0xffffffffffffffff#64) <<< 1) =
            ptr + BitVec.ofNat 64 (2 * (mid + rb')) - 2#64 := by
          change (ptr + BitVec.ofNat 64 (2 * (mid + rb)) - 2#64) +
            ((if BitVec.ult (BitVec.zeroExtend 32 yB) (BitVec.zeroExtend 32 xB)
              then 0#64 else 0xffffffffffffffff#64) <<< 1) = _
          rw [bv32_zext16_ult_iff]
          by_cases h : yB.toNat < xB.toNat
          · simp [h, rb']
          · have := bv64_bwd_step ptr (idx := mid + rb) (by omega) true
            have hsub : mid + rb - 1 = mid + (rb - 1) := by omega
            simpa [h, rb', hsub] using this
        have hLB' : (ptr + BitVec.ofNat 64 (2 * lb) - 2#64) +
            ((if BitVec.ule (BitVec.setWidth 32 xB) (BitVec.setWidth 32 yB)
              then 0#64 else 0xffffffffffffffff#64) <<< 1) =
            ptr + BitVec.ofNat 64 (2 * lb') - 2#64 := by
          change (ptr + BitVec.ofNat 64 (2 * lb) - 2#64) +
            ((if BitVec.ule (BitVec.zeroExtend 32 xB) (BitVec.zeroExtend 32 yB)
              then 0#64 else 0xffffffffffffffff#64) <<< 1) = _
          rw [bv32_zext16_ule_iff]
          by_cases h : yB.toNat < xB.toNat
          · have hnot : ¬(xB.toNat ≤ yB.toNat) := by omega
            have := bv64_bwd_step ptr hlb_pos true
            simpa [h, hnot, lb'] using this
          · have hle : xB.toNat ≤ yB.toNat := by omega
            simp [h, hle, lb']
        have hK' : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        by_cases hMoreUninit : 2 * (k + 1) < len
        · -- Middle uninit cell stays non-empty after tail write
          buf_store 2
          · rw [bv16_bwd_select_hi yB xB, hCell2Addr]
            exact bufCell_write_uninit_w16_tail (ab 0 + BitVec.ofNat 64 (2 * (k + 1)))
              (ab 0 + BitVec.ofNat 64 (2 * (len - 1 - k))) vB
              (by omega) (by omega) hCell2Bwd
          buf_pure
          have hBwdOff' : BitVec.ofNat 64 (2 * (ls.length + rs.length - 1 - k)) - 2#64 =
              BitVec.ofNat 64 (2 * (len - 1 - (k + 1))) := by
            have := bv64_ofNat_two_mul_sub_two (k := len - 1 - k) (by omega) (by omega)
            have hsub : len - 1 - k - 1 = len - 1 - (k + 1) := by omega
            rwa [hsub] at this
          buf_branch
          · rename_i hNeMid
            have hk1lt : k + 1 < mid := by
              by_cases h : k + 1 = mid
              · exfalso; rw [hK', h] at hNeMid; simp [mid] at hNeMid
              · omega
            refine BufReaches.done _ _ _ _ ⟨?_, ?_⟩
            · simp [nextBlk, nextArgs, hk1lt, hRF', hLF', hRB', hLB', hK', hBwdOff', len, mid]
            · simp only [m1, remUninit, hMoreUninit, ↓reduceIte, List.cons_append, List.nil_append]
              rw [← hCell2Bwd, show 2 * (len - 2 * k) - 2 - 2 = 2 * (len - 2 * (k + 1)) by omega]
          · rename_i hEqMid
            have hk1eq : k + 1 = mid := by
              rw [hK'] at hEqMid
              have heq : BitVec.ofNat 64 mid = BitVec.ofNat 64 (k + 1) := by
                simpa [mid] using hEqMid
              have := congrArg BitVec.toNat heq
              simp only [BitVec.toNat_ofNat] at this; omega
            refine BufReaches.done _ _ _ _ ⟨?_, ?_⟩
            · simp [nextBlk, nextArgs, hk1eq, hRF', hLF', hRB', hLB', hK', len, mid]
            · simp only [m1, remUninit, hMoreUninit, ↓reduceIte, List.cons_append, List.nil_append]
              rw [← hCell2Bwd, show 2 * (len - 2 * k) - 2 - 2 = 2 * (len - 2 * (k + 1)) by omega]
        · -- Final even iteration (`2 * (k + 1) = len`): middle cell has exact size 2!
          have hLenEq : 2 * (k + 1) = len := by omega
          have hSz2 : 2 * (len - 2 * k) - 2 = 2 := by omega
          have hAddrEq : ab 0 + BitVec.ofNat 64 (2 * (len - 1 - k)) =
              ab 0 + BitVec.ofNat 64 (2 * (k + 1)) := by
            congr 2; omega
          buf_store 2
          · rw [bv16_bwd_select_hi yB xB, hCell2Addr, hSz2]
            exact bufCell_write_uninit_w16_exact (ab 0 + BitVec.ofNat 64 (2 * (k + 1)))
              (ab 0 + BitVec.ofNat 64 (2 * (len - 1 - k))) vB hAddrEq
          buf_pure
          have hk1eq : k + 1 = mid := by omega
          buf_branch
          · rename_i hNeMid
            exfalso; rw [hK', hk1eq] at hNeMid; simp [mid] at hNeMid
          · refine BufReaches.done _ _ _ _ ⟨?_, ?_⟩
            · simp [nextBlk, nextArgs, hk1eq, hRF', hLF', hRB', hLB', hK', len, mid]
            · simp [m1, remUninit, hMoreUninit, hAddrEq]
      · -- Continuation after 1 iteration: coalesce `fOut ++ [vF]` and `vB :: bOut`, recurse or exit!
        rintro nb nvs nrs m' ⟨hOut, rfl⟩
        rcases StepOutcome.jump.inj hOut with ⟨rfl, rfl, rfl⟩
        -- Coalesce the newly written front and back elements into `fOut ++ [vF]` and `vB :: bOut`
        have hCoalF :
            (ptsTo (ab 0) .full (u16ListBytes fOut) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (2 * k)) .full (Arm64.leBytes16 vF)) ⊢
            ptsTo (ab 0) .full (u16ListBytes (fOut ++ [vF])) := by
          have hEqBytes : u16ListBytes fOut ++ Arm64.leBytes16 vF = u16ListBytes (fOut ++ [vF]) := by
            simp [u16ListBytes_append, u16ListBytes_cons, u16ListBytes_nil]
          rw [← hEqBytes]
          exact ptsTo_coalesce_entails (by rw [u16ListBytes_length, hFLen])
        have hCoalB :
            (ptsTo (ab 0 + BitVec.ofNat 64 (2 * (len - 1 - k))) .full (Arm64.leBytes16 vB) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (2 * (len - k))) .full (u16ListBytes bOut)) ⊢
            ptsTo (ab 0 + BitVec.ofNat 64 (2 * (len - (k + 1)))) .full (u16ListBytes (vB :: bOut)) := by
          have hEqA : ab 0 + BitVec.ofNat 64 (2 * (len - 1 - k)) =
              ab 0 + BitVec.ofNat 64 (2 * (len - (k + 1))) := by congr 2; omega
          rw [hEqA, u16ListBytes_cons]
          exact ptsTo_coalesce_entails (by
            simp only [Arm64.leBytes16, List.length_cons, List.length_nil]
            rw [bv64_add_two_mul_add_two]; congr 2; omega)
        have hMergeMem :
            (interpBufMem arm64V4Arch.logic m1 ∗ F) ⊢
            (ptsTo ptr .full (u16ListBytes (ls ++ rs)) ∗
             ptsTo (ab 0) .full (u16ListBytes (fOut ++ [vF])) ∗
             ptsToUninit (ab 0 + BitVec.ofNat 64 (2 * (k + 1))) (2 * (len - 2 * (k + 1))) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (2 * (len - (k + 1)))) .full (u16ListBytes (vB :: bOut)) ∗ R) := by
          by_cases hMore : 2 * (k + 1) < len
          · simp only [m1, remUninit, hMore, ↓reduceIte, List.cons_append, List.nil_append,
              interpBufMem_arm64_init, interpBufMem_arm64_uninit, interpBufMem_arm64_nil, F]
            refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono hCoalF
              (sepConj_mono_right _ (sepConj_mono hCoalB (Entails.refl R)))))
            sep_perm
          · have hZero : 2 * (len - 2 * (k + 1)) = 0 := by omega
            simp only [m1, remUninit, hMore, ↓reduceIte, List.cons_append, List.nil_append,
              interpBufMem_arm64_init, interpBufMem_arm64_nil, F,
              hZero, ptsToUninit_zero]
            refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono hCoalF
              (sepConj_mono_right _ (sepConj_mono hCoalB (Entails.refl R)))))
            sep_perm
        refine Entails.trans hMergeMem ?_
        by_cases hk1 : k + 1 < mid
        · simp only [nextBlk, nextArgs, hk1, ↓reduceIte]
          have hRec := ih (k + 1) (by omega) hk1
          simpa only [hFwdSucc, hBwdSucc] using hRec
        · have hk1eq : k + 1 = mid := by omega
          simp only [nextBlk, nextArgs, hk1, ↓reduceIte]
          rw [hk1eq] at hFwdSucc hBwdSucc ⊢
          simp only [mid] at hFwdSucc hBwdSucc
          simpa only [hFwdSucc, hBwdSucc] using hAfter48

/-- Bidirectional merge (`blk 46 → blk 52`), given sorted halves `ls` and `rs` (`18 ≤ len < 33`,
    `ls.length = len / 2`), writes `merged` (`UnstableSortedByKey (ls ++ rs) merged`) into
    `ab 0[0..2*len)` and lands at `blk 52 [2 * len, ptr]`. -/
private theorem bimerge_to_blk52_wp
    (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop) (d : Nat)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (ptr : BitVec 64) (ls rs : List (BitVec 16)) (R : SepProp)
    (hSortL : Driftsort.SortedByKey BitVec.toNat ls)
    (hSortR : Driftsort.SortedByKey BitVec.toNat rs)
    (hLenGe : 18 ≤ ls.length + rs.length) (hLenLt : ls.length + rs.length < 33)
    (hHalf : ls.length = (ls.length + rs.length) / 2)
    (hAfter52 : ∀ merged : List (BitVec 16),
      UnstableSortedByKey BitVec.toNat (ls ++ rs) merged →
      (ptsTo ptr .full (u16ListBytes (ls ++ rs)) ∗
       ptsTo (ab 0) .full (u16ListBytes merged) ∗
       ptsToUninit (ab 0 + BitVec.ofNat 64 (2 * (ls.length + rs.length)))
         (64 - 2 * (ls.length + rs.length)) ∗ R) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU16_l2 ab post tailPost onExit 52
        [.int .w64 (BitVec.ofNat 64 (2 * (ls.length + rs.length))), .int .w64 ptr]) :
    (ptsTo ptr .full (u16ListBytes (ls ++ rs)) ∗ ptsToUninit (ab 0) 64 ∗ R) ⊢
    wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
      quicksortU16_l2 ab post tailPost onExit 46
      [.int .w64 (ptr + BitVec.ofNat 64 (2 * ls.length)),
       .int .w64 (BitVec.ofNat 64 ls.length),
       .int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 (ls.length + rs.length))] := by
  letI := progArchN_hasSyscallFrame P ext cfg onExit d
  let len := ls.length + rs.length
  let mid := ls.length
  have hMidPos : 0 < mid := by omega
  have hHalfOr : rs.length = mid ∨ rs.length = mid + 1 := by omega
  -- Extract VA bound on `ptr` for odd-case pointer comparison in `blk 49`
  have hNe : u16ListBytes (ls ++ rs) ≠ [] := by
    intro heq
    have := congrArg List.length heq
    simp [u16ListBytes_length] at this; omega
  have hExtractVa :
      (ptsTo ptr .full (u16ListBytes (ls ++ rs)) ∗ ptsToUninit (ab 0) 64 ∗ R) ⊢
      (⌜ptr.toNat + 2 * len ≤ 2 ^ 48⌝ ∗
       ptsTo ptr .full (u16ListBytes (ls ++ rs)) ∗ ptsToUninit (ab 0) 64 ∗ R) := by
    have hva := ptsTo_va_bound (addr := ptr) (dq := .full) hNe
    rw [u16ListBytes_length, List.length_append] at hva
    have hva' : ptsTo ptr .full (u16ListBytes (ls ++ rs)) ⊢ ⌜ptr.toNat + 2 * len ≤ 2 ^ 48⌝ := by
      simpa [Arm64.USER_VA_LIMIT] using hva
    refine Entails.trans (sepConj_mono_left _ (assert_pure_left hva')) ?_
    sep_perm
  refine Entails.trans hExtractVa (pure_sepConj_elim_left fun hPtrVa => ?_)
  -- Split `ptsToUninit (ab 0) 64` into `[0..2*len)` and `[2*len..64)`
  have hSplit64 : ptsToUninit (ab 0) 64 =
      (ptsToUninit (ab 0) (2 * len) ∗
       ptsToUninit (ab 0 + BitVec.ofNat 64 (2 * len)) (64 - 2 * len)) := by
    have hsum : 2 * len + (64 - 2 * len) = 64 := by omega
    have := ptsToUninit_split (ab 0) (2 * len) (64 - 2 * len) (by omega)
    rwa [hsum] at this
  rw [hSplit64]
  let R' := ptsToUninit (ab 0 + BitVec.ofNat 64 (2 * len)) (64 - 2 * len) ∗ R
  -- Step `blk 46 → blk 47`
  have hPre46 :
      (ptsTo ptr .full (u16ListBytes (ls ++ rs)) ∗
       (ptsToUninit (ab 0) (2 * len) ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (2 * len)) (64 - 2 * len)) ∗ R) ⊢
      (interpBufMem arm64V4Arch.logic [] ∗
       (ptsTo ptr .full (u16ListBytes (ls ++ rs)) ∗ ptsToUninit (ab 0) (2 * len) ∗ R')) := by
    simp only [interpBufMem_arm64_nil, R']; sep_perm
  refine Entails.trans hPre46 ?_
  refine wpBlockTerm_progArchN_of_bufReaches P ext cfg onExit d ab post tailPost
    (fun out m' =>
      out = .jump 47
        [.int .w64 (BitVec.ofNat 64 (2 * len)),
         .int .w64 (ptr + BitVec.ofNat 64 (2 * mid)),
         .int .w64 (BitVec.ofNat 64 mid),
         .int .w64 (ptr + BitVec.ofNat 64 (2 * len) - 2#64),
         .int .w64 ptr,
         .int .w64 0#64,
         .int .w64 (BitVec.ofNat 64 (2 * (len - 1))),
         .int .w64 (ptr + BitVec.ofNat 64 (2 * mid) - 2#64),
         .int .w64 (ab 0),
         .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 len)] [] ∧ m' = [])
    (ptsTo ptr .full (u16ListBytes (ls ++ rs)) ∗ ptsToUninit (ab 0) (2 * len) ∗ R')
    ?_ ?_ (fun _ _ _ h => nomatch h.1)
  · buf_enter; buf_pure
    refine BufReaches.done _ _ _ _ ⟨?_, rfl⟩
    have hShl : BitVec.ofNat 64 (ls.length + rs.length) <<< 1 = BitVec.ofNat 64 (2 * len) :=
      bv64_ofNat_shl1 (by omega)
    have hSub2 : BitVec.ofNat 64 (2 * len) - 2#64 = BitVec.ofNat 64 (2 * (len - 1)) :=
      bv64_ofNat_two_mul_sub_two (k := len) (by omega) (by omega)
    have hRB : ptr + (BitVec.ofNat 64 (2 * len) - 2#64) = ptr + BitVec.ofNat 64 (2 * len) - 2#64 := by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [hShl, hRB, hSub2]
  · rintro nb nvs nrs m' ⟨hOut, rfl⟩
    rcases StepOutcome.jump.inj hOut with ⟨rfl, rfl, rfl⟩
    simp only [interpBufMem_arm64_nil, emp_sepConj]
    -- Apply `bimerge_loop_wp` at `k = 0`
    have hLoop := bimerge_loop_wp P ext cfg onExit d ab post tailPost ptr ls rs R'
      hMidPos hHalfOr hLenLt ?_ mid 0 (by omega) hMidPos
    · have hInitState :
          (ptsTo ptr .full (u16ListBytes (ls ++ rs)) ∗ ptsToUninit (ab 0) (2 * len) ∗ R') ⊢
          (ptsTo ptr .full (u16ListBytes (ls ++ rs)) ∗
           ptsTo (ab 0) .full (u16ListBytes (Driftsort.fwdMerge BitVec.toNat ls rs 0).2.2) ∗
           ptsToUninit (ab 0 + BitVec.ofNat 64 (2 * 0)) (2 * (len - 2 * 0)) ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (2 * (len - 0))) .full
             (u16ListBytes (Driftsort.bwdMerge BitVec.toNat ls rs 0).2.2) ∗ R') := by
        simp only [Driftsort.fwdMerge, Driftsort.bwdMerge, u16ListBytes_nil, ptsTo_nil,
          Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
        sep_perm
      refine Entails.trans hInitState ?_
      simpa [Driftsort.fwdMerge, Driftsort.bwdMerge, len, mid] using hLoop
    · -- Post-loop `blk 48 → (blk 49) → blk 50 → blk 51 → blk 52`
      dsimp only
      rcases hf : Driftsort.fwdMerge BitVec.toNat ls rs ls.length with ⟨lf, rf, fOut⟩
      rcases hb : Driftsort.bwdMerge BitVec.toNat ls rs ls.length with ⟨lb, rb, bOut⟩
      have ⟨_, hFLen⟩ := fwdMerge_bounds BitVec.toNat ls rs ls.length (Nat.le_refl _) (by omega)
      have ⟨_, _, _, hBLen⟩ := bwdMerge_bounds BitVec.toNat ls rs ls.length (Nat.le_refl _) (by omega)
      simp only [hf] at hFLen ⊢
      simp only [hb] at hBLen ⊢
      rcases hHalfOr with hEven | hOdd
      · -- Even case (`len = 2 * mid`): `blk 48 → blk 50 → blk 51 → blk 52`
        have hBi := Driftsort.bidirectional_merge_even hSortL hSortR hEven.symm
        have hUns := UnstableSortedByKey.biMerge_even hSortL hSortR hEven.symm
        simp only [hf, hb] at hBi hUns
        rcases hBi with ⟨hlEq, hrEq, _⟩
        have hLenEven : len = 2 * mid := by omega
        have hCoalAll :
            (ptsTo ptr .full (u16ListBytes (ls ++ rs)) ∗
             ptsTo (ab 0) .full (u16ListBytes fOut) ∗
             ptsToUninit (ab 0 + BitVec.ofNat 64 (2 * mid)) (2 * (len - 2 * mid)) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (2 * (len - mid))) .full (u16ListBytes bOut) ∗ R') ⊢
            (interpBufMem arm64V4Arch.logic [] ∗
             (ptsTo ptr .full (u16ListBytes (ls ++ rs)) ∗
              ptsTo (ab 0) .full (u16ListBytes (fOut ++ bOut)) ∗ R')) := by
          have hZ : 2 * (len - 2 * mid) = 0 := by omega
          have hSubM : len - mid = mid := by omega
          rw [hZ, ptsToUninit_zero, hSubM]
          have hC : (ptsTo (ab 0) .full (u16ListBytes fOut) ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (2 * mid)) .full (u16ListBytes bOut)) ⊢
              ptsTo (ab 0) .full (u16ListBytes (fOut ++ bOut)) := by
            rw [u16ListBytes_append]
            exact ptsTo_coalesce_entails (by rw [u16ListBytes_length, hFLen])
          simp only [interpBufMem_arm64_nil]
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hC)))
          sep_perm
        refine Entails.trans hCoalAll ?_
        refine wpBlockTerm_progArchN_of_bufReaches P ext cfg onExit d ab post tailPost
          (fun out m' => out = .jump 52 [.int .w64 (BitVec.ofNat 64 (2 * len)), .int .w64 ptr] [] ∧ m' = [])
          (ptsTo ptr .full (u16ListBytes (ls ++ rs)) ∗ ptsTo (ab 0) .full (u16ListBytes (fOut ++ bOut)) ∗ R')
          ?_ ?_ (fun _ _ _ h => nomatch h.1)
        · buf_enter; buf_pure
          have hAnd0 : (BitVec.ofNat 64 (ls.length + rs.length) &&& 1#64) = 0#64 := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and, show ls.length + rs.length = 2 * mid by omega]
          buf_branch
          · -- Even branch → blk 50 → blk 51 → blk 52
            buf_enter; buf_pure
            buf_branch
            · rename_i hNe; exfalso; rw [hlEq] at hNe; simp at hNe
            · buf_enter; buf_pure
              buf_branch
              · rename_i hNe; exfalso; rw [hrEq] at hNe; simp at hNe
              · exact BufReaches.done _ _ _ _ ⟨rfl, rfl⟩
          · rename_i hOddC; exfalso; rw [hAnd0] at hOddC; simp at hOddC
        · rintro nb nvs nrs m' ⟨hOut, rfl⟩
          rcases StepOutcome.jump.inj hOut with ⟨rfl, rfl, rfl⟩
          simp only [interpBufMem_arm64_nil, emp_sepConj, R']
          refine Entails.trans ?_ (hAfter52 (fOut ++ bOut) hUns)
          sep_perm
      · -- Odd case (`len = 2 * mid + 1`): `blk 48 → blk 49 → blk 50 → blk 51 → blk 52`
        have hBi := Driftsort.bidirectional_merge_odd hSortL hSortR hOdd
        have hUns := UnstableSortedByKey.biMerge_odd hSortL hSortR hOdd
        simp only [hf, hb] at hBi hUns
        have hLenOdd : len = 2 * mid + 1 := by omega
        have hRem2 : 2 * (len - 2 * mid) = 2 := by omega
        let midElem : BitVec 16 :=
          if lf < lb then ls[lf]?.getD (rs[0]'(by omega))
          else rs[rf]?.getD (rs[0]'(by omega))
        let mOdd0 : BufMem :=
          [BufCell.init ptr .full (u16ListBytes (ls ++ rs)),
           BufCell.uninit (ab 0 + BitVec.ofNat 64 (2 * mid)) 2]
        let mOdd1 : BufMem :=
          [BufCell.init ptr .full (u16ListBytes (ls ++ rs)),
           BufCell.init (ab 0 + BitVec.ofNat 64 (2 * mid)) .full (Arm64.leBytes16 midElem)]
        let FOdd : SepProp :=
          ptsTo (ab 0) .full (u16ListBytes fOut) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (2 * (len - mid))) .full (u16ListBytes bOut) ∗ R'
        have hPreOdd :
            (ptsTo ptr .full (u16ListBytes (ls ++ rs)) ∗
             ptsTo (ab 0) .full (u16ListBytes fOut) ∗
             ptsToUninit (ab 0 + BitVec.ofNat 64 (2 * mid)) (2 * (len - 2 * mid)) ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (2 * (len - mid))) .full (u16ListBytes bOut) ∗ R') ⊢
            (interpBufMem arm64V4Arch.logic mOdd0 ∗ FOdd) := by
          rw [hRem2]
          simp only [mOdd0, FOdd, interpBufMem_arm64_init, interpBufMem_arm64_uninit, interpBufMem_arm64_nil]
          sep_perm
        refine Entails.trans hPreOdd ?_
        refine wpBlockTerm_progArchN_of_bufReaches P ext cfg onExit d ab post tailPost
          (fun out m' => out = .jump 52 [.int .w64 (BitVec.ofNat 64 (2 * len)), .int .w64 ptr] [] ∧ m' = mOdd1)
          FOdd ?_ ?_ (fun _ _ _ h => nomatch h.1)
        · buf_enter; buf_pure
          have hAnd1 : (BitVec.ofNat 64 (ls.length + rs.length) &&& 1#64) = 1#64 := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and, show ls.length + rs.length = 2 * mid + 1 by omega]
          buf_branch
          · rename_i hEv; exfalso; rw [hAnd1] at hEv; simp at hEv
          · -- Odd branch → blk 49
            buf_enter; buf_pure
            have ⟨hFLB, hBLB⟩ : lf ≤ mid ∧ lb ≤ mid := by
              have ⟨hs, _⟩ := fwdMerge_bounds BitVec.toNat ls rs ls.length (Nat.le_refl _) (by omega)
              have ⟨hbl, _, _, _⟩ := bwdMerge_bounds BitVec.toNat ls rs ls.length (Nat.le_refl _) (by omega)
              simp only [hf] at hs; simp only [hb] at hbl; omega
            have hCmpPtr : BitVec.ult (ptr + BitVec.ofNat 64 (2 * lf)) (ptr + BitVec.ofNat 64 (2 * lb)) =
                decide (lf < lb) := by
              rw [bv64_ptr_ult_iff hPtrVa (by omega) (by omega)]
              by_cases h : lf < lb <;> simp [h, show 2 * lf < 2 * lb ↔ lf < lb by omega]
            have hCmpUge : BitVec.ule (ptr + BitVec.ofNat 64 (2 * lb)) (ptr + BitVec.ofNat 64 (2 * lf)) =
                !decide (lf < lb) := by
              have := bv64_ptr_ult_iff hPtrVa (a := 2 * lf) (b := 2 * lb) (by omega) (by omega)
              simp only [BitVec.ule, BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat] at this ⊢
              have ha1 : (2 * lf) % 2 ^ 64 = 2 * lf := Nat.mod_eq_of_lt (by omega)
              have hb1 : (2 * lb) % 2 ^ 64 = 2 * lb := Nat.mod_eq_of_lt (by omega)
              rw [ha1, hb1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              by_cases h : lf < lb <;> simp [h, show (ptr.toNat + 2 * lb ≤ ptr.toNat + 2 * lf) ↔ ¬(lf < lb) by omega]
            by_cases hlt : lf < lb
            · have ⟨hlLt, hlfEq, hrfEq, _⟩ := hBi.1 hlt
              have hMidEq : midElem = (ls ++ rs)[lf]'(by rw [List.length_append]; omega) := by
                simp only [midElem, hlt, ↓reduceIte, List.getElem?_eq_getElem hlLt, Option.getD_some,
                  List.getElem_append_left hlLt]
              buf_load 0
              · simp only [hCmpPtr, hlt, decide_true, ↓reduceIte]
                exact bufCell_read_u16List_addr ptr (ptr + BitVec.ofNat 64 (2 * lf)) .full
                  (ls ++ rs) (i := lf) rfl (by rw [List.length_append]; omega)
                  (by rw [List.length_append]; omega)
              buf_pure
              buf_store 1
              · rw [← hMidEq]
                exact bufCell_write_uninit_w16_exact (ab 0 + BitVec.ofNat 64 (2 * mid))
                  (ab 0 + (BitVec.ofNat 64 mid <<< 1)) midElem
                  (by rw [bv64_ofNat_shl1 (by omega)])
              buf_pure
              -- blk 50 → blk 51 → blk 52
              buf_enter; buf_pure
              simp only [hCmpPtr, hCmpUge, hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hLF' : ptr + BitVec.ofNat 64 (2 * lf) + (BitVec.zeroExtend 64 1#32 <<< 1) =
                  ptr + BitVec.ofNat 64 (2 * lb) := by
                have := bv64_fwd_step ptr lf true
                simpa [hlfEq] using this
              buf_branch
              · rename_i hNe; exfalso; rw [hLF'] at hNe; simp at hNe
              · buf_enter; buf_pure
                buf_branch
                · rename_i hNe; exfalso; rw [hrfEq] at hNe; simp at hNe
                · exact BufReaches.done _ _ _ _ ⟨rfl, rfl⟩
            · have ⟨hrLt, hlfEq, hrfEq, _⟩ := hBi.2 hlt
              have hMidEq : midElem = (ls ++ rs)[mid + rf]'(by rw [List.length_append]; omega) := by
                simp only [midElem, hlt, ↓reduceIte, List.getElem?_eq_getElem hrLt, Option.getD_some,
                  List.getElem_append_right (by omega : ls.length ≤ mid + rf)]
                congr 1; omega
              buf_load 0
              · simp only [hCmpPtr, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
                exact bufCell_read_u16List_addr ptr (ptr + BitVec.ofNat 64 (2 * (mid + rf))) .full
                  (ls ++ rs) (i := mid + rf) rfl (by rw [List.length_append]; omega)
                  (by rw [List.length_append]; omega)
              buf_pure
              buf_store 1
              · rw [← hMidEq]
                exact bufCell_write_uninit_w16_exact (ab 0 + BitVec.ofNat 64 (2 * mid))
                  (ab 0 + (BitVec.ofNat 64 mid <<< 1)) midElem
                  (by rw [bv64_ofNat_shl1 (by omega)])
              buf_pure
              -- blk 50 → blk 51 → blk 52
              buf_enter; buf_pure
              simp only [hCmpPtr, hCmpUge, hlt, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
              buf_branch
              · rename_i hNe; exfalso; rw [hlfEq] at hNe; simp at hNe
              · buf_enter; buf_pure
                have hRF' : ptr + BitVec.ofNat 64 (2 * (ls.length + rf)) + (BitVec.zeroExtend 64 1#32 <<< 1) =
                    ptr + BitVec.ofNat 64 (2 * (ls.length + rb)) := by
                  have := bv64_fwd_step ptr (ls.length + rf) true
                  have hEqI : ls.length + rf + 1 = ls.length + rb := by omega
                  simpa [hEqI] using this
                buf_branch
                · rename_i hNe; exfalso; rw [hRF'] at hNe; simp at hNe
                · exact BufReaches.done _ _ _ _ ⟨rfl, rfl⟩
        · rintro nb nvs nrs m' ⟨hOut, rfl⟩
          rcases StepOutcome.jump.inj hOut with ⟨rfl, rfl, rfl⟩
          -- Coalesce `fOut ++ [midElem] ++ bOut`
          have hCoal1 :
              (ptsTo (ab 0) .full (u16ListBytes fOut) ∗
               ptsTo (ab 0 + BitVec.ofNat 64 (2 * mid)) .full (Arm64.leBytes16 midElem)) ⊢
              ptsTo (ab 0) .full (u16ListBytes (fOut ++ [midElem])) := by
            have hEqB : u16ListBytes fOut ++ Arm64.leBytes16 midElem =
                u16ListBytes (fOut ++ [midElem]) := by
              simp [u16ListBytes_append, u16ListBytes_cons, u16ListBytes_nil]
            rw [← hEqB]
            exact ptsTo_coalesce_entails (by rw [u16ListBytes_length, hFLen])
          have hCoal2 :
              (ptsTo (ab 0) .full (u16ListBytes (fOut ++ [midElem])) ∗
               ptsTo (ab 0 + BitVec.ofNat 64 (2 * (len - mid))) .full (u16ListBytes bOut)) ⊢
              ptsTo (ab 0) .full (u16ListBytes (fOut ++ [midElem] ++ bOut)) := by
            rw [u16ListBytes_append (fOut ++ [midElem]) bOut]
            exact ptsTo_coalesce_entails (by
              rw [u16ListBytes_length, List.length_append, List.length_singleton, hFLen]
              congr 2; omega)
          have hPack :
              (interpBufMem arm64V4Arch.logic mOdd1 ∗ FOdd) ⊢
              (ptsTo ptr .full (u16ListBytes (ls ++ rs)) ∗
               ptsTo (ab 0) .full (u16ListBytes (fOut ++ [midElem] ++ bOut)) ∗
               ptsToUninit (ab 0 + BitVec.ofNat 64 (2 * len)) (64 - 2 * len) ∗ R) := by
            simp only [mOdd1, FOdd, R', interpBufMem_arm64_init, interpBufMem_arm64_nil]
            refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ hCoal2))
            refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ hCoal1)))
            sep_perm
          exact Entails.trans hPack (hAfter52 (fOut ++ [midElem] ++ bOut) hUns)

/-! ## Section 5: `blk 52` (`memcpy`) & Public Export `quicksortU16_small_sort_wp` -/

private theorem blk52_memcpy_wp
    (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop) (d : Nat)
    (hP3 : P.fns 3 = none) (memcpyStack : Nat)
    (hMemcpy : ∀ dstBs srcBs,
      ext.calls 3 15 (V4CallSpec.ofCallSpecExact 15 3 0 (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)))
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    [hBupd : ElimBupd (post [])]
    (ptr : BitVec 64) (xs ys : List (BitVec 16)) (R : SepProp)
    (hLenEq : ys.length = xs.length) (hPos : 0 < xs.length) (hLt33 : xs.length < 33)
    (hPost : (ptsTo ptr .full (u16ListBytes ys) ∗ ptsToUninit (ab 0) 64 ∗ R) ⊢ post []) :
    (ptsTo ptr .full (u16ListBytes xs) ∗
     ptsTo (ab 0) .full (u16ListBytes ys) ∗
     ptsToUninit (ab 0 + BitVec.ofNat 64 (2 * xs.length)) (64 - 2 * xs.length) ∗ R) ⊢
    wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
      quicksortU16_l2 ab post tailPost onExit 52
      [.int .w64 (BitVec.ofNat 64 (2 * xs.length)), .int .w64 ptr] := by
  let len := xs.length
  have hDstNe : u16ListBytes xs ≠ [] := by
    intro h; have := congrArg List.length h; simp [u16ListBytes_length] at this; omega
  have hSrcNe : u16ListBytes ys ≠ [] := by
    intro h; have := congrArg List.length h; simp [u16ListBytes_length] at this; omega
  have hVaDst : ptsTo ptr .full (u16ListBytes xs) ⊢ ⌜ptr.toNat + 2 * len ≤ 2 ^ 48⌝ := by
    have := ptsTo_va_bound (addr := ptr) (dq := .full) hDstNe
    rw [u16ListBytes_length] at this
    simpa [Arm64.USER_VA_LIMIT] using this
  have hVaSrc : ptsTo (ab 0) .full (u16ListBytes ys) ⊢ ⌜(ab 0).toNat + 2 * len ≤ 2 ^ 48⌝ := by
    have := ptsTo_va_bound (addr := ab 0) (dq := .full) hSrcNe
    rw [u16ListBytes_length, hLenEq] at this
    simpa [Arm64.USER_VA_LIMIT] using this
  have hExtVa :
      (ptsTo ptr .full (u16ListBytes xs) ∗
       ptsTo (ab 0) .full (u16ListBytes ys) ∗
       ptsToUninit (ab 0 + BitVec.ofNat 64 (2 * len)) (64 - 2 * len) ∗ R) ⊢
      (⌜ptr.toNat + 2 * len ≤ 2 ^ 48 ∧ (ab 0).toNat + 2 * len ≤ 2 ^ 48⌝ ∗
       ptsTo ptr .full (u16ListBytes xs) ∗
       ptsTo (ab 0) .full (u16ListBytes ys) ∗
       ptsToUninit (ab 0 + BitVec.ofNat 64 (2 * len)) (64 - 2 * len) ∗ R) := by
    refine Entails.trans (sepConj_mono (assert_pure_left hVaDst) (sepConj_mono_left _ (assert_pure_left hVaSrc))) ?_
    rw [← pure_sepConj_pure]
    sep_perm
  refine Entails.trans hExtVa (pure_sepConj_elim_left fun ⟨hPtrVa, hAbVa⟩ => ?_)
  prog_steps
  refine wpProgOps_call_depth_ext (A := arm64V4Arch) hP3 (hMemcpy (u16ListBytes xs) (u16ListBytes ys))
    (F := ptsToUninit (ab 0 + BitVec.ofNat 64 (2 * len)) (64 - 2 * len) ∗ R) ?_ ?_
  · simp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, 
      ipnsortMemcpySpec, ABI.V2.CallSpec.fn3_void, 
      envGetList, envGet, List.map_cons, List.map_nil, 
      ]
    change _ ⊢ ((⌜_⌝ ∗ ptsTo ptr .full (u16ListBytes xs) ∗ ptsTo (ab 0) .full (u16ListBytes ys)) ∗ _)
    have hPure :
        (u16ListBytes xs).length = (BitVec.ofNat 64 (2 * xs.length)).toNat ∧
        (u16ListBytes ys).length = (BitVec.ofNat 64 (2 * xs.length)).toNat ∧
        ptr.toNat + (BitVec.ofNat 64 (2 * xs.length)).toNat ≤ 2 ^ 64 ∧
        (ab 0).toNat + (BitVec.ofNat 64 (2 * xs.length)).toNat ≤ 2 ^ 64 := by
      simp only [u16ListBytes_length, hLenEq, BitVec.toNat_ofNat]
      refine ⟨by omega, by omega, by omega, by omega⟩
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hPure (Entails.refl _)))
    sep_perm
  · intro rets
    cases rets with
    | cons _ _ =>
        simp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, Bridges.matchGprList,
          envGetList, envGet, List.map_cons, List.map_nil, 
          ]
        exact pure_sepConj_elim_left False.elim
    | nil =>
        simp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, Bridges.matchGprList,
          ipnsortMemcpySpec, ABI.V2.CallSpec.fn3_void, 
          envGetList, envGet, List.map_cons, List.map_nil, 
          ]
        change ((ptsTo ptr .full (u16ListBytes ys) ∗ ptsTo (ab 0) .full (u16ListBytes ys)) ∗ _) ⊢ _
        prog_steps
        -- Reclaim `ptsTo (ab 0) .full (u16ListBytes ys)` → `|==> ptsToUninit (ab 0) (2 * len)`
        have hReclaim :
            ptsTo (ab 0) .full (u16ListBytes ys) ⊢ |==> ptsToUninit (ab 0) (2 * len) := by
          have := ptsTo_uninit_of_full (ab 0) (u16ListBytes ys)
          rwa [u16ListBytes_length, hLenEq] at this
        have hCombine :
            (ptsToUninit (ab 0) (2 * len) ∗
             ptsToUninit (ab 0 + BitVec.ofNat 64 (2 * len)) (64 - 2 * len)) ⊢
            ptsToUninit (ab 0) 64 := by
          have hsum : 2 * len + (64 - 2 * len) = 64 := by omega
          have hsp := ptsToUninit_split (ab 0) (2 * len) (64 - 2 * len) (by omega)
          rw [hsum] at hsp
          rw [hsp]
          exact Entails.refl _
        have hToBupd :
            ((ptsTo ptr .full (u16ListBytes ys) ∗ ptsTo (ab 0) .full (u16ListBytes ys)) ∗
             ptsToUninit (ab 0 + BitVec.ofNat 64 (2 * len)) (64 - 2 * len) ∗ R) ⊢
            |==> (ptsTo ptr .full (u16ListBytes ys) ∗ ptsToUninit (ab 0) 64 ∗ R) := by
          have hStep1 :
              ((ptsTo ptr .full (u16ListBytes ys) ∗ ptsTo (ab 0) .full (u16ListBytes ys)) ∗
               ptsToUninit (ab 0 + BitVec.ofNat 64 (2 * len)) (64 - 2 * len) ∗ R) ⊢
              ((ptsTo ptr .full (u16ListBytes ys) ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 (2 * len)) (64 - 2 * len) ∗ R) ∗
               ptsTo (ab 0) .full (u16ListBytes ys)) := by sep_perm
          refine Entails.trans hStep1 ?_
          refine Entails.trans (sepConj_mono_right _ hReclaim) ?_
          refine Entails.trans (AtomSep.bupd_frame_l _ _) (bupd_mono ?_)
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ hCombine))
          sep_perm
        exact Entails.trans (Entails.trans hToBupd (bupd_mono hPost)) hBupd.elim_bupd

/-- Verified ProofLib V5 Tier-0 specification for the inlined `small_sort_network` (`len < 33`)
    sub-CFG of `quicksortU16_l2` starting at block `1` (`[.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length)]`).
    Covers all three length regimes (`len < 2`, `2 ≤ len < 18` via `sort13`/`sort9` + insertion sort,
    and `18 ≤ len < 33` via two half sorts + bidirectional merge into `ab 0` + `memcpy` copy-back). -/
public theorem quicksortU16_small_sort_wp
    (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect AsmCore.RegWidth) → Prop) (d : Nat)
    (hP3 : P.fns 3 = none) (memcpyStack : Nat)
    (hMemcpy : ∀ dstBs srcBs,
      ext.calls 3 15 (V4CallSpec.ofCallSpecExact 15 3 0 (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)))
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    [hBupd : ElimBupd (post [])]
    (ptr : BitVec 64) (xs : List (BitVec 16)) (R : SepProp)
    (hLen : xs.length < 33)
    (hPost : ∀ ys : List (BitVec 16), UnstableSortedByKey BitVec.toNat xs ys →
      (ptsTo ptr .full (u16ListBytes ys) ∗ ptsToUninit (ab 0) 64 ∗ R) ⊢ post []) :
    (ptsTo ptr .full (u16ListBytes xs) ∗ ptsToUninit (ab 0) 64 ∗ R) ⊢
    wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
      quicksortU16_l2 ab post tailPost onExit 1
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length)] := by
  by_cases hLt2 : xs.length < 2
  · -- Regime 1: `len < 2` → `blk 1 → blk 53 (ret [])`
    have hPre :
        (ptsTo ptr .full (u16ListBytes xs) ∗ ptsToUninit (ab 0) 64 ∗ R) ⊢
        (interpBufMem arm64V4Arch.logic [] ∗
         (ptsTo ptr .full (u16ListBytes xs) ∗ ptsToUninit (ab 0) 64 ∗ R)) := by
      simp only [interpBufMem_arm64_nil]; sep_perm
    refine Entails.trans hPre ?_
    refine wpBlockTerm_progArchN_of_bufReaches P ext cfg onExit d ab post tailPost
      (fun out m' => out = .ret [] [] ∧ m' = [])
      (ptsTo ptr .full (u16ListBytes xs) ∗ ptsToUninit (ab 0) 64 ∗ R)
      ?_ (fun _ _ _ _ h => nomatch h.1) ?_
    · buf_enter; buf_pure; buf_branch
      · buf_enter; buf_ret; exact ⟨rfl, rfl⟩
      · rename_i hGe2
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hGe2; omega
    · rintro vals nrs m' ⟨hOut, rfl⟩
      rcases StepOutcome.ret.inj hOut with ⟨rfl, rfl⟩
      simp only [interpBufMem_arm64_nil, emp_sepConj]
      have hUns : UnstableSortedByKey BitVec.toNat xs xs := by
        cases xs with
        | nil => exact UnstableSortedByKey.nil
        | cons a t =>
            cases t with
            | nil => exact UnstableSortedByKey.singleton a
            | cons _ _ => simp at hLt2; omega
      exact hPost xs hUns
  · by_cases hLt18 : xs.length < 18
    · -- Regime 2: `2 ≤ len < 18` → `blk 1 → blk 2 → blk 3 (sort) → blk 10 → blk 53 (ret [])`
      have hPre :
          (ptsTo ptr .full (u16ListBytes xs) ∗ ptsToUninit (ab 0) 64 ∗ R) ⊢
          (interpBufMem arm64V4Arch.logic [BufCell.init ptr .full (u16ListBytes xs)] ∗
           (ptsToUninit (ab 0) 64 ∗ R)) := by
        simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm
      refine Entails.trans hPre ?_
      refine wpBlockTerm_progArchN_of_bufReaches P ext cfg onExit d ab post tailPost
        (fun out m' => ∃ ys, UnstableSortedByKey BitVec.toNat xs ys ∧
          out = .ret [] [] ∧ m' = [BufCell.init ptr .full (u16ListBytes ys)])
        (ptsToUninit (ab 0) 64 ∗ R)
        ?_ (fun _ _ _ _ ⟨_, _, h, _⟩ => nomatch h) ?_
      · buf_enter; buf_pure; buf_branch
        · rename_i hL; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hL; omega
        · buf_enter; buf_pure
          have hCmp18 : BitVec.ult (BitVec.ofNat 64 xs.length) 18#64 = true := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
          simp only [hCmp18, ↓reduceIte]
          refine sortSubslice_buf
            (ptr + ((BitVec.ofNat 64 xs.length >>> 1) <<< 1))
            (BitVec.ofNat 64 xs.length >>> 1) ptr ptr (BitVec.ofNat 64 xs.length)
            xs (by omega) hLen ?_
          intro ys hUns
          buf_enter; buf_pure; buf_branch
          · buf_enter; buf_ret; exact ⟨ys, hUns, rfl, rfl⟩
          · rename_i hGe18; rw [hCmp18] at hGe18; simp at hGe18
      · rintro vals nrs m' ⟨ys, hUns, hOut, rfl⟩
        rcases StepOutcome.ret.inj hOut with ⟨rfl, rfl⟩
        simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]
        refine Entails.trans ?_ (hPost ys hUns)
        sep_perm
    · -- Regime 3: `18 ≤ len < 33` → sort `[0..mid)` → sort `[mid..len)` → bimerge → `memcpy` → `ret []`
      let len := xs.length
      let mid := len / 2
      let ls0 := xs.take mid
      let rs0 := xs.drop mid
      have hLsLen : ls0.length = mid := by rw [List.length_take]; omega
      have hRsLen : rs0.length = len - mid := by rw [List.length_drop]
      have hSplitArr : ptsTo ptr .full (u16ListBytes xs) =
          (ptsTo ptr .full (u16ListBytes ls0) ∗
           ptsTo (ptr + BitVec.ofNat 64 (2 * mid)) .full (u16ListBytes rs0)) :=
        u16Array_split_at ptr .full xs mid (by omega) (by omega)
      rw [hSplitArr]
      -- Step 1: `blk 1 → blk 2 → blk 3 (sort ls0) → blk 10 → blk 11 → blk 3` (for `rs0`)
      have hPre1 :
          ((ptsTo ptr .full (u16ListBytes ls0) ∗
            ptsTo (ptr + BitVec.ofNat 64 (2 * mid)) .full (u16ListBytes rs0)) ∗
           ptsToUninit (ab 0) 64 ∗ R) ⊢
          (interpBufMem arm64V4Arch.logic [BufCell.init ptr .full (u16ListBytes ls0)] ∗
           (ptsTo (ptr + BitVec.ofNat 64 (2 * mid)) .full (u16ListBytes rs0) ∗
            ptsToUninit (ab 0) 64 ∗ R)) := by
        simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm
      refine Entails.trans hPre1 ?_
      refine wpBlockTerm_progArchN_of_bufReaches P ext cfg onExit d ab post tailPost
        (fun out m' => ∃ ls, UnstableSortedByKey BitVec.toNat ls0 ls ∧
          out = .jump 3
            [.int .w64 (ptr + BitVec.ofNat 64 (2 * mid)),
             .int .w64 (BitVec.ofNat 64 mid),
             .int .w64 (ptr + BitVec.ofNat 64 (2 * mid)),
             .int .w64 (BitVec.ofNat 64 rs0.length),
             .int .w64 ptr,
             .int .w64 (BitVec.ofNat 64 len)] [] ∧
          m' = [BufCell.init ptr .full (u16ListBytes ls)])
        (ptsTo (ptr + BitVec.ofNat 64 (2 * mid)) .full (u16ListBytes rs0) ∗ ptsToUninit (ab 0) 64 ∗ R)
        ?_ ?_ (fun _ _ _ ⟨_, _, h, _⟩ => nomatch h)
      · buf_enter; buf_pure; buf_branch
        · rename_i hL; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hL; omega
        · buf_enter; buf_pure
          have hMidBv : BitVec.ofNat 64 xs.length >>> 1 = BitVec.ofNat 64 mid := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
            omega
          have hHalfBv : BitVec.ofNat 64 mid <<< 1 = BitVec.ofNat 64 (2 * mid) :=
            bv64_ofNat_shl1 (by omega)
          have hCmp18 : BitVec.ult (BitVec.ofNat 64 xs.length) 18#64 = false := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
          simp only [hMidBv, hHalfBv, hCmp18, Bool.false_eq_true, ↓reduceIte]
          have hMidEqL : BitVec.ofNat 64 mid = BitVec.ofNat 64 ls0.length := by rw [hLsLen]
          rw [hMidEqL]
          refine sortSubslice_buf
            (ptr + BitVec.ofNat 64 (2 * mid)) (BitVec.ofNat 64 ls0.length) ptr ptr
            (BitVec.ofNat 64 len) ls0 (by omega) (by omega) ?_
          intro ls hUnsL
          buf_enter; buf_pure; buf_branch
          · rename_i hL; rw [hCmp18] at hL; cases hL
          · buf_enter; buf_pure; buf_branch
            · have hSubLen : BitVec.ofNat 64 len - BitVec.ofNat 64 ls0.length =
                  BitVec.ofNat 64 rs0.length := by
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hLsLen, hRsLen]; omega
              rw [hSubLen, ← hMidEqL]
              exact BufReaches.done _ _ _ _ ⟨ls, hUnsL, rfl, rfl⟩
            · rename_i hNe; simp at hNe
      · -- Step 2: `blk 3 (sort rs0) → blk 10 → blk 11 → blk 12 → blk 46`
        rintro nb nvs nrs m' ⟨ls, hUnsL, hOut, rfl⟩
        rcases StepOutcome.jump.inj hOut with ⟨rfl, rfl, rfl⟩
        have hPre2 :
            (interpBufMem arm64V4Arch.logic [BufCell.init ptr .full (u16ListBytes ls)] ∗
             ptsTo (ptr + BitVec.ofNat 64 (2 * mid)) .full (u16ListBytes rs0) ∗
             ptsToUninit (ab 0) 64 ∗ R) ⊢
            (interpBufMem arm64V4Arch.logic
              [BufCell.init (ptr + BitVec.ofNat 64 (2 * mid)) .full (u16ListBytes rs0)] ∗
             (ptsTo ptr .full (u16ListBytes ls) ∗ ptsToUninit (ab 0) 64 ∗ R)) := by
          simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm
        refine Entails.trans hPre2 ?_
        refine wpBlockTerm_progArchN_of_bufReaches P ext cfg onExit d ab post tailPost
          (fun out m' => ∃ rs, UnstableSortedByKey BitVec.toNat rs0 rs ∧
            out = .jump 46
              [.int .w64 (ptr + BitVec.ofNat 64 (2 * mid)),
               .int .w64 (BitVec.ofNat 64 mid),
               .int .w64 ptr,
               .int .w64 (BitVec.ofNat 64 len)] [] ∧
            m' = [BufCell.init (ptr + BitVec.ofNat 64 (2 * mid)) .full (u16ListBytes rs)])
          (ptsTo ptr .full (u16ListBytes ls) ∗ ptsToUninit (ab 0) 64 ∗ R)
          ?_ ?_ (fun _ _ _ ⟨_, _, h, _⟩ => nomatch h)
        · refine sortSubslice_buf
            (ptr + BitVec.ofNat 64 (2 * mid)) (BitVec.ofNat 64 mid)
            (ptr + BitVec.ofNat 64 (2 * mid)) ptr (BitVec.ofNat 64 len)
            rs0 (by omega) (by omega) ?_
          intro rs hUnsR
          buf_enter; buf_pure; buf_branch
          · rename_i hL; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hL; omega
          · buf_enter; buf_pure; buf_branch
            · rename_i hEq
              have hNe0 : ptr + BitVec.ofNat 64 (2 * mid) ≠ ptr := by
                intro heq
                have hdiff := congrArg (fun x => x - ptr) heq
                rw [BitVec.add_comm ptr _, BitVec.add_sub_cancel, BitVec.sub_self] at hdiff
                have hto := congrArg BitVec.toNat hdiff
                simp only [BitVec.toNat_ofNat] at hto; omega
              exact absurd (beq_iff_eq.mp hEq) hNe0
            · buf_enter; buf_pure
              exact BufReaches.done _ _ _ _ ⟨rs, hUnsR, rfl, rfl⟩
        · -- Step 3: Rejoin `ls ++ rs`, run `bimerge_to_blk52_wp` + `blk52_memcpy_wp`!
          rintro nb nvs nrs m' ⟨rs, hUnsR, hOut, rfl⟩
          rcases StepOutcome.jump.inj hOut with ⟨rfl, rfl, rfl⟩
          have hLsEq : ls.length = mid := hUnsL.length_eq.trans hLsLen
          have hRsEq : rs.length = len - mid := hUnsR.length_eq.trans hRsLen
          have hSumEq : ls.length + rs.length = len := by omega
          have hRejoin :
              (interpBufMem arm64V4Arch.logic
                [BufCell.init (ptr + BitVec.ofNat 64 (2 * mid)) .full (u16ListBytes rs)] ∗
               ptsTo ptr .full (u16ListBytes ls) ∗ ptsToUninit (ab 0) 64 ∗ R) ⊢
              (ptsTo ptr .full (u16ListBytes (ls ++ rs)) ∗ ptsToUninit (ab 0) 64 ∗ R) := by
            simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, u16ListBytes_append]
            have hC : (ptsTo ptr .full (u16ListBytes ls) ∗
                ptsTo (ptr + BitVec.ofNat 64 (2 * mid)) .full (u16ListBytes rs)) ⊢
                ptsTo ptr .full (u16ListBytes ls ++ u16ListBytes rs) :=
              ptsTo_coalesce_entails (by rw [u16ListBytes_length, hLsEq])
            refine Entails.trans ?_ (sepConj_mono_left _ hC)
            sep_perm
          refine Entails.trans hRejoin ?_
          have hBi := bimerge_to_blk52_wp P ext cfg onExit d ab post tailPost ptr ls rs R
            hUnsL.2 hUnsR.2 (by omega) (by omega) (by omega) ?_
          · have hMidSum : mid + rs.length = len := by omega
            simpa only [hLsEq, hMidSum] using hBi
          · intro merged hUnsM
            have hPermOrig : (ls ++ rs).Perm xs := by
              have := hUnsL.1.append hUnsR.1
              rwa [List.take_append_drop] at this
            have hUnsOrig : UnstableSortedByKey BitVec.toNat xs merged :=
              UnstableSortedByKey.of_perm_left hPermOrig hUnsM
            have hMLen : merged.length = (ls ++ rs).length := hUnsM.length_eq
            have h52 := blk52_memcpy_wp P ext cfg onExit d hP3 memcpyStack hMemcpy ab post tailPost
              ptr (ls ++ rs) merged R hMLen (by rw [List.length_append]; omega)
              (by rw [List.length_append]; omega) (hPost merged hUnsOrig)
            simpa only [List.length_append] using h52

end VerifiedLibraries.RustStd.Sort
