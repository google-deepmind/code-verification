/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortDefs
public import VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32Decomp
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Pure.IpnsortPure
import VerifiedLibraries.RustStd.Proofs.Pure.DriftsortPure

set_option autoImplicit false

/-!
# ProofLib V5 Tier 0 Proof of `quicksort<u32>` Inlined `small_sort_network` (`len < 33`)

Verifies the `len < 33` sub-CFG of `quicksortU32_l2` starting at block 1 (`[ptr, len]`):
1. `len < 2`: returns immediately (`blk 1 → blk 59`).
2. `2 ≤ len < 18`: sorts `[0..len)` via `sort13_optimal` (`blk 4`, 45 comparators) or
   `sort9_optimal` (`blk 6`, 25 comparators) + `insertion_sort_shift_left` (`blk 13..21`).
3. `18 ≤ len ≤ 32`: sorts `[0..mid)` and `[mid..len)` (`mid = len / 2`), runs the
   bidirectional merge (`blk 52..57`) into the 128-byte local stack buffer `ab 0`,
   copies back via `memcpy(ptr, ab 0, 4 * len)` (`blk 58`), and returns (`blk 59`).
-/

namespace VerifiedLibraries.RustStd.Sort

open AtomSep AtomSep.ABI.V2
open ProofLib.Arm64.V4 ProofLib.Arm64.V5 ProofLib.Core.V5 ProofLib.V4
open VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32Decomp
open VerifiedLibraries.RustStd.Pure

/-! ## 1. `BufReaches` ↔ `wpBlockTerm` Bridge & `u32` Pair Helpers -/

private theorem absEnvMatches_empty (ab : AllocaId → BitVec 64) (b : BlockId) (vs : List Val) :
    AbsEnvMatches ab (entryAbsAt .empty b).reverse vs := by
  have h0 : entryAbsAt .empty b = [] := by simp [entryAbsAt, Mem2RegPlan.empty]
  rw [h0, List.reverse_nil]
  exact absEnvMatches_nil ab vs

private theorem planFieldsRes_empty_quicksort {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    (ab : AllocaId → BitVec 64) (rs : RegEnv) :
    planFieldsRes L quicksortU32_l2.allocas .empty ab rs = L.emp := by
  have hAll : allSlotPartitions quicksortU32_l2.allocas .empty = [(0, [.pad 0 128])] := rfl
  simp [planFieldsRes, hAll, slotFieldsRes, L.emp_sepConj]

private theorem wpBlockTerm_of_bufReaches_empty
    {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hSysFrame : SyscallFrameHyp A .erased cfg onExit)
    (Stop : StepOutcome → BufMem → Prop) (F : Prop_)
    {b : BlockId} {vs : List Val} {m : BufMem}
    (hReach : BufReaches (promoteFn quicksortU32_l2 .empty) (A.symAddr envCtx) ab (A.tlsBase cfg)
      Stop b vs [] m)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m') F)
        (wpBlockTerm A .erased envCtx cfg quicksortU32_l2 ab post tailPost onExit nb nvs))
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m') F) (post vals)) :
    A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m) F)
      (wpBlockTerm A .erased envCtx cfg quicksortU32_l2 ab post tailPost onExit b vs) := by
  let L := A.logic
  have hGen : ∀ b' vs' rs' m',
      BufReaches (promoteFn quicksortU32_l2 .empty) (A.symAddr envCtx) ab (A.tlsBase cfg)
        Stop b' vs' rs' m' →
      rs' = [] →
      L.Entails (L.sepConj (interpBufMem L m') F)
        (wpBlockTerm A .erased envCtx cfg quicksortU32_l2 ab post tailPost onExit b' vs') := by
    intro b' vs' rs' m' hR
    induction hR with
    | done _ _ _ _ h => intro _; exact hJump _ _ _ _ h
    | stepMid b0 vs0 rs0 _ _ hStep hRetStop _ ih =>
      intro hRs
      subst hRs
      have hValid := checkMem2Reg_empty quicksortU32_l2
      have hWf : RegEnvWf Mem2RegPlan.empty.fields [] := ⟨rfl, by intro i f v h; simp at h⟩
      have hAbs := absEnvMatches_empty ab b0 vs0.reverse
      have hStepSound := mem2reg_blockStep_sound A envCtx cfg ab onExit hSysFrame quicksortU32_l2
        .empty hValid (wpBlockTerm A .erased envCtx cfg quicksortU32_l2 ab post tailPost onExit)
        post tailPost b0 vs0 [] hWf hAbs
      rw [planFieldsRes_empty_quicksort L ab [], L.emp_sepConj] at hStepSound
      refine L.entails_trans ?_ (L.entails_trans hStepSound
        (wpBlockTerm_unfold A .erased envCtx cfg quicksortU32_l2 ab post tailPost onExit b0 vs0))
      refine wpFuncM_of_bufFuncMReaches A envCtx cfg onExit hStep ?_
      rintro (⟨nb, nvs, nrs⟩ | ⟨vals, nrs⟩) m1 hM1
      · refine L.sepImp_intro ?_; rw [L.sepConj_comm]
        refine L.pure_sepConj_elim_left fun ⟨hWf', _⟩ => L.sepImp_intro ?_
        have hNrs : nrs = [] := List.eq_nil_of_length_eq_zero hWf'.1
        subst hNrs
        rw [planFieldsRes_empty_quicksort L ab [], L.sepConj_comm, L.emp_sepConj]
        exact ih nb nvs [] m1 hM1 rfl
      · refine L.sepImp_intro ?_
        rw [planFieldsRes_empty_quicksort L ab nrs, L.sepConj_comm, L.emp_sepConj]
        exact hRet vals nrs m1 (hRetStop vals nrs m1 hM1)
  exact hGen b vs [] m hReach rfl

private theorem wpBlockTerm_of_bufReaches_arm64
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {d : Nat}
    (hSysFrame : SyscallFrameHyp (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased cfg onExit)
    (Stop : StepOutcome → BufMem → Prop) (F : SepProp)
    {b : BlockId} {vs : List Val} {m : BufMem}
    (hReach : BufReaches (promoteFn quicksortU32_l2 .empty)
      (arm64V4Arch.symAddr ext) ab (arm64V4Arch.tlsBase cfg) Stop b vs [] m)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      (interpBufMem (inferInstance : AtomSep.IPM.IpmLogic SepProp) m' ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          quicksortU32_l2 ab post tailPost onExit nb nvs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      (interpBufMem (inferInstance : AtomSep.IPM.IpmLogic SepProp) m' ∗ F) ⊢ post vals) :
    (interpBufMem (inferInstance : AtomSep.IPM.IpmLogic SepProp) m ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU32_l2 ab post tailPost onExit b vs :=
  wpBlockTerm_of_bufReaches_empty (progArchN arm64V4Arch .erased P ext cfg onExit d)
    ext cfg ab post tailPost onExit hSysFrame Stop F hReach hJump hRet

private theorem interpBufMem_singleton_init (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    interpBufMem (inferInstance : AtomSep.IPM.IpmLogic SepProp) [BufCell.init a dq bs] =
      ptsTo a dq bs := by
  change (ptsTo a dq bs ∗ emp) = ptsTo a dq bs
  exact AtomSep.sepConj_emp _

private theorem interpBufMem_pair_init_uninit (a1 a2 : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (n : Nat) :
    interpBufMem (inferInstance : AtomSep.IPM.IpmLogic SepProp)
      [BufCell.init a1 dq bs, BufCell.uninit a2 n] =
      (ptsTo a1 dq bs ∗ ptsToUninit a2 n) := by
  change (ptsTo a1 dq bs ∗ ptsToUninit a2 n ∗ emp) = (ptsTo a1 dq bs ∗ ptsToUninit a2 n)
  rw [AtomSep.sepConj_emp]

private theorem bufReaches_bind
    {pfn : PromotedFn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop1 Stop2 : StepOutcome → BufMem → Prop}
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (h1 : BufReaches pfn symAddr ab tls Stop1 b vs rs m)
    (hJump : ∀ nb nvs nrs m', Stop1 (.jump nb nvs nrs) m' →
      BufReaches pfn symAddr ab tls Stop2 nb nvs nrs m')
    (hRet : ∀ vals nrs m', Stop1 (.ret vals nrs) m' → Stop2 (.ret vals nrs) m') :
    BufReaches pfn symAddr ab tls Stop2 b vs rs m := by
  induction h1 with
  | done _ _ _ _ h => exact hJump _ _ _ _ h
  | stepMid b' vs' rs' _ _ hStep hR _ ih =>
    exact .stepMid b' vs' rs' _ _ hStep (fun vals nrs m' h => hRet vals nrs m' (hR vals nrs m' h)) ih

private def packU32Pair (a b : BitVec 32) : BitVec 64 :=
  BitVec.zeroExtend 64 a ||| (BitVec.zeroExtend 64 b <<< 32)

private theorem trunc32_packU32Pair (a b : BitVec 32) :
    BitVec.truncate 32 (packU32Pair a b) = a := by
  ext i hi
  simp [packU32Pair, BitVec.truncate, BitVec.zeroExtend]

private theorem lshr32_packU32Pair (a b : BitVec 32) :
    packU32Pair a b >>> 32 = BitVec.zeroExtend 64 b := by
  ext i hi
  simp only [packU32Pair, BitVec.zeroExtend]
  grind

private theorem leBytes64_packU32Pair (a b : BitVec 32) :
    Arm64.leBytes64 (packU32Pair a b) = Arm64.leBytes32 a ++ Arm64.leBytes32 b := by
  simp only [Arm64.leBytes64, Arm64.leBytes32, AsmCore.leBytes64, AsmCore.leBytes32,
    packU32Pair, BitVec.zeroExtend, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i hi; grind)

private theorem u32ListBytes_drop_take_eight (xs : List (BitVec 32)) {i : Nat}
    (hi : i + 1 < xs.length) :
    ((u32ListBytes xs).drop (4 * i)).take 8 = Arm64.leBytes64 (packU32Pair xs[i] xs[i + 1]) := by
  rw [leBytes64_packU32Pair]
  have h4 := u32ListBytes_drop_take_four xs (by omega : i < xs.length)
  have h4' := u32ListBytes_drop_take_four xs hi
  have hSplit : ((u32ListBytes xs).drop (4 * i)).take 8 =
      ((u32ListBytes xs).drop (4 * i)).take 4 ++
      (((u32ListBytes xs).drop (4 * i)).drop 4).take 4 := by
    change ((u32ListBytes xs).drop (4 * i)).take (4 + 4) = _
    rw [List.take_add]
  rw [hSplit, List.drop_drop, show 4 * i + 4 = 4 * (i + 1) by omega, h4, h4']

private theorem updateBytes_u32ListBytes_pair (xs : List (BitVec 32)) {i : Nat}
    (hi : i + 1 < xs.length) (a b : BitVec 32) :
    updateBytes (u32ListBytes xs) (4 * i) (Arm64.leBytes64 (packU32Pair a b)) =
      u32ListBytes ((xs.set i a).set (i + 1) b) := by
  rw [leBytes64_packU32Pair]
  have h1 := updateBytes_u32ListBytes xs (by omega : i < xs.length) a
  have h2 := updateBytes_u32ListBytes (xs.set i a) (by simp; omega) b
  rw [← h2, ← h1]
  have hLen : (u32ListBytes xs).length = 4 * xs.length := u32ListBytes_length xs
  have hLa : (Arm64.leBytes32 a).length = 4 := by simp [Arm64.leBytes32, AsmCore.leBytes32]
  have hLb : (Arm64.leBytes32 b).length = 4 := by simp [Arm64.leBytes32, AsmCore.leBytes32]
  simp only [updateBytes, List.length_append, hLa, hLb]
  have hEq : 4 * (i + 1) = 4 * i + 4 := by omega
  rw [hEq]
  have hL1 : ((u32ListBytes xs).take (4 * i) ++ Arm64.leBytes32 a).length = 4 * i + 4 := by
    simp [List.length_take, hLen, hLa]; omega
  have hTake : ((u32ListBytes xs).take (4 * i) ++ Arm64.leBytes32 a ++
      (u32ListBytes xs).drop (4 * i + 4)).take (4 * i + 4) =
      (u32ListBytes xs).take (4 * i) ++ Arm64.leBytes32 a := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hDrop : ((u32ListBytes xs).take (4 * i) ++ Arm64.leBytes32 a ++
      (u32ListBytes xs).drop (4 * i + 4)).drop (4 * i + 4 + 4) =
      (u32ListBytes xs).drop (4 * i + (4 + 4)) := by
    rw [List.drop_append, hL1, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show 4 * i + 4 + 4 - (4 * i + 4) = 4 by omega, List.drop_drop,
      show 4 * i + 4 + 4 = 4 * i + (4 + 4) by omega]
  rw [hTake, hDrop]
  simp [List.append_assoc]

private theorem bufCell_read_u32Pair_addr (base addr : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 32)) {i : Nat}
    (hAddr : addr = base + BitVec.ofNat 64 (4 * i))
    (hi : i + 1 < xs.length) (hBound : 4 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base dq (u32ListBytes xs)).read addr .w64 =
      some (.int .w64 (packU32Pair xs[i] xs[i + 1])) := by
  subst hAddr
  have hSub := bv64_sub_base_stride_mul base (stride := 4) (i := i) (by omega)
  have hLen := u32ListBytes_length xs
  have hDrop := u32ListBytes_drop_take_eight xs hi
  have hCond : 4 * i + 8 ≤ 4 * xs.length ∧ 4 * xs.length ≤ 2 ^ 64 := ⟨by omega, hBound⟩
  simp only [BufCell.read, MemW.bytes, hSub, hLen, hCond, and_self, ↓reduceIte, hDrop,
    val_decodeLE_w64_leBytes64]

private theorem bufCell_write_u32Pair_addr (base addr : BitVec 64)
    (xs : List (BitVec 32)) {i : Nat} (a b : BitVec 32)
    (hAddr : addr = base + BitVec.ofNat 64 (4 * i))
    (hi : i + 1 < xs.length) (hBound : 4 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base .full (u32ListBytes xs)).write addr .w64 (.int .w64 (packU32Pair a b)) =
      some [BufCell.init base .full (u32ListBytes ((xs.set i a).set (i + 1) b))] := by
  subst hAddr
  have hSub := bv64_sub_base_stride_mul base (stride := 4) (i := i) (by omega)
  have hLen := u32ListBytes_length xs
  have hCond : 4 * i + 8 ≤ 4 * xs.length ∧ 4 * xs.length ≤ 2 ^ 64 := ⟨by omega, hBound⟩
  simp only [BufCell.write, MemW.bytes, hSub, hLen, hCond, and_self, ↓reduceIte, val_encodeLE_w64,
    updateBytes_u32ListBytes_pair xs hi a b]

/-! ## 2. Reflective Sorting-Network Verifier (`sort13` blk 4 & `sort9` blk 6) -/

private inductive CNode where
  | inp (i : Nat)
  | cmin (a b : Nat)
  | cmax (a b : Nat)
  deriving DecidableEq

private inductive NetVal where
  | param (k : Nat)
  | ptr (off : Nat)
  | const64 (c : BitVec 64)
  | wire32 (id : Nat)
  | wireZext (id : Nat)
  | wireShl32 (id : Nat)
  | pair64 (lo hi : Nat)
  | cmpLt (a b : Nat)
  | cmpGt (a b : Nat)
  deriving DecidableEq

private theorem cmin_bv32_comm (a b : BitVec 32) :
    cmin BitVec.toNat a b = cmin BitVec.toNat b a := by
  simp only [cmin]
  split <;> split <;> try rfl
  · omega
  · exact BitVec.eq_of_toNat_eq (by omega)

private theorem cmax_bv32_comm (a b : BitVec 32) :
    cmax BitVec.toNat a b = cmax BitVec.toNat b a := by
  simp only [cmax]
  split <;> split <;> try rfl
  · omega
  · exact BitVec.eq_of_toNat_eq (by omega)

private theorem cmin_bv32_eq_ult (a b : BitVec 32) :
    (if decide (a < b) then a else b) = cmin BitVec.toNat a b := by
  simp only [cmin, decide_eq_true_eq, BitVec.lt_def]
  split <;> split <;> try rfl
  · omega
  · exact BitVec.eq_of_toNat_eq (by omega)

private theorem cmax_bv32_eq_ult (a b : BitVec 32) :
    (if decide (a < b) then b else a) = cmax BitVec.toNat a b := by
  simp only [cmax, decide_eq_true_eq, BitVec.lt_def]
  split <;> split <;> try rfl
  · omega
  · exact BitVec.eq_of_toNat_eq (by omega)

private theorem cmax_bv32_eq_ugt (a b : BitVec 32) :
    (if decide (b < a) then a else b) = cmax BitVec.toNat a b := by
  rw [cmax_bv32_comm]; exact cmax_bv32_eq_ult b a

private theorem cmin_bv32_eq_ugt (a b : BitVec 32) :
    (if decide (b < a) then b else a) = cmin BitVec.toNat a b := by
  rw [cmin_bv32_comm]; exact cmin_bv32_eq_ult b a

private def evalNodes (xs : List (BitVec 32)) : List CNode → List (BitVec 32)
  | [] => []
  | nd :: rest =>
    let prev := evalNodes xs rest
    let v := match nd with
      | .inp i => xs.getD i 0#32
      | .cmin a b => cmin BitVec.toNat (prev.getD (prev.length - 1 - a) 0#32)
          (prev.getD (prev.length - 1 - b) 0#32)
      | .cmax a b => cmax BitVec.toNat (prev.getD (prev.length - 1 - a) 0#32)
          (prev.getD (prev.length - 1 - b) 0#32)
    v :: prev

private def evalNodeAt (xs : List (BitVec 32)) (nodesRev : List CNode) (id : Nat) : BitVec 32 :=
  let vals := evalNodes xs nodesRev
  vals.getD (vals.length - 1 - id) 0#32

private def nodesWf : List CNode → Prop
  | [] => True
  | nd :: rest =>
    (match nd with
     | .inp _ => True
     | .cmin a b | .cmax a b => a < rest.length ∧ b < rest.length) ∧ nodesWf rest

private theorem evalNodes_length (xs : List (BitVec 32)) (ns : List CNode) :
    (evalNodes xs ns).length = ns.length := by
  induction ns with
  | nil => rfl
  | cons _ _ ih => simp [evalNodes, ih]

private theorem evalNodeAt_cons_lt (xs : List (BitVec 32)) (nd : CNode) (ns : List CNode)
    {id : Nat} (hid : id < ns.length) :
    evalNodeAt xs (nd :: ns) id = evalNodeAt xs ns id := by
  simp only [evalNodeAt, evalNodes, List.length_cons, evalNodes_length]
  have hIdx : ns.length + 1 - 1 - id = (ns.length - 1 - id) + 1 := by omega
  rw [hIdx]; rfl

private theorem evalNodeAt_cons_self (xs : List (BitVec 32)) (nd : CNode) (ns : List CNode) :
    evalNodeAt xs (nd :: ns) ns.length =
      match nd with
      | .inp i => xs.getD i 0#32
      | .cmin a b => cmin BitVec.toNat (evalNodeAt xs ns a) (evalNodeAt xs ns b)
      | .cmax a b => cmax BitVec.toNat (evalNodeAt xs ns a) (evalNodeAt xs ns b) := by
  simp only [evalNodeAt, evalNodes, List.length_cons, evalNodes_length]
  have hZero : ns.length + 1 - 1 - ns.length = 0 := by omega
  rw [hZero]; cases nd <;> rfl

private theorem evalNodeAt_eq_of_getElem? (xs : List (BitVec 32)) (ns : List CNode)
    (hwf : nodesWf ns) {id : Nat} {nd : CNode}
    (hid : id < ns.length) (hGet : ns[ns.length - 1 - id]? = some nd) :
    evalNodeAt xs ns id =
      match nd with
      | .inp i => xs.getD i 0#32
      | .cmin a b => cmin BitVec.toNat (evalNodeAt xs ns a) (evalNodeAt xs ns b)
      | .cmax a b => cmax BitVec.toNat (evalNodeAt xs ns a) (evalNodeAt xs ns b) := by
  induction ns with
  | nil => simp at hid
  | cons hd tl ih =>
    rcases hwf with ⟨hHdWf, hTlWf⟩
    by_cases hTop : id = tl.length
    · subst hTop
      have hZ : (hd :: tl).length - 1 - tl.length = 0 := by simp
      rw [hZ] at hGet; simp at hGet; subst hGet
      rw [evalNodeAt_cons_self]
      cases hd with
      | inp _ => rfl
      | cmin a b =>
        dsimp only
        rw [evalNodeAt_cons_lt xs _ tl hHdWf.1, evalNodeAt_cons_lt xs _ tl hHdWf.2]
      | cmax a b =>
        dsimp only
        rw [evalNodeAt_cons_lt xs _ tl hHdWf.1, evalNodeAt_cons_lt xs _ tl hHdWf.2]
    · have hLt : id < tl.length := by simp at hid; omega
      have hS : (hd :: tl).length - 1 - id = (tl.length - 1 - id) + 1 := by simp; omega
      rw [hS] at hGet; simp at hGet
      have hSubWf : ∀ {a b}, (nd = CNode.cmin a b ∨ nd = CNode.cmax a b) →
          a < tl.length ∧ b < tl.length := by
        intro a b hEq
        have hAux : ∀ (l : List CNode), nodesWf l → ∀ (j : Nat) nd', l[j]? = some nd' →
            ∀ x y, (nd' = CNode.cmin x y ∨ nd' = CNode.cmax x y) →
              x < l.length ∧ y < l.length := by
          intro l hl
          induction l with
          | nil => intro j _ hj; simp at hj
          | cons u v ihv =>
            intro j nd' hj x y hxy
            rcases hl with ⟨hu, hv⟩
            cases j with
            | zero =>
              simp at hj; subst hj
              rcases hxy with rfl | rfl <;> exact ⟨by simp; omega, by simp; omega⟩
            | succ j' =>
              simp at hj
              have ⟨hx, hy⟩ := ihv hv j' nd' hj x y hxy
              exact ⟨by simp; omega, by simp; omega⟩
        exact hAux tl hTlWf (tl.length - 1 - id) nd hGet a b hEq
      have hIh := ih hTlWf hLt hGet
      rw [evalNodeAt_cons_lt xs hd tl hLt, hIh]
      cases nd with
      | inp _ => rfl
      | cmin a b =>
        dsimp only
        have ⟨ha, hb⟩ := hSubWf (Or.inl rfl)
        rw [evalNodeAt_cons_lt xs hd tl ha, evalNodeAt_cons_lt xs hd tl hb]
      | cmax a b =>
        dsimp only
        have ⟨ha, hb⟩ := hSubWf (Or.inr rfl)
        rw [evalNodeAt_cons_lt xs hd tl ha, evalNodeAt_cons_lt xs hd tl hb]

private def interpNetVal (params : List Val) (curPtr : BitVec 64)
    (xs : List (BitVec 32)) (nodesRev : List CNode) : NetVal → Val
  | .param k => params.getD k (.int .w64 0#64)
  | .ptr off => .int .w64 (curPtr + BitVec.ofNat 64 (4 * off))
  | .const64 c => .int .w64 c
  | .wire32 id => .int .w32 (evalNodeAt xs nodesRev id)
  | .wireZext id => .int .w64 (BitVec.zeroExtend 64 (evalNodeAt xs nodesRev id))
  | .wireShl32 id => .int .w64 (BitVec.zeroExtend 64 (evalNodeAt xs nodesRev id) <<< 32)
  | .pair64 lo hi => .int .w64 (packU32Pair (evalNodeAt xs nodesRev lo) (evalNodeAt xs nodesRev hi))
  | .cmpLt a b => .bool (decide (evalNodeAt xs nodesRev a < evalNodeAt xs nodesRev b))
  | .cmpGt a b => .bool (decide (evalNodeAt xs nodesRev b < evalNodeAt xs nodesRev a))

private def netValWf (nNodes : Nat) : NetVal → Prop
  | .param _ | .ptr _ | .const64 _ => True
  | .wire32 id | .wireZext id | .wireShl32 id => id < nNodes
  | .pair64 lo hi | .cmpLt lo hi | .cmpGt lo hi => lo < nNodes ∧ hi < nNodes

/-- @[inv_witness netValWf reachable]
    Parameter nodes are well-formed for any node table size. -/
private theorem netValWf_init (nNodes k : Nat) : netValWf nNodes (.param k) := trivial

private theorem netValWf_mono {n1 n2 : Nat} (hle : n1 ≤ n2) {nv : NetVal} (h : netValWf n1 nv) :
    netValWf n2 nv := by
  cases nv with
  | param _ | ptr _ | const64 _ => trivial
  | wire32 _ | wireZext _ | wireShl32 _ => exact Nat.lt_of_lt_of_le h hle
  | pair64 _ _ | cmpLt _ _ | cmpGt _ _ => exact ⟨Nat.lt_of_lt_of_le h.1 hle, Nat.lt_of_lt_of_le h.2 hle⟩

private theorem interpNetVal_cons (params : List Val) (curPtr : BitVec 64)
    (xs : List (BitVec 32)) (nd : CNode) (ns : List CNode) {nv : NetVal}
    (hwf : netValWf ns.length nv) :
    interpNetVal params curPtr xs (nd :: ns) nv = interpNetVal params curPtr xs ns nv := by
  cases nv with
  | param _ | ptr _ | const64 _ => rfl
  | wire32 id | wireZext id | wireShl32 id =>
    simp only [interpNetVal, evalNodeAt_cons_lt xs nd ns hwf]
  | pair64 a b | cmpLt a b | cmpGt a b =>
    simp only [interpNetVal, evalNodeAt_cons_lt xs nd ns hwf.1, evalNodeAt_cons_lt xs nd ns hwf.2]

private def stepNetOp (op : Op) (nodesRev : List CNode) (slots : List Nat) (env : List NetVal) :
    Option (List CNode × List Nat × List NetVal) :=
  match op with
  | .pure (.const .w64 c) [] =>
    some (nodesRev, slots, .const64 c :: env)
  | .pure (.bin .add .w64) [a, b] =>
    match env[a]?, env[b]? with
    | some (.ptr o), some (.const64 c) =>
      if c.toNat % 4 == 0 && 4 * (o + c.toNat / 4) < 2 ^ 64 then
        some (nodesRev, slots, .ptr (o + c.toNat / 4) :: env)
      else none
    | _, _ => none
  | .load .w64 a =>
    match env[a]? with
    | some (.ptr o) =>
      if h : o + 1 < slots.length then
        some (nodesRev, slots, .pair64 slots[o] slots[o + 1] :: env)
      else none
    | _ => none
  | .load .w32 a =>
    match env[a]? with
    | some (.ptr o) =>
      if h : o < slots.length then
        some (nodesRev, slots, .wire32 slots[o] :: env)
      else none
    | _ => none
  | .store .w32 a v =>
    match env[a]?, env[v]? with
    | some (.ptr o), some (.wire32 id) =>
      if o < slots.length then
        some (nodesRev, slots.set o id, env)
      else none
    | _, _ => none
  | .store .w64 a v =>
    match env[a]?, env[v]? with
    | some (.ptr o), some (.pair64 lo hi) =>
      if o + 1 < slots.length then
        some (nodesRev, (slots.set o lo).set (o + 1) hi, env)
      else none
    | _, _ => none
  | .pure (.trunc .w64 .w32) [a] =>
    match env[a]? with
    | some (.pair64 lo _) => some (nodesRev, slots, .wire32 lo :: env)
    | some (.wireZext id) => some (nodesRev, slots, .wire32 id :: env)
    | _ => none
  | .pure (.zext .w32 .w64) [a] =>
    match env[a]? with
    | some (.wire32 id) => some (nodesRev, slots, .wireZext id :: env)
    | _ => none
  | .pure (.bin .lshr .w64) [a, b] =>
    match env[a]?, env[b]? with
    | some (.pair64 _ hi), some (.const64 c) =>
      if c == 32#64 then some (nodesRev, slots, .wireZext hi :: env) else none
    | _, _ => none
  | .pure (.bin .shl .w64) [a, b] =>
    match env[a]?, env[b]? with
    | some (.wireZext id), some (.const64 c) =>
      if c == 32#64 then some (nodesRev, slots, .wireShl32 id :: env) else none
    | _, _ => none
  | .pure (.bin .or .w64) [a, b] =>
    match env[a]?, env[b]? with
    | some (.wireZext lo), some (.wireShl32 hi) =>
      some (nodesRev, slots, .pair64 lo hi :: env)
    | some (.wireShl32 hi), some (.wireZext lo) =>
      some (nodesRev, slots, .pair64 lo hi :: env)
    | _, _ => none
  | .pure (.cmp .ult .w32) [a, b] =>
    match env[a]?, env[b]? with
    | some (.wire32 x), some (.wire32 y) => some (nodesRev, slots, .cmpLt x y :: env)
    | _, _ => none
  | .pure (.cmp .ugt .w32) [a, b] =>
    match env[a]?, env[b]? with
    | some (.wire32 x), some (.wire32 y) => some (nodesRev, slots, .cmpGt x y :: env)
    | _, _ => none
  | .pure (.select (.int .w32)) [c, t, f] =>
    match env[c]?, env[t]?, env[f]? with
    | some (.cmpLt x y), some (.wire32 t'), some (.wire32 f') =>
      if x == t' && y == f' then
        some (.cmin x y :: nodesRev, slots, .wire32 nodesRev.length :: env)
      else if x == f' && y == t' then
        some (.cmax x y :: nodesRev, slots, .wire32 nodesRev.length :: env)
      else none
    | some (.cmpGt x y), some (.wire32 t'), some (.wire32 f') =>
      if x == t' && y == f' then
        some (.cmax x y :: nodesRev, slots, .wire32 nodesRev.length :: env)
      else if x == f' && y == t' then
        some (.cmin x y :: nodesRev, slots, .wire32 nodesRev.length :: env)
      else none
    | _, _, _ => none
  | _ => none

private def runNetOps : List Op → List CNode → List Nat → List NetVal →
    Option (List CNode × List Nat × List NetVal)
  | [], ns, slots, env => some (ns, slots, env)
  | op :: rest, ns, slots, env =>
    match stepNetOp op ns slots env with
    | none => none
    | some (ns', slots', env') => runNetOps rest ns' slots' env'

private def findNodeRev (nodesRev : List CNode) (pred : CNode → Bool) : Option Nat :=
  let rec go : List CNode → Nat → Option Nat
    | [], _ => none
    | nd :: rest, k => if pred nd then some k else go rest (k - 1)
  go nodesRev (nodesRev.length - 1)

private theorem findNodeRev_go_sound (pred : CNode → Bool) (ns : List CNode) (k : Nat)
    (hk : k + 1 = ns.length) {id : Nat} (h : findNodeRev.go pred ns k = some id) :
    id < ns.length ∧ ∃ nd, ns[ns.length - 1 - id]? = some nd ∧ pred nd = true := by
  induction ns generalizing k with
  | nil => simp [findNodeRev.go] at h
  | cons nd rest ih =>
    simp only [findNodeRev.go] at h
    simp only [List.length_cons] at hk ⊢
    split at h
    · rename_i hp
      injection h with hEq; subst hEq
      have hSub : rest.length - k = 0 := by omega
      exact ⟨by omega, nd, by simp [hSub], hp⟩
    · cases rest with
      | nil => simp [findNodeRev.go] at h
      | cons nd2 rest2 =>
        have hk' : k - 1 + 1 = (nd2 :: rest2).length := by simp at hk ⊢; omega
        obtain ⟨hLt, nd', hGet, hp⟩ := ih (k - 1) hk' h
        have hSub : (nd2 :: rest2).length + 1 - 1 - id =
            ((nd2 :: rest2).length - 1 - id) + 1 := by omega
        exact ⟨by omega, nd', by rw [hSub]; simpa using hGet, hp⟩

private theorem findNodeRev_sound (ns : List CNode) (pred : CNode → Bool) {id : Nat}
    (h : findNodeRev ns pred = some id) :
    id < ns.length ∧ ∃ nd, ns[ns.length - 1 - id]? = some nd ∧ pred nd = true := by
  cases ns with
  | nil => simp [findNodeRev, findNodeRev.go] at h
  | cons nd rest =>
    exact findNodeRev_go_sound pred (nd :: rest) rest.length (by simp) h

private def checkNetMatchesPairs (n : Nat) (pairs : List (Nat × Nat))
    (nodesRev : List CNode) (finalSlots : List Nat) : Bool :=
  let rec go (ps : List (Nat × Nat)) (slots : List Nat) : Option (List Nat) :=
    match ps with
    | [] => some slots
    | (i, j) :: rest => do
      let a ← slots[i]?
      let b ← slots[j]?
      let kLo ← findNodeRev nodesRev (fun nd => nd == .cmin a b || nd == .cmin b a)
      let kHi ← findNodeRev nodesRev (fun nd => nd == .cmax a b || nd == .cmax b a)
      go rest ((slots.set i kLo).set j kHi)
  match go pairs (List.range n) with
  | some s => s == finalSlots
  | none => false

private def initNetNodesRev (n : Nat) : List CNode :=
  ((List.range n).map CNode.inp).reverse

private theorem initNetNodesRev_length (n : Nat) : (initNetNodesRev n).length = n := by
  simp [initNetNodesRev]

/-- @[inv_witness nodesWf reachable]
    Initial input node list is well-formed for any input width `n`. -/
private theorem initNetNodesRev_wf (n : Nat) : nodesWf (initNetNodesRev n) := by
  have hAux : ∀ l : List Nat, nodesWf (l.map CNode.inp) := by
    intro l; induction l with
    | nil => trivial
    | cons _ _ ih => exact ⟨trivial, ih⟩
  simpa [initNetNodesRev, List.map_reverse] using hAux (List.range n).reverse

private theorem initNetNodesRev_eval (xs : List (BitVec 32)) (n : Nat)
    {i : Nat} (hi : i < n) :
    evalNodeAt xs (initNetNodesRev n) i = xs.getD i 0#32 := by
  have hGet : (initNetNodesRev n)[(initNetNodesRev n).length - 1 - i]? = some (.inp i) := by
    simp only [initNetNodesRev, List.length_reverse, List.length_map, List.length_range]
    rw [List.getElem?_reverse (by simp; omega)]
    simp [show n - 1 - (n - 1 - i) = i by omega, hi]
  rw [evalNodeAt_eq_of_getElem? xs (initNetNodesRev n) (initNetNodesRev_wf n)
    (by simp [initNetNodesRev, hi]) hGet]

private def checkSortNetBlock (fn : V4Fn) (blkId n : Nat) (pairs : List (Nat × Nat)) : Bool :=
  match fn.blocks[blkId]? with
  | none => false
  | some blk =>
    let initEnv : List NetVal := [.param 5, .param 4, .param 3, .ptr 0, .param 1, .param 0]
    match runNetOps blk.ops (initNetNodesRev n) (List.range n) initEnv with
    | none => false
    | some (nodesRev, slots, env) =>
      let expectedTerm : List (Option NetVal) :=
        [some (.param 0), some (.param 1), some (.ptr 0), some (.param 3),
         some (.const64 (BitVec.ofNat 64 n)), some (.param 4), some (.param 5)]
      let termOk := match blk.term with
        | .br 8 argVars => argVars.map (fun v => env[v]?) == expectedTerm
        | _ => false
      termOk && checkNetMatchesPairs n pairs nodesRev slots

private theorem checkSortNet_blk4 :
    checkSortNetBlock quicksortU32_l2 4 13 Pure.sort13Pairs = true := by decide

private theorem checkSortNet_blk6 :
    checkSortNetBlock quicksortU32_l2 6 9 Pure.sort9Pairs = true := by decide

private theorem envGet_map_interp (params : List Val) (curPtr : BitVec 64)
    (sub : List (BitVec 32)) (ns : List CNode) (env : List NetVal) {v : Nat} {nv : NetVal}
    (h : env[v]? = some nv) :
    envGet (env.map (interpNetVal params curPtr sub ns)) v =
      interpNetVal params curPtr sub ns nv := by
  simp [envGet, h]

private theorem memMatchesSlots_set (sub curSub : List (BitVec 32)) (ns : List CNode)
    (slots : List Nat) (n : Nat)
    (hLen : curSub.length = sub.length) (hSLen : slots.length = n) (hn : n ≤ sub.length)
    (hMatch : ∀ i (hi : i < n), curSub[i]'(by omega) = evalNodeAt sub ns (slots[i]'(by omega)))
    (hDrop : curSub.drop n = sub.drop n)
    {o id : Nat} (ho : o < n) :
    (curSub.set o (evalNodeAt sub ns id)).length = sub.length ∧
    (∀ i (hi : i < n), (curSub.set o (evalNodeAt sub ns id))[i]'(by simp; omega) =
      evalNodeAt sub ns ((slots.set o id)[i]'(by simp; omega))) ∧
    (curSub.set o (evalNodeAt sub ns id)).drop n = sub.drop n := by
  refine ⟨by simp [hLen], ?_, ?_⟩
  · intro i hi
    by_cases hEq : i = o
    · subst hEq; simp
    · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      exact hMatch i hi
  · rw [← hDrop]
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    simp only [List.getElem_drop]
    rw [List.getElem_set_ne (by omega)]

private theorem stepNetOp_sound
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {params : List Val} {curPtr : BitVec 64} {sub curSub : List (BitVec 32)} {n : Nat}
    {op : Op} {ns ns' : List CNode} {slots slots' : List Nat} {env env' : List NetVal}
    {rest : List PromotedOp} {k : List Val → RegEnv → FuncM StepOutcome}
    {Q : StepOutcome → BufMem → Prop}
    (hStep : stepNetOp op ns slots env = some (ns', slots', env'))
    (hWf : nodesWf ns)
    (hSlotsWf : ∀ s ∈ slots, s < ns.length)
    (hEnvWf : ∀ v ∈ env, netValWf ns.length v)
    (hSLen : slots.length = n) (hn : n ≤ sub.length) (hBound : 4 * sub.length ≤ 2 ^ 64)
    (hCurLen : curSub.length = sub.length)
    (hMatch : ∀ i (hi : i < n), curSub[i]'(by omega) = evalNodeAt sub ns (slots[i]'(by omega)))
    (hDrop : curSub.drop n = sub.drop n)
    (hCont : ∀ curSub',
      nodesWf ns' →
      ns.length ≤ ns'.length →
      (∀ s ∈ slots', s < ns'.length) →
      (∀ v ∈ env', netValWf ns'.length v) →
      (hSLen' : slots'.length = n) →
      (hCurLen' : curSub'.length = sub.length) →
      (∀ i (hi : i < n), curSub'[i]'(by omega) = evalNodeAt sub ns' (slots'[i]'(by omega))) →
      curSub'.drop n = sub.drop n →
      (∀ i < ns.length, evalNodeAt sub ns' i = evalNodeAt sub ns i) →
      BufFuncMReaches [BufCell.init curPtr .full (u32ListBytes curSub')]
        (evalPromotedOps symAddr ab tls rest (env'.map (interpNetVal params curPtr sub ns')) [] k) Q) :
    BufFuncMReaches [BufCell.init curPtr .full (u32ListBytes curSub)]
      (evalPromotedOps symAddr ab tls (.orig op :: rest)
        (env.map (interpNetVal params curPtr sub ns)) [] k) Q := by
  have hSame : ∀ i < ns.length, evalNodeAt sub ns i = evalNodeAt sub ns i := fun _ _ => rfl
  have hPushPure : ∀ (pop : CorePureOp) (argVars : List VarId) (nv : NetVal),
      ns' = ns → slots' = slots → env' = nv :: env →
      netValWf ns.length nv →
      evalCorePureOp symAddr ab tls pop (envGetList (env.map (interpNetVal params curPtr sub ns)) argVars) =
        interpNetVal params curPtr sub ns nv →
      BufFuncMReaches [BufCell.init curPtr .full (u32ListBytes curSub)]
        (evalPromotedOps symAddr ab tls (.orig (.pure pop argVars) :: rest)
          (env.map (interpNetVal params curPtr sub ns)) [] k) Q := by
    intro pop argVars nv hNs hSl hEv hNvWf hEval
    subst hNs; subst hSl; subst hEv
    simp only [evalPromotedOps, hEval]
    exact hCont curSub hWf (Nat.le_refl _) hSlotsWf
      (by intro v hv; simp at hv; rcases hv with rfl | hv; exact hNvWf; exact hEnvWf v hv)
      hSLen hCurLen hMatch hDrop hSame
  have hPushNode : ∀ (pop : CorePureOp) (argVars : List VarId) (nd : CNode),
      ns' = nd :: ns → slots' = slots → env' = .wire32 ns.length :: env →
      (match nd with | .inp _ => True | .cmin a b | .cmax a b => a < ns.length ∧ b < ns.length) →
      evalCorePureOp symAddr ab tls pop (envGetList (env.map (interpNetVal params curPtr sub ns)) argVars) =
        interpNetVal params curPtr sub (nd :: ns) (.wire32 ns.length) →
      BufFuncMReaches [BufCell.init curPtr .full (u32ListBytes curSub)]
        (evalPromotedOps symAddr ab tls (.orig (.pure pop argVars) :: rest)
          (env.map (interpNetVal params curPtr sub ns)) [] k) Q := by
    intro pop argVars nd hNs hSl hEv hNdWf hEval
    subst hNs; subst hSl; subst hEv
    have hMapEq : env.map (interpNetVal params curPtr sub (nd :: ns)) =
        env.map (interpNetVal params curPtr sub ns) :=
      List.map_congr_left fun v hv => interpNetVal_cons _ _ _ _ _ (hEnvWf v hv)
    simp only [evalPromotedOps, hEval]
    rw [← hMapEq]
    exact hCont curSub ⟨hNdWf, hWf⟩ (by simp)
      (fun s hs => by simp; have := hSlotsWf s hs; omega)
      (by intro v hv; simp at hv; rcases hv with rfl | hv; simp [netValWf]; exact netValWf_mono (by simp) (hEnvWf v hv))
      hSLen hCurLen
      (fun i hi => by rw [evalNodeAt_cons_lt _ _ _ (hSlotsWf _ (List.getElem_mem _))]; exact hMatch i hi)
      hDrop (fun i hi => evalNodeAt_cons_lt _ _ _ hi)
  cases op with
  | pure pop argVars =>
    cases pop with
    | const w c =>
      cases w <;> cases argVars <;> simp only [stepNetOp] at hStep <;> try contradiction
      injection hStep with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
      exact hPushPure _ _ (.const64 c) rfl rfl rfl trivial rfl
    | bin bop w =>
      cases bop <;> cases w <;> try (simp [stepNetOp] at hStep)
      all_goals (
        rcases argVars with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp at hStep)
        split at hStep <;> try contradiction)
      · rename_i o c hA hB
        split at hStep <;> try contradiction
        rename_i hCond; injection hStep with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
        have hCeq : c = BitVec.ofNat 64 (4 * (c.toNat / 4)) := by
          apply BitVec.eq_of_toNat_eq; simp; omega
        have hAdd : curPtr + BitVec.ofNat 64 (4 * o) + c =
            curPtr + BitVec.ofNat 64 (4 * (o + c.toNat / 4)) := by
          rw [hCeq, BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp; omega
        exact hPushPure _ _ (.ptr (o + c.toNat / 4)) rfl rfl rfl trivial
          (by simp only [envGetList, List.map_cons, List.map_nil, envGet_map_interp _ _ _ _ _ hA,
                envGet_map_interp _ _ _ _ _ hB, interpNetVal, evalCorePureOp, argAt, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt,
                ↓reduceDIte, evalBinOp, hAdd])
      · rename_i lo hi hA hB
        injection hStep with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
        exact hPushPure _ _ (.pair64 lo hi) rfl rfl rfl
          ⟨hEnvWf _ (List.mem_of_getElem? hA), hEnvWf _ (List.mem_of_getElem? hB)⟩
          (by simp only [envGetList, List.map_cons, List.map_nil, envGet_map_interp _ _ _ _ _ hA,
                envGet_map_interp _ _ _ _ _ hB, interpNetVal, evalCorePureOp, argAt, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt,
                ↓reduceDIte, evalBinOp, packU32Pair])
      · rename_i hi lo hA hB
        injection hStep with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
        exact hPushPure _ _ (.pair64 lo hi) rfl rfl rfl
          ⟨hEnvWf _ (List.mem_of_getElem? hB), hEnvWf _ (List.mem_of_getElem? hA)⟩
          (by simp only [envGetList, List.map_cons, List.map_nil, envGet_map_interp _ _ _ _ _ hA,
                envGet_map_interp _ _ _ _ _ hB, interpNetVal, evalCorePureOp, argAt, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt,
                ↓reduceDIte, evalBinOp, packU32Pair, BitVec.or_comm])
      · rename_i id c hA hB
        split at hStep <;> try contradiction
        rename_i hc; subst hc
        injection hStep with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
        exact hPushPure _ _ (.wireShl32 id) rfl rfl rfl (hEnvWf (.wireZext id) (List.mem_of_getElem? hA))
          (by simp only [envGetList, List.map_cons, List.map_nil, envGet_map_interp _ _ _ _ _ hA,
                envGet_map_interp _ _ _ _ _ hB, interpNetVal, evalCorePureOp, argAt, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt,
                ↓reduceDIte, evalBinOp]; rfl)
      · rename_i lo hi c hA hB
        split at hStep <;> try contradiction
        rename_i hc; subst hc
        injection hStep with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
        exact hPushPure _ _ (.wireZext hi) rfl rfl rfl (hEnvWf (.pair64 lo hi) (List.mem_of_getElem? hA)).2
          (by simp only [envGetList, List.map_cons, List.map_nil, envGet_map_interp _ _ _ _ _ hA,
                envGet_map_interp _ _ _ _ _ hB, interpNetVal, evalCorePureOp, argAt, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt,
                ↓reduceDIte, evalBinOp]
              exact congrArg (Val.int .w64) (lshr32_packU32Pair _ _))
    | trunc wf wt =>
      cases wf <;> cases wt <;> try (simp [stepNetOp] at hStep)
      rcases argVars with _ | ⟨a, _ | _⟩ <;> try (simp at hStep)
      split at hStep <;> try contradiction
      · rename_i lo hi hA
        injection hStep with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
        exact hPushPure _ _ (.wire32 lo) rfl rfl rfl (hEnvWf (.pair64 lo hi) (List.mem_of_getElem? hA)).1
          (by simp only [envGetList, List.map_cons, List.map_nil, envGet_map_interp _ _ _ _ _ hA,
                interpNetVal, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
                Option.getD_some, Val.asInt, ↓reduceDIte]
              exact congrArg (Val.int .w32) (trunc32_packU32Pair _ _))
      · rename_i id hA
        injection hStep with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
        exact hPushPure _ _ (.wire32 id) rfl rfl rfl (hEnvWf (.wireZext id) (List.mem_of_getElem? hA))
          (by simp only [envGetList, List.map_cons, List.map_nil, envGet_map_interp _ _ _ _ _ hA,
                interpNetVal, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
                Option.getD_some, Val.asInt, ↓reduceDIte]
              exact congrArg (Val.int .w32) (by
                change BitVec.truncate 32 (BitVec.zeroExtend 64 (evalNodeAt sub ns id)) = _
                exact bv32_trunc_zext64 _))
    | zext wf wt =>
      cases wf <;> cases wt <;> try (simp [stepNetOp] at hStep)
      rcases argVars with _ | ⟨a, _ | _⟩ <;> try (simp at hStep)
      split at hStep <;> try contradiction
      rename_i id hA
      injection hStep with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
      exact hPushPure _ _ (.wireZext id) rfl rfl rfl (hEnvWf (.wire32 id) (List.mem_of_getElem? hA))
        (by simp only [envGetList, List.map_cons, List.map_nil, envGet_map_interp _ _ _ _ _ hA,
              interpNetVal, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
              Option.getD_some, Val.asInt, ↓reduceDIte])
    | cmp pred w =>
      cases pred <;> cases w <;> try (simp [stepNetOp] at hStep)
      all_goals (
        rcases argVars with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp at hStep)
        split at hStep <;> try contradiction
        rename_i x y hA hB
        injection hStep with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩)
      · exact hPushPure _ _ (.cmpLt x y) rfl rfl rfl
          ⟨hEnvWf _ (List.mem_of_getElem? hA), hEnvWf _ (List.mem_of_getElem? hB)⟩
          (by simp only [envGetList, List.map_cons, List.map_nil, envGet_map_interp _ _ _ _ _ hA,
                envGet_map_interp _ _ _ _ _ hB, interpNetVal, evalCorePureOp, argAt, Val.asInt,
                evalCmpPred]; rfl)
      · exact hPushPure _ _ (.cmpGt x y) rfl rfl rfl
          ⟨hEnvWf _ (List.mem_of_getElem? hA), hEnvWf _ (List.mem_of_getElem? hB)⟩
          (by simp only [envGetList, List.map_cons, List.map_nil, envGet_map_interp _ _ _ _ _ hA,
                envGet_map_interp _ _ _ _ _ hB, interpNetVal, evalCorePureOp, argAt, Val.asInt,
                evalCmpPred]; rfl)
    | select ty =>
      cases ty with
      | bool | v128 => simp [stepNetOp] at hStep
      | int w =>
        cases w <;> try (simp [stepNetOp] at hStep)
        rcases argVars with _ | ⟨c, _ | ⟨t, _ | ⟨f, _ | _⟩⟩⟩ <;> try (simp at hStep)
        split at hStep <;> try contradiction
        · rename_i x y t' f' hC hT hF
          have hXY := hEnvWf _ (List.mem_of_getElem? hC)
          split at hStep
          · rename_i hEqs; rcases hEqs with ⟨rfl, rfl⟩
            injection hStep with hS; rcases hS with ⟨rfl, rfl, rfl⟩
            exact hPushNode _ _ (.cmin x y) rfl rfl rfl hXY
              (by simp only [envGetList, List.map_cons, List.map_nil,
                    envGet_map_interp _ _ _ _ _ hC, envGet_map_interp _ _ _ _ _ hT,
                    envGet_map_interp _ _ _ _ _ hF, interpNetVal, evalCorePureOp, argAt,
                    Val.asBool, evalNodeAt_cons_self]
                  rw [← cmin_bv32_eq_ult]; cases decide (evalNodeAt sub ns x < evalNodeAt sub ns y) <;> rfl)
          · split at hStep <;> try contradiction
            rename_i hEqs; rcases hEqs with ⟨rfl, rfl⟩
            injection hStep with hS; rcases hS with ⟨rfl, rfl, rfl⟩
            exact hPushNode _ _ (.cmax x y) rfl rfl rfl hXY
              (by simp only [envGetList, List.map_cons, List.map_nil,
                    envGet_map_interp _ _ _ _ _ hC, envGet_map_interp _ _ _ _ _ hT,
                    envGet_map_interp _ _ _ _ _ hF, interpNetVal, evalCorePureOp, argAt,
                    Val.asBool, evalNodeAt_cons_self]
                  rw [← cmax_bv32_eq_ult]; cases decide (evalNodeAt sub ns x < evalNodeAt sub ns y) <;> rfl)
        · rename_i x y t' f' hC hT hF
          have hXY := hEnvWf _ (List.mem_of_getElem? hC)
          split at hStep
          · rename_i hEqs; rcases hEqs with ⟨rfl, rfl⟩
            injection hStep with hS; rcases hS with ⟨rfl, rfl, rfl⟩
            exact hPushNode _ _ (.cmax x y) rfl rfl rfl hXY
              (by simp only [envGetList, List.map_cons, List.map_nil,
                    envGet_map_interp _ _ _ _ _ hC, envGet_map_interp _ _ _ _ _ hT,
                    envGet_map_interp _ _ _ _ _ hF, interpNetVal, evalCorePureOp, argAt,
                    Val.asBool, evalNodeAt_cons_self]
                  rw [← cmax_bv32_eq_ugt]; cases decide (evalNodeAt sub ns y < evalNodeAt sub ns x) <;> rfl)
          · split at hStep <;> try contradiction
            rename_i hEqs; rcases hEqs with ⟨rfl, rfl⟩
            injection hStep with hS; rcases hS with ⟨rfl, rfl, rfl⟩
            exact hPushNode _ _ (.cmin x y) rfl rfl rfl hXY
              (by simp only [envGetList, List.map_cons, List.map_nil,
                    envGet_map_interp _ _ _ _ _ hC, envGet_map_interp _ _ _ _ _ hT,
                    envGet_map_interp _ _ _ _ _ hF, interpNetVal, evalCorePureOp, argAt,
                    Val.asBool, evalNodeAt_cons_self]
                  rw [← cmin_bv32_eq_ugt]; cases decide (evalNodeAt sub ns y < evalNodeAt sub ns x) <;> rfl)
    | _ => simp [stepNetOp] at hStep
  | load w a =>
    cases w <;> simp only [stepNetOp] at hStep <;> try contradiction
    · split at hStep <;> try contradiction
      rename_i o hA
      split at hStep <;> try contradiction
      rename_i ho
      injection hStep with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
      have hRead := bufCell_read_u32List_addr curPtr (curPtr + BitVec.ofNat 64 (4 * o)) .full
        curSub (i := o) rfl (by omega) (by omega)
      have hSlotEq : curSub[o]'(by omega) = evalNodeAt sub ns slots[o] := hMatch o (by omega)
      rw [hSlotEq] at hRead
      refine buf_step_load_at 0 (by rw [envGet_map_interp _ _ _ _ _ hA]; rfl) rfl hRead ?_
      exact hCont curSub hWf (Nat.le_refl _) hSlotsWf
        (by intro v hv; simp at hv; rcases hv with rfl | hv; exact hSlotsWf _ (List.getElem_mem ho); exact hEnvWf v hv)
        hSLen hCurLen hMatch hDrop hSame
    · split at hStep <;> try contradiction
      rename_i o hA
      split at hStep <;> try contradiction
      rename_i ho
      injection hStep with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
      have hRead := bufCell_read_u32Pair_addr curPtr (curPtr + BitVec.ofNat 64 (4 * o)) .full
        curSub (i := o) rfl (by omega) (by omega)
      have hS0 : curSub[o]'(by omega) = evalNodeAt sub ns slots[o] := hMatch o (by omega)
      have hS1 : curSub[o + 1]'(by omega) = evalNodeAt sub ns slots[o + 1] := hMatch (o + 1) (by omega)
      rw [hS0, hS1] at hRead
      refine buf_step_load_at 0 (by rw [envGet_map_interp _ _ _ _ _ hA]; rfl) rfl hRead ?_
      exact hCont curSub hWf (Nat.le_refl _) hSlotsWf
        (by intro v hv; simp at hv; rcases hv with rfl | hv
            exact ⟨hSlotsWf _ (List.getElem_mem (by omega)), hSlotsWf _ (List.getElem_mem ho)⟩
            exact hEnvWf v hv)
        hSLen hCurLen hMatch hDrop hSame
  | store w a v =>
    cases w <;> simp only [stepNetOp] at hStep <;> try contradiction
    · split at hStep <;> try contradiction
      rename_i o id hA hV
      split at hStep <;> try contradiction
      rename_i ho
      injection hStep with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
      have hWrite := bufCell_write_u32List_addr curPtr (curPtr + BitVec.ofNat 64 (4 * o))
        curSub (i := o) (evalNodeAt sub ns id) rfl (by omega) (by omega)
      refine buf_step_store_at 0 (by rw [envGet_map_interp _ _ _ _ _ hA]; rfl)
        (by rw [envGet_map_interp _ _ _ _ _ hV]; rfl) rfl hWrite ?_
      have hId : id < ns.length := hEnvWf (.wire32 id) (List.mem_of_getElem? hV)
      have ⟨hL', hM', hD'⟩ := memMatchesSlots_set sub curSub ns slots n hCurLen hSLen hn hMatch hDrop
        (o := o) (id := id) (by omega)
      exact hCont (curSub.set o (evalNodeAt sub ns id)) hWf (Nat.le_refl _)
        (fun s hs => by
          rcases List.mem_or_eq_of_mem_set hs with hMem | rfl
          · exact hSlotsWf s hMem
          · exact hId)
        hEnvWf (by simp [hSLen]) hL' hM' hD' hSame
    · split at hStep <;> try contradiction
      rename_i o lo hi hA hV
      split at hStep <;> try contradiction
      rename_i ho
      injection hStep with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
      have hWrite := bufCell_write_u32Pair_addr curPtr (curPtr + BitVec.ofNat 64 (4 * o))
        curSub (i := o) (evalNodeAt sub ns lo) (evalNodeAt sub ns hi) rfl (by omega) (by omega)
      refine buf_step_store_at 0 (by rw [envGet_map_interp _ _ _ _ _ hA]; rfl)
        (by rw [envGet_map_interp _ _ _ _ _ hV]; rfl) rfl hWrite ?_
      have ⟨hLo, hHi⟩ := hEnvWf (.pair64 lo hi) (List.mem_of_getElem? hV)
      have ⟨hL1, hM1, hD1⟩ := memMatchesSlots_set sub curSub ns slots n hCurLen hSLen hn hMatch hDrop
        (o := o) (id := lo) (by omega)
      have ⟨hL2, hM2, hD2⟩ := memMatchesSlots_set sub (curSub.set o (evalNodeAt sub ns lo)) ns
        (slots.set o lo) n hL1 (by simp [hSLen]) hn hM1 hD1 (o := o + 1) (id := hi) (by omega)
      exact hCont ((curSub.set o (evalNodeAt sub ns lo)).set (o + 1) (evalNodeAt sub ns hi)) hWf (Nat.le_refl _)
        (fun s hs => by
          rcases List.mem_or_eq_of_mem_set hs with hMem | rfl
          · rcases List.mem_or_eq_of_mem_set hMem with hMem2 | rfl
            · exact hSlotsWf s hMem2
            · exact hLo
          · exact hHi)
        hEnvWf (by simp [hSLen]) hL2 hM2 hD2 hSame
  | _ => simp [stepNetOp] at hStep

private theorem runNetOps_sound
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {params : List Val} {curPtr : BitVec 64} {sub : List (BitVec 32)} {n : Nat}
    {ops : List Op} {k : List Val → RegEnv → FuncM StepOutcome} {Q : StepOutcome → BufMem → Prop} :
    ∀ {ns ns' : List CNode} {slots slots' : List Nat} {env env' : List NetVal}
      {curSub : List (BitVec 32)},
    runNetOps ops ns slots env = some (ns', slots', env') →
    nodesWf ns →
    (∀ s ∈ slots, s < ns.length) →
    (∀ v ∈ env, netValWf ns.length v) →
    (hSLen : slots.length = n) → (hn : n ≤ sub.length) → 4 * sub.length ≤ 2 ^ 64 →
    (hCurLen : curSub.length = sub.length) →
    (∀ i (hi : i < n), curSub[i]'(by omega) = evalNodeAt sub ns (slots[i]'(by omega))) →
    curSub.drop n = sub.drop n →
    (∀ curSub',
      nodesWf ns' →
      (hSLen' : slots'.length = n) →
      (hCurLen' : curSub'.length = sub.length) →
      (∀ i (hi : i < n), curSub'[i]'(by omega) = evalNodeAt sub ns' (slots'[i]'(by omega))) →
      curSub'.drop n = sub.drop n →
      (∀ i < ns.length, evalNodeAt sub ns' i = evalNodeAt sub ns i) →
      BufFuncMReaches [BufCell.init curPtr .full (u32ListBytes curSub')]
        (k (env'.map (interpNetVal params curPtr sub ns')) []) Q) →
    BufFuncMReaches [BufCell.init curPtr .full (u32ListBytes curSub)]
      (evalPromotedOps symAddr ab tls (ops.map PromotedOp.orig)
        (env.map (interpNetVal params curPtr sub ns)) [] k) Q := by
  induction ops with
  | nil =>
    intro ns ns' slots slots' env env' curSub hRun hWf _ _ hSLen _ _ hCLen hM hD hCont
    simp [runNetOps] at hRun
    rcases hRun with ⟨rfl, rfl, rfl⟩
    exact hCont curSub hWf hSLen hCLen hM hD (fun _ _ => rfl)
  | cons op rest ih =>
    intro ns ns' slots slots' env env' curSub hRun hWf hSWf hEWf hSLen hn hB hCLen hM hD hCont
    simp only [runNetOps] at hRun
    split at hRun <;> try contradiction
    rename_i ns1 slots1 env1 hStep
    simp only [List.map_cons]
    refine stepNetOp_sound hStep hWf hSWf hEWf hSLen hn hB hCLen hM hD
      fun curSub1 hWf1 hLenLe1 hSWf1 hEWf1 hSLen1 hCLen1 hM1 hD1 hPres1 => ?_
    refine ih hRun hWf1 hSWf1 hEWf1 hSLen1 hn hB hCLen1 hM1 hD1
      fun curSub2 hWf2 hSLen2 hCLen2 hM2 hD2 hPres2 => ?_
    refine hCont curSub2 hWf2 hSLen2 hCLen2 hM2 hD2 fun i hi => ?_
    rw [hPres2 i (Nat.lt_of_lt_of_le hi hLenLe1), hPres1 i hi]

private theorem checkNetMatchesPairs_sound {n : Nat} {pairs : List (Nat × Nat)}
    {ns : List CNode} {finalSlots : List Nat} {sub : List (BitVec 32)}
    (hCheck : checkNetMatchesPairs n pairs ns finalSlots = true)
    (hWf : nodesWf ns) (hn : n ≤ sub.length)
    (hInit : ∀ i (hi : i < n), evalNodeAt sub ns i = sub[i]'(by omega)) :
    finalSlots.map (evalNodeAt sub ns) = applyCompNet BitVec.toNat pairs (sub.take n) := by
  have hGo : ∀ (ps : List (Nat × Nat)) (slots out : List Nat) (cur : List (BitVec 32)),
      checkNetMatchesPairs.go ns ps slots = some out →
      (hSL : slots.length = n) → (hCL : cur.length = n) →
      (∀ i (hi : i < n), evalNodeAt sub ns (slots[i]'(by omega)) = cur[i]'(by omega)) →
      out.map (evalNodeAt sub ns) = applyCompNet BitVec.toNat ps cur := by
    intro ps
    induction ps with
    | nil =>
      intro slots out cur hG hSL hCL hEq
      simp [checkNetMatchesPairs.go] at hG; subst hG
      simp only [applyCompNet, List.foldl_nil]
      refine List.ext_getElem (by simp [hSL, hCL]) fun i hi1 hi2 => ?_
      simp [hEq i (by simp [hSL] at hi1; exact hi1)]
    | cons p rest ih =>
      rcases p with ⟨i, j⟩
      intro slots out cur hG hSL hCL hEq
      simp only [checkNetMatchesPairs.go, Option.bind_eq_bind, Option.bind_eq_some_iff] at hG
      rcases hG with ⟨a, hA, b, hB, kLo, hLo, kHi, hHi, hRest⟩
      have hi : i < n := by have := (List.getElem?_eq_some_iff.mp hA).1; omega
      have hj : j < n := by have := (List.getElem?_eq_some_iff.mp hB).1; omega
      have hAeq : slots[i]'(by omega) = a := by
        obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.mp hA; exact h
      have hBeq : slots[j]'(by omega) = b := by
        obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.mp hB; exact h
      obtain ⟨hLoLt, ndLo, hLoGet, hLoPred⟩ := findNodeRev_sound ns _ hLo
      obtain ⟨hHiLt, ndHi, hHiGet, hHiPred⟩ := findNodeRev_sound ns _ hHi
      have hLoVal : evalNodeAt sub ns kLo = cmin BitVec.toNat (cur[i]'(by omega)) (cur[j]'(by omega)) := by
        rw [evalNodeAt_eq_of_getElem? sub ns hWf hLoLt hLoGet]
        simp only [Bool.or_eq_true, beq_iff_eq] at hLoPred
        rcases hLoPred with rfl | rfl
        · dsimp only; rw [← hAeq, ← hBeq, hEq i hi, hEq j hj]
        · dsimp only; rw [← hAeq, ← hBeq, hEq i hi, hEq j hj, cmin_bv32_comm]
      have hHiVal : evalNodeAt sub ns kHi = cmax BitVec.toNat (cur[i]'(by omega)) (cur[j]'(by omega)) := by
        rw [evalNodeAt_eq_of_getElem? sub ns hWf hHiLt hHiGet]
        simp only [Bool.or_eq_true, beq_iff_eq] at hHiPred
        rcases hHiPred with rfl | rfl
        · dsimp only; rw [← hAeq, ← hBeq, hEq i hi, hEq j hj]
        · dsimp only; rw [← hAeq, ← hBeq, hEq i hi, hEq j hj, cmax_bv32_comm]
      simp only [applyCompNet, List.foldl_cons]
      refine ih ((slots.set i kLo).set j kHi) out (cswapAt BitVec.toNat cur i j) hRest
        (by simp [hSL]) (by simp [cswapAt_length, hCL]) fun k hk => ?_
      simp only [cswapAt, show i < cur.length by omega, show j < cur.length by omega, ↓reduceDIte]
      by_cases hlt : (cur[j]'(by omega)).toNat < (cur[i]'(by omega)).toNat
      · simp only [hlt, ↓reduceIte, listSwap, show i < cur.length by omega,
          show j < cur.length by omega, ↓reduceDIte]
        by_cases hkj : k = j
        · subst hkj
          rw [List.getElem_set_self, List.getElem_set_self, hHiVal]
          simp [cmax, hlt]
        · rw [List.getElem_set_ne (Ne.symm hkj), List.getElem_set_ne (Ne.symm hkj)]
          by_cases hki : k = i
          · subst hki
            rw [List.getElem_set_self, List.getElem_set_self, hLoVal]
            simp [cmin, hlt]
          · rw [List.getElem_set_ne (Ne.symm hki), List.getElem_set_ne (Ne.symm hki)]
            exact hEq k hk
      · simp only [hlt, ↓reduceIte]
        by_cases hkj : k = j
        · subst hkj
          rw [List.getElem_set_self, hHiVal]
          simp [cmax, hlt]
        · rw [List.getElem_set_ne (Ne.symm hkj)]
          by_cases hki : k = i
          · subst hki
            rw [List.getElem_set_self, hLoVal]
            simp [cmin, hlt]
          · rw [List.getElem_set_ne (Ne.symm hki)]
            exact hEq k hk
  simp only [checkNetMatchesPairs] at hCheck
  split at hCheck <;> try contradiction
  rename_i s hG
  simp only [beq_iff_eq] at hCheck; subst hCheck
  refine hGo pairs (List.range n) s (sub.take n) hG (by simp) (by simp; omega) fun i hi => ?_
  simp [hInit i hi]

private theorem bufReaches_of_checkSortNetBlock
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {blkId n : Nat} {pairs : List (Nat × Nat)}
    (hCheck : checkSortNetBlock quicksortU32_l2 blkId n pairs = true)
    (midPtr mid curPtr curLen ptr len : BitVec 64)
    (sub : List (BitVec 32)) (hn : n ≤ sub.length) (hBound : 4 * sub.length ≤ 2 ^ 64) :
    let args := [.int .w64 midPtr, .int .w64 mid, .int .w64 curPtr,
      .int .w64 curLen, .int .w64 ptr, .int .w64 len]
    let sub' := applyCompNet BitVec.toNat pairs (sub.take n) ++ sub.drop n
    BufReaches (promoteFn quicksortU32_l2 .empty) symAddr ab tls
      (fun out m' =>
        out = .jump 8 [.int .w64 midPtr, .int .w64 mid, .int .w64 curPtr,
          .int .w64 curLen, .int .w64 (BitVec.ofNat 64 n), .int .w64 ptr, .int .w64 len] [] ∧
        m' = [BufCell.init curPtr .full (u32ListBytes sub')])
      blkId args [] [BufCell.init curPtr .full (u32ListBytes sub)] := by
  intro args sub'
  simp only [checkSortNetBlock] at hCheck
  split at hCheck <;> try contradiction
  rename_i blk hBlk
  split at hCheck <;> try contradiction
  rename_i ns slots env hRun
  simp only [Bool.and_eq_true] at hCheck
  rcases hCheck with ⟨hTermOk, hMatchOk⟩
  have hOps := promoteBlock_ops_empty Mem2RegPlan.empty blkId blk rfl rfl
  refine BufReaches.step_blk_eq hBlk hOps ?_
  have hInitEnvMap : ([NetVal.param 5, .param 4, .param 3, .ptr 0, .param 1, .param 0]).map
      (interpNetVal args curPtr sub (initNetNodesRev n)) = args.reverse := by
    simp [args, interpNetVal]
  rw [← hInitEnvMap]
  refine runNetOps_sound hRun (initNetNodesRev_wf n)
    (fun s hs => by simp [initNetNodesRev]; exact List.mem_range.mp hs)
    (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
    (by simp) hn hBound rfl
    (fun i hi => by
      simp only [List.getElem_range]
      rw [initNetNodesRev_eval sub n hi, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some])
    rfl fun curSub' hWf' hSLen' hCLen' hM' hD' hPres => ?_
  have hSubEq : curSub' = sub' := by
    have hTakeEq : curSub'.take n = applyCompNet BitVec.toNat pairs (sub.take n) := by
      have hSlotsMap := checkNetMatchesPairs_sound hMatchOk hWf' hn (fun i hi => by
        rw [hPres i (by rw [initNetNodesRev_length]; exact hi), initNetNodesRev_eval sub n hi,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some])
      rw [← hSlotsMap]
      refine List.ext_getElem (by simp [hSLen', hCLen']; omega) fun i hi1 hi2 => ?_
      simp [hM' i (by simp [hSLen'] at hi2; exact hi2)]
    rw [← List.take_append_drop n curSub', hTakeEq, hD']
  subst hSubEq
  cases hTerm : blk.term with
  | br tgt argVars =>
    simp only [hTerm] at hTermOk
    have hBr : tgt = 8 ∧ argVars.map (fun v => env[v]?) =
        [some (.param 0), some (.param 1), some (.ptr 0), some (.param 3),
         some (.const64 (BitVec.ofNat 64 n)), some (.param 4), some (.param 5)] := by
      split at hTermOk <;> simp_all
    rcases hBr with ⟨rfl, hArgsEq⟩
    rcases argVars with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      try simp at hArgsEq
    rcases hArgsEq with ⟨h0, h1, h2, h3, h4, h5, h6⟩
    simp only [evalPromotedTerm, envGetList, List.map_cons, List.map_nil,
      envGet_map_interp _ _ _ _ _ h0, envGet_map_interp _ _ _ _ _ h1,
      envGet_map_interp _ _ _ _ _ h2, envGet_map_interp _ _ _ _ _ h3,
      envGet_map_interp _ _ _ _ _ h4, envGet_map_interp _ _ _ _ _ h5,
      envGet_map_interp _ _ _ _ _ h6, interpNetVal, args, List.getD_eq_getElem?_getD]
    refine BufFuncMReaches.ret ?_
    exact BufReaches.done _ _ _ _ ⟨by simp, rfl⟩
  | condBr _ _ _ _ _ | switch _ _ _ | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable =>
    simp [hTerm] at hTermOk

private theorem blk4_sort13_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    (midPtr mid curPtr curLen ptr len : BitVec 64)
    (sub : List (BitVec 32)) (h13 : 13 ≤ sub.length) (hBound : 4 * sub.length ≤ 2 ^ 64) :
    let args := [.int .w64 midPtr, .int .w64 mid, .int .w64 curPtr,
      .int .w64 curLen, .int .w64 ptr, .int .w64 len]
    let sub' := applyCompNet BitVec.toNat Pure.sort13Pairs (sub.take 13) ++ sub.drop 13
    BufReaches (promoteFn quicksortU32_l2 .empty) symAddr ab tls
      (fun out m' =>
        out = .jump 8 [.int .w64 midPtr, .int .w64 mid, .int .w64 curPtr,
          .int .w64 curLen, .int .w64 13#64, .int .w64 ptr, .int .w64 len] [] ∧
        m' = [BufCell.init curPtr .full (u32ListBytes sub')])
      4 args [] [BufCell.init curPtr .full (u32ListBytes sub)] :=
  bufReaches_of_checkSortNetBlock checkSortNet_blk4 midPtr mid curPtr curLen ptr len sub h13 hBound

private theorem blk6_sort9_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    (midPtr mid curPtr curLen ptr len : BitVec 64)
    (sub : List (BitVec 32)) (h9 : 9 ≤ sub.length) (hBound : 4 * sub.length ≤ 2 ^ 64) :
    let args := [.int .w64 midPtr, .int .w64 mid, .int .w64 curPtr,
      .int .w64 curLen, .int .w64 ptr, .int .w64 len]
    let sub' := applyCompNet BitVec.toNat Pure.sort9Pairs (sub.take 9) ++ sub.drop 9
    BufReaches (promoteFn quicksortU32_l2 .empty) symAddr ab tls
      (fun out m' =>
        out = .jump 8 [.int .w64 midPtr, .int .w64 mid, .int .w64 curPtr,
          .int .w64 curLen, .int .w64 9#64, .int .w64 ptr, .int .w64 len] [] ∧
        m' = [BufCell.init curPtr .full (u32ListBytes sub')])
      6 args [] [BufCell.init curPtr .full (u32ListBytes sub)] :=
  bufReaches_of_checkSortNetBlock checkSortNet_blk6 midPtr mid curPtr curLen ptr len sub h9 hBound

/-! ## 3. `insertion_sort_shift_left` (`blk 13..21`) & Subslice Sorter (`blk 3 → blk 10`) -/

private theorem bv64_add_neg4 (base : BitVec 64) {i : Nat} (hi : 0 < i) (hb : 4 * i < 2 ^ 64) :
    (base + BitVec.ofNat 64 (4 * i)) + 0xfffffffffffffffc#64 =
      base + BitVec.ofNat 64 (4 * (i - 1)) := by
  rw [BitVec.add_assoc]
  exact congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

private theorem bv64_add_neg8 (base : BitVec 64) {i : Nat} (hi : 2 ≤ i) (hb : 4 * i < 2 ^ 64) :
    (base + BitVec.ofNat 64 (4 * i)) + 0xfffffffffffffff8#64 =
      base + BitVec.ofNat 64 (4 * (i - 2)) := by
  rw [BitVec.add_assoc]
  exact congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

private theorem bv64_sub4_mul (h : Nat) (hh : 0 < h) (hb : 4 * h < 2 ^ 64) :
    BitVec.ofNat 64 (4 * h) - 4#64 = BitVec.ofNat 64 (4 * (h - 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h4 : (4#64).toNat = 4 := rfl
  rw [BitVec.toNat_sub, h4, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem bv64_add4_mul (h : Nat) :
    BitVec.ofNat 64 (4 * h) + 4#64 = BitVec.ofNat 64 (4 * (h + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h4 : (4#64).toNat = 4 := rfl
  rw [BitVec.toNat_add, h4, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem blk15_finish_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    (midPtr mid curPtr ptr len : BitVec 64)
    (sub0 cur : List (BitVec 32)) (x : BitVec 32) (hole stop : Nat)
    (hLen : cur.length = sub0.length) (hSub : sub0.length < 33)
    (hHole : hole < sub0.length)
    (hInv : InsShiftHoleInv BitVec.toNat sub0 cur x hole stop)
    (hDone : hole = 0 ∨ ∀ hlt : hole - 1 < cur.length, (cur[hole - 1]'hlt).toNat ≤ x.toNat) :
    let endPtr := curPtr + BitVec.ofNat 64 (4 * sub0.length)
    let curElemPtr := curPtr + BitVec.ofNat 64 (4 * stop)
    let dstPtr := curPtr + BitVec.ofNat 64 (4 * hole)
    let cur' := cur.set hole x
    BufReaches (promoteFn quicksortU32_l2 .empty) symAddr ab tls
      (fun out m' =>
        out = .jump 16 [.int .w64 midPtr, .int .w64 mid, .int .w64 curPtr, .int .w64 endPtr,
          .int .w64 (BitVec.ofNat 64 (4 * stop)), .int .w64 curElemPtr, .int .w64 ptr,
          .int .w64 len] [] ∧
        m' = [BufCell.init curPtr .full (u32ListBytes cur')] ∧
        cur'.Perm sub0 ∧ Driftsort.SortedByKey BitVec.toNat (cur'.take (stop + 1)))
      15 [.int .w64 midPtr, .int .w64 mid, .int .w64 curPtr, .int .w64 endPtr,
          .int .w64 (BitVec.ofNat 64 (4 * stop)), .int .w64 curElemPtr,
          .int .w64 (BitVec.zeroExtend 64 x), .int .w64 dstPtr, .int .w64 ptr, .int .w64 len]
      [] [BufCell.init curPtr .full (u32ListBytes cur)] := by
  intro endPtr curElemPtr dstPtr cur'
  have ⟨hPerm', hSort'⟩ := insShiftHole_finish hInv hDone
  buf_enter; buf_pure 4
  buf_store 0
  · exact bufCell_write_u32List_addr curPtr dstPtr cur (i := hole) x rfl (by omega) (by omega)
  buf_br
  exact BufReaches.done _ _ _ _ ⟨rfl, rfl, hPerm', hSort'⟩

private theorem blk19_inner_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    (midPtr mid curPtr ptr len : BitVec 64)
    (sub0 : List (BitVec 32)) (x : BitVec 32) (stop : Nat)
    (hSub : sub0.length < 33) (hStop : stop < sub0.length) :
    ∀ (h : Nat) (cur : List (BitVec 32)),
    (hh : 0 < h) → (hLe : h ≤ stop) → (hCLen : cur.length = sub0.length) →
    InsShiftHoleInv BitVec.toNat sub0 (cur.set h (cur[h - 1]'(by omega))) x (h - 1) stop →
    let endPtr := curPtr + BitVec.ofNat 64 (4 * sub0.length)
    let curElemPtr := curPtr + BitVec.ofNat 64 (4 * stop)
    let valShift := cur[h - 1]'(by omega)
    BufReaches (promoteFn quicksortU32_l2 .empty) symAddr ab tls
      (fun out m' =>
        ∃ cur' : List (BitVec 32),
          out = .jump 16 [.int .w64 midPtr, .int .w64 mid, .int .w64 curPtr, .int .w64 endPtr,
            .int .w64 (BitVec.ofNat 64 (4 * stop)), .int .w64 curElemPtr, .int .w64 ptr,
            .int .w64 len] [] ∧
          m' = [BufCell.init curPtr .full (u32ListBytes cur')] ∧
          cur'.Perm sub0 ∧ Driftsort.SortedByKey BitVec.toNat (cur'.take (stop + 1)))
      19 [.int .w64 midPtr, .int .w64 mid, .int .w64 curPtr, .int .w64 endPtr,
          .int .w64 (BitVec.ofNat 64 (4 * stop)), .int .w64 curElemPtr,
          .int .w64 (BitVec.zeroExtend 64 x), .int .w64 (BitVec.zeroExtend 64 valShift),
          .int .w64 (BitVec.ofNat 64 (4 * h)), .int .w64 ptr, .int .w64 len]
      [] [BufCell.init curPtr .full (u32ListBytes cur)] := by
  intro h
  induction h with
  | zero => intro _ hh; omega
  | succ h' ih =>
    intro cur _ hLe hCLen hInvNext
    dsimp only
    let cur1 := cur.set (h' + 1) (cur[h']'(by omega))
    have hCLen1 : cur1.length = sub0.length := by simp [cur1, hCLen]
    have hSub4 : BitVec.ofNat 64 (4 * (h' + 1)) - 4#64 = BitVec.ofNat 64 (4 * h') :=
      bv64_sub4_mul (h' + 1) (by omega) (by omega)
    buf_enter; buf_pure 8
    buf_store 0
    · exact bufCell_write_u32List_addr curPtr (curPtr + BitVec.ofNat 64 (4 * (h' + 1)))
        cur (i := h' + 1) (cur[h']'(by omega)) rfl (by omega) (by omega)
    by_cases hZero : h' = 0
    · subst hZero
      buf_branch
      · -- blk 14 → blk 15
        buf_enter; buf_pure 8; buf_br
        have hB15 := blk15_finish_bufReaches (symAddr := symAddr) (ab := ab) (tls := tls)
          midPtr mid curPtr ptr len sub0 cur1 x 0 stop
          hCLen1 hSub (by omega) hInvNext (Or.inl rfl)
        simp only [Nat.mul_zero, BitVec.add_zero] at hB15
        refine bufReaches_bind hB15 ?_
          (by intro _ _ _ h; rcases h with ⟨hOut, _⟩; cases hOut)
        rintro _ _ _ _ ⟨hOut, hM, hP, hS⟩
        injection hOut with hB hVs hRs; subst hB; subst hVs; subst hRs; subst hM
        exact BufReaches.done _ _ _ _ ⟨cur1.set 0 x, rfl, rfl, hP, hS⟩
      · exfalso; simp_all
    · have hPos : 0 < h' := by omega
      have hNe4 : BitVec.ofNat 64 (4 * (h' + 1)) ≠ 4#64 := by
        intro hEq; have := congrArg BitVec.toNat hEq; simp at this; omega
      buf_branch
      · exfalso; simp_all
      · -- blk 20: load cur1[h' - 1]
        buf_enter; buf_pure 8
        buf_load 0
        · have hAddr8 : curPtr + BitVec.ofNat 64 (4 * (h' + 1)) + 0xfffffffffffffff8#64 =
              curPtr + BitVec.ofNat 64 (4 * (h' - 1)) := by
            simpa [show h' + 1 - 2 = h' - 1 by omega] using
              bv64_add_neg8 curPtr (i := h' + 1) (by omega) (by omega)
          exact bufCell_read_u32List_addr curPtr _ .full cur1 (i := h' - 1) hAddr8
            (by omega) (by omega)
        buf_pure 8
        by_cases hLt : x.toNat < (cur1[h' - 1]'(by omega)).toNat
        · buf_branch
          · -- loop back to blk 19 with h'
            rw [hSub4]
            have hStepInv := insShiftHole_step hInvNext hPos hLt
            exact ih cur1 hPos (by omega) hCLen1 hStepInv
          · exfalso; simp_all [BitVec.ult]
        · buf_branch
          · exfalso; simp_all [BitVec.ult]; omega
          · -- blk 21 → blk 15
            buf_enter; buf_pure 8; buf_br
            rw [hSub4]
            refine bufReaches_bind (blk15_finish_bufReaches midPtr mid curPtr ptr len sub0 cur1 x h' stop
              hCLen1 hSub (by omega) hInvNext (Or.inr fun _ => by omega)) ?_
              (by intro _ _ _ h; rcases h with ⟨hOut, _⟩; cases hOut)
            rintro _ _ _ _ ⟨hOut, hM, hP, hS⟩
            injection hOut with hB hVs hRs; subst hB; subst hVs; subst hRs; subst hM
            exact BufReaches.done _ _ _ _ ⟨cur1.set h' x, rfl, rfl, hP, hS⟩

private theorem blk17_outer_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    (midPtr mid curPtr ptr len : BitVec 64)
    (sub0 : List (BitVec 32)) (hSub : sub0.length < 33) :
    ∀ (rem stop : Nat) (cur : List (BitVec 32)),
    0 < stop → stop + rem = sub0.length → 0 < rem → cur.length = sub0.length →
    cur.Perm sub0 → Driftsort.SortedByKey BitVec.toNat (cur.take stop) →
    let endPtr := curPtr + BitVec.ofNat 64 (4 * sub0.length)
    let curElemPtr := curPtr + BitVec.ofNat 64 (4 * stop)
    BufReaches (promoteFn quicksortU32_l2 .empty) symAddr ab tls
      (fun out m' =>
        ∃ cur' : List (BitVec 32),
          out = .jump 10 [.int .w64 midPtr, .int .w64 mid, .int .w64 curPtr,
            .int .w64 ptr, .int .w64 len] [] ∧
          m' = [BufCell.init curPtr .full (u32ListBytes cur')] ∧
          UnstableSortedByKey BitVec.toNat sub0 cur')
      17 [.int .w64 midPtr, .int .w64 mid, .int .w64 curPtr, .int .w64 endPtr,
          .int .w64 (BitVec.ofNat 64 (4 * stop)), .int .w64 curElemPtr,
          .int .w64 ptr, .int .w64 len]
      [] [BufCell.init curPtr .full (u32ListBytes cur)] := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h; omega
  | succ rem' ih =>
    intro stop cur hStopPos hSum _ hCLen hPerm hSort
    dsimp only
    let endPtr := curPtr + BitVec.ofNat 64 (4 * sub0.length)
    let curElemPtr := curPtr + BitVec.ofNat 64 (4 * stop)
    have hBlk16 : ∀ (cur' : List (BitVec 32)),
        cur'.Perm sub0 → Driftsort.SortedByKey BitVec.toNat (cur'.take (stop + 1)) →
        BufReaches (promoteFn quicksortU32_l2 .empty) symAddr ab tls
          (fun out m' =>
            ∃ cur'' : List (BitVec 32),
              out = .jump 10 [.int .w64 midPtr, .int .w64 mid, .int .w64 curPtr,
                .int .w64 ptr, .int .w64 len] [] ∧
              m' = [BufCell.init curPtr .full (u32ListBytes cur'')] ∧
              UnstableSortedByKey BitVec.toNat sub0 cur'')
          16 [.int .w64 midPtr, .int .w64 mid, .int .w64 curPtr, .int .w64 endPtr,
              .int .w64 (BitVec.ofNat 64 (4 * stop)), .int .w64 curElemPtr,
              .int .w64 ptr, .int .w64 len]
          [] [BufCell.init curPtr .full (u32ListBytes cur')] := by
      intro cur' hP' hS'
      have hLen' : cur'.length = sub0.length := hP'.length_eq
      have hCurNext : curElemPtr + 4#64 = curPtr + BitVec.ofNat 64 (4 * (stop + 1)) := by
        simp only [curElemPtr, BitVec.add_assoc]; congr 1
        exact bv64_add4_mul stop
      have hOffNext : BitVec.ofNat 64 (4 * stop) + 4#64 = BitVec.ofNat 64 (4 * (stop + 1)) :=
        bv64_add4_mul stop
      buf_enter; buf_pure 8
      by_cases hEnd : rem' = 0
      · subst hEnd
        have hEqPtr : curElemPtr + 4#64 = endPtr := by
          rw [hCurNext]; simp only [endPtr, show stop + 1 = sub0.length by omega]
        buf_branch
        · have hFullSort : Driftsort.SortedByKey BitVec.toNat cur' := by
            have hTakeAll : cur'.take (stop + 1) = cur' :=
              List.take_of_length_le (by omega)
            rwa [hTakeAll] at hS'
          exact BufReaches.done _ _ _ _ ⟨cur', rfl, rfl, hP', hFullSort⟩
        · exfalso; simp_all
      · have hNePtr : curElemPtr + 4#64 ≠ endPtr := by
          rw [hCurNext]; simp only [endPtr]
          intro hEq
          have hSub0 := congrArg (fun v => (v - curPtr).toNat) hEq
          simp only [bv64_sub_base_stride_mul curPtr (stride := 4) (i := stop + 1) (by omega),
            bv64_sub_base_stride_mul curPtr (stride := 4) (i := sub0.length) (by omega)] at hSub0
          omega
        buf_branch
        · exfalso; simp_all
        · rw [hCurNext, hOffNext]
          exact ih (stop + 1) cur' (by omega) (by omega) (by omega) hLen' hP' hS'
    -- Step blk 17
    buf_enter; buf_pure 8
    buf_load 0
    · exact bufCell_read_u32Pair_addr curPtr (curElemPtr + 0xfffffffffffffffc#64) .full cur
        (i := stop - 1) (bv64_add_neg4 curPtr hStopPos (by omega)) (by omega) (by omega)
    buf_pure 12
    rw [trunc32_packU32Pair, lshr32_packU32Pair, bv32_trunc_zext64]
    have hIdx1 : stop - 1 + 1 = stop := by omega
    simp only [hIdx1]
    by_cases hGe : (cur[stop - 1]'(by omega)).toNat ≤ (cur[stop]'(by omega)).toNat
    · buf_branch
      · exact hBlk16 cur hPerm (insShift_outer_skip hStopPos (by omega) hSort hGe)
      · exfalso; simp_all [BitVec.ule]
    · have hLt : (cur[stop]'(by omega)).toNat < (cur[stop - 1]'(by omega)).toNat := by omega
      buf_branch
      · exfalso; simp_all [BitVec.ule]; omega
      · -- blk 18 → blk 19
        buf_enter; buf_pure 8; buf_br
        have hInit := insShiftHole_init hPerm hStopPos (by omega) hSort hLt
        refine bufReaches_bind (blk19_inner_bufReaches midPtr mid curPtr ptr len sub0
          (cur[stop]'(by omega)) stop hSub (by omega) stop cur hStopPos (Nat.le_refl _) hCLen hInit)
          ?_ (by intro _ _ _ h; rcases h with ⟨_, hOut, _⟩; cases hOut)
        rintro _ _ _ _ ⟨cur', hOut, hM, hP', hS'⟩
        injection hOut with hB hVs hRs; subst hB; subst hVs; subst hRs; subst hM
        exact hBlk16 cur' hP' hS'

private theorem subslice_sort_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    (midPtr mid curPtr ptr len : BitVec 64)
    (sub : List (BitVec 32)) (hLo : 2 ≤ sub.length) (hHi : sub.length < 18) :
    BufReaches (promoteFn quicksortU32_l2 .empty) symAddr ab tls
      (fun out m' =>
        ∃ sub' : List (BitVec 32),
          out = .jump 10 [.int .w64 midPtr, .int .w64 mid, .int .w64 curPtr,
            .int .w64 ptr, .int .w64 len] [] ∧
          m' = [BufCell.init curPtr .full (u32ListBytes sub')] ∧
          UnstableSortedByKey BitVec.toNat sub sub')
      3 [.int .w64 midPtr, .int .w64 mid, .int .w64 curPtr,
         .int .w64 (BitVec.ofNat 64 sub.length), .int .w64 ptr, .int .w64 len]
      [] [BufCell.init curPtr .full (u32ListBytes sub)] := by
  have hFrom8 : ∀ (sorted : Nat) (cur : List (BitVec 32)),
      0 < sorted → sorted ≤ sub.length →
      cur.Perm sub → Driftsort.SortedByKey BitVec.toNat (cur.take sorted) →
      BufReaches (promoteFn quicksortU32_l2 .empty) symAddr ab tls
        (fun out m' =>
          ∃ sub' : List (BitVec 32),
            out = .jump 10 [.int .w64 midPtr, .int .w64 mid, .int .w64 curPtr,
              .int .w64 ptr, .int .w64 len] [] ∧
            m' = [BufCell.init curPtr .full (u32ListBytes sub')] ∧
            UnstableSortedByKey BitVec.toNat sub sub')
        8 [.int .w64 midPtr, .int .w64 mid, .int .w64 curPtr,
           .int .w64 (BitVec.ofNat 64 sub.length), .int .w64 (BitVec.ofNat 64 sorted),
           .int .w64 ptr, .int .w64 len]
        [] [BufCell.init curPtr .full (u32ListBytes cur)] := by
    intro sorted cur hSPos hSLe hPerm hSort
    have hCLen : cur.length = sub.length := hPerm.length_eq
    buf_enter; buf_pure 8
    buf_branch
    · exfalso; simp_all [BitVec.ult]; omega
    · -- blk 9
      buf_enter
      by_cases hEq : sorted = sub.length
      · subst hEq
        buf_branch
        · have hFullSort : Driftsort.SortedByKey BitVec.toNat cur := by
            have hTakeAll : cur.take cur.length = cur := List.take_length
            rw [← hCLen] at hSort; rwa [hTakeAll] at hSort
          exact BufReaches.done _ _ _ _ ⟨cur, rfl, rfl, hPerm, hFullSort⟩
        · exfalso; simp_all
      · have hNeBv : BitVec.ofNat 64 sorted ≠ BitVec.ofNat 64 sub.length := by
          intro hE; have := congrArg BitVec.toNat hE; simp at this; omega
        buf_branch
        · exfalso; simp_all
        · -- blk 13 → blk 17
          buf_enter; buf_pure 12; buf_br
          rw [bv64_ofNat_shl2 (by omega), bv64_ofNat_shl2 (by omega)]
          exact blk17_outer_bufReaches midPtr mid curPtr ptr len sub (by omega)
            (sub.length - sorted) sorted cur hSPos (by omega) (by omega) hCLen hPerm hSort
  -- Dispatch blk 3 → blk 4 (len ≥ 13) / blk 5 → blk 6 (9 ≤ len ≤ 12) / blk 7 (len ≤ 8)
  buf_enter; buf_pure 8
  by_cases h12 : sub.length ≤ 12
  · buf_branch
    · -- blk 5
      buf_enter; buf_pure 8
      by_cases h8 : sub.length ≤ 8
      · buf_branch
        · -- blk 7 → blk 8 with sorted = 1
          buf_enter; buf_pure 4; buf_br
          have hSort1 : Driftsort.SortedByKey BitVec.toNat (sub.take 1) := by
            rcases sub with _ | ⟨a, _⟩
            · simp at hLo
            · simp
          exact hFrom8 1 sub (by omega) (by omega) (List.Perm.refl sub) hSort1
        · rename_i hBr; exfalso; simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq] at hBr; omega
      · buf_branch
        · rename_i hBr; exfalso; simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq] at hBr; omega
        · -- blk 6 (sort9) → blk 8
          refine bufReaches_bind (blk6_sort9_bufReaches midPtr mid curPtr
            (BitVec.ofNat 64 sub.length) ptr len sub (by omega) (by omega)) ?_
            (by intro _ _ _ h; rcases h with ⟨hOut, _⟩; cases hOut)
          rintro _ _ _ _ ⟨hOut, hM⟩
          injection hOut with hB hVs hRs; subst hB; subst hVs; subst hRs; subst hM
          have h9 := sort9Net_unstable BitVec.toNat (xs := sub.take 9) (by simp; omega)
          have hLen9 : (applyCompNet BitVec.toNat sort9Pairs (sub.take 9)).length = 9 := by
            rw [applyCompNet_length]; simp; omega
          generalize applyCompNet BitVec.toNat sort9Pairs (sub.take 9) = s9 at h9 hLen9 ⊢
          refine hFrom8 9 (s9 ++ sub.drop 9) (by omega) (by omega) ?_ ?_
          · calc
              (s9 ++ sub.drop 9).Perm (sub.take 9 ++ sub.drop 9) := List.Perm.append_right _ h9.1
              _ = sub := List.take_append_drop 9 sub
          · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
            exact h9.2
    · rename_i hBr; exfalso; simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq] at hBr; omega
  · buf_branch
    · rename_i hBr; exfalso; simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq] at hBr; omega
    · -- blk 4 (sort13) → blk 8
      refine bufReaches_bind (blk4_sort13_bufReaches midPtr mid curPtr
        (BitVec.ofNat 64 sub.length) ptr len sub (by omega) (by omega)) ?_
        (by intro _ _ _ h; rcases h with ⟨hOut, _⟩; cases hOut)
      rintro _ _ _ _ ⟨hOut, hM⟩
      injection hOut with hB hVs hRs; subst hB; subst hVs; subst hRs; subst hM
      have h13 := sort13Net_unstable BitVec.toNat (xs := sub.take 13) (by simp; omega)
      have hLen13 : (applyCompNet BitVec.toNat sort13Pairs (sub.take 13)).length = 13 := by
        rw [applyCompNet_length]; simp; omega
      generalize applyCompNet BitVec.toNat sort13Pairs (sub.take 13) = s13 at h13 hLen13 ⊢
      refine hFrom8 13 (s13 ++ sub.drop 13) (by omega) (by omega) ?_ ?_
      · calc
          (s13 ++ sub.drop 13).Perm (sub.take 13 ++ sub.drop 13) := List.Perm.append_right _ h13.1
          _ = sub := List.take_append_drop 13 sub
      · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        exact h13.2

/-! ## 4. Bidirectional Merge (`blk 52..57`) in `BufReaches` -/

private def u32CellList (base : BitVec 64) (startIdx : Nat) : List (BitVec 32) → List BufCell
  | [] => []
  | v :: vs =>
    BufCell.init (base + BitVec.ofNat 64 (4 * startIdx)) .full (Arm64.leBytes32 v) ::
      u32CellList base (startIdx + 1) vs

private theorem u32CellList_length (base : BitVec 64) (s : Nat) (ys : List (BitVec 32)) :
    (u32CellList base s ys).length = ys.length := by
  induction ys generalizing s with
  | nil => rfl
  | cons _ _ ih => simp [u32CellList, ih]

private theorem u32CellList_append (base : BitVec 64) (s : Nat) (xs ys : List (BitVec 32)) :
    u32CellList base s (xs ++ ys) = u32CellList base s xs ++ u32CellList base (s + xs.length) ys := by
  induction xs generalizing s with
  | nil => simp [u32CellList]
  | cons x xs ih =>
    simp only [List.cons_append, u32CellList, List.length_cons, ih, show s + 1 + xs.length = s + (xs.length + 1) by omega]

private theorem interpBufMem_u32CellList (base : BitVec 64) (s : Nat) (ys : List (BitVec 32))
    (hBound : 4 * (s + ys.length) ≤ 2 ^ 64) :
    interpBufMem (inferInstance : AtomSep.IPM.IpmLogic SepProp) (u32CellList base s ys) ⊢
      ptsTo (base + BitVec.ofNat 64 (4 * s)) .full (u32ListBytes ys) := by
  induction ys generalizing s with
  | nil =>
    simp only [u32CellList, interpBufMem, u32ListBytes]
    rw [AtomSep.ptsTo_nil]
    exact AtomSep.Entails.refl _
  | cons y ys ih =>
    simp only [u32CellList, interpBufMem, interpBufCell, u32ListBytes]
    have hNext := ih (s + 1) (by simp at hBound; omega)
    have hAddr : base + BitVec.ofNat 64 (4 * s) + BitVec.ofNat 64 (Arm64.leBytes32 y).length =
        base + BitVec.ofNat 64 (4 * (s + 1)) := by
      have hL : (Arm64.leBytes32 y).length = 4 := by simp [Arm64.leBytes32, AsmCore.leBytes32]
      rw [hL, BitVec.add_assoc]; congr 1; exact bv64_add4_mul s
    have hApp : ptsTo (base + BitVec.ofNat 64 (4 * s)) .full (Arm64.leBytes32 y ++ u32ListBytes ys) =
        (ptsTo (base + BitVec.ofNat 64 (4 * s)) .full (Arm64.leBytes32 y) ∗
         ptsTo (base + BitVec.ofNat 64 (4 * (s + 1))) .full (u32ListBytes ys)) := by
      rw [AtomSep.ptsTo_append (by simp [Arm64.leBytes32, AsmCore.leBytes32, u32ListBytes_length] at hBound ⊢; omega), hAddr]
    rw [hApp]
    exact AtomSep.sepConj_mono (AtomSep.Entails.refl _) hNext

private theorem bufMem_getElem?_mid (c0 : BufCell) (pre suf : List BufCell) (mid : BufCell) :
    (c0 :: (pre ++ mid :: suf))[1 + pre.length]? = some mid := by
  rw [show 1 + pre.length = pre.length + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem bufMem_replaceAt_mid (c0 : BufCell) (pre suf rep : List BufCell) (mid : BufCell) :
    BufMem.replaceAt (c0 :: (pre ++ mid :: suf)) (1 + pre.length) rep =
      c0 :: (pre ++ rep ++ suf) := by
  simp only [BufMem.replaceAt, show 1 + pre.length = pre.length + 1 by omega,
    List.take_succ_cons, List.drop_succ_cons, List.take_append_of_le_length (Nat.le_refl _),
    List.take_length, List.cons_append, List.append_assoc]
  rw [List.drop_append, List.drop_of_length_le (by omega : pre.length ≤ pre.length + 1),
    show pre.length + 1 - pre.length = 1 by omega]
  rfl

private theorem countP_add_not {α : Type} (p : α → Bool) (l : List α) :
    l.countP (fun x => !p x) + l.countP p = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h] <;> omega

private theorem countP_take_le_all {α : Type} (p : α → Bool) (l : List α) (k : Nat) :
    (l.take k).countP p ≤ l.countP p := by
  have hC := congrArg (List.countP p) (List.take_append_drop k l)
  rw [List.countP_append] at hC; omega

private theorem bv64_sub4_add4 (x : BitVec 64) : (x - 4#64) + 4#64 = x := by bv_omega

private theorem bv64_sub4_sub4 (base : BitVec 64) {i : Nat} (hi : 0 < i) (hb : 4 * i < 2 ^ 64) :
    (base + BitVec.ofNat 64 (4 * i) - 4#64) + 0xfffffffffffffffc#64 =
      base + BitVec.ofNat 64 (4 * (i - 1)) - 4#64 := by
  have h1 : base + BitVec.ofNat 64 (4 * i) - 4#64 = base + BitVec.ofNat 64 (4 * (i - 1)) := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
      have hNeg4 : (-4#64 : BitVec 64).toNat = 18446744073709551612 := rfl
      rw [BitVec.toNat_add, hNeg4, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [h1, BitVec.sub_eq_add_neg]
  rfl

private theorem bv64_ptr_ult_iff (base : BitVec 64) {len i j : Nat}
    (hVa : base.toNat + 4 * len ≤ 2 ^ 48) (hi : i ≤ len) (hj : j ≤ len) :
    (base + BitVec.ofNat 64 (4 * i) < base + BitVec.ofNat 64 (4 * j)) ↔ i < j := by
  rw [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem blk53_bimerge_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    (ptr : BitVec 64) (L R : List (BitVec 32))
    (hL : Driftsort.SortedByKey BitVec.toNat L) (hR : Driftsort.SortedByKey BitVec.toNat R)
    (hMidEq : L.length = (L.length + R.length) / 2)
    (hLo : 18 ≤ L.length + R.length) (hHi : L.length + R.length < 33) :
    let len := L.length + R.length
    let mid := L.length
    let M := Driftsort.mergeTagged BitVec.toNat L R
    ∀ (rem k : Nat),
    k + rem = mid → 0 < rem →
    let iL := (M.take k).countP (fun p => !p.1)
    let iR := (M.take k).countP (fun p => p.1)
    let jL := (M.take (len - k)).countP (fun p => !p.1)
    let jR := (M.take (len - k)).countP (fun p => p.1)
    let m0 := BufCell.init ptr .full (u32ListBytes (L ++ R)) ::
      (u32CellList (ab 0) 0 ((M.take k).map Prod.snd) ++
       BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * k)) (4 * (len - 2 * k)) ::
       u32CellList (ab 0) (len - k) ((M.drop (len - k)).map Prod.snd))
    BufReaches (promoteFn quicksortU32_l2 .empty) symAddr ab tls
      (fun out m' =>
        let iL' := (M.take mid).countP (fun p => !p.1)
        let iR' := (M.take mid).countP (fun p => p.1)
        let jL' := (M.take (len - mid)).countP (fun p => !p.1)
        let jR' := (M.take (len - mid)).countP (fun p => p.1)
        out = .jump 54 [.int .w64 (BitVec.ofNat 64 (4 * len)),
          .int .w64 (ptr + BitVec.ofNat 64 (4 * (mid + iR'))),
          .int .w64 (ptr + BitVec.ofNat 64 (4 * (mid + jR')) - 4#64),
          .int .w64 (ptr + BitVec.ofNat 64 (4 * iL')),
          .int .w64 (BitVec.ofNat 64 mid),
          .int .w64 (ptr + BitVec.ofNat 64 (4 * jL') - 4#64),
          .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 len)] [] ∧
        m' = if len = 2 * mid then
          BufCell.init ptr .full (u32ListBytes (L ++ R)) ::
            u32CellList (ab 0) 0 (M.map Prod.snd)
        else
          BufCell.init ptr .full (u32ListBytes (L ++ R)) ::
            (u32CellList (ab 0) 0 ((M.take mid).map Prod.snd) ++
             BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * mid)) 4 ::
             u32CellList (ab 0) (mid + 1) ((M.drop (mid + 1)).map Prod.snd)))
      53 [.int .w64 (BitVec.ofNat 64 (4 * len)),
          .int .w64 (ptr + BitVec.ofNat 64 (4 * (mid + iR))),
          .int .w64 (BitVec.ofNat 64 mid),
          .int .w64 (ptr + BitVec.ofNat 64 (4 * (mid + jR)) - 4#64),
          .int .w64 (ptr + BitVec.ofNat 64 (4 * iL)),
          .int .w64 (BitVec.ofNat 64 k),
          .int .w64 (BitVec.ofNat 64 (4 * (len - 1 - k))),
          .int .w64 (ptr + BitVec.ofNat 64 (4 * jL) - 4#64),
          .int .w64 (ab 0),
          .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 len)]
      [] m0 := by
  intro len mid M rem
  have hMLen : M.length = len := Driftsort.mergeTagged_length L R
  have hRLen : R.length = mid ∨ R.length = mid + 1 := by omega
  have hAllL : M.countP (fun p => !p.1) = mid := Driftsort.mergeTagged_countP_false L R
  have hAllR : M.countP (fun p => p.1) = R.length := Driftsort.mergeTagged_countP_true L R
  induction rem with
  | zero => intro _ _ h; omega
  | succ rem' ih =>
    intro k hSum _
    dsimp only
    let iL := (M.take k).countP (fun p => !p.1)
    let iR := (M.take k).countP (fun p => p.1)
    let jL := (M.take (len - k)).countP (fun p => !p.1)
    let jR := (M.take (len - k)).countP (fun p => p.1)
    have hiSum : iL + iR = k := by
      have := countP_add_not (fun p : Bool × BitVec 32 => p.1) (M.take k)
      simp only [List.length_take, hMLen] at this; omega
    have hjSum : jL + jR = len - k := by
      have := countP_add_not (fun p : Bool × BitVec 32 => p.1) (M.take (len - k))
      simp only [List.length_take, hMLen] at this; omega
    have hjLLe : jL ≤ mid := hAllL ▸ countP_take_le_all _ M (len - k)
    have hjRLe : jR ≤ R.length := hAllR ▸ countP_take_le_all _ M (len - k)
    have hiL_lt : iL < L.length := by omega
    have hiR_lt : iR < R.length := by omega
    have hjL_pos : 0 < jL := by omega
    have hjR_pos : 0 < jR := by omega
    have hFwd := Driftsort.mergeTagged_fwd_step L R k hiL_lt hiR_lt
    have hBwd := Driftsort.mergeTagged_bwd_step hL hR (len - k) (by omega) hjL_pos hjR_pos
    rcases hFwd with ⟨hM_k, hNext_iL, hNext_iR⟩
    rcases hBwd with ⟨hM_back, hNext_jL, hNext_jR⟩
    have hAppLen : (L ++ R).length = len := List.length_append
    have hGetR_i : (L ++ R)[mid + iR]'(by omega) = R[iR]'hiR_lt := by
      rw [List.getElem_append_right (by omega)]; simp [mid]
    have hGetL_i : (L ++ R)[iL]'(by omega) = L[iL]'hiL_lt :=
      List.getElem_append_left hiL_lt
    have hGetR_j : (L ++ R)[mid + jR - 1]'(by omega) = R[jR - 1]'(by omega) := by
      rw [List.getElem_append_right (by omega)]; congr 1; omega
    have hGetL_j : (L ++ R)[jL - 1]'(by omega) = L[jL - 1]'(by omega) :=
      List.getElem_append_left (by omega)
    have hRightEndAddr : ptr + BitVec.ofNat 64 (4 * (mid + jR)) - 4#64 =
        ptr + BitVec.ofNat 64 (4 * (mid + jR - 1)) := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact congrArg (ptr + ·) <| BitVec.eq_of_toNat_eq <| by
        have hN4 : (-4#64 : BitVec 64).toNat = 18446744073709551612 := rfl
        rw [BitVec.toNat_add, hN4, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hLeftEndAddr : ptr + BitVec.ofNat 64 (4 * jL) - 4#64 =
        ptr + BitVec.ofNat 64 (4 * (jL - 1)) := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact congrArg (ptr + ·) <| BitVec.eq_of_toNat_eq <| by
        have hN4 : (-4#64 : BitVec 64).toNat = 18446744073709551612 := rfl
        rw [BitVec.toNat_add, hN4, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    -- Step blk 53: 4 loads, forward store, backward store, loop condition
    buf_enter
    buf_load 0
    · exact bufCell_read_u32List_addr ptr _ .full (L ++ R) (i := mid + iR) rfl (by omega) (by omega)
    buf_load 0
    · exact bufCell_read_u32List_addr ptr _ .full (L ++ R) (i := iL) rfl (by omega) (by omega)
    buf_load 0
    · exact bufCell_read_u32List_addr ptr _ .full (L ++ R) (i := mid + jR - 1) hRightEndAddr (by omega) (by omega)
    buf_load 0
    · exact bufCell_read_u32List_addr ptr _ .full (L ++ R) (i := jL - 1) hLeftEndAddr (by omega) (by omega)
    rw [hGetR_i, hGetL_i, hGetR_j, hGetL_j]
    buf_pure 12
    -- Forward store to `ab 0 + 4 * k` at cell index `1 + k`
    let fwdVal : BitVec 32 := if (R[iR]'hiR_lt).toNat < (L[iL]'hiL_lt).toNat then R[iR]'hiR_lt else L[iL]'hiL_lt
    have hFwdValEq : (if (R[iR]'hiR_lt).ult (L[iL]'hiL_lt) = true then R[iR]'hiR_lt else L[iL]'hiL_lt) = fwdVal := by
      simp only [fwdVal, BitVec.ult, decide_eq_true_eq]
    have hFwdM : (M[k]'(by omega)).2 = fwdVal := by
      rw [hM_k]; simp only [fwdVal]; split <;> rfl
    have hPrefLen : (u32CellList (ab 0) 0 ((M.take k).map Prod.snd)).length = k := by
      rw [u32CellList_length, List.length_map, List.length_take, hMLen]; omega
    have hAt1 := bufMem_getElem?_mid (BufCell.init ptr .full (u32ListBytes (L ++ R)))
      (u32CellList (ab 0) 0 ((M.take k).map Prod.snd))
      (u32CellList (ab 0) (len - k) ((M.drop (len - k)).map Prod.snd))
      (BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * k)) (4 * (len - 2 * k)))
    rw [hPrefLen] at hAt1
    have hWrite1 : (BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * k)) (4 * (len - 2 * k))).write
        (ab 0 + (BitVec.ofNat 64 k <<< 2)) .w32 (.int .w32 fwdVal) =
        some [.init (ab 0 + BitVec.ofNat 64 (4 * k)) .full (Arm64.leBytes32 fwdVal),
              .uninit (ab 0 + BitVec.ofNat 64 (4 * (k + 1))) (4 * (len - 2 * k) - 4)] := by
      rw [bv64_ofNat_shl2 (by omega)]
      have hw := BufCell.write_uninit_w32_zero_gt (ab 0 + BitVec.ofNat 64 (4 * k))
        (4 * (len - 2 * k)) fwdVal (by omega) (by omega)
      rw [val_encodeLE_w32, BitVec.add_assoc, bv64_add4_mul k] at hw
      exact hw
    refine buf_step_store_at (1 + k) rfl (by simp [envGet, hFwdValEq]) hAt1 hWrite1 ?_
    have hRep1 := bufMem_replaceAt_mid (BufCell.init ptr .full (u32ListBytes (L ++ R)))
      (u32CellList (ab 0) 0 ((M.take k).map Prod.snd))
      (u32CellList (ab 0) (len - k) ((M.drop (len - k)).map Prod.snd))
      [BufCell.init (ab 0 + BitVec.ofNat 64 (4 * k)) .full (Arm64.leBytes32 fwdVal),
       BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * (k + 1))) (4 * (len - 2 * k) - 4)]
      (BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * k)) (4 * (len - 2 * k)))
    rw [hPrefLen] at hRep1
    rw [hRep1]
    have hTakeSucc : u32CellList (ab 0) 0 ((M.take k).map Prod.snd) ++
        [BufCell.init (ab 0 + BitVec.ofNat 64 (4 * k)) .full (Arm64.leBytes32 fwdVal)] =
        u32CellList (ab 0) 0 ((M.take (k + 1)).map Prod.snd) := by
      have hT : (M.take (k + 1)).map Prod.snd = (M.take k).map Prod.snd ++ [fwdVal] := by
        rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_singleton, hFwdM]
      rw [hT, u32CellList_append]
      simp [u32CellList, List.length_take, hMLen, show min k len = k by omega]
    have hMemAfter1 : BufCell.init ptr .full (u32ListBytes (L ++ R)) ::
        (u32CellList (ab 0) 0 ((M.take k).map Prod.snd) ++
         [BufCell.init (ab 0 + BitVec.ofNat 64 (4 * k)) .full (Arm64.leBytes32 fwdVal),
          BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * (k + 1))) (4 * (len - 2 * k) - 4)] ++
         u32CellList (ab 0) (len - k) ((M.drop (len - k)).map Prod.snd)) =
        BufCell.init ptr .full (u32ListBytes (L ++ R)) ::
        (u32CellList (ab 0) 0 ((M.take (k + 1)).map Prod.snd) ++
         BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * (k + 1))) (4 * (len - 2 * k - 1)) ::
         u32CellList (ab 0) (len - k) ((M.drop (len - k)).map Prod.snd)) := by
      have hSubEq : 4 * (len - 2 * k) - 4 = 4 * (len - 2 * k - 1) := by omega
      rw [hSubEq, ← hTakeSucc]
      simp [List.append_assoc]
    rw [hMemAfter1]
    buf_pure 40
    -- Backward store to `ab 0 + 4 * (len - 1 - k)` at cell index `1 + (k + 1)`
    let bwdVal : BitVec 32 :=
      if (R[jR - 1]'(by omega)).toNat < (L[jL - 1]'(by omega)).toNat then L[jL - 1]'(by omega)
      else R[jR - 1]'(by omega)
    have hBwdValEq :
        (if (L[jL - 1]'(by omega)).ult (R[jR - 1]'(by omega)) = true then R[jR - 1]'(by omega)
         else L[jL - 1]'(by omega)) = bwdVal := by
      simp only [bwdVal, BitVec.ult, decide_eq_true_eq]
      split <;> split <;> try rfl
      · omega
      · exact BitVec.eq_of_toNat_eq (by omega)
    have hBwdM : (M[len - k - 1]'(by omega)).2 = bwdVal := by
      rw [hM_back]; simp only [bwdVal]; split <;> rfl
    have hPrefLen2 : (u32CellList (ab 0) 0 ((M.take (k + 1)).map Prod.snd)).length = k + 1 := by
      rw [u32CellList_length, List.length_map, List.length_take, hMLen]; omega
    have hAt2 := bufMem_getElem?_mid (BufCell.init ptr .full (u32ListBytes (L ++ R)))
      (u32CellList (ab 0) 0 ((M.take (k + 1)).map Prod.snd))
      (u32CellList (ab 0) (len - k) ((M.drop (len - k)).map Prod.snd))
      (BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * (k + 1))) (4 * (len - 2 * k - 1)))
    rw [hPrefLen2] at hAt2
    have hDropPred : BufCell.init (ab 0 + BitVec.ofNat 64 (4 * (len - 1 - k))) .full (Arm64.leBytes32 bwdVal) ::
        u32CellList (ab 0) (len - k) ((M.drop (len - k)).map Prod.snd) =
        u32CellList (ab 0) (len - (k + 1)) ((M.drop (len - (k + 1))).map Prod.snd) := by
      have hD : (M.drop (len - (k + 1))).map Prod.snd = bwdVal :: (M.drop (len - k)).map Prod.snd := by
        rw [show len - (k + 1) = len - k - 1 by omega,
          List.drop_eq_getElem_cons (by omega), List.map_cons,
          show len - k - 1 + 1 = len - k by omega, hBwdM]
      rw [hD, show len - (k + 1) = len - 1 - k by omega]
      simp [u32CellList, show len - 1 - k + 1 = len - k by omega]
    -- Pointer update arithmetic for next iteration
    have hZext1 : BitVec.zeroExtend 64 (1#32 : BitVec 32) <<< 2 = 4#64 := rfl
    have hZext0 : BitVec.zeroExtend 64 (0#32 : BitVec 32) <<< 2 = 0#64 := rfl
    have hNeg1Shl : (0xffffffffffffffff#64 : BitVec 64) <<< 2 = 0xfffffffffffffffc#64 := rfl
    have hZeroShl : (0#64 : BitVec 64) <<< 2 = 0#64 := rfl
    have hRightUpd : ptr + BitVec.ofNat 64 (4 * (mid + iR)) +
        (BitVec.zeroExtend 64 (if (L[iL]'hiL_lt).ule (R[iR]'hiR_lt) = true then 0#32 else 1#32) <<< 2) =
        ptr + BitVec.ofNat 64 (4 * (mid + (M.take (k + 1)).countP (fun p => p.1))) := by
      dsimp only [iR, iL, M]
      rw [hNext_iR]
      simp only [BitVec.ule, decide_eq_true_eq]
      generalize L[List.countP (fun p => !p.1) (List.take k (Driftsort.mergeTagged BitVec.toNat L R))]'hiL_lt = a
      generalize R[List.countP (fun p => p.1) (List.take k (Driftsort.mergeTagged BitVec.toNat L R))]'hiR_lt = b
      by_cases hlt : b.toNat < a.toNat
      · simp only [hlt, ↓reduceIte, show ¬ (a.toNat ≤ b.toNat) by omega, hZext1]
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · simp only [hlt, ↓reduceIte, show a.toNat ≤ b.toNat by omega, hZext0, BitVec.add_zero, Nat.add_zero]
    have hLeftUpd : ptr + BitVec.ofNat 64 (4 * iL) +
        (BitVec.zeroExtend 64 (if (R[iR]'hiR_lt).ult (L[iL]'hiL_lt) = true then 0#32 else 1#32) <<< 2) =
        ptr + BitVec.ofNat 64 (4 * (M.take (k + 1)).countP (fun p => !p.1)) := by
      dsimp only [iR, iL, M]
      rw [hNext_iL]
      simp only [BitVec.ult, decide_eq_true_eq]
      generalize L[List.countP (fun p => !p.1) (List.take k (Driftsort.mergeTagged BitVec.toNat L R))]'hiL_lt = a
      generalize R[List.countP (fun p => p.1) (List.take k (Driftsort.mergeTagged BitVec.toNat L R))]'hiR_lt = b
      by_cases hlt : b.toNat < a.toNat
      · simp only [hlt, ↓reduceIte, hZext0, BitVec.add_zero, Nat.add_zero]
      · simp only [hlt, ↓reduceIte, hZext1]
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hRightEndUpd : (ptr + BitVec.ofNat 64 (4 * (mid + jR)) - 4#64) +
        ((if (R[jR - 1]'(by omega)).ult (L[jL - 1]'(by omega)) = true then 0#64 else 0xffffffffffffffff#64) <<< 2) =
        ptr + BitVec.ofNat 64 (4 * (mid + (M.take (len - (k + 1))).countP (fun p => p.1))) - 4#64 := by
      have hjL_lt : jL - 1 < L.length := by omega
      have hjR_lt : jR - 1 < R.length := by omega
      dsimp only [jR, jL, M] at hjL_lt hjR_lt ⊢
      have hSub1 : len - (k + 1) = len - k - 1 := by omega
      rw [hSub1, hNext_jR]
      simp only [BitVec.ult, decide_eq_true_eq]
      generalize L[List.countP (fun p => !p.1) (List.take (len - k) (Driftsort.mergeTagged BitVec.toNat L R)) - 1]'hjL_lt = a
      generalize R[List.countP (fun p => p.1) (List.take (len - k) (Driftsort.mergeTagged BitVec.toNat L R)) - 1]'hjR_lt = b
      by_cases hlt : b.toNat < a.toNat
      · simp only [hlt, ↓reduceIte, hZeroShl, BitVec.add_zero, Nat.sub_zero]
      · simp only [hlt, ↓reduceIte, hNeg1Shl]
        rw [show mid + (jR - 1) = mid + jR - 1 by omega]
        exact bv64_sub4_sub4 ptr (i := mid + jR) (by omega) (by omega)
    have hLeftEndUpd : (ptr + BitVec.ofNat 64 (4 * jL) - 4#64) +
        ((if (L[jL - 1]'(by omega)).ule (R[jR - 1]'(by omega)) = true then 0#64 else 0xffffffffffffffff#64) <<< 2) =
        ptr + BitVec.ofNat 64 (4 * (M.take (len - (k + 1))).countP (fun p => !p.1)) - 4#64 := by
      have hjL_lt : jL - 1 < L.length := by omega
      have hjR_lt : jR - 1 < R.length := by omega
      dsimp only [jR, jL, M] at hjL_lt hjR_lt ⊢
      have hSub1 : len - (k + 1) = len - k - 1 := by omega
      rw [hSub1, hNext_jL]
      simp only [BitVec.ule, decide_eq_true_eq]
      generalize L[List.countP (fun p => !p.1) (List.take (len - k) (Driftsort.mergeTagged BitVec.toNat L R)) - 1]'hjL_lt = a
      generalize R[List.countP (fun p => p.1) (List.take (len - k) (Driftsort.mergeTagged BitVec.toNat L R)) - 1]'hjR_lt = b
      by_cases hlt : b.toNat < a.toNat
      · simp only [hlt, ↓reduceIte, show ¬ (a.toNat ≤ b.toNat) by omega, hNeg1Shl]
        exact bv64_sub4_sub4 ptr (i := jL) hjL_pos (by omega)
      · simp only [hlt, ↓reduceIte, show a.toNat ≤ b.toNat by omega, hZeroShl, BitVec.add_zero, Nat.sub_zero]
    -- Split on whether remaining uninit gap collapses to 0 (final even iteration) or stays > 0
    by_cases hEndEven : rem' = 0 ∧ len = 2 * mid
    · rcases hEndEven with ⟨rfl, hEven⟩
      have hWrite2 : (BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * (k + 1))) (4 * (len - 2 * k - 1))).write
          (ab 0 + BitVec.ofNat 64 (4 * (len - 1 - k))) .w32 (.int .w32 bwdVal) =
          some [.init (ab 0 + BitVec.ofNat 64 (4 * (len - 1 - k))) .full (Arm64.leBytes32 bwdVal)] := by
        have hEq1 : len - 1 - k = k + 1 := by omega
        have hEq2 : 4 * (len - 2 * k - 1) = 4 := by omega
        rw [hEq1, hEq2]
        have hw := BufCell.write_uninit_zero_eq (ab 0 + BitVec.ofNat 64 (4 * (k + 1))) .w32 (.int .w32 bwdVal)
        simpa [val_encodeLE_w32] using hw
      refine buf_step_store_at (1 + (k + 1)) rfl (by simp [envGet, hBwdValEq]) hAt2 hWrite2 ?_
      have hRep2 := bufMem_replaceAt_mid (BufCell.init ptr .full (u32ListBytes (L ++ R)))
        (u32CellList (ab 0) 0 ((M.take (k + 1)).map Prod.snd))
        (u32CellList (ab 0) (len - k) ((M.drop (len - k)).map Prod.snd))
        [BufCell.init (ab 0 + BitVec.ofNat 64 (4 * (len - 1 - k))) .full (Arm64.leBytes32 bwdVal)]
        (BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * (k + 1))) (4 * (len - 2 * k - 1)))
      rw [hPrefLen2] at hRep2
      rw [hRep2]
      buf_pure 8
      have hKMid : k + 1 = mid := by omega
      have hKAdd : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp
      buf_branch
      · rename_i hBr; exfalso; rw [hKAdd, hKMid] at hBr; simp at hBr
      · rw [hKAdd, hRightUpd, hLeftUpd, hRightEndUpd, hLeftEndUpd]
        have hDropMid : BufCell.init (ab 0 + BitVec.ofNat 64 (4 * (len - 1 - k))) .full (Arm64.leBytes32 bwdVal) ::
            u32CellList (ab 0) (len - k) ((M.drop (len - k)).map Prod.snd) =
            u32CellList (ab 0) mid ((M.drop mid).map Prod.snd) := by
          rw [hDropPred, hKMid, show len - mid = mid by omega]
        rw [hKMid]
        refine BufReaches.done _ _ _ _ ⟨rfl, ?_⟩
        congr 1
        rw [List.append_assoc, List.singleton_append, hDropMid]
        have hApp := u32CellList_append (ab 0) 0 ((M.take mid).map Prod.snd) ((M.drop mid).map Prod.snd)
        simp only [Nat.zero_add, List.length_map, List.length_take, hMLen,
          show min mid len = mid by omega] at hApp
        rw [← hApp, ← List.map_append, List.take_append_drop]
    · have hGapPos : 0 < len - 2 * (k + 1) := by omega
      have hOffPos : 0 < 4 * (len - 2 * (k + 1)) := by omega
      have hWrite2 : (BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * (k + 1))) (4 * (len - 2 * k - 1))).write
          (ab 0 + BitVec.ofNat 64 (4 * (len - 1 - k))) .w32 (.int .w32 bwdVal) =
          some [.uninit (ab 0 + BitVec.ofNat 64 (4 * (k + 1))) (4 * (len - 2 * (k + 1))),
                .init (ab 0 + BitVec.ofNat 64 (4 * (len - 1 - k))) .full (Arm64.leBytes32 bwdVal)] := by
        have hAddr2 : ab 0 + BitVec.ofNat 64 (4 * (len - 1 - k)) =
            (ab 0 + BitVec.ofNat 64 (4 * (k + 1))) + BitVec.ofNat 64 (4 * (len - 2 * (k + 1))) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp; omega
        have hLen2 : 4 * (len - 2 * k - 1) = 4 * (len - 2 * (k + 1)) + 4 := by omega
        rw [hAddr2, hLen2]
        have hw := BufCell.write_uninit_at_tail (ab 0 + BitVec.ofNat 64 (4 * (k + 1)))
          (4 * (len - 2 * (k + 1))) .w32 (.int .w32 bwdVal) hOffPos (by simp [MemW.bytes]; omega)
        simp only [MemW.bytes, val_encodeLE_w32] at hw
        exact hw
      refine buf_step_store_at (1 + (k + 1)) rfl (by simp [envGet, hBwdValEq]) hAt2 hWrite2 ?_
      have hRep2 := bufMem_replaceAt_mid (BufCell.init ptr .full (u32ListBytes (L ++ R)))
        (u32CellList (ab 0) 0 ((M.take (k + 1)).map Prod.snd))
        (u32CellList (ab 0) (len - k) ((M.drop (len - k)).map Prod.snd))
        [BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * (k + 1))) (4 * (len - 2 * (k + 1))),
         BufCell.init (ab 0 + BitVec.ofNat 64 (4 * (len - 1 - k))) .full (Arm64.leBytes32 bwdVal)]
        (BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * (k + 1))) (4 * (len - 2 * k - 1)))
      rw [hPrefLen2] at hRep2
      rw [hRep2]
      have hMemAfter2 : BufCell.init ptr .full (u32ListBytes (L ++ R)) ::
          (u32CellList (ab 0) 0 ((M.take (k + 1)).map Prod.snd) ++
           [BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * (k + 1))) (4 * (len - 2 * (k + 1))),
            BufCell.init (ab 0 + BitVec.ofNat 64 (4 * (len - 1 - k))) .full (Arm64.leBytes32 bwdVal)] ++
           u32CellList (ab 0) (len - k) ((M.drop (len - k)).map Prod.snd)) =
          BufCell.init ptr .full (u32ListBytes (L ++ R)) ::
          (u32CellList (ab 0) 0 ((M.take (k + 1)).map Prod.snd) ++
           BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * (k + 1))) (4 * (len - 2 * (k + 1))) ::
           u32CellList (ab 0) (len - (k + 1)) ((M.drop (len - (k + 1))).map Prod.snd)) := by
        simp only [List.append_assoc, List.cons_append, List.nil_append, hDropPred]
      rw [hMemAfter2]
      buf_pure 8
      have hKAdd : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp
      by_cases hRem0 : rem' = 0
      · subst hRem0
        have hKMid : k + 1 = mid := by omega
        have hOdd : len = 2 * mid + 1 := by omega
        buf_branch
        · rename_i hBr; exfalso; rw [hKAdd, hKMid] at hBr; simp at hBr
        · rw [hKAdd, hRightUpd, hLeftUpd, hRightEndUpd, hLeftEndUpd, hKMid]
          refine BufReaches.done _ _ _ _ ⟨rfl, ?_⟩
          simp only [show ¬ (len = 2 * mid) by omega, ↓reduceIte,
            show 4 * (len - 2 * mid) = 4 by omega, show len - mid = mid + 1 by omega]
      · have hKNe : BitVec.ofNat 64 mid ≠ BitVec.ofNat 64 (k + 1) := by
          intro hE; have := congrArg BitVec.toNat hE; simp at this; omega
        buf_branch
        · have hBackSub : BitVec.ofNat 64 (4 * (len - 1 - k)) - 4#64 =
              BitVec.ofNat 64 (4 * (len - 1 - (k + 1))) := by
            simpa [show len - 1 - k - 1 = len - 1 - (k + 1) by omega] using
              bv64_sub4_mul (len - 1 - k) (by omega) (by omega)
          rw [hKAdd, hBackSub, hRightUpd, hLeftUpd, hRightEndUpd, hLeftEndUpd]
          exact ih (k + 1) (by omega) (by omega)
        · rename_i hBr; exfalso; rw [hKAdd] at hBr; exact hKNe (by simpa using hBr)

private theorem bimerge_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    (ptr : BitVec 64) (L R : List (BitVec 32))
    (hL : Driftsort.SortedByKey BitVec.toNat L) (hR : Driftsort.SortedByKey BitVec.toNat R)
    (hMidEq : L.length = (L.length + R.length) / 2)
    (hLo : 18 ≤ L.length + R.length) (hHi : L.length + R.length < 33)
    (hVa : ptr.toNat + 4 * (L.length + R.length) ≤ 2 ^ 48) :
    let len := L.length + R.length
    let mid := L.length
    let midPtr := ptr + BitVec.ofNat 64 (4 * mid)
    let M := Driftsort.mergeTagged BitVec.toNat L R
    BufReaches (promoteFn quicksortU32_l2 .empty) symAddr ab tls
      (fun out m' =>
        out = .jump 58 [.int .w64 (BitVec.ofNat 64 (4 * len)), .int .w64 ptr] [] ∧
        m' = BufCell.init ptr .full (u32ListBytes (L ++ R)) ::
          u32CellList (ab 0) 0 (M.map Prod.snd))
      52 [.int .w64 midPtr, .int .w64 (BitVec.ofNat 64 mid), .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 len)]
      [] [BufCell.init ptr .full (u32ListBytes (L ++ R)), BufCell.uninit (ab 0) (4 * len)] := by
  intro len mid midPtr M
  have hMLen : M.length = len := Driftsort.mergeTagged_length L R
  have hAllL : M.countP (fun p => !p.1) = mid := Driftsort.mergeTagged_countP_false L R
  have hAllR : M.countP (fun p => p.1) = R.length := Driftsort.mergeTagged_countP_true L R
  -- Step blk 52 → blk 53
  buf_enter; buf_pure 16; buf_br
  rw [bv64_ofNat_shl2 (by omega)]
  have hB53 := blk53_bimerge_bufReaches (symAddr := symAddr) (ab := ab) (tls := tls)
    ptr L R hL hR hMidEq hLo hHi mid 0 (by omega) (by omega)
  have hSub4Len : BitVec.ofNat 64 (4 * len) - 4#64 = BitVec.ofNat 64 (4 * (len - 1)) :=
    bv64_sub4_mul len (by omega) (by omega)
  have hRE0 : ptr + (BitVec.ofNat 64 (4 * len) - 4#64) =
      ptr + BitVec.ofNat 64 (4 * (mid + R.length)) - 4#64 := by
    rw [show mid + R.length = len by omega]; bv_omega
  have hM0Eq : (BufCell.init ptr .full (u32ListBytes (L ++ R)) ::
      (u32CellList (ab 0) 0 ((M.take 0).map Prod.snd) ++
       BufCell.uninit (ab 0) (4 * len) ::
       u32CellList (ab 0) len ((M.drop len).map Prod.snd))) =
      [BufCell.init ptr .full (u32ListBytes (L ++ R)), BufCell.uninit (ab 0) (4 * len)] := by
    simp [u32CellList, List.drop_of_length_le (by omega : M.length ≤ len)]
  have hInitArg :
      (M.take 0).countP (fun p => !p.1) = 0 ∧
      (M.take 0).countP (fun p => p.1) = 0 ∧
      (M.take len).countP (fun p => !p.1) = mid ∧
      (M.take len).countP (fun p => p.1) = R.length := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp [List.take_of_length_le (by omega : M.length ≤ len), hAllL]
    · simp [List.take_of_length_le (by omega : M.length ≤ len), hAllR]
  dsimp only [len, mid, M] at hM0Eq hInitArg
  dsimp only at hB53
  simp only [Nat.sub_zero, Nat.mul_zero, BitVec.add_zero] at hB53
  rw [hM0Eq, hInitArg.1, hInitArg.2.1, hInitArg.2.2.1, hInitArg.2.2.2] at hB53
  simp only [Nat.add_zero, Nat.mul_zero, BitVec.add_zero] at hB53
  rw [hRE0, hSub4Len]
  refine bufReaches_bind hB53 ?_ (by intro _ _ _ h; rcases h with ⟨hOut, _⟩; cases hOut)
  rintro _ _ _ _ ⟨hOut, hM54⟩
  injection hOut with hB hVs hRs; subst hB; subst hVs; subst hRs; subst hM54
  -- Shared closure from blk 56 when left = leftEnd and right = rightEnd + 4
  have hFrom56 : ∀ (jL jR : Nat),
      BufReaches (promoteFn quicksortU32_l2 .empty) symAddr ab tls
        (fun out m' =>
          out = .jump 58 [.int .w64 (BitVec.ofNat 64 (4 * len)), .int .w64 ptr] [] ∧
          m' = BufCell.init ptr .full (u32ListBytes (L ++ R)) ::
            u32CellList (ab 0) 0 (M.map Prod.snd))
        56 [.int .w64 (BitVec.ofNat 64 (4 * len)),
            .int .w64 (ptr + BitVec.ofNat 64 (4 * (mid + jR))),
            .int .w64 (ptr + BitVec.ofNat 64 (4 * jL)),
            .int .w64 (ptr + BitVec.ofNat 64 (4 * (mid + jR)) - 4#64),
            .int .w64 (ptr + BitVec.ofNat 64 (4 * jL)),
            .int .w64 ptr]
        [] (BufCell.init ptr .full (u32ListBytes (L ++ R)) :: u32CellList (ab 0) 0 (M.map Prod.snd)) := by
    intro jL jR
    buf_enter; buf_pure 4
    buf_branch
    · rename_i hBr; exfalso; simp at hBr
    · buf_enter; buf_pure 6
      buf_branch
      · rename_i hBr; exfalso; simp at hBr
      · exact BufReaches.done _ _ _ _ ⟨rfl, rfl⟩
  -- Step blk 54: branch on len &&& 1 == 0
  buf_enter; buf_pure 10
  by_cases hEven : len = 2 * mid
  · have hAnd0 : BitVec.ofNat 64 len &&& 1#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and]; omega
    buf_branch
    · have hSubMid : L.length + R.length - L.length = L.length := by omega
      rw [hSubMid]
      exact hFrom56 _ _
    · rename_i hBr; exfalso; rw [hAnd0] at hBr; simp at hBr
  · have hOdd : len = 2 * mid + 1 := by omega
    have hAnd1 : BitVec.ofNat 64 len &&& 1#64 ≠ 0#64 := by
      intro hE; have := congrArg BitVec.toNat hE; simp [BitVec.toNat_and] at this; omega
    buf_branch
    · rename_i hBr; exfalso; exact hAnd1 (by simpa using hBr)
    · -- blk 55: odd middle element!
      have hSubOdd : L.length + R.length - L.length = L.length + 1 := by omega
      rw [hSubOdd]
      have hBiOdd := Driftsort.mergeTagged_biMerge_odd hL hR mid hOdd
      let iL := (M.take mid).countP (fun p => !p.1)
      let iR := (M.take mid).countP (fun p => p.1)
      let jL := (M.take (mid + 1)).countP (fun p => !p.1)
      let jR := (M.take (mid + 1)).countP (fun p => p.1)
      have hPrefMid : (u32CellList (ab 0) 0 ((M.take mid).map Prod.snd)).length = mid := by
        rw [u32CellList_length, List.length_map, List.length_take, hMLen]; omega
      have hAtMid := bufMem_getElem?_mid (BufCell.init ptr .full (u32ListBytes (L ++ R)))
        (u32CellList (ab 0) 0 ((M.take mid).map Prod.snd))
        (u32CellList (ab 0) (mid + 1) ((M.drop (mid + 1)).map Prod.snd))
        (BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * mid)) 4)
      rw [hPrefMid] at hAtMid
      have hFinishCells : ∀ (midVal : BitVec 32), (M[mid]'(by omega)).2 = midVal →
          BufCell.init ptr .full (u32ListBytes (L ++ R)) ::
            (u32CellList (ab 0) 0 ((M.take mid).map Prod.snd) ++
             [BufCell.init (ab 0 + BitVec.ofNat 64 (4 * mid)) .full (Arm64.leBytes32 midVal)] ++
             u32CellList (ab 0) (mid + 1) ((M.drop (mid + 1)).map Prod.snd)) =
          BufCell.init ptr .full (u32ListBytes (L ++ R)) ::
            u32CellList (ab 0) 0 (M.map Prod.snd) := by
        intro midVal hMV
        congr 1
        have hT : u32CellList (ab 0) 0 ((M.take mid).map Prod.snd) ++
            [BufCell.init (ab 0 + BitVec.ofNat 64 (4 * mid)) .full (Arm64.leBytes32 midVal)] =
            u32CellList (ab 0) 0 ((M.take (mid + 1)).map Prod.snd) := by
          have hE : (M.take (mid + 1)).map Prod.snd = (M.take mid).map Prod.snd ++ [midVal] := by
            rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_singleton, hMV]
          rw [hE, u32CellList_append]; simp [u32CellList, List.length_take, hMLen, show min mid len = mid by omega]
        have hApp := u32CellList_append (ab 0) 0
          ((M.take (mid + 1)).map Prod.snd) ((M.drop (mid + 1)).map Prod.snd)
        simp only [Nat.zero_add, List.length_map, List.length_take, hMLen,
          show min (mid + 1) len = mid + 1 by omega] at hApp
        rw [hT, ← hApp, ← List.map_append, List.take_append_drop]
      have hjLLe : jL ≤ mid := hAllL ▸ countP_take_le_all _ M (mid + 1)
      have hjRLe : jR ≤ R.length := hAllR ▸ countP_take_le_all _ M (mid + 1)
      have hZext1 : BitVec.zeroExtend 64 (1#32 : BitVec 32) <<< 2 = 4#64 := rfl
      have hZext0 : BitVec.zeroExtend 64 (0#32 : BitVec 32) <<< 2 = 0#64 := rfl
      buf_enter; buf_pure 22
      rcases hBiOdd with ⟨hiLt, hjLeq, hjReq, hiL_lt, hMidL⟩ | ⟨hiEq, hjReq, hiR_lt, hMidR⟩
      · -- Case 1: iL < jL, middle element is L[iL]
        have hiL_lt' : iL < L.length := hiL_lt
        have hiLLe : iL ≤ len := by omega
        have hjLLeLen : jL ≤ len := by omega
        have hPtrUlt : (ptr + BitVec.ofNat 64 (4 * iL)).ult (ptr + BitVec.ofNat 64 (4 * jL)) = true := by
          have hLt := (bv64_ptr_ult_iff ptr hVa hiLLe hjLLeLen).mpr hiLt
          rw [BitVec.ult, decide_eq_true_eq]; exact BitVec.lt_def.mp hLt
        have hPtrNotUle : (ptr + BitVec.ofNat 64 (4 * jL)).ule (ptr + BitVec.ofNat 64 (4 * iL)) = false := by
          have hLt := (bv64_ptr_ult_iff ptr hVa hiLLe hjLLeLen).mpr hiLt
          rw [BitVec.ule, decide_eq_false_iff_not]; rw [BitVec.lt_def] at hLt; omega
        have hSrcEq : (if (ptr + BitVec.ofNat 64 (4 * iL)).ult (ptr + BitVec.ofNat 64 (4 * jL)) = true
            then ptr + BitVec.ofNat 64 (4 * iL) else ptr + BitVec.ofNat 64 (4 * (mid + iR))) =
            ptr + BitVec.ofNat 64 (4 * iL) := by
          rw [hPtrUlt]; rfl
        have hRead := bufCell_read_u32List_addr ptr _ .full (L ++ R) (i := iL) hSrcEq
          (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
        have hGetL : (L ++ R)[iL]'(by rw [List.length_append]; omega) = L[iL]'hiL_lt' :=
          List.getElem_append_left hiL_lt'
        rw [hGetL] at hRead
        buf_load 0
        · exact hRead
        buf_pure 6
        have hWriteMid : (BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * mid)) 4).write
            (ab 0 + (BitVec.ofNat 64 mid <<< 2)) .w32 (.int .w32 (L[iL]'hiL_lt')) =
            some [.init (ab 0 + BitVec.ofNat 64 (4 * mid)) .full (Arm64.leBytes32 (L[iL]'hiL_lt'))] := by
          rw [bv64_ofNat_shl2 (by omega)]
          simpa [val_encodeLE_w32] using
            BufCell.write_uninit_zero_eq (ab 0 + BitVec.ofNat 64 (4 * mid)) .w32 (.int .w32 (L[iL]'hiL_lt'))
        refine buf_step_store_at (1 + mid) rfl rfl hAtMid hWriteMid ?_
        have hRepMid := bufMem_replaceAt_mid (BufCell.init ptr .full (u32ListBytes (L ++ R)))
          (u32CellList (ab 0) 0 ((M.take mid).map Prod.snd))
          (u32CellList (ab 0) (mid + 1) ((M.drop (mid + 1)).map Prod.snd))
          [BufCell.init (ab 0 + BitVec.ofNat 64 (4 * mid)) .full (Arm64.leBytes32 (L[iL]'hiL_lt'))]
          (BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * mid)) 4)
        rw [hPrefMid] at hRepMid
        rw [hRepMid, hFinishCells (L[iL]'hiL_lt') hMidL]
        buf_br
        have hLAdv : ptr + BitVec.ofNat 64 (4 * iL) +
            (BitVec.zeroExtend 64 (if (ptr + BitVec.ofNat 64 (4 * jL)).ule (ptr + BitVec.ofNat 64 (4 * iL)) = true then 0#32 else 1#32) <<< 2) =
            ptr + BitVec.ofNat 64 (4 * jL) := by
          rw [hPtrNotUle]; simp only [Bool.false_eq_true, ↓reduceIte, hZext1]
          rw [show jL = iL + 1 from hjLeq, BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hRStay : ptr + BitVec.ofNat 64 (4 * (mid + iR)) +
            (BitVec.zeroExtend 64 (if (ptr + BitVec.ofNat 64 (4 * iL)).ult (ptr + BitVec.ofNat 64 (4 * jL)) = true then 0#32 else 1#32) <<< 2) =
            ptr + BitVec.ofNat 64 (4 * (mid + jR)) := by
          rw [hPtrUlt]; simp only [↓reduceIte, hZext0, BitVec.add_zero]
          rw [show jR = iR from hjReq]
        dsimp only [iL, iR, jL, jR, mid, M] at hLAdv hRStay
        rw [hLAdv, hRStay]
        exact hFrom56 jL jR
      · -- Case 2: iL = jL, middle element is R[iR]
        have hiR_lt' : iR < R.length := hiR_lt
        have hPtrUle : (ptr + BitVec.ofNat 64 (4 * jL)).ule (ptr + BitVec.ofNat 64 (4 * iL)) = true := by
          rw [show iL = jL from hiEq, BitVec.ule, decide_eq_true_eq]; exact Nat.le_refl _
        have hPtrNotUlt : (ptr + BitVec.ofNat 64 (4 * iL)).ult (ptr + BitVec.ofNat 64 (4 * jL)) = false := by
          rw [show iL = jL from hiEq, BitVec.ult, decide_eq_false_iff_not]; omega
        have hSrcEq : (if (ptr + BitVec.ofNat 64 (4 * iL)).ult (ptr + BitVec.ofNat 64 (4 * jL)) = true
            then ptr + BitVec.ofNat 64 (4 * iL) else ptr + BitVec.ofNat 64 (4 * (mid + iR))) =
            ptr + BitVec.ofNat 64 (4 * (mid + iR)) := by
          rw [hPtrNotUlt]; rfl
        have hRead := bufCell_read_u32List_addr ptr _ .full (L ++ R) (i := mid + iR) hSrcEq
          (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
        have hGetR : (L ++ R)[mid + iR]'(by rw [List.length_append]; omega) = R[iR]'hiR_lt' := by
          rw [List.getElem_append_right (by omega)]; simp [mid]
        rw [hGetR] at hRead
        buf_load 0
        · exact hRead
        buf_pure 6
        have hWriteMid : (BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * mid)) 4).write
            (ab 0 + (BitVec.ofNat 64 mid <<< 2)) .w32 (.int .w32 (R[iR]'hiR_lt')) =
            some [.init (ab 0 + BitVec.ofNat 64 (4 * mid)) .full (Arm64.leBytes32 (R[iR]'hiR_lt'))] := by
          rw [bv64_ofNat_shl2 (by omega)]
          simpa [val_encodeLE_w32] using
            BufCell.write_uninit_zero_eq (ab 0 + BitVec.ofNat 64 (4 * mid)) .w32 (.int .w32 (R[iR]'hiR_lt'))
        refine buf_step_store_at (1 + mid) rfl rfl hAtMid hWriteMid ?_
        have hRepMid := bufMem_replaceAt_mid (BufCell.init ptr .full (u32ListBytes (L ++ R)))
          (u32CellList (ab 0) 0 ((M.take mid).map Prod.snd))
          (u32CellList (ab 0) (mid + 1) ((M.drop (mid + 1)).map Prod.snd))
          [BufCell.init (ab 0 + BitVec.ofNat 64 (4 * mid)) .full (Arm64.leBytes32 (R[iR]'hiR_lt'))]
          (BufCell.uninit (ab 0 + BitVec.ofNat 64 (4 * mid)) 4)
        rw [hPrefMid] at hRepMid
        rw [hRepMid, hFinishCells (R[iR]'hiR_lt') hMidR]
        buf_br
        have hLStay : ptr + BitVec.ofNat 64 (4 * iL) +
            (BitVec.zeroExtend 64 (if (ptr + BitVec.ofNat 64 (4 * jL)).ule (ptr + BitVec.ofNat 64 (4 * iL)) = true then 0#32 else 1#32) <<< 2) =
            ptr + BitVec.ofNat 64 (4 * jL) := by
          rw [hPtrUle]; simp only [↓reduceIte, hZext0, BitVec.add_zero]
          rw [show iL = jL from hiEq]
        have hRAdv : ptr + BitVec.ofNat 64 (4 * (mid + iR)) +
            (BitVec.zeroExtend 64 (if (ptr + BitVec.ofNat 64 (4 * iL)).ult (ptr + BitVec.ofNat 64 (4 * jL)) = true then 0#32 else 1#32) <<< 2) =
            ptr + BitVec.ofNat 64 (4 * (mid + jR)) := by
          rw [hPtrNotUlt]; simp only [Bool.false_eq_true, ↓reduceIte, hZext1]
          rw [show jR = iR + 1 from hjReq, BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        dsimp only [iL, iR, jL, jR, mid, M] at hLStay hRAdv
        rw [hLStay, hRAdv]
        exact hFrom56 jL jR

/-! ## 5. Top-Level Exported `small_sort_network` Theorem (`blk 1`) -/

private theorem bv64_lshr1_ofNat (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]
  omega

/-- End-to-end ProofLib V5 Tier 0 verification of the inlined `small_sort_network`
    (`len < 33`) sub-CFG of `quicksortU32_l2`, entered at block 1 with `[ptr, len]`. -/
public theorem quicksortU32_small_sort_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {d memcpyStack : Nat} {ptr : BitVec 64} {xs : List (BitVec 32)} {R : SepProp}
    [AtomSep.IPM.ElimBupd (post [])]
    (hMemcpyNone : P.fns 3 = none)
    (hMemcpy : ∀ dstBs srcBs,
      ext.calls 3 15 (V4CallSpec.ofCallSpecExact 15 3 0
        (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)))
    (hLen : xs.length < 33)
    (hPost : ∀ ys : List (BitVec 32), UnstableSortedByKey BitVec.toNat xs ys →
      (ptsTo ptr .full (u32ListBytes ys) ∗ ptsToUninit (ab 0) 128 ∗ R) ⊢ post []) :
    (ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit (ab 0) 128 ∗ R) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        quicksortU32_l2 ab post tailPost onExit 1
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length)] := by
  have hSys : SyscallFrameHyp (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased cfg onExit :=
    arm64WpSyscall_frame_l .erased cfg onExit
  -- Case 1: len < 2 (immediate return via blk 1 → blk 59)
  by_cases hLt2 : xs.length < 2
  · prog_enter; prog_steps_block
    prog_branch_true by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
    -- blk 59: ret []
    prog_enter; prog_steps_block
    have hSorted : UnstableSortedByKey BitVec.toNat xs xs := by
      rcases xs with _ | ⟨a, _ | ⟨b, _⟩⟩
      · exact UnstableSortedByKey.nil
      · exact UnstableSortedByKey.singleton a
      · simp at hLt2; omega
    exact hPost xs hSorted
  -- Case 2: 2 ≤ len < 33 — step blk 1 → blk 2 → blk 3
  · have hGe2 : 2 ≤ xs.length := by omega
    -- Extract VA bounds for `ptr` and `ab 0`
    have hPtrVa : (ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit (ab 0) 128 ∗ R) ⊢
        ⌜ptr.toNat + 4 * xs.length ≤ Arm64.USER_VA_LIMIT⌝ ∗
        (⌜(ab 0).toNat + 128 ≤ Arm64.USER_VA_LIMIT⌝ ∗
         (ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit (ab 0) 128 ∗ R)) := by
      have hNe : u32ListBytes xs ≠ [] := by
        intro hE; have := congrArg List.length hE; rw [u32ListBytes_length] at this; simp at this; omega
      have h1 := AtomSep.ptsTo_va_bound (addr := ptr) (dq := .full) (bs := u32ListBytes xs) hNe
      rw [u32ListBytes_length] at h1
      have h2 := AtomSep.ptsToUninit_va_bound (addr := ab 0) (len := 128) (by omega)
      have h1' := AtomSep.assert_pure_left h1
      have h2' := AtomSep.assert_pure_left h2
      refine AtomSep.Entails.trans
        (AtomSep.sepConj_mono h1' (AtomSep.sepConj_mono h2' (AtomSep.Entails.refl R))) ?_
      sep_perm
    refine AtomSep.Entails.trans hPtrVa (AtomSep.pure_sepConj_elim_left fun hVaPtr =>
      AtomSep.pure_sepConj_elim_left fun hVaAb => ?_)
    prog_enter; prog_steps_block
    prog_branch_false by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
    -- blk 2 → blk 3
    prog_enter; prog_pure_n 12; prog_term
    have hMidShift : BitVec.ofNat 64 xs.length >>> 1 = BitVec.ofNat 64 (xs.length / 2) :=
      bv64_lshr1_ofNat xs.length (by omega)
    rw [hMidShift, bv64_ofNat_shl2 (by omega)]
    let mid := xs.length / 2
    let midPtr := ptr + BitVec.ofNat 64 (4 * mid)
    by_cases hLt18 : xs.length < 18
    · -- Subcase 2a: 2 ≤ len < 18 (single pass, no merge, no memcpy)
      simp only [BitVec.ult, BitVec.toNat_ofNat,
        show xs.length % 2 ^ 64 < 18 % 2 ^ 64 by omega, decide_true, ↓reduceIte]
      have hSub := subslice_sort_bufReaches
        (symAddr := arm64V4Arch.symAddr ext) (ab := ab) (tls := arm64V4Arch.tlsBase cfg)
        midPtr (BitVec.ofNat 64 mid) ptr ptr (BitVec.ofNat 64 xs.length) xs hGe2 hLt18
      rw [← interpBufMem_singleton_init ptr .full (u32ListBytes xs)]
      refine wpBlockTerm_of_bufReaches_arm64 hSys _ _ hSub ?_ ?_
      · rintro _ _ _ _ ⟨ys, hOut, hM, hSort⟩
        injection hOut with hB hVs hRs; subst hB; subst hVs; subst hRs; subst hM
        rw [interpBufMem_singleton_init]
        -- blk 10 → blk 59 → ret []
        prog_enter; prog_steps_block
        prog_branch_true by
          simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
        prog_enter; prog_steps_block
        exact hPost ys hSort
      · intro _ _ _ ⟨_, hOut, _⟩; cases hOut
    · -- Subcase 2b: 18 ≤ len < 33 (two passes + bidirectional merge + memcpy)
      have hGe18 : 18 ≤ xs.length := by omega
      simp only [BitVec.ult, BitVec.toNat_ofNat,
        show ¬ (xs.length % 2 ^ 64 < 18 % 2 ^ 64) by omega, decide_false]
      let L0 := xs.take mid
      let R0 := xs.drop mid
      have hL0Len : L0.length = mid := by simp [L0, mid]; omega
      have hR0Len : R0.length = xs.length - mid := by simp [R0, mid]
      have hSplit0 := u32Array_split_at ptr .full xs mid (by omega) (by omega)
      rw [hSplit0]
      -- Pass 1: sort L0 via subslice_sort_bufReaches
      have hSub1 := subslice_sort_bufReaches
        (symAddr := arm64V4Arch.symAddr ext) (ab := ab) (tls := arm64V4Arch.tlsBase cfg)
        midPtr (BitVec.ofNat 64 mid) ptr ptr (BitVec.ofNat 64 xs.length) L0 (by omega) (by omega)
      rw [hL0Len] at hSub1
      have hPack1 : ((ptsTo ptr .full (u32ListBytes L0) ∗ ptsTo midPtr .full (u32ListBytes R0)) ∗
          ptsToUninit (ab 0) 128 ∗ R) ⊢
          (interpBufMem (inferInstance : AtomSep.IPM.IpmLogic SepProp)
            [BufCell.init ptr .full (u32ListBytes L0)] ∗
            (ptsTo midPtr .full (u32ListBytes R0) ∗ ptsToUninit (ab 0) 128 ∗ R)) := by
        rw [interpBufMem_singleton_init]; sep_perm
      refine AtomSep.Entails.trans hPack1
        (wpBlockTerm_of_bufReaches_arm64 hSys _ _ hSub1 ?_ ?_)
      · rintro _ _ _ _ ⟨L, hOut1, hM1, hSortL⟩
        injection hOut1 with hB hVs hRs; subst hB; subst hVs; subst hRs; subst hM1
        rw [interpBufMem_singleton_init]
        have hLLen : L.length = mid := hSortL.length_eq.trans hL0Len
        -- blk 10 → blk 11 → blk 3 (curPtr == ptr is true!)
        prog_enter; prog_steps_block
        prog_branch_false by
          simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
        prog_enter; prog_steps_block
        prog_branch_true by simp
        -- Pass 2: sort R0 at midPtr
        have hSubLen : BitVec.ofNat 64 xs.length - BitVec.ofNat 64 mid =
            BitVec.ofNat 64 R0.length := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, hR0Len]; omega
        rw [hSubLen]
        have hSub2 := subslice_sort_bufReaches
          (symAddr := arm64V4Arch.symAddr ext) (ab := ab) (tls := arm64V4Arch.tlsBase cfg)
          midPtr (BitVec.ofNat 64 mid) midPtr ptr (BitVec.ofNat 64 xs.length) R0
          (by omega) (by omega)
        have hPack2 : (ptsTo ptr .full (u32ListBytes L) ∗
            ptsTo midPtr .full (u32ListBytes R0) ∗ ptsToUninit (ab 0) 128 ∗ R) ⊢
            (interpBufMem (inferInstance : AtomSep.IPM.IpmLogic SepProp)
              [BufCell.init midPtr .full (u32ListBytes R0)] ∗
              (ptsTo ptr .full (u32ListBytes L) ∗ ptsToUninit (ab 0) 128 ∗ R)) := by
          rw [interpBufMem_singleton_init]; sep_perm
        refine AtomSep.Entails.trans hPack2
          (wpBlockTerm_of_bufReaches_arm64 hSys _ _ hSub2 ?_ ?_)
        · rintro _ _ _ _ ⟨R', hOut2, hM2, hSortR⟩
          injection hOut2 with hB hVs hRs; subst hB; subst hVs; subst hRs; subst hM2
          rw [interpBufMem_singleton_init]
          have hRLen : R'.length = xs.length - mid := hSortR.length_eq.trans hR0Len
          -- blk 10 → blk 11 → blk 12 → blk 52 (midPtr ≠ ptr!)
          prog_enter; prog_steps_block
          prog_branch_false by
            simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
          prog_enter; prog_steps_block
          have hMidNe : midPtr ≠ ptr := by
            intro hE
            have hS := congrArg (fun v => (v - ptr).toNat) hE
            rw [bv64_sub_base_stride_mul ptr (stride := 4) (i := mid) (by omega),
              BitVec.sub_self] at hS
            simp at hS; omega
          prog_branch_false by simp [hMidNe]
          prog_enter; prog_term
          -- Recombine L ++ R' and split `ptsToUninit (ab 0) 128` into `4 * len` + tail
          have hLR_len : L.length + R'.length = xs.length := by omega
          have hMergeLR : (ptsTo ptr .full (u32ListBytes L) ∗
              ptsTo midPtr .full (u32ListBytes R')) =
              ptsTo ptr .full (u32ListBytes (L ++ R')) := by
            have hSp := u32Array_split_at ptr .full (L ++ R') L.length (by simp) (by simp; omega)
            simp only [List.take_left, List.drop_left] at hSp
            rw [hLLen] at hSp
            exact hSp.symm
          have hSplitAb : ptsToUninit (ab 0) 128 =
              (ptsToUninit (ab 0) (4 * xs.length) ∗
               ptsToUninit (ab 0 + BitVec.ofNat 64 (4 * xs.length)) (128 - 4 * xs.length)) := by
            have hs := AtomSep.ptsToUninit_split (ab 0) (4 * xs.length) (128 - 4 * xs.length) (by omega)
            rwa [show 4 * xs.length + (128 - 4 * xs.length) = 128 by omega] at hs
          have hBim := bimerge_bufReaches
            (symAddr := arm64V4Arch.symAddr ext) (ab := ab) (tls := arm64V4Arch.tlsBase cfg)
            ptr L R' hSortL.2 hSortR.2 (by omega) (by omega) (by omega)
            (by simp [Arm64.USER_VA_LIMIT] at hVaPtr; omega)
          have hMidRLen : mid + R'.length = xs.length := by omega
          simp only [hLLen, hMidRLen] at hBim
          have hPack3 : (ptsTo midPtr .full (u32ListBytes R') ∗
              ptsTo ptr .full (u32ListBytes L) ∗ ptsToUninit (ab 0) 128 ∗ R) ⊢
              (interpBufMem (inferInstance : AtomSep.IPM.IpmLogic SepProp)
                [BufCell.init ptr .full (u32ListBytes (L ++ R')),
                 BufCell.uninit (ab 0) (4 * xs.length)] ∗
                (ptsToUninit (ab 0 + BitVec.ofNat 64 (4 * xs.length)) (128 - 4 * xs.length) ∗ R)) := by
            rw [interpBufMem_pair_init_uninit, hSplitAb, ← hMergeLR]; sep_perm
          refine AtomSep.Entails.trans hPack3
            (wpBlockTerm_of_bufReaches_arm64 hSys _ _ hBim ?_ ?_)
          · rintro _ _ _ _ ⟨hOut3, hM3⟩
            injection hOut3 with hB hVs hRs; subst hB; subst hVs; subst hRs; subst hM3
            let ys := (Driftsort.mergeTagged BitVec.toNat L R').map Prod.snd
            have hYsLen : ys.length = xs.length := by
              simp [ys, Driftsort.mergeTagged_length, hLR_len]
            have hYsSort : UnstableSortedByKey BitVec.toNat xs ys := by
              refine ⟨?_, Driftsort.mergeTagged_snd_sorted hSortL.2 hSortR.2⟩
              have hP1 : ys.Perm (L ++ R') := Driftsort.mergeTagged_snd_perm L R'
              have hP2 : (L ++ R').Perm (L0 ++ R0) := List.Perm.append hSortL.1 hSortR.1
              rw [List.take_append_drop] at hP2
              exact hP1.trans hP2
            have hCellsToPts :
                interpBufMem (inferInstance : AtomSep.IPM.IpmLogic SepProp)
                  (BufCell.init ptr .full (u32ListBytes (L ++ R')) ::
                    u32CellList (ab 0) 0 ys) ⊢
                (ptsTo ptr .full (u32ListBytes (L ++ R')) ∗
                 ptsTo (ab 0) .full (u32ListBytes ys)) := by
              change (ptsTo ptr .full (u32ListBytes (L ++ R')) ∗
                interpBufMem (inferInstance : AtomSep.IPM.IpmLogic SepProp) (u32CellList (ab 0) 0 ys)) ⊢ _
              have hc := interpBufMem_u32CellList (ab 0) 0 ys (by omega)
              simp only [Nat.mul_zero, BitVec.add_zero] at hc
              exact AtomSep.sepConj_mono (AtomSep.Entails.refl _) hc
            refine AtomSep.Entails.trans
              (AtomSep.sepConj_mono hCellsToPts (AtomSep.Entails.refl _)) ?_
            -- blk 58: call memcpy(ptr, ab 0, 4 * len) → blk 59 → ret []
            prog_enter; prog_steps_block
            refine wpProgOps_call_depth_ext (A := arm64V4Arch) hMemcpyNone
              (hMemcpy (u32ListBytes (L ++ R')) (u32ListBytes ys))
              (F := ptsToUninit (ab 0 + BitVec.ofNat 64 (4 * xs.length)) (128 - 4 * xs.length) ∗ R)
              ?_ fun rets => ?_
            · simp only [envGetList, List.map_cons, List.map_nil, envGet,
                V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec,
                ipnsortMemcpySpec, CallSpec.fn3_void, CallSpec.a64,
                u32ListBytes_length, List.length_append, hLR_len, hYsLen]
              have hN : 4 * xs.length = (BitVec.ofNat 64 (4 * xs.length)).toNat := by
                simp only [BitVec.toNat_ofNat]; omega
              have hVa1 : ptr.toNat + (BitVec.ofNat 64 (4 * xs.length)).toNat ≤ 2 ^ 64 := by
                simp [Arm64.USER_VA_LIMIT] at hVaPtr ⊢; omega
              have hVa2 : (ab 0).toNat + (BitVec.ofNat 64 (4 * xs.length)).toNat ≤ 2 ^ 64 := by
                simp [Arm64.USER_VA_LIMIT] at hVaAb ⊢; omega
              change ((ptsTo ptr .full (u32ListBytes (L ++ R')) ∗ ptsTo (ab 0) .full (u32ListBytes ys)) ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 (4 * xs.length)) (128 - 4 * xs.length) ∗ R) ⊢
                ((⌜_⌝ ∗ ptsTo ptr .full (u32ListBytes (L ++ R')) ∗ ptsTo (ab 0) .full (u32ListBytes ys)) ∗
                ptsToUninit (ab 0 + BitVec.ofNat 64 (4 * xs.length)) (128 - 4 * xs.length) ∗ R)
              exact AtomSep.sepConj_mono
                (AtomSep.pure_sepConj_intro_left ⟨hN, hN, hVa1, hVa2⟩ (AtomSep.Entails.refl _))
                (AtomSep.Entails.refl _)
            · cases rets with
              | cons _ _ =>
                simp only [envGetList, List.map_cons, List.map_nil, envGet,
                  V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, Bridges.matchGprList]
                exact AtomSep.pure_sepConj_elim_left False.elim
              | nil =>
                simp only [envGetList, List.map_cons, List.map_nil, envGet,
                  V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, Bridges.matchGprList,
                  ipnsortMemcpySpec, CallSpec.fn3_void, CallSpec.a64, List.reverse_nil, List.nil_append]
                change ((ptsTo ptr .full (u32ListBytes ys) ∗ ptsTo (ab 0) .full (u32ListBytes ys)) ∗
                  ptsToUninit (ab 0 + BitVec.ofNat 64 (4 * xs.length)) (128 - 4 * xs.length) ∗ R) ⊢ _
                prog_steps_block
                have hu := AtomSep.ptsTo_uninit_of_full (ab 0) (u32ListBytes ys)
                rw [u32ListBytes_length, hYsLen] at hu
                have hReclaim : ((ptsTo ptr .full (u32ListBytes ys) ∗ ptsTo (ab 0) .full (u32ListBytes ys)) ∗
                    ptsToUninit (ab 0 + BitVec.ofNat 64 (4 * xs.length)) (128 - 4 * xs.length) ∗ R) ⊢
                    |==> (ptsTo ptr .full (u32ListBytes ys) ∗ ptsToUninit (ab 0) 128 ∗ R) := by
                  have hMove : ((ptsTo ptr .full (u32ListBytes ys) ∗ ptsTo (ab 0) .full (u32ListBytes ys)) ∗
                      ptsToUninit (ab 0 + BitVec.ofNat 64 (4 * xs.length)) (128 - 4 * xs.length) ∗ R) ⊢
                      (ptsTo (ab 0) .full (u32ListBytes ys) ∗
                       ptsTo ptr .full (u32ListBytes ys) ∗
                       ptsToUninit (ab 0 + BitVec.ofNat 64 (4 * xs.length)) (128 - 4 * xs.length) ∗ R) := by
                    sep_perm
                  have hStep1 := AtomSep.Entails.trans hMove
                    (AtomSep.sepConj_mono hu (AtomSep.Entails.refl
                      (ptsTo ptr .full (u32ListBytes ys) ∗
                       ptsToUninit (ab 0 + BitVec.ofNat 64 (4 * xs.length)) (128 - 4 * xs.length) ∗ R)))
                  have hStep2 := AtomSep.Entails.trans hStep1 (AtomSep.bupd_frame_r _ _)
                  refine AtomSep.Entails.trans hStep2 (AtomSep.bupd_mono ?_)
                  rw [hSplitAb]; sep_perm
                exact AtomSep.Entails.trans
                  (AtomSep.Entails.trans hReclaim (AtomSep.bupd_mono (hPost ys hYsSort)))
                  (AtomSep.IPM.ElimBupd.elim_bupd (Q := post []))
          · intro _ _ _ ⟨hOut, _⟩; cases hOut
        · intro _ _ _ ⟨_, hOut, _⟩; cases hOut
      · intro _ _ _ ⟨_, hOut, _⟩; cases hOut

end VerifiedLibraries.RustStd.Sort
