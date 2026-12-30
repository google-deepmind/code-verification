/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortScalarAtoms
public import VerifiedLibraries.RustStd.Generated.Sort.DriftQuicksortU32Decomp
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers

/-!
# Small-Slice Path (`len ≤ 32`) for Rust 1.98.1 `stable::quicksort<u32 / char>`

Proves `driftQuicksortU32_small_wp` for blocks `1..4` and `47..76` of `driftQuicksortU32_l2`:
- `len < 2`: returns immediately (`BLK 1 → BLK 76`).
- `2 ≤ len ≤ 32`: sorts prefix of each half (`sort8_stable` via `Op.call 2 15` for `len ≥ 16`,
  inlined `sort4NetIdx` in `BLK 48` for `8 ≤ len ≤ 15`, or 1-element copy in `BLK 49` for
  `len ≤ 7`), finishes each half via insertion sort (`BLK 50..59`, `BLK 60..69`), and merges both
  halves bidirectionally back into `ptr` (`BLK 70..75 → BLK 76`).
All call-free blocks (`48..75`) run in pure Tier-1 `BufReaches` with `Mem2RegPlan.empty`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.DriftQuicksortU32Decomp

/-! ## 1. Reusable `BufReaches` & `u32` Scratch-Materialization Helpers -/

/-- Sequence two `BufReaches` derivations via `.jump` continuation. -/
public theorem dq32_bufReaches_bind {pfn : PromotedFn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop₁ Stop₂ : StepOutcome → BufMem → Prop}
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (h1 : BufReaches pfn symAddr ab tls Stop₁ b vs rs m)
    (hRet : ∀ vals nrs m₁, Stop₁ (.ret vals nrs) m₁ → Stop₂ (.ret vals nrs) m₁)
    (hJump : ∀ nb nvs nrs m₁, Stop₁ (.jump nb nvs nrs) m₁ →
      BufReaches pfn symAddr ab tls Stop₂ nb nvs nrs m₁) :
    BufReaches pfn symAddr ab tls Stop₂ b vs rs m := by
  induction h1 with
  | done b' vs' rs' m' hStop => exact hJump b' vs' rs' m' hStop
  | stepMid b' vs' rs' m' Mid hStep hR _ ih =>
    exact .stepMid b' vs' rs' m' Mid hStep (fun vals nrs m₁ hM => hRet vals nrs m₁ (hR vals nrs m₁ hM)) ih

private theorem bufReaches_of_blocks_eq {pfn1 pfn2 : PromotedFn} (hEq : pfn1.blocks = pfn2.blocks)
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (h : BufReaches pfn1 symAddr ab tls Stop b vs rs m) :
    BufReaches pfn2 symAddr ab tls Stop b vs rs m := by
  induction h with
  | done b' vs' rs' m' hStop => exact .done b' vs' rs' m' hStop
  | stepMid b' vs' rs' m' Mid hStep hR _ ih =>
    have hStepEq : evalPromotedBlockStep pfn1 symAddr ab tls b' vs' rs' =
        evalPromotedBlockStep pfn2 symAddr ab tls b' vs' rs' := by
      simp only [evalPromotedBlockStep, hEq]
    exact .stepMid b' vs' rs' m' Mid (hStepEq ▸ hStep) hR ih

private theorem wpBlockTerm_of_blocks_eq {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn1 fn2 : V4Fn} (hEq : fn1.blocks = fn2.blocks)
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → Prop_}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {b : BlockId} {vs : List Val} :
    A.logic.Entails
      (wpBlockTerm A lm envCtx cfg fn1 ab post tailPost onExit b vs)
      (wpBlockTerm A lm envCtx cfg fn2 ab post tailPost onExit b vs) := by
  refine wpBlockTerm_ind A lm envCtx cfg fn1 ab post tailPost onExit
    (wpBlockTerm A lm envCtx cfg fn2 ab post tailPost onExit) (fun b' vs' => ?_) b vs
  have hStepEq :
      wpBlockStep A lm envCtx cfg fn1 ab post tailPost onExit
        (wpBlockTerm A lm envCtx cfg fn2 ab post tailPost onExit) b' vs' =
      wpBlockStep A lm envCtx cfg fn2 ab post tailPost onExit
        (wpBlockTerm A lm envCtx cfg fn2 ab post tailPost onExit) b' vs' := by
    simp only [wpBlockStep, hEq]
  rw [hStepEq]
  exact wpBlockTerm_unfold A lm envCtx cfg fn2 ab post tailPost onExit b' vs'

/-- Lift a call-free `BufReaches` proof on `Mem2RegPlan.empty` directly into depth-indexed
    `wpBlockTerm (progArchN ...)` with an arbitrary SL frame `F`. -/
public theorem dq32_wpBlockTerm_of_bufReaches_empty {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop} {d : Nat}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {Stop : StepOutcome → BufMem → Prop} {F : SepProp} {b : BlockId} {vs : List Val}
    {m : BufMem}
    (hReach : BufReaches (promoteFn fn Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase Stop b vs [] m)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
          ext cfg fn ab post tailPost onExit nb nvs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ post vals)
    [hElimPost : ∀ vs', AtomSep.IPM.ElimBupd (post vs')]
    [hElimTail : ∀ vs', AtomSep.IPM.ElimBupd (tailPost vs')] :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
        ext cfg fn ab post tailPost onExit b vs := by
  let fn0 : V4Fn := { fn with allocas := [] }
  have hBlocks : (promoteFn fn Mem2RegPlan.empty).blocks =
      (promoteFn fn0 Mem2RegPlan.empty).blocks := rfl
  have hReach0 := bufReaches_of_blocks_eq hBlocks hReach
  have hSys : ∀ (R : SepProp) (nr : BitVec 64) (args : List Val) (k : Val → SepProp),
      (R ∗ (progArchN arm64V4Arch .erased P ext cfg onExit d).wpSyscall .erased cfg onExit nr args k) ⊢
      (progArchN arm64V4Arch .erased P ext cfg onExit d).wpSyscall .erased cfg onExit nr args
        (fun r => R ∗ k r) :=
    HasSyscallFrame.frame_l (A := arm64V4Arch) (lm := .erased) cfg onExit
  letI : BufRawSound BufRawSem.empty
      (progArchN arm64V4Arch .erased P ext cfg onExit d) cfg :=
    instBufRawSoundEmpty _ _
  have hProm : (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      wpPromotedBlock (progArchN arm64V4Arch .erased P ext cfg onExit d)
        ext cfg ab onExit fn0 Mem2RegPlan.empty post tailPost b vs [] := by
    refine wpPromotedBlock_of_bufReaches (A := progArchN arm64V4Arch .erased P ext cfg onExit d)
      ext cfg ab onExit hSys fn0 Mem2RegPlan.empty (checkMem2Reg_empty fn0) post tailPost Stop F
      hReach0 ?_ ?_
    · intro nb nvs nrs m' hStop
      unfold wpPromotedBlock
      refine sepImp_intro (pure_sepConj_elim_right fun _ => ?_)
      refine sepImp_intro ?_
      change (interpBufMem arm64V4Arch.logic m' ∗ F) ∗ emp ⊢ _
      rw [sepConj_emp]
      refine sepImp_intro ?_
      change (interpBufMem arm64V4Arch.logic m' ∗ F) ∗ emp ⊢ _
      rw [sepConj_emp]
      refine Entails.trans (hJump nb nvs nrs m' hStop) ?_
      refine Entails.trans (wpBlockTerm_of_blocks_eq
        (A := progArchN arm64V4Arch .erased P ext cfg onExit d) (fn1 := fn) (fn2 := fn0) rfl) ?_
      exact wpBlockTerm_mono_sep
        (fun vs' => by change post vs' ⊢ |==> (emp ∗ post vs'); rw [emp_sepConj]; exact bupd_intro _)
        (fun vs' => by change tailPost vs' ⊢ |==> (emp ∗ tailPost vs'); rw [emp_sepConj]; exact bupd_intro _)
    · intro vals nrs m' hStop
      refine Entails.trans (hRet vals nrs m' hStop) ?_
      change post vals ⊢ |==> (emp ∗ post vals)
      rw [emp_sepConj]; exact bupd_intro _
  refine Entails.trans hProm ?_
  have h1 : (wpPromotedBlock (progArchN arm64V4Arch .erased P ext cfg onExit d)
      ext cfg ab onExit fn0 Mem2RegPlan.empty post tailPost b vs []) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
        ext cfg fn0 ab
        (fun rets => |==> (emp ∗ post rets))
        (fun rets => |==> (emp ∗ tailPost rets))
        onExit b vs := by
    unfold wpPromotedBlock
    change (⌜RegEnvWf [] [] ∧ AbsEnvMatches ab (entryAbsAt Mem2RegPlan.empty b).reverse vs.reverse⌝ -∗
      emp -∗ emp -∗ wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
        ext cfg fn0 ab (fun rets => |==> (emp ∗ post rets)) (fun rets => |==> (emp ∗ tailPost rets))
        onExit b vs) ⊢ _
    have hPure : (emp : SepProp) ⊢
        ⌜RegEnvWf ([] : List PromotedField) [] ∧
          AbsEnvMatches ab (entryAbsAt Mem2RegPlan.empty b).reverse vs.reverse⌝ :=
      pure_intro ⟨regEnvWf_init Mem2RegPlan.empty, absEnvMatches_nil ab vs.reverse⟩
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _ hPure) ?_
    refine Entails.trans (sepImp_elim Entails.rfl) ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepImp_elim Entails.rfl) ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    exact sepImp_elim Entails.rfl
  refine Entails.trans h1 ?_
  refine Entails.trans (wpBlockTerm_mono_sep
    (fun vs' => by change (|==> (emp ∗ post vs')) ⊢ post vs'; rw [emp_sepConj]; exact (hElimPost vs').elim_bupd)
    (fun vs' => by change (|==> (emp ∗ tailPost vs')) ⊢ tailPost vs'; rw [emp_sepConj]; exact (hElimTail vs').elim_bupd)) ?_
  exact wpBlockTerm_of_blocks_eq
    (A := progArchN arm64V4Arch .erased P ext cfg onExit d) (fn1 := fn0) (fn2 := fn) rfl

/-- Decode `4 * n` raw bytes into `n` little-endian `u32` elements. -/
public theorem exists_u32List_of_bytes :
    ∀ (n : Nat) (bs : List (BitVec 8)), bs.length = 4 * n →
      ∃ xs : List (BitVec 32), xs.length = n ∧ u32ListBytes xs = bs
  | 0, bs, h => by
    cases bs with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons _ _ => simp at h
  | n + 1, bs, h => by
    match bs with
    | b0 :: b1 :: b2 :: b3 :: rest =>
      have hRestLen : rest.length = 4 * n := by simp at h; omega
      obtain ⟨xs, hLen, hBytes⟩ := exists_u32List_of_bytes n rest hRestLen
      let w : BitVec 32 := BitVec.ofNat 32
        (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))
      have hb0 : b0.toNat < 256 := b0.isLt
      have hb1 : b1.toNat < 256 := b1.isLt
      have hb2 : b2.toNat < 256 := b2.isLt
      have hb3 : b3.toNat < 256 := b3.isLt
      have hwNat : w.toNat = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by
        simp only [w, BitVec.toNat_ofNat]; omega
      have hLe : Arm64.leBytes32 w = [b0, b1, b2, b3] := by
        simp only [Arm64.leBytes32, List.cons.injEq, and_true]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (apply BitVec.eq_of_toNat_eq;
           simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hwNat]; omega)
      refine ⟨w :: xs, by simp [hLen], ?_⟩
      simp only [u32ListBytes, hLe, hBytes, List.cons_append, List.nil_append]
    | [] => simp at h
    | [_] => simp at h; omega
    | [_, _] => simp at h; omega
    | [_, _, _] => simp at h; omega

/-- Materialize `ptsToUninit base (4 * n)` into an arbitrary `List (BitVec 32)` of length `n`. -/
public theorem ptsToUninit_elim_u32List {base : BitVec 64} {n : Nat} {F Q : SepProp}
    [AtomSep.IPM.ElimUninit Q]
    (h : ∀ sc : List (BitVec 32), sc.length = n → (ptsTo base .full (u32ListBytes sc) ∗ F) ⊢ Q) :
    (ptsToUninit base (4 * n) ∗ F) ⊢ Q := by
  refine AtomSep.IPM.ElimUninit.elim_uninit base (4 * n) F fun bs hLen => ?_
  obtain ⟨sc, hScLen, hBytes⟩ := exists_u32List_of_bytes n bs hLen
  rw [← hBytes]
  exact h sc hScLen

/-- Extract `base.toNat + 4 * xs.length ≤ USER_VA_LIMIT` from non-empty `u32` slice ownership. -/
public theorem ptsTo_u32List_va_addr_bound (base : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 32)) (hne : 0 < xs.length) :
    ptsTo base dq (u32ListBytes xs) ⊢ ⌜base.toNat + 4 * xs.length ≤ USER_VA_LIMIT⌝ := by
  have hneBs : u32ListBytes xs ≠ [] := by
    intro h0
    have := congrArg List.length h0
    rw [u32ListBytes_length] at this
    simp at this; omega
  refine Entails.trans (ptsTo_va_bound hneBs) (pure_elim fun h => ?_)
  rw [u32ListBytes_length] at h
  exact pure_intro h

/-! ## 2. Bidirectional Merge (`BLK 70..75 → BLK 76`) -/

private abbrev dq32Pfn : PromotedFn := promoteFn driftQuicksortU32_l2 Mem2RegPlan.empty

private theorem bv64_add_zero (x : BitVec 64) : x + 0#64 = x := by bv_omega

private theorem bv64_u32_addr_step_back (base : BitVec 64) {k : Nat} (hk : 1 ≤ k) :
    base + BitVec.ofNat 64 (4 * k) - 4#64 = base + BitVec.ofNat 64 (4 * (k - 1)) := by
  have h1 : BitVec.ofNat 64 (4 * k) = BitVec.ofNat 64 (4 * (k - 1)) + 4#64 := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mul_sub]; omega
  rw [h1]; bv_omega

private theorem bv64_u32_addr_step_fwd (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (4 * k) + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
  have h1 : BitVec.ofNat 64 (4 * (k + 1)) = BitVec.ofNat 64 (4 * k) + 4#64 := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add]
  rw [h1]; bv_omega

private theorem bv64_sub4_sub4_eq (base : BitVec 64) {k : Nat} (hk : 1 ≤ k) :
    base + BitVec.ofNat 64 (4 * k) - 4#64 + 0xfffffffffffffffc#64 =
      base + BitVec.ofNat 64 (4 * (k - 1)) - 4#64 := by
  rw [bv64_u32_addr_step_back base hk]; bv_omega

private theorem bv64_u32_addr_sub4_add4 (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (4 * k) - 4#64 + 4#64 = base + BitVec.ofNat 64 (4 * k) := by
  bv_omega

private theorem bv64_u32_addr_lt_iff {base : BitVec 64} {len i j : Nat}
    (hVa : base.toNat + 4 * len ≤ 2 ^ 48) (hi : i ≤ len) (hj : j ≤ len) :
    (base + BitVec.ofNat 64 (4 * i)).ult (base + BitVec.ofNat 64 (4 * j)) = decide (i < j) := by
  have h1 : (base + BitVec.ofNat 64 (4 * i)).toNat = base.toNat + 4 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 4 * i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have h2 : (base + BitVec.ofNat 64 (4 * j)).toNat = base.toNat + 4 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 4 * j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  cases h : decide (i < j)
  · simp only [decide_eq_false_iff_not] at h
    cases hu : (base + BitVec.ofNat 64 (4 * i)).ult (base + BitVec.ofNat 64 (4 * j))
    · rfl
    · exfalso; have := BitVec.ult_iff_toNat_lt.mp hu; omega
  · simp only [decide_eq_true_eq] at h
    rw [BitVec.ult_iff_toNat_lt]; omega

private theorem bv64_u32_addr_le_iff {base : BitVec 64} {len i j : Nat}
    (hVa : base.toNat + 4 * len ≤ 2 ^ 48) (hi : i ≤ len) (hj : j ≤ len) :
    (base + BitVec.ofNat 64 (4 * i)).ule (base + BitVec.ofNat 64 (4 * j)) = decide (i ≤ j) := by
  have h1 : (base + BitVec.ofNat 64 (4 * i)).toNat = base.toNat + 4 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 4 * i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have h2 : (base + BitVec.ofNat 64 (4 * j)).toNat = base.toNat + 4 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 4 * j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  cases h : decide (i ≤ j)
  · simp only [decide_eq_false_iff_not] at h
    cases hu : (base + BitVec.ofNat 64 (4 * i)).ule (base + BitVec.ofNat 64 (4 * j))
    · rfl
    · exfalso; have := BitVec.ule_iff_toNat_le.mp hu; omega
  · simp only [decide_eq_true_eq] at h
    rw [BitVec.ule_iff_toNat_le]; omega

private theorem bv32_ult_eq_decide (a b : BitVec 32) :
    a.ult b = decide (a.toNat < b.toNat) := by
  cases h : decide (a.toNat < b.toNat)
  · simp only [decide_eq_false_iff_not] at h
    cases hu : a.ult b
    · rfl
    · exfalso; exact h (BitVec.ult_iff_toNat_lt.mp hu)
  · simp only [decide_eq_true_eq] at h
    exact BitVec.ult_iff_toNat_lt.mpr h

private theorem bv32_ule_eq_decide (a b : BitVec 32) :
    a.ule b = decide (a.toNat ≤ b.toNat) := by
  cases h : decide (a.toNat ≤ b.toNat)
  · simp only [decide_eq_false_iff_not] at h
    cases hu : a.ule b
    · rfl
    · exfalso; exact h (BitVec.ule_iff_toNat_le.mp hu)
  · simp only [decide_eq_true_eq] at h
    exact BitVec.ule_iff_toNat_le.mpr h

private theorem bimerge_loop_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {ptr scPtr : BitVec 64} {sc : List (BitVec 32)}
    {len mid : Nat}
    (hLenLo : 2 ≤ len) (hLenHi : len ≤ 32) (hMid : mid = len / 2)
    (hScLen : sc.length = len)
    (hLSort : SortedByKey BitVec.toNat (sc.take mid))
    (hRSort : SortedByKey BitVec.toNat (sc.drop mid)) :
    let L := sc.take mid
    let R := sc.drop mid
    let M := mergeTagged BitVec.toNat L R
    ∀ (rem : Nat) (hRemPos : 1 ≤ rem) (hRemLe : rem ≤ mid) (cur : List (BitVec 32))
      (hCurLen : cur.length = len),
      let t := mid - rem
      let iL := (M.take t).countP (fun p => !p.1)
      let iR := (M.take t).countP (fun p => p.1)
      let jL := (M.take (len - t)).countP (fun p => !p.1)
      let jR := (M.take (len - t)).countP (fun p => p.1)
      (∀ k (hk : k < t), cur[k]'(by omega) = (M[k]'(by rw [mergeTagged_length]; simp [L, R, hScLen]; omega)).2) →
      (∀ k (_hk1 : len - t ≤ k) (hk2 : k < len),
        cur[k]'(by omega) = (M[k]'(by rw [mergeTagged_length]; simp [L, R, hScLen]; omega)).2) →
      BufReaches dq32Pfn symAddr ab tls
        (fun out m' => ∃ cur', ∃ (hCur' : cur'.length = len),
          (∀ k (hk : k < mid), cur'[k]'(by omega) = (M[k]'(by rw [mergeTagged_length]; simp [L, R, hScLen]; omega)).2) ∧
          (∀ k (_hk1 : len - mid ≤ k) (hk2 : k < len),
            cur'[k]'(by omega) = (M[k]'(by rw [mergeTagged_length]; simp [L, R, hScLen]; omega)).2) ∧
          let iL' := (M.take mid).countP (fun p => !p.1)
          let iR' := (M.take mid).countP (fun p => p.1)
          let jL' := (M.take (len - mid)).countP (fun p => !p.1)
          let jR' := (M.take (len - mid)).countP (fun p => p.1)
          out = .jump 72
            [ .int .w64 (scPtr + BitVec.ofNat 64 (4 * (mid + iR'))),
              .int .w64 (scPtr + BitVec.ofNat 64 (4 * (mid + jR')) - 4#64),
              .int .w64 (scPtr + BitVec.ofNat 64 (4 * jL') - 4#64),
              .int .w64 (scPtr + BitVec.ofNat 64 (4 * iL')),
              .int .w64 (ptr + BitVec.ofNat 64 (4 * mid)),
              .int .w64 (BitVec.ofNat 64 len) ] [] ∧
          m' = [.init ptr .full (u32ListBytes cur'), .init scPtr .full (u32ListBytes sc)])
        71
        [ .int .w64 (scPtr + BitVec.ofNat 64 (4 * (mid + iR))),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * (mid + jR)) - 4#64),
          .int .w64 (ptr + BitVec.ofNat 64 (4 * (len - t)) - 4#64),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * jL) - 4#64),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * iL)),
          .int .w64 (ptr + BitVec.ofNat 64 (4 * t)),
          .int .w64 (BitVec.ofNat 64 len),
          .int .w64 (BitVec.ofNat 64 rem) ]
        []
        [.init ptr .full (u32ListBytes cur), .init scPtr .full (u32ListBytes sc)] := by
  intro L R M rem
  induction rem with
  | zero => intro h; omega
  | succ rem' ih =>
    intro _ hRemLe cur hCurLen t iL iR jL jR hPre hSuf
    have hLLen : L.length = mid := by simp only [L, List.length_take, hScLen]; omega
    have hRLen : R.length = len - mid := by simp only [R, List.length_drop, hScLen]
    have hMLen : M.length = len := by rw [mergeTagged_length, hLLen, hRLen]; omega
    have hDrop := mergeTagged_drop_eq (key := BitVec.toNat) L R t (by omega)
    have hTake := mergeTagged_take_eq hLSort hRSort (len - t)
      (by simp only [List.length_take, List.length_drop, hScLen]; omega)
    have hiSum : iL + iR = t := by simpa only [iL, iR, t, M] using hDrop.1
    have hjSum : jL + jR = len - t := by simpa only [jL, jR, M] using hTake.1
    have hjLLe : jL ≤ mid := by have h := hTake.2.1; rw [hLLen] at h; exact h
    have hjRLe : jR ≤ len - mid := by have h := hTake.2.2.1; rw [hRLen] at h; exact h
    have hiLLt : iL < L.length := by omega
    have hiRLt : iR < R.length := by omega
    have hjLPos : 0 < jL := by omega
    have hjRPos : 0 < jR := by omega
    have hFwd := mergeTagged_fwd_step (key := BitVec.toNat) L R t hiLLt hiRLt
    have hBwd := mergeTagged_bwd_step hLSort hRSort (len - t)
      (by simp only [List.length_take, List.length_drop, hScLen]; omega) hjLPos hjRPos
    have hScBound : 4 * sc.length ≤ 2 ^ 64 := by omega
    have hCurBound : 4 * cur.length ≤ 2 ^ 64 := by omega
    have hGetR_i : sc[mid + iR]'(by omega) = R[iR]'hiRLt := by simp only [R, List.getElem_drop]
    have hGetL_i : sc[iL]'(by omega) = L[iL]'hiLLt := by simp only [L, List.getElem_take]
    have hGetR_j : sc[mid + (jR - 1)]'(by omega) = R[jR - 1]'(by omega) := by simp only [R, List.getElem_drop]
    have hGetL_j : sc[jL - 1]'(by omega) = L[jL - 1]'(by omega) := by simp only [L, List.getElem_take]
    buf_enter
    buf_load 1
    · exact bufCell_read_u32List_addr scPtr _ .full sc (i := mid + iR) rfl (by omega) hScBound
    buf_load 1
    · exact bufCell_read_u32List_addr scPtr _ .full sc (i := iL) rfl (by omega) hScBound
    buf_load 1
    · exact bufCell_read_u32List_addr scPtr _ .full sc (i := mid + (jR - 1))
        (by rw [bv64_u32_addr_step_back scPtr (by omega)]; congr 2; omega) (by omega) hScBound
    buf_load 1
    · exact bufCell_read_u32List_addr scPtr _ .full sc (i := jL - 1)
        (bv64_u32_addr_step_back scPtr hjLPos) (by omega) hScBound
    buf_pure 10
    buf_store 0
    · exact bufCell_write_u32List_addr ptr _ cur (i := t) _ rfl (by omega) hCurBound
    buf_pure 31
    buf_store 0
    · exact bufCell_write_u32List_addr ptr _ _ (i := len - t - 1) _
        (by rw [bv64_u32_addr_step_back ptr (by omega)])
        (by simp only [List.length_set]; omega) (by simp only [List.length_set]; omega)
    buf_pure 1
    let fwdV : BitVec 32 :=
      if (sc[mid + iR]'(by omega)).ult (sc[iL]'(by omega)) = true
      then sc[mid + iR]'(by omega) else sc[iL]'(by omega)
    let bwdV : BitVec 32 :=
      if (sc[jL - 1]'(by omega)).ult (sc[mid + (jR - 1)]'(by omega)) = true
      then sc[mid + (jR - 1)]'(by omega) else sc[jL - 1]'(by omega)
    let cur' : List (BitVec 32) := (cur.set t fwdV).set (len - t - 1) bwdV
    have hFwdV : fwdV = (M[t]'(by omega)).2 := by
      have h1 := congrArg Prod.snd hFwd.1
      dsimp only [fwdV]
      rw [hGetR_i, hGetL_i, h1, bv32_ult_eq_decide]
      split <;> split <;> try rfl
      · next hlt1 hlt2 => exfalso; simp only [decide_eq_true_eq] at hlt1; exact hlt2 hlt1
      · next hlt1 hlt2 => exfalso; simp only [decide_eq_true_eq] at hlt1; exact hlt1 hlt2
    have hBwdV : bwdV = (M[len - t - 1]'(by omega)).2 := by
      have h1 := congrArg Prod.snd hBwd.1
      dsimp only [bwdV]
      rw [hGetR_j, hGetL_j, h1, bv32_ult_eq_decide]
      split <;> split <;> try rfl
      · next hlt1 hlt2 =>
        exfalso; simp only [decide_eq_true_eq] at hlt1
        dsimp only [L, R, M, jL, jR] at hlt1; omega
      · next hlt1 hlt2 =>
        simp only [decide_eq_true_eq] at hlt1
        dsimp only [L, R, M, jL, jR] at hlt1 ⊢
        exact BitVec.eq_of_toNat_eq (by omega)
    have hCur'Len : cur'.length = len := by simp only [cur', List.length_set, hCurLen]
    have hPre' : ∀ k (hk : k < t + 1), cur'[k]'(by omega) = (M[k]'(by omega)).2 := by
      intro k hk
      dsimp only [cur']
      rw [List.getElem_set_ne (by omega)]
      by_cases hkt : k = t
      · subst hkt; rw [List.getElem_set_self, hFwdV]
      · rw [List.getElem_set_ne (by omega)]; exact hPre k (by omega)
    have hSuf' : ∀ k (hk1 : len - (t + 1) ≤ k) (hk2 : k < len),
        cur'[k]'(by omega) = (M[k]'(by omega)).2 := by
      intro k hk1 hk2
      dsimp only [cur']
      by_cases hke : k = len - t - 1
      · subst hke; rw [List.getElem_set_self, hBwdV]
      · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        exact hSuf k (by omega) hk2
    have hRStep :
        (scPtr + BitVec.ofNat 64 (4 * (mid + iR))) +
          ((if (sc[iL]'(by omega)).ule (sc[mid + iR]'(by omega)) = true then 0#32 else 1#32).zeroExtend 64 <<< 2) =
        scPtr + BitVec.ofNat 64 (4 * (mid + (M.take (t + 1)).countP (fun p => p.1))) := by
      rw [hFwd.2.2, hGetR_i, hGetL_i, bv32_ule_eq_decide]
      split <;> split
      · next hle hlt =>
        exfalso; simp only [decide_eq_true_eq] at hle
        dsimp only [L, R, M, iL, iR, t] at hle hlt; omega
      · have : (0#32 : BitVec 32).zeroExtend 64 <<< 2 = 0#64 := by decide
        rw [this, Nat.add_zero, bv64_add_zero]
      · have : (1#32 : BitVec 32).zeroExtend 64 <<< 2 = 4#64 := by decide
        rw [this, bv64_u32_addr_step_fwd]; congr 2
      · next hle hlt =>
        exfalso; simp only [decide_eq_true_eq] at hle
        dsimp only [L, R, M, iL, iR, t] at hle hlt; omega
    have hLStep :
        (scPtr + BitVec.ofNat 64 (4 * iL)) +
          ((if (sc[mid + iR]'(by omega)).ult (sc[iL]'(by omega)) = true then 0#32 else 1#32).zeroExtend 64 <<< 2) =
        scPtr + BitVec.ofNat 64 (4 * (M.take (t + 1)).countP (fun p => !p.1)) := by
      rw [hFwd.2.1, hGetR_i, hGetL_i, bv32_ult_eq_decide]
      split <;> split
      · have : (0#32 : BitVec 32).zeroExtend 64 <<< 2 = 0#64 := by decide
        rw [this, Nat.add_zero, bv64_add_zero]
      · next h1 h2 => exfalso; simp only [decide_eq_true_eq] at h1; exact h2 h1
      · next h1 h2 => exfalso; simp only [decide_eq_true_eq] at h1; exact h1 h2
      · have : (1#32 : BitVec 32).zeroExtend 64 <<< 2 = 4#64 := by decide
        rw [this, bv64_u32_addr_step_fwd]
    have hJRStep :
        (scPtr + BitVec.ofNat 64 (4 * (mid + jR)) - 4#64) +
          ((if (sc[mid + (jR - 1)]'(by omega)).ult (sc[jL - 1]'(by omega)) = true then 0#64 else 0xffffffffffffffff#64) <<< 2) =
        scPtr + BitVec.ofNat 64 (4 * (mid + (M.take (len - t - 1)).countP (fun p => p.1))) - 4#64 := by
      rw [hBwd.2.2, hGetR_j, hGetL_j, bv32_ult_eq_decide]
      split <;> split
      · have : (0#64 : BitVec 64) <<< 2 = 0#64 := by decide
        rw [this, Nat.sub_zero, bv64_add_zero]
      · next h1 h2 => exfalso; simp only [decide_eq_true_eq] at h1; exact h2 h1
      · next h1 h2 => exfalso; simp only [decide_eq_true_eq] at h1; exact h1 h2
      · have h4 : (0xffffffffffffffff#64 : BitVec 64) <<< 2 = 0xfffffffffffffffc#64 := by decide
        rw [h4, bv64_sub4_sub4_eq scPtr (by omega)]
        have hidx : mid + jR - 1 = mid + (jR - 1) := by omega
        rw [hidx]
    have hJLStep :
        (scPtr + BitVec.ofNat 64 (4 * jL) - 4#64) +
          ((if (sc[jL - 1]'(by omega)).ule (sc[mid + (jR - 1)]'(by omega)) = true then 0#64 else 0xffffffffffffffff#64) <<< 2) =
        scPtr + BitVec.ofNat 64 (4 * (M.take (len - t - 1)).countP (fun p => !p.1)) - 4#64 := by
      rw [hBwd.2.1, hGetR_j, hGetL_j, bv32_ule_eq_decide]
      split <;> split
      · next h1 h2 =>
        exfalso; simp only [decide_eq_true_eq] at h1
        dsimp only [L, R, M, jL, jR] at h1; omega
      · have : (0#64 : BitVec 64) <<< 2 = 0#64 := by decide
        rw [this, Nat.sub_zero, bv64_add_zero]
      · have h4 : (0xffffffffffffffff#64 : BitVec 64) <<< 2 = 0xfffffffffffffffc#64 := by decide
        rw [h4, bv64_sub4_sub4_eq scPtr hjLPos]
      · next h1 h2 =>
        exfalso; simp only [decide_eq_true_eq] at h1
        dsimp only [L, R, M, jL, jR] at h1; omega
    have hPtrFwd : ptr + BitVec.ofNat 64 (4 * t) + 4#64 = ptr + BitVec.ofNat 64 (4 * (t + 1)) :=
      bv64_u32_addr_step_fwd ptr t
    have hPtrBwd :
        ptr + BitVec.ofNat 64 (4 * (len - t)) - 4#64 + 0xfffffffffffffffc#64 =
        ptr + BitVec.ofNat 64 (4 * (len - (t + 1))) - 4#64 := by
      rw [bv64_sub4_sub4_eq ptr (by omega)]
      have hidx : len - t - 1 = len - (t + 1) := by omega
      rw [hidx]
    have hRemSub : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    buf_branch
    · next hC =>
      have hRemPos' : 1 ≤ rem' := by
        cases hEq0 : rem' with
        | zero =>
          rw [hEq0] at hC
          exact absurd hC (by decide)
        | succ _ => omega
      have hnext := ih hRemPos' (by omega) cur' hCur'Len
        (fun k hk => hPre' k (by omega))
        (fun k hk1 hk2 => hSuf' k (by omega) hk2)
      have htNext : mid - rem' = t + 1 := by omega
      simp only [htNext] at hnext
      rw [hRStep, hLStep, hJRStep, hJLStep, hPtrFwd, hPtrBwd, hRemSub]
      exact hnext
    · next hC =>
      have hRem0 : rem' = 0 := by
        cases hEq : rem' with
        | zero => rfl
        | succ k =>
          exfalso
          have hNeBv : (BitVec.ofNat 64 (k + 1 + 1) != 1#64) = true := by
            rw [bne_iff_ne]; intro heq
            have := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat] at this; omega
          rw [hEq, hNeBv] at hC
          exact hC rfl
      apply BufReaches.done
      have ht1 : t + 1 = mid := by omega
      have hlt1 : len - t - 1 = len - mid := by omega
      refine ⟨cur', hCur'Len, ?_, ?_, ?_, rfl⟩
      · intro k hk; exact hPre' k (by omega)
      · intro k hk1 hk2; exact hSuf' k (by omega) hk2
      · simp only [ht1, hlt1] at hRStep hLStep hJRStep hJLStep hPtrFwd
        rw [hRStep, hLStep, hJRStep, hJLStep, hPtrFwd]

private theorem bimerge_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {ptr scPtr : BitVec 64} {xs sc : List (BitVec 32)}
    {len mid : Nat}
    (hLenLo : 2 ≤ len) (hLenHi : len ≤ 32) (hMid : mid = len / 2)
    (hXsLen : xs.length = len) (hScLen : sc.length = len)
    (hScVa : scPtr.toNat + 4 * len ≤ 2 ^ 48)
    (hLSort : SortedByKey BitVec.toNat (sc.take mid))
    (hRSort : SortedByKey BitVec.toNat (sc.drop mid)) :
    let ys := (mergeTagged BitVec.toNat (sc.take mid) (sc.drop mid)).map Prod.snd
    BufReaches dq32Pfn symAddr ab tls
      (fun out m' =>
        out = .ret [] [] ∧
        m' = [.init ptr .full (u32ListBytes ys), .init scPtr .full (u32ListBytes sc)])
      70
      [ .int .w64 (scPtr + BitVec.ofNat 64 (4 * mid)),
        .int .w64 scPtr,
        .int .w64 ptr,
        .int .w64 (BitVec.ofNat 64 len),
        .int .w64 (BitVec.ofNat 64 mid) ]
      []
      [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes sc)] := by
  intro ys
  let L := sc.take mid
  let R := sc.drop mid
  let M := mergeTagged BitVec.toNat L R
  have hLLen : L.length = mid := by simp only [L, List.length_take, hScLen]; omega
  have hRLen : R.length = len - mid := by simp only [R, List.length_drop, hScLen]
  have hMLen : M.length = len := by rw [mergeTagged_length, hLLen, hRLen]; omega
  have hShl2 : BitVec.ofNat 64 len <<< 2 = BitVec.ofNat 64 (4 * len) :=
    bv64_ofNat_shl2 (by omega)
  have hTake0 : M.take 0 = [] := rfl
  have hTakeLen : M.take len = M := List.take_of_length_le (by omega)
  have hCntF : M.countP (fun p => !p.1) = mid := by rw [mergeTagged_countP_false, hLLen]
  have hCntT : M.countP (fun p => p.1) = len - mid := by rw [mergeTagged_countP_true, hRLen]
  have hMidAdd : mid + (len - mid) = len := by omega
  -- Step BLK 70 → BLK 71
  buf_enter
  buf_pure 8
  buf_br
  have hLoop := bimerge_loop_buf (symAddr := symAddr) (ab := ab) (tls := tls)
    (ptr := ptr) (scPtr := scPtr) hLenLo hLenHi hMid hScLen hLSort hRSort
    mid (by omega) (by omega) xs hXsLen
    (fun k hk => by omega) (fun k hk1 hk2 => by omega)
  have hInit1 : scPtr + BitVec.ofNat 64 (4 * (mid + (M.take (mid - mid)).countP (fun p => p.1))) =
      scPtr + BitVec.ofNat 64 (4 * mid) := by
    rw [Nat.sub_self, hTake0, List.countP_nil, Nat.add_zero]
  have hInit2 : scPtr + BitVec.ofNat 64 (4 * (mid + (M.take (len - (mid - mid))).countP (fun p => p.1))) - 4#64 =
      scPtr + (BitVec.ofNat 64 len <<< 2 - 4#64) := by
    rw [Nat.sub_self, Nat.sub_zero, hTakeLen, hCntT, hMidAdd, hShl2]; bv_omega
  have hInit3 : ptr + BitVec.ofNat 64 (4 * (len - (mid - mid))) - 4#64 =
      ptr + (BitVec.ofNat 64 len <<< 2 - 4#64) := by
    rw [Nat.sub_self, Nat.sub_zero, hShl2]; bv_omega
  have hInit4 : scPtr + BitVec.ofNat 64 (4 * (M.take (len - (mid - mid))).countP (fun p => !p.1)) - 4#64 =
      scPtr + BitVec.ofNat 64 (4 * mid) - 4#64 := by
    rw [Nat.sub_self, Nat.sub_zero, hTakeLen, hCntF]
  have hInit5 : scPtr + BitVec.ofNat 64 (4 * (M.take (mid - mid)).countP (fun p => !p.1)) = scPtr := by
    rw [Nat.sub_self, hTake0, List.countP_nil, Nat.mul_zero]; exact bv64_add_zero scPtr
  have hInit6 : ptr + BitVec.ofNat 64 (4 * (mid - mid)) = ptr := by
    rw [Nat.sub_self, Nat.mul_zero]; exact bv64_add_zero ptr
  have hArgs :
      ([ .int .w64 (scPtr + BitVec.ofNat 64 (4 * (mid + (M.take (mid - mid)).countP (fun p => p.1)))),
         .int .w64 (scPtr + BitVec.ofNat 64 (4 * (mid + (M.take (len - (mid - mid))).countP (fun p => p.1))) - 4#64),
         .int .w64 (ptr + BitVec.ofNat 64 (4 * (len - (mid - mid))) - 4#64),
         .int .w64 (scPtr + BitVec.ofNat 64 (4 * (M.take (len - (mid - mid))).countP (fun p => !p.1)) - 4#64),
         .int .w64 (scPtr + BitVec.ofNat 64 (4 * (M.take (mid - mid)).countP (fun p => !p.1))),
         .int .w64 (ptr + BitVec.ofNat 64 (4 * (mid - mid))),
         .int .w64 (BitVec.ofNat 64 len),
         .int .w64 (BitVec.ofNat 64 mid) ] : List Val) =
      [ .int .w64 (scPtr + BitVec.ofNat 64 (4 * mid)),
        .int .w64 (scPtr + (BitVec.ofNat 64 len <<< 2 - 4#64)),
        .int .w64 (ptr + (BitVec.ofNat 64 len <<< 2 - 4#64)),
        .int .w64 (scPtr + BitVec.ofNat 64 (4 * mid) - 4#64),
        .int .w64 scPtr,
        .int .w64 ptr,
        .int .w64 (BitVec.ofNat 64 len),
        .int .w64 (BitVec.ofNat 64 mid) ] := by
    simp only [hInit1, hInit2, hInit3, hInit4, hInit5, hInit6]
  have hLoop' := hArgs ▸ hLoop
  refine dq32_bufReaches_bind hLoop'
    (fun _ _ _ h => by rcases h with ⟨_, _, _, _, hOut, _⟩; exact nomatch hOut) ?_
  intro nb nvs nrs m₁ hStop
  rcases hStop with ⟨cur', hCur'Len, hPre, hSuf, hOut, hM'⟩
  cases hOut
  subst hM'
  let iL' := (M.take mid).countP (fun p => !p.1)
  let iR' := (M.take mid).countP (fun p => p.1)
  let jL' := (M.take (len - mid)).countP (fun p => !p.1)
  let jR' := (M.take (len - mid)).countP (fun p => p.1)
  have hScBound : 4 * sc.length ≤ 2 ^ 64 := by omega
  have hCur'Bound : 4 * cur'.length ≤ 2 ^ 64 := by omega
  -- Helper to finish BLK 74 → BLK 75 → BLK 76 once iL = jL, iR = jR, and cur' = ys
  have finish74 : ∀ (finalCur : List (BitVec 32)),
      finalCur = ys →
      BufReaches dq32Pfn symAddr ab tls
        (fun out m' =>
          out = .ret [] [] ∧
          m' = [.init ptr .full (u32ListBytes ys), .init scPtr .full (u32ListBytes sc)])
        74
        [ .int .w64 (scPtr + BitVec.ofNat 64 (4 * (mid + jR'))),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * (mid + jR')) - 4#64),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * jL')),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * jL')) ]
        []
        [.init ptr .full (u32ListBytes finalCur), .init scPtr .full (u32ListBytes sc)] := by
    intro finalCur hEqYs
    subst hEqYs
    buf_enter; buf_pure 1; buf_branch
    · next hC => exfalso; exact absurd hC (by simp)
    · buf_enter; buf_pure 3
      buf_branch
      · next hC => exfalso; exact absurd hC (by simp)
      · buf_enter; buf_ret
        exact ⟨rfl, rfl⟩
  -- Enter BLK 72
  buf_enter
  buf_pure 6
  buf_branch
  · -- Even branch: len &&& 1 == 0 → len = 2 * mid, skip BLK 73
    next hEven =>
    have hLenEven : len = 2 * mid := by
      have h1 : (BitVec.ofNat 64 len &&& 1#64) = 0#64 := eq_of_beq hEven
      have h2 := congrArg BitVec.toNat h1
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at h2
      rw [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64), Nat.and_one_is_mod] at h2
      omega
    have hEqMid : len - mid = mid := by omega
    have hCurYs : cur' = ys := by
      apply List.ext_getElem (by simp only [ys, List.length_map, hCur'Len, mergeTagged_length,
        List.length_take, List.length_drop, hScLen]; omega)
      intro k hk1 _
      rw [List.getElem_map]
      by_cases hkm : k < mid
      · exact hPre k hkm
      · exact hSuf k (by omega) (by omega)
    have hfin := finish74 cur' hCurYs
    simp only [jL', jR', M, L, R, hEqMid] at hfin ⊢
    exact hfin
  · -- Odd branch: len &&& 1 ≠ 0 → len = 2 * mid + 1 → BLK 73
    next hOdd =>
    have hLenOdd : len = 2 * mid + 1 := by
      have h1 : (BitVec.ofNat 64 len &&& 1#64) ≠ 0#64 := by
        intro heq; exact hOdd (beq_iff_eq.mpr heq)
      have hmod : len % 2 ≠ 0 := by
        intro h0
        apply h1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64), Nat.and_one_is_mod]; omega
      omega
    have hOddEq : (sc.take mid).length + (sc.drop mid).length = 2 * mid + 1 := by
      simp only [List.length_take, List.length_drop, hScLen]; omega
    have hMidCase := mergeTagged_biMerge_odd hLSort hRSort mid hOddEq
    have hLm : len - mid = mid + 1 := by omega
    have hTakeM := mergeTagged_take_eq hLSort hRSort (mid + 1)
      (by simp only [List.length_take, List.length_drop, hScLen]; omega)
    have hjLLe : jL' ≤ mid := by
      have h := hTakeM.2.1; simp only [List.length_take, hScLen] at h
      simp only [jL', M, L, R, hLm]; omega
    have hjRLe : jR' ≤ len - mid := by
      have h := hTakeM.2.2.1; simp only [List.length_drop, hScLen] at h
      simp only [jR', M, L, R, hLm]; omega
    buf_enter
    buf_pure 10
    rcases hMidCase with ⟨hLt, hJ1, hJ2, hiLLt, hMidVal⟩ | ⟨hEq, hJ2, hiRLt, hMidVal⟩
    · -- Mid element comes from L[iL']
      have hLt' : iL' < jL' := by simpa only [iL', jL', M, L, R, hLm] using hLt
      have hJ1' : jL' = iL' + 1 := by simpa only [iL', jL', M, L, R, hLm] using hJ1
      have hJ2' : jR' = iR' := by simpa only [iR', jR', M, L, R, hLm] using hJ2
      have hUlt : (scPtr + BitVec.ofNat 64 (4 * iL')).ult (scPtr + BitVec.ofNat 64 (4 * jL')) = true := by
        rw [bv64_u32_addr_lt_iff hScVa (by omega) (by omega), decide_eq_true (by omega)]
      have hUle : (scPtr + BitVec.ofNat 64 (4 * jL')).ule (scPtr + BitVec.ofNat 64 (4 * iL')) = false := by
        rw [bv64_u32_addr_le_iff hScVa (by omega) (by omega), decide_eq_false (by omega)]
      have hSelAddr :
          (if (scPtr + BitVec.ofNat 64 (4 * iL')).ult (scPtr + BitVec.ofNat 64 (4 * jL')) = true
           then scPtr + BitVec.ofNat 64 (4 * iL') else scPtr + BitVec.ofNat 64 (4 * (mid + iR'))) =
          scPtr + BitVec.ofNat 64 (4 * iL') := by rw [hUlt]; rfl
      buf_load 1
      · exact bufCell_read_u32List_addr scPtr _ .full sc (i := iL') hSelAddr (by omega) hScBound
      buf_pure 8
      buf_store 0
      · exact bufCell_write_u32List_addr ptr _ cur' (i := mid) _ rfl (by omega) hCur'Bound
      buf_br
      have hStepL : (scPtr + BitVec.ofNat 64 (4 * iL')) +
          ((if (scPtr + BitVec.ofNat 64 (4 * jL')).ule (scPtr + BitVec.ofNat 64 (4 * iL')) = true
            then 0#32 else 1#32).zeroExtend 64 <<< 2) =
          scPtr + BitVec.ofNat 64 (4 * jL') := by
        rw [hUle]
        have : (if false = true then (0#32 : BitVec 32) else 1#32).zeroExtend 64 <<< 2 = 4#64 := by decide
        rw [this, bv64_u32_addr_step_fwd]; congr 2; omega
      have hStepR : (scPtr + BitVec.ofNat 64 (4 * (mid + iR'))) +
          ((if (scPtr + BitVec.ofNat 64 (4 * iL')).ult (scPtr + BitVec.ofNat 64 (4 * jL')) = true
            then 0#32 else 1#32).zeroExtend 64 <<< 2) =
          scPtr + BitVec.ofNat 64 (4 * (mid + jR')) := by
        rw [hUlt]
        have : (if true = true then (0#32 : BitVec 32) else 1#32).zeroExtend 64 <<< 2 = 0#64 := by decide
        rw [this, bv64_add_zero]; congr 2; omega
      have hCurYs : cur'.set mid (sc[iL']'(by omega)) = ys := by
        apply List.ext_getElem (by simp only [ys, List.length_map, List.length_set, hCur'Len,
          mergeTagged_length, List.length_take, List.length_drop, hScLen]; omega)
        intro k hk1 _
        simp only [List.length_set, hCur'Len] at hk1
        rw [List.getElem_map]
        by_cases hkm : k = mid
        · subst k; rw [List.getElem_set_self]
          have hget : sc[iL']'(by omega) = (sc.take mid)[iL']'hiLLt := by simp only [List.getElem_take]
          rw [hget, ← hMidVal]
        · rw [List.getElem_set_ne (by omega)]
          by_cases hklt : k < mid
          · exact hPre k hklt
          · exact hSuf k (by omega) hk1
      change BufReaches dq32Pfn symAddr ab tls _ 74
        [ .int .w64 ((scPtr + BitVec.ofNat 64 (4 * (mid + iR'))) +
            ((if (scPtr + BitVec.ofNat 64 (4 * iL')).ult (scPtr + BitVec.ofNat 64 (4 * jL')) = true
              then 0#32 else 1#32).zeroExtend 64 <<< 2)),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * (mid + jR')) - 4#64),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * jL')),
          .int .w64 ((scPtr + BitVec.ofNat 64 (4 * iL')) +
            ((if (scPtr + BitVec.ofNat 64 (4 * jL')).ule (scPtr + BitVec.ofNat 64 (4 * iL')) = true
              then 0#32 else 1#32).zeroExtend 64 <<< 2)) ] [] _
      rw [hStepR, hStepL]
      exact finish74 _ hCurYs
    · -- Mid element comes from R[iR']
      have hEq' : iL' = jL' := by simpa only [iL', jL', M, L, R, hLm] using hEq
      have hJ2' : jR' = iR' + 1 := by simpa only [iR', jR', M, L, R, hLm] using hJ2
      have hUlt : (scPtr + BitVec.ofNat 64 (4 * iL')).ult (scPtr + BitVec.ofNat 64 (4 * jL')) = false := by
        rw [bv64_u32_addr_lt_iff hScVa (by omega) (by omega), decide_eq_false (by omega)]
      have hUle : (scPtr + BitVec.ofNat 64 (4 * jL')).ule (scPtr + BitVec.ofNat 64 (4 * iL')) = true := by
        rw [bv64_u32_addr_le_iff hScVa (by omega) (by omega), decide_eq_true (by omega)]
      have hSelAddr :
          (if (scPtr + BitVec.ofNat 64 (4 * iL')).ult (scPtr + BitVec.ofNat 64 (4 * jL')) = true
           then scPtr + BitVec.ofNat 64 (4 * iL') else scPtr + BitVec.ofNat 64 (4 * (mid + iR'))) =
          scPtr + BitVec.ofNat 64 (4 * (mid + iR')) := by rw [hUlt]; rfl
      buf_load 1
      · exact bufCell_read_u32List_addr scPtr _ .full sc (i := mid + iR') hSelAddr (by omega) hScBound
      buf_pure 8
      buf_store 0
      · exact bufCell_write_u32List_addr ptr _ cur' (i := mid) _ rfl (by omega) hCur'Bound
      buf_br
      have hStepL : (scPtr + BitVec.ofNat 64 (4 * iL')) +
          ((if (scPtr + BitVec.ofNat 64 (4 * jL')).ule (scPtr + BitVec.ofNat 64 (4 * iL')) = true
            then 0#32 else 1#32).zeroExtend 64 <<< 2) =
          scPtr + BitVec.ofNat 64 (4 * jL') := by
        rw [hUle]
        have : (if true = true then (0#32 : BitVec 32) else 1#32).zeroExtend 64 <<< 2 = 0#64 := by decide
        rw [this, bv64_add_zero]; congr 2; omega
      have hStepR : (scPtr + BitVec.ofNat 64 (4 * (mid + iR'))) +
          ((if (scPtr + BitVec.ofNat 64 (4 * iL')).ult (scPtr + BitVec.ofNat 64 (4 * jL')) = true
            then 0#32 else 1#32).zeroExtend 64 <<< 2) =
          scPtr + BitVec.ofNat 64 (4 * (mid + jR')) := by
        rw [hUlt]
        have : (if false = true then (0#32 : BitVec 32) else 1#32).zeroExtend 64 <<< 2 = 4#64 := by decide
        rw [this, bv64_u32_addr_step_fwd]; congr 2; omega
      have hCurYs : cur'.set mid (sc[mid + iR']'(by omega)) = ys := by
        apply List.ext_getElem (by simp only [ys, List.length_map, List.length_set, hCur'Len,
          mergeTagged_length, List.length_take, List.length_drop, hScLen]; omega)
        intro k hk1 _
        simp only [List.length_set, hCur'Len] at hk1
        rw [List.getElem_map]
        by_cases hkm : k = mid
        · subst k; rw [List.getElem_set_self]
          have hget : sc[mid + iR']'(by omega) = (sc.drop mid)[iR']'hiRLt := by simp only [List.getElem_drop]
          rw [hget, ← hMidVal]
        · rw [List.getElem_set_ne (by omega)]
          by_cases hklt : k < mid
          · exact hPre k hklt
          · exact hSuf k (by omega) hk1
      change BufReaches dq32Pfn symAddr ab tls _ 74
        [ .int .w64 ((scPtr + BitVec.ofNat 64 (4 * (mid + iR'))) +
            ((if (scPtr + BitVec.ofNat 64 (4 * iL')).ult (scPtr + BitVec.ofNat 64 (4 * jL')) = true
              then 0#32 else 1#32).zeroExtend 64 <<< 2)),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * (mid + jR')) - 4#64),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * jL')),
          .int .w64 ((scPtr + BitVec.ofNat 64 (4 * iL')) +
            ((if (scPtr + BitVec.ofNat 64 (4 * jL')).ule (scPtr + BitVec.ofNat 64 (4 * iL')) = true
              then 0#32 else 1#32).zeroExtend 64 <<< 2)) ] [] _
      rw [hStepR, hStepL]
      exact finish74 _ hCurYs

/-! ## 3. Insertion Sort (`BLK 50..59` left half, `BLK 60..69` right half) -/

private theorem bv64_neg4_eq_zero_iff {j : Nat} (hj : j ≤ 32) :
    ((0#64 - BitVec.ofNat 64 (4 * j)) == 0#64) = decide (j = 0) := by
  by_cases hj0 : j = 0
  · subst hj0; decide
  · rw [decide_eq_false hj0, beq_eq_false_iff_ne]
    intro h
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h1
    omega

private theorem bv64_ult_ofNat_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_ule_ofNat_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_neg4_step {j : Nat} :
    (0#64 - BitVec.ofNat 64 (4 * (j + 1))) + 4#64 = 0#64 - BitVec.ofNat 64 (4 * j) := by
  have h1 : BitVec.ofNat 64 (4 * (j + 1)) = BitVec.ofNat 64 (4 * j) + 4#64 := by
    rw [show 4 * (j + 1) = 4 * j + 4 from by omega, BitVec.ofNat_add]
  rw [h1]; bv_omega

private theorem bv64_four_sub_four_mul {k : Nat} (hk : 1 ≤ k) :
    4#64 - BitVec.ofNat 64 (4 * k) = 0#64 - BitVec.ofNat 64 (4 * (k - 1)) := by
  have h1 : BitVec.ofNat 64 (4 * k) = BitVec.ofNat 64 (4 * (k - 1)) + 4#64 := by
    rw [show 4 * k = 4 * (k - 1) + 4 from by omega, BitVec.ofNat_add]
  rw [h1]; bv_omega

private theorem bv64_sub_four_eq {k : Nat} :
    (4#64 - BitVec.ofNat 64 (4 * k)) - 4#64 = 4#64 - BitVec.ofNat 64 (4 * (k + 1)) := by
  have h1 : BitVec.ofNat 64 (4 * (k + 1)) = BitVec.ofNat 64 (4 * k) + 4#64 := by
    rw [show 4 * (k + 1) = 4 * k + 4 from by omega, BitVec.ofNat_add]
  rw [h1]; bv_omega

private theorem bv64_u32_addr_sub8 (base : BitVec 64) {i : Nat} (hi : 2 ≤ i) :
    base + BitVec.ofNat 64 (4 * i) + 0xfffffffffffffff8#64 = base + BitVec.ofNat 64 (4 * (i - 2)) := by
  have h1 : BitVec.ofNat 64 (4 * i) = BitVec.ofNat 64 (4 * (i - 2)) + 8#64 := by
    rw [show 4 * i = 4 * (i - 2) + 8 from by omega, BitVec.ofNat_add]
  rw [h1]; bv_omega

private theorem bv64_u32_addr_sub4_exact (base : BitVec 64) {i : Nat} (hi : 1 ≤ i) :
    base + BitVec.ofNat 64 (4 * i) - 4#64 = base + BitVec.ofNat 64 (4 * (i - 1)) := by
  have h1 : BitVec.ofNat 64 (4 * i) = BitVec.ofNat 64 (4 * (i - 1)) + 4#64 := by
    rw [show 4 * i = 4 * (i - 1) + 4 from by omega, BitVec.ofNat_add]
  rw [h1]; bv_omega

private theorem bv64_u32_addr_add_neg4_exact (base : BitVec 64) {i : Nat} (hi : 1 ≤ i) :
    base + BitVec.ofNat 64 (4 * i) + 0xfffffffffffffffc#64 = base + BitVec.ofNat 64 (4 * (i - 1)) := by
  have h1 : BitVec.ofNat 64 (4 * i) = BitVec.ofNat 64 (4 * (i - 1)) + 4#64 := by
    rw [show 4 * i = 4 * (i - 1) + 4 from by omega, BitVec.ofNat_add]
  rw [h1]; bv_omega

private theorem bv64_add_two_mul4 (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 (4 * a) + BitVec.ofNat 64 (4 * b) =
      base + BitVec.ofNat 64 (4 * (a + b)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * a + 4 * b = 4 * (a + b) from by omega]

private theorem bv32_zeroExtend64_truncate (v : BitVec 32) :
    (v.zeroExtend 64).truncate 32 = v := by
  bv_omega

private theorem list_drop_take_succ_eq {α : Type} (xs : List α) {off k : Nat} (hk : off + k < xs.length) :
    (xs.drop off).take (k + 1) = (xs.drop off).take k ++ [xs[off + k]'hk] := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton]; omega
  · intro i hi1 _
    simp only [List.length_take, List.length_drop] at hi1
    rw [List.getElem_take, List.getElem_drop]
    by_cases hik : i < k
    · rw [List.getElem_append_left (by simp only [List.length_take, List.length_drop]; omega)]
      simp only [List.getElem_take, List.getElem_drop]
    · have hikEq : i = k := by omega
      subst i
      rw [List.getElem_append_right (by simp only [List.length_take, List.length_drop]; omega)]
      simp only [List.getElem_singleton]

private theorem list_take_set_append {α : Type} (xs : List α) {off k : Nat} (val : α)
    (hk : off + k < xs.length) :
    ((xs.set (off + k) val).drop off).take (k + 1) = (xs.drop off).take k ++ [val] := by
  rw [list_drop_take_succ_eq (xs.set (off + k) val) (by simp only [List.length_set]; exact hk)]
  rw [List.getElem_set_self]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_set]
  · intro i hi1 _
    simp only [List.length_take, List.length_drop, List.length_set] at hi1
    simp only [List.getElem_take, List.getElem_drop]
    rw [List.getElem_set_ne (by omega)]

/-- Inner shift loop for right insertion sort (`BLK 67..68 → 62/69 → 63 → 64`). -/
private theorem insert_right_inner_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {ptr scPtr : BitVec 64} {xs sc0 orig : List (BitVec 32)}
    {len mid k : Nat} (val : BitVec 32)
    (hLenHi : len ≤ 32) (hMidLt : mid < len) (hkLo : 1 ≤ k) (hkLt : mid + k < len)
    (hXsLen : xs.length = len) (hOrigLen : orig.length = k)
    (hOrigStable : StableSortedByKey BitVec.toNat ((xs.drop mid).take k) orig)
    (j : Nat) (hjLt : j < k) (cur : List (BitVec 32)) (hCurLen : cur.length = len)
    (hLeftKeep : cur.take mid = sc0.take mid)
    (hPre : ∀ i (hi : i < j + 1), cur[mid + i]'(by omega) = orig[i]'(by omega))
    (hShifted : ∀ i (hi1 : j + 1 < i) (hi2 : i ≤ k), cur[mid + i]'(by omega) = orig[i - 1]'(by omega))
    (hGtVal : ∀ i (_hi1 : j ≤ i) (hi2 : i < k), val.toNat < (orig[i]'(by omega)).toNat) :
    BufReaches dq32Pfn symAddr ab tls
      (fun out m' =>
        ∃ scNext : List (BitVec 32),
          scNext.length = len ∧
          scNext.take mid = sc0.take mid ∧
          StableSortedByKey BitVec.toNat ((xs.drop mid).take k ++ [val]) ((scNext.drop mid).take (k + 1)) ∧
          out = .jump 64
            [ .int .w64 (scPtr + BitVec.ofNat 64 (4 * mid)),
              .int .w64 (BitVec.ofNat 64 k),
              .int .w64 (BitVec.ofNat 64 (len - mid)),
              .int .w64 (ptr + BitVec.ofNat 64 (4 * mid)),
              .int .w64 (4#64 - BitVec.ofNat 64 (4 * k)),
              .int .w64 (scPtr + BitVec.ofNat 64 (4 * (mid + k))),
              .int .w64 scPtr,
              .int .w64 ptr,
              .int .w64 (BitVec.ofNat 64 len),
              .int .w64 (BitVec.ofNat 64 mid) ] [] ∧
          m' = [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes scNext)])
      67
      [ .int .w64 (scPtr + BitVec.ofNat 64 (4 * mid)),
        .int .w64 (BitVec.ofNat 64 k),
        .int .w64 (BitVec.ofNat 64 (len - mid)),
        .int .w64 (ptr + BitVec.ofNat 64 (4 * mid)),
        .int .w64 (4#64 - BitVec.ofNat 64 (4 * k)),
        .int .w64 (scPtr + BitVec.ofNat 64 (4 * (mid + k))),
        .int .w64 (val.zeroExtend 64),
        .int .w64 ((orig[j]'(by omega)).zeroExtend 64),
        .int .w64 (scPtr + BitVec.ofNat 64 (4 * (mid + j + 1))),
        .int .w64 (0#64 - BitVec.ofNat 64 (4 * j)),
        .int .w64 scPtr,
        .int .w64 ptr,
        .int .w64 (BitVec.ofNat 64 len),
        .int .w64 (BitVec.ofNat 64 mid) ]
      []
      [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes cur)] := by
  induction j generalizing cur with
  | zero =>
    have hCurBound : 4 * cur.length ≤ 2 ^ 64 := by omega
    buf_enter
    buf_pure 1
    buf_store 1
    · exact bufCell_write_u32List_addr scPtr _ cur (i := mid + 1) _ rfl (by omega) hCurBound
    buf_pure 2
    buf_branch
    · next hZero =>
      -- BLK 62 → BLK 63 → BLK 64
      buf_enter
      buf_pure 2
      buf_br
      buf_enter
      buf_pure 1
      buf_store 1
      · exact bufCell_write_u32List_addr scPtr _ (cur.set (mid + 1) _) (i := mid) _ rfl
          (by simp only [List.length_set]; omega) (by simp only [List.length_set]; omega)
      buf_br
      apply BufReaches.done
      refine ⟨_, by simp only [List.length_set, hCurLen], ?_, ?_, rfl, rfl⟩
      · rw [drift_list_take_set_ge _ _ _ _ (by omega), drift_list_take_set_ge _ _ _ _ (by omega)]
        exact hLeftKeep
      · have hEq : (((cur.set (mid + 1) (orig[0]'(by omega))).set mid val).drop mid).take (k + 1) =
            orig.take 0 ++ val :: orig.drop 0 := by
          apply List.ext_getElem
          · simp only [List.length_take, List.length_drop, List.length_set, hCurLen,
              List.length_append, List.length_cons, hOrigLen]; omega
          · intro i hi1 _
            simp only [List.length_take, List.length_drop, List.length_set, hCurLen] at hi1
            simp only [List.getElem_take, List.getElem_drop, List.take_zero, List.nil_append,
              List.drop_zero]
            cases i with
            | zero =>
              simp only [Nat.add_zero, List.getElem_set_self, List.getElem_cons_zero]
            | succ i' =>
              rw [List.getElem_set_ne (by omega), List.getElem_cons_succ]
              cases i' with
              | zero =>
                rw [List.getElem_set_self]
              | succ i'' =>
                rw [List.getElem_set_ne (by omega)]
                exact hShifted (i'' + 2) (by omega) (by omega)
        rw [hEq]
        exact stableSortedByKey_insert_split val 0 hOrigStable (by omega) (Or.inl rfl)
          (fun i hi _ => hGtVal i (by omega) (by omega))
    · next hNz =>
      exfalso; exact hNz (by decide)
  | succ j' ih =>
    have hCurBound : 4 * cur.length ≤ 2 ^ 64 := by omega
    buf_enter
    buf_pure 1
    buf_store 1
    · exact bufCell_write_u32List_addr scPtr _ cur (i := mid + j' + 2) _ rfl (by omega) hCurBound
    buf_pure 2
    buf_branch
    · next hZero =>
      exfalso
      have h0 := (bv64_neg4_eq_zero_iff (j := j' + 1) (by omega)).symm.trans hZero
      simp only [decide_eq_true_eq] at h0; omega
    · next _ =>
      let cur1 := cur.set (mid + j' + 2) (orig[j' + 1]'(by omega))
      have hCur1Len : cur1.length = len := by simp only [cur1, List.length_set, hCurLen]
      have hCur1Bound : 4 * cur1.length ≤ 2 ^ 64 := by omega
      have hCur1Get : cur1[mid + j']'(by omega) = orig[j']'(by omega) := by
        simp only [cur1]
        rw [List.getElem_set_ne (by omega)]
        exact hPre j' (by omega)
      -- BLK 68
      buf_enter
      buf_pure 2
      buf_load 1
      · exact bufCell_read_u32List_addr scPtr _ .full cur1 (i := mid + j')
          (by rw [bv64_u32_addr_sub8 scPtr (by omega), show mid + (j' + 1) + 1 - 2 = mid + j' from by omega])
          (by omega) hCur1Bound
      buf_pure 7
      rw [hCur1Get]
      have hPtrSub : scPtr + BitVec.ofNat 64 (4 * (mid + (j' + 1) + 1)) - 4#64 =
          scPtr + BitVec.ofNat 64 (4 * (mid + j' + 1)) :=
        bv64_u32_addr_sub4_exact scPtr (by omega)
      have hNegStep : (0#64 - BitVec.ofNat 64 (4 * (j' + 1))) + 4#64 =
          0#64 - BitVec.ofNat 64 (4 * j') := bv64_neg4_step
      buf_branch
      · next hLt =>
        -- val < orig[j'], continue inner loop at j'
        have hLtNat : val.toNat < (orig[j']'(by omega)).toNat := by
          rw [bv32_ult_eq_decide] at hLt; exact of_decide_eq_true hLt
        rw [hPtrSub, hNegStep]
        exact ih (by omega) cur1 hCur1Len
          (by simp only [cur1]; rw [drift_list_take_set_ge _ _ _ _ (by omega)]; exact hLeftKeep)
          (fun i hi => by
            simp only [cur1]; rw [List.getElem_set_ne (by omega)]; exact hPre i (by omega))
          (fun i hi1 hi2 => by
            simp only [cur1]
            by_cases hiEq : i = j' + 2
            · subst hiEq
              have hidx : mid + (j' + 2) = mid + j' + 2 := by omega
              simp only [hidx, List.getElem_set_self]
              rfl
            · rw [List.getElem_set_ne (by omega)]
              exact hShifted i (by omega) hi2)
          (fun i hi1 hi2 => by
            by_cases hiEq : i = j'
            · subst hiEq; exact hLtNat
            · exact hGtVal i (by omega) hi2)
      · next hGe =>
        -- orig[j'] ≤ val: BLK 69 → BLK 63 → BLK 64
        have hGeNat : (orig[j']'(by omega)).toNat ≤ val.toNat := by
          rw [bv32_ult_eq_decide] at hGe
          have : ¬ (val.toNat < (orig[j']'(by omega)).toNat) := fun h => hGe (decide_eq_true h)
          omega
        buf_enter
        buf_br
        buf_enter
        buf_pure 1
        buf_store 1
        · exact bufCell_write_u32List_addr scPtr _ cur1 (i := mid + j' + 1) _ hPtrSub
            (by omega) hCur1Bound
        buf_br
        apply BufReaches.done
        refine ⟨_, by simp only [List.length_set, hCur1Len], ?_, ?_, rfl, rfl⟩
        · simp only [cur1]
          rw [drift_list_take_set_ge _ _ _ _ (by omega), drift_list_take_set_ge _ _ _ _ (by omega)]
          exact hLeftKeep
        · have hEq : ((cur1.set (mid + j' + 1) val).drop mid).take (k + 1) =
              orig.take (j' + 1) ++ val :: orig.drop (j' + 1) := by
            apply List.ext_getElem
            · simp only [List.length_take, List.length_drop, List.length_set, hCur1Len,
                List.length_append, List.length_cons, hOrigLen]; omega
            · intro i hi1 _
              simp only [List.length_take, List.length_drop, List.length_set, hCur1Len] at hi1
              simp only [List.getElem_take, List.getElem_drop]
              by_cases hlt : i < j' + 1
              · rw [List.getElem_set_ne (by omega)]
                simp only [cur1]
                rw [List.getElem_set_ne (by omega), List.getElem_append_left
                  (by simp only [List.length_take, hOrigLen]; omega), List.getElem_take]
                exact hPre i (by omega)
              · by_cases heq : i = j' + 1
                · subst heq
                  have hidx : mid + (j' + 1) = mid + j' + 1 := by omega
                  simp only [hidx, List.getElem_set_self]
                  rw [List.getElem_append_right (by simp only [List.length_take, hOrigLen]; omega)]
                  have h0 : j' + 1 - (orig.take (j' + 1)).length = 0 := by
                    simp only [List.length_take, hOrigLen]; omega
                  simp only [h0, List.getElem_cons_zero]
                · rw [List.getElem_set_ne (by omega)]
                  rw [List.getElem_append_right (by simp only [List.length_take, hOrigLen]; omega)]
                  have hsub : i - (orig.take (j' + 1)).length = (i - (j' + 2)) + 1 := by
                    simp only [List.length_take, hOrigLen]; omega
                  simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
                  simp only [cur1]
                  by_cases hi2 : i = j' + 2
                  · subst hi2
                    have hidx : mid + (j' + 2) = mid + j' + 2 := by omega
                    simp only [hidx, List.getElem_set_self]
                    congr 1; omega
                  · rw [List.getElem_set_ne (by omega)]
                    have hsh := hShifted i (by omega) (by omega)
                    rw [hsh]; congr 1; omega
          rw [hEq]
          exact stableSortedByKey_insert_split val (j' + 1) hOrigStable (by omega)
            (Or.inr fun _ => by simpa only [Nat.add_sub_cancel] using hGeNat)
            (fun i hi hge => hGtVal i hge (by omega))

/-- Outer loop for right insertion sort (`BLK 65 → 64 → ... → 70`). -/
private theorem insert_right_outer_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {ptr scPtr : BitVec 64} {xs sc0 : List (BitVec 32)}
    {len mid : Nat}
    (hLenHi : len ≤ 32) (hMidLt : mid < len) (hXsLen : xs.length = len)
    (rem : Nat) :
    ∀ (k : Nat) (sc : List (BitVec 32)),
      1 ≤ k → k + rem = len - mid → 1 ≤ rem →
      sc.length = len →
      sc.take mid = sc0.take mid →
      StableSortedByKey BitVec.toNat ((xs.drop mid).take k) ((sc.drop mid).take k) →
      BufReaches dq32Pfn symAddr ab tls
        (fun out m' =>
          ∃ scOut : List (BitVec 32),
            scOut.length = len ∧
            scOut.take mid = sc0.take mid ∧
            StableSortedByKey BitVec.toNat (xs.drop mid) (scOut.drop mid) ∧
            out = .jump 70
              [ .int .w64 (scPtr + BitVec.ofNat 64 (4 * mid)),
                .int .w64 scPtr,
                .int .w64 ptr,
                .int .w64 (BitVec.ofNat 64 len),
                .int .w64 (BitVec.ofNat 64 mid) ] [] ∧
            m' = [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes scOut)])
        65
        [ .int .w64 (scPtr + BitVec.ofNat 64 (4 * mid)),
          .int .w64 (BitVec.ofNat 64 k),
          .int .w64 (BitVec.ofNat 64 (len - mid)),
          .int .w64 (ptr + BitVec.ofNat 64 (4 * mid)),
          .int .w64 (4#64 - BitVec.ofNat 64 (4 * k)),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * (mid + k))),
          .int .w64 scPtr,
          .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 len),
          .int .w64 (BitVec.ofNat 64 mid) ]
        []
        [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes sc)] := by
  induction rem with
  | zero => intro _ _ _ _ h; omega
  | succ rem' ih =>
    intro k sc hkLo hSum _ hScLen hLeftKeep hStable
    have hXsBound : 4 * xs.length ≤ 2 ^ 64 := by omega
    have hScBound : 4 * sc.length ≤ 2 ^ 64 := by omega
    have hShl : BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (4 * k) := bv64_ofNat_shl2 (by omega)
    have hStep64 : ∀ scNext : List (BitVec 32),
        scNext.length = len →
        scNext.take mid = sc0.take mid →
        StableSortedByKey BitVec.toNat ((xs.drop mid).take k ++ [xs[mid + k]'(by omega)])
          ((scNext.drop mid).take (k + 1)) →
        BufReaches dq32Pfn symAddr ab tls
          (fun out m' =>
            ∃ scOut : List (BitVec 32),
              scOut.length = len ∧
              scOut.take mid = sc0.take mid ∧
              StableSortedByKey BitVec.toNat (xs.drop mid) (scOut.drop mid) ∧
              out = .jump 70
                [ .int .w64 (scPtr + BitVec.ofNat 64 (4 * mid)),
                  .int .w64 scPtr,
                  .int .w64 ptr,
                  .int .w64 (BitVec.ofNat 64 len),
                  .int .w64 (BitVec.ofNat 64 mid) ] [] ∧
              m' = [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes scOut)])
          64
          [ .int .w64 (scPtr + BitVec.ofNat 64 (4 * mid)),
            .int .w64 (BitVec.ofNat 64 k),
            .int .w64 (BitVec.ofNat 64 (len - mid)),
            .int .w64 (ptr + BitVec.ofNat 64 (4 * mid)),
            .int .w64 (4#64 - BitVec.ofNat 64 (4 * k)),
            .int .w64 (scPtr + BitVec.ofNat 64 (4 * (mid + k))),
            .int .w64 scPtr,
            .int .w64 ptr,
            .int .w64 (BitVec.ofNat 64 len),
            .int .w64 (BitVec.ofNat 64 mid) ]
          []
          [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes scNext)] := by
      intro scNext hNextLen hNextLeft hNextStable
      have hNextStable' : StableSortedByKey BitVec.toNat ((xs.drop mid).take (k + 1))
          ((scNext.drop mid).take (k + 1)) := by
        rwa [list_drop_take_succ_eq xs (by omega)]
      have hKInc : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      buf_enter
      buf_pure 7
      rw [hKInc]
      buf_branch
      · next hDone =>
        have hkEnd : k + 1 = len - mid := by
          have := congrArg BitVec.toNat (eq_of_beq hDone)
          simp only [BitVec.toNat_ofNat] at this; omega
        apply BufReaches.done
        refine ⟨scNext, hNextLen, hNextLeft, ?_, rfl, rfl⟩
        have hXsAll : (xs.drop mid).take (k + 1) = xs.drop mid := by
          rw [List.take_of_length_le]; simp only [List.length_drop, hXsLen]; omega
        have hScAll : (scNext.drop mid).take (k + 1) = scNext.drop mid := by
          rw [List.take_of_length_le]; simp only [List.length_drop, hNextLen]; omega
        rwa [hXsAll, hScAll] at hNextStable'
      · next hCont =>
        have hRem'Pos : 1 ≤ rem' := by
          cases hR0 : rem' with
          | zero =>
            exfalso; apply hCont
            have : k + 1 = len - mid := by omega
            rw [this]; exact beq_self_eq_true _
          | succ _ => omega
        rw [bv64_sub_four_eq]
        have hScNextAddr : scPtr + BitVec.ofNat 64 (4 * (mid + k)) + 4#64 =
            scPtr + BitVec.ofNat 64 (4 * (mid + (k + 1))) :=
          bv64_u32_addr_step_fwd scPtr (mid + k)
        rw [hScNextAddr]
        exact ih (k + 1) scNext (by omega) (by omega) hRem'Pos hNextLen hNextLeft hNextStable'
    -- Step BLK 65
    buf_enter
    buf_pure 4
    buf_load 0
    · exact bufCell_read_u32List_addr ptr _ .full xs (i := mid + k)
        (by rw [hShl, bv64_add_two_mul4]) (by omega) hXsBound
    buf_pure 3
    buf_load 1
    · exact bufCell_read_u32List_addr scPtr _ .full sc (i := mid + k - 1)
        (by rw [hShl, bv64_add_two_mul4, bv64_u32_addr_add_neg4_exact scPtr (by omega)])
        (by omega) hScBound
    buf_pure 1
    buf_store 1
    · exact bufCell_write_u32List_addr scPtr _ sc (i := mid + k) _
        (by rw [hShl, bv64_add_two_mul4]) (by omega) hScBound
    buf_pure 1
    buf_branch
    · next hGe =>
      -- val ≥ prev: already sorted at k, go straight to BLK 64
      have hGeNat : (sc[mid + k - 1]'(by omega)).toNat ≤ (xs[mid + k]'(by omega)).toNat := by
        rw [bv32_ule_eq_decide] at hGe; exact of_decide_eq_true hGe
      apply hStep64 _ (by simp only [List.length_set, hScLen])
        (by rw [drift_list_take_set_ge _ _ _ _ (by omega)]; exact hLeftKeep)
      rw [list_take_set_append sc (xs[mid + k]'(by omega)) (by omega)]
      have hOrigLen : ((sc.drop mid).take k).length = k := by
        simp only [List.length_take, List.length_drop, hScLen]; omega
      have hRes := stableSortedByKey_insert_split (xs[mid + k]'(by omega)) k hStable (by omega)
        (Or.inr fun hjm => by
          simp only [List.getElem_take, List.getElem_drop]
          have hidx : mid + (k - 1) = mid + k - 1 := by omega
          simpa only [hidx] using hGeNat)
        (fun i hi hge => by omega)
      have hTake : ((sc.drop mid).take k).take k = (sc.drop mid).take k := by
        rw [List.take_of_length_le]; omega
      have hDrop : ((sc.drop mid).take k).drop k = [] := by
        rw [List.drop_eq_nil_iff]; omega
      simpa only [hTake, hDrop] using hRes
    · next hLt =>
      -- val < prev: BLK 66 → BLK 67 (inner shift loop) → BLK 64
      have hLtNat : (xs[mid + k]'(by omega)).toNat < (sc[mid + k - 1]'(by omega)).toNat := by
        rw [bv32_ule_eq_decide] at hLt
        have : ¬ ((sc[mid + k - 1]'(by omega)).toNat ≤ (xs[mid + k]'(by omega)).toNat) :=
          fun h => hLt (decide_eq_true h)
        omega
      buf_enter
      buf_pure 4
      buf_br
      let orig := (sc.drop mid).take k
      have hOrigLen : orig.length = k := by
        simp only [orig, List.length_take, List.length_drop, hScLen]; omega
      have hPrevEq : sc[mid + k - 1]'(by omega) = orig[k - 1]'(by omega) := by
        simp only [orig, List.getElem_take, List.getElem_drop]; congr 1; omega
      have hAddrK : scPtr + BitVec.ofNat 64 (4 * (mid + k)) =
          scPtr + BitVec.ofNat 64 (4 * (mid + (k - 1) + 1)) := by congr 2; omega
      have hInner := insert_right_inner_buf (symAddr := symAddr) (ab := ab) (tls := tls)
        (ptr := ptr) (scPtr := scPtr) (xs := xs) (sc0 := sc0) (orig := orig)
        (len := len) (mid := mid) (k := k) (xs[mid + k]'(by omega))
        hLenHi hMidLt hkLo (by omega) hXsLen hOrigLen hStable
        (k - 1) (by omega) (sc.set (mid + k) (xs[mid + k]'(by omega)))
        (by simp only [List.length_set, hScLen])
        (by rw [drift_list_take_set_ge _ _ _ _ (by omega)]; exact hLeftKeep)
        (fun i hi => by
          rw [List.getElem_set_ne (by omega)]
          simp only [orig, List.getElem_take, List.getElem_drop])
        (fun i hi1 hi2 => by omega)
        (fun i hi1 hi2 => by
          have hiEq : i = k - 1 := by omega
          subst hiEq; rwa [← hPrevEq])
      rw [← hPrevEq, ← hAddrK, ← bv64_four_sub_four_mul hkLo] at hInner
      exact dq32_bufReaches_bind hInner
        (fun _ _ _ ⟨_, _, _, _, hOut, _⟩ => by cases hOut)
        (fun nb nvs nrs m₁ ⟨scNext, hNextLen, hNextLeft, hNextStable, hOut, hM⟩ => by
          cases hOut; subst hM
          exact hStep64 scNext hNextLen hNextLeft hNextStable)

/-- Full right insertion sort (`BLK 60..69 → BLK 70`). -/
private theorem insert_tail_right_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {ptr scPtr : BitVec 64} {xs sc : List (BitVec 32)}
    {len mid initLen : Nat}
    (hLenLo : 2 ≤ len) (hLenHi : len ≤ 32) (hMid : mid = len / 2)
    (hXsLen : xs.length = len) (hScLen : sc.length = len)
    (hInitLo : 1 ≤ initLen) (hInitLe : initLen ≤ len - mid)
    (hInitStable : StableSortedByKey BitVec.toNat ((xs.drop mid).take initLen) ((sc.drop mid).take initLen)) :
    BufReaches dq32Pfn symAddr ab tls
      (fun out m' =>
        ∃ scOut : List (BitVec 32),
          scOut.length = len ∧
          scOut.take mid = sc.take mid ∧
          StableSortedByKey BitVec.toNat (xs.drop mid) (scOut.drop mid) ∧
          out = .jump 70
            [ .int .w64 (scPtr + BitVec.ofNat 64 (4 * mid)),
              .int .w64 scPtr,
              .int .w64 ptr,
              .int .w64 (BitVec.ofNat 64 len),
              .int .w64 (BitVec.ofNat 64 mid) ] [] ∧
          m' = [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes scOut)])
      60
      [ .int .w64 (BitVec.ofNat 64 initLen),
        .int .w64 (BitVec.ofNat 64 (len - mid)),
        .int .w64 scPtr,
        .int .w64 ptr,
        .int .w64 (BitVec.ofNat 64 len),
        .int .w64 (BitVec.ofNat 64 mid),
        .int .w64 (BitVec.ofNat 64 (4 * mid)) ]
      []
      [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes sc)] := by
  buf_enter
  buf_pure 2
  buf_branch
  · next hDone =>
    have hGe : len - mid ≤ initLen := by
      have h := bv64_ule_ofNat_iff (a := len - mid) (b := initLen) (by omega) (by omega)
      rw [h] at hDone; exact of_decide_eq_true hDone
    apply BufReaches.done
    refine ⟨sc, hScLen, rfl, ?_, rfl, rfl⟩
    have hXsAll : (xs.drop mid).take initLen = xs.drop mid := by
      rw [List.take_of_length_le]; simp only [List.length_drop, hXsLen]; omega
    have hScAll : (sc.drop mid).take initLen = sc.drop mid := by
      rw [List.take_of_length_le]; simp only [List.length_drop, hScLen]; omega
    rwa [hXsAll, hScAll] at hInitStable
  · next hLt =>
    have hInitLt : initLen < len - mid := by
      have h := bv64_ule_ofNat_iff (a := len - mid) (b := initLen) (by omega) (by omega)
      rw [h] at hLt
      have : ¬ (len - mid ≤ initLen) := fun hc => hLt (decide_eq_true hc)
      omega
    buf_enter
    buf_pure 9
    buf_br
    rw [bv64_ofNat_shl2 (i := initLen) (by omega), bv64_ofNat_shl2 (i := mid) (by omega)]
    have hAddSc : scPtr + (BitVec.ofNat 64 (4 * initLen) + BitVec.ofNat 64 (4 * mid)) =
        scPtr + BitVec.ofNat 64 (4 * (mid + initLen)) := by
      have h : BitVec.ofNat 64 (4 * initLen) + BitVec.ofNat 64 (4 * mid) =
          BitVec.ofNat 64 (4 * (mid + initLen)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [h]
    rw [hAddSc]
    exact insert_right_outer_buf (sc0 := sc) hLenHi (by omega) hXsLen (len - mid - initLen)
      initLen sc hInitLo (by omega) (by omega) hScLen rfl hInitStable

/-- Inner shift loop for left insertion sort (`BLK 57..58 → 52/59 → 53 → 54`). -/
private theorem insert_left_inner_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {ptr scPtr : BitVec 64} {xs sc0 orig : List (BitVec 32)}
    {len mid initLen k : Nat} (val : BitVec 32)
    (hLenHi : len ≤ 32) (hMidLe : mid ≤ len) (hkLo : 1 ≤ k) (hkLt : k < mid)
    (hXsLen : xs.length = len) (hOrigLen : orig.length = k)
    (hOrigStable : StableSortedByKey BitVec.toNat (xs.take k) orig)
    (j : Nat) (hjLt : j < k) (cur : List (BitVec 32)) (hCurLen : cur.length = len)
    (hRightKeep : cur.drop mid = sc0.drop mid)
    (hPre : ∀ i (hi : i < j + 1), cur[i]'(by omega) = orig[i]'(by omega))
    (hShifted : ∀ i (hi1 : j + 1 < i) (hi2 : i ≤ k), cur[i]'(by omega) = orig[i - 1]'(by omega))
    (hGtVal : ∀ i (_hi1 : j ≤ i) (hi2 : i < k), val.toNat < (orig[i]'(by omega)).toNat) :
    BufReaches dq32Pfn symAddr ab tls
      (fun out m' =>
        ∃ scNext : List (BitVec 32),
          scNext.length = len ∧
          scNext.drop mid = sc0.drop mid ∧
          StableSortedByKey BitVec.toNat (xs.take k ++ [val]) (scNext.take (k + 1)) ∧
          out = .jump 54
            [ .int .w64 (BitVec.ofNat 64 (4 * k)),
              .int .w64 (BitVec.ofNat 64 initLen),
              .int .w64 (BitVec.ofNat 64 (len - mid)),
              .int .w64 (BitVec.ofNat 64 k),
              .int .w64 scPtr,
              .int .w64 ptr,
              .int .w64 (BitVec.ofNat 64 len),
              .int .w64 (BitVec.ofNat 64 mid),
              .int .w64 (BitVec.ofNat 64 (4 * mid)) ] [] ∧
          m' = [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes scNext)])
      57
      [ .int .w64 (BitVec.ofNat 64 (4 * k)),
        .int .w64 (BitVec.ofNat 64 initLen),
        .int .w64 (BitVec.ofNat 64 (len - mid)),
        .int .w64 (BitVec.ofNat 64 k),
        .int .w64 (val.zeroExtend 64),
        .int .w64 ((orig[j]'(by omega)).zeroExtend 64),
        .int .w64 (BitVec.ofNat 64 (4 * (j + 1))),
        .int .w64 scPtr,
        .int .w64 ptr,
        .int .w64 (BitVec.ofNat 64 len),
        .int .w64 (BitVec.ofNat 64 mid),
        .int .w64 (BitVec.ofNat 64 (4 * mid)) ]
      []
      [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes cur)] := by
  induction j generalizing cur with
  | zero =>
    have hCurBound : 4 * cur.length ≤ 2 ^ 64 := by omega
    buf_enter
    buf_pure 5
    buf_store 1
    · exact bufCell_write_u32List_addr scPtr _ cur (i := 1) _ rfl (by omega) hCurBound
    buf_branch
    · next _ =>
      -- BLK 52 → BLK 53 → BLK 54
      buf_enter
      buf_pure 2
      buf_br
      buf_enter
      buf_pure 1
      buf_store 1
      · exact bufCell_write_u32List_addr scPtr _ (cur.set 1 _) (i := 0) _
          (by rw [bv64_add_zero])
          (by simp only [List.length_set]; omega) (by simp only [List.length_set]; omega)
      buf_br
      apply BufReaches.done
      refine ⟨_, by simp only [List.length_set, hCurLen], ?_, ?_, rfl, rfl⟩
      · rw [drift_list_drop_set_lt _ _ _ _ (by omega), drift_list_drop_set_lt _ _ _ _ (by omega)]
        exact hRightKeep
      · have hEq : ((cur.set 1 (orig[0]'(by omega))).set 0 val).take (k + 1) =
            orig.take 0 ++ val :: orig.drop 0 := by
          apply List.ext_getElem
          · simp only [List.length_take, List.length_drop, List.length_set, hCurLen,
              List.length_append, List.length_cons, hOrigLen]; omega
          · intro i hi1 _
            simp only [List.length_take, List.length_set, hCurLen] at hi1
            simp only [List.getElem_take, List.take_zero, List.nil_append, List.drop_zero]
            cases i with
            | zero =>
              simp only [List.getElem_set_self, List.getElem_cons_zero]
            | succ i' =>
              rw [List.getElem_set_ne (by omega), List.getElem_cons_succ]
              cases i' with
              | zero =>
                rw [List.getElem_set_self]
              | succ i'' =>
                rw [List.getElem_set_ne (by omega)]
                exact hShifted (i'' + 2) (by omega) (by omega)
        rw [hEq]
        exact stableSortedByKey_insert_split val 0 hOrigStable (by omega) (Or.inl rfl)
          (fun i hi _ => hGtVal i (by omega) (by omega))
    · next hNe =>
      exfalso; exact hNe (by decide)
  | succ j' ih =>
    have hCurBound : 4 * cur.length ≤ 2 ^ 64 := by omega
    buf_enter
    buf_pure 5
    buf_store 1
    · exact bufCell_write_u32List_addr scPtr _ cur (i := j' + 2) _ rfl (by omega) hCurBound
    buf_branch
    · next hEq4 =>
      exfalso
      have h := congrArg BitVec.toNat (eq_of_beq hEq4)
      simp only [BitVec.toNat_ofNat] at h; omega
    · next _ =>
      let cur1 := cur.set (j' + 2) (orig[j' + 1]'(by omega))
      have hCur1Len : cur1.length = len := by simp only [cur1, List.length_set, hCurLen]
      have hCur1Bound : 4 * cur1.length ≤ 2 ^ 64 := by omega
      have hCur1Get : cur1[j']'(by omega) = orig[j']'(by omega) := by
        simp only [cur1]
        rw [List.getElem_set_ne (by omega)]
        exact hPre j' (by omega)
      have hOffSub : BitVec.ofNat 64 (4 * (j' + 1 + 1)) - 4#64 =
          BitVec.ofNat 64 (4 * (j' + 1)) := by
        have h1 : BitVec.ofNat 64 (4 * (j' + 1 + 1)) = BitVec.ofNat 64 (4 * (j' + 1)) + 4#64 := by
          rw [show 4 * (j' + 1 + 1) = 4 * (j' + 1) + 4 from by omega, BitVec.ofNat_add]
        rw [h1]; bv_omega
      -- BLK 58
      buf_enter
      buf_pure 5
      buf_load 1
      · exact bufCell_read_u32List_addr scPtr _ .full cur1 (i := j')
          (by rw [bv64_u32_addr_sub8 scPtr (by omega), show j' + 1 + 1 - 2 = j' from by omega])
          (by omega) hCur1Bound
      buf_pure 3
      rw [hCur1Get, hOffSub]
      buf_branch
      · next hLt =>
        have hLtNat : val.toNat < (orig[j']'(by omega)).toNat := by
          rw [bv32_ult_eq_decide] at hLt; exact of_decide_eq_true hLt
        exact ih (by omega) cur1 hCur1Len
          (by simp only [cur1]; rw [drift_list_drop_set_lt _ _ _ _ (by omega)]; exact hRightKeep)
          (fun i hi => by
            simp only [cur1]; rw [List.getElem_set_ne (by omega)]; exact hPre i (by omega))
          (fun i hi1 hi2 => by
            simp only [cur1]
            by_cases hiEq : i = j' + 2
            · subst hiEq
              rw [List.getElem_set_self]
              rfl
            · rw [List.getElem_set_ne (by omega)]
              exact hShifted i (by omega) hi2)
          (fun i hi1 hi2 => by
            by_cases hiEq : i = j'
            · subst hiEq; exact hLtNat
            · exact hGtVal i (by omega) hi2)
      · next hGe =>
        have hGeNat : (orig[j']'(by omega)).toNat ≤ val.toNat := by
          rw [bv32_ult_eq_decide] at hGe
          have : ¬ (val.toNat < (orig[j']'(by omega)).toNat) := fun h => hGe (decide_eq_true h)
          omega
        -- BLK 59 → BLK 53 → BLK 54
        buf_enter
        buf_pure 1
        buf_br
        buf_enter
        buf_pure 1
        buf_store 1
        · exact bufCell_write_u32List_addr scPtr _ cur1 (i := j' + 1) _ rfl (by omega) hCur1Bound
        buf_br
        apply BufReaches.done
        refine ⟨_, by simp only [List.length_set, hCur1Len], ?_, ?_, rfl, rfl⟩
        · simp only [cur1]
          rw [drift_list_drop_set_lt _ _ _ _ (by omega), drift_list_drop_set_lt _ _ _ _ (by omega)]
          exact hRightKeep
        · have hEq : (cur1.set (j' + 1) val).take (k + 1) =
              orig.take (j' + 1) ++ val :: orig.drop (j' + 1) := by
            apply List.ext_getElem
            · simp only [List.length_take, List.length_drop, List.length_set, hCur1Len,
                List.length_append, List.length_cons, hOrigLen]; omega
            · intro i hi1 _
              simp only [List.length_take, List.length_set, hCur1Len] at hi1
              simp only [List.getElem_take]
              by_cases hlt : i < j' + 1
              · rw [List.getElem_set_ne (by omega)]
                simp only [cur1]
                rw [List.getElem_set_ne (by omega), List.getElem_append_left
                  (by simp only [List.length_take, hOrigLen]; omega), List.getElem_take]
                exact hPre i (by omega)
              · by_cases heq : i = j' + 1
                · subst heq
                  rw [List.getElem_set_self]
                  rw [List.getElem_append_right (by simp only [List.length_take, hOrigLen]; omega)]
                  have h0 : j' + 1 - (orig.take (j' + 1)).length = 0 := by
                    simp only [List.length_take, hOrigLen]; omega
                  simp only [h0, List.getElem_cons_zero]
                · rw [List.getElem_set_ne (by omega)]
                  rw [List.getElem_append_right (by simp only [List.length_take, hOrigLen]; omega)]
                  have hsub : i - (orig.take (j' + 1)).length = (i - (j' + 2)) + 1 := by
                    simp only [List.length_take, hOrigLen]; omega
                  simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
                  simp only [cur1]
                  by_cases hi2 : i = j' + 2
                  · subst hi2
                    rw [List.getElem_set_self]
                    congr 1; omega
                  · rw [List.getElem_set_ne (by omega)]
                    have hsh := hShifted i (by omega) (by omega)
                    rw [hsh]; congr 1; omega
          rw [hEq]
          exact stableSortedByKey_insert_split val (j' + 1) hOrigStable (by omega)
            (Or.inr fun _ => by simpa only [Nat.add_sub_cancel] using hGeNat)
            (fun i hi hge => hGtVal i hge (by omega))

/-- Outer loop for left insertion sort (`BLK 55 → 54 → ... → 60`). -/
private theorem insert_left_outer_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {ptr scPtr : BitVec 64} {xs sc0 : List (BitVec 32)}
    {len mid initLen : Nat}
    (hLenHi : len ≤ 32) (hMidLe : mid ≤ len) (hXsLen : xs.length = len)
    (rem : Nat) :
    ∀ (k : Nat) (sc : List (BitVec 32)),
      1 ≤ k → k + rem = mid → 1 ≤ rem →
      sc.length = len →
      sc.drop mid = sc0.drop mid →
      StableSortedByKey BitVec.toNat (xs.take k) (sc.take k) →
      BufReaches dq32Pfn symAddr ab tls
        (fun out m' =>
          ∃ scOut : List (BitVec 32),
            scOut.length = len ∧
            scOut.drop mid = sc0.drop mid ∧
            StableSortedByKey BitVec.toNat (xs.take mid) (scOut.take mid) ∧
            out = .jump 60
              [ .int .w64 (BitVec.ofNat 64 initLen),
                .int .w64 (BitVec.ofNat 64 (len - mid)),
                .int .w64 scPtr,
                .int .w64 ptr,
                .int .w64 (BitVec.ofNat 64 len),
                .int .w64 (BitVec.ofNat 64 mid),
                .int .w64 (BitVec.ofNat 64 (4 * mid)) ] [] ∧
            m' = [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes scOut)])
        55
        [ .int .w64 (BitVec.ofNat 64 (4 * k)),
          .int .w64 (BitVec.ofNat 64 initLen),
          .int .w64 (BitVec.ofNat 64 (len - mid)),
          .int .w64 (BitVec.ofNat 64 k),
          .int .w64 scPtr,
          .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 len),
          .int .w64 (BitVec.ofNat 64 mid),
          .int .w64 (BitVec.ofNat 64 (4 * mid)) ]
        []
        [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes sc)] := by
  induction rem with
  | zero => intro _ _ _ _ h; omega
  | succ rem' ih =>
    intro k sc hkLo hSum _ hScLen hRightKeep hStable
    have hXsBound : 4 * xs.length ≤ 2 ^ 64 := by omega
    have hScBound : 4 * sc.length ≤ 2 ^ 64 := by omega
    have hShl : BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (4 * k) := bv64_ofNat_shl2 (by omega)
    have hStep54 : ∀ scNext : List (BitVec 32),
        scNext.length = len →
        scNext.drop mid = sc0.drop mid →
        StableSortedByKey BitVec.toNat (xs.take k ++ [xs[k]'(by omega)]) (scNext.take (k + 1)) →
        BufReaches dq32Pfn symAddr ab tls
          (fun out m' =>
            ∃ scOut : List (BitVec 32),
              scOut.length = len ∧
              scOut.drop mid = sc0.drop mid ∧
              StableSortedByKey BitVec.toNat (xs.take mid) (scOut.take mid) ∧
              out = .jump 60
                [ .int .w64 (BitVec.ofNat 64 initLen),
                  .int .w64 (BitVec.ofNat 64 (len - mid)),
                  .int .w64 scPtr,
                  .int .w64 ptr,
                  .int .w64 (BitVec.ofNat 64 len),
                  .int .w64 (BitVec.ofNat 64 mid),
                  .int .w64 (BitVec.ofNat 64 (4 * mid)) ] [] ∧
              m' = [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes scOut)])
          54
          [ .int .w64 (BitVec.ofNat 64 (4 * k)),
            .int .w64 (BitVec.ofNat 64 initLen),
            .int .w64 (BitVec.ofNat 64 (len - mid)),
            .int .w64 (BitVec.ofNat 64 k),
            .int .w64 scPtr,
            .int .w64 ptr,
            .int .w64 (BitVec.ofNat 64 len),
            .int .w64 (BitVec.ofNat 64 mid),
            .int .w64 (BitVec.ofNat 64 (4 * mid)) ]
          []
          [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes scNext)] := by
      intro scNext hNextLen hNextRight hNextStable
      have hNextStable' : StableSortedByKey BitVec.toNat (xs.take (k + 1)) (scNext.take (k + 1)) := by
        have hEq := list_drop_take_succ_eq xs (off := 0) (k := k) (by omega)
        simp only [List.drop_zero, Nat.zero_add] at hEq
        rwa [hEq]
      have hKInc : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hOffInc : BitVec.ofNat 64 (4 * k) + 4#64 = BitVec.ofNat 64 (4 * (k + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      buf_enter
      buf_pure 5
      rw [hKInc, hOffInc]
      buf_branch
      · next hDone =>
        have hkEnd : k + 1 = mid := by
          have := congrArg BitVec.toNat (eq_of_beq hDone)
          simp only [BitVec.toNat_ofNat] at this; omega
        apply BufReaches.done
        refine ⟨scNext, hNextLen, hNextRight, ?_, rfl, rfl⟩
        rwa [hkEnd] at hNextStable'
      · next hCont =>
        have hRem'Pos : 1 ≤ rem' := by
          cases hR0 : rem' with
          | zero =>
            exfalso; apply hCont
            have : k + 1 = mid := by omega
            rw [this]; exact beq_self_eq_true _
          | succ _ => omega
        exact ih (k + 1) scNext (by omega) (by omega) hRem'Pos hNextLen hNextRight hNextStable'
    -- Step BLK 55
    buf_enter
    buf_pure 4
    buf_load 0
    · exact bufCell_read_u32List_addr ptr _ .full xs (i := k) (by rw [hShl]) (by omega) hXsBound
    buf_pure 3
    buf_load 1
    · exact bufCell_read_u32List_addr scPtr _ .full sc (i := k - 1)
        (by rw [hShl, bv64_u32_addr_add_neg4_exact scPtr hkLo]) (by omega) hScBound
    buf_pure 1
    buf_store 1
    · exact bufCell_write_u32List_addr scPtr _ sc (i := k) _ (by rw [hShl]) (by omega) hScBound
    buf_pure 1
    buf_branch
    · next hGe =>
      have hGeNat : (sc[k - 1]'(by omega)).toNat ≤ (xs[k]'(by omega)).toNat := by
        rw [bv32_ule_eq_decide] at hGe; exact of_decide_eq_true hGe
      apply hStep54 _ (by simp only [List.length_set, hScLen])
        (by rw [drift_list_drop_set_lt _ _ _ _ (by omega)]; exact hRightKeep)
      rw [drift_list_take_set_eq_append sc k (xs[k]'(by omega)) (by omega)]
      have hOrigLen : (sc.take k).length = k := by simp only [List.length_take, hScLen]; omega
      have hRes := stableSortedByKey_insert_split (xs[k]'(by omega)) k hStable (by omega)
        (Or.inr fun hjm => by simpa only [List.getElem_take] using hGeNat)
        (fun i hi hge => by omega)
      have hTake : (sc.take k).take k = sc.take k := by rw [List.take_of_length_le]; omega
      have hDrop : (sc.take k).drop k = [] := by rw [List.drop_eq_nil_iff]; omega
      simpa only [hTake, hDrop] using hRes
    · next hLt =>
      have hLtNat : (xs[k]'(by omega)).toNat < (sc[k - 1]'(by omega)).toNat := by
        rw [bv32_ule_eq_decide] at hLt
        have : ¬ ((sc[k - 1]'(by omega)).toNat ≤ (xs[k]'(by omega)).toNat) :=
          fun h => hLt (decide_eq_true h)
        omega
      buf_enter
      buf_pure 2
      buf_br
      let orig := sc.take k
      have hOrigLen : orig.length = k := by simp only [orig, List.length_take, hScLen]; omega
      have hPrevEq : sc[k - 1]'(by omega) = orig[k - 1]'(by omega) := by
        simp only [orig, List.getElem_take]
      have hOffK : BitVec.ofNat 64 (4 * k) = BitVec.ofNat 64 (4 * ((k - 1) + 1)) := by congr 1; omega
      have hInner := insert_left_inner_buf (symAddr := symAddr) (ab := ab) (tls := tls)
        (ptr := ptr) (scPtr := scPtr) (xs := xs) (sc0 := sc0) (orig := orig)
        (len := len) (mid := mid) (initLen := initLen) (k := k) (xs[k]'(by omega))
        hLenHi hMidLe hkLo (by omega) hXsLen hOrigLen hStable
        (k - 1) (by omega) (sc.set k (xs[k]'(by omega)))
        (by simp only [List.length_set, hScLen])
        (by rw [drift_list_drop_set_lt _ _ _ _ (by omega)]; exact hRightKeep)
        (fun i hi => by
          rw [List.getElem_set_ne (by omega)]
          simp only [orig, List.getElem_take])
        (fun i hi1 hi2 => by omega)
        (fun i hi1 hi2 => by
          have hiEq : i = k - 1 := by omega
          subst hiEq; rwa [← hPrevEq])
      rw [← hPrevEq, ← hOffK] at hInner
      exact dq32_bufReaches_bind hInner
        (fun _ _ _ ⟨_, _, _, _, hOut, _⟩ => by cases hOut)
        (fun nb nvs nrs m₁ ⟨scNext, hNextLen, hNextRight, hNextStable, hOut, hM⟩ => by
          cases hOut; subst hM
          exact hStep54 scNext hNextLen hNextRight hNextStable)

/-- Full left insertion sort (`BLK 50..59 → BLK 60`). -/
private theorem insert_tail_left_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {ptr scPtr : BitVec 64} {xs sc : List (BitVec 32)}
    {len mid initLen : Nat}
    (hLenLo : 2 ≤ len) (hLenHi : len ≤ 32) (hMid : mid = len / 2)
    (hXsLen : xs.length = len) (hScLen : sc.length = len)
    (hInitLo : 1 ≤ initLen) (hInitLe : initLen ≤ mid)
    (hInitStable : StableSortedByKey BitVec.toNat (xs.take initLen) (sc.take initLen)) :
    BufReaches dq32Pfn symAddr ab tls
      (fun out m' =>
        ∃ scOut : List (BitVec 32),
          scOut.length = len ∧
          scOut.drop mid = sc.drop mid ∧
          StableSortedByKey BitVec.toNat (xs.take mid) (scOut.take mid) ∧
          out = .jump 60
            [ .int .w64 (BitVec.ofNat 64 initLen),
              .int .w64 (BitVec.ofNat 64 (len - mid)),
              .int .w64 scPtr,
              .int .w64 ptr,
              .int .w64 (BitVec.ofNat 64 len),
              .int .w64 (BitVec.ofNat 64 mid),
              .int .w64 (BitVec.ofNat 64 (4 * mid)) ] [] ∧
          m' = [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes scOut)])
      50
      [ .int .w64 (BitVec.ofNat 64 initLen),
        .int .w64 scPtr,
        .int .w64 ptr,
        .int .w64 (BitVec.ofNat 64 len),
        .int .w64 (BitVec.ofNat 64 mid),
        .int .w64 (BitVec.ofNat 64 (4 * mid)) ]
      []
      [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes sc)] := by
  have hSub : BitVec.ofNat 64 len - BitVec.ofNat 64 mid = BitVec.ofNat 64 (len - mid) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  buf_enter
  buf_pure 2
  rw [hSub]
  buf_branch
  · next hDone =>
    have hGe : mid ≤ initLen := by
      have h := bv64_ule_ofNat_iff (a := mid) (b := initLen) (by omega) (by omega)
      rw [h] at hDone; exact of_decide_eq_true hDone
    apply BufReaches.done
    refine ⟨sc, hScLen, rfl, ?_, rfl, rfl⟩
    have hEq : initLen = mid := by omega
    rwa [hEq] at hInitStable
  · next hLt =>
    have hInitLt : initLen < mid := by
      have h := bv64_ule_ofNat_iff (a := mid) (b := initLen) (by omega) (by omega)
      rw [h] at hLt
      have : ¬ (mid ≤ initLen) := fun hc => hLt (decide_eq_true hc)
      omega
    buf_enter
    buf_pure 4
    buf_br
    rw [bv64_ofNat_shl2 (i := initLen) (by omega)]
    exact insert_left_outer_buf (sc0 := sc) hLenHi (by omega) hXsLen (mid - initLen)
      initLen sc hInitLo (by omega) (by omega) hScLen rfl hInitStable

/-- Combined tail (`BLK 50 → 60 → 70 → 76`): finishes insertion sort on both halves and merges. -/
private theorem small_tail_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {ptr scPtr : BitVec 64} {xs sc : List (BitVec 32)}
    {len mid initLen : Nat}
    (hLenLo : 2 ≤ len) (hLenHi : len ≤ 32) (hMid : mid = len / 2)
    (hXsLen : xs.length = len) (hScLen : sc.length = len)
    (hScVa : scPtr.toNat + 4 * len ≤ 2 ^ 48)
    (hInitLo : 1 ≤ initLen) (hInitLe : initLen ≤ mid)
    (hInitLeft : StableSortedByKey BitVec.toNat (xs.take initLen) (sc.take initLen))
    (hInitRight : StableSortedByKey BitVec.toNat ((xs.drop mid).take initLen) ((sc.drop mid).take initLen)) :
    BufReaches dq32Pfn symAddr ab tls
      (fun out m' =>
        ∃ ys scFin : List (BitVec 32),
          StableSortedByKey BitVec.toNat xs ys ∧
          scFin.length = len ∧
          out = .ret [] [] ∧
          m' = [.init ptr .full (u32ListBytes ys), .init scPtr .full (u32ListBytes scFin)])
      50
      [ .int .w64 (BitVec.ofNat 64 initLen),
        .int .w64 scPtr,
        .int .w64 ptr,
        .int .w64 (BitVec.ofNat 64 len),
        .int .w64 (BitVec.ofNat 64 mid),
        .int .w64 (BitVec.ofNat 64 (4 * mid)) ]
      []
      [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes sc)] := by
  have h1 := insert_tail_left_buf (symAddr := symAddr) (ab := ab) (tls := tls)
    (ptr := ptr) (scPtr := scPtr) hLenLo hLenHi hMid hXsLen hScLen hInitLo hInitLe hInitLeft
  refine dq32_bufReaches_bind h1
    (fun _ _ _ ⟨_, _, _, _, hOut, _⟩ => by cases hOut) ?_
  rintro nb nvs nrs m₁ ⟨sc1, hSc1Len, hSc1Drop, hLeftStable, hOut1, hM1⟩
  cases hOut1; subst hM1
  have hInitRight1 : StableSortedByKey BitVec.toNat ((xs.drop mid).take initLen) ((sc1.drop mid).take initLen) := by
    rwa [hSc1Drop]
  have h2 := insert_tail_right_buf (symAddr := symAddr) (ab := ab) (tls := tls)
    (ptr := ptr) (scPtr := scPtr) hLenLo hLenHi hMid hXsLen hSc1Len hInitLo (by omega) hInitRight1
  refine dq32_bufReaches_bind h2
    (fun _ _ _ ⟨_, _, _, _, hOut, _⟩ => by cases hOut) ?_
  rintro nb2 nvs2 nrs2 m₂ ⟨sc2, hSc2Len, hSc2Take, hRightStable, hOut2, hM2⟩
  cases hOut2; subst hM2
  have hLeftStable2 : StableSortedByKey BitVec.toNat (xs.take mid) (sc2.take mid) := by
    rwa [hSc2Take]
  have h3 := bimerge_buf (symAddr := symAddr) (ab := ab) (tls := tls)
    (ptr := ptr) (scPtr := scPtr) hLenLo hLenHi hMid hXsLen hSc2Len hScVa hLeftStable2.2.1 hRightStable.2.1
  refine dq32_bufReaches_bind h3
    (fun vals nrs m₃ ⟨hRet, hM3⟩ => by
      cases hRet
      refine ⟨(mergeTagged BitVec.toNat (sc2.take mid) (sc2.drop mid)).map Prod.snd, sc2, ?_, hSc2Len, rfl, hM3⟩
      rw [mergeTagged_snd_eq_stableMerge]
      have hSplit : xs = xs.take mid ++ xs.drop mid := (List.take_append_drop mid xs).symm
      rw [hSplit]
      exact StableSortedByKey.of_stableMerge hLeftStable2 hRightStable)
    (fun _ _ _ _ ⟨hOut, _⟩ => by cases hOut)

/-! ## 4. `w64` Pair Helpers, `copy1_buf` (`BLK 49`), and `sort4_buf` (`BLK 48`) -/

/-- Pack two adjacent `u32` words into a little-endian `u64` word. -/
public def dq32PackU32Pair (lo hi : BitVec 32) : BitVec 64 :=
  lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)

public theorem dq32PackU32Pair_lo (lo hi : BitVec 32) :
    (dq32PackU32Pair lo hi).truncate 32 = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  simp only [dq32PackU32Pair, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have h1 : decide (i < 32) = true := decide_eq_true hiLt
  have h2 : decide (i < 64) = true := decide_eq_true (by omega)
  simp only [h1, h2, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]

private theorem bv32_getLsbD_ge (x : BitVec 32) {k : Nat} (hk : 32 ≤ k) : x.getLsbD k = false := by
  simp only [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hk))

public theorem dq32PackU32Pair_hi (lo hi : BitVec 32) :
    (dq32PackU32Pair lo hi >>> 32).truncate 32 = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  simp only [dq32PackU32Pair, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have h1 : decide (i < 32) = true := decide_eq_true hiLt
  have h2 : decide (32 + i < 32) = false := decide_eq_false (by omega)
  have h3 : decide (32 + i < 64) = true := decide_eq_true (by omega)
  have h4 : decide (i < 64) = true := decide_eq_true (by omega)
  have h5 : 32 + i - 32 = i := by omega
  have hLo : lo.getLsbD (32 + i) = false := bv32_getLsbD_ge lo (by omega)
  simp only [h1, h2, h3, h4, h5, hLo, Bool.true_and, Bool.not_false, Bool.false_or]

private theorem leBytes64_dq32PackU32Pair_byte (lo hi : BitVec 32) (k : Nat) (hk : k < 8) :
    ((dq32PackU32Pair lo hi).extractLsb' (8 * k) 8) =
      if k < 4 then lo.extractLsb' (8 * k) 8 else hi.extractLsb' (8 * (k - 4)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  split
  · next hk4 =>
    simp only [dq32PackU32Pair, BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
    have h1 : decide (i < 8) = true := decide_eq_true hiLt
    have h2 : decide (8 * k + i < 32) = true := decide_eq_true (by omega)
    have h3 : decide (8 * k + i < 64) = true := decide_eq_true (by omega)
    simp only [h1, h2, h3, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
  · next hk4 =>
    simp only [dq32PackU32Pair, BitVec.zeroExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
    have h1 : decide (i < 8) = true := decide_eq_true hiLt
    have h2 : decide (8 * k + i < 32) = false := decide_eq_false (by omega)
    have h3 : decide (8 * k + i < 64) = true := decide_eq_true (by omega)
    have h4 : decide (8 * (k - 4) + i < 64) = true := decide_eq_true (by omega)
    have h5 : 8 * k + i - 32 = 8 * (k - 4) + i := by omega
    have hLo : lo.getLsbD (8 * k + i) = false := bv32_getLsbD_ge lo (by omega)
    simp only [h1, h2, h3, h4, h5, hLo, Bool.true_and, Bool.not_false, Bool.false_or]

private theorem leBytes32_len (v : BitVec 32) : (Arm64.leBytes32 v).length = 4 := rfl

private theorem leBytes64_dq32PackU32Pair (lo hi : BitVec 32) :
    Arm64.leBytes64 (dq32PackU32Pair lo hi) = Arm64.leBytes32 lo ++ Arm64.leBytes32 hi := by
  simp only [Arm64.leBytes64, Arm64.leBytes32, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  refine ⟨leBytes64_dq32PackU32Pair_byte lo hi 0 (by omega),
    leBytes64_dq32PackU32Pair_byte lo hi 1 (by omega),
    leBytes64_dq32PackU32Pair_byte lo hi 2 (by omega),
    leBytes64_dq32PackU32Pair_byte lo hi 3 (by omega),
    leBytes64_dq32PackU32Pair_byte lo hi 4 (by omega),
    leBytes64_dq32PackU32Pair_byte lo hi 5 (by omega),
    leBytes64_dq32PackU32Pair_byte lo hi 6 (by omega),
    leBytes64_dq32PackU32Pair_byte lo hi 7 (by omega)⟩

private theorem u32ListBytes_drop_take_eight (xs : List (BitVec 32)) {i : Nat}
    (hi : i + 1 < xs.length) :
    ((u32ListBytes xs).drop (4 * i)).take 8 =
      Arm64.leBytes32 xs[i] ++ Arm64.leBytes32 xs[i + 1] := by
  have hSplit : xs = xs.take i ++ [xs[i], xs[i + 1]] ++ xs.drop (i + 2) := by
    apply List.ext_getElem
    · simp only [List.length_append, List.length_take, List.length_cons, List.length_nil,
        List.length_drop]; omega
    · intro k hk1 _
      by_cases hk1' : k < i
      · rw [List.getElem_append_left (by simp only [List.length_append, List.length_take,
            List.length_cons, List.length_nil]; omega)]
        rw [List.getElem_append_left (by simp only [List.length_take]; omega)]
        simp only [List.getElem_take]
      · by_cases hk2 : k = i
        · subst k
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_take,
              List.length_cons, List.length_nil]; omega)]
          rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
          have h0 : i - (xs.take i).length = 0 := by simp only [List.length_take]; omega
          simp only [h0, List.getElem_cons_zero]
        · by_cases hk3 : k = i + 1
          · subst k
            rw [List.getElem_append_left (by simp only [List.length_append, List.length_take,
                List.length_cons, List.length_nil]; omega)]
            rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
            have h1 : i + 1 - (xs.take i).length = 1 := by simp only [List.length_take]; omega
            simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]
          · rw [List.getElem_append_right (by simp only [List.length_append, List.length_take,
                List.length_cons, List.length_nil]; omega)]
            simp only [List.getElem_drop, List.length_append, List.length_take,
              List.length_cons, List.length_nil]
            congr 1; omega
  have hPreLen : (u32ListBytes (xs.take i)).length = 4 * i := by
    rw [u32ListBytes_length, List.length_take]; omega
  calc ((u32ListBytes xs).drop (4 * i)).take 8
      = ((u32ListBytes (xs.take i ++ [xs[i], xs[i + 1]] ++ xs.drop (i + 2))).drop (4 * i)).take 8 := by
          rw [← hSplit]
    _ = (((u32ListBytes (xs.take i) ++ u32ListBytes [xs[i], xs[i + 1]]) ++
          u32ListBytes (xs.drop (i + 2))).drop (4 * i)).take 8 := by
          rw [u32ListBytes_append, u32ListBytes_append]
    _ = ((u32ListBytes [xs[i], xs[i + 1]] ++ u32ListBytes (xs.drop (i + 2))).take 8) := by
          rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega),
            List.nil_append, show 4 * i - (u32ListBytes (xs.take i)).length = 0 from by omega,
            List.drop_zero]
    _ = Arm64.leBytes32 xs[i] ++ Arm64.leBytes32 xs[i + 1] := by
          have hPair : u32ListBytes [xs[i], xs[i + 1]] = Arm64.leBytes32 xs[i] ++ Arm64.leBytes32 xs[i + 1] := by
            simp only [u32ListBytes, List.append_nil]
          rw [hPair, List.take_append_of_le_length (by simp only [leBytes32_len, List.length_append]; omega),
            List.take_of_length_le (by simp only [leBytes32_len, List.length_append]; omega)]

/-- Read two adjacent `u32` elements as a single little-endian `u64` from a `u32ListBytes` buffer. -/
public theorem dq32_bufCell_read_u32List_w64_addr (base addr : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 32)) {i : Nat}
    (hAddr : addr = base + BitVec.ofNat 64 (4 * i))
    (hi : i + 1 < xs.length) (hBound : 4 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base dq (u32ListBytes xs)).read addr .w64 =
      some (.int .w64 (dq32PackU32Pair xs[i] xs[i + 1])) := by
  subst hAddr
  simp only [BufCell.read, MemW.bytes, u32ListBytes_length,
    bv64_sub_base_stride_mul base (stride := 4) (i := i) (by omega)]
  split
  · rw [u32ListBytes_drop_take_eight xs hi, ← leBytes64_dq32PackU32Pair, val_decodeLE_w64_leBytes64]
  · next hF => exfalso; exact hF ⟨hBound, by omega⟩

private theorem updateBytes_u32ListBytes_w64 (xs : List (BitVec 32)) {i : Nat}
    (hi : i + 1 < xs.length) (lo hiV : BitVec 32) :
    updateBytes (u32ListBytes xs) (4 * i) (Arm64.leBytes64 (dq32PackU32Pair lo hiV)) =
      u32ListBytes ((xs.set i lo).set (i + 1) hiV) := by
  rw [leBytes64_dq32PackU32Pair]
  have hLen : (u32ListBytes xs).length = 4 * xs.length := u32ListBytes_length xs
  have h1 := updateBytes_u32ListBytes xs (i := i) (by omega) lo
  have h2 := updateBytes_u32ListBytes (xs.set i lo) (i := i + 1) (by simp only [List.length_set]; omega) hiV
  rw [← h2, ← h1]
  let bs := u32ListBytes xs
  let pre := bs.take (4 * i) ++ Arm64.leBytes32 lo
  have hPreLen : pre.length = 4 * (i + 1) := by
    simp only [pre, bs, List.length_append, List.length_take, leBytes32_len, hLen]; omega
  have hTake1 : (pre ++ bs.drop (4 * i + 4)).take (4 * (i + 1)) = pre := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hDrop1 : (pre ++ bs.drop (4 * i + 4)).drop (4 * (i + 1) + 4) = bs.drop (4 * i + 8) := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show 4 * (i + 1) + 4 - pre.length = 4 from by omega, List.drop_drop,
      show 4 * i + 4 + 4 = 4 * i + 8 from by omega]
  change bs.take (4 * i) ++ (Arm64.leBytes32 lo ++ Arm64.leBytes32 hiV) ++
      bs.drop (4 * i + (Arm64.leBytes32 lo ++ Arm64.leBytes32 hiV).length) =
    (pre ++ bs.drop (4 * i + 4)).take (4 * (i + 1)) ++ Arm64.leBytes32 hiV ++
      (pre ++ bs.drop (4 * i + 4)).drop (4 * (i + 1) + (Arm64.leBytes32 hiV).length)
  rw [List.length_append, leBytes32_len, leBytes32_len, show 4 + 4 = 8 from rfl,
    hTake1, hDrop1]
  simp only [pre, List.append_assoc]

/-- Write a packed `u64` pair `(lo, hi)` into two adjacent `u32` slots of a `u32ListBytes` buffer. -/
public theorem dq32_bufCell_write_u32List_w64_addr (base addr : BitVec 64)
    (xs : List (BitVec 32)) {i : Nat} (lo hiV : BitVec 32)
    (hAddr : addr = base + BitVec.ofNat 64 (4 * i))
    (hi : i + 1 < xs.length) (hBound : 4 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base .full (u32ListBytes xs)).write addr .w64 (.int .w64 (dq32PackU32Pair lo hiV)) =
      some [BufCell.init base .full (u32ListBytes ((xs.set i lo).set (i + 1) hiV))] := by
  subst hAddr
  simp only [BufCell.write, MemW.bytes, u32ListBytes_length,
    bv64_sub_base_stride_mul base (stride := 4) (i := i) (by omega)]
  split
  · rw [val_encodeLE_w64, updateBytes_u32ListBytes_w64 xs hi lo hiV]
  · next hF => exfalso; exact hF ⟨trivial, hBound, by omega⟩

/-- Copy 1 element per half (`BLK 49 → BLK 50`) for `2 ≤ len ≤ 7`. -/
private theorem copy1_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {ptr scPtr : BitVec 64} {xs sc : List (BitVec 32)}
    {len mid : Nat}
    (hLenLo : 2 ≤ len) (hLenHi : len ≤ 7) (hMid : mid = len / 2)
    (hXsLen : xs.length = len) (hScLen : sc.length = len) :
    BufReaches dq32Pfn symAddr ab tls
      (fun out m' =>
        ∃ sc1 : List (BitVec 32),
          sc1.length = len ∧
          StableSortedByKey BitVec.toNat (xs.take 1) (sc1.take 1) ∧
          StableSortedByKey BitVec.toNat ((xs.drop mid).take 1) ((sc1.drop mid).take 1) ∧
          out = .jump 50
            [ .int .w64 (BitVec.ofNat 64 1),
              .int .w64 scPtr,
              .int .w64 ptr,
              .int .w64 (BitVec.ofNat 64 len),
              .int .w64 (BitVec.ofNat 64 mid),
              .int .w64 (BitVec.ofNat 64 (4 * mid)) ] [] ∧
          m' = [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes sc1)])
      49
      [ .int .w64 scPtr,
        .int .w64 ptr,
        .int .w64 (BitVec.ofNat 64 len),
        .int .w64 (BitVec.ofNat 64 mid),
        .int .w64 (BitVec.ofNat 64 (4 * mid)) ]
      []
      [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes sc)] := by
  have hXsBound : 4 * xs.length ≤ 2 ^ 64 := by omega
  have hScBound : 4 * sc.length ≤ 2 ^ 64 := by omega
  have hShlMid : BitVec.ofNat 64 mid <<< 2 = BitVec.ofNat 64 (4 * mid) := bv64_ofNat_shl2 (by omega)
  buf_enter
  buf_load 0
  · exact bufCell_read_u32List_addr ptr _ .full xs (i := 0) (by rw [bv64_add_zero]) (by omega) hXsBound
  buf_pure 3
  buf_load 0
  · exact bufCell_read_u32List_addr ptr _ .full xs (i := mid) (by rw [hShlMid]) (by omega) hXsBound
  buf_store 1
  · exact bufCell_write_u32List_addr scPtr _ sc (i := 0) _ (by rw [bv64_add_zero]) (by omega) hScBound
  buf_pure 3
  buf_store 1
  · exact bufCell_write_u32List_addr scPtr _ (sc.set 0 _) (i := mid) _ (by rw [hShlMid])
      (by simp only [List.length_set]; omega) (by simp only [List.length_set]; omega)
  buf_pure 1
  buf_br
  apply BufReaches.done
  let sc1 := (sc.set 0 (xs[0]'(by omega))).set mid (xs[mid]'(by omega))
  refine ⟨sc1, by simp only [sc1, List.length_set, hScLen], ?_, ?_, rfl, rfl⟩
  · have hEq : sc1.take 1 = xs.take 1 := by
      apply List.ext_getElem
      · simp only [sc1, List.length_take, List.length_set, hScLen, hXsLen]
      · intro i hi1 _
        simp only [List.length_take, sc1, List.length_set, hScLen] at hi1
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [List.getElem_take, sc1]
        rw [List.getElem_set_ne (by omega), List.getElem_set_self]
    rw [hEq]
    exact stableSortedByKey_of_lt_two (by simp only [List.length_take, hXsLen]; omega)
  · have hEq : (sc1.drop mid).take 1 = (xs.drop mid).take 1 := by
      apply List.ext_getElem
      · simp only [sc1, List.length_take, List.length_drop, List.length_set, hScLen, hXsLen]
      · intro i hi1 _
        simp only [List.length_take, List.length_drop, sc1, List.length_set, hScLen] at hi1
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, sc1, List.getElem_set_self]
    rw [hEq]
    exact stableSortedByKey_of_lt_two (by simp only [List.length_take, List.length_drop, hXsLen]; omega)

private def get4U32 (a0 a1 a2 a3 : BitVec 32) (i : Nat) : BitVec 32 :=
  match i with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3

private theorem getElem_add_eq_get4U32 (xs : List (BitVec 32)) {baseIdx i : Nat}
    (hi : i < 4) (hb : baseIdx + 4 ≤ xs.length) :
    xs[baseIdx + i]'(by omega) =
      get4U32 (xs[baseIdx]'(by omega)) (xs[baseIdx + 1]'(by omega))
        (xs[baseIdx + 2]'(by omega)) (xs[baseIdx + 3]'(by omega)) i := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl

private theorem bufCell_read_u32List_idx (base addr : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 32)) (baseIdx : Nat) (idx : BitVec 64)
    (hAddr : addr = base + BitVec.ofNat 64 (4 * baseIdx) + (idx <<< 2))
    (hIdx : idx.toNat < 4) (hb : baseIdx + 4 ≤ xs.length) (hBound : 4 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base dq (u32ListBytes xs)).read addr .w32 =
      some (.int .w32 (get4U32 (xs[baseIdx]'(by omega)) (xs[baseIdx + 1]'(by omega))
        (xs[baseIdx + 2]'(by omega)) (xs[baseIdx + 3]'(by omega)) idx.toNat)) := by
  rw [← getElem_add_eq_get4U32 xs hIdx hb]
  apply bufCell_read_u32List_addr base addr dq xs (i := baseIdx + idx.toNat) _ (by omega) hBound
  rw [hAddr]
  have h1 : idx <<< 2 = BitVec.ofNat 64 (4 * idx.toNat) := by
    have hidxEq : BitVec.ofNat 64 idx.toNat = idx :=
      BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt idx.isLt)
    calc idx <<< 2
        = BitVec.ofNat 64 idx.toNat <<< 2 := by rw [hidxEq]
      _ = BitVec.ofNat 64 (4 * idx.toNat) := bv64_ofNat_shl2 (by omega)
  rw [h1, bv64_add_two_mul4]

private theorem bufCell_read_u32List_idx0 (base addr : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 32)) (idx : BitVec 64)
    (hAddr : addr = base + (idx <<< 2))
    (hIdx : idx.toNat < 4) (hb : 4 ≤ xs.length) (hBound : 4 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base dq (u32ListBytes xs)).read addr .w32 =
      some (.int .w32 (get4U32 (xs[0]'(by omega)) (xs[1]'(by omega))
        (xs[2]'(by omega)) (xs[3]'(by omega)) idx.toNat)) := by
  apply bufCell_read_u32List_idx base addr dq xs 0 idx _ hIdx (by omega) hBound
  rw [hAddr, show 4 * 0 = 0 from rfl, bv64_add_zero]

private theorem bv32_max_swap (a b : BitVec 32) :
    (if a.ult b = true then b else a) = (if b.ult a = true then a else b) := by
  by_cases h1 : a.toNat < b.toNat
  · have h2 : ¬ (b.toNat < a.toNat) := by omega
    rw [bv32_ult_eq_decide, bv32_ult_eq_decide, decide_eq_true h1, decide_eq_false h2]; rfl
  · by_cases h2 : b.toNat < a.toNat
    · rw [bv32_ult_eq_decide, bv32_ult_eq_decide, decide_eq_false h1, decide_eq_true h2]; rfl
    · have heq : a = b := BitVec.eq_of_toNat_eq (by omega)
      subst heq; rfl

private theorem bv32_ule_eq_not_ult (a b : BitVec 32) :
    a.ule b = !(b.ult a) := by
  rw [bv32_ule_eq_decide, bv32_ult_eq_decide]
  by_cases h : b.toNat < a.toNat
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

private theorem bv64_ite_toNat (c : Prop) [Decidable c] (x y : BitVec 64) :
    (if c then x else y).toNat = if c then x.toNat else y.toNat := by
  split <;> rfl

private theorem bv32_sort4_i01_hi (a0 a1 : BitVec 32) :
    ((if a1.ult a0 = true then (0#32 : BitVec 32) else 1#32).zeroExtend 64).toNat =
      if (!decide (a1.toNat < a0.toNat)) = true then 1 else 0 := by
  rw [bv32_ult_eq_decide]
  cases decide (a1.toNat < a0.toNat) <;> decide

private theorem bv32_sort4_i01_lo (a0 a1 : BitVec 32) :
    ((if a0.ule a1 = true then (0#32 : BitVec 32) else 1#32).zeroExtend 64).toNat =
      if decide (a1.toNat < a0.toNat) = true then 1 else 0 := by
  rw [bv32_ule_eq_not_ult, bv32_ult_eq_decide]
  cases decide (a1.toNat < a0.toNat) <;> decide

private theorem bv32_sort4_i23_hi (a2 a3 : BitVec 32) :
    (if a3.ult a2 = true then (2#64 : BitVec 64) else 3#64).toNat =
      if (!decide (a3.toNat < a2.toNat)) = true then 3 else 2 := by
  rw [bv32_ult_eq_decide]
  cases decide (a3.toNat < a2.toNat) <;> decide

private theorem bv32_sort4_i23_lo (a2 a3 : BitVec 32) :
    (if a2.ule a3 = true then (2#64 : BitVec 64) else 3#64).toNat =
      if decide (a3.toNat < a2.toNat) = true then 3 else 2 := by
  rw [bv32_ule_eq_not_ult, bv32_ult_eq_decide]
  cases decide (a3.toNat < a2.toNat) <;> decide

private theorem sort4_bv32_eq (a0 a1 a2 a3 : BitVec 32) :
    let g := get4U32 a0 a1 a2 a3
    let i_hi01 : BitVec 64 := (if a1.ult a0 = true then 0#32 else 1#32).zeroExtend 64
    let i_lo01 : BitVec 64 := (if a0.ule a1 = true then 0#32 else 1#32).zeroExtend 64
    let i_hi23 : BitVec 64 := if a3.ult a2 = true then 2#64 else 3#64
    let i_lo23 : BitVec 64 := if a2.ule a3 = true then 2#64 else 3#64
    let p1 := g i_hi01.toNat
    let p3 := g i_hi23.toNat
    let p0 := g i_lo01.toNat
    let p2 := g i_lo23.toNat
    let i_x4 : BitVec 64 := if p3.ult p1 = true then i_lo23 else i_hi01
    let s3 : BitVec 32 := if p1.ult p3 = true then p3 else p1
    let s0 : BitVec 32 := if p2.ult p0 = true then p2 else p0
    let i_m1 : BitVec 64 := if p2.ult p0 = true then i_lo01 else i_x4
    let i_x8 : BitVec 64 := if p2.ult p0 = true then i_hi01 else i_lo23
    let i_m2 : BitVec 64 := if p3.ult p1 = true then i_hi23 else i_x8
    let m1 := g i_m1.toNat
    let m2 := g i_m2.toNat
    let s1 : BitVec 32 := if m2.ult m1 = true then m2 else m1
    let s2 : BitVec 32 := if m1.ult m2 = true then m2 else m1
    [s0, s1, s2, s3] = sort4NetIdx BitVec.toNat a0 a1 a2 a3 := by
  intro g i_hi01 i_lo01 i_hi23 i_lo23 p1 p3 p0 p2 i_x4 s3 s0 i_m1 i_x8 i_m2 m1 m2 s1 s2
  have hs3 : s3 = if p3.ult p1 = true then p1 else p3 := bv32_max_swap p1 p3
  have hs2 : s2 = if m2.ult m1 = true then m1 else m2 := bv32_max_swap m1 m2
  rw [hs3, hs2]
  have hm1 : i_m1.toNat =
      if p2.ult p0 = true then i_lo01.toNat
      else if p3.ult p1 = true then i_lo23.toNat else i_hi01.toNat := by
    simp only [i_m1, i_x4, bv64_ite_toNat]
  have hm2 : i_m2.toNat =
      if p3.ult p1 = true then i_hi23.toNat
      else if p2.ult p0 = true then i_hi01.toNat else i_lo23.toNat := by
    simp only [i_m2, i_x8, bv64_ite_toNat]
  dsimp only [s0, s1, m1, m2]
  simp only [hm1, hm2]
  dsimp only [p0, p1, p2, p3, i_hi01, i_lo01, i_hi23, i_lo23, sort4NetIdx]
  simp only [bv32_sort4_i01_hi, bv32_sort4_i01_lo, bv32_sort4_i23_hi, bv32_sort4_i23_lo]
  simp only [bv32_ult_eq_decide]
  rfl

/-- Dual 4-element stable sorting network (`BLK 48 → BLK 50`) for `8 ≤ len ≤ 15`. -/
private theorem sort4_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {ptr scPtr : BitVec 64} {xs sc : List (BitVec 32)}
    {len mid : Nat}
    (hLenLo : 8 ≤ len) (hLenHi : len ≤ 15) (hMid : mid = len / 2)
    (hXsLen : xs.length = len) (hScLen : sc.length = len) :
    BufReaches dq32Pfn symAddr ab tls
      (fun out m' =>
        ∃ sc1 : List (BitVec 32),
          sc1.length = len ∧
          StableSortedByKey BitVec.toNat (xs.take 4) (sc1.take 4) ∧
          StableSortedByKey BitVec.toNat ((xs.drop mid).take 4) ((sc1.drop mid).take 4) ∧
          out = .jump 50
            [ .int .w64 (BitVec.ofNat 64 4),
              .int .w64 scPtr,
              .int .w64 ptr,
              .int .w64 (BitVec.ofNat 64 len),
              .int .w64 (BitVec.ofNat 64 mid),
              .int .w64 (BitVec.ofNat 64 (4 * mid)) ] [] ∧
          m' = [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes sc1)])
      48
      [ .int .w64 scPtr,
        .int .w64 ptr,
        .int .w64 (BitVec.ofNat 64 len),
        .int .w64 (BitVec.ofNat 64 mid),
        .int .w64 (BitVec.ofNat 64 (4 * mid)) ]
      []
      [.init ptr .full (u32ListBytes xs), .init scPtr .full (u32ListBytes sc)] := by
  have hXsBound : 4 * xs.length ≤ 2 ^ 64 := by omega
  have hScBound : 4 * sc.length ≤ 2 ^ 64 := by omega
  have hMid4 : mid + 4 ≤ xs.length := by omega
  have h4Le : 4 ≤ xs.length := by omega
  have hB2Addr : ptr + BitVec.ofNat 64 (4 * mid) + 8#64 = ptr + BitVec.ofNat 64 (4 * (mid + 2)) := by
    have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 (4 * 2) := rfl
    rw [h8, bv64_add_two_mul4]
  have hA2Addr : ptr + 8#64 = ptr + BitVec.ofNat 64 (4 * 2) := rfl
  have hScMid2Addr : scPtr + BitVec.ofNat 64 (4 * mid) + 8#64 =
      scPtr + BitVec.ofNat 64 (4 * (mid + 2)) := by
    have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 (4 * 2) := rfl
    rw [h8, bv64_add_two_mul4]
  have hIdxLt01 : ∀ b : Bool, ((if b = true then (0#32 : BitVec 32) else 1#32).zeroExtend 64).toNat < 4 := by
    intro b; cases b <;> decide
  have hIdxLt23 : ∀ b : Bool, (if b = true then (2#64 : BitVec 64) else 3#64).toNat < 4 := by
    intro b; cases b <;> decide
  have hIdxLtIf : ∀ (b : Bool) (x y : BitVec 64), x.toNat < 4 → y.toNat < 4 →
      (if b = true then x else y).toNat < 4 := by
    intro b x y hx hy; cases b <;> assumption
  buf_enter
  buf_pure 2
  buf_load 0
  · exact dq32_bufCell_read_u32List_w64_addr ptr _ .full xs (i := mid) rfl (by omega) hXsBound
  buf_pure 6
  buf_load 0
  · exact dq32_bufCell_read_u32List_w64_addr ptr _ .full xs (i := mid + 2) hB2Addr (by omega) hXsBound
  buf_pure 4
  buf_load 0
  · exact dq32_bufCell_read_u32List_w64_addr ptr _ .full xs (i := 0) (by rw [bv64_add_zero]) (by omega) hXsBound
  buf_pure 24
  rw [dq32PackU32Pair_lo, dq32PackU32Pair_hi, dq32PackU32Pair_lo, dq32PackU32Pair_hi,
    dq32PackU32Pair_lo, dq32PackU32Pair_hi]
  buf_load 0
  · exact bufCell_read_u32List_idx ptr _ .full xs mid _ rfl (hIdxLt01 _) hMid4 hXsBound
  buf_pure 3
  buf_load 0
  · exact bufCell_read_u32List_idx ptr _ .full xs mid _ rfl (hIdxLt23 _) hMid4 hXsBound
  buf_pure 4
  buf_load 0
  · exact bufCell_read_u32List_idx ptr _ .full xs mid _ rfl (hIdxLt01 _) hMid4 hXsBound
  buf_pure 3
  buf_load 0
  · exact bufCell_read_u32List_idx ptr _ .full xs mid _ rfl (hIdxLt23 _) hMid4 hXsBound
  buf_pure 14
  buf_load 0
  · exact dq32_bufCell_read_u32List_w64_addr ptr _ .full xs (i := 2) hA2Addr (by omega) hXsBound
  buf_pure 26
  rw [dq32PackU32Pair_lo, dq32PackU32Pair_hi]
  buf_load 0
  · exact bufCell_read_u32List_idx0 ptr _ .full xs _ rfl (hIdxLt01 _) h4Le hXsBound
  buf_pure 3
  buf_load 0
  · exact bufCell_read_u32List_idx0 ptr _ .full xs _ rfl (hIdxLt23 _) h4Le hXsBound
  buf_pure 4
  buf_load 0
  · exact bufCell_read_u32List_idx0 ptr _ .full xs _ rfl (hIdxLt01 _) h4Le hXsBound
  buf_pure 3
  buf_load 0
  · exact bufCell_read_u32List_idx0 ptr _ .full xs _ rfl (hIdxLt23 _) h4Le hXsBound
  buf_pure 13
  buf_load 0
  · exact bufCell_read_u32List_idx0 ptr _ .full xs _ rfl
      (hIdxLtIf _ _ _ (hIdxLt01 _) (hIdxLtIf _ _ _ (hIdxLt23 _) (hIdxLt01 _))) h4Le hXsBound
  buf_pure 3
  buf_load 0
  · exact bufCell_read_u32List_idx ptr _ .full xs mid _ rfl
      (hIdxLtIf _ _ _ (hIdxLt01 _) (hIdxLtIf _ _ _ (hIdxLt23 _) (hIdxLt01 _))) hMid4 hXsBound
  buf_pure 5
  buf_load 0
  · exact bufCell_read_u32List_idx ptr _ .full xs mid _ rfl
      (hIdxLtIf _ _ _ (hIdxLt23 _) (hIdxLtIf _ _ _ (hIdxLt01 _) (hIdxLt23 _))) hMid4 hXsBound
  buf_store 1
  · exact bufCell_write_u32List_addr scPtr _ sc (i := 0) _ (by rw [bv64_add_zero]) (by omega) hScBound
  buf_pure 3
  buf_load 0
  · exact bufCell_read_u32List_idx0 ptr _ .full xs _ rfl
      (hIdxLtIf _ _ _ (hIdxLt23 _) (hIdxLtIf _ _ _ (hIdxLt01 _) (hIdxLt23 _))) h4Le hXsBound
  buf_pure 2
  buf_store 1
  · exact bufCell_write_u32List_addr scPtr _ _ (i := 3) _ rfl
      (by simp only [List.length_set]; omega) (by simp only [List.length_set]; omega)
  buf_pure 11
  buf_store 1
  · exact dq32_bufCell_write_u32List_w64_addr scPtr _ _ (i := 1) _ _ rfl
      (by simp only [List.length_set]; omega) (by simp only [List.length_set]; omega)
  buf_pure 10
  buf_store 1
  · exact dq32_bufCell_write_u32List_w64_addr scPtr _ _ (i := mid) _ _ rfl
      (by simp only [List.length_set]; omega) (by simp only [List.length_set]; omega)
  buf_pure 5
  buf_store 1
  · exact dq32_bufCell_write_u32List_w64_addr scPtr _ _ (i := mid + 2) _ _ hScMid2Addr
      (by simp only [List.length_set]; omega) (by simp only [List.length_set]; omega)
  buf_pure 1
  buf_br
  apply BufReaches.done
  refine ⟨_, by simp only [List.length_set, hScLen], ?_, ?_, rfl, rfl⟩
  · have hXs4 : xs.take 4 = [xs[0]'(by omega), xs[1]'(by omega), xs[2]'(by omega), xs[3]'(by omega)] := by
      apply List.ext_getElem
      · simp only [List.length_take, hXsLen, List.length_cons, List.length_nil]; omega
      · intro i hi1 _
        simp only [List.length_take, hXsLen] at hi1
        simp only [List.getElem_take]
        match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
    have hEqL := sort4_bv32_eq (xs[0]'(by omega)) (xs[1]'(by omega)) (xs[2]'(by omega)) (xs[3]'(by omega))
    have hTake4 : ∀ (s0 s1 s2 s3 r0 r1 r2 r3 : BitVec 32),
        ((((((((sc.set 0 s0).set 3 s3).set 1 s1).set 2 s2).set mid r0).set (mid + 1) r1).set
          (mid + 2) r2).set (mid + 3) r3).take 4 = [s0, s1, s2, s3] := by
      intro s0 s1 s2 s3 r0 r1 r2 r3
      apply List.ext_getElem
      · simp only [List.length_take, List.length_set, hScLen, List.length_cons, List.length_nil]; omega
      · intro i hi1 _
        simp only [List.length_take, List.length_set, hScLen] at hi1
        simp only [List.getElem_take]
        match i with
        | 0 =>
          rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_set_ne (by omega), List.getElem_set_self]; rfl
        | 1 =>
          rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_set_ne (by omega), List.getElem_set_self]; rfl
        | 2 =>
          rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_set_self]; rfl
        | 3 =>
          rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_set_self]; rfl
    rw [hXs4, hTake4, hEqL]
    exact StableSortedByKey.of_sort4NetIdx _ _ _ _
  · have hXsR4 : (xs.drop mid).take 4 =
        [xs[mid]'(by omega), xs[mid + 1]'(by omega), xs[mid + 2]'(by omega), xs[mid + 3]'(by omega)] := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop, hXsLen, List.length_cons, List.length_nil]; omega
      · intro i hi1 _
        simp only [List.length_take, List.length_drop, hXsLen] at hi1
        simp only [List.getElem_take, List.getElem_drop]
        match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
    have hEqR := sort4_bv32_eq (xs[mid]'(by omega)) (xs[mid + 1]'(by omega))
      (xs[mid + 2]'(by omega)) (xs[mid + 3]'(by omega))
    have hTakeR4 : ∀ (s0 s1 s2 s3 r0 r1 r2 r3 : BitVec 32),
        (((((((((sc.set 0 s0).set 3 s3).set 1 s1).set 2 s2).set mid r0).set (mid + 1) r1).set
          (mid + 2) r2).set (mid + 3) r3).drop mid).take 4 = [r0, r1, r2, r3] := by
      intro s0 s1 s2 s3 r0 r1 r2 r3
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop, List.length_set, hScLen,
          List.length_cons, List.length_nil]; omega
      · intro i hi1 _
        simp only [List.length_take, List.length_drop, List.length_set, hScLen] at hi1
        simp only [List.getElem_take, List.getElem_drop]
        match i with
        | 0 =>
          simp only [Nat.add_zero]
          rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_set_ne (by omega), List.getElem_set_self]; rfl
        | 1 =>
          rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_set_self]; rfl
        | 2 =>
          rw [List.getElem_set_ne (by omega), List.getElem_set_self]; rfl
        | 3 =>
          rw [List.getElem_set_self]; rfl
    rw [hXsR4, hTakeR4, hEqR]
    exact StableSortedByKey.of_sort4NetIdx _ _ _ _

/-! ## 5. Top-Level Small-Slice Theorem (`BLK 1..4, 47..76`) -/

private theorem elimUninit_wpBlockTerm_of_step {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {b : BlockId} {vs : List Val} {blk : V4Block}
    (hBlk : fn.blocks[b]? = some blk)
    (hElim : AtomSep.IPM.ElimUninit
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        blk.ops vs.reverse fun env' =>
          wpTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext b
            (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab
              post tailPost onExit)
            post tailPost blk.term env')) :
    AtomSep.IPM.ElimUninit
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab
        post tailPost onExit b vs) := by
  have hEq := wpBlockTerm_eq_step (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
    ext cfg fn ab post tailPost onExit b vs
  rw [hEq]
  simp only [wpBlockStep, hBlk]
  rw [V4Arch.emitLeak_erased]
  change AtomSep.IPM.ElimUninit (emp ∗ _)
  rw [emp_sepConj]
  exact hElim

private def opsHaveLeadingLoad : List Op → Bool
  | .load _ _ :: _ => true
  | .pure _ _ :: rest => opsHaveLeadingLoad rest
  | _ => false

private def opsAllPure : List Op → Bool
  | [] => true
  | .pure _ _ :: rest => opsAllPure rest
  | _ => false

private theorem elimUninit_wpOps_of_leadingLoad {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {k : List Val → SepProp}
    (ops : List Op) (env : List Val) (h : opsHaveLeadingLoad ops = true) :
    AtomSep.IPM.ElimUninit
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit ops env k) := by
  cases ops with
  | nil => cases h
  | cons op rest =>
    cases op with
    | load _ _ => exact instElimUninitArm64MidWpOpsLoad _ _ _ _ _ _ _ _ _ _
    | pure _ _ =>
      exact @instElimUninitArm64MidWpOpsPure _ _ _ _ _ _ _ _ _ _
        (elimUninit_wpOps_of_leadingLoad rest _ h)
    | _ => cases h

private theorem elimUninit_wpOps_of_allPure {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {k : List Val → SepProp}
    (hK : ∀ env', AtomSep.IPM.ElimUninit (k env'))
    (ops : List Op) (env : List Val) (h : opsAllPure ops = true) :
    AtomSep.IPM.ElimUninit
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit ops env k) := by
  cases ops with
  | nil => exact hK env
  | cons op rest =>
    cases op with
    | pure _ _ =>
      exact @instElimUninitArm64MidWpOpsPure _ _ _ _ _ _ _ _ _ _
        (elimUninit_wpOps_of_allPure hK rest _ h)
    | _ => cases h

private theorem elimUninit_wpTerm_condBr {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {blkId : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {condVar : VarId} {tb : BlockId} {tArgs : List VarId} {eb : BlockId} {eArgs : List VarId}
    {env : List Val}
    (hCond : ∃ b : Bool, envGet env condVar = .bool b)
    (hT : AtomSep.IPM.ElimUninit (jump tb (envGetList env tArgs)))
    (hE : AtomSep.IPM.ElimUninit (jump eb (envGetList env eArgs))) :
    AtomSep.IPM.ElimUninit (wpTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext
      blkId jump post tailPost (.condBr condVar tb tArgs eb eArgs) env) := by
  rcases hCond with ⟨b, hb⟩
  simp only [wpTerm, hb, Val.asBool]
  rw [V4Arch.emitLeak_erased]
  change AtomSep.IPM.ElimUninit (emp ∗ _)
  rw [emp_sepConj]
  cases b
  · simpa only [Bool.false_eq_true, ↓reduceIte] using hE
  · simpa only [↓reduceIte] using hT

private theorem dq32_elimUninit_blk_load {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {b : BlockId} {vs : List Val}
    (h48 : b = 48 ∨ b = 49 ∨ b = 55 ∨ b = 65 ∨ b = 71) :
    AtomSep.IPM.ElimUninit
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit b vs) := by
  rcases h48 with rfl | rfl | rfl | rfl | rfl
  · exact elimUninit_wpBlockTerm_of_step (b := 48) (blk := driftQuicksortU32_l2.blocks[48]'(by decide)) rfl
      (elimUninit_wpOps_of_leadingLoad _ _ (by decide))
  · exact elimUninit_wpBlockTerm_of_step (b := 49) (blk := driftQuicksortU32_l2.blocks[49]'(by decide)) rfl
      (elimUninit_wpOps_of_leadingLoad _ _ (by decide))
  · exact elimUninit_wpBlockTerm_of_step (b := 55) (blk := driftQuicksortU32_l2.blocks[55]'(by decide)) rfl
      (elimUninit_wpOps_of_leadingLoad _ _ (by decide))
  · exact elimUninit_wpBlockTerm_of_step (b := 65) (blk := driftQuicksortU32_l2.blocks[65]'(by decide)) rfl
      (elimUninit_wpOps_of_leadingLoad _ _ (by decide))
  · exact elimUninit_wpBlockTerm_of_step (b := 71) (blk := driftQuicksortU32_l2.blocks[71]'(by decide)) rfl
      (elimUninit_wpOps_of_leadingLoad _ _ (by decide))

private theorem dq32_elimUninit_blk50 {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (v0 v1 v2 v3 v4 v5 : BitVec 64) :
    AtomSep.IPM.ElimUninit
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 50
        [.int .w64 v0, .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4, .int .w64 v5]) := by
  have h70 : ∀ a, AtomSep.IPM.ElimUninit
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 70 a) := fun a =>
    elimUninit_wpBlockTerm_of_step (b := 70) (blk := driftQuicksortU32_l2.blocks[70]'(by decide)) rfl
      (elimUninit_wpOps_of_allPure (fun _ =>
        dq32_elimUninit_blk_load (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) _ _ (by decide))
  have h61 : ∀ a, AtomSep.IPM.ElimUninit
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 61 a) := fun a =>
    elimUninit_wpBlockTerm_of_step (b := 61) (blk := driftQuicksortU32_l2.blocks[61]'(by decide)) rfl
      (elimUninit_wpOps_of_allPure (fun _ =>
        dq32_elimUninit_blk_load (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) _ _ (by decide))
  have h60 : ∀ w0 w1 w2 w3 w4 w5 w6 : BitVec 64, AtomSep.IPM.ElimUninit
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 60
        [.int .w64 w0, .int .w64 w1, .int .w64 w2, .int .w64 w3, .int .w64 w4, .int .w64 w5, .int .w64 w6]) :=
    fun w0 w1 w2 w3 w4 w5 w6 => by
      refine elimUninit_wpBlockTerm_of_step (b := 60) (blk := driftQuicksortU32_l2.blocks[60]'(by decide)) rfl ?_
      refine @instElimUninitArm64MidWpOpsPure _ _ _ _ _ _ _ _ _ _ ?_
      refine @instElimUninitArm64MidWpOpsPure _ _ _ _ _ _ _ _ _ _ ?_
      exact elimUninit_wpTerm_condBr (post := post) (tailPost := tailPost)
        ⟨_, rfl⟩ (h70 _) (h61 _)
  have h51 : ∀ a, AtomSep.IPM.ElimUninit
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 51 a) := fun a =>
    elimUninit_wpBlockTerm_of_step (b := 51) (blk := driftQuicksortU32_l2.blocks[51]'(by decide)) rfl
      (elimUninit_wpOps_of_allPure (fun _ =>
        dq32_elimUninit_blk_load (Or.inr (Or.inr (Or.inl rfl)))) _ _ (by decide))
  refine elimUninit_wpBlockTerm_of_step (b := 50) (blk := driftQuicksortU32_l2.blocks[50]'(by decide)) rfl ?_
  refine @instElimUninitArm64MidWpOpsPure _ _ _ _ _ _ _ _ _ _ ?_
  refine @instElimUninitArm64MidWpOpsPure _ _ _ _ _ _ _ _ _ _ ?_
  exact elimUninit_wpTerm_condBr (post := post) (tailPost := tailPost)
    ⟨_, rfl⟩ (h60 _ _ _ _ _ _ _) (h51 _)

private theorem ptsTo_u32List_append_eq (base : BitVec 64) (dq : Dfrac) (a b : List (BitVec 32))
    (hBound : 4 * (a.length + b.length) ≤ 2 ^ 64) :
    ptsTo base dq (u32ListBytes (a ++ b)) =
      (ptsTo base dq (u32ListBytes a) ∗ ptsTo (base + BitVec.ofNat 64 (4 * a.length)) dq (u32ListBytes b)) := by
  rw [u32ListBytes_append, ptsTo_append (by rw [u32ListBytes_length, u32ListBytes_length]; omega),
    u32ListBytes_length]

set_option maxHeartbeats 800000 in
/-- Small-slice proof (`BLK 1..4, 47..76`) for `len ≤ 32`.
Requires only `sort8_stable` (`sym 2, cc 15`); no `median3_rec`, `memcpy`, or `drift::sort`. -/
public theorem driftQuicksortU32_small_wp {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {d scLen : Nat} {ptr scPtr : BitVec 64} {xs : List (BitVec 32)} {F : SepProp}
    [∀ vs, AtomSep.IPM.ElimBupd (post vs)]
    [∀ vs, AtomSep.IPM.ElimBupd (tailPost vs)]
    (hSort8None : P.fns 2 = none)
    (hSort8 : ∀ (dq : Dfrac) (sub : List (BitVec 32)),
      ext.calls 2 15 (V4CallSpec.ofCallSpecExact 15 3 0 (sort8StableU32Spec dq sub)))
    (hLen : xs.length ≤ 32)
    (hScCap : 2 ≤ xs.length → xs.length + 16 ≤ scLen)
    (hScBound : 4 * scLen ≤ 2 ^ 63)
    (hPost : ∀ ys : List (BitVec 32), StableSortedByKey BitVec.toNat xs ys →
      (ptsTo ptr .full (u32ListBytes ys) ∗ ptsToUninit scPtr (4 * scLen) ∗
        ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F) ⊢ post []) :
    (ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit scPtr (4 * scLen) ∗
      ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F) ⊢
    wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
      driftQuicksortU32_l2 ab post tailPost onExit 1
      [.int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length)] := by
  let len := xs.length
  have hXsLen : xs.length = len := rfl
  -- BLK 1: check len < 2
  prog_steps
  prog_branch
  · next hLt2 =>
    have hLenLt2 : len < 2 := by
      have h := bv64_ult_ofNat_iff (a := len) (b := 2) (by omega) (by omega)
      rw [h] at hLt2; exact of_decide_eq_true hLt2
    -- BLK 76: ret []
    prog_steps
    exact hPost xs (stableSortedByKey_of_lt_two (by omega))
  · next hGe2 =>
    have hLenLo : 2 ≤ len := by
      have h := bv64_ult_ofNat_iff (a := len) (b := 2) (by omega) (by omega)
      rw [h] at hGe2
      have : ¬ (len < 2) := fun hc => hGe2 (decide_eq_true hc)
      omega
    have hCap : len + 16 ≤ scLen := hScCap hLenLo
    -- BLK 2: load scratchCap from [ab 0 + 16], check scratchCap < len + 16
    prog_steps
    have hAdd16 : BitVec.ofNat 64 len + 16#64 = BitVec.ofNat 64 (len + 16) := by
      rw [BitVec.ofNat_add]
    rw [hAdd16]
    have hNotPanic : (BitVec.ofNat 64 scLen).ult (BitVec.ofNat 64 (len + 16)) = false := by
      rw [bv64_ult_ofNat_iff (by omega) (by omega), decide_eq_false (by omega)]
    rw [hNotPanic]
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- BLK 3: compute mid = len / 2, midB = 4 * mid; branch len ≤ 15 vs 16 ≤ len ≤ 32
    let mid := len / 2
    have hMid : mid = len / 2 := rfl
    have hLshr : BitVec.ofNat 64 len >>> 1 = BitVec.ofNat 64 mid := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    have hShlMid : BitVec.ofNat 64 mid <<< 2 = BitVec.ofNat 64 (4 * mid) := bv64_ofNat_shl2 (by omega)
    -- Helper to finish from BLK 50 with materialized sc (length = len)
    have hFinish50 : ∀ (initLen : Nat) (sc : List (BitVec 32)),
        1 ≤ initLen → initLen ≤ mid →
        sc.length = len →
        StableSortedByKey BitVec.toNat (xs.take initLen) (sc.take initLen) →
        StableSortedByKey BitVec.toNat ((xs.drop mid).take initLen) ((sc.drop mid).take initLen) →
        (ptsTo ptr .full (u32ListBytes xs) ∗ ptsTo scPtr .full (u32ListBytes sc) ∗
          ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
          ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          driftQuicksortU32_l2 ab post tailPost onExit 50
          [ .int .w64 (BitVec.ofNat 64 initLen),
            .int .w64 scPtr,
            .int .w64 ptr,
            .int .w64 (BitVec.ofNat 64 len),
            .int .w64 (BitVec.ofNat 64 mid),
            .int .w64 (BitVec.ofNat 64 (4 * mid)) ] := by
      intro initLen sc hInitLo hInitLe hScLen hInitL hInitR
      apply Entails.trans (sepConj_mono Entails.rfl (sepConj_mono
        (extract_pers (ptsTo_u32List_va_addr_bound scPtr .full sc (by omega))) Entails.rfl))
      apply Entails.trans (by sep_perm :
        _ ⊢ ⌜scPtr.toNat + 4 * sc.length ≤ USER_VA_LIMIT⌝ ∗
          (ptsTo ptr .full (u32ListBytes xs) ∗ ptsTo scPtr .full (u32ListBytes sc) ∗
            ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
            ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F))
      apply pure_sepConj_elim_left; intro hScVaRaw
      have hScVa : scPtr.toNat + 4 * len ≤ 2 ^ 48 := by
        simp only [USER_VA_LIMIT, hScLen] at hScVaRaw; omega
      have hBuf := small_tail_buf (symAddr := ext.symAddr) (ab := ab) (tls := cfg.tlsBase)
        (ptr := ptr) (scPtr := scPtr) hLenLo hLen hMid hXsLen hScLen hScVa hInitLo hInitLe hInitL hInitR
      have hLift := dq32_wpBlockTerm_of_bufReaches_empty (P := P) (ext := ext) (cfg := cfg)
        (onExit := onExit) (d := d) (fn := driftQuicksortU32_l2) (ab := ab)
        (post := post) (tailPost := tailPost)
        (F := ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
          ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F)
        hBuf
        (fun _ _ _ _ ⟨_, _, _, _, hOut, _⟩ => by cases hOut)
        (fun vals nrs m' ⟨ys, scFin, hStable, hScFinLen, hOut, hM⟩ => by
          cases hOut; subst hM
          simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
          have hUn : ptsTo scPtr .full (u32ListBytes scFin) ⊢ |==> ptsToUninit scPtr (4 * len) := by
            have h := ptsTo_u32List_to_uninit scPtr scFin
            rwa [hScFinLen] at h
          apply Entails.trans (sepConj_mono (sepConj_mono Entails.rfl hUn) Entails.rfl)
          apply Entails.trans (sepConj_mono (bupd_frame_l _ _) Entails.rfl)
          apply Entails.trans (bupd_frame_r _ _)
          have hEB : (|==> post []) ⊢ post [] := @AtomSep.IPM.ElimBupd.elim_bupd SepProp _ (post []) _
          apply Entails.trans (bupd_mono ?_) hEB
          apply Entails.trans (by
              rw [show 4 * (scLen - len) = 4 * scLen - 4 * len from by omega]; sep_perm :
              ((ptsTo ptr .full (u32ListBytes ys) ∗ ptsToUninit scPtr (4 * len)) ∗
                (ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
                  ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F)) ⊢
              ptsTo ptr .full (u32ListBytes ys) ∗
                (ptsToUninit scPtr (4 * len) ∗ ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * scLen - 4 * len)) ∗
                ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F)
          apply Entails.trans (sepConj_mono Entails.rfl (sepConj_mono
            (ptsToUninit_merge_ent scPtr (4 * len) (4 * scLen) (by omega) (by omega)) Entails.rfl))
          exact hPost ys hStable)
      apply Entails.trans _ hLift
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
      sep_perm
    -- Step BLK 3
    prog_steps
    rw [hLshr, hShlMid]
    prog_branch
    · next hLe15 =>
      have hLenLe15 : len ≤ 15 := by
        have h := bv64_ule_ofNat_iff (a := len) (b := 15) (by omega) (by omega)
        rw [h] at hLe15; exact of_decide_eq_true hLe15
      -- BLK 47: len ≤ 7 vs 8 ≤ len ≤ 15
      prog_steps
      prog_branch
      · next hLe7 =>
        have hLenLe7 : len ≤ 7 := by
          have h := bv64_ule_ofNat_iff (a := len) (b := 7) (by omega) (by omega)
          rw [h] at hLe7; exact of_decide_eq_true hLe7
        -- Split scPtr into 4*len and 4*(scLen - len), materialize at BLK 49
        haveI : AtomSep.IPM.ElimUninit
            (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
              driftQuicksortU32_l2 ab post tailPost onExit 49
              [.int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
               .int .w64 (BitVec.ofNat 64 mid), .int .w64 (BitVec.ofNat 64 (4 * mid))]) :=
          dq32_elimUninit_blk_load (Or.inr (Or.inl rfl))
        apply Entails.trans (sepConj_mono Entails.rfl (sepConj_mono
          (ptsToUninit_split_ent scPtr (4 * len) (4 * scLen) (by omega) (by omega)) Entails.rfl))
        rw [show 4 * scLen - 4 * len = 4 * (scLen - len) from by omega]
        apply Entails.trans (by sep_perm :
          _ ⊢ ptsToUninit scPtr (4 * len) ∗
            (ptsTo ptr .full (u32ListBytes xs) ∗
              ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
              ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F))
        refine ptsToUninit_elim_u32List (base := scPtr) (n := len) fun sc hScLen => ?_
        have hBuf := copy1_buf (symAddr := ext.symAddr) (ab := ab) (tls := cfg.tlsBase)
          (ptr := ptr) (scPtr := scPtr) hLenLo hLenLe7 hMid hXsLen hScLen
        have hLift := dq32_wpBlockTerm_of_bufReaches_empty (P := P) (ext := ext) (cfg := cfg)
          (onExit := onExit) (d := d) (fn := driftQuicksortU32_l2) (ab := ab)
          (post := post) (tailPost := tailPost)
          (F := ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
            ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F)
          hBuf
          (fun nb nvs nrs m' ⟨sc1, hSc1Len, hL1, hR1, hOut, hM⟩ => by
            cases hOut; subst hM
            simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
            exact Entails.trans (by sep_perm) (hFinish50 1 sc1 (by omega) (by omega) hSc1Len hL1 hR1))
          (fun _ _ _ ⟨_, _, _, _, hOut, _⟩ => by cases hOut)
        apply Entails.trans _ hLift
        simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
        sep_perm
      · next hGt7 =>
        have hLenLo8 : 8 ≤ len := by
          have h := bv64_ule_ofNat_iff (a := len) (b := 7) (by omega) (by omega)
          rw [h] at hGt7
          have : ¬ (len ≤ 7) := fun hc => hGt7 (decide_eq_true hc)
          omega
        -- Split scPtr into 4*len and 4*(scLen - len), materialize at BLK 48
        haveI : AtomSep.IPM.ElimUninit
            (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
              driftQuicksortU32_l2 ab post tailPost onExit 48
              [.int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 len),
               .int .w64 (BitVec.ofNat 64 mid), .int .w64 (BitVec.ofNat 64 (4 * mid))]) :=
          dq32_elimUninit_blk_load (Or.inl rfl)
        apply Entails.trans (sepConj_mono Entails.rfl (sepConj_mono
          (ptsToUninit_split_ent scPtr (4 * len) (4 * scLen) (by omega) (by omega)) Entails.rfl))
        rw [show 4 * scLen - 4 * len = 4 * (scLen - len) from by omega]
        apply Entails.trans (by sep_perm :
          _ ⊢ ptsToUninit scPtr (4 * len) ∗
            (ptsTo ptr .full (u32ListBytes xs) ∗
              ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
              ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F))
        refine ptsToUninit_elim_u32List (base := scPtr) (n := len) fun sc hScLen => ?_
        have hBuf := sort4_buf (symAddr := ext.symAddr) (ab := ab) (tls := cfg.tlsBase)
          (ptr := ptr) (scPtr := scPtr) hLenLo8 hLenLe15 hMid hXsLen hScLen
        have hLift := dq32_wpBlockTerm_of_bufReaches_empty (P := P) (ext := ext) (cfg := cfg)
          (onExit := onExit) (d := d) (fn := driftQuicksortU32_l2) (ab := ab)
          (post := post) (tailPost := tailPost)
          (F := ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
            ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F)
          hBuf
          (fun nb nvs nrs m' ⟨sc1, hSc1Len, hL4, hR4, hOut, hM⟩ => by
            cases hOut; subst hM
            simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
            exact Entails.trans (by sep_perm) (hFinish50 4 sc1 (by omega) (by omega) hSc1Len hL4 hR4))
          (fun _ _ _ ⟨_, _, _, _, hOut, _⟩ => by cases hOut)
        apply Entails.trans _ hLift
        simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
        sep_perm
    · next hGt15 =>
      have hLenLo16 : 16 ≤ len := by
        have h := bv64_ule_ofNat_iff (a := len) (b := 15) (by omega) (by omega)
        rw [h] at hGt15
        have : ¬ (len ≤ 15) := fun hc => hGt15 (decide_eq_true hc)
        omega
      -- BLK 4: two calls to sort8_stable (sym 2, cc 15), then jump to BLK 50 with initLen = 8
      let xs0 := xs.take 8
      let xs1 := (xs.drop 8).take (mid - 8)
      let xs2 := (xs.drop mid).take 8
      let xs3 := xs.drop (mid + 8)
      have hXs0Len : xs0.length = 8 := by simp only [xs0, List.length_take, hXsLen]; omega
      have hXs1Len : xs1.length = mid - 8 := by simp only [xs1, List.length_take, List.length_drop, hXsLen]; omega
      have hXs2Len : xs2.length = 8 := by simp only [xs2, List.length_take, List.length_drop, hXsLen]; omega
      have hXs3Len : xs3.length = len - (mid + 8) := by simp only [xs3, List.length_drop, hXsLen]
      have hXsSplit : xs = xs0 ++ xs1 ++ xs2 ++ xs3 := by
        apply List.ext_getElem
        · simp only [List.length_append, hXs0Len, hXs1Len, hXs2Len, hXs3Len, hXsLen]; omega
        · intro i hi1 _
          by_cases h1 : i < 8
          · rw [List.getElem_append_left (by simp only [List.length_append, hXs0Len, hXs1Len, hXs2Len]; omega),
              List.getElem_append_left (by simp only [List.length_append, hXs0Len, hXs1Len]; omega),
              List.getElem_append_left (by omega)]
            simp only [xs0, List.getElem_take]
          · by_cases h2 : i < mid
            · rw [List.getElem_append_left (by simp only [List.length_append, hXs0Len, hXs1Len, hXs2Len]; omega),
                List.getElem_append_left (by simp only [List.length_append, hXs0Len, hXs1Len]; omega),
                List.getElem_append_right (by omega)]
              simp only [xs1, List.getElem_take, List.getElem_drop, hXs0Len]
              congr 1; omega
            · by_cases h3 : i < mid + 8
              · rw [List.getElem_append_left (by simp only [List.length_append, hXs0Len, hXs1Len, hXs2Len]; omega),
                  List.getElem_append_right (by simp only [List.length_append, hXs0Len, hXs1Len]; omega)]
                simp only [xs2, List.getElem_take, List.getElem_drop, List.length_append, hXs0Len, hXs1Len]
                congr 1; omega
              · rw [List.getElem_append_right (by simp only [List.length_append, hXs0Len, hXs1Len, hXs2Len]; omega)]
                simp only [xs3, List.getElem_drop, List.length_append, hXs0Len, hXs1Len, hXs2Len]
                congr 1; omega
      have hXsPts : ptsTo ptr .full (u32ListBytes xs) =
          (ptsTo ptr .full (u32ListBytes xs0) ∗
            ptsTo (ptr + 32#64) .full (u32ListBytes xs1) ∗
            ptsTo (ptr + BitVec.ofNat 64 (4 * mid)) .full (u32ListBytes xs2) ∗
            ptsTo (ptr + BitVec.ofNat 64 (4 * (mid + 8))) .full (u32ListBytes xs3)) := by
        calc ptsTo ptr .full (u32ListBytes xs)
            = ptsTo ptr .full (u32ListBytes (xs0 ++ xs1 ++ xs2 ++ xs3)) := by rw [← hXsSplit]
          _ = _ := by
              rw [ptsTo_u32List_append_eq _ _ _ _ (by simp only [List.length_append, hXs0Len, hXs1Len, hXs2Len, hXs3Len]; omega),
                ptsTo_u32List_append_eq _ _ _ _ (by simp only [List.length_append, hXs0Len, hXs1Len, hXs2Len]; omega),
                ptsTo_u32List_append_eq _ _ _ _ (by simp only [hXs0Len, hXs1Len]; omega)]
              simp only [List.length_append, hXs0Len, hXs1Len, hXs2Len]
              have h1 : 4 * (8 + (mid - 8)) = 4 * mid := by omega
              have h2 : 4 * (8 + (mid - 8) + 8) = 4 * (mid + 8) := by omega
              rw [h1, h2]
              exact (sepConj_assoc _ _ _).trans (by rw [sepConj_assoc])
      -- Split scPtr into 7 contiguous uninit segments
      have hScSplit : ptsToUninit scPtr (4 * scLen) ⊢
          (ptsToUninit scPtr 32 ∗
            ptsToUninit (scPtr + 32#64) (4 * (mid - 8)) ∗
            ptsToUninit (scPtr + BitVec.ofNat 64 (4 * mid)) 32 ∗
            ptsToUninit (scPtr + BitVec.ofNat 64 (4 * (mid + 8))) (4 * (len - (mid + 8))) ∗
            ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) 32 ∗
            ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len) + 32#64) 32 ∗
            ptsToUninit (scPtr + BitVec.ofNat 64 (4 * (len + 16))) (4 * (scLen - (len + 16)))) := by
        apply Entails.trans (ptsToUninit_split_ent scPtr (4 * len) (4 * scLen) (by omega) (by omega))
        apply Entails.trans _ (by sep_perm :
          ((ptsToUninit scPtr 32 ∗ ptsToUninit (scPtr + 32#64) (4 * (mid - 8))) ∗
            (ptsToUninit (scPtr + BitVec.ofNat 64 (4 * mid)) 32 ∗
              ptsToUninit (scPtr + BitVec.ofNat 64 (4 * (mid + 8))) (4 * (len - (mid + 8))))) ∗
          ((ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) 32 ∗
              ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len) + 32#64) 32) ∗
            ptsToUninit (scPtr + BitVec.ofNat 64 (4 * (len + 16))) (4 * (scLen - (len + 16)))) ⊢ _)
        apply sepConj_mono
        · apply Entails.trans (ptsToUninit_split_ent scPtr (4 * mid) (4 * len) (by omega) (by omega))
          apply sepConj_mono
          · apply Entails.trans (ptsToUninit_split_ent scPtr 32 (4 * mid) (by omega) (by omega))
            rw [show 4 * mid - 32 = 4 * (mid - 8) from by omega]; exact Entails.rfl
          · apply Entails.trans (ptsToUninit_split_ent _ 32 (4 * len - 4 * mid) (by omega) (by omega))
            rw [show 4 * len - 4 * mid - 32 = 4 * (len - (mid + 8)) from by omega,
              show (32#64 : BitVec 64) = BitVec.ofNat 64 (4 * 8) from rfl, bv64_add_two_mul4]
            exact Entails.rfl
        · apply Entails.trans (ptsToUninit_split_ent _ 64 (4 * scLen - 4 * len) (by omega) (by omega))
          apply sepConj_mono
          · exact ptsToUninit_split_ent _ 32 64 (by omega) (by omega)
          · rw [show 4 * scLen - 4 * len - 64 = 4 * (scLen - (len + 16)) from by omega,
              show (64#64 : BitVec 64) = BitVec.ofNat 64 (4 * 16) from rfl, bv64_add_two_mul4]
            exact Entails.rfl
      have hScTailMerge :
          (ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) 32 ∗
            ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len) + 32#64) 32 ∗
            ptsToUninit (scPtr + BitVec.ofNat 64 (4 * (len + 16))) (4 * (scLen - (len + 16)))) ⊢
          ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) := by
        apply Entails.trans (by sep_perm :
          _ ⊢ (ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) 32 ∗
                ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len) + 32#64) 32) ∗
              ptsToUninit (scPtr + BitVec.ofNat 64 (4 * (len + 16))) (4 * (scLen - (len + 16))))
        apply Entails.trans (sepConj_mono (ptsToUninit_merge_ent _ 32 64 (by omega) (by omega)) Entails.rfl)
        rw [show (scPtr + BitVec.ofNat 64 (4 * (len + 16))) =
            (scPtr + BitVec.ofNat 64 (4 * len)) + 64#64 from by
          rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 (4 * 16) from rfl, bv64_add_two_mul4]]
        have hm := ptsToUninit_merge_ent (scPtr + BitVec.ofNat 64 (4 * len)) 64 (4 * (scLen - len))
          (by omega) (by omega)
        rwa [show 4 * (scLen - len) - 64 = 4 * (scLen - (len + 16)) from by omega] at hm
      apply Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hScSplit Entails.rfl))
      rw [hXsPts]
      have hShlLen : BitVec.ofNat 64 len <<< 2 = BitVec.ofNat 64 (4 * len) := bv64_ofNat_shl2 (by omega)
      prog_steps
      rw [hShlLen]
      prog_ext_call (hSort8 .full xs0) with
        (ptsTo (ptr + 32#64) .full (u32ListBytes xs1) ∗
          ptsTo (ptr + BitVec.ofNat 64 (4 * mid)) .full (u32ListBytes xs2) ∗
          ptsTo (ptr + BitVec.ofNat 64 (4 * (mid + 8))) .full (u32ListBytes xs3) ∗
          ptsToUninit (scPtr + 32#64) (4 * (mid - 8)) ∗
          ptsToUninit (scPtr + BitVec.ofNat 64 (4 * mid)) 32 ∗
          ptsToUninit (scPtr + BitVec.ofNat 64 (4 * (mid + 8))) (4 * (len - (mid + 8))) ∗
          ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len) + 32#64) 32 ∗
          ptsToUninit (scPtr + BitVec.ofNat 64 (4 * (len + 16))) (4 * (scLen - (len + 16))) ∗
          ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F)
      · simp only [V4CallSpec.ofCallSpecExact, sort8StableU32Spec, CallSpec.fn3_void,
          Bridges.mkV4GprSpec, CallSpec.a64, matchGprList, CallSpec.listGetD, AbiVal.as64,
          List.map_cons, List.map_nil, eq_true hXs0Len]
        apply Entails.trans _ (sepConj_mono (pure_sepConj_intro_left trivial Entails.rfl) Entails.rfl)
        sep_perm
      intro rets1
      cases rets1 with
      | cons _ _ =>
        simp only [V4CallSpec.ofCallSpecExact, sort8StableU32Spec, CallSpec.fn3_void,
          Bridges.mkV4GprSpec, matchGprList]
        exact Entails.trans (by sep_perm : ⌜False⌝ ∗ _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
      | nil =>
      simp only [V4CallSpec.ofCallSpecExact, sort8StableU32Spec, CallSpec.fn3_void,
        Bridges.mkV4GprSpec, CallSpec.a64, matchGprList, CallSpec.listGetD, AbiVal.as64,
        List.map_cons, List.map_nil]
      rw [sepExists_sepConj_left]; apply sepExists_elim; intro ysL
      rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hSortL
      prog_steps
      prog_ext_call (hSort8 .full xs2) with
        (ptsTo ptr .full (u32ListBytes xs0) ∗
          ptsTo (ptr + 32#64) .full (u32ListBytes xs1) ∗
          ptsTo (ptr + BitVec.ofNat 64 (4 * (mid + 8))) .full (u32ListBytes xs3) ∗
          ptsTo scPtr .full (u32ListBytes ysL) ∗
          ptsToUninit (scPtr + 32#64) (4 * (mid - 8)) ∗
          ptsToUninit (scPtr + BitVec.ofNat 64 (4 * (mid + 8))) (4 * (len - (mid + 8))) ∗
          ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) 32 ∗
          ptsToUninit (scPtr + BitVec.ofNat 64 (4 * (len + 16))) (4 * (scLen - (len + 16))) ∗
          ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F)
      · simp only [V4CallSpec.ofCallSpecExact, sort8StableU32Spec, CallSpec.fn3_void,
          Bridges.mkV4GprSpec, CallSpec.a64, matchGprList, CallSpec.listGetD, AbiVal.as64,
          List.map_cons, List.map_nil, eq_true hXs2Len]
        apply Entails.trans _ (sepConj_mono (pure_sepConj_intro_left trivial Entails.rfl) Entails.rfl)
        sep_perm
      intro rets2
      cases rets2 with
      | cons _ _ =>
        simp only [V4CallSpec.ofCallSpecExact, sort8StableU32Spec, CallSpec.fn3_void,
          Bridges.mkV4GprSpec, matchGprList]
        exact Entails.trans (by sep_perm : ⌜False⌝ ∗ _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
      | nil =>
      simp only [V4CallSpec.ofCallSpecExact, sort8StableU32Spec, CallSpec.fn3_void,
        Bridges.mkV4GprSpec, CallSpec.a64, matchGprList, CallSpec.listGetD, AbiVal.as64,
        List.map_cons, List.map_nil]
      rw [sepExists_sepConj_left]; apply sepExists_elim; intro ysR
      rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hSortR
      simp only [wpOps, wpOp, wpTerm, evalCorePureOp, envGet, envGetList,
        List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.getD_cons_succ]
      -- Now at BLK 50 [8#64, scPtr, ptr, len, mid, 4*mid]
      haveI : AtomSep.IPM.ElimUninit
          (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
            driftQuicksortU32_l2 ab post tailPost onExit 50
            [ .int .w64 8#64, .int .w64 scPtr, .int .w64 ptr,
              .int .w64 (BitVec.ofNat 64 len), .int .w64 (BitVec.ofNat 64 mid),
              .int .w64 (BitVec.ofNat 64 (4 * mid)) ]) :=
        dq32_elimUninit_blk50 _ _ _ _ _ _
      -- Materialize gap 1 (mid - 8) and gap 2 (len - (mid + 8))
      apply Entails.trans (by sep_perm :
          _ ⊢ ptsToUninit (scPtr + 32#64) (4 * (mid - 8)) ∗ _)
      refine ptsToUninit_elim_u32List (base := scPtr + 32#64) (n := mid - 8) fun gap1 hGap1Len => ?_
      apply Entails.trans (by sep_perm :
          _ ⊢ ptsToUninit (scPtr + BitVec.ofNat 64 (4 * (mid + 8))) (4 * (len - (mid + 8))) ∗ _)
      refine ptsToUninit_elim_u32List (base := scPtr + BitVec.ofNat 64 (4 * (mid + 8)))
        (n := len - (mid + 8)) fun gap2 hGap2Len => ?_
      let sc := ysL ++ gap1 ++ ysR ++ gap2
      have hYsLLen : ysL.length = 8 := by rw [hSortL.length_eq, hXs0Len]
      have hYsRLen : ysR.length = 8 := by rw [hSortR.length_eq, hXs2Len]
      have hScLen : sc.length = len := by
        simp only [sc, List.length_append, hYsLLen, hGap1Len, hYsRLen, hGap2Len]; omega
      have hScPts : (ptsTo scPtr .full (u32ListBytes ysL) ∗
          ptsTo (scPtr + 32#64) .full (u32ListBytes gap1) ∗
          ptsTo (scPtr + BitVec.ofNat 64 (4 * mid)) .full (u32ListBytes ysR) ∗
          ptsTo (scPtr + BitVec.ofNat 64 (4 * (mid + 8))) .full (u32ListBytes gap2)) ⊢
          ptsTo scPtr .full (u32ListBytes sc) := by
        simp only [sc]
        rw [ptsTo_u32List_append_eq _ _ _ _ (by simp only [List.length_append, hYsLLen, hGap1Len, hYsRLen, hGap2Len]; omega),
          ptsTo_u32List_append_eq _ _ _ _ (by simp only [List.length_append, hYsLLen, hGap1Len, hYsRLen]; omega),
          ptsTo_u32List_append_eq _ _ _ _ (by simp only [hYsLLen, hGap1Len]; omega)]
        simp only [List.length_append, hYsLLen, hGap1Len, hYsRLen]
        rw [show 4 * (8 + (mid - 8)) = 4 * mid from by omega,
          show 4 * (8 + (mid - 8) + 8) = 4 * (mid + 8) from by omega]
        sep_perm
      have hScTake8 : sc.take 8 = ysL := by
        simp only [sc, List.append_assoc]
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hScDropMidTake8 : (sc.drop mid).take 8 = ysR := by
        have hPrefLen : (ysL ++ gap1).length = mid := by
          simp only [List.length_append, hYsLLen, hGap1Len]; omega
        simp only [sc]
        rw [List.append_assoc (ysL ++ gap1), List.drop_append,
          List.drop_eq_nil_of_le (by omega), List.nil_append,
          show mid - (ysL ++ gap1).length = 0 from by omega, List.drop_zero,
          List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      apply Entails.trans (by sep_perm :
          _ ⊢ (ptsTo ptr .full (u32ListBytes xs0) ∗
                ptsTo (ptr + 32#64) .full (u32ListBytes xs1) ∗
                ptsTo (ptr + BitVec.ofNat 64 (4 * mid)) .full (u32ListBytes xs2) ∗
                ptsTo (ptr + BitVec.ofNat 64 (4 * (mid + 8))) .full (u32ListBytes xs3)) ∗
              (ptsTo scPtr .full (u32ListBytes ysL) ∗
                ptsTo (scPtr + 32#64) .full (u32ListBytes gap1) ∗
                ptsTo (scPtr + BitVec.ofNat 64 (4 * mid)) .full (u32ListBytes ysR) ∗
                ptsTo (scPtr + BitVec.ofNat 64 (4 * (mid + 8))) .full (u32ListBytes gap2)) ∗
              (ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) 32 ∗
                ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len) + 32#64) 32 ∗
                ptsToUninit (scPtr + BitVec.ofNat 64 (4 * (len + 16))) (4 * (scLen - (len + 16)))) ∗
              ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F)
      rw [← hXsPts]
      apply Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hScPts (sepConj_mono hScTailMerge Entails.rfl)))
      exact hFinish50 8 sc (by omega) (by omega) hScLen
        (by rwa [hScTake8]) (by rwa [hScDropMidTake8])

end VerifiedLibraries.RustStd.Sort
