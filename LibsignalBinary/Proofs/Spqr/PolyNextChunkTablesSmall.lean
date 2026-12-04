/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterpPrep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` Small Basis Cases `N ∈ {0, 1, 3}` (`PolyNextChunkTablesSmall`)

Defines the unified join predicates `StagedPolyAt360`, `LagrangeSumGoal` (`0x0ae8`), and
`SlotWritebackGoal` (`0x0fec`), budget decomposition identities, and verifies the inline
Lagrange basis constructions for `N = 0` (`0x0814 -> 0x0a68 .. 0x0a8c -> 0x0fec`),
`N = 1` (`0x0a90 .. 0x0ae8`), and `N = 3` (`0x0680 .. 0x0740 -> 0x0ae8`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToU128 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left pers_dup
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_sepConj
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (
  GF16 Poly PolyConst PolyEncoder constPolysToPolys
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes
  PolyOwn PolySliceOwn
)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyEncoderNextChunkAtom SpqrPolyExtDeps)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (lsl1_ofNat_eq)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  cp1Polys cp3Polys completeBasisPolys fromCompletePointsVal
  enumeratePts_length SpqrPolyNextChunkPlacement d11To15 d11To15_of_cs
  pointInterpPhysNeed pointInterpSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon (
  bv_add_ofNat_add pack8h ptsTo_u64_pair ptsTo_q01_pair
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops (reaches_perm_from_2nd)

/-! ## 1. Budget Splits, `StagedPolyAt360`, & Unified Join Predicates -/

/-- Basis-table + `outBuf` physical heap ceiling between `0x0584` and `0x0ae8`. -/
@[expose] def basisMaxPhysCost (n : Nat) : Nat :=
  mallocPhysCost (4 * n) + mallocPhysCost (24 * n) + mallocPhysCost (2 * n) +
    n * (mallocPhysCost (2 * (n + 1)) + mallocPhysCost (2 * n))

/-- Basis-table + `outBuf` VA-slot ceiling between `0x0584` and `0x0ae8`. -/
@[expose] def basisMaxSlotsCost (n : Nat) : Nat :=
  mallocSlotsCost (4 * n) + mallocSlotsCost (24 * n) + mallocSlotsCost (2 * n) +
    n * (mallocSlotsCost (2 * (n + 1)) + mallocSlotsCost (2 * n))

/-- `lagrangeSum` (`0x0ae8 .. 0x0fec`) physical heap cost (`n` temporary `2*n`-B `Poly` clones). -/
@[expose] def lagrangeSumPhysCost (n : Nat) : Nat := n * mallocPhysCost (2 * n)

/-- `lagrangeSum` (`0x0ae8 .. 0x0fec`) VA-slot cost. -/
@[expose] def lagrangeSumSlotsCost (n : Nat) : Nat := n * mallocSlotsCost (2 * n)

theorem pointInterpPhysNeed_split (n : Nat) :
    mallocPhysCost (4 * n) + basisMaxPhysCost n + lagrangeSumPhysCost n =
      pointInterpPhysNeed n := by
  dsimp only [basisMaxPhysCost, lagrangeSumPhysCost, pointInterpPhysNeed]
  simp only [Nat.mul_add, Nat.two_mul]
  omega

theorem pointInterpSlotsNeed_split (n : Nat) :
    mallocSlotsCost (4 * n) + basisMaxSlotsCost n + lagrangeSumSlotsCost n =
      pointInterpSlotsNeed n := by
  dsimp only [basisMaxSlotsCost, lagrangeSumSlotsCost, pointInterpSlotsNeed]
  simp only [Nat.mul_add, Nat.two_mul]
  omega

/-- Staged `(ptr, len)` pair at `[sp' + 0x360 .. 0x370]` paired with `outCap` in `x19` at `0x0fec`,
uniformly covering `n = 0` (`cap = 0, ptr = 2#64`) and `n ≥ 1` (`cap = n, ptr = outBufPtr`). -/
@[expose] def StagedPolyAt360 (block : BitVec 64 → Nat → SepProp)
    (sp' outCap : BitVec 64) (p : Poly) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ ptr : BitVec 64,
    ⌜outCap = BitVec.ofNat 64 cap ∧
      p.coefficients.length = cap ∧ cap ≤ 65536 ∧
      ptr ≠ 0#64 ∧ ptr.toNat % 2 = 0 ∧ ptr.toNat + cap * 2 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (sp' + 0x360#64) .full ptr ∗
    ptsToU64 (sp' + 0x368#64) .full (BitVec.ofNat 64 cap) ∗
    (if cap = 0 then emp
     else ptsTo ptr .full (gf16ListLeBytes p.coefficients) ∗ block ptr (cap * 2))

theorem stagedPolyAt360_zero (block : BitVec 64 → Nat → SepProp) (sp' : BitVec 64) :
    (ptsToU64 (sp' + 0x360#64) .full 2#64 ∗ ptsToU64 (sp' + 0x368#64) .full 0#64) ⊢
      StagedPolyAt360 block sp' 0#64 (fromCompletePointsVal []) := by
  unfold StagedPolyAt360
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 2#64)
  have hlen0 : (fromCompletePointsVal []).coefficients.length = 0 := rfl
  exact pure_sepConj_intro_left ⟨rfl, hlen0, by decide, by decide, by decide, by decide⟩
    (by simp only [↓reduceIte, sepConj_emp]; exact Entails.rfl)

theorem stagedPolyAt360_pos (block : BitVec 64 → Nat → SepProp) (sp' ptr : BitVec 64)
    (p : Poly) (n : Nat) (hlen : p.coefficients.length = n) (hn1 : 1 ≤ n) (hn_max : n ≤ 65536)
    (hne : ptr ≠ 0#64) (hal2 : ptr.toNat % 2 = 0) (hbnd : ptr.toNat + 2 * n ≤ 2 ^ 64) :
    (ptsToU64 (sp' + 0x360#64) .full ptr ∗
     ptsToU64 (sp' + 0x368#64) .full (BitVec.ofNat 64 n) ∗
     ptsTo ptr .full (gf16ListLeBytes p.coefficients) ∗
     block ptr (2 * n)) ⊢
      StagedPolyAt360 block sp' (BitVec.ofNat 64 n) p := by
  unfold StagedPolyAt360
  refine Entails.trans ?_ (sepExists_intro _ n)
  refine Entails.trans ?_ (sepExists_intro _ ptr)
  rw [Nat.mul_comm n 2]
  exact pure_sepConj_intro_left ⟨rfl, hlen, hn_max, hne, hal2, by omega⟩
    (by simp only [show n ≠ 0 by omega, ↓reduceIte]; sep_cancel)

/-- Pack an exact-capacity (`cap = len = n ≥ 1`) `PolyOwn` header + buffer. -/
theorem polyOwn_of_exact (block : BitVec 64 → Nat → SepProp) (slotPtr bufPtr : BitVec 64)
    (p : Poly) (n : Nat) (hlen : p.coefficients.length = n) (hn1 : 1 ≤ n) (hn_max : n ≤ 65536)
    (hslot : slotPtr.toNat + 24 ≤ 2 ^ 64)
    (hne : bufPtr ≠ 0#64) (hal2 : bufPtr.toNat % 2 = 0) (hbnd : bufPtr.toNat + 2 * n ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full (BitVec.ofNat 64 n) ∗
     ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
     ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
     ptsTo bufPtr .full (gf16ListLeBytes p.coefficients) ∗
     block bufPtr (2 * n)) ⊢
      PolyOwn block slotPtr .full p := by
  unfold PolyOwn SpqrFlatVecOwn
  refine Entails.trans ?_ (sepExists_intro _ n)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  dsimp only
  rw [gf16ListLeBytes_length, hlen, show n * 2 / 2 = n by omega,
      show n - n = 0 by omega, Nat.zero_mul, ptsToUninit_zero, Nat.mul_comm n 2]
  exact pure_sepConj_intro_left
    ⟨hslot, rfl, Nat.le_refl n, by omega, by omega, hne, hal2, by omega⟩
    (by simp only [show n ≠ 0 by omega, ↓reduceIte, emp_sepConj]; sep_cancel)

/-- Continuation join predicate at `0x0ae8` (`lagrangeSum` entry for `1 ≤ n ≤ 65536`). -/
@[expose] def LagrangeSumGoal {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl) (sp' ptVecPtr : BitVec 64)
    (ys : List GF16) (j physAt584 slotsAt584 allocSN : Nat)
    (rb0 : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp) : Prop :=
  let n := ys.length
  ∀ (polysPtr outBufPtr : BitVec 64) (rb : MachineRegs),
    1 ≤ n →
    polysPtr ≠ 0#64 → polysPtr.toNat % 8 = 0 → polysPtr.toNat + 24 * n ≤ 2 ^ 64 →
    outBufPtr ≠ 0#64 → outBufPtr.toNat % 2 = 0 → outBufPtr.toNat + 2 * n ≤ 2 ^ 64 →
    rb.sp = sp' → rb.x29 = rb0.x29 →
    rb.x0 = outBufPtr →
    rb.x20 = BitVec.ofNat 64 n →
    rb.x21 = polysPtr →
    rb.x24 = BitVec.ofNat 64 n →
    rb.x27 = 24#64 →
    rb.x28 = ptVecPtr →
    rb.simd.v9.truncate 64 = 0x0003000200010000#64 →
    rb.simd.v10.truncate 64 = 0x0004000400040004#64 →
    d11To15 rb = d11To15 rb0 →
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xae8)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
       ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
       ptsToUninit (sp' + 0x360#64) 16 ∗
       ptsToUninit (sp' + 0x370#64) 24 ∗
       ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       PolySliceOwn m.Block polysPtr .full (completeBasisPolys (PolyEncoder.enumeratePts 0 ys)) ∗
       m.Block polysPtr (24 * n) ∗
       ptsToUninit outBufPtr (2 * n) ∗ m.Block outBufPtr (2 * n) ∗
       m.Heap (physAt584 - basisMaxPhysCost n) (slotsAt584 - basisMaxSlotsCost n) ∗
       frameR) postGoal

/-- Continuation join predicate at `0x0fec` (`SlotWritebackReady` for `0 ≤ n ≤ 65536`). -/
@[expose] def SlotWritebackGoal {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl) (sp' ptVecPtr : BitVec 64)
    (ys : List GF16) (j physAt584 slotsAt584 allocSN : Nat)
    (rb0 : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp) : Prop :=
  let n := ys.length
  ∀ (outCap : BitVec 64) (rb : MachineRegs),
    rb.sp = sp' → rb.x29 = rb0.x29 →
    rb.x19 = outCap →
    rb.x25 = 0x7ffffffffffffffe#64 →
    rb.x27 = 24#64 →
    rb.x28 = ptVecPtr →
    rb.simd.v4 = pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 →
    rb.simd.v9.truncate 64 = 0x0003000200010000#64 →
    rb.simd.v10.truncate 64 = 0x0004000400040004#64 →
    d11To15 rb = d11To15 rb0 →
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xfec)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
       ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 n) ∗
       ptsToUninit (sp' + 0x370#64) 24 ∗
       ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       StagedPolyAt360 m.Block sp' outCap (fromCompletePointsVal ys) ∗
       m.Heap (physAt584 - basisMaxPhysCost n - lagrangeSumPhysCost n)
              (slotsAt584 - basisMaxSlotsCost n - lagrangeSumSlotsCost n) ∗
       frameR) postGoal

theorem reaches_bupd_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P_rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ Q_rest) post) (hb : P_rest ⊢ |==> Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P_rest) post :=
  Reaches.bupd_left
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hb))
      (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _)))
    hk

theorem reaches_pull_alloc4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {ptr : BitVec 64} {Q : Prop} {post : BitVec 64 → SepProp}
    (hk : ∀ p : BitVec 64, ptr = p → (p ≠ 0#64 ∧ Q) → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜ptr ≠ 0#64 ∧ Q⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left fun h => hk ptr rfl h)

structure X29SimdPres (rb0 rb : MachineRegs) : Prop where
  x29 : rb.x29 = rb0.x29
  d9 : rb.simd.v9.truncate 64 = 0x0003000200010000#64
  d10 : rb.simd.v10.truncate 64 = 0x0004000400040004#64
  d11 : d11To15 rb = d11To15 rb0

theorem X29SimdPres.congr {rb0 a b : MachineRegs} (h : X29SimdPres rb0 a)
    (hx29 : b.x29 = a.x29 := by rfl) (hd9 : b.simd.v9 = a.simd.v9 := by rfl)
    (hd10 : b.simd.v10 = a.simd.v10 := by rfl) (hd11 : d11To15 b = d11To15 a := by rfl) :
    X29SimdPres rb0 b :=
  ⟨hx29.trans h.x29, by rw [hd9]; exact h.d9, by rw [hd10]; exact h.d10, hd11.trans h.d11⟩

theorem reaches_x29SimdPres {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx rest : SepProp}
    {rb0 a a' b rb_goal : MachineRegs} {post : BitVec 64 → SepProp}
    (h : X29SimdPres rb0 a) (hcs : CalleeSavedPreserved a' b)
    (hk : X29SimdPres rb0 rb_goal → Reaches onExit pc (ctx ∗ regsOwn rb_goal ∗ rest) post)
    (hx29 : rb_goal.x29 = a.x29 := by rfl)
    (hd9 : a'.simd.v9 = a.simd.v9 := by rfl) (hd9g : rb_goal.simd.v9 = b.simd.v9 := by rfl)
    (hd10 : a'.simd.v10 = a.simd.v10 := by rfl) (hd10g : rb_goal.simd.v10 = b.simd.v10 := by rfl)
    (hd11 : d11To15 a' = d11To15 a := by rfl) (hd11g : d11To15 rb_goal = d11To15 b := by rfl) :
    Reaches onExit pc (ctx ∗ regsOwn rb_goal ∗ rest) post :=
  hk ⟨hx29.trans h.x29, by rw [hd9g, hcs.d9_eq, hd9, h.d9],
      by rw [hd10g, hcs.d10_eq, hd10, h.d10],
      hd11g.trans ((d11To15_of_cs hcs).trans (hd11.trans h.d11))⟩

theorem pure_alloc_const (sz al pA sA : Nat)
    (hsz : 1 ≤ sz ∧ sz ≤ MAX_MALLOC_REQ ∧ al ≤ 16 ∧ al ≤ sz := by decide)
    (hp : mallocPhysCost sz ≤ pA) (hs : mallocSlotsCost sz ≤ sA) :
    1 ≤ (BitVec.ofNat 64 sz).toNat ∧ (BitVec.ofNat 64 sz).toNat ≤ MAX_MALLOC_REQ ∧
      (BitVec.ofNat 64 al).toNat ≤ 16 ∧ (BitVec.ofNat 64 al).toNat ≤ (BitVec.ofNat 64 sz).toNat ∧
      mallocPhysCost (BitVec.ofNat 64 sz).toNat ≤ pA ∧
      mallocSlotsCost (BitVec.ofNat 64 sz).toNat ≤ sA := by
  have h1 : (BitVec.ofNat 64 sz).toNat = sz := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MAX_MALLOC_REQ] at hsz; omega)]
  have h2 : (BitVec.ofNat 64 al).toNat = al := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]; exact ⟨hsz.1, hsz.2.1, hsz.2.2.1, hsz.2.2.2, hp, hs⟩

/-! ## 2. `N = 0` (`0x0814 -> 0x0a68 .. 0x0a8c -> 0x0fec`) & `N = 1` (`0x0a90 .. 0x0ae8`) -/

section SmallCases
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl)

/-- `N = 0` basis path (`0x0814 -> 0x0a68 .. 0x0a8c -> 0x0fec`). -/
theorem basis_case_n0
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (sp' ptVecPtr : BitVec 64) (ys : List GF16) (j physAt584 slotsAt584 allocSN : Nat)
    (rb0 rb : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn0 : ys.length = 0) (hsp_align : sp'.toNat % 16 = 0)
    (hsp_c : rb.sp = sp') (hx29 : rb.x29 = rb0.x29)
    (hx25 : rb.x25 = 0x7ffffffffffffffe#64) (hx27 : rb.x27 = 24#64) (hx28 : rb.x28 = ptVecPtr)
    (hv4 : rb.simd.v4 = pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16)
    (hv9 : rb.simd.v9.truncate 64 = 0x0003000200010000#64)
    (hv10 : rb.simd.v10.truncate 64 = 0x0004000400040004#64)
    (hd11 : d11To15 rb = d11To15 rb0)
    (hk_wb : SlotWritebackGoal ctx m sp' ptVecPtr ys j physAt584 slotsAt584 allocSN rb0 frameR postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x814)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
       ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToUninit (sp' + 0x360#64) 16 ∗
       ptsToUninit (sp' + 0x370#64) 24 ∗
       ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       m.Heap physAt584 slotsAt584 ∗
       frameR) postGoal := by
  have hys_nil : ys = [] := List.eq_nil_of_length_eq_zero hn0
  have h370_split : ptsToUninit (sp' + 0x370#64) 24 =
      (ptsToUninit (sp' + 0x370#64) 8 ∗ ptsToUninit (sp' + 0x378#64) 8 ∗
       ptsToUninit (sp' + 0x380#64) 8) := by
    rw [show (24 : Nat) = 8 + (8 + 8) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        bv_add_ofNat_add sp' 0x370 8, bv_add_ofNat_add sp' 0x378 8]
  rw [h370_split]
  have hrb : rb = { rb with
      sp := sp', x25 := 0x7ffffffffffffffe#64, x27 := 24#64, x28 := ptVecPtr,
      simd := { rb.simd with v4 := pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 } } := by
    clear hv9 hv10 hd11 hx29; cases rb; rename_i simd; cases simd; simp_all
  rw [hrb]; clear hrb hsp_c hx25 hx27 hx28 hv4
  sym_steps to 0xa7c
  have h378_pair :
      (ptsTo (sp' + 0x378#64) .full (leBytes64 2#64) ∗
       ptsTo (sp' + 0x380#64) .full (leBytes64 0#64)) =
      ptsToU128 (sp' + 0x378#64) .full 2#128 := by
    have hp := ptsTo_u64_pair (sp' + 0x378#64) 2#64 0#64
    rw [bv_add_ofNat_add sp' 0x378 8] at hp
    exact hp.symm.trans (congrArg (ptsTo (sp' + 0x378#64) .full) (by decide))
  refine reaches_perm_from_2nd ?_ (by sep_rw [h378_pair]; exact Entails.rfl)
  sym_steps to 0xfec
  refine reaches_bupd_from_2nd
    (hk_wb 0#64 _ rfl hx29 rfl rfl rfl rfl rfl hv9 hv10 hd11) ?_
  have h360_split : ptsTo (sp' + 0x360#64) .full (leBytes128 2#128) =
      (ptsToU64 (sp' + 0x360#64) .full 2#64 ∗ ptsToU64 (sp' + 0x368#64) .full 0#64) := by
    have h128 : leBytes128 2#128 = leBytes64 2#64 ++ leBytes64 0#64 := by decide
    rw [h128, ptsTo_u64_pair, bv_add_ofNat_add sp' 0x360 8]
  simp only [h360_split]
  have hstg : (ptsToU64 (sp' + 0x360#64) .full 2#64 ∗ ptsToU64 (sp' + 0x368#64) .full 0#64) ⊢
      StagedPolyAt360 m.Block sp' 0#64 (fromCompletePointsVal ys) := by
    rw [hys_nil]; exact stagedPolyAt360_zero m.Block sp'
  have hreclaim : (ptsToUninit (sp' + 0x370#64) 8 ∗ ptsToU128 (sp' + 0x378#64) .full 2#128) ⊢
      |==> ptsToUninit (sp' + 0x370#64) 24 := by
    refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full (sp' + 0x378#64) (leBytes128 2#128))) ?_
    refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
    change (ptsToUninit (sp' + 0x370#64) 8 ∗ ptsToUninit (sp' + 0x378#64) 16) ⊢ _
    rw [← bv_add_ofNat_add sp' 0x370 8, ← ptsToUninit_add (by decide)]
    exact Entails.rfl
  have hheap : m.Heap physAt584 slotsAt584 ⊢
      m.Heap (physAt584 - basisMaxPhysCost ys.length - lagrangeSumPhysCost ys.length)
             (slotsAt584 - basisMaxSlotsCost ys.length - lagrangeSumSlotsCost ys.length) :=
    m.Heap_mono (by omega) (by omega)
  sep_rw [hstg]
  sep_rw [hheap]
  let rest0 : SepProp :=
    StackBelow sp' allocSN ∗
    ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
    ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
    ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
    StagedPolyAt360 m.Block sp' 0#64 (fromCompletePointsVal ys) ∗
    m.Heap (physAt584 - basisMaxPhysCost ys.length - lagrangeSumPhysCost ys.length)
           (slotsAt584 - basisMaxSlotsCost ys.length - lagrangeSumSlotsCost ys.length) ∗
    frameR
  refine Entails.trans (by dsimp only [rest0]; sep_perm : _ ⊢
    (ptsToUninit (sp' + 0x370#64) 8 ∗ ptsToU128 (sp' + 0x378#64) .full 2#128) ∗ rest0) ?_
  exact Entails.trans (sepConj_mono_left _ hreclaim)
    (Entails.trans (bupd_frame_r _ _) (bupd_mono (by dsimp only [rest0]; sep_perm)))

/-- Shared helper for `0x0ad0 .. 0x0ae8` (`lsl x19, x24, #1; shim; alloc(2*n, 2); cbz -> 0xae8`). -/
theorem alloc_outbuf_ad0
    {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sp' ptVecPtr polysPtr : BitVec 64) (ys : List GF16)
    (j physCur slotsCur physAt584 slotsAt584 : Nat)
    (rb0 rb : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn1 : 1 ≤ ys.length) (hn_max : ys.length ≤ 65536)
    (hsp_align : sp'.toNat % 16 = 0)
    (hp_ne : polysPtr ≠ 0#64) (hp_al8 : polysPtr.toNat % 8 = 0)
    (hp_bnd : polysPtr.toNat + 24 * ys.length ≤ 2 ^ 64)
    (hphys_cur : mallocPhysCost (2 * ys.length) ≤ physCur)
    (hslots_cur : mallocSlotsCost (2 * ys.length) ≤ slotsCur)
    (hphys_rem : physAt584 - basisMaxPhysCost ys.length ≤ physCur - mallocPhysCost (2 * ys.length))
    (hslots_rem : slotsAt584 - basisMaxSlotsCost ys.length ≤ slotsCur - mallocSlotsCost (2 * ys.length))
    (hsp_c : rb.sp = sp') (hx29 : rb.x29 = rb0.x29)
    (hx20 : rb.x20 = BitVec.ofNat 64 ys.length) (hx21 : rb.x21 = polysPtr)
    (hx24 : rb.x24 = BitVec.ofNat 64 ys.length) (hx27 : rb.x27 = 24#64) (hx28 : rb.x28 = ptVecPtr)
    (hv9 : rb.simd.v9.truncate 64 = 0x0003000200010000#64)
    (hv10 : rb.simd.v10.truncate 64 = 0x0004000400040004#64)
    (hd11 : d11To15 rb = d11To15 rb0)
    (hk_sum : LagrangeSumGoal ctx m sp' ptVecPtr ys j physAt584 slotsAt584 allocSN rb0 frameR postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xad0)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
       ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToUninit (sp' + 0x360#64) 16 ∗
       ptsToUninit (sp' + 0x370#64) 24 ∗
       ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       PolySliceOwn m.Block polysPtr .full (completeBasisPolys (PolyEncoder.enumeratePts 0 ys)) ∗
       m.Block polysPtr (24 * ys.length) ∗
       m.Heap physCur slotsCur ∗
       frameR) postGoal := by
  let n := ys.length
  have hrb : rb = { rb with
      sp := sp', x20 := BitVec.ofNat 64 n, x21 := polysPtr,
      x24 := BitVec.ofNat 64 n, x27 := 24#64, x28 := ptVecPtr } := by
    clear hv9 hv10 hd11 hx29; cases rb; simp_all [n]
  rw [hrb]; clear hrb hsp_c hx20 hx21 hx24 hx27 hx28
  have hpres0 : X29SimdPres rb0 _ := ⟨hx29, hv9, hv10, hd11⟩
  have hlsl1 : (BitVec.ofNat 64 n) <<< 1 = BitVec.ofNat 64 (2 * n) :=
    lsl1_ofNat_eq (by omega)
  sym_steps
  have hv_ad4 := hpl.ven_next_chunk 0xad4 (by decide)
  have hv_ae0 := hpl.ven_next_chunk 0xae0 (by decide)
  sym_call hdeps.shim_ok
  refine reaches_x29SimdPres hpres0 ‹CalleeSavedPreserved _ _› fun hpres1 => ?_
  clear ‹CalleeSavedPreserved _ _›
  sym_steps
  simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true from rfl, ↓reduceIte, hlsl1]
  have hto2n : (BitVec.ofNat 64 (2 * n)).toNat = 2 * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have _hpure_a :
      1 ≤ (BitVec.ofNat 64 (2 * n)).toNat ∧ (BitVec.ofNat 64 (2 * n)).toNat ≤ MAX_MALLOC_REQ ∧
        (2#64 : BitVec 64).toNat ≤ 16 ∧
        (2#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (2 * n)).toNat ∧
        mallocPhysCost (BitVec.ofNat 64 (2 * n)).toNat ≤ physCur ∧
        mallocSlotsCost (BitVec.ofNat 64 (2 * n)).toNat ≤ slotsCur := by
    rw [hto2n, show (2#64 : BitVec 64).toNat = 2 from rfl]
    exact ⟨by omega, by dsimp [MAX_MALLOC_REQ]; omega, by decide, by omega, hphys_cur, hslots_cur⟩
  have hall := hdeps.alloc_ok physCur slotsCur
  sym_call hall
  refine reaches_x29SimdPres hpres1 ‹CalleeSavedPreserved _ _› fun hpres2 => ?_
  clear ‹CalleeSavedPreserved _ _›
  refine reaches_pull_alloc4 fun outBufPtr hout_eq ⟨hout_ne, hout_al16, _, hout_bnd⟩ => ?_
  rw [hout_eq] at hout_al16 hout_bnd ⊢; rw [hto2n] at hout_bnd ⊢; clear hout_eq
  sym_branch hbr_oom
  · exfalso; simp at hbr_oom; exact hout_ne hbr_oom
  · refine reaches_perm_from_2nd
      (hk_sum polysPtr outBufPtr _ hn1 hp_ne hp_al8 hp_bnd
        hout_ne (by omega) hout_bnd rfl hpres2.x29
        rfl rfl rfl rfl rfl rfl
        hpres2.d9 hpres2.d10 hpres2.d11)
      (by sep_rw [m.Heap_mono hphys_rem hslots_rem]; sep_perm)

theorem norm_x0_x1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {x0' x1' : BitVec 64} {post : BitVec 64 → SepProp}
    (hx0 : rb.x0 = x0') (hx1 : rb.x1 = x1')
    (hk : Reaches onExit pc (ctx ∗ regsOwn { rb with x0 := x0', x1 := x1' } ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := by
  have h : { rb with x0 := x0', x1 := x1' } = rb := by
    cases rb; dsimp only at hx0 hx1; subst hx0 hx1; rfl
  rwa [← h]

set_option hygiene false in
local macro "shim_alloc_fixed" pId:ident "," hneId:ident "," hbndId:ident ","
    off1:num "," off2:num "," sz:num "," al:num "," pCur:term "," sCur:term : tactic => `(tactic| (
  have _v1 := hpl.ven_next_chunk $off1 (by decide)
  have _v2 := hpl.ven_next_chunk $off2 (by decide)
  sym_call hdeps.shim_ok
  refine reaches_x29SimdPres hpres ‹CalleeSavedPreserved _ _› fun hpres => ?_
  clear ‹CalleeSavedPreserved _ _›
  sym_steps
  refine norm_x0_x1 (x0' := BitVec.ofNat 64 $sz) (x1' := BitVec.ofNat 64 $al) rfl rfl ?_
  have _hp := pure_alloc_const $sz $al $pCur $sCur (by decide) (by omega) (by omega)
  have hall := hdeps.alloc_ok $pCur $sCur
  sym_call hall
  refine reaches_x29SimdPres hpres ‹CalleeSavedPreserved _ _› fun hpres => ?_
  clear ‹CalleeSavedPreserved _ _›
  refine reaches_pull_alloc4 fun $pId _heq ⟨$hneId, _hal16, _, hbnd_raw⟩ => ?_
  rw [_heq] at *; clear _heq
  have _hsz : (BitVec.ofNat 64 $sz).toNat = $sz := rfl
  try rw [_hsz] at hbnd_raw
  try rw [_hsz]
  clear _hsz
  have $hbndId : ($pId).toNat + $sz ≤ 2 ^ 64 := (by omega)
  clear hbnd_raw))

/-- `N = 1` basis path (`0x0a90 .. 0x0ae8`). -/
theorem basis_case_n1
    {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sp' ptVecPtr : BitVec 64) (ys : List GF16) (j physAt584 slotsAt584 : Nat)
    (rb0 rb : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn1 : ys.length = 1) (hsp_align : sp'.toNat % 16 = 0)
    (hphys : basisMaxPhysCost ys.length ≤ physAt584)
    (hslots : basisMaxSlotsCost ys.length ≤ slotsAt584)
    (hsp_c : rb.sp = sp') (hx29 : rb.x29 = rb0.x29)
    (hx24 : rb.x24 = BitVec.ofNat 64 ys.length) (hx27 : rb.x27 = 24#64) (hx28 : rb.x28 = ptVecPtr)
    (hv9 : rb.simd.v9.truncate 64 = 0x0003000200010000#64)
    (hv10 : rb.simd.v10.truncate 64 = 0x0004000400040004#64)
    (hd11 : d11To15 rb = d11To15 rb0)
    (hk_sum : LagrangeSumGoal ctx m sp' ptVecPtr ys j physAt584 slotsAt584 allocSN rb0 frameR postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0xa90)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
       ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToUninit (sp' + 0x360#64) 16 ∗ ptsToUninit (sp' + 0x370#64) 24 ∗
       ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       m.Heap physAt584 slotsAt584 ∗ frameR) postGoal := by
  have hrb : rb = { rb with sp := sp', x24 := 1#64, x27 := 24#64, x28 := ptVecPtr } := by
    rw [hn1] at hx24; clear hv9 hv10 hd11 hx29; cases rb; simp_all
  rw [hrb]; clear hrb hsp_c hx24 hx27 hx28
  have hpres : X29SimdPres rb0 { rb with sp := sp', x24 := 1#64, x27 := 24#64, x28 := ptVecPtr } :=
    ⟨hx29, hv9, hv10, hd11⟩
  have hcostP : mallocPhysCost 24 + mallocPhysCost 2 + mallocPhysCost 2 ≤ basisMaxPhysCost ys.length := by
    rw [hn1]; dsimp [basisMaxPhysCost]; omega
  have hcostS : mallocSlotsCost 24 + mallocSlotsCost 2 + mallocSlotsCost 2 ≤ basisMaxSlotsCost ys.length := by
    rw [hn1]; dsimp [basisMaxSlotsCost]; omega
  shim_alloc_fixed polysPtr, hp_ne, hp_bnd, 0xa90, 0xa9c, 24, 8, physAt584, slotsAt584
  sym_branch hbr_oom1; · exfalso; simp at hbr_oom1; exact hp_ne hbr_oom1
  sym_steps
  let pRem1 := physAt584 - mallocPhysCost 24; let sRem1 := slotsAt584 - mallocSlotsCost 24
  shim_alloc_fixed r0, hr0_ne, hr0_bnd, 0xaa8, 0xab4, 2, 2, pRem1, sRem1
  sym_steps; sym_branch hbr_oom2; · exfalso; simp at hbr_oom2; exact hr0_ne hbr_oom2
  rw [show ptsToUninit polysPtr 24 = (ptsToUninit polysPtr 16 ∗ ptsToUninit (polysPtr + 16#64) 8) by
    exact ptsToUninit_add (m := 16) (n := 8) (by decide)]
  sym_steps to 0xad0
  have hbasis1 : completeBasisPolys (PolyEncoder.enumeratePts 0 ys) = [⟨[⟨0x0001#16⟩]⟩] := by
    unfold completeBasisPolys; rw [enumeratePts_length, hn1]; rfl
  have hpack_slice :
      (ptsTo polysPtr .full (leBytes64 1#64 ++ leBytes64 r0) ∗
       ptsTo (polysPtr + 16#64) .full (leBytes64 1#64) ∗
       ptsTo r0 .full (leBytes16 1#16) ∗ m.Block r0 2) ⊢
      PolySliceOwn m.Block polysPtr .full (completeBasisPolys (PolyEncoder.enumeratePts 0 ys)) := by
    rw [hbasis1, ptsTo_u64_pair]; dsimp only [PolySliceOwn]
    have hu64 : ptsTo (polysPtr + 16#64) .full (leBytes64 1#64) = ptsToU64 (polysPtr + 16#64) .full 1#64 := rfl
    have hgf1 : ptsTo r0 .full (leBytes16 1#16) = ptsTo r0 .full (gf16ListLeBytes [⟨0x0001#16⟩]) := rfl
    rw [hu64, hgf1, sepConj_emp, sepConj_assoc]
    exact polyOwn_of_exact m.Block polysPtr r0 ⟨[⟨0x0001#16⟩]⟩ 1 rfl (by decide) (by decide)
      hp_bnd hr0_ne (by omega) hr0_bnd
  refine reaches_perm_from_2nd
    (alloc_outbuf_ad0 m hpl hcode hdeps sp' ptVecPtr polysPtr ys j
      (pRem1 - mallocPhysCost 2) (sRem1 - mallocSlotsCost 2) physAt584 slotsAt584
      rb0 _ frameR postGoal
      (by omega) (by omega) hsp_align hp_ne (by omega) (by rw [hn1]; simpa using hp_bnd)
      (by dsimp [pRem1]; rw [hn1, Nat.mul_one] at *; omega) (by dsimp [sRem1]; rw [hn1, Nat.mul_one] at *; omega)
      (by dsimp [pRem1]; rw [hn1, Nat.mul_one] at *; omega) (by dsimp [sRem1]; rw [hn1, Nat.mul_one] at *; omega)
      rfl hpres.x29 (by rw [hn1]; rfl) rfl (by rw [hn1]) rfl rfl
      hpres.d9 hpres.d10 hpres.d11 hk_sum)
    (by rw [show 24 * ys.length = 24 by rw [hn1]]; sep_rw [hpack_slice]; sep_perm)

/-! ## 3. `N = 3` (`0x0680 .. 0x0740 -> 0x0ae8`) -/

set_option maxHeartbeats 400000 in
private theorem basis_case_n3_tail {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sp' ptVecPtr polysPtr r0 r1 : BitVec 64) (ys : List GF16)
    (j physAt584 slotsAt584 : Nat)
    (rb0 rb : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn3 : ys.length = 3) (hsp_align : sp'.toNat % 16 = 0)
    (hphys : basisMaxPhysCost ys.length ≤ physAt584)
    (hslots : basisMaxSlotsCost ys.length ≤ slotsAt584)
    (hp_ne : polysPtr ≠ 0#64) (hp_al8 : polysPtr.toNat % 8 = 0) (hp_bnd : polysPtr.toNat + 72 ≤ 2 ^ 64)
    (hr0_ne : r0 ≠ 0#64) (hr0_al2 : r0.toNat % 2 = 0) (hr0_bnd : r0.toNat + 6 ≤ 2 ^ 64)
    (hr1_ne : r1 ≠ 0#64) (hr1_al2 : r1.toNat % 2 = 0) (hr1_bnd : r1.toNat + 6 ≤ 2 ^ 64)
    (hsp_c : rb.sp = sp') (hx19 : rb.x19 = 3#64) (hx21 : rb.x21 = polysPtr)
    (hx24 : rb.x24 = 3#64) (hx27 : rb.x27 = 24#64) (hx28 : rb.x28 = ptVecPtr)
    (hpres0 : X29SimdPres rb0 rb)
    (hk_sum : LagrangeSumGoal ctx m sp' ptVecPtr ys j physAt584 slotsAt584 allocSN rb0 frameR postGoal) :
    let pR2 := physAt584 - mallocPhysCost 72 - mallocPhysCost 6 - mallocPhysCost 6
    let sR2 := slotsAt584 - mallocSlotsCost 72 - mallocSlotsCost 6 - mallocSlotsCost 6
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x6f8)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
       ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToUninit (sp' + 0x360#64) 16 ∗ ptsToUninit (sp' + 0x370#64) 24 ∗
       ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       ptsTo polysPtr .full (leBytes64 3#64 ++ leBytes64 r0) ∗
       ptsTo (polysPtr + 0x10#64) .full (leBytes64 3#64) ∗
       ptsTo (polysPtr + 0x18#64) .full (leBytes64 3#64 ++ leBytes64 r1) ∗
       ptsTo (polysPtr + 0x28#64) .full (leBytes64 3#64) ∗
       ptsToUninit (polysPtr + 0x30#64) 16 ∗ ptsToUninit (polysPtr + 0x40#64) 8 ∗
       m.Block polysPtr 72 ∗
       ptsTo r0 .full (gf16ListLeBytes [⟨0x0001#16⟩, ⟨0x8804#16⟩, ⟨0x8805#16⟩]) ∗ m.Block r0 6 ∗
       ptsTo r1 .full (gf16ListLeBytes [⟨0x0000#16⟩, ⟨0xf007#16⟩, ⟨0xf006#16⟩]) ∗ m.Block r1 6 ∗
       m.Heap pR2 sR2 ∗ frameR) postGoal := by
  intro pR2 sR2
  have hrb : rb = { rb with sp := sp', x19 := 3#64, x21 := polysPtr, x24 := 3#64, x27 := 24#64, x28 := ptVecPtr } := by
    clear hpres0; cases rb; simp_all
  rw [hrb]; clear hrb hsp_c hx19 hx21 hx24 hx27 hx28
  have hpres : X29SimdPres rb0 { rb with sp := sp', x19 := 3#64, x21 := polysPtr, x24 := 3#64, x27 := 24#64, x28 := ptVecPtr } :=
    hpres0.congr
  have hcostP : mallocPhysCost 72 + 4 * mallocPhysCost 6 ≤ basisMaxPhysCost ys.length := by
    rw [hn3]; dsimp [basisMaxPhysCost]; omega
  have hcostS : mallocSlotsCost 72 + 4 * mallocSlotsCost 6 ≤ basisMaxSlotsCost ys.length := by
    rw [hn3]; dsimp [basisMaxSlotsCost]; omega
  shim_alloc_fixed r2, hr2_ne, hr2_bnd, 0x6f8, 0x704, 6, 2, pR2, sR2
  sym_branch hbr_o3; · exfalso; simp at hbr_o3; exact hr2_ne hbr_o3
  rw [show ptsToUninit r2 6 = (ptsToUninit r2 4 ∗ ptsToUninit (r2 + 4#64) 2) by exact ptsToUninit_add (m := 4) (n := 2) (by decide)]
  sym_steps
  let pR3 := pR2 - mallocPhysCost 6; let sR3 := sR2 - mallocSlotsCost 6
  shim_alloc_fixed outBufPtr, hout_ne, hout_bnd, 0x72c, 0x738, 6, 2, pR3, sR3
  sym_branch hbr_ok
  · have hbasis3 : completeBasisPolys (PolyEncoder.enumeratePts 0 ys) = constPolysToPolys cp3Polys := by
      unfold completeBasisPolys; rw [enumeratePts_length, hn3]; rfl
    have hrow2 : (ptsTo r2 .full (leBytes32 0x78030000#32) ∗ ptsTo (r2 + 4#64) .full (leBytes16 0x7803#16)) =
        ptsTo r2 .full (gf16ListLeBytes [⟨0x0000#16⟩, ⟨0x7803#16⟩, ⟨0x7803#16⟩]) := by
      have h := ptsTo_append (addr := r2) (dq := .full) (bs1 := leBytes32 0x78030000#32) (bs2 := leBytes16 0x7803#16) (by decide)
      exact h.symm.trans (congrArg (ptsTo r2 .full) rfl)
    have hsb (off : Nat) (ho : off + 24 ≤ 72 := by decide) :
        (polysPtr + BitVec.ofNat 64 off).toNat + 24 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
    have hu64 (a w : BitVec 64) : ptsTo a .full (leBytes64 w) = ptsToU64 a .full w := rfl
    refine reaches_perm_from_2nd
      (hk_sum polysPtr outBufPtr _ (by omega) hp_ne hp_al8 (by rw [hn3]; exact hp_bnd)
        hout_ne (by omega) (by rw [hn3]; exact hout_bnd)
        rfl hpres.x29 rfl (by rw [hn3]; rfl) rfl (by rw [hn3]) rfl rfl
        hpres.d9 hpres.d10 hpres.d11) ?_
    rw [hbasis3, show 24 * ys.length = 72 by rw [hn3], show 2 * ys.length = 6 by rw [hn3]]
    dsimp only [constPolysToPolys, cp3Polys, List.map, PolyConst.toPoly, PolySliceOwn]
    simp only [BitVec.add_assoc, ptsTo_u64_pair, hu64, sepConj_emp]
    sep_rw [hrow2]
    have hp0 := polyOwn_of_exact m.Block polysPtr r0 ⟨[⟨0x0001#16⟩, ⟨0x8804#16⟩, ⟨0x8805#16⟩]⟩ 3
      rfl (by decide) (by decide) (by omega) hr0_ne hr0_al2 hr0_bnd
    have hp1 := polyOwn_of_exact m.Block (polysPtr + 0x18#64) r1 ⟨[⟨0x0000#16⟩, ⟨0xf007#16⟩, ⟨0xf006#16⟩]⟩ 3
      rfl (by decide) (by decide) (hsb 0x18) hr1_ne hr1_al2 hr1_bnd
    have hp2 := polyOwn_of_exact m.Block (polysPtr + 0x30#64) r2 ⟨[⟨0x0000#16⟩, ⟨0x7803#16⟩, ⟨0x7803#16⟩]⟩ 3
      rfl (by decide) (by decide) (hsb 0x30) hr2_ne (by omega) hr2_bnd
    simp only [BitVec.add_assoc] at hp1 hp2
    sep_rw [hp0]; sep_rw [hp1]; sep_rw [hp2]
    sep_rw [m.Heap_mono (show physAt584 - basisMaxPhysCost ys.length ≤ pR3 - mallocPhysCost 6 by
                          dsimp [pR3, pR2]; omega)
                        (show slotsAt584 - basisMaxSlotsCost ys.length ≤ sR3 - mallocSlotsCost 6 by
                          dsimp [sR3, sR2]; omega)]
    sep_perm
  · exfalso; simp [hout_ne] at hbr_ok

set_option maxHeartbeats 400000 in
/-- `N = 3` basis path (`0x0680 .. 0x0740 -> 0x0ae8`). -/
theorem basis_case_n3
    {allocSN deallocSN reallocSN : Nat}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (sp' ptVecPtr : BitVec 64) (ys : List GF16)
    (j physAt584 slotsAt584 : Nat)
    (rb0 rb : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hn3 : ys.length = 3) (hsp_align : sp'.toNat % 16 = 0)
    (hphys : basisMaxPhysCost ys.length ≤ physAt584)
    (hslots : basisMaxSlotsCost ys.length ≤ slotsAt584)
    (hsp_c : rb.sp = sp') (hx29 : rb.x29 = rb0.x29)
    (hx24 : rb.x24 = BitVec.ofNat 64 ys.length) (hx27 : rb.x27 = 24#64) (hx28 : rb.x28 = ptVecPtr)
    (hv9 : rb.simd.v9.truncate 64 = 0x0003000200010000#64)
    (hv10 : rb.simd.v10.truncate 64 = 0x0004000400040004#64)
    (hd11 : d11To15 rb = d11To15 rb0)
    (hk_sum : LagrangeSumGoal ctx m sp' ptVecPtr ys j physAt584 slotsAt584 allocSN rb0 frameR postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x680)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' allocSN ∗
       ptsToU64 (sp' + 0x48#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (sp' + 0xc0#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToUninit (sp' + 0x360#64) 16 ∗ ptsToUninit (sp' + 0x370#64) 24 ∗
       ptsTo ptVecPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       m.Heap physAt584 slotsAt584 ∗ frameR) postGoal := by
  have hrb : rb = { rb with sp := sp', x24 := 3#64, x27 := 24#64, x28 := ptVecPtr } := by
    rw [hn3] at hx24; clear hv9 hv10 hd11 hx29; cases rb; simp_all
  rw [hrb]; clear hrb hsp_c hx24 hx27 hx28
  have hpres : X29SimdPres rb0 { rb with sp := sp', x24 := 3#64, x27 := 24#64, x28 := ptVecPtr } :=
    ⟨hx29, hv9, hv10, hd11⟩
  have hcostP : mallocPhysCost 72 + 4 * mallocPhysCost 6 ≤ basisMaxPhysCost ys.length := by
    rw [hn3]; dsimp [basisMaxPhysCost]; omega
  have hcostS : mallocSlotsCost 72 + 4 * mallocSlotsCost 6 ≤ basisMaxSlotsCost ys.length := by
    rw [hn3]; dsimp [basisMaxSlotsCost]; omega
  shim_alloc_fixed polysPtr, hp_ne, hp_bnd, 0x680, 0x68c, 72, 8, physAt584, slotsAt584
  sym_branch hbr_o0; · exfalso; simp at hbr_o0; exact hp_ne hbr_o0
  have hp72_split : ptsToUninit polysPtr 72 =
      (ptsToUninit polysPtr 16 ∗ ptsToUninit (polysPtr + 0x10#64) 8 ∗
       ptsToUninit (polysPtr + 0x18#64) 16 ∗ ptsToUninit (polysPtr + 0x28#64) 8 ∗
       ptsToUninit (polysPtr + 0x30#64) 16 ∗ ptsToUninit (polysPtr + 0x40#64) 8) := by
    rw [show (72 : Nat) = 16 + (8 + (16 + (8 + (16 + 8)))) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [hp72_split]; sym_steps
  let pR0 := physAt584 - mallocPhysCost 72; let sR0 := slotsAt584 - mallocSlotsCost 72
  shim_alloc_fixed r0, hr0_ne, hr0_bnd, 0x698, 0x6a4, 6, 2, pR0, sR0
  sym_steps; sym_branch hbr_o1; · exfalso; simp at hbr_o1; exact hr0_ne hbr_o1
  rw [show ptsToUninit r0 6 = (ptsToUninit r0 4 ∗ ptsToUninit (r0 + 4#64) 2) by exact ptsToUninit_add (m := 4) (n := 2) (by decide)]
  sym_steps
  let pR1 := pR0 - mallocPhysCost 6; let sR1 := sR0 - mallocSlotsCost 6
  shim_alloc_fixed r1, hr1_ne, hr1_bnd, 0x6cc, 0x6d8, 6, 2, pR1, sR1
  sym_branch hbr_o2; · exfalso; simp at hbr_o2; exact hr1_ne hbr_o2
  rw [show ptsToUninit r1 6 = (ptsToUninit r1 4 ∗ ptsToUninit (r1 + 4#64) 2) by exact ptsToUninit_add (m := 4) (n := 2) (by decide)]
  sym_steps
  have hrow0 : (ptsTo r0 .full (leBytes32 0x88040001#32) ∗ ptsTo (r0 + 4#64) .full (leBytes16 0x8805#16)) =
      ptsTo r0 .full (gf16ListLeBytes [⟨0x0001#16⟩, ⟨0x8804#16⟩, ⟨0x8805#16⟩]) := by
    have h := ptsTo_append (addr := r0) (dq := .full) (bs1 := leBytes32 0x88040001#32) (bs2 := leBytes16 0x8805#16) (by decide)
    exact h.symm.trans (congrArg (ptsTo r0 .full) rfl)
  have hrow1 : (ptsTo r1 .full (leBytes32 0xf0070000#32) ∗ ptsTo (r1 + 4#64) .full (leBytes16 0xf006#16)) =
      ptsTo r1 .full (gf16ListLeBytes [⟨0x0000#16⟩, ⟨0xf007#16⟩, ⟨0xf006#16⟩]) := by
    have h := ptsTo_append (addr := r1) (dq := .full) (bs1 := leBytes32 0xf0070000#32) (bs2 := leBytes16 0xf006#16) (by decide)
    exact h.symm.trans (congrArg (ptsTo r1 .full) rfl)
  refine reaches_perm_from_2nd
    (basis_case_n3_tail m hpl hcode hdeps sp' ptVecPtr polysPtr r0 r1 ys j physAt584 slotsAt584
      rb0 _ frameR postGoal hn3 hsp_align hphys hslots
      hp_ne (by omega) hp_bnd hr0_ne (by omega) hr0_bnd hr1_ne (by omega) hr1_bnd
      rfl rfl rfl rfl rfl rfl hpres.congr hk_sum) ?_
  sep_rw [hrow0]; sep_rw [hrow1]; sep_perm

end SmallCases

end LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall
