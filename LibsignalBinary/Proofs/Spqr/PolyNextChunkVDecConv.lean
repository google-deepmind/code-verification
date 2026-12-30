/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import GeneratedLean.SpqrAtoms
import GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp
import LibsignalBinary.Proofs.Spqr.Gf16Reduce
import LibsignalBinary.Proofs.Spqr.PolyEval
import LibsignalBinary.Proofs.Spqr.PolyDropBase
import LibsignalBinary.Proofs.Spqr.PolyDrop16
import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecEnum
import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecTables
import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBasisGen
import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecSum
import LibsignalBinary.Proofs.Common.FastSep

/-!
# V5 Conversion, Scan, & Entry Proofs for `<PolyEncoder as Encoder>::next_chunk` (`PolyNextChunkVDecConv`)

Completes the V5 proof of `spqrPolyNextChunk_l2` by chaining `B18..B34` (16 dummy-poly init),
`B35..B145` (16-slot `Point → Poly` conversion via `VDecEnum`/`VDecTables`/`VDecBasisGen`/`VDecSum`),
`B146 → B185` (`memcpy` + `drop16` + tag=1 install), `B9..B17` (`.points` scan & post-conversion
`.polys` loop), and `B0..B1`/`B8` (entry, 32 B output allocation, `.rodata` setup).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecConv
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_zero ptsToUninit_add ptsTo_uninit_of_full
  sepConj_emp emp_sepConj sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  pers_dup bupd_intro bupd_mono bupd_sepConj bupd_frame_r
  length_leBytes16 length_leBytes32 length_leBytes64 length_leBytes128
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom RODataAtomLoaded roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost MAX_MALLOC_REQ)
open CryptoVerification.LibsignalSpqrV1 (GF16 Poly Point PolyEncoder)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes
  PolyOwn PolySliceOwn PointOwn PointSliceOwn ChunkOwn
)
open LibsignalBinary.Proofs.Spqr.CpuCheck (storageAtom)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.Gf16Reduce (reduceBytesAtom)
open LibsignalBinary.Proofs.Spqr.PolyEval (
  polyComputeAtVal polyComputeAtPhysNeed polyComputeAtPhysCost polyComputeAtSlotsCost
  polyComputeAtOnceInvSpec polyComputeAtOncePost_to_inv
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (pointSliceOwn_eq_flatVecSliceOwn)
open LibsignalBinary.Proofs.Spqr.PolyDrop16 (dropGlueFlat16Spec)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  PolyEncoderNextChunkMaxOk pointsToPolysVal fromCompletePointsVal fromCompletePointsVal_length
  pointAtVal chunkAtLoopVal polyNextChunkVal
  nextChunkPhysCost nextChunkSlotsCost
  SpqrPolyNextChunkPlacement SpqrPolyNextChunkCodeCtx
  roData_cst16_off280 roData_cst16_off230 roData_cst16_off290
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase (
  pnProg pnExt pnCtx pnRegsOfGpr pnV4GprSpec
  pnExt_noAlloc pnExt_alloc pnExt_computeAt pnExt_memcpy pnExt_drop16
  PolyEncoderNextChunkBound pts_le_65536_of_bound
  evalListPhys evalListSlots interpListPhys interpListSlots
  evalListPhys_drop evalListSlots_drop interpListPhys_drop interpListSlots_drop
  points_conv_phys_le points_conv_slots_le
  chunkAtLoopVal_step pointAtVal_polys pointAtVal_points_lt pointAtVal_points_ge chunkAtLoopVal_polys_fst
  ptsToU64_eq_u32_pad0
  PnRodataSlots pnRodataSlots_to_uninit SimdRegsOk simdRegsOk_of_preserveLow64
  DummyPoly1Own DummyPoly1SliceOwn OptPtVecBlock
  bv_add_ofNat_add polySliceOwn_append polySliceOwn_focus pointSliceOwn_focus
  pnCorePost v5_epilogue_186 v5_polys_loop_2
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecEnum (pack4h pack8h v5_enum_35)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecTables (
  atom191 atom192 atom193 atom194
  basisMaxPhysCost basisMaxSlotsCost lagrangeSumPhysCost lagrangeSumSlotsCost
  pointInterpPhysNeed_split pointInterpSlotsNeed_split
  ptsTo_weaken_uninit ptsToU64_weaken_uninit v5_tables_dispatch_52
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBasisGen (OnesSimdSlots v5_basis_gen_80)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecSum (
  SlotWritebackCont v5_empty_sum_98 v5_lagrange_sum_104
)
open LibsignalBinary.Generated.Spqr (
  cst8_off28Atom cst8_off30Atom
  cst16_off230Atom cst16_off240Atom cst16_off250Atom cst16_off260Atom
  cst16_off270Atom cst16_off280Atom cst16_off290Atom cst16_off2a0Atom
)
open ProofLib.V4 (Val)

/-! ## 1. Read-Only Data Bundle & Pure/Sep Helpers -/

private theorem sepConj_pure_pull_r (A : SepProp) (φ : Prop) : (A ∗ ⌜φ⌝) = (⌜φ⌝ ∗ A) :=
  AtomSep.sepConj_comm A ⌜φ⌝

private theorem sepConj_pure_pull_r' (A B : SepProp) (φ : Prop) :
    (A ∗ ⌜φ⌝ ∗ B) = (⌜φ⌝ ∗ A ∗ B) := by
  rw [← sepConj_assoc, AtomSep.sepConj_comm A ⌜φ⌝, sepConj_assoc]

/-- Persistent `.rodata` atoms needed along the `.points` path of `PolyEncoder::next_chunk`. -/
private def PnRoDataAtoms (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr cst8_off28Atom.id) .discarded cst8_off28Atom.bytes ∗
  ptsTo (pl.atomAddr cst8_off30Atom.id) .discarded cst8_off30Atom.bytes ∗
  ptsTo (pl.atomAddr cst16_off230Atom.id) .discarded cst16_off230Atom.bytes ∗
  ptsTo (pl.atomAddr cst16_off240Atom.id) .discarded cst16_off240Atom.bytes ∗
  ptsTo (pl.atomAddr cst16_off250Atom.id) .discarded cst16_off250Atom.bytes ∗
  ptsTo (pl.atomAddr cst16_off260Atom.id) .discarded cst16_off260Atom.bytes ∗
  ptsTo (pl.atomAddr cst16_off270Atom.id) .discarded cst16_off270Atom.bytes ∗
  ptsTo (pl.atomAddr cst16_off280Atom.id) .discarded cst16_off280Atom.bytes ∗
  ptsTo (pl.atomAddr cst16_off290Atom.id) .discarded cst16_off290Atom.bytes ∗
  ptsTo (pl.atomAddr cst16_off2a0Atom.id) .discarded cst16_off2a0Atom.bytes ∗
  RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
  RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗
  RODataAtomLoaded reduceBytesAtom pl

private theorem ro_bytes_of_loaded (atom : ObjDataAtom) (pl : LinkPlacement)
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
  roDataAtomLoaded_noRelocs hnorel hlen

private theorem pnRoDataAtoms_of_ctx {pl : LinkPlacement} (hpl : SpqrPolyNextChunkPlacement pl) :
    SpqrPolyNextChunkCodeCtx pl ⊢ PnRoDataAtoms pl := by
  have h1 : SpqrPolyNextChunkCodeCtx pl ⊢ RODataAtomLoaded cst16_off230Atom pl :=
    Entails.trans (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel) (roData_cst16_off230 hpl)
  have h2 : SpqrPolyNextChunkCodeCtx pl ⊢ RODataAtomLoaded cst16_off280Atom pl :=
    Entails.trans (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel) (roData_cst16_off280 hpl)
  have h3 : SpqrPolyNextChunkCodeCtx pl ⊢ RODataAtomLoaded cst16_off290Atom pl :=
    Entails.trans (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel) (roData_cst16_off290 hpl)
  have hred : SpqrPolyNextChunkCodeCtx pl ⊢ RODataAtomLoaded reduceBytesAtom pl := by
    unfold SpqrPolyNextChunkCodeCtx LibsignalBinary.Proofs.Spqr.PolyEval.SpqrPolyEvalCodeCtx
      LibsignalBinary.Proofs.Spqr.Gf16Aux.Gf16CodeCtx; sep_cancel
  have hdup : ∀ {P A B : SepProp} [SepPersistent P], (P ⊢ A) → (P ⊢ B) → (P ⊢ A ∗ B) :=
    fun hA hB => Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono hA hB)
  unfold PnRoDataAtoms
  refine hdup (Entails.trans (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel) (ro_bytes_of_loaded cst8_off28Atom pl))
    (hdup (Entails.trans (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel) (ro_bytes_of_loaded cst8_off30Atom pl))
    (hdup (Entails.trans h1 (ro_bytes_of_loaded cst16_off230Atom pl))
    (hdup (Entails.trans (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel) (ro_bytes_of_loaded cst16_off240Atom pl))
    (hdup (Entails.trans (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel) (ro_bytes_of_loaded cst16_off250Atom pl))
    (hdup (Entails.trans (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel) (ro_bytes_of_loaded cst16_off260Atom pl))
    (hdup (Entails.trans (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel) (ro_bytes_of_loaded cst16_off270Atom pl))
    (hdup (Entails.trans h2 (ro_bytes_of_loaded cst16_off280Atom pl))
    (hdup (Entails.trans h3 (ro_bytes_of_loaded cst16_off290Atom pl))
    (hdup (Entails.trans (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel) (ro_bytes_of_loaded cst16_off2a0Atom pl))
    (hdup (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
    (hdup (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
    (hdup (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
    (hdup (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel) hred)))))))))))))

private theorem bjoin {A B A' B' : SepProp} (hA : A ⊢ |==> A') (hB : B ⊢ |==> B') :
    A ∗ B ⊢ |==> (A' ∗ B') :=
  Entails.trans (sepConj_mono hA hB) (bupd_sepConj _ _)

private theorem cst8_off28_val : word64OfBytesLE cst8_off28Atom.bytes 0 = 0x0003000200010000#64 := by decide
private theorem cst8_off30_val : word64OfBytesLE cst8_off30Atom.bytes 0 = 0x1000080004000200#64 := by decide
private theorem cst16_off230_val :
    word128OfBytesLE cst16_off230Atom.bytes 0 = (1#64 ++ 0#64 : BitVec 128) := by decide
private theorem pack8h_ones : pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16 =
    0x10001000100010001000100010001#128 := by decide
private theorem pack4h_ones : pack4h 1#16 1#16 1#16 1#16 = 0x1000100010001#128 := by decide

private theorem ptsTo_u128_pair64 (addr w0 w1 : BitVec 64) :
    ptsToU128 addr .full (w1 ++ w0) = (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1) := by
  have hb : leBytes128 (w1 ++ w0) = leBytes64 w0 ++ leBytes64 w1 := by
    simp only [leBytes128, leBytes64, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (apply BitVec.eq_of_getLsbD_eq; intro b hb
       simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
       simp [show b < 64 by omega, show 8 + b < 64 by omega, show 16 + b < 64 by omega,
         show 24 + b < 64 by omega, show 32 + b < 64 by omega, show 40 + b < 64 by omega,
         show 48 + b < 64 by omega, show 56 + b < 64 by omega,
         show ¬ (64 + b < 64) by omega, show ¬ (64 + (8 + b) < 64) by omega,
         show ¬ (64 + (16 + b) < 64) by omega, show ¬ (64 + (24 + b) < 64) by omega,
         show ¬ (64 + (32 + b) < 64) by omega, show ¬ (64 + (40 + b) < 64) by omega,
         show ¬ (64 + (48 + b) < 64) by omega, show ¬ (64 + (56 + b) < 64) by omega])
  unfold ptsToU128 ptsToU64; rw [hb, ptsTo_append (by simp), show (leBytes64 w0).length = 8 by simp]

private theorem ptsToU32_split_u16 (addr : BitVec 64) (w : BitVec 32) :
    ptsToU32 addr .full w =
      (ptsToU16 addr .full (w.setWidth 16) ∗
       ptsToU16 (addr + 2#64) .full ((w >>> 16).setWidth 16)) := by
  have hb : leBytes32 w = leBytes16 (w.setWidth 16) ++ leBytes16 ((w >>> 16).setWidth 16) := by
    simp only [leBytes32, leBytes16, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (apply BitVec.eq_of_getLsbD_eq; intro b hb
       simp [BitVec.getLsbD_ushiftRight,
         hb, show b < 16 by omega, show 8 + b < 16 by omega,
         show 16 + (8 + b) = 24 + b by omega])
  unfold ptsToU32 ptsToU16; rw [hb, ptsTo_append (by simp), show (leBytes16 (w.setWidth 16)).length = 2 by simp]

private theorem push_two_bytes_append (bufPtr : BitVec 64) (acc : List (BitVec 8)) (b0 b1 : BitVec 8)
    (hle : acc.length + 2 ≤ 32) :
    (ptsTo bufPtr .full acc ∗ ptsToU8 (bufPtr + BitVec.ofNat 64 acc.length) .full b0 ∗
     ptsToU8 (bufPtr + BitVec.ofNat 64 (acc.length + 1)) .full b1) =
    ptsTo bufPtr .full (acc ++ [b0, b1]) := by
  have h1 : (ptsTo bufPtr .full acc ∗ ptsToU8 (bufPtr + BitVec.ofNat 64 acc.length) .full b0) =
      ptsTo bufPtr .full (acc ++ [b0]) := by
    unfold ptsToU8; rw [← ptsTo_append (by simp; omega)]
  have h2 : (ptsTo bufPtr .full (acc ++ [b0]) ∗ ptsToU8 (bufPtr + BitVec.ofNat 64 (acc.length + 1)) .full b1) =
      ptsTo bufPtr .full ((acc ++ [b0]) ++ [b1]) := by
    unfold ptsToU8; rw [show acc.length + 1 = (acc ++ [b0]).length by simp, ← ptsTo_append (by simp; omega)]
  rw [← sepConj_assoc, h1, h2, List.append_assoc]; rfl

private theorem polyComputeAtPhysCost_le_need (len : Nat) :
    polyComputeAtPhysCost len ≤ polyComputeAtPhysNeed len := by
  cases len with
  | zero => simp only [polyComputeAtPhysCost, polyComputeAtPhysNeed, VerifiedLibraries.Mallocng.Pure.mallocRetainedCost]; omega
  | succ n =>
    cases n with
    | zero =>
      simp only [polyComputeAtPhysCost, polyComputeAtPhysNeed,
        VerifiedLibraries.Mallocng.Pure.mallocRetainedCost, VerifiedLibraries.Mallocng.Pure.reallocPhysCost]; omega
    | succ k => simp only [polyComputeAtPhysCost, polyComputeAtPhysNeed, VerifiedLibraries.Mallocng.Pure.mallocRetainedCost]; omega

/-- Backing heap resources + pure header invariants of a `PolyOwn`, independent of the 24 B header slot address. -/
private def PolyPayload (block : BitVec 64 → Nat → SepProp) (p : Poly) (bs24 : List (BitVec 8)) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    let bs := gf16ListLeBytes p.coefficients
    let len := bs.length / 2
    ⌜bs24 = leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 len) ∧
      bs.length = len * 2 ∧ len ≤ cap ∧ cap < 2 ^ 63 ∧ cap * 2 < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 2 = 0 ∧ bufPtr.toNat + cap * 2 ≤ 2 ^ 64⌝ ∗
    (if cap = 0 then emp
     else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (len * 2)) ((cap - len) * 2) ∗
       block bufPtr (cap * 2))

private def PolySlicePayload (block : BitVec 64 → Nat → SepProp) : List Poly → List (BitVec 8) → SepProp
  | [], bs => ⌜bs = []⌝
  | p :: ps, bs =>
    ∃ₛ bs24 : List (BitVec 8), ∃ₛ bsRest : List (BitVec 8),
      ⌜bs = bs24 ++ bsRest ∧ bs24.length = 24⌝ ∗
      PolyPayload block p bs24 ∗ PolySlicePayload block ps bsRest

private theorem polyOwn_to_bytes24 (block : BitVec 64 → Nat → SepProp) (base : BitVec 64) (p : Poly) :
    PolyOwn block base .full p ⊢
      ∃ₛ bs24 : List (BitVec 8), ⌜bs24.length = 24⌝ ∗ ptsTo base .full bs24 ∗ PolyPayload block p bs24 := by
  unfold PolyOwn SpqrFlatVecOwn PolyPayload
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro ⟨_, h1, h2, h3, h4, h5, h6, h7⟩
  let bs := gf16ListLeBytes p.coefficients
  let len := bs.length / 2
  let bs24 := leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 len)
  have hpts : (ptsToU64 base .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (base + 8#64) .full bufPtr ∗
      ptsToU64 (base + 16#64) .full (BitVec.ofNat 64 len)) = ptsTo base .full bs24 := by
    unfold ptsToU64; dsimp only [bs24]
    rw [ptsTo_append (by simp), ptsTo_append (by simp), List.length_append,
        show (leBytes64 (BitVec.ofNat 64 cap)).length = 8 by simp,
        show (leBytes64 bufPtr).length = 8 by simp, show (8 : Nat) + 8 = 16 from rfl, sepConj_assoc]
  refine Entails.trans ?_ (sepExists_intro _ bs24)
  refine pure_sepConj_intro_left (by simp [bs24]) ?_
  refine Entails.trans (by rw [← hpts]; sep_perm : _ ⊢ ptsTo base .full bs24 ∗ _) ?_
  refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ cap))
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨rfl, h1, h2, h3, h4, h5, h6, h7⟩ ?_
  cases cap <;> simp [Entails.rfl]

private theorem polyOwn_of_bytes24 (block : BitVec 64 → Nat → SepProp) (base : BitVec 64) (p : Poly)
    (bs24 : List (BitVec 8)) (hbnd : base.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo base .full bs24 ∗ PolyPayload block p bs24) ⊢ PolyOwn block base .full p := by
  unfold PolyOwn SpqrFlatVecOwn PolyPayload
  refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_right _ _)) (sepExists_elim fun cap => ?_)
  refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_right _ _)) (sepExists_elim fun bufPtr => ?_)
  dsimp only
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
  refine pure_sepConj_elim_left fun ⟨hbs, h1, h2, h3, h4, h5, h6, h7⟩ => ?_
  let bs := gf16ListLeBytes p.coefficients
  let len := bs.length / 2
  have hpts : ptsTo base .full bs24 = (ptsToU64 base .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (base + 8#64) .full bufPtr ∗ ptsToU64 (base + 16#64) .full (BitVec.ofNat 64 len)) := by
    unfold ptsToU64; rw [hbs, ptsTo_append (by simp), ptsTo_append (by simp), List.length_append,
        show (leBytes64 (BitVec.ofNat 64 cap)).length = 8 by simp,
        show (leBytes64 bufPtr).length = 8 by simp, show (8 : Nat) + 8 = 16 from rfl, sepConj_assoc]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hbnd, h1, h2, h3, h4, h5, h6, h7⟩ ?_
  rw [hpts]; cases cap <;> (simp; sep_perm)

private theorem polySliceOwn_to_bytes (block : BitVec 64 → Nat → SepProp) :
    ∀ (base : BitVec 64) (ps : List Poly), ps.length ≤ 16 →
      PolySliceOwn block base .full ps ⊢
        ∃ₛ bs : List (BitVec 8), ⌜bs.length = 24 * ps.length⌝ ∗
          ptsTo base .full bs ∗ PolySlicePayload block ps bs
  | base, [], _ => by
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine pure_sepConj_intro_left rfl ?_
    simp only [PolySliceOwn, PolySlicePayload, ptsTo_nil, emp_sepConj]
    exact Entails.trans (Entails.of_eq (sepConj_emp emp).symm)
      (pure_sepConj_intro_left (φ := ([] : List (BitVec 8)) = []) rfl Entails.rfl) |>
      fun h => by simpa [sepConj_emp] using h
  | base, p :: ps, hle => by
    simp only [PolySliceOwn, List.length_cons]
    refine Entails.trans (sepConj_mono (polyOwn_to_bytes24 block base p)
      (polySliceOwn_to_bytes block (base + 24#64) ps (by simp at hle; omega))) ?_
    refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _)) (sepExists_elim fun bs24 => ?_)
    refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_right _ _)) (sepExists_elim fun bsR => ?_)
    refine Entails.trans (by sep_perm : _ ⊢ ⌜bs24.length = 24⌝ ∗ _) (pure_sepConj_elim_left fun h24 => ?_)
    refine Entails.trans (by sep_perm : _ ⊢ ⌜bsR.length = 24 * ps.length⌝ ∗ _) (pure_sepConj_elim_left fun hR => ?_)
    refine Entails.trans ?_ (sepExists_intro _ (bs24 ++ bsR))
    refine pure_sepConj_intro_left (by simp [h24, hR]; omega) ?_
    have hcat : (ptsTo base .full bs24 ∗ ptsTo (base + 24#64) .full bsR) = ptsTo base .full (bs24 ++ bsR) := by
      rw [ptsTo_append (by simp at hle; omega), h24]
    refine Entails.trans (by rw [← hcat]; sep_perm : _ ⊢ ptsTo base .full (bs24 ++ bsR) ∗ _) ?_
    refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ bs24))
    refine Entails.trans ?_ (sepExists_intro _ bsR)
    exact pure_sepConj_intro_left ⟨rfl, h24⟩ (by sep_perm)

private theorem polySliceOwn_of_bytes (block : BitVec 64 → Nat → SepProp) :
    ∀ (base : BitVec 64) (ps : List Poly) (bs : List (BitVec 8)),
      base.toNat + 24 * ps.length ≤ 2 ^ 64 → bs.length = 24 * ps.length →
      (ptsTo base .full bs ∗ PolySlicePayload block ps bs) ⊢ PolySliceOwn block base .full ps
  | base, [], bs, _, _ => by
    simp only [PolySliceOwn, PolySlicePayload]
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (pure_sepConj_elim_left fun h => ?_)
    subst h; simp [ptsTo_nil, Entails.rfl]
  | base, p :: ps, bs, hbnd, hbs_len => by
    simp only [PolySliceOwn, PolySlicePayload, List.length_cons] at hbnd hbs_len ⊢
    refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_right _ _)) (sepExists_elim fun bs24 => ?_)
    refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_right _ _)) (sepExists_elim fun bsR => ?_)
    refine Entails.trans (by sep_perm : _ ⊢ ⌜bs = bs24 ++ bsR ∧ bs24.length = 24⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨hbs, h24⟩ => ?_)
    have hbsR_len : bsR.length = 24 * ps.length := by
      have := congrArg List.length hbs; rw [List.length_append] at this; omega
    have hsp : ptsTo base .full bs = (ptsTo base .full bs24 ∗ ptsTo (base + 24#64) .full bsR) := by
      rw [hbs, ptsTo_append (by omega), h24]
    have hb24 : base.toNat + 24 ≤ 2 ^ 64 := by omega
    have hbR : (base + 24#64).toNat + 24 * ps.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add]; simp; omega
    refine Entails.trans (by rw [hsp]; sep_perm : _ ⊢
      (ptsTo base .full bs24 ∗ PolyPayload block p bs24) ∗
      (ptsTo (base + 24#64) .full bsR ∗ PolySlicePayload block ps bsR)) ?_
    exact sepConj_mono (polyOwn_of_bytes24 block base p bs24 hb24)
      (polySliceOwn_of_bytes block (base + 24#64) ps bsR hbR hbsR_len)

/-! ## 2. V5 External-Call & `|==>` Block Helpers -/

section Blocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
  (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
  (hwcapStackNeed : Nat) (hwcapInv : SepProp)
  (ab : ProofLib.V4.AllocaId → BitVec 64) (post : SepProp)

private theorem conv_call_alloc
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {F : SepProp}
    (pa sa : Nat) (szW alW : BitVec 64) (sz : Nat)
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 szW, .int .w64 alW])
    (hsz : szW.toNat = sz) (hsz1 : 1 ≤ sz) (hszMax : sz ≤ MAX_MALLOC_REQ)
    (hal : alW.toNat = 1 ∨ alW.toNat = 2 ∨ alW.toNat = 4 ∨ alW.toNat = 8 ∨ alW.toNat = 16)
    (halDiv : alW.toNat ∣ sz) (hpa : mallocPhysCost sz ≤ pa) (hsa : mallocSlotsCost sz ≤ sa)
    (hcont : ∀ ptr : BitVec 64, ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      (ptr.toNat + sz ≤ USER_VA_LIMIT ∧ ptr.toNat + sz ≤ 2 ^ 64) →
      (ptsToUninit ptr sz ∗ m.Block ptr sz ∗
       m.Heap (pa - mallocPhysCost sz) (sa - mallocSlotsCost sz) ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
        (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
        .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} ab
        (fun o _ => onExit o) rest (.int .w64 ptr :: env) k) :
    (m.Heap pa sa ∗ F) ⊢
    ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
      .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} ab
      (fun o _ => onExit o) (.call 1 2 argVars :: rest) env k := by
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
    (xs := [szW, alW]) (F := F) (by decide)
    (pnExt_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv pa sa)
    (by simp only [hArgs, List.map]) rfl ?_ ?_
  · dsimp only [VerifiedLibraries.RustStd.rdlAllocSpec]
    refine sepConj_mono_left F (pure_sepConj_intro_left ?_ Entails.rfl)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [pnRegsOfGpr, List.getD_cons_zero, hsz]; exact hsz1
    · simp only [pnRegsOfGpr, List.getD_cons_zero, hsz]; exact hszMax
    · simp only [pnRegsOfGpr, List.getD_cons_succ, List.getD_cons_zero]; omega
    · simp only [pnRegsOfGpr, List.getD_cons_succ, List.getD_cons_zero, hsz]
      exact Nat.le_of_dvd (by omega) halDiv
    · simp only [pnRegsOfGpr, List.getD_cons_zero, hsz]; exact hpa
    · simp only [pnRegsOfGpr, List.getD_cons_zero, hsz]; exact hsa
  · intro ptr
    dsimp only [pnV4GprSpec, VerifiedLibraries.RustStd.rdlAllocSpec, pnRegsOfGpr]
    simp only [List.getD_cons_zero, hsz]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + sz ≤ USER_VA_LIMIT ∧ ptr.toNat + sz ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hne, hal16, hb1, hb2⟩ => ?_
    exact Entails.trans (by sep_perm) (hcont ptr hne hal16 ⟨hb1, hb2⟩)

private theorem conv_call_memcpy
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {F : SepProp}
    (dq : Dfrac) (srcBs : List (BitVec 8)) (dst src lenW : BitVec 64)
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 dst, .int .w64 src, .int .w64 lenW])
    (hlen : srcBs.length = lenW.toNat)
    (hdst_b : dst.toNat + lenW.toNat ≤ 2 ^ 64) (hsrc_b : src.toNat + lenW.toNat ≤ 2 ^ 64)
    (hcont : ∀ mcRet : BitVec 64,
      (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
        (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
        .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} ab
        (fun o _ => onExit o) rest (.int .w64 mcRet :: env) k) :
    (ptsToUninit dst lenW.toNat ∗ ptsTo src dq srcBs ∗ F) ⊢
    ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
      .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} ab
      (fun o _ => onExit o) (.call 23 3 argVars :: rest) env k := by
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
    (xs := [dst, src, lenW]) (F := F) (by decide)
    (pnExt_memcpy m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv dq srcBs)
    (by simp only [hArgs, List.map]) rfl ?_ ?_
  · dsimp only [VerifiedLibraries.MuslRust.memcpyUninitSpec, pnRegsOfGpr]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    exact Entails.trans (by sep_perm) (sepConj_mono_left F (pure_sepConj_intro_left ⟨hlen, hdst_b, hsrc_b⟩ Entails.rfl))
  · intro mcRet
    dsimp only [pnV4GprSpec, VerifiedLibraries.MuslRust.memcpyUninitSpec, pnRegsOfGpr]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜mcRet = dst⌝ ∗ _) (pure_sepConj_elim_left fun _ => ?_)
    exact Entails.trans (by sep_perm) (hcont mcRet)

private theorem conv_call_drop16
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {F : SepProp}
    (basePtr : BitVec 64) (bss : List (List (BitVec 8))) (pa sa : Nat)
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 basePtr])
    (hbnd : basePtr.toNat + 16 * 24 ≤ 2 ^ 64) (hlen16 : bss.length = 16)
    (hcont :
      (ptsToUninit basePtr (16 * 24) ∗ m.Heap pa sa ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
        (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
        .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} ab
        (fun o _ => onExit o) rest env k) :
    (LibsignalBinary.Proofs.Spqr.PolyDropBase.FlatVecSliceOwn m.Block 2 2 basePtr bss ∗
     m.Heap pa sa ∗ F) ⊢
    ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
      .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} ab
      (fun o _ => onExit o) (.call 36 5 argVars :: rest) env k := by
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0
    (xs := [basePtr]) (F := F) (by decide)
    (pnExt_drop16 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv basePtr bss pa sa)
    (by simp only [hArgs, List.map]) rfl ?_ ?_
  · dsimp only [dropGlueFlat16Spec, pnRegsOfGpr]
    simp only [List.getD_cons_zero]
    exact Entails.trans (by sep_perm) (sepConj_mono_left F (pure_sepConj_intro_left ⟨trivial, hbnd, hlen16⟩ Entails.rfl))
  · dsimp only [pnV4GprSpec, dropGlueFlat16Spec]
    exact Entails.trans (by sep_perm) hcont

private theorem conv_call_computeAt
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {F : SepProp}
    (cPtr : BitVec 64) (dq : Dfrac) (p : Poly) (x : GF16) (pa sa : Nat)
    (lenW xW : BitVec 64)
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 cPtr, .int .w64 lenW, .int .w64 xW])
    (hlen : lenW = BitVec.ofNat 64 p.coefficients.length)
    (hx : xW.truncate 16 = x.value)
    (hcb : cPtr.toNat + 2 * p.coefficients.length ≤ 2 ^ 64)
    (hmax : 2 * p.coefficients.length ≤ MAX_MALLOC_REQ)
    (hpa : polyComputeAtPhysNeed p.coefficients.length ≤ pa)
    (hsa : polyComputeAtSlotsCost p.coefficients.length ≤ sa)
    (hcont : ∀ evalRes : BitVec 64,
      evalRes.truncate 16 = (polyComputeAtVal p x).value →
      (ptsTo cPtr dq (gf16ListLeBytes p.coefficients) ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap (pa - polyComputeAtPhysCost p.coefficients.length)
              (sa - polyComputeAtSlotsCost p.coefficients.length) ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
        (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
        .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} ab
        (fun o _ => onExit o) rest (.int .w64 evalRes :: env) k) :
    (ptsTo cPtr dq (gf16ListLeBytes p.coefficients) ∗
     ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
     m.Heap pa sa ∗ F) ⊢
    ProofLib.V4.wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
      .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} ab
      (fun o _ => onExit o) (.call 2 3 argVars :: rest) env k := by
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
    (xs := [cPtr, lenW, xW]) (F := F) (by decide)
    (pnExt_computeAt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      cPtr dq p x pa sa)
    (by simp only [hArgs, List.map]) rfl ?_ ?_
  · dsimp only [polyComputeAtOnceInvSpec, pnRegsOfGpr]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    exact Entails.trans (by sep_perm) (sepConj_mono_left F (pure_sepConj_intro_left ⟨trivial, hlen, hx, hcb, hmax, hpa, hsa⟩ Entails.rfl))
  · intro evalRes
    dsimp only [pnV4GprSpec, polyComputeAtOnceInvSpec, pnRegsOfGpr]
    simp only [List.getD_cons_zero]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜evalRes.truncate 16 = (polyComputeAtVal p x).value⌝ ∗ _)
      (pure_sepConj_elim_left fun heval => ?_)
    refine Entails.trans ?_ (hcont evalRes heval)
    exact Entails.trans (by sep_perm)
      (sepConj_mono_left _ (polyComputeAtOncePost_to_inv pl p.coefficients.length)) |>.trans (by sep_perm)

private theorem wpBlk_elim_bupd_35 (args : List Val) :
    (|==> (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 35 args) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 35 args := by
  prog_enter
  refine Entails.trans (bupd_mono ?_) (@AtomSep.IPM.ElimBupd.elim_bupd SepProp AtomSep.IPM.instIpmLogicAtomSep _ _)
  have h := ProofLib.V4.wpBlockTerm_elim
    (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
    .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {}
    GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp.spqrPolyNextChunk_l2 ab
    (PolyNextChunkVDecBase.pnRetPost post ab) (PolyNextChunkVDecBase.pnRetPost post ab)
    (fun o _ => onExit o) 35 args
  unfold ProofLib.V4.wpBlockStep at h
  rw [show GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp.spqrPolyNextChunk_l2.blocks[35]? = some _ from rfl] at h
  exact Entails.trans h (Entails.of_eq (emp_sepConj _))

private theorem wpBlk_elim_bupd_186 (selfPtr sretPtr idxW : BitVec 64) :
    (|==> (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 186
      [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 idxW, .int .w64 32#64]) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 186
      [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 idxW, .int .w64 32#64] := by
  prog_steps_block
  prog_enter
  refine Entails.trans (bupd_mono ?_) (@AtomSep.IPM.ElimBupd.elim_bupd SepProp AtomSep.IPM.instIpmLogicAtomSep _ _)
  have h186 := ProofLib.V4.wpBlockTerm_elim
    (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
    .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {}
    GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp.spqrPolyNextChunk_l2 ab
    (PolyNextChunkVDecBase.pnRetPost post ab) (PolyNextChunkVDecBase.pnRetPost post ab)
    (fun o _ => onExit o) 186 [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 idxW, .int .w64 32#64]
  have h186_blk : GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp.spqrPolyNextChunk_l2.blocks[186]? = some
      { params := [.int .w64, .int .w64, .int .w64, .int .w64],
        ops := [.pure (.const .w64 32#64) [], .pure (.cmp .ne .w64) [1, 0]],
        term := .condBr 0 204 [] 187 [5, 4, 3] } := rfl
  unfold ProofLib.V4.wpBlockStep at h186
  rw [h186_blk] at h186
  have h186' : (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 186
      [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 idxW, .int .w64 32#64] ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 187
        [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 idxW] :=
    Entails.trans (Entails.trans h186 (Entails.of_eq (emp_sepConj _))) (Entails.of_eq (emp_sepConj _))
  have h187 := ProofLib.V4.wpBlockTerm_elim
    (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
      (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o))
    .erased (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {}
    GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp.spqrPolyNextChunk_l2 ab
    (PolyNextChunkVDecBase.pnRetPost post ab) (PolyNextChunkVDecBase.pnRetPost post ab)
    (fun o _ => onExit o) 187 [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 idxW]
  unfold ProofLib.V4.wpBlockStep at h187
  rw [show GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp.spqrPolyNextChunk_l2.blocks[187]? = some _ from rfl] at h187
  exact Entails.trans h186' (Entails.trans h187 (Entails.of_eq (emp_sepConj _)))

private theorem pn_abs11 : ProofLib.Core.V5.blockAbsorbsBupd
    GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp.spqrPolyNextChunk_l2 16 11 false = true := by decide

/-! ## 3. Post-Conversion `.polys` Loop (`B11 → B13 → B9 → B10 / B186`) -/

private theorem v5_post_conv_b11 (fp : BitVec 64) (selfPtr sretPtr bufPtr : BitVec 64) (encIdx : BitVec 32)
    (polys : List Poly) (i : Nat) (acc : List (BitVec 8))
    (q0 q2 v8 v9 v10 : BitVec 128) (pa sa paEnd saEnd : Nat) (R : SepProp)
    (hlen16 : polys.length = 16) (hmax : ∀ p ∈ polys, 2 * p.coefficients.length ≤ MAX_MALLOC_REQ)
    (hi : i < 16) (hacc : acc.length = 2 * i)
    (hsret_b : sretPtr.toNat + 0x22 ≤ 2 ^ 64) (hbuf_ne : bufPtr ≠ 0#64)
    (hpa_ge : paEnd + evalListPhys (polys.drop i) ≤ pa)
    (hsa_ge : saEnd + evalListSlots (polys.drop i) ≤ sa)
    (hfin : ∀ pa' sa', paEnd ≤ pa' → saEnd ≤ sa' →
      (ptsTo sretPtr .full (acc ++ (chunkAtLoopVal (encIdx.setWidth 16) i (16 - i) { idx := encIdx, s := .polys polys }).2.toList) ∗
       ptsToU16 (sretPtr + 0x20#64) .full (encIdx.setWidth 16) ∗
       ptsToU32 (selfPtr + 0x188#64) .full (encIdx + 1#32) ∗
       PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap pa' sa' ∗ R) ⊢ post) :
    (ptsToUninit (ab 0) 48 ∗
     PnRodataSlots (ab 0) selfPtr ∗
     ptsToU64 (ab 0 + 200#64) .full (BitVec.ofNat 64 i) ∗
     ptsToUninit (ab 0 + 208#64) 64 ∗
     ptsToUninit (ab 0 + 272#64) 16 ∗
     ptsToUninit (ab 0 + 336#64) 120 ∗
     ptsToU64 (ab 0 + 456#64) .full 32#64 ∗
     ptsToU64 (ab 0 + 464#64) .full bufPtr ∗
     ptsToU64 (ab 0 + 472#64) .full (BitVec.ofNat 64 (2 * i)) ∗
     ptsToUninit (ab 0 + 480#64) 848 ∗
     ptsTo bufPtr .full acc ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) (32 - 2 * i) ∗
     m.Block bufPtr 32 ∗ ptsToUninit sretPtr 0x22 ∗
     ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
     PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
     ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
     m.Heap pa sa ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 11
      [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 (BitVec.zeroExtend 64 (encIdx.setWidth 16)),
       .int .w64 fp, .int .w64 (selfPtr + 8#64), .int .w64 (BitVec.ofNat 64 i), .int .w64 24#64,
       .v128 q2, .v128 0x1000100010001#128, .v128 q0, .v128 0x10001000100010001000100010001#128,
       .v128 v8, .v128 v9, .v128 v10] := by
  let idx16 := encIdx.setWidth 16
  suffices hloop : ∀ (rem i : Nat) (acc : List (BitVec 8)) (q0 q2 v8 v9 v10 : BitVec 128) (pa_i sa_i : Nat),
      i + rem = 16 → 1 ≤ rem → acc.length = 2 * i →
      paEnd + evalListPhys (polys.drop i) ≤ pa_i →
      saEnd + evalListSlots (polys.drop i) ≤ sa_i →
      (∀ pa' sa', paEnd ≤ pa' → saEnd ≤ sa' →
        (ptsTo sretPtr .full (acc ++ (chunkAtLoopVal idx16 i rem { idx := encIdx, s := .polys polys }).2.toList) ∗
         ptsToU16 (sretPtr + 0x20#64) .full idx16 ∗
         ptsToU32 (selfPtr + 0x188#64) .full (encIdx + 1#32) ∗
         PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         m.Heap pa' sa' ∗ R) ⊢ post) →
      (ptsToUninit (ab 0) 48 ∗
       PnRodataSlots (ab 0) selfPtr ∗
       ptsToU64 (ab 0 + 200#64) .full (BitVec.ofNat 64 i) ∗
       ptsToUninit (ab 0 + 208#64) 64 ∗
       ptsToUninit (ab 0 + 272#64) 16 ∗
       ptsToUninit (ab 0 + 336#64) 120 ∗
       ptsToU64 (ab 0 + 456#64) .full 32#64 ∗
       ptsToU64 (ab 0 + 464#64) .full bufPtr ∗
       ptsToU64 (ab 0 + 472#64) .full (BitVec.ofNat 64 (2 * i)) ∗
       ptsToUninit (ab 0 + 480#64) 848 ∗
       ptsTo bufPtr .full acc ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) (32 - 2 * i) ∗
       m.Block bufPtr 32 ∗ ptsToUninit sretPtr 0x22 ∗
       ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
       PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap pa_i sa_i ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 11
        [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 (BitVec.zeroExtend 64 idx16),
         .int .w64 fp, .int .w64 (selfPtr + 8#64), .int .w64 (BitVec.ofNat 64 i), .int .w64 24#64,
         .v128 q2, .v128 0x1000100010001#128, .v128 q0, .v128 0x10001000100010001000100010001#128,
         .v128 v8, .v128 v9, .v128 v10] by
    exact hloop (16 - i) i acc q0 q2 v8 v9 v10 pa sa (by omega) (by omega) hacc hpa_ge hsa_ge hfin
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro i acc q0 q2 v8 v9 v10 pa_i sa_i hsum _ hacc hpa_i hsa_i hfin_i
    have hi : i < 16 := by omega
    have hi_len : i < polys.length := by omega
    set pi := polys[i]'hi_len
    have hpi_max : 2 * pi.coefficients.length ≤ MAX_MALLOC_REQ := hmax pi (List.getElem_mem hi_len)
    have hpa_drop := evalListPhys_drop hi_len
    have hsa_drop := evalListSlots_drop hi_len
    have hpa_need : polyComputeAtPhysNeed pi.coefficients.length ≤ pa_i := by dsimp only [pi]; omega
    have hsa_need : polyComputeAtSlotsCost pi.coefficients.length ≤ sa_i := by dsimp only [pi]; omega
    have hpa_cost_le := polyComputeAtPhysCost_le_need pi.coefficients.length
    have h64_sp : ptsToUninit (ab 0 + 208#64) 64 =
        (ptsToUninit (ab 0 + 208#64) 16 ∗ ptsToUninit (ab 0 + 224#64) 16 ∗
         ptsToUninit (ab 0 + 240#64) 16 ∗ ptsToUninit (ab 0 + 256#64) 16) := by
      have h1 := ptsToUninit_add (addr := ab 0 + 208#64) (m := 16) (n := 48) (by decide)
      have h2 := ptsToUninit_add (addr := ab 0 + 224#64) (m := 16) (n := 32) (by decide)
      have h3 := ptsToUninit_add (addr := ab 0 + 240#64) (m := 16) (n := 16) (by decide)
      rw [BitVec.add_assoc] at h1 h2 h3
      exact h1.trans (congrArg _ (h2.trans (congrArg _ h3)))
    rw [h64_sp, polySliceOwn_focus m.Block (selfPtr + 8#64) .full polys hi_len]
    unfold PolyOwn SpqrFlatVecOwn
    simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun cap_i => sepExists_elim fun cPtr_i => ?_
    simp only [sepConj_assoc, sepConj_pure_pull_r']
    refine pure_sepConj_elim_left fun ⟨h24, hmul, hle_c, h63, h2c, hc_ne, hc_al, hcb⟩ => ?_
    have hlen_c := gf16ListLeBytes_length pi.coefficients
    have hdiv2 : (gf16ListLeBytes pi.coefficients).length / 2 = pi.coefficients.length := by omega
    rw [hdiv2] at hle_c ⊢
    simp only [↓reduceIte]
    have hopen_buf : (if cap_i = 0 then emp else ptsTo cPtr_i .full (gf16ListLeBytes pi.coefficients) ∗
        ptsToUninit (cPtr_i + BitVec.ofNat 64 (pi.coefficients.length * 2)) ((cap_i - pi.coefficients.length) * 2) ∗
        m.Block cPtr_i (cap_i * 2)) =
        (ptsTo cPtr_i .full (gf16ListLeBytes pi.coefficients) ∗
         if cap_i = 0 then emp else ptsToUninit (cPtr_i + BitVec.ofNat 64 (pi.coefficients.length * 2))
           ((cap_i - pi.coefficients.length) * 2) ∗ m.Block cPtr_i (cap_i * 2)) := by
      by_cases hc0 : cap_i = 0
      · subst hc0; have h0 : pi.coefficients = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [h0, gf16ListLeBytes, ptsTo_nil]
      · simp [hc0]
    have hcptr_b2 : cPtr_i.toNat + 2 * pi.coefficients.length ≤ 2 ^ 64 := by omega
    rw [hopen_buf]
    prog_steps_block
    have hidx_eq : BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 idx16))) =
        (GF16.new idx16).value := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [GF16.new, BitVec.truncate_eq_setWidth, hk]
    refine Entails.trans (by sep_perm) (conv_call_computeAt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
      hwcapStackNeed hwcapInv ab cPtr_i .full pi (GF16.new idx16) pa_i sa_i
      (BitVec.ofNat 64 pi.coefficients.length)
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 idx16)))
      rfl rfl hidx_eq hcptr_b2 hpi_max hpa_need hsa_need fun evalRes heval => ?_)
    prog_steps_block
    rename_i v8_1 hv8_1 v9_1 hv9_1 v10_1 hv10_1
    prog_branch_true by
      simp only [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    -- B13: store hi byte
    have hbuf_sp2 : ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) (32 - 2 * i) =
        (ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) 1 ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i + 1)) 1 ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * (i + 1))) (32 - 2 * (i + 1))) := by
      rw [show 32 - 2 * i = 1 + (1 + (32 - 2 * (i + 1))) by omega,
          ptsToUninit_add (by omega), ptsToUninit_add (by omega),
          bv_add_ofNat_add, bv_add_ofNat_add, show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
    have h2i_1 : BitVec.ofNat 64 (2 * i) + 1#64 = BitVec.ofNat 64 (2 * i + 1) := by rw [BitVec.ofNat_add]
    rw [hbuf_sp2]
    prog_steps_block
    prog_branch_true by
      simp only [bne_iff_ne]; rw [h2i_1]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    -- B9: store lo byte, reload 208/224/240/256 & 136
    unfold PnRodataSlots
    rw [h2i_1]
    prog_steps_block
    have hhi_b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 evalRes >>> 8 &&& 0xff#32)) =
        ((polyComputeAtVal pi (GF16.new idx16)).value >>> 8).setWidth 8 := by
      have hff : ∀ j : Fin 8, (0xff#32 : BitVec 32).getLsbD j.val = true := by decide
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hbit := congrArg (fun x : BitVec 16 => x.getLsbD (8 + k)) heval
      simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
        BitVec.getLsbD_ushiftRight, hk, hff ⟨k, hk⟩, decide_true, Bool.true_and, Bool.and_true,
        show 8 + k < 16 by omega, show 8 + k < 32 by omega,
        show k < 64 by omega] at hbit ⊢
      exact hbit
    have hlo_b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 evalRes)) =
        (polyComputeAtVal pi (GF16.new idx16)).value.setWidth 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hbit := congrArg (fun x : BitVec 16 => x.getLsbD k) heval
      simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
        show k < 16 by omega, show k < 32 by omega, show k < 64 by omega] at hbit ⊢
      exact hbit
    have h2i_2 : BitVec.ofNat 64 (2 * i) + 2#64 = BitVec.ofNat 64 (2 * (i + 1)) := by
      rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]; congr 1
    have hpush :
        (ptsTo bufPtr .full acc ∗
         ptsToU8 (bufPtr + BitVec.ofNat 64 (2 * i)) .full
           (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 evalRes >>> 8 &&& 0xff#32))) ∗
         ptsToU8 (bufPtr + BitVec.ofNat 64 (2 * i + 1)) .full
           (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 evalRes)))) =
        ptsTo bufPtr .full (acc ++ [((polyComputeAtVal pi (GF16.new idx16)).value >>> 8).setWidth 8,
          (polyComputeAtVal pi (GF16.new idx16)).value.setWidth 8]) := by
      rw [hhi_b, hlo_b, ← hacc]; exact push_two_bytes_append bufPtr acc _ _ (by omega)
    have hpoly_i :
        (ptsToU64 ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 cap_i) ∗
         ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 8#64) .full cPtr_i ∗
         ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 16#64) .full (BitVec.ofNat 64 pi.coefficients.length) ∗
         ptsTo cPtr_i .full (gf16ListLeBytes pi.coefficients) ∗
         (if cap_i = 0 then emp else ptsToUninit (cPtr_i + BitVec.ofNat 64 (pi.coefficients.length * 2))
           ((cap_i - pi.coefficients.length) * 2) ∗ m.Block cPtr_i (cap_i * 2))) ⊢
        PolyOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) .full pi := by
      unfold PolyOwn SpqrFlatVecOwn
      refine Entails.trans ?_ (sepExists_intro _ cap_i)
      refine Entails.trans ?_ (sepExists_intro _ cPtr_i)
      dsimp only; rw [hdiv2]; simp only [↓reduceIte]; rw [hopen_buf]
      exact pure_sepConj_intro_left ⟨h24, by rw [hdiv2] at hmul; exact hmul, hle_c, h63, h2c, hc_ne, hc_al, hcb⟩ (by sep_perm)
    have hreclose :
        (PolySliceOwn m.Block (selfPtr + 8#64) .full (polys.take i) ∗
         ptsToU64 ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 cap_i) ∗
         ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 8#64) .full cPtr_i ∗
         ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 16#64) .full (BitVec.ofNat 64 pi.coefficients.length) ∗
         ptsTo cPtr_i .full (gf16ListLeBytes pi.coefficients) ∗
         (if cap_i = 0 then emp else ptsToUninit (cPtr_i + BitVec.ofNat 64 (pi.coefficients.length * 2))
           ((cap_i - pi.coefficients.length) * 2) ∗ m.Block cPtr_i (cap_i * 2)) ∗
         PolySliceOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * (i + 1))) .full (polys.drop (i + 1))) ⊢
        PolySliceOwn m.Block (selfPtr + 8#64) .full polys := by
      rw [polySliceOwn_focus m.Block (selfPtr + 8#64) .full polys hi_len]
      exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ hpoly_i))
    have h64_back :
        (ptsToU128 (ab 0 + 208#64) .full q0 ∗
         ptsToU128 (ab 0 + 224#64) .full 0x10001000100010001000100010001#128 ∗
         ptsToU128 (ab 0 + 240#64) .full q2 ∗
         ptsToU128 (ab 0 + 256#64) .full 0x1000100010001#128) ⊢
        |==> ptsToUninit (ab 0 + 208#64) 64 := by
      rw [h64_sp]
      exact bjoin ((length_leBytes128 _).symm ▸ ptsTo_uninit_of_full _ _)
        (bjoin ((length_leBytes128 _).symm ▸ ptsTo_uninit_of_full _ _)
        (bjoin ((length_leBytes128 _).symm ▸ ptsTo_uninit_of_full _ _)
          ((length_leBytes128 _).symm ▸ ptsTo_uninit_of_full _ _)))
    have hstep_val :
        acc ++ (chunkAtLoopVal idx16 i (rem' + 1) { idx := encIdx, s := .polys polys }).2.toList =
        (acc ++ [((polyComputeAtVal pi (GF16.new idx16)).value >>> 8).setWidth 8,
          (polyComputeAtVal pi (GF16.new idx16)).value.setWidth 8]) ++
        (chunkAtLoopVal idx16 (i + 1) rem' { idx := encIdx, s := .polys polys }).2.toList := by
      rw [chunkAtLoopVal_step idx16 hi, pointAtVal_polys encIdx hlen16 hi idx16]; simp [pi, List.append_assoc]
    have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    rw [hi1, h2i_2]
    cases rem' with
    | zero =>
      prog_branch_true by rw [show i + 1 = 16 by omega]; simp
      have h456_un :
          (ptsToUninit (ab 0) 48 ∗ PnRodataSlots (ab 0) selfPtr ∗
           ptsToU64 (ab 0 + 200#64) .full (BitVec.ofNat 64 i) ∗
           ptsToU128 (ab 0 + 208#64) .full q0 ∗
           ptsToU128 (ab 0 + 224#64) .full 0x10001000100010001000100010001#128 ∗
           ptsToU128 (ab 0 + 240#64) .full q2 ∗
           ptsToU128 (ab 0 + 256#64) .full 0x1000100010001#128 ∗
           ptsToUninit (ab 0 + 272#64) 16 ∗ ptsToUninit (ab 0 + 336#64) 120) ⊢
          |==> ptsToUninit (ab 0) 456 := by
        have h88_re : (ptsToUninit (ab 0 + 200#64) 8 ∗ ptsToUninit (ab 0 + 208#64) 64 ∗
            ptsToUninit (ab 0 + 272#64) 16) = ptsToUninit (ab 0 + 200#64) 88 := by
          rw [show (88 : Nat) = 8 + (64 + 16) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
              BitVec.add_assoc, BitVec.add_assoc]; rfl
        have h456_re : (ptsToUninit (ab 0) 48 ∗ ptsToUninit (ab 0 + 48#64) 288 ∗
            ptsToUninit (ab 0 + 336#64) 120) = ptsToUninit (ab 0) 456 := by
          rw [show (456 : Nat) = 48 + (288 + 120) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
              BitVec.add_assoc]; rfl
        have hstep1 :
            (ptsToU64 (ab 0 + 200#64) .full (BitVec.ofNat 64 i) ∗
             ptsToU128 (ab 0 + 208#64) .full q0 ∗
             ptsToU128 (ab 0 + 224#64) .full 0x10001000100010001000100010001#128 ∗
             ptsToU128 (ab 0 + 240#64) .full q2 ∗
             ptsToU128 (ab 0 + 256#64) .full 0x1000100010001#128 ∗
             ptsToUninit (ab 0 + 272#64) 16) ⊢ |==> ptsToUninit (ab 0 + 200#64) 88 := by
          rw [← h88_re]
          exact Entails.trans (by sep_perm)
            (bjoin (ptsToU64_weaken_uninit (ab 0 + 200#64) (BitVec.ofNat 64 i))
              (bjoin h64_back (bupd_intro (ptsToUninit (ab 0 + 272#64) 16))))
        have hstep2 :
            (PnRodataSlots (ab 0) selfPtr ∗ (|==> ptsToUninit (ab 0 + 200#64) 88)) ⊢
            |==> ptsToUninit (ab 0 + 48#64) 288 :=
          Entails.trans (AtomSep.bupd_frame_l _ _)
            (Entails.trans (bupd_mono (pnRodataSlots_to_uninit (ab 0) selfPtr)) (Entails.of_eq (AtomSep.bupd_trans _)))
        have hmid :
            (PnRodataSlots (ab 0) selfPtr ∗
             (ptsToU64 (ab 0 + 200#64) .full (BitVec.ofNat 64 i) ∗
              ptsToU128 (ab 0 + 208#64) .full q0 ∗
              ptsToU128 (ab 0 + 224#64) .full 0x10001000100010001000100010001#128 ∗
              ptsToU128 (ab 0 + 240#64) .full q2 ∗
              ptsToU128 (ab 0 + 256#64) .full 0x1000100010001#128 ∗
              ptsToUninit (ab 0 + 272#64) 16)) ⊢
            |==> ptsToUninit (ab 0 + 48#64) 288 :=
          Entails.trans (sepConj_mono_right _ hstep1) hstep2
        rw [← h456_re]
        exact Entails.trans (by sep_perm)
          (Entails.trans (bjoin (bupd_intro (ptsToUninit (ab 0) 48))
            (bjoin hmid (bupd_intro (ptsToUninit (ab 0 + 336#64) 120)))) (bupd_mono (by sep_perm)))
      rw [show 2 * (i + 1) = 32 by omega]
      refine Entails.trans ?_ (Entails.trans (bupd_mono
        (v5_epilogue_186 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
          hwcapStackNeed hwcapInv ab post selfPtr sretPtr bufPtr encIdx
          (acc ++ [((polyComputeAtVal pi (GF16.new idx16)).value >>> 8).setWidth 8,
            (polyComputeAtVal pi (GF16.new idx16)).value.setWidth 8])
          (pa_i - polyComputeAtPhysCost pi.coefficients.length)
          (sa_i - polyComputeAtSlotsCost pi.coefficients.length)
          (PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗ ptsToU8 lseAddr dqLse lseFlag ∗
            SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)
          hsret_b (by simp; omega) hbuf_ne ?_))
        (wpBlk_elim_bupd_186 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post selfPtr sretPtr _))
      · unfold PnRodataSlots at h456_un
        simp only [Val.encodeLE, Val.as64]
        unfold ptsToU8 at hpush
        unfold ptsToU64 at h456_un hreclose ⊢
        unfold ptsToU128 at h456_un ⊢
        rw [show 32 - 32 = 0 from rfl, ptsToUninit_zero]
        have hpush' := Entails.of_eq hpush
        have hall := bjoin h456_un (bjoin (Entails.trans hreclose (bupd_intro _)) (Entails.trans hpush' (bupd_intro _)))
        refine Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ hall) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
      · have hfin' := hfin_i (pa_i - polyComputeAtPhysCost pi.coefficients.length)
          (sa_i - polyComputeAtSlotsCost pi.coefficients.length)
          (by dsimp only [pi] at *; omega) (by dsimp only [pi] at *; omega)
        rw [hstep_val] at hfin'; dsimp [chunkAtLoopVal] at hfin'; rw [List.append_nil] at hfin'
        exact Entails.trans (by sep_perm) hfin'
    | succ rem'' =>
      prog_branch_false by
        simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      -- B10 (tagFlag = 1) -> B11
      prog_steps_block
      have hih := ih (i + 1)
        (acc ++ [((polyComputeAtVal pi (GF16.new idx16)).value >>> 8).setWidth 8,
          (polyComputeAtVal pi (GF16.new idx16)).value.setWidth 8])
        q0 q2 v8_1 v9_1 v10_1 (pa_i - polyComputeAtPhysCost pi.coefficients.length)
        (sa_i - polyComputeAtSlotsCost pi.coefficients.length)
        (by omega) (by omega) (by simp; omega)
        (by dsimp only [pi] at *; omega) (by dsimp only [pi] at *; omega)
        (fun pa' sa' hp hs => by rw [← hstep_val]; exact hfin_i pa' sa' hp hs)
      refine Entails.trans ?_ (Entails.trans (bupd_mono hih)
        (ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (A := ProofLib.Arm64.V4.arm64V4Arch) pn_abs11))
      simp only [Val.encodeLE, Val.as64]
      unfold ptsToU8 at hpush
      unfold PnRodataSlots
      unfold ptsToU64 at h64_back hreclose ⊢
      unfold ptsToU128 at h64_back ⊢
      have hpush' := Entails.of_eq hpush
      have hall := bjoin h64_back (bjoin (Entails.trans hreclose (bupd_intro _)) (Entails.trans hpush' (bupd_intro _)))
      exact Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ hall) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))

/-! ## 4. Install (`B146 → B185 → B11`) & 16-Slot Conversion Loop (`B35..B145 → B146`) -/

set_option maxHeartbeats 600000 in
private theorem v5_install_185 (fp : BitVec 64) (selfPtr sretPtr bufPtr : BitVec 64) (encIdx : BitVec 32)
    (pad0 : List (BitVec 8)) (pts : List Point) (i : Nat) (acc : List (BitVec 8))
    (v8 v9 v10 : BitVec 128) (pa sa paEnd saEnd : Nat) (R : SepProp)
    (hab0_b : (ab 0).toNat + 1328 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64) (hpad0 : pad0.length = 4)
    (hpts_len : pts.length = 16) (hn_max : ∀ pt ∈ pts, pt.value.length ≤ 65536)
    (hi : i < 16) (hacc : acc.length = 2 * i)
    (hsret_b : sretPtr.toNat + 0x22 ≤ 2 ^ 64) (hbuf_ne : bufPtr ≠ 0#64)
    (hpa_ge : paEnd + evalListPhys ((pointsToPolysVal pts).drop i) ≤ pa)
    (hsa_ge : saEnd + evalListSlots ((pointsToPolysVal pts).drop i) ≤ sa)
    (hfin : ∀ pa' sa', paEnd ≤ pa' → saEnd ≤ sa' →
      (ptsTo sretPtr .full (acc ++ (chunkAtLoopVal (encIdx.setWidth 16) i (16 - i) { idx := encIdx, s := .polys (pointsToPolysVal pts) }).2.toList) ∗
       ptsToU16 (sretPtr + 0x20#64) .full (encIdx.setWidth 16) ∗
       ptsToU32 (selfPtr + 0x188#64) .full (encIdx + 1#32) ∗
       ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full (leBytes32 0#32) ∗
       PolySliceOwn m.Block (selfPtr + 8#64) .full (pointsToPolysVal pts) ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap pa' sa' ∗ R) ⊢ post) :
    (ptsToUninit (ab 0) 16 ∗
     ptsToU64 (ab 0 + 16#64) .full (BitVec.zeroExtend 64 (encIdx.setWidth 16)) ∗
     ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
     ptsToU64 (ab 0 + 32#64) .full selfPtr ∗
     ptsToUninit (ab 0 + 40#64) 8 ∗
     PnRodataSlots (ab 0) selfPtr ∗
     ptsToU64 (ab 0 + 200#64) .full (BitVec.ofNat 64 i) ∗
     OnesSimdSlots (ab 0) ∗
     ptsToUninit (ab 0 + 272#64) 16 ∗
     ptsToUninit (ab 0 + 336#64) 120 ∗
     ptsToU64 (ab 0 + 456#64) .full 32#64 ∗
     ptsToU64 (ab 0 + 464#64) .full bufPtr ∗
     ptsToU64 (ab 0 + 472#64) .full (BitVec.ofNat 64 (2 * i)) ∗
     PolySliceOwn m.Block (ab 0 + 480#64) .full (pointsToPolysVal pts) ∗
     ptsToUninit (ab 0 + 864#64) 16 ∗
     ptsToUninit (ab 0 + 880#64) 384 ∗
     ptsToUninit (ab 0 + 1264#64) 64 ∗
     ptsTo bufPtr .full acc ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) (32 - 2 * i) ∗
     m.Block bufPtr 32 ∗ ptsToUninit sretPtr 0x22 ∗
     ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
     ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
     PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
     ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
     m.Heap pa sa ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 146
      [.int .w64 fp, .int .w64 (selfPtr + 8#64), .int .w64 24#64, .v128 v8, .v128 v9, .v128 v10] := by
  let polys := pointsToPolysVal pts
  have hpolys_len : polys.length = 16 := by simp [polys, pointsToPolysVal, hpts_len]
  have hpolys_max : ∀ p ∈ polys, 2 * p.coefficients.length ≤ MAX_MALLOC_REQ := by
    intro p hp; simp only [polys, pointsToPolysVal, List.mem_map] at hp
    rcases hp with ⟨pt, hpt, rfl⟩
    rw [fromCompletePointsVal_length]; have := hn_max pt hpt; dsimp [MAX_MALLOC_REQ]; omega
  prog_steps_block
  -- B185: extract 384 header bytes from PolySliceOwn at ab 0 + 480
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ (polySliceOwn_to_bytes m.Block (ab 0 + 480#64) polys (by omega))) ?_)
  simp only [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun hdrBs => ?_
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun hhdr_len => ?_
  rw [hpolys_len] at hhdr_len
  prog_steps_block
  -- 1. memcpy(ab 0 + 880, ab 0 + 480, 384)
  refine Entails.trans (by sep_perm) (conv_call_memcpy m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
    hwcapStackNeed hwcapInv ab .full hdrBs (ab 0 + 880#64) (ab 0 + 480#64) 0x180#64
    rfl (by simp [hhdr_len]) (by rw [BitVec.toNat_add]; simp; omega)
    (by rw [BitVec.toNat_add]; simp; omega) fun _mc1 => ?_)
  prog_steps_block
  rename_i v8_1 hv8_1 v9_1 hv9_1 v10_1 hv10_1
  -- 2. drop16(selfPtr + 8) on PointSliceOwn
  rw [pointSliceOwn_eq_flatVecSliceOwn m.Block (selfPtr + 8#64) pts]
  refine Entails.trans (by sep_perm) (conv_call_drop16 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
    hwcapStackNeed hwcapInv ab (selfPtr + 8#64) (pts.map fun p => gf16ListLeBytes p.value) pa sa
    rfl (by rw [BitVec.toNat_add]; simp; omega) (by simp [hpts_len]) ?_)
  prog_steps_block
  rename_i v8_2 hv8_2 v9_2 hv9_2 v10_2 hv10_2
  -- 3. memcpy(selfPtr + 8, ab 0 + 880, 384) (`store.w64[selfPtr] := 1#64` already stepped)
  refine Entails.trans (by sep_perm) (conv_call_memcpy m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
    hwcapStackNeed hwcapInv ab .full hdrBs (selfPtr + 8#64) (ab 0 + 880#64) 0x180#64
    rfl (by simp [hhdr_len]) (by rw [BitVec.toNat_add]; simp; omega)
    (by rw [BitVec.toNat_add]; simp; omega) fun _mc2 => ?_)
  -- Unpack OnesSimdSlots to 4 × ptsToU128 at 208, 224, 240, 256
  unfold OnesSimdSlots
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun q2 => sepExists_elim fun q0 => ?_
  rw [pack8h_ones, pack4h_ones]
  prog_steps_block
  rename_i v8_3 hv8_3 v9_3 hv9_3 v10_3 hv10_3
  -- Rebuild PolySliceOwn at selfPtr + 8, weaken ab 0 + 16..40, 208..272, 480..1264 before B11
  have hself8_b : (selfPtr + 8#64).toNat + 24 * polys.length ≤ 2 ^ 64 := by
    rw [hpolys_len, BitVec.toNat_add]; simp; omega
  have htag1 : ptsTo selfPtr .full (leBytes64 1#64) =
      (ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full (leBytes32 0#32)) :=
    ptsToU64_eq_u32_pad0 selfPtr 1#32 1#64
  have h48_back :
      (ptsToUninit (ab 0) 16 ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.zeroExtend 64 (encIdx.setWidth 16)) ∗
       ptsToU64 (ab 0 + 24#64) .full sretPtr ∗ ptsToU64 (ab 0 + 32#64) .full selfPtr ∗
       ptsToUninit (ab 0 + 40#64) 8) ⊢ |==> ptsToUninit (ab 0) 48 := by
    have h48_re : (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
        ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8) = ptsToUninit (ab 0) 48 := by
      rw [show (48 : Nat) = 16 + (8 + (8 + (8 + 8))) from rfl]
      repeat (rw [ptsToUninit_add (by decide)])
      simp only [BitVec.add_assoc]; rfl
    rw [← h48_re]
    exact bjoin (bupd_intro _) (bjoin (ptsToU64_weaken_uninit _ _)
      (bjoin (ptsToU64_weaken_uninit _ _) (bjoin (ptsToU64_weaken_uninit _ _) (bupd_intro _))))
  have h64_back :
      (ptsToU128 (ab 0 + 208#64) .full q0 ∗
       ptsToU128 (ab 0 + 224#64) .full 0x10001000100010001000100010001#128 ∗
       ptsToU128 (ab 0 + 240#64) .full q2 ∗
       ptsToU128 (ab 0 + 256#64) .full 0x1000100010001#128) ⊢ |==> ptsToUninit (ab 0 + 208#64) 64 := by
    have h64_re : (ptsToUninit (ab 0 + 208#64) 16 ∗ ptsToUninit (ab 0 + 224#64) 16 ∗
        ptsToUninit (ab 0 + 240#64) 16 ∗ ptsToUninit (ab 0 + 256#64) 16) = ptsToUninit (ab 0 + 208#64) 64 := by
      have h1 := ptsToUninit_add (addr := ab 0 + 208#64) (m := 16) (n := 48) (by decide)
      have h2 := ptsToUninit_add (addr := ab 0 + 224#64) (m := 16) (n := 32) (by decide)
      have h3 := ptsToUninit_add (addr := ab 0 + 240#64) (m := 16) (n := 16) (by decide)
      rw [BitVec.add_assoc] at h1 h2 h3
      exact (h1.trans (congrArg _ (h2.trans (congrArg _ h3)))).symm
    rw [← h64_re]
    exact bjoin ((length_leBytes128 _).symm ▸ ptsTo_uninit_of_full _ _)
      (bjoin ((length_leBytes128 _).symm ▸ ptsTo_uninit_of_full _ _)
      (bjoin ((length_leBytes128 _).symm ▸ ptsTo_uninit_of_full _ _)
        ((length_leBytes128 _).symm ▸ ptsTo_uninit_of_full _ _)))
  have h848_back :
      (ptsTo (ab 0 + 480#64) .full hdrBs ∗ ptsToUninit (ab 0 + 864#64) 16 ∗
       ptsTo (ab 0 + 880#64) .full hdrBs ∗ ptsToUninit (ab 0 + 1264#64) 64) ⊢
      |==> ptsToUninit (ab 0 + 480#64) 848 := by
    have h848_re : (ptsToUninit (ab 0 + 480#64) 384 ∗ ptsToUninit (ab 0 + 864#64) 16 ∗
        ptsToUninit (ab 0 + 880#64) 384 ∗ ptsToUninit (ab 0 + 1264#64) 64) =
        ptsToUninit (ab 0 + 480#64) 848 := by
      have h1 := ptsToUninit_add (addr := ab 0 + 480#64) (m := 384) (n := 464) (by decide)
      have h2 := ptsToUninit_add (addr := ab 0 + 864#64) (m := 16) (n := 448) (by decide)
      have h3 := ptsToUninit_add (addr := ab 0 + 880#64) (m := 384) (n := 64) (by decide)
      rw [show ab 0 + 480#64 + BitVec.ofNat 64 384 = ab 0 + 864#64 by rw [BitVec.add_assoc]; rfl] at h1
      rw [show ab 0 + 864#64 + BitVec.ofNat 64 16 = ab 0 + 880#64 by rw [BitVec.add_assoc]; rfl] at h2
      rw [show ab 0 + 880#64 + BitVec.ofNat 64 384 = ab 0 + 1264#64 by rw [BitVec.add_assoc]; rfl] at h3
      rw [show (848 : Nat) = 384 + 464 from rfl, h1, show (464 : Nat) = 16 + 448 from rfl, h2,
          show (448 : Nat) = 384 + 64 from rfl, h3]
    rw [← h848_re]
    exact bjoin (ptsTo_weaken_uninit _ _ 384 hhdr_len)
      (bjoin (bupd_intro _) (bjoin (ptsTo_weaken_uninit _ _ 384 hhdr_len) (bupd_intro _)))
  have habs11 : ProofLib.Core.V5.blockAbsorbsBupd
      GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp.spqrPolyNextChunk_l2 16 11 false = true := by decide
  refine Entails.trans ?_ (Entails.trans (bupd_mono
    (v5_post_conv_b11 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post
      fp selfPtr sretPtr bufPtr encIdx polys i acc q0 q2 v8_3 v9_3 v10_3 pa sa paEnd saEnd
      (ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full (leBytes32 0#32) ∗ R)
      hpolys_len hpolys_max hi hacc hsret_b hbuf_ne hpa_ge hsa_ge
      (fun pa' sa' hp hs => Entails.trans (by sep_perm) (hfin pa' sa' hp hs))))
    (ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (A := ProofLib.Arm64.V4.arm64V4Arch) habs11))
  have hps_of := polySliceOwn_of_bytes m.Block (selfPtr + 8#64) polys hdrBs hself8_b (by rw [hpolys_len]; exact hhdr_len)
  have hall := bjoin h48_back (bjoin h64_back (bjoin h848_back (Entails.trans hps_of (bupd_intro _))))
  rw [htag1]
  exact Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ hall) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))

set_option maxHeartbeats 600000 in
private theorem v5_conv_loop_35 (fp : BitVec 64) (hfp : fp = ab 0 + 1360#64)
    (selfPtr : BitVec 64) (pts : List Point)
    (v8 v9 v10 : BitVec 128) (pa sa paEnd saEnd : Nat) (R : SepProp)
    (halign_stor : (pl.atomAddr storageAtom.id).toNat % 8 = 0)
    (hpts_len : pts.length = 16) (hn_max : ∀ pt ∈ pts, pt.value.length ≤ 65536)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hpa_ge : paEnd + interpListPhys pts ≤ pa) (hsa_ge : saEnd + interpListSlots pts ≤ sa)
    (hk146 : ∀ (v8f v9f v10f : BitVec 128) (pa' sa' : Nat),
      SimdRegsOk v8f v9f v10f → paEnd ≤ pa' → saEnd ≤ sa' →
      (ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
       PnRodataSlots (ab 0) selfPtr ∗ OnesSimdSlots (ab 0) ∗
       ptsToUninit (ab 0 + 280#64) 8 ∗ ptsToUninit (ab 0 + 336#64) 112 ∗
       PolySliceOwn m.Block (ab 0 + 480#64) .full (pointsToPolysVal pts) ∗
       ptsToUninit (ab 0 + 864#64) 16 ∗ ptsToUninit (ab 0 + 880#64) 24 ∗
       ptsToUninit (ab 0 + 1264#64) 64 ∗ ptsToUninit (ab 0 + 1336#64) 8 ∗
       PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
       RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
       RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗
       RODataAtomLoaded reduceBytesAtom pl ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap pa' sa' ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 146
        [.int .w64 fp, .int .w64 (selfPtr + 8#64), .int .w64 24#64, .v128 v8f, .v128 v9f, .v128 v10f]) :
    (ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
     PnRodataSlots (ab 0) selfPtr ∗ OnesSimdSlots (ab 0) ∗
     ptsToUninit (ab 0 + 280#64) 8 ∗ ptsToUninit (ab 0 + 336#64) 112 ∗
     DummyPoly1SliceOwn m.Block (ab 0 + 480#64) 16 ∗
     ptsToUninit (ab 0 + 864#64) 16 ∗ ptsToUninit (ab 0 + 880#64) 24 ∗
     ptsToUninit (ab 0 + 1264#64) 64 ∗ ptsToUninit (ab 0 + 1336#64) 8 ∗
     PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
     RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
     RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗
     RODataAtomLoaded reduceBytesAtom pl ∗
     ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
     m.Heap pa sa ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 35
      [.int .w64 0x7ffffffffffffffe#64, .int .w64 fp, .int .w64 (selfPtr + 8#64), .int .w64 24#64,
       .v128 v8, .v128 v9, .v128 v10, .int .w64 0#64,
       .v128 0x80008000800080008000800080008#128] := by
  suffices hloop : ∀ (rem j : Nat) (v8c v9c v10c : BitVec 128) (pa_j sa_j : Nat),
      j + rem = 16 → 1 ≤ rem → SimdRegsOk v8c v9c v10c →
      paEnd + interpListPhys (pts.drop j) ≤ pa_j →
      saEnd + interpListSlots (pts.drop j) ≤ sa_j →
      (ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
       PnRodataSlots (ab 0) selfPtr ∗ OnesSimdSlots (ab 0) ∗
       ptsToUninit (ab 0 + 280#64) 8 ∗ ptsToUninit (ab 0 + 336#64) 112 ∗
       PolySliceOwn m.Block (ab 0 + 480#64) .full ((pointsToPolysVal pts).take j) ∗
       DummyPoly1SliceOwn m.Block (ab 0 + 480#64 + BitVec.ofNat 64 (24 * j)) rem ∗
       ptsToUninit (ab 0 + 864#64) 16 ∗ ptsToUninit (ab 0 + 880#64) 24 ∗
       ptsToUninit (ab 0 + 1264#64) 64 ∗ ptsToUninit (ab 0 + 1336#64) 8 ∗
       PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
       RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
       RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗
       RODataAtomLoaded reduceBytesAtom pl ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap pa_j sa_j ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 35
        [.int .w64 0x7ffffffffffffffe#64, .int .w64 fp, .int .w64 (selfPtr + 8#64), .int .w64 24#64,
         .v128 v8c, .v128 v9c, .v128 v10c, .int .w64 (BitVec.ofNat 64 j),
         .v128 0x80008000800080008000800080008#128] by
    have h0 := hloop 16 0 v8 v9 v10 pa sa rfl (by omega) hsimd (by simpa using hpa_ge) (by simpa using hsa_ge)
    simp only [Nat.mul_zero, BitVec.add_zero, List.take_zero, PolySliceOwn, emp_sepConj] at h0
    exact Entails.trans (by sep_perm) h0
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro j v8c v9c v10c pa_j sa_j hsum _ hsc hpa_j hsa_j
    have hj : j < 16 := by omega
    have hj_len : j < pts.length := by omega
    set pt_j := pts[j]'hj_len
    set ys := pt_j.value
    have hn65536 : ys.length ≤ 65536 := hn_max pt_j (List.getElem_mem hj_len)
    have hpa_drop := interpListPhys_drop hj_len
    have hsa_drop := interpListSlots_drop hj_len
    have hpa_sp := pointInterpPhysNeed_split ys.length
    have hsa_sp := pointInterpSlotsNeed_split ys.length
    have h64_sp : ptsToUninit (ab 0 + 64#64) 32 =
        (ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗ ptsToUninit (ab 0 + 80#64) 16) := by
      rw [show (32 : Nat) = 8 + (8 + 16) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
          BitVec.add_assoc, BitVec.add_assoc]; rfl
    have h1264_sp : ptsToUninit (ab 0 + 1264#64) 64 =
        (ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1272#64) 16 ∗
         ptsToUninit (ab 0 + 1288#64) 8 ∗ ptsToUninit (ab 0 + 1296#64) 8 ∗ ptsToUninit (ab 0 + 1304#64) 24) := by
      have h1 := ptsToUninit_add (addr := ab 0 + 1264#64) (m := 8) (n := 56) (by decide)
      have h2 := ptsToUninit_add (addr := ab 0 + 1272#64) (m := 16) (n := 40) (by decide)
      have h3 := ptsToUninit_add (addr := ab 0 + 1288#64) (m := 8) (n := 32) (by decide)
      have h4 := ptsToUninit_add (addr := ab 0 + 1296#64) (m := 8) (n := 24) (by decide)
      rw [BitVec.add_assoc] at h1 h2 h3 h4
      exact h1.trans (congrArg _ (h2.trans (congrArg _ (h3.trans (congrArg _ h4)))))
    have h1264_24 : (ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1272#64) 16) =
        ptsToUninit (ab 0 + 1264#64) 24 := by
      have h := ptsToUninit_add (addr := ab 0 + 1264#64) (m := 8) (n := 16) (by decide)
      rw [BitVec.add_assoc] at h; exact h.symm
    have h336_432 : ptsToUninit (ab 0 + 336#64) 112 =
        (ptsToUninit (ab 0 + 336#64) 96 ∗ ptsToUninit (ab 0 + 432#64) 8 ∗ ptsToUninit (ab 0 + 440#64) 8) := by
      have h1 := ptsToUninit_add (addr := ab 0 + 336#64) (m := 96) (n := 16) (by decide)
      have h2 := ptsToUninit_add (addr := ab 0 + 432#64) (m := 8) (n := 8) (by decide)
      rw [BitVec.add_assoc] at h1 h2; exact h1.trans (congrArg _ h2)
    -- Focus PointOwn j
    rw [pointSliceOwn_focus m.Block (selfPtr + 8#64) .full pts hj_len]
    unfold PointOwn SpqrFlatVecOwn
    simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun yCap => sepExists_elim fun yPtr => ?_
    simp only [sepConj_assoc, sepConj_pure_pull_r']
    refine pure_sepConj_elim_left fun ⟨hy24, hymul, hyle, hy63, hy2c, hy_ne, hy_al, hyb⟩ => ?_
    have hylen_b := gf16ListLeBytes_length ys
    have hydiv2 : (gf16ListLeBytes ys).length / 2 = ys.length := by omega
    rw [hydiv2] at hyle ⊢
    simp only [↓reduceIte]
    have hopen_y : (if yCap = 0 then emp else ptsTo yPtr .full (gf16ListLeBytes ys) ∗
        ptsToUninit (yPtr + BitVec.ofNat 64 (ys.length * 2)) ((yCap - ys.length) * 2) ∗ m.Block yPtr (yCap * 2)) =
        (ptsTo yPtr .full (gf16ListLeBytes ys) ∗
         if yCap = 0 then emp else ptsToUninit (yPtr + BitVec.ofNat 64 (ys.length * 2)) ((yCap - ys.length) * 2) ∗
           m.Block yPtr (yCap * 2)) := by
      by_cases hc0 : yCap = 0
      · subst hc0; have h0 : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [h0, gf16ListLeBytes, ptsTo_nil]
      · simp [hc0]
    have hpt_j :
        (ptsToU64 ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) .full (BitVec.ofNat 64 yCap) ∗
         ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 8#64) .full yPtr ∗
         ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 16#64) .full (BitVec.ofNat 64 ys.length) ∗
         ptsTo yPtr .full (gf16ListLeBytes ys) ∗
         (if yCap = 0 then emp else ptsToUninit (yPtr + BitVec.ofNat 64 (ys.length * 2)) ((yCap - ys.length) * 2) ∗
           m.Block yPtr (yCap * 2))) ⊢
        PointOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) .full pt_j := by
      unfold PointOwn SpqrFlatVecOwn
      refine Entails.trans ?_ (sepExists_intro _ yCap)
      refine Entails.trans ?_ (sepExists_intro _ yPtr)
      dsimp only; rw [hydiv2]; simp only [↓reduceIte]; rw [hopen_y]
      exact pure_sepConj_intro_left ⟨hy24, by rw [← hydiv2]; exact hymul, hyle, hy63, hy2c, hy_ne, hy_al, hyb⟩ (by sep_perm)
    have hreclose_pts :
        (PointSliceOwn m.Block (selfPtr + 8#64) .full (pts.take j) ∗
         ptsToU64 ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) .full (BitVec.ofNat 64 yCap) ∗
         ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 8#64) .full yPtr ∗
         ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 16#64) .full (BitVec.ofNat 64 ys.length) ∗
         ptsTo yPtr .full (gf16ListLeBytes ys) ∗
         (if yCap = 0 then emp else ptsToUninit (yPtr + BitVec.ofNat 64 (ys.length * 2)) ((yCap - ys.length) * 2) ∗
           m.Block yPtr (yCap * 2)) ∗
         PointSliceOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * (j + 1))) .full (pts.drop (j + 1))) ⊢
        PointSliceOwn m.Block (selfPtr + 8#64) .full pts := by
      rw [pointSliceOwn_focus m.Block (selfPtr + 8#64) .full pts hj_len]
      exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ hpt_j))
    have hdum_step : DummyPoly1SliceOwn m.Block (ab 0 + 480#64 + BitVec.ofNat 64 (24 * j)) (rem' + 1) =
        (DummyPoly1Own m.Block (ab 0 + 480#64 + BitVec.ofNat 64 (24 * j)) ∗
         DummyPoly1SliceOwn m.Block (ab 0 + 480#64 + BitVec.ofNat 64 (24 * (j + 1))) rem') := by
      simp only [DummyPoly1SliceOwn, BitVec.add_assoc, show BitVec.ofNat 64 (24 * j) + 24#64 = BitVec.ofNat 64 (24 * (j + 1)) by
        rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add, show 24 * j + 24 = 24 * (j + 1) by omega]]
    have hpoly_step :
        (PolySliceOwn m.Block (ab 0 + 480#64) .full ((pointsToPolysVal pts).take j) ∗
         PolyOwn m.Block (ab 0 + 480#64 + BitVec.ofNat 64 (24 * j)) .full (fromCompletePointsVal ys)) =
        PolySliceOwn m.Block (ab 0 + 480#64) .full ((pointsToPolysVal pts).take (j + 1)) := by
      have hlen_p : (pointsToPolysVal pts).length = 16 := by simp [pointsToPolysVal, hpts_len]
      rw [List.take_succ_eq_append_getElem (by omega), polySliceOwn_append, List.length_take_of_le (by omega)]
      simp [PolySliceOwn, pointsToPolysVal, ys, pt_j, sepConj_emp]
    let pa1 := pa_j - if ys.length = 0 then 0 else mallocPhysCost (4 * ys.length)
    let sa1 := sa_j - if ys.length = 0 then 0 else mallocSlotsCost (4 * ys.length)
    have hmk_cont : ∀ (paNext saNext : Nat),
        paEnd + interpListPhys (pts.drop (j + 1)) ≤ paNext →
        saEnd + interpListSlots (pts.drop (j + 1)) ≤ saNext →
        SlotWritebackCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
          ab post fp j selfPtr ys paNext saNext
          (ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 ys.length) ∗
           ptsToU128 (ab 0 + 48#64) .full (word128OfBytesLE cst16_off240Atom.bytes 0) ∗
           ptsToUninit (ab 0 + 64#64) 8 ∗
           ptsToU128 (ab 0 + 96#64) .full (word128OfBytesLE cst16_off230Atom.bytes 0) ∗
           ptsToUninit (ab 0 + 112#64) 8 ∗ ptsToU64 (ab 0 + 120#64) .full 2#64 ∗
           ptsToUninit (ab 0 + 128#64) 8 ∗
           ptsToU128 (ab 0 + 144#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
           ptsToU128 (ab 0 + 160#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
           ptsToU128 (ab 0 + 176#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
           ptsToU128 (ab 0 + 288#64) .full (word128OfBytesLE cst16_off2a0Atom.bytes 0) ∗
           ptsToU128 (ab 0 + 304#64) .full (word128OfBytesLE cst16_off290Atom.bytes 0) ∗
           ptsToU128 (ab 0 + 320#64) .full (word128OfBytesLE cst16_off280Atom.bytes 0) ∗
           OnesSimdSlots (ab 0) ∗
           ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
           ptsToUninit (ab 0 + 280#64) 8 ∗ ptsToUninit (ab 0 + 336#64) 112 ∗
           ptsToUninit (ab 0 + 880#64) 24 ∗ ptsToUninit (ab 0 + 1264#64) 64 ∗
           ptsToUninit (ab 0 + 1336#64) 8 ∗
           PolySliceOwn m.Block (ab 0 + 480#64) .full ((pointsToPolysVal pts).take j) ∗
           DummyPoly1SliceOwn m.Block (ab 0 + 480#64 + BitVec.ofNat 64 (24 * (j + 1))) rem' ∗
           PointSliceOwn m.Block (selfPtr + 8#64) .full (pts.take j) ∗
           ptsToU64 ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) .full (BitVec.ofNat 64 yCap) ∗
           ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 8#64) .full yPtr ∗
           ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 16#64) .full (BitVec.ofNat 64 ys.length) ∗
           ptsTo yPtr .full (gf16ListLeBytes ys) ∗
           (if yCap = 0 then emp else ptsToUninit (yPtr + BitVec.ofNat 64 (ys.length * 2)) ((yCap - ys.length) * 2) ∗
             m.Block yPtr (yCap * 2)) ∗
           PointSliceOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * (j + 1))) .full (pts.drop (j + 1)) ∗
           RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
           RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗
           RODataAtomLoaded reduceBytesAtom pl ∗
           ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R) := by
      intro paNext saNext hpaN hsaN v8n v9n v10n hsn
      have hweaken_back :
          (ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 j) ∗
           ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (j + 1)) ∗
           ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 ys.length) ∗
           ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 ys.length)) ⊢
          |==> (ptsToUninit (ab 0 + 64#64) 32 ∗ ptsToUninit (ab 0 + 192#64) 8) := by
        rw [h64_sp, show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide),
            show ab 0 + 80#64 + BitVec.ofNat 64 8 = ab 0 + 88#64 by rw [BitVec.add_assoc]; rfl]
        refine Entails.trans (bjoin (bupd_intro _) (bjoin (ptsToU64_weaken_uninit _ _)
          (bjoin (ptsToU64_weaken_uninit _ _) (bjoin (ptsToU64_weaken_uninit _ _) (ptsToU64_weaken_uninit _ _)))))
          (bupd_mono (by sep_perm))
      have hall := bjoin hweaken_back (Entails.trans hreclose_pts (bupd_intro _))
      cases rem' with
      | zero =>
        simp only [show ¬ (j + 1 < 16) by omega, ↓reduceIte]
        have htake16 : (pointsToPolysVal pts).take (j + 1) = pointsToPolysVal pts := by
          rw [show j + 1 = 16 by omega, List.take_of_length_le (by simp [pointsToPolysVal, hpts_len])]
        have hstep16 : (PolySliceOwn m.Block (ab 0 + 480#64) .full ((pointsToPolysVal pts).take j) ∗
            PolyOwn m.Block ((ab 0 + 480#64) + BitVec.ofNat 64 (24 * j)) .full (fromCompletePointsVal ys)) =
            PolySliceOwn m.Block (ab 0 + 480#64) .full (pointsToPolysVal pts) := by
          rw [hpoly_step, htake16]
        have habs146 : ProofLib.Core.V5.blockAbsorbsBupd
            GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp.spqrPolyNextChunk_l2 16 146 false = true := by decide
        refine Entails.trans ?_ (Entails.trans (bupd_mono (hk146 v8n v9n v10n paNext saNext hsn (by omega) (by omega)))
          (ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (A := ProofLib.Arm64.V4.arm64V4Arch) habs146))
        unfold PnRodataSlots; dsimp only [DummyPoly1SliceOwn]
        exact Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ hall) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by rw [← hstep16]; sep_perm))))
      | succ rem'' =>
        simp only [show j + 1 < 16 by omega, ↓reduceIte]
        refine Entails.trans ?_ (Entails.trans (bupd_mono
          (ih (j + 1) v8n v9n v10n paNext saNext (by omega) (by omega) hsn hpaN hsaN))
          (wpBlk_elim_bupd_35 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post _))
        unfold PnRodataSlots
        exact Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ hall) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by rw [← hpoly_step]; sep_perm))))
    rw [hopen_y, hdum_step]
    unfold PnRodataSlots; rw [h64_sp]
    refine Entails.trans (by sep_perm)
      (v5_enum_35 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post
        fp selfPtr yPtr j ys v8c v9c v10c pa_j sa_j _ hj hn65536 (by dsimp only [ys, pt_j] at *; omega)
        (by dsimp only [ys, pt_j] at *; omega) hsc fun ptPtr v8_1 v9_1 v10_1 hs1 _ _ => ?_)
    have hpa1_ge : basisMaxPhysCost ys.length ≤ pa1 := by
      dsimp only [pa1, ys, pt_j] at *; split_ifs at * <;> omega
    have hsa1_ge : basisMaxSlotsCost ys.length ≤ sa1 := by
      dsimp only [sa1, ys, pt_j] at *; split_ifs at * <;> omega
    have hsum_step : 1 ≤ ys.length →
        PolyNextChunkVDecTables.BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
          ab post fp j ys ptPtr pa1 sa1
          (ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (j + 1)) ∗
           ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 ys.length) ∗
           ptsToU64 (ab 0 + 136#64) .full (selfPtr + 8#64) ∗
           ptsToU128 (ab 0 + 144#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
           ptsToU128 (ab 0 + 160#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
           ptsToU128 (ab 0 + 176#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
           ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 128#64) 8 ∗
           ptsToUninit (ab 0 + 280#64) 8 ∗ ptsToUninit (ab 0 + 336#64) 112 ∗
           ptsToUninit (ab 0 + 864#64) 16 ∗ ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1296#64) 8 ∗
           ptsToUninit (ab 0 + 1336#64) 8 ∗
           DummyPoly1Own m.Block (ab 0 + 480#64 + BitVec.ofNat 64 (24 * j)) ∗
           ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
           OptPtVecBlock m.Block ptPtr ys.length ∗
           RODataAtomLoaded reduceBytesAtom pl ∗
           ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
           (ptsToU128 (ab 0 + 48#64) .full (word128OfBytesLE cst16_off240Atom.bytes 0) ∗
            ptsToUninit (ab 0 + 64#64) 8 ∗
            ptsToU128 (ab 0 + 96#64) .full (word128OfBytesLE cst16_off230Atom.bytes 0) ∗
            ptsToUninit (ab 0 + 112#64) 8 ∗ ptsToU64 (ab 0 + 120#64) .full 2#64 ∗
            ptsToU128 (ab 0 + 288#64) .full (word128OfBytesLE cst16_off2a0Atom.bytes 0) ∗
            ptsToU128 (ab 0 + 304#64) .full (word128OfBytesLE cst16_off290Atom.bytes 0) ∗
            ptsToU128 (ab 0 + 320#64) .full (word128OfBytesLE cst16_off280Atom.bytes 0) ∗
            OnesSimdSlots (ab 0) ∗
            ptsToUninit (ab 0 + 1272#64) 16 ∗ ptsToUninit (ab 0 + 1288#64) 8 ∗ ptsToUninit (ab 0 + 1304#64) 24 ∗
            PolySliceOwn m.Block (ab 0 + 480#64) .full ((pointsToPolysVal pts).take j) ∗
            DummyPoly1SliceOwn m.Block (ab 0 + 480#64 + BitVec.ofNat 64 (24 * (j + 1))) rem' ∗
            PointSliceOwn m.Block (selfPtr + 8#64) .full (pts.take j) ∗
            ptsToU64 ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) .full (BitVec.ofNat 64 yCap) ∗
            ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 8#64) .full yPtr ∗
            ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 16#64) .full (BitVec.ofNat 64 ys.length) ∗
            ptsTo yPtr .full (gf16ListLeBytes ys) ∗
            (if yCap = 0 then emp else ptsToUninit (yPtr + BitVec.ofNat 64 (ys.length * 2)) ((yCap - ys.length) * 2) ∗
              m.Block yPtr (yCap * 2)) ∗
            PointSliceOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * (j + 1))) .full (pts.drop (j + 1)) ∗
            RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
            RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗ R)) := by
      intro hn1
      refine v5_lagrange_sum_104 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
        ab post fp hfp j selfPtr ptPtr ys pa1 sa1 _ halign_stor hj hn1 hn65536
        (by dsimp only [pa1, ys, pt_j] at *; split_ifs at * <;> omega)
        (by dsimp only [sa1, ys, pt_j] at *; split_ifs at * <;> omega) ?_
      intro v8n v9n v10n hsn
      have hc := hmk_cont
        (pa1 - basisMaxPhysCost ys.length - lagrangeSumPhysCost ys.length)
        (sa1 - basisMaxSlotsCost ys.length - lagrangeSumSlotsCost ys.length)
        (by dsimp only [pa1, ys, pt_j] at *; split_ifs at * <;> omega)
        (by dsimp only [sa1, ys, pt_j] at *; split_ifs at * <;> omega) v8n v9n v10n hsn
      split_ifs at hc ⊢ <;> exact Entails.trans (by rw [h1264_sp]; sep_perm) hc
    by_cases hn0 : ys.length = 0
    · have hys0 : ys = [] := List.eq_nil_of_length_eq_zero hn0
      prog_steps_block
      dsimp only [Val.encodeLE, Val.asInt, Val.as64]
      prog_branch_true by
        simp only [BitVec.sle_eq_decide, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; omega
      prog_steps_block
      prog_branch_true by simp [hn0]
      prog_steps_block
      simp only [hn0]
      let R_empty : SepProp :=
        ptsToU64 (ab 0 + 192#64) .full 0#64 ∗
        ptsToU128 (ab 0 + 48#64) .full (word128OfBytesLE cst16_off240Atom.bytes 0) ∗
        ptsToUninit (ab 0 + 64#64) 8 ∗
        ptsToU128 (ab 0 + 96#64) .full (word128OfBytesLE cst16_off230Atom.bytes 0) ∗
        ptsToUninit (ab 0 + 112#64) 8 ∗ ptsToU64 (ab 0 + 120#64) .full 2#64 ∗
        ptsToUninit (ab 0 + 128#64) 8 ∗
        ptsToU128 (ab 0 + 144#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
        ptsToU128 (ab 0 + 160#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
        ptsToU128 (ab 0 + 176#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
        ptsToU128 (ab 0 + 288#64) .full (word128OfBytesLE cst16_off2a0Atom.bytes 0) ∗
        ptsToU128 (ab 0 + 304#64) .full (word128OfBytesLE cst16_off290Atom.bytes 0) ∗
        ptsToU128 (ab 0 + 320#64) .full (word128OfBytesLE cst16_off280Atom.bytes 0) ∗
        OnesSimdSlots (ab 0) ∗
        ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
        ptsToUninit (ab 0 + 280#64) 8 ∗ ptsToUninit (ab 0 + 336#64) 112 ∗
        ptsToUninit (ab 0 + 1264#64) 64 ∗
        ptsToUninit (ab 0 + 1336#64) 8 ∗
        PolySliceOwn m.Block (ab 0 + 480#64) .full ((pointsToPolysVal pts).take j) ∗
        DummyPoly1SliceOwn m.Block (ab 0 + 480#64 + BitVec.ofNat 64 (24 * (j + 1))) rem' ∗
        PointSliceOwn m.Block (selfPtr + 8#64) .full (pts.take j) ∗
        ptsToU64 ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) .full (BitVec.ofNat 64 yCap) ∗
        ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 8#64) .full yPtr ∗
        ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * j)) + 16#64) .full 0#64 ∗
        (if yCap = 0 then emp else ptsToUninit (yPtr + BitVec.ofNat 64 0) ((yCap - 0) * 2) ∗
          m.Block yPtr (yCap * 2)) ∗
        PointSliceOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * (j + 1))) .full (pts.drop (j + 1)) ∗
        RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
        RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗
        RODataAtomLoaded reduceBytesAtom pl ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R
      refine Entails.trans ?_
        (v5_empty_sum_98 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post
          fp j selfPtr 8#64 ptPtr v8_1 v9_1 v10_1 pa1 sa1 R_empty hj hs1 ?_)
      · dsimp only [R_empty, pa1, sa1]; rw [hys0]
        simp only [ptListLeBytes, PolyEncoder.enumeratePts, OptPtVecBlock, gf16ListLeBytes, ptsTo_nil, List.flatMap_nil,
          List.length_nil, ↓reduceIte, Nat.sub_zero, emp_sepConj]
        unfold ptsToU64
        sep_perm
      · intro v8n v9n v10n hsn
        have hc := hmk_cont pa1 sa1 (by dsimp only [pa1, ys, pt_j] at *; simp [hn0] at *; omega)
          (by dsimp only [sa1, ys, pt_j] at *; simp [hn0] at *; omega) v8n v9n v10n hsn
        rw [hys0] at hc
        dsimp only [R_empty]
        split_ifs at hc ⊢ <;>
          exact Entails.trans (by simp only [gf16ListLeBytes, List.flatMap_nil, ptsTo_nil, emp_sepConj]; sep_perm) hc
    · have h1264_sp2 : ptsToUninit (ab 0 + 1264#64) 64 =
          (ptsToUninit (ab 0 + 1264#64) 24 ∗ ptsToUninit (ab 0 + 1288#64) 8 ∗
           ptsToUninit (ab 0 + 1296#64) 8 ∗ ptsToUninit (ab 0 + 1304#64) 24) := by
        have h1 := ptsToUninit_add (addr := ab 0 + 1264#64) (m := 24) (n := 40) (by decide)
        have h2 := ptsToUninit_add (addr := ab 0 + 1288#64) (m := 8) (n := 32) (by decide)
        have h3 := ptsToUninit_add (addr := ab 0 + 1296#64) (m := 8) (n := 24) (by decide)
        rw [BitVec.add_assoc] at h1 h2 h3
        exact h1.trans (congrArg _ (h2.trans (congrArg _ h3)))
      refine Entails.trans (by sep_perm)
        (v5_tables_dispatch_52 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post
          fp j ys ptPtr v8_1 v9_1 v10_1 pa1 sa1 _ hn65536 hpa1_ge hsa1_ge hs1
          (fun h0 => absurd h0 hn0)
          (fun bP sP v8b v9b v10b hsb h1 h2 h3 h4 h5 h6 => by
            rw [h1264_sp]
            exact Entails.trans (by sep_perm)
              (hsum_step (by omega) bP sP v8b v9b v10b hsb h1 h2 h3 h4 h5 h6))
          (fun hn2 hne3 hne5 hne30 hne34 hne36 => by
            rw [h336_432, h1264_sp2]
            refine Entails.trans (by sep_perm)
              (v5_basis_gen_80 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post
                fp hfp j ys ptPtr v8_1 v9_1 v10_1 pa1 sa1 _ hn2 hn65536 hne3 hne5 hne30 hne34 hne36
                hpa1_ge hsa1_ge hs1 fun bP sP v8b v9b v10b hsb h1 h2 h3 h4 h5 h6 => ?_)
            have hre_336 : (ptsToUninit (ab 0 + 336#64) 96 ∗ ptsToUninit (ab 0 + 432#64) 8 ∗
                ptsToUninit (ab 0 + 440#64) 8) ⊢ ptsToUninit (ab 0 + 336#64) 112 := by
              rw [h336_432]; exact Entails.rfl
            have hre_1264 : (ptsToUninit (ab 0 + 1264#64) 24 ∗ ptsToUninit (ab 0 + 1288#64) 8 ∗
                ptsToUninit (ab 0 + 1296#64) 8 ∗ ptsToUninit (ab 0 + 1304#64) 24) ⊢
                (ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1272#64) 16 ∗
                 ptsToUninit (ab 0 + 1288#64) 8 ∗ ptsToUninit (ab 0 + 1296#64) 8 ∗ ptsToUninit (ab 0 + 1304#64) 24) := by
              rw [← h1264_sp2, h1264_sp]; exact Entails.rfl
            exact Entails.trans (by sep_perm)
              (Entails.trans (sepConj_mono_left _ (sepConj_mono hre_336 hre_1264))
                (Entails.trans (by sep_perm)
                  (hsum_step (by omega) bP sP v8b v9b v10b hsb h1 h2 h3 h4 h5 h6)))))

/-! ## 5. Dummy-Poly Staging Init (`B18..B34 → B35`), `.points` Scan (`B10..B17`), & Entry (`B0..B1, B8`) -/

private theorem dummyPoly1Own_of_raw (block : BitVec 64 → Nat → SepProp) (slotPtr bufPtr : BitVec 64)
    (hs_bnd : slotPtr.toNat + 24 ≤ 2 ^ 64)
    (hne : bufPtr ≠ 0#64) (hal : bufPtr.toNat % 2 = 0) (hbnd : bufPtr.toNat + 2 ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full 1#64 ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
     ptsToU64 (slotPtr + 16#64) .full 0#64 ∗ ptsToUninit bufPtr 2 ∗ block bufPtr 2) ⊢
      DummyPoly1Own block slotPtr := by
  unfold DummyPoly1Own
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨hs_bnd, hne, hal, hbnd⟩ Entails.rfl

local macro "alloc_dummy_v5 " p:ident hne:ident hal:ident hbnd:ident hs:ident "(" pa:term ")" "(" sa:term ")" : tactic =>
  `(tactic| (
    prog_steps_block
    prog_ext_call! (pnExt_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) => _
    prog_steps_block
    rename_i _v8a _hv8a _v9a _hv9a _v10a _hv10a
    have _hsa := simdRegsOk_of_preserveLow64 $hs _hv8a _hv9a _hv10a
    refine Entails.trans (by sep_perm) (conv_call_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
      hwcapStackNeed hwcapInv ab ($pa) ($sa) 2#64 2#64 2 rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by change mallocPhysCost 2 ≤ _; omega) (by change mallocSlotsCost 2 ≤ _; omega)
      fun $p $hne $hal $hbnd => ?_)
    prog_steps_block
    rename_i _v8b _hv8b _v9b _hv9b _v10b _hv10b
    have $hs := simdRegsOk_of_preserveLow64 _hsa _hv8b _hv9b _hv10b
    prog_branch_false by simp only [beq_eq_false_iff_ne]; exact $hne
  ))

set_option maxHeartbeats 800000 in
private theorem v5_init_dummies_18 (fp : BitVec 64) (selfPtr sretPtr : BitVec 64) (idx16 : BitVec 16)
    (v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hab0_b : (ab 0).toNat + 1328 ≤ 2 ^ 64)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hpa : 16 * mallocPhysCost 2 ≤ pa) (hsa : 16 * mallocSlotsCost 2 ≤ sa)
    (hk35 : ∀ (v8' v9' v10' : BitVec 128), SimdRegsOk v8' v9' v10' →
      (ptsToU64 (ab 0 + 16#64) .full (BitVec.zeroExtend 64 idx16) ∗
       ptsToU64 (ab 0 + 24#64) .full sretPtr ∗
       ptsToU64 (ab 0 + 32#64) .full selfPtr ∗
       ptsToU128 (ab 0 + 96#64) .full (word128OfBytesLE cst16_off230Atom.bytes 0) ∗
       ptsToU64 (ab 0 + 136#64) .full (selfPtr + 8#64) ∗
       ptsToUninit (ab 0 + 336#64) 112 ∗
       DummyPoly1SliceOwn m.Block (ab 0 + 480#64) 16 ∗
       m.Heap (pa - 16 * mallocPhysCost 2) (sa - 16 * mallocSlotsCost 2) ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 35
        [.int .w64 0x7ffffffffffffffe#64, .int .w64 fp, .int .w64 (selfPtr + 8#64), .int .w64 24#64,
         .v128 v8', .v128 v9', .v128 v10', .int .w64 0#64,
         .v128 0x80008000800080008000800080008#128]) :
    (ptsToUninit (ab 0 + 16#64) 24 ∗
     ptsToU128 (ab 0 + 96#64) .full (word128OfBytesLE cst16_off230Atom.bytes 0) ∗
     ptsToU64 (ab 0 + 136#64) .full (selfPtr + 8#64) ∗
     ptsToUninit (ab 0 + 336#64) 112 ∗
     ptsToUninit (ab 0 + 480#64) 384 ∗
     m.Heap pa sa ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 18
      [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 (BitVec.zeroExtend 64 idx16),
       .int .w64 fp, .v128 v8, .v128 v9, .v128 v10] := by
  let cP := mallocPhysCost 2; let cS := mallocSlotsCost 2
  have h16_sp : ptsToUninit (ab 0 + 16#64) 24 =
      (ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8) := by
    rw [show (24 : Nat) = 8 + (8 + 8) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        BitVec.add_assoc, BitVec.add_assoc]; rfl
  have h336_sp : ptsToUninit (ab 0 + 336#64) 112 =
      (ptsToUninit (ab 0 + 336#64) 32 ∗ ptsToUninit (ab 0 + 368#64) 8 ∗ ptsToUninit (ab 0 + 376#64) 8 ∗
       ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8 ∗
       ptsToUninit (ab 0 + 408#64) 8 ∗ ptsToUninit (ab 0 + 416#64) 8 ∗ ptsToUninit (ab 0 + 424#64) 8 ∗
       ptsToUninit (ab 0 + 432#64) 8 ∗ ptsToUninit (ab 0 + 440#64) 8) := by
    rw [show (112 : Nat) = 32 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 8))))))))) from rfl]
    repeat (rw [ptsToUninit_add (by decide)])
    simp only [BitVec.add_assoc]; rfl
  rw [h16_sp, h336_sp]
  have hs := hsimd
  alloc_dummy_v5 d0 hne0 hal0 hbnd0 hs (pa) (sa)
  alloc_dummy_v5 d1 hne1 hal1 hbnd1 hs (pa - cP) (sa - cS)
  alloc_dummy_v5 d2 hne2 hal2 hbnd2 hs (pa - cP - cP) (sa - cS - cS)
  alloc_dummy_v5 d3 hne3 hal3 hbnd3 hs (pa - cP - cP - cP) (sa - cS - cS - cS)
  alloc_dummy_v5 d4 hne4 hal4 hbnd4 hs (pa - cP - cP - cP - cP) (sa - cS - cS - cS - cS)
  alloc_dummy_v5 d5 hne5 hal5 hbnd5 hs (pa - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS)
  alloc_dummy_v5 d6 hne6 hal6 hbnd6 hs (pa - cP - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS - cS)
  alloc_dummy_v5 d7 hne7 hal7 hbnd7 hs (pa - cP - cP - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS - cS - cS)
  alloc_dummy_v5 d8 hne8 hal8 hbnd8 hs (pa - cP - cP - cP - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS - cS - cS - cS)
  alloc_dummy_v5 d9 hne9 hal9 hbnd9 hs (pa - cP - cP - cP - cP - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS - cS - cS - cS - cS)
  alloc_dummy_v5 d10 hne10 hal10 hbnd10 hs (pa - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS)
  alloc_dummy_v5 d11 hne11 hal11 hbnd11 hs (pa - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS)
  alloc_dummy_v5 d12 hne12 hal12 hbnd12 hs (pa - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS)
  alloc_dummy_v5 d13 hne13 hal13 hbnd13 hs (pa - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS)
  alloc_dummy_v5 d14 hne14 hal14 hbnd14 hs (pa - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS)
  alloc_dummy_v5 d15 hne15 hal15 hbnd15 hs (pa - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS)
  -- B34: split ab 0 + 480 (384 B) into exact store chunks matching B34's 33 stores
  have h480_sp : ptsToUninit (ab 0 + 480#64) 384 =
      (ptsToUninit (ab 0 + 480#64) 8 ∗ ptsToUninit (ab 0 + 488#64) 8 ∗ ptsToUninit (ab 0 + 496#64) 16 ∗
       ptsToUninit (ab 0 + 512#64) 8 ∗ ptsToUninit (ab 0 + 520#64) 16 ∗ ptsToUninit (ab 0 + 536#64) 8 ∗
       ptsToUninit (ab 0 + 544#64) 16 ∗ ptsToUninit (ab 0 + 560#64) 8 ∗ ptsToUninit (ab 0 + 568#64) 16 ∗
       ptsToUninit (ab 0 + 584#64) 8 ∗ ptsToUninit (ab 0 + 592#64) 16 ∗ ptsToUninit (ab 0 + 608#64) 8 ∗
       ptsToUninit (ab 0 + 616#64) 16 ∗ ptsToUninit (ab 0 + 632#64) 8 ∗ ptsToUninit (ab 0 + 640#64) 16 ∗
       ptsToUninit (ab 0 + 656#64) 8 ∗ ptsToUninit (ab 0 + 664#64) 16 ∗ ptsToUninit (ab 0 + 680#64) 8 ∗
       ptsToUninit (ab 0 + 688#64) 16 ∗ ptsToUninit (ab 0 + 704#64) 8 ∗ ptsToUninit (ab 0 + 712#64) 16 ∗
       ptsToUninit (ab 0 + 728#64) 8 ∗ ptsToUninit (ab 0 + 736#64) 16 ∗ ptsToUninit (ab 0 + 752#64) 8 ∗
       ptsToUninit (ab 0 + 760#64) 16 ∗ ptsToUninit (ab 0 + 776#64) 8 ∗ ptsToUninit (ab 0 + 784#64) 16 ∗
       ptsToUninit (ab 0 + 800#64) 8 ∗ ptsToUninit (ab 0 + 808#64) 16 ∗ ptsToUninit (ab 0 + 824#64) 8 ∗
       ptsToUninit (ab 0 + 832#64) 16 ∗ ptsToUninit (ab 0 + 848#64) 8 ∗ ptsToUninit (ab 0 + 856#64) 8) := by
    rw [show (384 : Nat) = 8 + (8 + (16 + (8 + (16 + (8 + (16 + (8 + (16 + (8 + (16 + (8 + (16 + (8 + (16 +
        (8 + (16 + (8 + (16 + (8 + (16 + (8 + (16 + (8 + (16 + (8 + (16 + (8 + (16 + (8 + (16 + (8 + 8))))))))))))))))))))))))))))))) from rfl]
    repeat (rw [ptsToUninit_add (by decide)])
    simp only [BitVec.add_assoc]; rfl
  rw [h480_sp]
  prog_steps_block 200
  have hq_sp (off : BitVec 64) :
      ptsTo (ab 0 + off) .full (leBytes128 (word128OfBytesLE cst16_off230Atom.bytes 0)) =
      (ptsToU64 (ab 0 + off) .full 0#64 ∗ ptsToU64 (ab 0 + (off + 8#64)) .full 1#64) := by
    rw [cst16_off230_val]
    have h := ptsTo_u128_pair64 (ab 0 + off) 0#64 1#64
    rw [BitVec.add_assoc] at h; exact h
  have hq_imm (off : BitVec 64) :
      ptsTo (ab 0 + off) .full (leBytes128 0x00000000000000010000000000000000#128) =
      (ptsToU64 (ab 0 + off) .full 0#64 ∗ ptsToU64 (ab 0 + (off + 8#64)) .full 1#64) := by
    have h := ptsTo_u128_pair64 (ab 0 + off) 0#64 1#64
    rw [BitVec.add_assoc] at h; exact h
  have hslot_b (off : Nat) (ho : off + 24 ≤ 1328) : (ab 0 + BitVec.ofNat 64 off).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; simp; omega
  have mk := fun (off : Nat) (ho : off + 24 ≤ 1328) (d : BitVec 64) hne (hal : d.toNat % 16 = 0)
      (hb : d.toNat + 2 ≤ USER_VA_LIMIT ∧ d.toNat + 2 ≤ 2 ^ 64) =>
    let h := dummyPoly1Own_of_raw m.Block (ab 0 + BitVec.ofNat 64 off) d (hslot_b off ho) hne (by omega) hb.2
    by simpa only [BitVec.add_assoc] using h
  have hsp5_un : (ptsToU64 (ab 0 + 368#64) .full d5 ∗ ptsToU64 (ab 0 + 384#64) .full d4 ∗
      ptsToU64 (ab 0 + 400#64) .full d3 ∗ ptsToU64 (ab 0 + 416#64) .full d2 ∗
      ptsToU64 (ab 0 + 432#64) .full d0) ⊢
      |==> (ptsToUninit (ab 0 + 368#64) 8 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗
            ptsToUninit (ab 0 + 400#64) 8 ∗ ptsToUninit (ab 0 + 416#64) 8 ∗
            ptsToUninit (ab 0 + 432#64) 8) :=
    bjoin (ptsToU64_weaken_uninit _ _) (bjoin (ptsToU64_weaken_uninit _ _)
      (bjoin (ptsToU64_weaken_uninit _ _) (bjoin (ptsToU64_weaken_uninit _ _) (ptsToU64_weaken_uninit _ _))))
  have hdums :
      (ptsToU64 (ab 0 + 480#64) .full 1#64 ∗ ptsToU64 (ab 0 + 488#64) .full d0 ∗
       ptsTo (ab 0 + 496#64) .full (leBytes128 (word128OfBytesLE cst16_off230Atom.bytes 0)) ∗
       ptsToU64 (ab 0 + 512#64) .full d1 ∗
       ptsTo (ab 0 + 520#64) .full (leBytes128 (word128OfBytesLE cst16_off230Atom.bytes 0)) ∗
       ptsToU64 (ab 0 + 536#64) .full d2 ∗
       ptsTo (ab 0 + 544#64) .full (leBytes128 (word128OfBytesLE cst16_off230Atom.bytes 0)) ∗
       ptsToU64 (ab 0 + 560#64) .full d3 ∗
       ptsTo (ab 0 + 568#64) .full (leBytes128 (word128OfBytesLE cst16_off230Atom.bytes 0)) ∗
       ptsToU64 (ab 0 + 584#64) .full d4 ∗
       ptsTo (ab 0 + 592#64) .full (leBytes128 (word128OfBytesLE cst16_off230Atom.bytes 0)) ∗
       ptsToU64 (ab 0 + 608#64) .full d5 ∗
       ptsTo (ab 0 + 616#64) .full (leBytes128 (word128OfBytesLE cst16_off230Atom.bytes 0)) ∗
       ptsToU64 (ab 0 + 632#64) .full d6 ∗
       ptsTo (ab 0 + 640#64) .full (leBytes128 (word128OfBytesLE cst16_off230Atom.bytes 0)) ∗
       ptsToU64 (ab 0 + 656#64) .full d7 ∗
       ptsTo (ab 0 + 664#64) .full (leBytes128 (word128OfBytesLE cst16_off230Atom.bytes 0)) ∗
       ptsToU64 (ab 0 + 680#64) .full d8 ∗
       ptsTo (ab 0 + 688#64) .full (leBytes128 (word128OfBytesLE cst16_off230Atom.bytes 0)) ∗
       ptsToU64 (ab 0 + 704#64) .full d9 ∗
       ptsTo (ab 0 + 712#64) .full (leBytes128 (word128OfBytesLE cst16_off230Atom.bytes 0)) ∗
       ptsToU64 (ab 0 + 728#64) .full d10 ∗
       ptsTo (ab 0 + 736#64) .full (leBytes128 (word128OfBytesLE cst16_off230Atom.bytes 0)) ∗
       ptsToU64 (ab 0 + 752#64) .full d11 ∗
       ptsTo (ab 0 + 760#64) .full (leBytes128 0x00000000000000010000000000000000#128) ∗
       ptsToU64 (ab 0 + 776#64) .full d12 ∗
       ptsTo (ab 0 + 784#64) .full (leBytes128 (word128OfBytesLE cst16_off230Atom.bytes 0)) ∗
       ptsToU64 (ab 0 + 800#64) .full d13 ∗
       ptsTo (ab 0 + 808#64) .full (leBytes128 0x00000000000000010000000000000000#128) ∗
       ptsToU64 (ab 0 + 824#64) .full d14 ∗
       ptsTo (ab 0 + 832#64) .full (leBytes128 (word128OfBytesLE cst16_off230Atom.bytes 0)) ∗
       ptsToU64 (ab 0 + 848#64) .full d15 ∗ ptsToU64 (ab 0 + 856#64) .full 0#64 ∗
       ptsToUninit d0 2 ∗ m.Block d0 2 ∗ ptsToUninit d1 2 ∗ m.Block d1 2 ∗
       ptsToUninit d2 2 ∗ m.Block d2 2 ∗ ptsToUninit d3 2 ∗ m.Block d3 2 ∗
       ptsToUninit d4 2 ∗ m.Block d4 2 ∗ ptsToUninit d5 2 ∗ m.Block d5 2 ∗
       ptsToUninit d6 2 ∗ m.Block d6 2 ∗ ptsToUninit d7 2 ∗ m.Block d7 2 ∗
       ptsToUninit d8 2 ∗ m.Block d8 2 ∗ ptsToUninit d9 2 ∗ m.Block d9 2 ∗
       ptsToUninit d10 2 ∗ m.Block d10 2 ∗ ptsToUninit d11 2 ∗ m.Block d11 2 ∗
       ptsToUninit d12 2 ∗ m.Block d12 2 ∗ ptsToUninit d13 2 ∗ m.Block d13 2 ∗
       ptsToUninit d14 2 ∗ m.Block d14 2 ∗ ptsToUninit d15 2 ∗ m.Block d15 2) ⊢
      DummyPoly1SliceOwn m.Block (ab 0 + 480#64) 16 := by
    rw [hq_sp 496#64, hq_sp 520#64, hq_sp 544#64, hq_sp 568#64, hq_sp 592#64, hq_sp 616#64,
        hq_sp 640#64, hq_sp 664#64, hq_sp 688#64, hq_sp 712#64, hq_sp 736#64, hq_imm 760#64,
        hq_sp 784#64, hq_imm 808#64, hq_sp 832#64]
    dsimp only [DummyPoly1SliceOwn]; simp only [BitVec.add_assoc, sepConj_emp]
    refine Entails.trans (by sep_perm)
      (sepConj_mono (mk 480 (by omega) d0 hne0 hal0 hbnd0)
      (sepConj_mono (mk 504 (by omega) d1 hne1 hal1 hbnd1)
      (sepConj_mono (mk 528 (by omega) d2 hne2 hal2 hbnd2)
      (sepConj_mono (mk 552 (by omega) d3 hne3 hal3 hbnd3)
      (sepConj_mono (mk 576 (by omega) d4 hne4 hal4 hbnd4)
      (sepConj_mono (mk 600 (by omega) d5 hne5 hal5 hbnd5)
      (sepConj_mono (mk 624 (by omega) d6 hne6 hal6 hbnd6)
      (sepConj_mono (mk 648 (by omega) d7 hne7 hal7 hbnd7)
      (sepConj_mono (mk 672 (by omega) d8 hne8 hal8 hbnd8)
      (sepConj_mono (mk 696 (by omega) d9 hne9 hal9 hbnd9)
      (sepConj_mono (mk 720 (by omega) d10 hne10 hal10 hbnd10)
      (sepConj_mono (mk 744 (by omega) d11 hne11 hal11 hbnd11)
      (sepConj_mono (mk 768 (by omega) d12 hne12 hal12 hbnd12)
      (sepConj_mono (mk 792 (by omega) d13 hne13 hal13 hbnd13)
      (sepConj_mono (mk 816 (by omega) d14 hne14 hal14 hbnd14)
        (mk 840 (by omega) d15 hne15 hal15 hbnd15))))))))))))))))
  have hsub16p : pa - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP =
      pa - 16 * cP := by omega
  have hsub16s : sa - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS =
      sa - 16 * cS := by omega
  rw [hsub16p, hsub16s]
  refine Entails.trans ?_ (Entails.trans (bupd_mono (hk35 _ _ _ hs))
    (wpBlk_elim_bupd_35 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post _))
  simp only [Val.encodeLE, Val.as64, Val.as128]
  unfold ptsToU64 at hsp5_un hdums ⊢
  have hall := bjoin hsp5_un (Entails.trans hdums (bupd_intro _))
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hall)
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
  rw [h336_sp]; sep_perm

private theorem v5_points_scan_10 (fp : BitVec 64) (hfp : fp = ab 0 + 1360#64)
    (selfPtr sretPtr bufPtr : BitVec 64) (encIdx : BitVec 32)
    (pad0 : List (BitVec 8)) (pts : List Point)
    (q0 q2 v8 v9 v10 : BitVec 128) (pa sa paEnd saEnd : Nat) (R : SepProp)
    (halign_stor : (pl.atomAddr storageAtom.id).toNat % 8 = 0)
    (hab0_b : (ab 0).toNat + 1328 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64) (hpad0 : pad0.length = 4)
    (hpts_len : pts.length = 16) (hn_max : ∀ pt ∈ pts, pt.value.length ≤ 65536)
    (hsret_b : sretPtr.toNat + 0x22 ≤ 2 ^ 64) (hbuf_ne : bufPtr ≠ 0#64)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hpa_32 : paEnd ≤ pa) (hsa_32 : saEnd ≤ sa)
    (hpa_conv : ∀ k : Nat, paEnd + 16 * mallocPhysCost 2 + interpListPhys pts + evalListPhys ((pointsToPolysVal pts).drop k) ≤ pa)
    (hsa_conv : ∀ k : Nat, saEnd + 16 * mallocSlotsCost 2 + interpListSlots pts + evalListSlots ((pointsToPolysVal pts).drop k) ≤ sa)
    (hpost_pts : (polyNextChunkVal { idx := encIdx, s := .points pts }).1 = { idx := encIdx + 1#32, s := .points pts } →
      ∀ pa' sa', paEnd ≤ pa' → saEnd ≤ sa' →
      (ptsTo sretPtr .full (polyNextChunkVal { idx := encIdx, s := .points pts }).2.data.toList ∗
       ptsToU16 (sretPtr + 0x20#64) .full (encIdx.setWidth 16) ∗
       ptsToU32 (selfPtr + 0x188#64) .full (encIdx + 1#32) ∗
       ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
       PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
       ptsToUninit (ab 0 + 1336#64) 8 ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap pa' sa' ∗ R) ⊢ post)
    (hpost_polys : (polyNextChunkVal { idx := encIdx, s := .points pts }).1 =
        { idx := encIdx + 1#32, s := .polys (pointsToPolysVal pts) } →
      ∀ pa' sa', paEnd ≤ pa' → saEnd ≤ sa' →
      (ptsTo sretPtr .full (polyNextChunkVal { idx := encIdx, s := .points pts }).2.data.toList ∗
       ptsToU16 (sretPtr + 0x20#64) .full (encIdx.setWidth 16) ∗
       ptsToU32 (selfPtr + 0x188#64) .full (encIdx + 1#32) ∗
       ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full (leBytes32 0#32) ∗
       PolySliceOwn m.Block (selfPtr + 8#64) .full (pointsToPolysVal pts) ∗
       ptsToUninit (ab 0 + 1336#64) 8 ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap pa' sa' ∗ R) ⊢ post) :
    (ptsToUninit (ab 0) 48 ∗
     PnRodataSlots (ab 0) selfPtr ∗
     ptsToUninit (ab 0 + 200#64) 88 ∗
     ptsToUninit (ab 0 + 336#64) 120 ∗
     ptsToU64 (ab 0 + 456#64) .full 32#64 ∗
     ptsToU64 (ab 0 + 464#64) .full bufPtr ∗
     ptsToU64 (ab 0 + 472#64) .full 0#64 ∗
     ptsToUninit (ab 0 + 480#64) 848 ∗
     ptsToUninit (ab 0 + 1336#64) 8 ∗
     ptsToUninit bufPtr 32 ∗ m.Block bufPtr 32 ∗ ptsToUninit sretPtr 0x22 ∗
     ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
     ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
     PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
     RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
     RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗
     RODataAtomLoaded reduceBytesAtom pl ∗
     ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
     m.Heap pa sa ∗ R) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 10
      [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 (BitVec.zeroExtend 64 (encIdx.setWidth 16)),
       .int .w64 fp, .int .w64 (selfPtr + 8#64), .int .w64 0#64, .int .w64 0#64, .int .w64 0#64,
       .int .w64 24#64, .v128 q2, .v128 0x1000100010001#128, .v128 q0,
       .v128 0x10001000100010001000100010001#128, .v128 v8, .v128 v9, .v128 v10] := by
  let idx16 := encIdx.setWidth 16
  suffices hloop : ∀ (rem i : Nat) (acc : List (BitVec 8)) (q0 q2 v8 v9 v10 : BitVec 128),
      i + rem = 16 → 1 ≤ rem → acc.length = 2 * i → SimdRegsOk v8 v9 v10 →
      (chunkAtLoopVal idx16 0 16 { idx := encIdx, s := .points pts }).1 =
        (chunkAtLoopVal idx16 i rem { idx := encIdx, s := .points pts }).1 →
      acc ++ (chunkAtLoopVal idx16 i rem { idx := encIdx, s := .points pts }).2.toList =
        (chunkAtLoopVal idx16 0 16 { idx := encIdx, s := .points pts }).2.toList →
      (ptsToUninit (ab 0) 48 ∗
       PnRodataSlots (ab 0) selfPtr ∗
       ptsToUninit (ab 0 + 200#64) 88 ∗
       ptsToUninit (ab 0 + 336#64) 120 ∗
       ptsToU64 (ab 0 + 456#64) .full 32#64 ∗
       ptsToU64 (ab 0 + 464#64) .full bufPtr ∗
       ptsToU64 (ab 0 + 472#64) .full (BitVec.ofNat 64 (2 * i)) ∗
       ptsToUninit (ab 0 + 480#64) 848 ∗
       ptsToUninit (ab 0 + 1336#64) 8 ∗
       ptsTo bufPtr .full acc ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) (32 - 2 * i) ∗
       m.Block bufPtr 32 ∗ ptsToUninit sretPtr 0x22 ∗
       ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
       ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
       PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
       RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
       RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗
       RODataAtomLoaded reduceBytesAtom pl ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap pa sa ∗ R) ⊢
      (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 10
        [.int .w64 selfPtr, .int .w64 sretPtr, .int .w64 (BitVec.zeroExtend 64 idx16),
         .int .w64 fp, .int .w64 (selfPtr + 8#64), .int .w64 (BitVec.ofNat 64 i),
         .int .w64 (BitVec.ofNat 64 (2 * i)), .int .w64 0#64, .int .w64 24#64,
         .v128 q2, .v128 0x1000100010001#128, .v128 q0,
         .v128 0x10001000100010001000100010001#128, .v128 v8, .v128 v9, .v128 v10] by
    have h0 := hloop 16 0 [] q0 q2 v8 v9 v10 rfl (by omega) rfl hsimd rfl rfl
    refine Entails.trans ?_ h0
    rw [ptsTo_nil, show bufPtr + BitVec.ofNat 64 0 = bufPtr by simp]; sep_perm
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro i acc q0 q2 v8 v9 v10 hsum _ hacc hsc hfst hinv
    have hi : i < 16 := by omega
    have hi_len : i < pts.length := by omega
    set pt_i := pts[i]'hi_len
    have h88_sp : ptsToUninit (ab 0 + 200#64) 88 =
        (ptsToUninit (ab 0 + 200#64) 8 ∗ ptsToUninit (ab 0 + 208#64) 16 ∗
         ptsToUninit (ab 0 + 224#64) 16 ∗ ptsToUninit (ab 0 + 240#64) 16 ∗
         ptsToUninit (ab 0 + 256#64) 16 ∗ ptsToUninit (ab 0 + 272#64) 16) := by
      rw [show (88 : Nat) = 8 + (16 + (16 + (16 + (16 + 16)))) from rfl]
      repeat (rw [ptsToUninit_add (by decide)])
      simp only [BitVec.add_assoc]; rfl
    -- B10 (tagFlag = 0) → B15
    rw [h88_sp]
    prog_steps_block
    -- B15: focus PointOwn i, store 4 × w128 at 208..272, load len
    rw [pointSliceOwn_focus m.Block (selfPtr + 8#64) .full pts hi_len]
    unfold PointOwn SpqrFlatVecOwn
    simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun yCap => sepExists_elim fun yPtr => ?_
    simp only [sepConj_assoc, sepConj_pure_pull_r']
    refine pure_sepConj_elim_left fun ⟨hy24, hymul, hyle, hy63, hy2c, hy_ne, hy_al, hyb⟩ => ?_
    have hylen_b := gf16ListLeBytes_length pt_i.value
    have hydiv2 : (gf16ListLeBytes pt_i.value).length / 2 = pt_i.value.length := by omega
    rw [hydiv2] at hyle ⊢
    simp only [↓reduceIte]
    have hpt_i :
        (ptsToU64 ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 yCap) ∗
         ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 8#64) .full yPtr ∗
         ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 16#64) .full (BitVec.ofNat 64 pt_i.value.length) ∗
         (if yCap = 0 then emp else ptsTo yPtr .full (gf16ListLeBytes pt_i.value) ∗
           ptsToUninit (yPtr + BitVec.ofNat 64 (pt_i.value.length * 2)) ((yCap - pt_i.value.length) * 2) ∗
           m.Block yPtr (yCap * 2))) ⊢
        PointOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) .full pt_i := by
      unfold PointOwn SpqrFlatVecOwn
      refine Entails.trans ?_ (sepExists_intro _ yCap)
      refine Entails.trans ?_ (sepExists_intro _ yPtr)
      dsimp only; rw [hydiv2]; simp only [↓reduceIte]
      exact pure_sepConj_intro_left ⟨hy24, by rw [← hydiv2]; exact hymul, hyle, hy63, hy2c, hy_ne, hy_al, hyb⟩ (by sep_perm)
    have hreclose_pts :
        (PointSliceOwn m.Block (selfPtr + 8#64) .full (pts.take i) ∗
         ptsToU64 ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 yCap) ∗
         ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 8#64) .full yPtr ∗
         ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 16#64) .full (BitVec.ofNat 64 pt_i.value.length) ∗
         (if yCap = 0 then emp else ptsTo yPtr .full (gf16ListLeBytes pt_i.value) ∗
           ptsToUninit (yPtr + BitVec.ofNat 64 (pt_i.value.length * 2)) ((yCap - pt_i.value.length) * 2) ∗
           m.Block yPtr (yCap * 2)) ∗
         PointSliceOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * (i + 1))) .full (pts.drop (i + 1))) ⊢
        PointSliceOwn m.Block (selfPtr + 8#64) .full pts := by
      rw [pointSliceOwn_focus m.Block (selfPtr + 8#64) .full pts hi_len]
      exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ hpt_i))
    prog_steps_block
    have hpt_max : pt_i.value.length ≤ 65536 := hn_max pt_i (List.getElem_mem hi_len)
    by_cases hlt : idx16.toNat < pt_i.value.length
    · -- Direct lookup: B15 → B16 → B17 → B13 → B9 → B10 / B186
      prog_branch_false by
        simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_setWidth]; omega
      have hcap_pos : yCap ≠ 0 := by omega
      simp only [hcap_pos, ↓reduceIte]
      have hfocus_y : ptsTo yPtr .full (gf16ListLeBytes pt_i.value) =
          (ptsTo yPtr .full (gf16ListLeBytes (pt_i.value.take idx16.toNat)) ∗
           ptsToU16 (yPtr + BitVec.ofNat 64 (2 * idx16.toNat)) .full (pt_i.value[idx16.toNat]'hlt).value ∗
           ptsTo (yPtr + BitVec.ofNat 64 (2 * (idx16.toNat + 1))) .full
             (gf16ListLeBytes (pt_i.value.drop (idx16.toNat + 1)))) := by
        have h1 := List.take_append_drop idx16.toNat pt_i.value
        have h2 := List.drop_eq_getElem_cons hlt
        conv_lhs => rw [← h1, h2]
        have hlen1 : (gf16ListLeBytes (pt_i.value.take idx16.toNat)).length = 2 * idx16.toNat := by
          rw [gf16ListLeBytes_length, List.length_take_of_le (by omega)]; omega
        have hlen2 : (gf16ListLeBytes (pt_i.value.drop (idx16.toNat + 1))).length = 2 * (pt_i.value.length - (idx16.toNat + 1)) := by
          rw [gf16ListLeBytes_length, List.length_drop]; omega
        have hlen16 : (leBytes16 (pt_i.value[idx16.toNat]'hlt).value).length = 2 := rfl
        have ha : (gf16ListLeBytes (pt_i.value.take idx16.toNat ++
            (pt_i.value[idx16.toNat]'hlt) :: pt_i.value.drop (idx16.toNat + 1))) =
            gf16ListLeBytes (pt_i.value.take idx16.toNat) ++
            (leBytes16 (pt_i.value[idx16.toNat]'hlt).value ++
             gf16ListLeBytes (pt_i.value.drop (idx16.toNat + 1))) := by
          simp only [gf16ListLeBytes, List.flatMap_append, List.flatMap_cons]
        rw [ha, ptsTo_append (by rw [List.length_append, hlen1, hlen16, hlen2]; omega), hlen1,
            ptsTo_append (by rw [hlen16, hlen2]; omega), hlen16,
            bv_add_ofNat_add, show 2 * idx16.toNat + 2 = 2 * (idx16.toNat + 1) by omega]; rfl
      rw [hfocus_y]
      prog_steps_block
      prog_branch_false by
        simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      -- B17 → B13 → B9
      have hbuf_sp2 : ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) (32 - 2 * i) =
          (ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) 1 ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i + 1)) 1 ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * (i + 1))) (32 - 2 * (i + 1))) := by
        rw [show 32 - 2 * i = 1 + (1 + (32 - 2 * (i + 1))) by omega,
            ptsToUninit_add (by omega), ptsToUninit_add (by omega),
            bv_add_ofNat_add, bv_add_ofNat_add, show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
      have h2i_1 : BitVec.ofNat 64 (2 * i) + 1#64 = BitVec.ofNat 64 (2 * i + 1) := by rw [BitVec.ofNat_add]
      rw [hbuf_sp2]
      prog_steps_block
      prog_steps_block
      prog_branch_true by
        simp only [bne_iff_ne]; rw [h2i_1]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      unfold PnRodataSlots
      rw [h2i_1]
      prog_steps_block
      have hreclose' :
          (PointSliceOwn m.Block (selfPtr + 8#64) .full (pts.take i) ∗
           ptsToU64 ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 yCap) ∗
           ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 8#64) .full yPtr ∗
           ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 16#64) .full (BitVec.ofNat 64 pt_i.value.length) ∗
           ptsTo yPtr .full (gf16ListLeBytes (pt_i.value.take idx16.toNat)) ∗
           ptsToU16 (yPtr + BitVec.ofNat 64 (2 * idx16.toNat)) .full (pt_i.value[idx16.toNat]'hlt).value ∗
           ptsTo (yPtr + BitVec.ofNat 64 (2 * (idx16.toNat + 1))) .full (gf16ListLeBytes (pt_i.value.drop (idx16.toNat + 1))) ∗
           ptsToUninit (yPtr + BitVec.ofNat 64 (pt_i.value.length * 2)) ((yCap - pt_i.value.length) * 2) ∗
           m.Block yPtr (yCap * 2) ∗
           PointSliceOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * (i + 1))) .full (pts.drop (i + 1))) ⊢
          PointSliceOwn m.Block (selfPtr + 8#64) .full pts := by
        simp only [hcap_pos, ↓reduceIte] at hreclose_pts
        have hfy := Entails.of_eq hfocus_y.symm
        exact Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ hfy) (Entails.trans (by sep_perm) hreclose_pts))
      have h88_back :
          (ptsToU64 (ab 0 + 200#64) .full (BitVec.ofNat 64 i) ∗
           ptsToU128 (ab 0 + 208#64) .full q0 ∗
           ptsToU128 (ab 0 + 224#64) .full 0x10001000100010001000100010001#128 ∗
           ptsToU128 (ab 0 + 240#64) .full q2 ∗
           ptsToU128 (ab 0 + 256#64) .full 0x1000100010001#128 ∗
           ptsToUninit (ab 0 + 272#64) 16) ⊢ |==> ptsToUninit (ab 0 + 200#64) 88 := by
        rw [h88_sp]
        exact bjoin (ptsToU64_weaken_uninit _ _)
          (bjoin ((length_leBytes128 _).symm ▸ ptsTo_uninit_of_full _ _)
          (bjoin ((length_leBytes128 _).symm ▸ ptsTo_uninit_of_full _ _)
          (bjoin ((length_leBytes128 _).symm ▸ ptsTo_uninit_of_full _ _)
          (bjoin ((length_leBytes128 _).symm ▸ ptsTo_uninit_of_full _ _) (bupd_intro _)))))
      let yv := (pt_i.value[idx16.toNat]'hlt).value
      have hhi_b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 yv >>> 8)) = (yv >>> 8).setWidth 8 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        simp [BitVec.truncate_eq_setWidth, BitVec.getLsbD_ushiftRight, hk, show 8 + k < 16 by omega,
          show 8 + k < 64 by omega]
      have hlo_b : BitVec.truncate 8 (BitVec.zeroExtend 64 yv) = yv.setWidth 8 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        simp [BitVec.truncate_eq_setWidth, hk, show k < 16 by omega]
      have hpush :
          (ptsTo bufPtr .full acc ∗
           ptsToU8 (bufPtr + BitVec.ofNat 64 (2 * i)) .full (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 yv >>> 8))) ∗
           ptsToU8 (bufPtr + BitVec.ofNat 64 (2 * i + 1)) .full (BitVec.truncate 8 (BitVec.zeroExtend 64 yv))) =
          ptsTo bufPtr .full (acc ++ [(yv >>> 8).setWidth 8, yv.setWidth 8]) := by
        rw [hhi_b, hlo_b, ← hacc]; exact push_two_bytes_append bufPtr acc _ _ (by omega)
      have h2i_2 : BitVec.ofNat 64 (2 * i) + 2#64 = BitVec.ofNat 64 (2 * (i + 1)) := by
        rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]; congr 1
      have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      rw [hi1, h2i_2]
      have hstep_fst : (chunkAtLoopVal idx16 i (rem' + 1) { idx := encIdx, s := .points pts }).1 =
          (chunkAtLoopVal idx16 (i + 1) rem' { idx := encIdx, s := .points pts }).1 := by
        rw [chunkAtLoopVal_step idx16 hi, pointAtVal_points_lt encIdx hpts_len hi idx16 hlt]
      have hstep_snd : acc ++ (chunkAtLoopVal idx16 i (rem' + 1) { idx := encIdx, s := .points pts }).2.toList =
          (acc ++ [(yv >>> 8).setWidth 8, yv.setWidth 8]) ++
          (chunkAtLoopVal idx16 (i + 1) rem' { idx := encIdx, s := .points pts }).2.toList := by
        rw [chunkAtLoopVal_step idx16 hi, pointAtVal_points_lt encIdx hpts_len hi idx16 hlt]
        simp [yv, pt_i, List.append_assoc]
      cases rem' with
      | zero =>
        prog_branch_true by rw [show i + 1 = 16 by omega]; simp
        have h456_un :
            (ptsToUninit (ab 0) 48 ∗ PnRodataSlots (ab 0) selfPtr ∗
             ptsToU64 (ab 0 + 200#64) .full (BitVec.ofNat 64 i) ∗
             ptsToU128 (ab 0 + 208#64) .full q0 ∗
             ptsToU128 (ab 0 + 224#64) .full 0x10001000100010001000100010001#128 ∗
             ptsToU128 (ab 0 + 240#64) .full q2 ∗
             ptsToU128 (ab 0 + 256#64) .full 0x1000100010001#128 ∗
             ptsToUninit (ab 0 + 272#64) 16 ∗ ptsToUninit (ab 0 + 336#64) 120) ⊢
            |==> ptsToUninit (ab 0) 456 := by
          have h456_re : (ptsToUninit (ab 0) 48 ∗ ptsToUninit (ab 0 + 48#64) 288 ∗
              ptsToUninit (ab 0 + 336#64) 120) = ptsToUninit (ab 0) 456 := by
            rw [show (456 : Nat) = 48 + (288 + 120) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
                BitVec.add_assoc]; rfl
          have hstep2 :
              (PnRodataSlots (ab 0) selfPtr ∗ (|==> ptsToUninit (ab 0 + 200#64) 88)) ⊢
              |==> ptsToUninit (ab 0 + 48#64) 288 :=
            Entails.trans (AtomSep.bupd_frame_l _ _)
              (Entails.trans (bupd_mono (pnRodataSlots_to_uninit (ab 0) selfPtr)) (Entails.of_eq (AtomSep.bupd_trans _)))
          have hmid :
              (PnRodataSlots (ab 0) selfPtr ∗
               (ptsToU64 (ab 0 + 200#64) .full (BitVec.ofNat 64 i) ∗
                ptsToU128 (ab 0 + 208#64) .full q0 ∗
                ptsToU128 (ab 0 + 224#64) .full 0x10001000100010001000100010001#128 ∗
                ptsToU128 (ab 0 + 240#64) .full q2 ∗
                ptsToU128 (ab 0 + 256#64) .full 0x1000100010001#128 ∗
                ptsToUninit (ab 0 + 272#64) 16)) ⊢
              |==> ptsToUninit (ab 0 + 48#64) 288 :=
            Entails.trans (sepConj_mono_right _ h88_back) hstep2
          rw [← h456_re]
          exact Entails.trans (by sep_perm)
            (Entails.trans (bjoin (bupd_intro (ptsToUninit (ab 0) 48))
              (bjoin hmid (bupd_intro (ptsToUninit (ab 0 + 336#64) 120)))) (bupd_mono (by sep_perm)))
        rw [show 2 * (i + 1) = 32 by omega]
        refine Entails.trans ?_ (Entails.trans (bupd_mono
          (v5_epilogue_186 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
            hwcapStackNeed hwcapInv ab post selfPtr sretPtr bufPtr encIdx
            (acc ++ [(yv >>> 8).setWidth 8, yv.setWidth 8]) pa sa
            (ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
             PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
             ptsToUninit (ab 0 + 1336#64) 8 ∗
             RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
             RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗
             RODataAtomLoaded reduceBytesAtom pl ∗
             ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)
            hsret_b (by simp; omega) hbuf_ne ?_))
          (wpBlk_elim_bupd_186 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post selfPtr sretPtr _))
        · unfold PnRodataSlots at h456_un
          simp only [Val.encodeLE, Val.as64]
          unfold ptsToU8 at hpush
          unfold ptsToU64 at h456_un hreclose' ⊢
          unfold ptsToU128 at h456_un ⊢
          rw [show 32 - 32 = 0 from rfl, ptsToUninit_zero]
          have hpush' := Entails.of_eq hpush
          have hall := bjoin h456_un (bjoin (Entails.trans hreclose' (bupd_intro _)) (Entails.trans hpush' (bupd_intro _)))
          exact Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono_left _ hall) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
        · have hfst_fin : (polyNextChunkVal { idx := encIdx, s := .points pts }).1 =
              { idx := encIdx + 1#32, s := .points pts } := by
            unfold polyNextChunkVal; dsimp only; rw [hfst, hstep_fst]; rfl
          have hsnd_fin : acc ++ [(yv >>> 8).setWidth 8, yv.setWidth 8] =
              (polyNextChunkVal { idx := encIdx, s := .points pts }).2.data.toList := by
            unfold polyNextChunkVal; dsimp only [idx16] at hinv hstep_snd
            rw [← hinv, hstep_snd]; dsimp [chunkAtLoopVal]; rw [List.append_nil]
          rw [hsnd_fin]
          refine Entails.trans ?_ (hpost_pts hfst_fin pa sa hpa_32 hsa_32)
          sep_cancel
      | succ rem'' =>
        prog_branch_false by
          simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have habs10 : ProofLib.Core.V5.blockAbsorbsBupd
            GeneratedLean.VDec.SpqrV5PolyNextChunkDecomp.spqrPolyNextChunk_l2 16 10 false = true := by decide
        refine Entails.trans ?_ (Entails.trans (bupd_mono
          (ih (i + 1) (acc ++ [(yv >>> 8).setWidth 8, yv.setWidth 8])
            q0 q2 v8 v9 v10 (by omega) (by omega) (by simp; omega) hsc (hfst.trans hstep_fst)
            (by rw [← hstep_snd]; exact hinv)))
          (ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (A := ProofLib.Arm64.V4.arm64V4Arch) habs10))
        unfold PnRodataSlots
        simp only [Val.encodeLE, Val.as64]
        unfold ptsToU8 at hpush
        unfold ptsToU64 at h88_back hreclose' ⊢
        unfold ptsToU128 at h88_back ⊢
        have hpush' := Entails.of_eq hpush
        have hall := bjoin h88_back (bjoin (Entails.trans hreclose' (bupd_intro _)) (Entails.trans hpush' (bupd_intro _)))
        exact Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ hall) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
    · -- Trigger `.points → .polys` conversion: B15 → B18..B34 → B35..B145 → B146 → B185 → B11
      prog_branch_true by
        simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_setWidth]; omega
      have hones_pack :
          (ptsToU128 (ab 0 + 208#64) .full q0 ∗
           ptsToU128 (ab 0 + 224#64) .full 0x10001000100010001000100010001#128 ∗
           ptsToU128 (ab 0 + 240#64) .full q2 ∗
           ptsToU128 (ab 0 + 256#64) .full 0x1000100010001#128) ⊢
          OnesSimdSlots (ab 0) := by
        unfold OnesSimdSlots; rw [pack8h_ones, pack4h_ones]
        refine Entails.trans (by sep_perm)
          (sepConj_mono (sepExists_intro _ q0)
          (sepConj_mono Entails.rfl (sepConj_mono (sepExists_intro _ q2) Entails.rfl)))
      have h48_sp : ptsToUninit (ab 0) 48 =
          (ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 12#64) 4 ∗
           ptsToUninit (ab 0 + 16#64) 24 ∗ ptsToUninit (ab 0 + 40#64) 8) := by
        rw [show (48 : Nat) = 12 + (4 + (24 + 8)) from rfl]
        repeat (rw [ptsToUninit_add (by decide)])
        simp only [BitVec.add_assoc]; rfl
      have h16_re : (ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 12#64) 4) = ptsToUninit (ab 0) 16 := by
        rw [show (16 : Nat) = 12 + 4 from rfl, ptsToUninit_add (by decide)]
      have h272_sp : ptsToUninit (ab 0 + 272#64) 16 =
          (ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 8) := by
        rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
      have h120_sp : ptsToUninit (ab 0 + 336#64) 120 =
          (ptsToUninit (ab 0 + 336#64) 112 ∗ ptsToUninit (ab 0 + 448#64) 8) := by
        rw [show (120 : Nat) = 112 + 8 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
      have h848_sp : ptsToUninit (ab 0 + 480#64) 848 =
          (ptsToUninit (ab 0 + 480#64) 384 ∗ ptsToUninit (ab 0 + 864#64) 16 ∗
           ptsToUninit (ab 0 + 880#64) 24 ∗ ptsToUninit (ab 0 + 904#64) 360 ∗
           ptsToUninit (ab 0 + 1264#64) 64) := by
        have h1 := ptsToUninit_add (addr := ab 0 + 480#64) (m := 384) (n := 464) (by decide)
        have h2 := ptsToUninit_add (addr := ab 0 + 864#64) (m := 16) (n := 448) (by decide)
        have h3 := ptsToUninit_add (addr := ab 0 + 880#64) (m := 24) (n := 424) (by decide)
        have h4 := ptsToUninit_add (addr := ab 0 + 904#64) (m := 360) (n := 64) (by decide)
        rw [show ab 0 + 480#64 + BitVec.ofNat 64 384 = ab 0 + 864#64 by rw [BitVec.add_assoc]; rfl] at h1
        rw [show ab 0 + 864#64 + BitVec.ofNat 64 16 = ab 0 + 880#64 by rw [BitVec.add_assoc]; rfl] at h2
        rw [show ab 0 + 880#64 + BitVec.ofNat 64 24 = ab 0 + 904#64 by rw [BitVec.add_assoc]; rfl] at h3
        rw [show ab 0 + 904#64 + BitVec.ofNat 64 360 = ab 0 + 1264#64 by rw [BitVec.add_assoc]; rfl] at h4
        rw [h1, h2, h3, h4]
      have h880_re : (ptsToUninit (ab 0 + 880#64) 24 ∗ ptsToUninit (ab 0 + 904#64) 360) =
          ptsToUninit (ab 0 + 880#64) 384 := by
        have h := ptsToUninit_add (addr := ab 0 + 880#64) (m := 24) (n := 360) (by decide)
        rw [show ab 0 + 880#64 + BitVec.ofNat 64 24 = ab 0 + 904#64 by rw [BitVec.add_assoc]; rfl] at h
        exact h.symm
      rw [h48_sp, h272_sp, h120_sp, h848_sp]
      have hpa_c := hpa_conv i; have hsa_c := hsa_conv i
      unfold PnRodataSlots
      unfold ptsToU64 at hreclose_pts ⊢
      unfold ptsToU128 at hones_pack ⊢
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (sepConj_mono hreclose_pts hones_pack)) ?_)
      refine Entails.trans (by unfold ptsToU64 ptsToU128; sep_perm)
        (v5_init_dummies_18 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post
          fp selfPtr sretPtr idx16 v8 v9 v10 pa sa _ hab0_b hsc (by omega) (by omega) fun v8_1 v9_1 v10_1 hs1 => ?_)
      refine Entails.trans (by unfold PnRodataSlots; sep_perm)
        (v5_conv_loop_35 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post
          fp hfp selfPtr pts v8_1 v9_1 v10_1 (pa - 16 * mallocPhysCost 2) (sa - 16 * mallocSlotsCost 2)
          (paEnd + evalListPhys ((pointsToPolysVal pts).drop i))
          (saEnd + evalListSlots ((pointsToPolysVal pts).drop i)) _
          halign_stor hpts_len hn_max hs1 (by omega) (by omega) fun v8_2 v9_2 v10_2 pa2 sa2 _ hpa2 hsa2 => ?_)
      refine Entails.trans (by rw [← h16_re, h272_sp, h120_sp, ← h880_re]; sep_perm)
        (v5_install_185 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post
          fp selfPtr sretPtr bufPtr encIdx pad0 pts i acc v8_2 v9_2 v10_2 pa2 sa2 paEnd saEnd
          (ptsToUninit (ab 0 + 1336#64) 8 ∗
           RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
           RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗
           RODataAtomLoaded reduceBytesAtom pl ∗ R)
          hab0_b hself_bnd hpad0 hpts_len hn_max hi hacc hsret_b hbuf_ne hpa2 hsa2 fun pa' sa' hpa' hsa' => ?_)
      have hlen_p : (pointsToPolysVal pts).length = 16 := by simp [pointsToPolysVal, hpts_len]
      have hconv_step : chunkAtLoopVal idx16 i (16 - i) { idx := encIdx, s := .points pts } =
          chunkAtLoopVal idx16 i (16 - i) { idx := encIdx, s := .polys (pointsToPolysVal pts) } := by
        rw [show 16 - i = rem' + 1 by omega, chunkAtLoopVal_step idx16 hi, chunkAtLoopVal_step idx16 hi,
            pointAtVal_points_ge encIdx hpts_len hi idx16 hlt, pointAtVal_polys encIdx hlen_p hi idx16]
      have hfst_poly : (polyNextChunkVal { idx := encIdx, s := .points pts }).1 =
          { idx := encIdx + 1#32, s := .polys (pointsToPolysVal pts) } := by
        unfold polyNextChunkVal; dsimp only
        rw [hfst, show rem' + 1 = 16 - i by omega, hconv_step,
            chunkAtLoopVal_polys_fst idx16 encIdx hlen_p (16 - i) i (by omega)]
      have hsnd_poly : acc ++ (chunkAtLoopVal idx16 i (16 - i) { idx := encIdx, s := .polys (pointsToPolysVal pts) }).2.toList =
          (polyNextChunkVal { idx := encIdx, s := .points pts }).2.data.toList := by
        unfold polyNextChunkVal; dsimp only [idx16] at hinv hconv_step ⊢
        rw [← hinv, show rem' + 1 = 16 - i by omega, hconv_step]
      rw [hsnd_poly]
      refine Entails.trans ?_ (hpost_polys hfst_poly pa' sa' hpa' hsa')
      sep_cancel

/-- Master V5 proof (`B0 → B1 → B2 | B8 → B10 → ... → B186`) for `PolyEncoder::next_chunk`. -/
theorem v5_entry_0 (selfPtr sretPtr : BitVec 64) (pad0 pad1 : List (BitVec 8)) (enc : PolyEncoder)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrPolyNextChunkPlacement pl)
    (halign_stor : (pl.atomAddr storageAtom.id).toNat % 8 = 0)
    (hab0_b : (ab 0).toNat + 1328 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64) (hsret_b : sretPtr.toNat + 0x22 ≤ 2 ^ 64)
    (hpad0 : pad0.length = 4)
    (hwf : PolyEncoderNextChunkMaxOk enc) (hbnd : PolyEncoderNextChunkBound enc physAvail)
    (hphys : nextChunkPhysCost enc ≤ physAvail) (hslots : nextChunkSlotsCost enc ≤ slotsAvail)
    (hpost : (pnCorePost m selfPtr sretPtr pad0 pad1 enc physAvail slotsAvail lseAddr dqLse lseFlag hwcapInv ∗
      ptsToUninit (ab 0 + 1336#64) 8) ⊢ post) :
    (ptsToUninit (ab 0) 1328 ∗ ptsToUninit (ab 0 + 1336#64) 8 ∗
     ptsTo (selfPtr + 4#64) .full pad0 ∗ ptsToU32 (selfPtr + 0x188#64) .full enc.idx ∗
     ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
     (match enc.s with
      | .points pts => ptsToU32 selfPtr .full 0#32 ∗ PointSliceOwn m.Block (selfPtr + 8#64) .full pts
      | .polys polys => ptsToU32 selfPtr .full 1#32 ∗ PolySliceOwn m.Block (selfPtr + 8#64) .full polys) ∗
     ptsToUninit sretPtr 0x22 ∗ SpqrPolyNextChunkCodeCtx pl ∗
     ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
     m.Heap physAvail slotsAvail) ⊢
    (pnCtx m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post).wpBlk 0
      [.int .w64 sretPtr, .int .w64 selfPtr] := by
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ (pnRoDataAtoms_of_ctx hpl)) ?_)
  have halloc : ptsToUninit (ab 0) 1328 =
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 448 ∗
       ptsToUninit (ab 0 + 456#64) 8 ∗ ptsToUninit (ab 0 + 464#64) 8 ∗
       ptsToUninit (ab 0 + 472#64) 8 ∗ ptsToUninit (ab 0 + 480#64) 848) := by
    rw [show (1328 : Nat) = 8 + (448 + (8 + (8 + (8 + 848)))) from rfl]
    repeat (rw [ptsToUninit_add (by decide)])
    simp only [BitVec.add_assoc]; rfl
  have h456_re : (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 448) = ptsToUninit (ab 0) 456 := by
    rw [show (456 : Nat) = 8 + 448 from rfl, ptsToUninit_add (by decide)]
  have hcost32_p : mallocPhysCost 32 ≤ physAvail := by
    cases hs : enc.s <;> simp only [nextChunkPhysCost, hs] at hphys <;> omega
  have hcost32_s : mallocSlotsCost 32 ≤ slotsAvail := by
    cases hs : enc.s <;> simp only [nextChunkSlotsCost, hs] at hslots <;> omega
  -- B0: store 0 at ab 0, load idx16 at selfPtr + 0x188, weaken ab 0 back to uninit, call noAlloc + alloc(32, 1)
  rw [halloc, ptsToU32_split_u16 (selfPtr + 0x188#64) enc.idx]
  prog_steps_block
  have h0_back : ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 0#64)) ⊢ |==> ptsToUninit (ab 0) 8 :=
    ptsToU64_weaken_uninit (ab 0) 0#64
  refine Entails.trans ?_ (@AtomSep.IPM.ElimBupd.elim_bupd SepProp AtomSep.IPM.instIpmLogicAtomSep _ _)
  refine Entails.trans (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ h0_back) (bupd_frame_r _ _)))
    (bupd_mono ?_)
  prog_ext_call! (pnExt_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) => _
  prog_steps_block
  refine Entails.trans (by sep_perm) (conv_call_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
    hwcapStackNeed hwcapInv ab physAvail slotsAvail 32#64 1#64 32 rfl rfl (by decide) (by decide)
    (by decide) (by decide) hcost32_p hcost32_s fun bufPtr hbuf_ne _hbuf_al _hbuf_bnd => ?_)
  prog_steps_block
  prog_branch_false by simp only [beq_eq_false_iff_ne]; exact hbuf_ne
  -- B1: store 0 at ab 0 + 472, store (32, bufPtr) at ab 0 + 456/464, branch on tag at selfPtr
  cases hs : enc.s with
  | polys polys =>
    dsimp only
    simp only [PolyEncoderNextChunkMaxOk, hs] at hwf
    rcases hwf with ⟨hlen16, hmax⟩
    simp only [nextChunkPhysCost, hs] at hphys
    simp only [nextChunkSlotsCost, hs] at hslots
    prog_steps_block
    have hre32 := (ptsToU32_split_u16 (selfPtr + 0x188#64) enc.idx).symm
    refine Entails.trans ?_
      (v5_polys_loop_2 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post
        selfPtr sretPtr bufPtr enc.idx polys
        (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)
        (physAvail - nextChunkPhysCost enc) (slotsAvail - nextChunkSlotsCost enc)
        (ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
         ptsTo (selfPtr + 0x18c#64) .full pad1 ∗ ptsToUninit (ab 0 + 1336#64) 8 ∗ PnRoDataAtoms pl)
        hlen16 hmax hsret_b hbuf_ne
        (by simp only [nextChunkPhysCost, hs, evalListPhys]; omega)
        (by simp only [nextChunkSlotsCost, hs, evalListSlots]; omega)
        fun pa' sa' hpa' hsa' => ?_)
    · simp only [Val.encodeLE, Val.as64]
      rw [ptsToU32_split_u16 (selfPtr + 0x188#64) enc.idx]
      unfold ptsToU64; rw [← h456_re]; sep_perm
    · have hout_s : (polyNextChunkVal enc).1.s = .polys polys := by
        unfold polyNextChunkVal; cases enc; simp only at hs; subst hs
        dsimp only; rw [chunkAtLoopVal_polys_fst _ _ hlen16 16 0 rfl]
      have hout_d : (polyNextChunkVal enc).2 =
          { data := (chunkAtLoopVal (enc.idx.setWidth 16) 0 16 { idx := enc.idx, s := .polys polys }).2,
            index := enc.idx.setWidth 16 } := by
        unfold polyNextChunkVal; cases enc; simp only at hs; subst hs; rfl
      refine Entails.trans ?_ hpost
      unfold pnCorePost ChunkOwn
      rw [hout_s, hs, hout_d]; dsimp only
      rw [eq_true hsret_b, AtomSep.pure_true, AtomSep.emp_sepConj]
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (m.Heap_mono hpa' hsa')) |>.trans (by sep_cancel)
  | points pts =>
    dsimp only
    have hwf' := hwf; simp only [PolyEncoderNextChunkMaxOk, hs] at hwf'
    have henc_pts : enc = { idx := enc.idx, s := .points pts } := by cases enc; simp only at hs; subst hs; rfl
    have hn_max : ∀ pt ∈ pts, pt.value.length ≤ 65536 :=
      pts_le_65536_of_bound (henc_pts ▸ hphys) (henc_pts ▸ hbnd)
    simp only [nextChunkPhysCost, hs] at hphys
    simp only [nextChunkSlotsCost, hs] at hslots
    prog_steps_block
    -- B8: split ab 0 (456 B) into 48 + rodata slots + 88 + 120, step Op.undef, load all 10 .rodata atoms
    have h456_sp : ptsToUninit (ab 0) 456 =
        (ptsToUninit (ab 0) 48 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 32 ∗
         ptsToUninit (ab 0 + 96#64) 16 ∗ ptsToUninit (ab 0 + 112#64) 8 ∗ ptsToUninit (ab 0 + 120#64) 8 ∗
         ptsToUninit (ab 0 + 128#64) 8 ∗ ptsToUninit (ab 0 + 136#64) 8 ∗ ptsToUninit (ab 0 + 144#64) 16 ∗
         ptsToUninit (ab 0 + 160#64) 16 ∗ ptsToUninit (ab 0 + 176#64) 16 ∗ ptsToUninit (ab 0 + 192#64) 8 ∗
         ptsToUninit (ab 0 + 200#64) 88 ∗ ptsToUninit (ab 0 + 288#64) 16 ∗ ptsToUninit (ab 0 + 304#64) 16 ∗
         ptsToUninit (ab 0 + 320#64) 16 ∗ ptsToUninit (ab 0 + 336#64) 120) := by
      rw [show (456 : Nat) = 48 + (16 + (32 + (16 + (8 + (8 + (8 + (8 + (16 + (16 + (16 + (8 + (88 + (16 + (16 + (16 + 120))))))))))))))) from rfl]
      repeat (rw [ptsToUninit_add (by decide)])
      simp only [BitVec.add_assoc]; rfl
    have h456_merge :
        (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 448) ⊢
        (ptsToUninit (ab 0) 48 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 32 ∗
         ptsToUninit (ab 0 + 96#64) 16 ∗ ptsToUninit (ab 0 + 112#64) 8 ∗ ptsToUninit (ab 0 + 120#64) 8 ∗
         ptsToUninit (ab 0 + 128#64) 8 ∗ ptsToUninit (ab 0 + 136#64) 8 ∗ ptsToUninit (ab 0 + 144#64) 16 ∗
         ptsToUninit (ab 0 + 160#64) 16 ∗ ptsToUninit (ab 0 + 176#64) 16 ∗ ptsToUninit (ab 0 + 192#64) 8 ∗
         ptsToUninit (ab 0 + 200#64) 88 ∗ ptsToUninit (ab 0 + 288#64) 16 ∗ ptsToUninit (ab 0 + 304#64) 16 ∗
         ptsToUninit (ab 0 + 320#64) 16 ∗ ptsToUninit (ab 0 + 336#64) 120) := by
      rw [h456_re, h456_sp]; exact Entails.rfl
    unfold PnRoDataAtoms
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ h456_merge) ?_)
    prog_enter
    refine ProofLib.V4.Tactics.wpOps_undef_erased
      (A := ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg _ {} _)
      fun u0 => ?_
    cases u0 with
    | v128 q0 =>
      intro _
      let arch := ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased pnProg
        (pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) {} (fun o _ => onExit o)
      let ext := pnExt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      have hro_rw :
          (ptsTo (pl.atomAddr cst8_off28Atom.id) .discarded cst8_off28Atom.bytes ∗
           ptsTo (pl.atomAddr cst8_off30Atom.id) .discarded cst8_off30Atom.bytes ∗
           ptsTo (pl.atomAddr cst16_off230Atom.id) .discarded cst16_off230Atom.bytes ∗
           ptsTo (pl.atomAddr cst16_off240Atom.id) .discarded cst16_off240Atom.bytes ∗
           ptsTo (pl.atomAddr cst16_off250Atom.id) .discarded cst16_off250Atom.bytes ∗
           ptsTo (pl.atomAddr cst16_off260Atom.id) .discarded cst16_off260Atom.bytes ∗
           ptsTo (pl.atomAddr cst16_off270Atom.id) .discarded cst16_off270Atom.bytes ∗
           ptsTo (pl.atomAddr cst16_off280Atom.id) .discarded cst16_off280Atom.bytes ∗
           ptsTo (pl.atomAddr cst16_off290Atom.id) .discarded cst16_off290Atom.bytes ∗
           ptsTo (pl.atomAddr cst16_off2a0Atom.id) .discarded cst16_off2a0Atom.bytes) =
          (ptsTo (arch.symAddr ext 12) .discarded (leBytes64 (word64OfBytesLE cst8_off28Atom.bytes 0)) ∗
           ptsTo (arch.symAddr ext 7) .discarded (leBytes64 (word64OfBytesLE cst8_off30Atom.bytes 0)) ∗
           ptsTo (arch.symAddr ext 5) .discarded (leBytes128 (word128OfBytesLE cst16_off230Atom.bytes 0)) ∗
           ptsTo (arch.symAddr ext 13) .discarded (leBytes128 (word128OfBytesLE cst16_off240Atom.bytes 0)) ∗
           ptsTo (arch.symAddr ext 6) .discarded (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
           ptsTo (arch.symAddr ext 8) .discarded (leBytes128 (word128OfBytesLE cst16_off260Atom.bytes 0)) ∗
           ptsTo (arch.symAddr ext 9) .discarded (leBytes128 (word128OfBytesLE cst16_off270Atom.bytes 0)) ∗
           ptsTo (arch.symAddr ext 4) .discarded (leBytes128 (word128OfBytesLE cst16_off280Atom.bytes 0)) ∗
           ptsTo (arch.symAddr ext 10) .discarded (leBytes128 (word128OfBytesLE cst16_off290Atom.bytes 0)) ∗
           ptsTo (arch.symAddr ext 11) .discarded (leBytes128 (word128OfBytesLE cst16_off2a0Atom.bytes 0))) := by
        have h12 : cst8_off28Atom.bytes = leBytes64 (word64OfBytesLE cst8_off28Atom.bytes 0) := by decide
        have h7 : cst8_off30Atom.bytes = leBytes64 (word64OfBytesLE cst8_off30Atom.bytes 0) := by decide
        have h5 : cst16_off230Atom.bytes = leBytes128 (word128OfBytesLE cst16_off230Atom.bytes 0) := by decide
        have h13 : cst16_off240Atom.bytes = leBytes128 (word128OfBytesLE cst16_off240Atom.bytes 0) := by decide
        have h6 : cst16_off250Atom.bytes = leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0) := by decide
        have h8 : cst16_off260Atom.bytes = leBytes128 (word128OfBytesLE cst16_off260Atom.bytes 0) := by decide
        have h9 : cst16_off270Atom.bytes = leBytes128 (word128OfBytesLE cst16_off270Atom.bytes 0) := by decide
        have h4 : cst16_off280Atom.bytes = leBytes128 (word128OfBytesLE cst16_off280Atom.bytes 0) := by decide
        have h10 : cst16_off290Atom.bytes = leBytes128 (word128OfBytesLE cst16_off290Atom.bytes 0) := by decide
        have h11 : cst16_off2a0Atom.bytes = leBytes128 (word128OfBytesLE cst16_off2a0Atom.bytes 0) := by decide
        rw [h12, h7, h5, h13, h6, h8, h9, h4, h10, h11]; rfl
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (Entails.of_eq hro_rw)) ?_)
      prog_steps_block 200
      have hsimd0 : SimdRegsOk
          (BitVec.zeroExtend 128 (word64OfBytesLE cst8_off30Atom.bytes 0))
          (BitVec.zeroExtend 128 (word64OfBytesLE cst8_off28Atom.bytes 0))
          0x4000400040004#128 := by
        refine ⟨?_, ?_, by decide⟩
        · rw [cst8_off30_val]; decide
        · rw [cst8_off28_val]; decide
      have hre32 := (ptsToU32_split_u16 (selfPtr + 0x188#64) enc.idx).symm
      refine Entails.trans ?_
        (v5_points_scan_10 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post
          (ab 0 + 1360#64) rfl selfPtr sretPtr bufPtr enc.idx pad0 pts q0
          (word128OfBytesLE cst16_off2a0Atom.bytes 0)
          (BitVec.zeroExtend 128 (word64OfBytesLE cst8_off30Atom.bytes 0))
          (BitVec.zeroExtend 128 (word64OfBytesLE cst8_off28Atom.bytes 0))
          0x4000400040004#128
          (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)
          (physAvail - nextChunkPhysCost enc) (slotsAvail - nextChunkSlotsCost enc)
          (ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
           ptsTo (pl.atomAddr cst8_off28Atom.id) .discarded cst8_off28Atom.bytes ∗
           ptsTo (pl.atomAddr cst8_off30Atom.id) .discarded cst8_off30Atom.bytes ∗
           ptsTo (pl.atomAddr cst16_off230Atom.id) .discarded cst16_off230Atom.bytes ∗
           ptsTo (pl.atomAddr cst16_off240Atom.id) .discarded cst16_off240Atom.bytes ∗
           ptsTo (pl.atomAddr cst16_off250Atom.id) .discarded cst16_off250Atom.bytes ∗
           ptsTo (pl.atomAddr cst16_off260Atom.id) .discarded cst16_off260Atom.bytes ∗
           ptsTo (pl.atomAddr cst16_off270Atom.id) .discarded cst16_off270Atom.bytes ∗
           ptsTo (pl.atomAddr cst16_off280Atom.id) .discarded cst16_off280Atom.bytes ∗
           ptsTo (pl.atomAddr cst16_off290Atom.id) .discarded cst16_off290Atom.bytes ∗
           ptsTo (pl.atomAddr cst16_off2a0Atom.id) .discarded cst16_off2a0Atom.bytes)
          halign_stor hab0_b hself_bnd hpad0 hwf'.1 hn_max hsret_b hbuf_ne hsimd0
          (by simp only [nextChunkPhysCost, hs]; omega)
          (by simp only [nextChunkSlotsCost, hs]; omega)
          (fun k => by have := points_conv_phys_le pts k; simp only [nextChunkPhysCost, hs]; omega)
          (fun k => by have := points_conv_slots_le pts k; simp only [nextChunkSlotsCost, hs]; omega)
          (fun hst pa' sa' hpa' hsa' => by
            refine Entails.trans ?_ hpost
            have henc_eq : { idx := enc.idx, s := .points pts } = enc := by cases enc; simp only at hs; subst hs; rfl
            rw [henc_eq] at hst ⊢
            unfold pnCorePost ChunkOwn
            rw [show (polyNextChunkVal enc).1.s = .points pts by rw [hst]]
            have hidx_c : (polyNextChunkVal enc).2.index = enc.idx.setWidth 16 := rfl
            rw [hidx_c, eq_true hsret_b, AtomSep.pure_true, AtomSep.emp_sepConj]; dsimp only
            exact Entails.trans (by sep_perm) (sepConj_mono_left _ (m.Heap_mono hpa' hsa')) |>.trans (by sep_cancel))
          (fun hst pa' sa' hpa' hsa' => by
            refine Entails.trans ?_ hpost
            have henc_eq : { idx := enc.idx, s := .points pts } = enc := by cases enc; simp only at hs; subst hs; rfl
            rw [henc_eq] at hst ⊢
            unfold pnCorePost ChunkOwn
            rw [show (polyNextChunkVal enc).1.s = .polys (pointsToPolysVal pts) by rw [hst], hs]
            have hidx_c : (polyNextChunkVal enc).2.index = enc.idx.setWidth 16 := rfl
            rw [hidx_c, eq_true hsret_b, AtomSep.pure_true, AtomSep.emp_sepConj]; dsimp only
            exact Entails.trans (by sep_perm) (sepConj_mono_left _ (m.Heap_mono hpa' hsa')) |>.trans (by sep_cancel)))
      · unfold PnRodataSlots
        simp only [Val.encodeLE, Val.as64, Val.as128]
        rw [ptsToU32_split_u16 (selfPtr + 0x188#64) enc.idx]
        unfold ptsToU64 ptsToU128
        exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (Entails.of_eq hro_rw.symm)) (by sep_perm))
    | int _ _ | bool _ => simp [ProofLib.V4.Val.ty]

end Blocks

end LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecConv
