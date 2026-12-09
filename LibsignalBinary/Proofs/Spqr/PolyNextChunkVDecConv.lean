/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import GeneratedLean.SpqrAtoms
import LibsignalBinary.Proofs.Spqr.Gf16Reduce
import LibsignalBinary.Proofs.Spqr.PolyEval
import LibsignalBinary.Proofs.Spqr.PolyDropBase
import LibsignalBinary.Proofs.Spqr.PolyDrop16
import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecEnum
import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecTables
import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBasisGen
import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecSum

/-!
# VDec Conversion, Scan, & Entry Proofs for `<PolyEncoder as Encoder>::next_chunk` (`PolyNextChunkVDecConv`)

Completes the IR proof of `spqrPolyNextChunkIR` by chaining `B18..B34` (16 dummy-poly init),
`B35..B144` (16-slot `Point → Poly` conversion via `VDecEnum`/`VDecTables`/`VDecBasisGen`/`VDecSum`),
`B145 → B184` (`memcpy` + `drop16` + tag=1 install), `B9..B17` (`.points` scan & post-conversion
`.polys` loop), and `B0..B1`/`B8` (entry, 32 B output allocation, `.rodata` setup).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecConv

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_zero ptsToUninit_add ptsTo_uninit_of_full
  sepConj_emp emp_sepConj sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  pers_dup bupd_intro bupd_mono bupd_sepConj bupd_frame_r
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom RODataAtomLoaded roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost freePhysRefund MAX_MALLOC_REQ)
open CryptoVerification.LibsignalSpqrV1 (GF16 Poly Point Pt PolyEncoder)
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
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  PolyEncoderNextChunkMaxOk pointsToPolysVal fromCompletePointsVal fromCompletePointsVal_length
  pointAtVal chunkAtLoopVal polyNextChunkVal
  pointInterpPhysNeed pointInterpSlotsNeed nextChunkPhysCost nextChunkSlotsCost
  SpqrPolyNextChunkPlacement SpqrPolyNextChunkCodeCtx
  roData_cst16_off280 roData_cst16_off230 roData_cst16_off290
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase (
  pnIR pnIR_allocas pnCallees pnRetPost pnTailPost
  pnCallees_alloc pnCallees_noAlloc pnCallees_memcpy pnCallees_drop16 pnCallees_computeAt
  pnCallees_symAddr_14 pnCallees_symAddr_15 pnCallees_symAddr_16 pnCallees_symAddr_17
  pnCallees_symAddr_18 pnCallees_symAddr_19 pnCallees_symAddr_20 pnCallees_symAddr_21
  pnCallees_symAddr_22 pnCallees_symAddr_23
  PolyEncoderNextChunkBound pts_le_65536_of_bound
  evalListPhys evalListSlots interpListPhys interpListSlots
  evalListPhys_drop evalListSlots_drop interpListPhys_drop interpListSlots_drop
  points_conv_phys_le points_conv_slots_le
  chunkAtLoopVal_step pointAtVal_polys pointAtVal_points_lt pointAtVal_points_ge chunkAtLoopVal_polys_fst
  ptsToU64_eq_u32_pad0 ptsToU64_to_uninit ptsToU128_to_uninit
  PnRodataSlots pnRodataSlots_to_uninit SimdRegsOk simdRegsOk_fmov
  DummyPoly1Own DummyPoly1SliceOwn OptPtVecBlock
  bv_add_ofNat_add ptsTo_u64_pair polySliceOwn_append polySliceOwn_focus pointSliceOwn_focus
  pnCorePost ir_epilogue_185 ir_polys_loop_4
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecEnum (pack4h pack8h ir_enum_35)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecTables (
  atom191 atom192 atom193 atom194
  basisMaxPhysCost basisMaxSlotsCost lagrangeSumPhysCost lagrangeSumSlotsCost
  pointInterpPhysNeed_split pointInterpSlotsNeed_split
  ptsTo_weaken_uninit ptsToU64_weaken_uninit ir_tables_dispatch_52
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBasisGen (OnesSimdSlots ir_basis_gen_80)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecSum (
  SlotWritebackCont ir_empty_sum_98 ir_lagrange_sum_104
)
open LibsignalBinary.Generated.Spqr (
  cst8_off28Atom cst8_off30Atom
  cst16_off230Atom cst16_off240Atom cst16_off250Atom cst16_off260Atom
  cst16_off270Atom cst16_off280Atom cst16_off290Atom cst16_off2a0Atom
)
open VDec.IR (IRReaches Val)
open VDec.Lift (abiCallSpec)

/-! ## 1. Read-Only Data Bundle & Pure/Sep Helpers -/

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

private theorem word128OfBytesLE_leBytes128_append_0 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 0 = a := by
  have h : word128OfBytesLE (leBytes128 a ++ leBytes128 b) 0 = word128OfBytesLE (leBytes128 a) 0 := by
    have hget : ∀ k, k < 16 → (leBytes128 a ++ leBytes128 b)[k]? = (leBytes128 a)[k]? :=
      fun k hk => List.getElem?_append_left (by simp; omega)
    unfold word128OfBytesLE word64OfBytesLE word32OfBytesLE
    simp (disch := decide) only [List.getD_eq_getElem?_getD, Nat.reduceAdd, Nat.zero_add, hget]
  exact h.trans (AtomSep.Pure.word128OfBytesLE_leBytes128 a)

private theorem word128OfBytesLE_leBytes128_append_16 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 16 = b := by
  have h : word128OfBytesLE (leBytes128 a ++ leBytes128 b) 16 = word128OfBytesLE (leBytes128 b) 0 := by
    have hget : ∀ k, 16 ≤ k → (leBytes128 a ++ leBytes128 b)[k]? = (leBytes128 b)[k - 16]? := fun k hk => by
      rw [List.getElem?_append_right (by simp; omega), show (leBytes128 a).length = 16 by simp]
    unfold word128OfBytesLE word64OfBytesLE word32OfBytesLE
    simp (disch := decide) only [List.getD_eq_getElem?_getD, Nat.reduceAdd, Nat.zero_add, hget, Nat.reduceSub]
  exact h.trans (AtomSep.Pure.word128OfBytesLE_leBytes128 b)

/-! ## 2. Post-Conversion `.polys` Loop (`B11 → B13 → B9 → B10 / B185`) -/

section Blocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
  (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
  (hwcapStackNeed : Nat) (hwcapInv : SepProp)
  (ab : Nat → BitVec 64) (post : SepProp)

private theorem ir_post_conv_b11 (selfPtr sretPtr bufPtr : BitVec 64) (encIdx : BitVec 32)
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
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 11
      [.i64 (BitVec.zeroExtend 64 (encIdx.setWidth 16)), .v128 q0,
       .v128 0x10001000100010001000100010001#128, .v128 q2, .v128 0x1000100010001#128,
       .i64 (BitVec.ofNat 64 i), .i64 24#64, .i64 (selfPtr + 8#64), .i64 sretPtr, .i64 selfPtr,
       .v128 v9, .v128 v10, .v128 v8]
      (ptsToUninit (ab 0) 36 ∗
       PnRodataSlots (ab 0) selfPtr ∗
       ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 i) ∗
       ptsToUninit (ab 0 + 196#64) 64 ∗
       ptsToUninit (ab 0 + 260#64) 16 ∗
       ptsToUninit (ab 0 + 324#64) 120 ∗
       ptsToU64 (ab 0 + 444#64) .full 32#64 ∗
       ptsToU64 (ab 0 + 452#64) .full bufPtr ∗
       ptsToU64 (ab 0 + 460#64) .full (BitVec.ofNat 64 (2 * i)) ∗
       ptsToUninit (ab 0 + 468#64) 848 ∗
       ptsTo bufPtr .full acc ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) (32 - 2 * i) ∗
       m.Block bufPtr 32 ∗ ptsToUninit sretPtr 0x22 ∗
       ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
       PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap pa sa ∗ R)
      (pnTailPost post) := by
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
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 11
        [.i64 (BitVec.zeroExtend 64 idx16), .v128 q0,
         .v128 0x10001000100010001000100010001#128, .v128 q2, .v128 0x1000100010001#128,
         .i64 (BitVec.ofNat 64 i), .i64 24#64, .i64 (selfPtr + 8#64), .i64 sretPtr, .i64 selfPtr,
         .v128 v9, .v128 v10, .v128 v8]
        (ptsToUninit (ab 0) 36 ∗
         PnRodataSlots (ab 0) selfPtr ∗
         ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 i) ∗
         ptsToUninit (ab 0 + 196#64) 64 ∗
         ptsToUninit (ab 0 + 260#64) 16 ∗
         ptsToUninit (ab 0 + 324#64) 120 ∗
         ptsToU64 (ab 0 + 444#64) .full 32#64 ∗
         ptsToU64 (ab 0 + 452#64) .full bufPtr ∗
         ptsToU64 (ab 0 + 460#64) .full (BitVec.ofNat 64 (2 * i)) ∗
         ptsToUninit (ab 0 + 468#64) 848 ∗
         ptsTo bufPtr .full acc ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) (32 - 2 * i) ∗
         m.Block bufPtr 32 ∗ ptsToUninit sretPtr 0x22 ∗
         ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
         PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         m.Heap pa_i sa_i ∗ R)
        (pnTailPost post) by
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
    have h64_sp : ptsToUninit (ab 0 + 196#64) 64 = (ptsToUninit (ab 0 + 196#64) 32 ∗ ptsToUninit (ab 0 + 228#64) 32) := by
      have h := ptsToUninit_add (addr := ab 0 + 196#64) (m := 32) (n := 32) (by decide)
      rw [BitVec.add_assoc] at h; exact h
    ir_enter
    ir_sep_rw [h64_sp, polySliceOwn_focus m.Block (selfPtr + 8#64) .full polys hi_len]
    unfold PolyOwn SpqrFlatVecOwn
    ir_exists cap_i; ir_exists cPtr_i; dsimp only
    ir_pure_left ⟨h24, hmul, hle_c, h63, h2c, hc_ne, hc_al, hcb⟩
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
    have hmadd : BitVec.ofNat 64 i * 24#64 = BitVec.ofNat 64 (24 * i) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega
    ir_sep_rw [hopen_buf]
    ir_steps
    rw [hmadd]
    ir_steps
    -- Call sym[9] (Poly::compute_at)
    have hidx_eq : BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 idx16))) =
        (GF16.new idx16).value := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [GF16.new, BitVec.truncate_eq_setWidth, hk]
    ir_call (pnCallees_computeAt m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
      hwcapStackNeed hwcapInv cPtr_i .full pi (GF16.new idx16) pa_i sa_i) with evalRes
    swap
    · exact ⟨rfl, rfl, hidx_eq, hcptr_b2, hpi_max, hpa_need, hsa_need⟩
    · ir_pure_left heval
      ir_sep_rw [polyComputeAtOncePost_to_inv pl pi.coefficients.length]
      ir_steps
      ir_branch_bv hbr11; swap
      · exfalso; simp only [bne_eq_false_iff_eq] at hbr11
        have := congrArg BitVec.toNat hbr11; simp at this; omega
      -- B13: store hi byte
      have hbuf_sp2 : ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) (32 - 2 * i) =
          (ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) 1 ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i + 1)) 1 ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * (i + 1))) (32 - 2 * (i + 1))) := by
        rw [show 32 - 2 * i = 1 + (1 + (32 - 2 * (i + 1))) by omega,
            ptsToUninit_add (by omega), ptsToUninit_add (by omega),
            bv_add_ofNat_add, bv_add_ofNat_add, show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
      have h2i_1 : BitVec.ofNat 64 (2 * i) + 1#64 = BitVec.ofNat 64 (2 * i + 1) := by rw [BitVec.ofNat_add]
      ir_enter; ir_sep_rw [hbuf_sp2]; ir_steps
      ir_branch_bv hbr13; swap
      · exfalso; simp only [bne_eq_false_iff_eq] at hbr13
        rw [h2i_1] at hbr13; have := congrArg BitVec.toNat hbr13; simp at this; omega
      -- B9: store lo byte, reload 196 & 228 & 124
      unfold PnRodataSlots
      ir_enter
      simp only [eq_self, ite_true]
      ir_steps
      -- Reclose PolySliceOwn, combine 2 bytes, weaken 196..260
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
      have h2i_2 : BitVec.ofNat 64 (2 * i) + (OfNat.ofNat 2 : BitVec 64) = BitVec.ofNat 64 (2 * (i + 1)) := by
        rw [show (OfNat.ofNat 2 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]; congr 1
      have h2i_2b : BitVec.ofNat 64 (2 * i) + 2#64 = BitVec.ofNat 64 (2 * (i + 1)) := h2i_2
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
        dsimp only; simp only [↓reduceIte]; rw [hdiv2, hopen_buf]
        exact pure_sepConj_intro_left ⟨h24, by rw [hdiv2] at hmul; exact hmul, hle_c, h63, h2c, hc_ne, hc_al, hcb⟩ (by sep_perm)
      have hreclose :
          (PolySliceOwn m.Block (selfPtr + 8#64) .full (polys.take i) ∗
           ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i))) .full (BitVec.ofNat 64 cap_i) ∗
           ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 8#64) .full cPtr_i ∗
           ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 16#64) .full (BitVec.ofNat 64 pi.coefficients.length) ∗
           ptsTo cPtr_i .full (gf16ListLeBytes pi.coefficients) ∗
           (if cap_i = 0 then emp else ptsToUninit (cPtr_i + BitVec.ofNat 64 (pi.coefficients.length * 2))
             ((cap_i - pi.coefficients.length) * 2) ∗ m.Block cPtr_i (cap_i * 2)) ∗
           PolySliceOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * (i + 1))) .full (polys.drop (i + 1))) ⊢
          PolySliceOwn m.Block (selfPtr + 8#64) .full polys := by
        rw [polySliceOwn_focus m.Block (selfPtr + 8#64) .full polys hi_len]
        exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ hpoly_i))
      have h196_un : ptsTo (ab 0 + 196#64) .full
          (leBytes128 q0 ++ leBytes128 0x10001000100010001000100010001#128) ⊢
          |==> ptsToUninit (ab 0 + 196#64) 32 :=
        ptsTo_weaken_uninit _ _ 32 (by simp)
      have h228_un : ptsTo (ab 0 + 228#64) .full (leBytes128 q2 ++ leBytes128 0x1000100010001#128) ⊢
          |==> ptsToUninit (ab 0 + 228#64) 32 :=
        ptsTo_weaken_uninit _ _ 32 (by simp)
      have hstep_val :
          acc ++ (chunkAtLoopVal idx16 i (rem' + 1) { idx := encIdx, s := .polys polys }).2.toList =
          (acc ++ [((polyComputeAtVal pi (GF16.new idx16)).value >>> 8).setWidth 8,
            (polyComputeAtVal pi (GF16.new idx16)).value.setWidth 8]) ++
          (chunkAtLoopVal idx16 (i + 1) rem' { idx := encIdx, s := .polys polys }).2.toList := by
        rw [chunkAtLoopVal_step idx16 hi, pointAtVal_polys encIdx hlen16 hi idx16]; simp [pi, List.append_assoc]
      have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      rw [hi1]
      cases rem' with
      | zero =>
        ir_branch_bv hbr9; swap
        · exfalso; simp only [beq_eq_false_iff_ne] at hbr9; exact hbr9 (by rw [show i + 1 = 16 by omega])
        ir_sep_rw [hreclose, h196_un, h228_un, ← h64_sp]
        have h188_un := ptsToU64_weaken_uninit (ab 0 + 188#64) (BitVec.ofNat 64 i)
        ir_sep_rw [h188_un]
        have h88_re : (ptsToUninit (ab 0 + 188#64) 8 ∗ ptsToUninit (ab 0 + 196#64) 64 ∗
            ptsToUninit (ab 0 + 260#64) 16) = ptsToUninit (ab 0 + 188#64) 88 := by
          rw [show (88 : Nat) = 8 + (64 + 16) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
              BitVec.add_assoc, BitVec.add_assoc]; rfl
        have h444_re : (ptsToUninit (ab 0) 36 ∗ ptsToUninit (ab 0 + 36#64) 288 ∗
            ptsToUninit (ab 0 + 324#64) 120) = ptsToUninit (ab 0) 444 := by
          rw [show (444 : Nat) = 36 + (288 + 120) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
              BitVec.add_assoc]; rfl
        have hro_un : (PnRodataSlots (ab 0) selfPtr ∗ ptsToUninit (ab 0 + 188#64) 88) ⊢
            |==> ptsToUninit (ab 0 + 36#64) 288 := pnRodataSlots_to_uninit (ab 0) selfPtr
        ir_sep_rw [h88_re]
        have hpack_ro : (ptsToU128 (ab 0 + 36#64) .full (word128OfBytesLE cst16_off240Atom.bytes 0) ∗
            ptsToUninit (ab 0 + 52#64) 32 ∗
            ptsToU128 (ab 0 + 84#64) .full (word128OfBytesLE cst16_off230Atom.bytes 0) ∗
            ptsToUninit (ab 0 + 100#64) 8 ∗ ptsToU64 (ab 0 + 108#64) .full 2#64 ∗
            ptsToUninit (ab 0 + 116#64) 8 ∗ ptsToU64 (ab 0 + 124#64) .full (selfPtr + 8#64) ∗
            ptsToU128 (ab 0 + 132#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
            ptsToU128 (ab 0 + 148#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
            ptsToU128 (ab 0 + 164#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
            ptsToUninit (ab 0 + 180#64) 8 ∗
            ptsToU128 (ab 0 + 276#64) .full (word128OfBytesLE cst16_off2a0Atom.bytes 0) ∗
            ptsToU128 (ab 0 + 292#64) .full (word128OfBytesLE cst16_off290Atom.bytes 0) ∗
            ptsToU128 (ab 0 + 308#64) .full (word128OfBytesLE cst16_off280Atom.bytes 0)) =
            PnRodataSlots (ab 0) selfPtr := rfl
        ir_sep_rw [hpack_ro, hro_un, h444_re]
        rw [h2i_2, h2i_2b, show 2 * (i + 1) = 32 by omega]
        refine VDec.IR.IRReaches.conseq ?_ (ir_epilogue_185 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
          hwcapStackNeed hwcapInv ab post selfPtr sretPtr bufPtr encIdx
          (acc ++ [((polyComputeAtVal pi (GF16.new idx16)).value >>> 8).setWidth 8,
            (polyComputeAtVal pi (GF16.new idx16)).value.setWidth 8])
          (pa_i - polyComputeAtPhysCost pi.coefficients.length)
          (sa_i - polyComputeAtSlotsCost pi.coefficients.length)
          (PolySliceOwn m.Block (selfPtr + 8#64) .full polys ∗ ptsToU8 lseAddr dqLse lseFlag ∗
            SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)
          hsret_b (by simp; omega) hbuf_ne ?_)
        · rw [← hpush, show 32 - 32 = 0 from rfl, ptsToUninit_zero]; sep_perm
        · have hfin' := hfin_i (pa_i - polyComputeAtPhysCost pi.coefficients.length)
            (sa_i - polyComputeAtSlotsCost pi.coefficients.length) (by dsimp only [pi] at *; omega) (by dsimp only [pi] at *; omega)
          rw [hstep_val] at hfin'; dsimp [chunkAtLoopVal] at hfin'; rw [List.append_nil] at hfin'
          exact Entails.trans (by sep_perm) hfin'
      | succ rem'' =>
        ir_branch_bv hbr9
        · exfalso; simp only [beq_iff_eq] at hbr9
          have := congrArg BitVec.toNat hbr9; simp at this; omega
        ir_sep_rw [hreclose, h196_un, h228_un, ← h64_sp]
        -- B10 (p1 = 1) -> B11
        ir_enter; ir_steps
        ir_branch_bv hbr10
        · exfalso; simp at hbr10
        simp only [word128OfBytesLE_leBytes128_append_0, word128OfBytesLE_leBytes128_append_16]
        rw [h2i_2]
        refine VDec.IR.IRReaches.conseq ?_ (ih (i + 1)
          (acc ++ [((polyComputeAtVal pi (GF16.new idx16)).value >>> 8).setWidth 8,
            (polyComputeAtVal pi (GF16.new idx16)).value.setWidth 8])
          q0 q2 _ _ _ (pa_i - polyComputeAtPhysCost pi.coefficients.length)
          (sa_i - polyComputeAtSlotsCost pi.coefficients.length)
          (by omega) (by omega) (by simp; omega) (by dsimp only [pi] at *; omega) (by dsimp only [pi] at *; omega)
          (fun pa' sa' hp hs => by rw [← hstep_val]; exact hfin_i pa' sa' hp hs))
        unfold PnRodataSlots; rw [← hpush]; sep_perm

/-! ## 3. Install (`B145 → B184 → B11`) & 16-Slot Conversion Loop (`B35..B144 → B145`) -/

set_option maxHeartbeats 600000 in
private theorem ir_install_184 (selfPtr sretPtr bufPtr : BitVec 64) (encIdx : BitVec 32)
    (pad0 : List (BitVec 8)) (pts : List Point) (i : Nat) (acc : List (BitVec 8))
    (v8 v9 v10 : BitVec 128) (pa sa paEnd saEnd : Nat) (R : SepProp)
    (hab0_b : (ab 0).toNat + 1316 ≤ 2 ^ 64)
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
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 145
      [.i64 (selfPtr + 8#64), .i64 24#64, .v128 v9, .v128 v10, .v128 v8]
      (ptsToUninit (ab 0) 4 ∗
       ptsToU64 (ab 0 + 4#64) .full (BitVec.zeroExtend 64 (encIdx.setWidth 16)) ∗
       ptsToU64 (ab 0 + 12#64) .full sretPtr ∗
       ptsToU64 (ab 0 + 20#64) .full selfPtr ∗
       ptsToUninit (ab 0 + 28#64) 8 ∗
       PnRodataSlots (ab 0) selfPtr ∗
       ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 i) ∗
       OnesSimdSlots (ab 0) ∗
       ptsToUninit (ab 0 + 260#64) 16 ∗
       ptsToUninit (ab 0 + 324#64) 120 ∗
       ptsToU64 (ab 0 + 444#64) .full 32#64 ∗
       ptsToU64 (ab 0 + 452#64) .full bufPtr ∗
       ptsToU64 (ab 0 + 460#64) .full (BitVec.ofNat 64 (2 * i)) ∗
       PolySliceOwn m.Block (ab 0 + 468#64) .full (pointsToPolysVal pts) ∗
       ptsToUninit (ab 0 + 852#64) 16 ∗
       ptsToUninit (ab 0 + 868#64) 384 ∗
       ptsToUninit (ab 0 + 1252#64) 64 ∗
       ptsTo bufPtr .full acc ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) (32 - 2 * i) ∗
       m.Block bufPtr 32 ∗ ptsToUninit sretPtr 0x22 ∗
       ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
       ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
       PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap pa sa ∗ R)
      (pnTailPost post) := by
  let polys := pointsToPolysVal pts
  have hpolys_len : polys.length = 16 := by simp [polys, pointsToPolysVal, hpts_len]
  have hpolys_max : ∀ p ∈ polys, 2 * p.coefficients.length ≤ MAX_MALLOC_REQ := by
    intro p hp; simp only [polys, pointsToPolysVal, List.mem_map] at hp
    rcases hp with ⟨pt, hpt, rfl⟩
    rw [fromCompletePointsVal_length]; have := hn_max pt hpt; dsimp [MAX_MALLOC_REQ]; omega
  ir_enter; ir_enter
  -- Extract 384 header bytes from PolySliceOwn at ab 0 + 468
  ir_sep_rw [polySliceOwn_to_bytes m.Block (ab 0 + 468#64) polys (by omega)]
  ir_exists hdrBs; ir_pure_left hhdr_len
  rw [hpolys_len] at hhdr_len
  -- 1. memcpy(ab 0 + 868, ab 0 + 468, 384)
  ir_call (pnCallees_memcpy m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv .full hdrBs) with _mc1
  · ir_steps
    -- 2. drop16(selfPtr + 8) on PointSliceOwn
    ir_sep_rw [pointSliceOwn_eq_flatVecSliceOwn m.Block (selfPtr + 8#64) pts]
    ir_call (pnCallees_drop16 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      (selfPtr + 8#64) (pts.map fun p => gf16ListLeBytes p.value) pa sa)
    · -- 3. Store 1#64 at selfPtr (overwriting 0#32 + pad0)
      have hself0_un : (ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0) ⊢
          |==> ptsToUninit selfPtr 8 := by
        rw [show (8 : Nat) = 4 + 4 from rfl, ptsToUninit_add (by decide)]
        exact bjoin (ptsTo_weaken_uninit selfPtr _ 4 (by simp)) (ptsTo_weaken_uninit _ _ 4 hpad0)
      ir_sep_rw [hself0_un]
      ir_steps
      -- 4. memcpy(selfPtr + 8, ab 0 + 868, 384)
      ir_call (pnCallees_memcpy m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv .full hdrBs) with _mc2
      · -- Unpack OnesSimdSlots to loadVecN at 196 and 228
        ir_sep_rw [show OnesSimdSlots (ab 0) =
            ((∃ₛ q0 : BitVec 128, ptsToU128 (ab 0 + 196#64) .full q0) ∗
             ptsToU128 (ab 0 + 212#64) .full (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16) ∗
             (∃ₛ q2 : BitVec 128, ptsToU128 (ab 0 + 228#64) .full q2) ∗
             ptsToU128 (ab 0 + 244#64) .full (pack4h 1#16 1#16 1#16 1#16)) from rfl]
        ir_exists q0; ir_exists q2
        have hp196 : (ptsToU128 (ab 0 + 196#64) .full q0 ∗
            ptsToU128 (ab 0 + 212#64) .full (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)) =
            ptsTo (ab 0 + 196#64) .full (leBytes128 q0 ++ leBytes128 0x10001000100010001000100010001#128) := by
          unfold ptsToU128; rw [pack8h_ones, ptsTo_append (by simp), show (leBytes128 q0).length = 16 by simp, BitVec.add_assoc]; rfl
        have hp228 : (ptsToU128 (ab 0 + 228#64) .full q2 ∗
            ptsToU128 (ab 0 + 244#64) .full (pack4h 1#16 1#16 1#16 1#16)) =
            ptsTo (ab 0 + 228#64) .full (leBytes128 q2 ++ leBytes128 0x1000100010001#128) := by
          unfold ptsToU128; rw [pack4h_ones, ptsTo_append (by simp), show (leBytes128 q2).length = 16 by simp, BitVec.add_assoc]; rfl
        ir_sep_rw [hp196, hp228]
        ir_steps
        -- Rebuild PolySliceOwn at selfPtr + 8, weaken ab 0 + 4..28, 196..260, 468..1316
        have hself8_b : (selfPtr + 8#64).toNat + 24 * polys.length ≤ 2 ^ 64 := by
          rw [hpolys_len, BitVec.toNat_add]; simp; omega
        ir_sep_rw [polySliceOwn_of_bytes m.Block (selfPtr + 8#64) polys hdrBs hself8_b (by rw [hpolys_len]; exact hhdr_len)]
        ir_sep_rw [show ptsToU64 selfPtr .full (BitVec.zeroExtend 64 1#32) =
            (ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full (leBytes32 0#32)) from
            ptsToU64_eq_u32_pad0 selfPtr 1#32 (BitVec.zeroExtend 64 1#32)]
        have h4_un := ptsToU64_weaken_uninit (ab 0 + 4#64) (BitVec.zeroExtend 64 (encIdx.setWidth 16))
        have h12_un := ptsToU64_weaken_uninit (ab 0 + 12#64) sretPtr
        have h20_un := ptsToU64_weaken_uninit (ab 0 + 20#64) selfPtr
        have h196_un : ptsTo (ab 0 + 196#64) .full (leBytes128 q0 ++ leBytes128 0x10001000100010001000100010001#128) ⊢
            |==> ptsToUninit (ab 0 + 196#64) 32 := ptsTo_weaken_uninit _ _ 32 (by simp)
        have h228_un : ptsTo (ab 0 + 228#64) .full (leBytes128 q2 ++ leBytes128 0x1000100010001#128) ⊢
            |==> ptsToUninit (ab 0 + 228#64) 32 := ptsTo_weaken_uninit _ _ 32 (by simp)
        have h468_un : ptsTo (ab 0 + 468#64) .full hdrBs ⊢ |==> ptsToUninit (ab 0 + 468#64) 384 :=
          ptsTo_weaken_uninit _ _ 384 hhdr_len
        have h868_un : ptsTo (ab 0 + 868#64) .full hdrBs ⊢ |==> ptsToUninit (ab 0 + 868#64) 384 :=
          ptsTo_weaken_uninit _ _ 384 hhdr_len
        ir_sep_rw [h4_un, h12_un, h20_un, h196_un, h228_un, h468_un, h868_un]
        have h36_re : (ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 8 ∗ ptsToUninit (ab 0 + 12#64) 8 ∗
            ptsToUninit (ab 0 + 20#64) 8 ∗ ptsToUninit (ab 0 + 28#64) 8) = ptsToUninit (ab 0) 36 := by
          rw [show (36 : Nat) = 4 + (8 + (8 + (8 + 8))) from rfl,
              ptsToUninit_add (addr := ab 0) (m := 4) (n := 8 + (8 + (8 + 8))) (by decide),
              ptsToUninit_add (addr := ab 0 + 4#64) (m := 8) (n := 8 + (8 + 8)) (by decide),
              ptsToUninit_add (addr := ab 0 + 4#64 + 8#64) (m := 8) (n := 8 + 8) (by decide),
              ptsToUninit_add (addr := ab 0 + 4#64 + 8#64 + 8#64) (m := 8) (n := 8) (by decide)]
          simp only [BitVec.add_assoc]; rfl
        have h64_re : (ptsToUninit (ab 0 + 196#64) 32 ∗ ptsToUninit (ab 0 + 228#64) 32) =
            ptsToUninit (ab 0 + 196#64) 64 := by
          have h := ptsToUninit_add (addr := ab 0 + 196#64) (m := 32) (n := 32) (by decide)
          rw [BitVec.add_assoc] at h; exact h.symm
        have h848_re : (ptsToUninit (ab 0 + 468#64) 384 ∗ ptsToUninit (ab 0 + 852#64) 16 ∗
            ptsToUninit (ab 0 + 868#64) 384 ∗ ptsToUninit (ab 0 + 1252#64) 64) =
            ptsToUninit (ab 0 + 468#64) 848 := by
          have h1 := ptsToUninit_add (addr := ab 0 + 468#64) (m := 384) (n := 464) (by decide)
          have h2 := ptsToUninit_add (addr := ab 0 + 852#64) (m := 16) (n := 448) (by decide)
          have h3 := ptsToUninit_add (addr := ab 0 + 868#64) (m := 384) (n := 64) (by decide)
          rw [show ab 0 + 468#64 + BitVec.ofNat 64 384 = ab 0 + 852#64 by rw [BitVec.add_assoc]; rfl] at h1
          rw [show ab 0 + 852#64 + BitVec.ofNat 64 16 = ab 0 + 868#64 by rw [BitVec.add_assoc]; rfl] at h2
          rw [show ab 0 + 868#64 + BitVec.ofNat 64 384 = ab 0 + 1252#64 by rw [BitVec.add_assoc]; rfl] at h3
          rw [show (848 : Nat) = 384 + 464 from rfl, h1, show (464 : Nat) = 16 + 448 from rfl, h2,
              show (448 : Nat) = 384 + 64 from rfl, h3]
        ir_sep_rw [h36_re, h64_re, h848_re]
        simp only [word128OfBytesLE_leBytes128_append_0, word128OfBytesLE_leBytes128_append_16]
        refine VDec.IR.IRReaches.conseq (by sep_perm)
          (ir_post_conv_b11 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post
            selfPtr sretPtr bufPtr encIdx polys i acc q0 q2 _ _ _ pa sa paEnd saEnd
            (ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full (leBytes32 0#32) ∗ R)
            hpolys_len hpolys_max hi hacc hsret_b hbuf_ne hpa_ge hsa_ge
            (fun pa' sa' hp hs => Entails.trans (by sep_perm) (hfin pa' sa' hp hs)))
      · exact ⟨by simp [hhdr_len], by rw [BitVec.toNat_add]; simp; omega, by rw [BitVec.toNat_add]; simp; omega⟩
    · exact ⟨rfl, by rw [BitVec.toNat_add]; simp; omega, by simp [hpts_len]⟩
  · exact ⟨by simp [hhdr_len], by rw [BitVec.toNat_add]; simp; omega, by rw [BitVec.toNat_add]; simp; omega⟩

set_option maxHeartbeats 600000 in
private theorem ir_conv_loop_35 (selfPtr : BitVec 64) (pts : List Point)
    (v8 v9 v10 : BitVec 128) (pa sa paEnd saEnd : Nat) (R : SepProp)
    (halign_stor : (pl.atomAddr storageAtom.id).toNat % 8 = 0)
    (hpts_len : pts.length = 16) (hn_max : ∀ pt ∈ pts, pt.value.length ≤ 65536)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hpa_ge : paEnd + interpListPhys pts ≤ pa) (hsa_ge : saEnd + interpListSlots pts ≤ sa)
    (hk145 : ∀ (v8f v9f v10f : BitVec 128) (pa' sa' : Nat),
      SimdRegsOk v8f v9f v10f → paEnd ≤ pa' → saEnd ≤ sa' →
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 145
        [.i64 (selfPtr + 8#64), .i64 24#64, .v128 v9f, .v128 v10f, .v128 v8f]
        (ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 28#64) 8 ∗
         PnRodataSlots (ab 0) selfPtr ∗ OnesSimdSlots (ab 0) ∗
         ptsToUninit (ab 0 + 268#64) 8 ∗ ptsToUninit (ab 0 + 324#64) 112 ∗
         PolySliceOwn m.Block (ab 0 + 468#64) .full (pointsToPolysVal pts) ∗
         ptsToUninit (ab 0 + 852#64) 16 ∗ ptsToUninit (ab 0 + 868#64) 24 ∗
         ptsToUninit (ab 0 + 1252#64) 64 ∗
         PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
         RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
         RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗
         RODataAtomLoaded reduceBytesAtom pl ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         m.Heap pa' sa' ∗ R)
        (pnTailPost post)) :
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 35
      [.i64 0#64, .i64 24#64, .i64 (selfPtr + 8#64), .i64 0x7ffffffffffffffe#64,
       .v128 0x80008000800080008000800080008#128, .v128 v9, .v128 v10, .v128 v8]
      (ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 28#64) 8 ∗
       PnRodataSlots (ab 0) selfPtr ∗ OnesSimdSlots (ab 0) ∗
       ptsToUninit (ab 0 + 268#64) 8 ∗ ptsToUninit (ab 0 + 324#64) 112 ∗
       DummyPoly1SliceOwn m.Block (ab 0 + 468#64) 16 ∗
       ptsToUninit (ab 0 + 852#64) 16 ∗ ptsToUninit (ab 0 + 868#64) 24 ∗
       ptsToUninit (ab 0 + 1252#64) 64 ∗
       PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
       RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
       RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗
       RODataAtomLoaded reduceBytesAtom pl ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap pa sa ∗ R)
      (pnTailPost post) := by
  suffices hloop : ∀ (rem j : Nat) (v8c v9c v10c : BitVec 128) (pa_j sa_j : Nat),
      j + rem = 16 → 1 ≤ rem → SimdRegsOk v8c v9c v10c →
      paEnd + interpListPhys (pts.drop j) ≤ pa_j →
      saEnd + interpListSlots (pts.drop j) ≤ sa_j →
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 35
        [.i64 (BitVec.ofNat 64 j), .i64 24#64, .i64 (selfPtr + 8#64), .i64 0x7ffffffffffffffe#64,
         .v128 0x80008000800080008000800080008#128, .v128 v9c, .v128 v10c, .v128 v8c]
        (ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 28#64) 8 ∗
         PnRodataSlots (ab 0) selfPtr ∗ OnesSimdSlots (ab 0) ∗
         ptsToUninit (ab 0 + 268#64) 8 ∗ ptsToUninit (ab 0 + 324#64) 112 ∗
         PolySliceOwn m.Block (ab 0 + 468#64) .full ((pointsToPolysVal pts).take j) ∗
         DummyPoly1SliceOwn m.Block (ab 0 + 468#64 + BitVec.ofNat 64 (24 * j)) rem ∗
         ptsToUninit (ab 0 + 852#64) 16 ∗ ptsToUninit (ab 0 + 868#64) 24 ∗
         ptsToUninit (ab 0 + 1252#64) 64 ∗
         PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
         RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
         RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗
         RODataAtomLoaded reduceBytesAtom pl ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         m.Heap pa_j sa_j ∗ R)
        (pnTailPost post) by
    have h0 := hloop 16 0 v8 v9 v10 pa sa rfl (by omega) hsimd (by simpa using hpa_ge) (by simpa using hsa_ge)
    simp only [Nat.mul_zero, BitVec.add_zero, List.take_zero, PolySliceOwn, emp_sepConj] at h0
    exact VDec.IR.IRReaches.conseq (by sep_perm) h0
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
    -- Split PnRodataSlots (52: 32 = 8 + 8 + 16), 324: 112 (with 420 inside), 1252: 64 = 24 + 8 + 8 + 24
    have h52_sp : ptsToUninit (ab 0 + 52#64) 32 =
        (ptsToUninit (ab 0 + 52#64) 8 ∗ ptsToUninit (ab 0 + 60#64) 8 ∗ ptsToUninit (ab 0 + 68#64) 16) := by
      rw [show (32 : Nat) = 8 + (8 + 16) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
          BitVec.add_assoc, BitVec.add_assoc]; rfl
    have h1252_sp : ptsToUninit (ab 0 + 1252#64) 64 =
        (ptsToUninit (ab 0 + 1252#64) 8 ∗ ptsToUninit (ab 0 + 1260#64) 16 ∗
         ptsToUninit (ab 0 + 1276#64) 8 ∗ ptsToUninit (ab 0 + 1284#64) 8 ∗ ptsToUninit (ab 0 + 1292#64) 24) := by
      have h1 := ptsToUninit_add (addr := ab 0 + 1252#64) (m := 8) (n := 56) (by decide)
      have h2 := ptsToUninit_add (addr := ab 0 + 1260#64) (m := 16) (n := 40) (by decide)
      have h3 := ptsToUninit_add (addr := ab 0 + 1276#64) (m := 8) (n := 32) (by decide)
      have h4 := ptsToUninit_add (addr := ab 0 + 1284#64) (m := 8) (n := 24) (by decide)
      rw [BitVec.add_assoc] at h1 h2 h3 h4
      exact h1.trans (congrArg _ (h2.trans (congrArg _ (h3.trans (congrArg _ h4)))))
    have h1252_24 : (ptsToUninit (ab 0 + 1252#64) 8 ∗ ptsToUninit (ab 0 + 1260#64) 16) =
        ptsToUninit (ab 0 + 1252#64) 24 := by
      have h := ptsToUninit_add (addr := ab 0 + 1252#64) (m := 8) (n := 16) (by decide)
      rw [BitVec.add_assoc] at h; exact h.symm
    have h324_420 : ptsToUninit (ab 0 + 324#64) 112 =
        (ptsToUninit (ab 0 + 324#64) 96 ∗ ptsToUninit (ab 0 + 420#64) 8 ∗ ptsToUninit (ab 0 + 428#64) 8) := by
      have h1 := ptsToUninit_add (addr := ab 0 + 324#64) (m := 96) (n := 16) (by decide)
      have h2 := ptsToUninit_add (addr := ab 0 + 420#64) (m := 8) (n := 8) (by decide)
      rw [BitVec.add_assoc] at h1 h2; exact h1.trans (congrArg _ h2)
    -- Focus PointOwn j
    ir_sep_rw [pointSliceOwn_focus m.Block (selfPtr + 8#64) .full pts hj_len]
    unfold PointOwn SpqrFlatVecOwn
    ir_exists yCap; ir_exists yPtr; dsimp only
    ir_pure_left ⟨hy24, hymul, hyle, hy63, hy2c, hy_ne, hy_al, hyb⟩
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
    -- Step DummyPoly1SliceOwn
    have hdum_step : DummyPoly1SliceOwn m.Block (ab 0 + 468#64 + BitVec.ofNat 64 (24 * j)) (rem' + 1) =
        (DummyPoly1Own m.Block (ab 0 + 468#64 + BitVec.ofNat 64 (24 * j)) ∗
         DummyPoly1SliceOwn m.Block (ab 0 + 468#64 + BitVec.ofNat 64 (24 * (j + 1))) rem') := by
      simp only [DummyPoly1SliceOwn, BitVec.add_assoc, show BitVec.ofNat 64 (24 * j) + 24#64 = BitVec.ofNat 64 (24 * (j + 1)) by
        rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add, show 24 * j + 24 = 24 * (j + 1) by omega]]
    have hpoly_step :
        (PolySliceOwn m.Block (ab 0 + 468#64) .full ((pointsToPolysVal pts).take j) ∗
         PolyOwn m.Block (ab 0 + 468#64 + BitVec.ofNat 64 (24 * j)) .full (fromCompletePointsVal ys)) =
        PolySliceOwn m.Block (ab 0 + 468#64) .full ((pointsToPolysVal pts).take (j + 1)) := by
      have hlen_p : (pointsToPolysVal pts).length = 16 := by simp [pointsToPolysVal, hpts_len]
      rw [List.take_succ_eq_append_getElem (by omega), polySliceOwn_append, List.length_take_of_le (by omega)]
      simp [PolySliceOwn, pointsToPolysVal, ys, pt_j, sepConj_emp]
    -- Chain B35 → B52 → (B98 | B104 | B80 → B104) → B139 → B35 / B145
    let pa1 := pa_j - if ys.length = 0 then 0 else mallocPhysCost (4 * ys.length)
    let sa1 := sa_j - if ys.length = 0 then 0 else mallocSlotsCost (4 * ys.length)
    have hmk_cont : ∀ (paNext saNext : Nat),
        paEnd + interpListPhys (pts.drop (j + 1)) ≤ paNext →
        saEnd + interpListSlots (pts.drop (j + 1)) ≤ saNext →
        SlotWritebackCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
          ab post j selfPtr ys paNext saNext
          (ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 ys.length) ∗
           ptsToU128 (ab 0 + 36#64) .full (word128OfBytesLE cst16_off240Atom.bytes 0) ∗
           ptsToUninit (ab 0 + 52#64) 8 ∗
           ptsToU128 (ab 0 + 84#64) .full (word128OfBytesLE cst16_off230Atom.bytes 0) ∗
           ptsToUninit (ab 0 + 100#64) 8 ∗ ptsToU64 (ab 0 + 108#64) .full 2#64 ∗
           ptsToUninit (ab 0 + 116#64) 8 ∗
           ptsToU128 (ab 0 + 132#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
           ptsToU128 (ab 0 + 148#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
           ptsToU128 (ab 0 + 164#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
           ptsToU128 (ab 0 + 276#64) .full (word128OfBytesLE cst16_off2a0Atom.bytes 0) ∗
           ptsToU128 (ab 0 + 292#64) .full (word128OfBytesLE cst16_off290Atom.bytes 0) ∗
           ptsToU128 (ab 0 + 308#64) .full (word128OfBytesLE cst16_off280Atom.bytes 0) ∗
           OnesSimdSlots (ab 0) ∗
           ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 28#64) 8 ∗
           ptsToUninit (ab 0 + 268#64) 8 ∗ ptsToUninit (ab 0 + 324#64) 112 ∗
           ptsToUninit (ab 0 + 868#64) 24 ∗ ptsToUninit (ab 0 + 1252#64) 64 ∗
           PolySliceOwn m.Block (ab 0 + 468#64) .full ((pointsToPolysVal pts).take j) ∗
           DummyPoly1SliceOwn m.Block (ab 0 + 468#64 + BitVec.ofNat 64 (24 * (j + 1))) rem' ∗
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
          (ptsToUninit (ab 0 + 52#64) 8 ∗ ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
           ptsToU64 (ab 0 + 68#64) .full (BitVec.ofNat 64 (j + 1)) ∗
           ptsToU64 (ab 0 + 76#64) .full (BitVec.ofNat 64 ys.length) ∗
           ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 ys.length)) ⊢
          |==> (ptsToUninit (ab 0 + 52#64) 32 ∗ ptsToUninit (ab 0 + 180#64) 8) := by
        rw [h52_sp, show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide),
            show ab 0 + 68#64 + BitVec.ofNat 64 8 = ab 0 + 76#64 by rw [BitVec.add_assoc]; rfl]
        refine Entails.trans (bjoin (bupd_intro _) (bjoin (ptsToU64_weaken_uninit _ _)
          (bjoin (ptsToU64_weaken_uninit _ _) (bjoin (ptsToU64_weaken_uninit _ _) (ptsToU64_weaken_uninit _ _)))))
          (bupd_mono (by sep_perm))
      cases rem' with
      | zero =>
        simp only [show ¬ (j + 1 < 16) by omega, ↓reduceIte]
        ir_sep_rw [hreclose_pts, hweaken_back]
        have htake16 : (pointsToPolysVal pts).take (j + 1) = pointsToPolysVal pts := by
          rw [show j + 1 = 16 by omega, List.take_of_length_le (by simp [pointsToPolysVal, hpts_len])]
        have hstep16 : (PolySliceOwn m.Block (ab 0 + 468#64) .full ((pointsToPolysVal pts).take j) ∗
            PolyOwn m.Block ((ab 0 + 468#64) + BitVec.ofNat 64 (24 * j)) .full (fromCompletePointsVal ys)) =
            PolySliceOwn m.Block (ab 0 + 468#64) .full (pointsToPolysVal pts) := by
          rw [hpoly_step, htake16]
        refine VDec.IR.IRReaches.conseq ?_ (hk145 v8n v9n v10n paNext saNext hsn (by omega) (by omega))
        unfold PnRodataSlots; dsimp only [DummyPoly1SliceOwn]; rw [← hstep16]; sep_perm
      | succ rem'' =>
        simp only [show j + 1 < 16 by omega, ↓reduceIte]
        ir_sep_rw [hreclose_pts, hweaken_back]
        refine VDec.IR.IRReaches.conseq ?_ (ih (j + 1) v8n v9n v10n paNext saNext (by omega) (by omega) hsn hpaN hsaN)
        unfold PnRodataSlots; rw [← hpoly_step]; sep_perm
    ir_sep_rw [hopen_y, hdum_step]
    unfold PnRodataSlots; ir_sep_rw [h52_sp]
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (ir_enum_35 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post
        selfPtr yPtr j ys v8c v9c v10c pa_j sa_j _ hj hn65536 (by dsimp only [ys, pt_j] at *; omega)
        (by dsimp only [ys, pt_j] at *; omega) hsc fun ptPtr v8_1 v9_1 v10_1 hs1 _ _ => ?_)
    have hpa1_ge : basisMaxPhysCost ys.length ≤ pa1 := by
      dsimp only [pa1, ys, pt_j] at *; split_ifs at * <;> omega
    have hsa1_ge : basisMaxSlotsCost ys.length ≤ sa1 := by
      dsimp only [sa1, ys, pt_j] at *; split_ifs at * <;> omega
    have hsum_step : 1 ≤ ys.length →
        PolyNextChunkVDecTables.BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
          ab post j ys ptPtr pa1 sa1
          (ptsToU64 (ab 0 + 68#64) .full (BitVec.ofNat 64 (j + 1)) ∗
           ptsToU64 (ab 0 + 76#64) .full (BitVec.ofNat 64 ys.length) ∗
           ptsToU64 (ab 0 + 124#64) .full (selfPtr + 8#64) ∗
           ptsToU128 (ab 0 + 132#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
           ptsToU128 (ab 0 + 148#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
           ptsToU128 (ab 0 + 164#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
           ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 28#64) 8 ∗ ptsToUninit (ab 0 + 116#64) 8 ∗
           ptsToUninit (ab 0 + 268#64) 8 ∗ ptsToUninit (ab 0 + 324#64) 112 ∗
           ptsToUninit (ab 0 + 852#64) 16 ∗ ptsToUninit (ab 0 + 1252#64) 8 ∗ ptsToUninit (ab 0 + 1284#64) 8 ∗
           DummyPoly1Own m.Block (ab 0 + 468#64 + BitVec.ofNat 64 (24 * j)) ∗
           ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
           OptPtVecBlock m.Block ptPtr ys.length ∗
           RODataAtomLoaded reduceBytesAtom pl ∗
           ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
           (ptsToU128 (ab 0 + 36#64) .full (word128OfBytesLE cst16_off240Atom.bytes 0) ∗
            ptsToUninit (ab 0 + 52#64) 8 ∗
            ptsToU128 (ab 0 + 84#64) .full (word128OfBytesLE cst16_off230Atom.bytes 0) ∗
            ptsToUninit (ab 0 + 100#64) 8 ∗ ptsToU64 (ab 0 + 108#64) .full 2#64 ∗
            ptsToU128 (ab 0 + 276#64) .full (word128OfBytesLE cst16_off2a0Atom.bytes 0) ∗
            ptsToU128 (ab 0 + 292#64) .full (word128OfBytesLE cst16_off290Atom.bytes 0) ∗
            ptsToU128 (ab 0 + 308#64) .full (word128OfBytesLE cst16_off280Atom.bytes 0) ∗
            OnesSimdSlots (ab 0) ∗
            ptsToUninit (ab 0 + 1260#64) 16 ∗ ptsToUninit (ab 0 + 1276#64) 8 ∗ ptsToUninit (ab 0 + 1292#64) 24 ∗
            PolySliceOwn m.Block (ab 0 + 468#64) .full ((pointsToPolysVal pts).take j) ∗
            DummyPoly1SliceOwn m.Block (ab 0 + 468#64 + BitVec.ofNat 64 (24 * (j + 1))) rem' ∗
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
      refine ir_lagrange_sum_104 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
        ab post j selfPtr ptPtr ys pa1 sa1 _ halign_stor hj hn1 hn65536
        (by dsimp only [pa1, ys, pt_j] at *; split_ifs at * <;> omega)
        (by dsimp only [sa1, ys, pt_j] at *; split_ifs at * <;> omega) ?_
      intro v8n v9n v10n hsn
      have hc := hmk_cont
        (pa1 - basisMaxPhysCost ys.length - lagrangeSumPhysCost ys.length)
        (sa1 - basisMaxSlotsCost ys.length - lagrangeSumSlotsCost ys.length)
        (by dsimp only [pa1, ys, pt_j] at *; split_ifs at * <;> omega)
        (by dsimp only [sa1, ys, pt_j] at *; split_ifs at * <;> omega) v8n v9n v10n hsn
      split_ifs at hc ⊢ <;> exact VDec.IR.IRReaches.conseq (by rw [h1252_sp]; sep_perm) hc
    ir_sep_rw [h1252_sp]
    by_cases hn0 : ys.length = 0
    · have hys0 : ys = [] := List.eq_nil_of_length_eq_zero hn0
      ir_enter; ir_steps
      ir_branch_bv hbr52; swap
      · exfalso; simp [hn0] at hbr52
      ir_enter
      ir_branch_bv hbr62; swap
      · exfalso; simp [hn0] at hbr62
      ir_enter
      refine VDec.IR.IRReaches.conseq (by dsimp only [pa1, sa1]; rw [hys0]; simp only [ptListLeBytes, PolyEncoder.enumeratePts, OptPtVecBlock, ptsTo_nil, List.flatMap_nil, List.length_nil, ↓reduceIte, Nat.sub_zero, emp_sepConj]; sep_perm)
        (ir_empty_sum_98 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post
          j selfPtr 8#64 ptPtr v8_1 v9_1 v10_1 pa1 sa1 _ hj hs1 ?_)
      intro v8n v9n v10n hsn
      have hc := hmk_cont pa1 sa1 (by dsimp only [pa1, ys, pt_j] at *; simp [hn0] at *; omega)
        (by dsimp only [sa1, ys, pt_j] at *; simp [hn0] at *; omega) v8n v9n v10n hsn
      rw [hys0] at hc
      split_ifs at hc ⊢ <;> exact VDec.IR.IRReaches.conseq (by rw [h1252_sp]; simp only [gf16ListLeBytes, List.flatMap_nil, ptsTo_nil, emp_sepConj]; sep_perm) hc
    · refine VDec.IR.IRReaches.conseq (by sep_perm)
        (ir_tables_dispatch_52 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post
          j ys ptPtr v8_1 v9_1 v10_1 pa1 sa1 _ hn65536 hpa1_ge hsa1_ge hs1
          (fun h0 => absurd h0 hn0)
          (fun bP sP v8b v9b v10b hsb h1 h2 h3 h4 h5 h6 =>
            VDec.IR.IRReaches.conseq (by sep_perm)
              (hsum_step (by omega) bP sP v8b v9b v10b hsb h1 h2 h3 h4 h5 h6))
          (fun hn2 hne3 hne5 hne30 hne34 hne36 => by
            ir_sep_rw [h324_420, h1252_24]
            refine VDec.IR.IRReaches.conseq (by sep_perm)
              (ir_basis_gen_80 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post
                j ys ptPtr v8_1 v9_1 v10_1 pa1 sa1 _ hn2 hn65536 hne3 hne5 hne30 hne34 hne36
                hpa1_ge hsa1_ge hs1 fun bP sP v8b v9b v10b hsb h1 h2 h3 h4 h5 h6 => ?_)
            ir_sep_rw [h324_420.symm, h1252_24.symm]
            exact VDec.IR.IRReaches.conseq (by sep_perm)
              (hsum_step (by omega) bP sP v8b v9b v10b hsb h1 h2 h3 h4 h5 h6)))

/-! ## 4. Dummy-Poly Staging Init (`B18..B34 → B35`), `.points` Scan (`B10..B17`), & Entry (`B0..B1, B8`) -/

private theorem trunc64_fmov (a u : BitVec 64) :
    (BitVec.zeroExtend 128 a &&& 0xffffffffffffffff#128 |||
      BitVec.zeroExtend 128 u <<< 64).truncate 64 = a := by
  have hm : ∀ j : Fin 64, (0xffffffffffffffff#128 : BitVec 128).getLsbD j.val = true := by decide
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, show k < 128 by omega,
    Bool.not_true, Bool.false_and, Bool.or_false, hm ⟨k, hk⟩, Bool.and_true]

private theorem dummyPoly1Own_of_raw (block : BitVec 64 → Nat → SepProp) (slotPtr bufPtr : BitVec 64)
    (hs_bnd : slotPtr.toNat + 24 ≤ 2 ^ 64)
    (hne : bufPtr ≠ 0#64) (hal : bufPtr.toNat % 2 = 0) (hbnd : bufPtr.toNat + 2 ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full 1#64 ∗ ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
     ptsToU64 (slotPtr + 16#64) .full 0#64 ∗ ptsToUninit bufPtr 2 ∗ block bufPtr 2) ⊢
      DummyPoly1Own block slotPtr := by
  unfold DummyPoly1Own
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨hs_bnd, hne, hal, hbnd⟩ Entails.rfl

local macro "alloc_dummy " p:ident hne:ident hal:ident hbnd:ident "(" pa:term ")" "(" sa:term ")" : tactic =>
  `(tactic| (
    ir_enter; ir_steps
    ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
    ir_steps
    ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv $pa $sa) with $p
    swap
    · exact ⟨by decide, by decide, by decide, by decide,
        by change mallocPhysCost 2 ≤ _; omega, by change mallocSlotsCost 2 ≤ _; omega⟩
    simp only [show (BitVec.zeroExtend 64 2#32).toNat = 2 from rfl]
    ir_pure_left ⟨$hne, $hal, $hbnd⟩
    ir_steps
    ir_branch_bv hbr
    · exfalso; simp only [beq_iff_eq] at hbr; exact $hne hbr
  ))

set_option maxHeartbeats 600000 in
private theorem ir_init_dummies_18 (selfPtr sretPtr : BitVec 64) (idx16 : BitVec 16)
    (v8 v9 v10 : BitVec 128) (pa sa : Nat) (R : SepProp)
    (hab0_b : (ab 0).toNat + 1316 ≤ 2 ^ 64)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hpa : 16 * mallocPhysCost 2 ≤ pa) (hsa : 16 * mallocSlotsCost 2 ≤ sa)
    (hk35 : ∀ (v8' v9' v10' : BitVec 128), SimdRegsOk v8' v9' v10' →
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 35
        [.i64 0#64, .i64 24#64, .i64 (selfPtr + 8#64), .i64 0x7ffffffffffffffe#64,
         .v128 0x80008000800080008000800080008#128, .v128 v9', .v128 v10', .v128 v8']
        (ptsToU64 (ab 0 + 4#64) .full (BitVec.zeroExtend 64 idx16) ∗
         ptsToU64 (ab 0 + 12#64) .full sretPtr ∗
         ptsToU64 (ab 0 + 20#64) .full selfPtr ∗
         ptsToU128 (ab 0 + 84#64) .full (word128OfBytesLE cst16_off230Atom.bytes 0) ∗
         ptsToU64 (ab 0 + 124#64) .full (selfPtr + 8#64) ∗
         ptsToUninit (ab 0 + 324#64) 112 ∗
         DummyPoly1SliceOwn m.Block (ab 0 + 468#64) 16 ∗
         m.Heap (pa - 16 * mallocPhysCost 2) (sa - 16 * mallocSlotsCost 2) ∗ R)
        (pnTailPost post)) :
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 18
      [.i64 (BitVec.zeroExtend 64 idx16), .i64 sretPtr, .i64 selfPtr, .v128 v9, .v128 v10, .v128 v8]
      (ptsToUninit (ab 0 + 4#64) 24 ∗
       ptsToU128 (ab 0 + 84#64) .full (word128OfBytesLE cst16_off230Atom.bytes 0) ∗
       ptsToU64 (ab 0 + 124#64) .full (selfPtr + 8#64) ∗
       ptsToUninit (ab 0 + 324#64) 112 ∗
       ptsToUninit (ab 0 + 468#64) 384 ∗
       m.Heap pa sa ∗ R)
      (pnTailPost post) := by
  let cP := mallocPhysCost 2; let cS := mallocSlotsCost 2
  have h4_sp : ptsToUninit (ab 0 + 4#64) 24 =
      (ptsToUninit (ab 0 + 4#64) 8 ∗ ptsToUninit (ab 0 + 12#64) 8 ∗ ptsToUninit (ab 0 + 20#64) 8) := by
    rw [show (24 : Nat) = 8 + (8 + 8) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        BitVec.add_assoc, BitVec.add_assoc]; rfl
  have h324_sp : ptsToUninit (ab 0 + 324#64) 112 =
      (ptsToUninit (ab 0 + 324#64) 32 ∗ ptsToUninit (ab 0 + 356#64) 8 ∗ ptsToUninit (ab 0 + 364#64) 8 ∗
       ptsToUninit (ab 0 + 372#64) 8 ∗ ptsToUninit (ab 0 + 380#64) 8 ∗ ptsToUninit (ab 0 + 388#64) 8 ∗
       ptsToUninit (ab 0 + 396#64) 8 ∗ ptsToUninit (ab 0 + 404#64) 8 ∗ ptsToUninit (ab 0 + 412#64) 8 ∗
       ptsToUninit (ab 0 + 420#64) 8 ∗ ptsToUninit (ab 0 + 428#64) 8) := by
    rw [show (112 : Nat) = 32 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 8))))))))) from rfl]
    repeat (rw [ptsToUninit_add (by decide)])
    simp only [BitVec.add_assoc]; rfl
  ir_sep_rw [h4_sp, h324_sp]
  alloc_dummy d0 hne0 hal0 hbnd0 (pa) (sa)
  alloc_dummy d1 hne1 hal1 hbnd1 (pa - cP) (sa - cS)
  alloc_dummy d2 hne2 hal2 hbnd2 (pa - cP - cP) (sa - cS - cS)
  alloc_dummy d3 hne3 hal3 hbnd3 (pa - cP - cP - cP) (sa - cS - cS - cS)
  alloc_dummy d4 hne4 hal4 hbnd4 (pa - cP - cP - cP - cP) (sa - cS - cS - cS - cS)
  alloc_dummy d5 hne5 hal5 hbnd5 (pa - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS)
  alloc_dummy d6 hne6 hal6 hbnd6 (pa - cP - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS - cS)
  alloc_dummy d7 hne7 hal7 hbnd7 (pa - cP - cP - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS - cS - cS)
  alloc_dummy d8 hne8 hal8 hbnd8 (pa - cP - cP - cP - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS - cS - cS - cS)
  alloc_dummy d9 hne9 hal9 hbnd9 (pa - cP - cP - cP - cP - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS - cS - cS - cS - cS)
  alloc_dummy d10 hne10 hal10 hbnd10 (pa - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS)
  alloc_dummy d11 hne11 hal11 hbnd11 (pa - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS)
  alloc_dummy d12 hne12 hal12 hbnd12 (pa - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS)
  alloc_dummy d13 hne13 hal13 hbnd13 (pa - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS)
  alloc_dummy d14 hne14 hal14 hbnd14 (pa - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS)
  alloc_dummy d15 hne15 hal15 hbnd15 (pa - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP) (sa - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS)
  -- B34: split ab 0 + 468 (384 B) into exact store chunks matching B34's 32 stores
  have h468_sp : ptsToUninit (ab 0 + 468#64) 384 =
      (ptsToUninit (ab 0 + 468#64) 8 ∗ ptsToUninit (ab 0 + 476#64) 8 ∗ ptsToUninit (ab 0 + 484#64) 16 ∗
       ptsToUninit (ab 0 + 500#64) 8 ∗ ptsToUninit (ab 0 + 508#64) 16 ∗ ptsToUninit (ab 0 + 524#64) 8 ∗
       ptsToUninit (ab 0 + 532#64) 16 ∗ ptsToUninit (ab 0 + 548#64) 8 ∗ ptsToUninit (ab 0 + 556#64) 16 ∗
       ptsToUninit (ab 0 + 572#64) 8 ∗ ptsToUninit (ab 0 + 580#64) 16 ∗ ptsToUninit (ab 0 + 596#64) 8 ∗
       ptsToUninit (ab 0 + 604#64) 16 ∗ ptsToUninit (ab 0 + 620#64) 8 ∗ ptsToUninit (ab 0 + 628#64) 16 ∗
       ptsToUninit (ab 0 + 644#64) 8 ∗ ptsToUninit (ab 0 + 652#64) 16 ∗ ptsToUninit (ab 0 + 668#64) 8 ∗
       ptsToUninit (ab 0 + 676#64) 16 ∗ ptsToUninit (ab 0 + 692#64) 8 ∗ ptsToUninit (ab 0 + 700#64) 16 ∗
       ptsToUninit (ab 0 + 716#64) 8 ∗ ptsToUninit (ab 0 + 724#64) 16 ∗ ptsToUninit (ab 0 + 740#64) 8 ∗
       ptsToUninit (ab 0 + 748#64) 8 ∗ ptsToUninit (ab 0 + 756#64) 8 ∗ ptsToUninit (ab 0 + 764#64) 8 ∗
       ptsToUninit (ab 0 + 772#64) 16 ∗ ptsToUninit (ab 0 + 788#64) 8 ∗ ptsToUninit (ab 0 + 796#64) 8 ∗
       ptsToUninit (ab 0 + 804#64) 8 ∗ ptsToUninit (ab 0 + 812#64) 8 ∗ ptsToUninit (ab 0 + 820#64) 16 ∗
       ptsToUninit (ab 0 + 836#64) 8 ∗ ptsToUninit (ab 0 + 844#64) 8) := by
    rw [show (384 : Nat) = 8 + (8 + (16 + (8 + (16 + (8 + (16 + (8 + (16 + (8 + (16 + (8 + (16 + (8 + (16 +
        (8 + (16 + (8 + (16 + (8 + (16 + (8 + (16 + (8 + (8 + (8 + (8 + (16 + (8 + (8 + (8 + (8 + (16 + (8 + 8))))))))))))))))))))))))))))))))) from rfl]
    repeat (rw [ptsToUninit_add (by decide)])
    simp only [BitVec.add_assoc]; rfl
  ir_enter
  ir_sep_rw [h468_sp]
  ir_steps
  simp only [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
  -- Split all 13 storeQ (1#64 ++ 0#64) into pairs of ptsToU64, pack 16 DummyPoly1Own slots, weaken 5 spills
  have hq_sp (off : BitVec 64) :
      ptsTo (ab 0 + off) .full (leBytes128 (word128OfBytesLE cst16_off230Atom.bytes 0)) =
      (ptsToU64 (ab 0 + off) .full 0#64 ∗ ptsToU64 (ab 0 + (off + 8#64)) .full 1#64) := by
    rw [cst16_off230_val]
    have h := ptsTo_u128_pair64 (ab 0 + off) 0#64 1#64
    rw [BitVec.add_assoc] at h; exact h
  have hslot_b (off : Nat) (ho : off + 24 ≤ 1316) : (ab 0 + BitVec.ofNat 64 off).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; simp; omega
  have mk := fun (off : Nat) (ho : off + 24 ≤ 1316) (d : BitVec 64) hne (hal : d.toNat % 16 = 0)
      (hb : d.toNat + 2 ≤ USER_VA_LIMIT ∧ d.toNat + 2 ≤ 2 ^ 64) =>
    let h := dummyPoly1Own_of_raw m.Block (ab 0 + BitVec.ofNat 64 off) d (hslot_b off ho) hne (by omega) hb.2
    by simpa only [BitVec.add_assoc] using h
  have hsp5_un : (ptsToU64 (ab 0 + 356#64) .full d5 ∗ ptsToU64 (ab 0 + 372#64) .full d4 ∗
      ptsToU64 (ab 0 + 388#64) .full d3 ∗ ptsToU64 (ab 0 + 404#64) .full d2 ∗
      ptsToU64 (ab 0 + 420#64) .full d0) ⊢
      |==> (ptsToUninit (ab 0 + 356#64) 8 ∗ ptsToUninit (ab 0 + 372#64) 8 ∗
            ptsToUninit (ab 0 + 388#64) 8 ∗ ptsToUninit (ab 0 + 404#64) 8 ∗
            ptsToUninit (ab 0 + 420#64) 8) :=
    bjoin (ptsToU64_weaken_uninit _ _) (bjoin (ptsToU64_weaken_uninit _ _)
      (bjoin (ptsToU64_weaken_uninit _ _) (bjoin (ptsToU64_weaken_uninit _ _) (ptsToU64_weaken_uninit _ _))))
  ir_sep_rw [hq_sp 484#64, hq_sp 508#64, hq_sp 532#64, hq_sp 556#64, hq_sp 580#64, hq_sp 604#64,
    hq_sp 628#64, hq_sp 652#64, hq_sp 676#64, hq_sp 700#64, hq_sp 724#64, hq_sp 772#64, hq_sp 820#64]
  ir_sep_rw [mk 468 (by omega) d0 hne0 hal0 hbnd0, mk 492 (by omega) d1 hne1 hal1 hbnd1,
    mk 516 (by omega) d2 hne2 hal2 hbnd2, mk 540 (by omega) d3 hne3 hal3 hbnd3,
    mk 564 (by omega) d4 hne4 hal4 hbnd4, mk 588 (by omega) d5 hne5 hal5 hbnd5,
    mk 612 (by omega) d6 hne6 hal6 hbnd6, mk 636 (by omega) d7 hne7 hal7 hbnd7,
    mk 660 (by omega) d8 hne8 hal8 hbnd8, mk 684 (by omega) d9 hne9 hal9 hbnd9,
    mk 708 (by omega) d10 hne10 hal10 hbnd10, mk 732 (by omega) d11 hne11 hal11 hbnd11,
    mk 756 (by omega) d12 hne12 hal12 hbnd12, mk 780 (by omega) d13 hne13 hal13 hbnd13,
    mk 804 (by omega) d14 hne14 hal14 hbnd14, mk 828 (by omega) d15 hne15 hal15 hbnd15]
  ir_sep_rw [hsp5_un, ← h324_sp]
  have hsub16p : pa - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP - cP =
      pa - 16 * cP := by omega
  have hsub16s : sa - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS - cS =
      sa - 16 * cS := by omega
  rw [hsub16p, hsub16s]
  refine VDec.IR.IRReaches.conseq ?_ (hk35 _ _ _ ?_)
  · dsimp only [DummyPoly1SliceOwn]; simp only [BitVec.add_assoc, sepConj_emp]; sep_perm
  rcases hsimd with ⟨h8, h9, h10⟩
  exact ⟨by simp only [trunc64_fmov, h8], by simp only [trunc64_fmov, h9], by simp only [trunc64_fmov, h10]⟩

private theorem ir_points_scan_10 (selfPtr sretPtr bufPtr : BitVec 64) (encIdx : BitVec 32)
    (pad0 : List (BitVec 8)) (pts : List Point)
    (q0 q2 v8 v9 v10 : BitVec 128) (pa sa paEnd saEnd : Nat) (R : SepProp)
    (halign_stor : (pl.atomAddr storageAtom.id).toNat % 8 = 0)
    (hab0_b : (ab 0).toNat + 1316 ≤ 2 ^ 64)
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
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap pa' sa' ∗ R) ⊢ post) :
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 10
      [.i64 0#64, .i64 0#64, .v128 q0, .v128 0x10001000100010001000100010001#128,
       .v128 q2, .v128 0x1000100010001#128, .i64 24#64, .i64 (selfPtr + 8#64),
       .i64 (BitVec.zeroExtend 64 (encIdx.setWidth 16)), .i64 sretPtr, .i64 selfPtr,
       .i64 0#64, .v128 v9, .v128 v10, .v128 v8]
      (ptsToUninit (ab 0) 36 ∗
       PnRodataSlots (ab 0) selfPtr ∗
       ptsToUninit (ab 0 + 188#64) 88 ∗
       ptsToUninit (ab 0 + 324#64) 120 ∗
       ptsToU64 (ab 0 + 444#64) .full 32#64 ∗
       ptsToU64 (ab 0 + 452#64) .full bufPtr ∗
       ptsToU64 (ab 0 + 460#64) .full 0#64 ∗
       ptsToUninit (ab 0 + 468#64) 848 ∗
       ptsToUninit bufPtr 32 ∗ m.Block bufPtr 32 ∗
       ptsToUninit sretPtr 0x22 ∗ ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
       ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
       PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
       RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
       RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗
       RODataAtomLoaded reduceBytesAtom pl ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap pa sa ∗ R)
      (pnTailPost post) := by
  let idx16 := encIdx.setWidth 16
  suffices hloop : ∀ (rem i : Nat) (acc : List (BitVec 8)) (q0 q2 v8 v9 v10 : BitVec 128),
      i + rem = 16 → 1 ≤ rem → acc.length = 2 * i → SimdRegsOk v8 v9 v10 →
      (chunkAtLoopVal idx16 0 16 { idx := encIdx, s := .points pts }).1 =
        (chunkAtLoopVal idx16 i rem { idx := encIdx, s := .points pts }).1 →
      acc ++ (chunkAtLoopVal idx16 i rem { idx := encIdx, s := .points pts }).2.toList =
        (chunkAtLoopVal idx16 0 16 { idx := encIdx, s := .points pts }).2.toList →
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 10
        [.i64 (BitVec.ofNat 64 i), .i64 0#64, .v128 q0, .v128 0x10001000100010001000100010001#128,
         .v128 q2, .v128 0x1000100010001#128, .i64 24#64, .i64 (selfPtr + 8#64),
         .i64 (BitVec.zeroExtend 64 idx16), .i64 sretPtr, .i64 selfPtr,
         .i64 (BitVec.ofNat 64 (2 * i)), .v128 v9, .v128 v10, .v128 v8]
        (ptsToUninit (ab 0) 36 ∗
         PnRodataSlots (ab 0) selfPtr ∗
         ptsToUninit (ab 0 + 188#64) 88 ∗
         ptsToUninit (ab 0 + 324#64) 120 ∗
         ptsToU64 (ab 0 + 444#64) .full 32#64 ∗
         ptsToU64 (ab 0 + 452#64) .full bufPtr ∗
         ptsToU64 (ab 0 + 460#64) .full (BitVec.ofNat 64 (2 * i)) ∗
         ptsToUninit (ab 0 + 468#64) 848 ∗
         ptsTo bufPtr .full acc ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) (32 - 2 * i) ∗
         m.Block bufPtr 32 ∗ ptsToUninit sretPtr 0x22 ∗
         ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
         ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
         PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
         RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
         RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗
         RODataAtomLoaded reduceBytesAtom pl ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         m.Heap pa sa ∗ R)
        (pnTailPost post) by
    have h0 := hloop 16 0 [] q0 q2 v8 v9 v10 rfl (by omega) rfl hsimd rfl rfl
    refine VDec.IR.IRReaches.conseq ?_ h0
    rw [ptsTo_nil, show bufPtr + BitVec.ofNat 64 0 = bufPtr by simp]; sep_perm
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro i acc q0 q2 v8 v9 v10 hsum _ hacc hsc hfst hinv
    have hi : i < 16 := by omega
    have hi_len : i < pts.length := by omega
    set pt_i := pts[i]'hi_len
    have h88_sp : ptsToUninit (ab 0 + 188#64) 88 =
        (ptsToUninit (ab 0 + 188#64) 8 ∗ ptsToUninit (ab 0 + 196#64) 32 ∗
         ptsToUninit (ab 0 + 228#64) 32 ∗ ptsToUninit (ab 0 + 260#64) 16) := by
      have h1 := ptsToUninit_add (addr := ab 0 + 188#64) (m := 8) (n := 80) (by decide)
      have h2 := ptsToUninit_add (addr := ab 0 + 196#64) (m := 32) (n := 48) (by decide)
      have h3 := ptsToUninit_add (addr := ab 0 + 228#64) (m := 32) (n := 16) (by decide)
      rw [BitVec.add_assoc] at h1 h2 h3
      exact h1.trans (congrArg _ (h2.trans (congrArg _ h3)))
    -- B10 (p1 = 0) → B15
    ir_enter; ir_sep_rw [h88_sp]; ir_steps
    ir_branch_bv hbr10; swap
    · exfalso; simp at hbr10
    -- B15: storeVecN at 196 & 228, focus PointOwn i, load len
    ir_enter
    ir_sep_rw [pointSliceOwn_focus m.Block (selfPtr + 8#64) .full pts hi_len]
    unfold PointOwn SpqrFlatVecOwn
    ir_exists yCap; ir_exists yPtr; dsimp only
    ir_pure_left ⟨hy24, hymul, hyle, hy63, hy2c, hy_ne, hy_al, hyb⟩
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
    ir_steps
    have hpt_max : pt_i.value.length ≤ 65536 := hn_max pt_i (List.getElem_mem hi_len)
    by_cases hlt : idx16.toNat < pt_i.value.length
    · -- Direct lookup: B15 → B16 → B17 → B13 → B9 → B10 / B185
      ir_branch_bv hbr15
      · exfalso
        simp [BitVec.toNat_ofNat] at hbr15; omega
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
      ir_enter; ir_sep_rw [hfocus_y]; ir_steps
      ir_branch_bv hbr16
      · exfalso; simp only [beq_iff_eq] at hbr16
        have := congrArg BitVec.toNat hbr16; simp at this; omega
      -- B17 → B13 → B9
      have hbuf_sp2 : ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) (32 - 2 * i) =
          (ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i)) 1 ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * i + 1)) 1 ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (2 * (i + 1))) (32 - 2 * (i + 1))) := by
        rw [show 32 - 2 * i = 1 + (1 + (32 - 2 * (i + 1))) by omega,
            ptsToUninit_add (by omega), ptsToUninit_add (by omega),
            bv_add_ofNat_add, bv_add_ofNat_add, show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
      have h2i_1 : BitVec.ofNat 64 (2 * i) + 1#64 = BitVec.ofNat 64 (2 * i + 1) := by rw [BitVec.ofNat_add]
      ir_enter; ir_enter; ir_sep_rw [hbuf_sp2]; ir_steps
      ir_branch_bv hbr13; swap
      · exfalso; simp only [bne_eq_false_iff_eq] at hbr13
        rw [h2i_1] at hbr13; have := congrArg BitVec.toNat hbr13; simp at this; omega
      have hreclose' :
          (PointSliceOwn m.Block (selfPtr + 8#64) .full (pts.take i) ∗
           ptsToU64 ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 yCap) ∗
           ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 8#64) .full yPtr ∗
           ptsToU64 (((selfPtr + 8#64) + BitVec.ofNat 64 (24 * i)) + 16#64) .full (BitVec.ofNat 64 pt_i.value.length) ∗
           ptsTo yPtr .full (gf16ListLeBytes pt_i.value) ∗
           ptsToUninit (yPtr + BitVec.ofNat 64 (pt_i.value.length * 2)) ((yCap - pt_i.value.length) * 2) ∗
           m.Block yPtr (yCap * 2) ∗
           PointSliceOwn m.Block ((selfPtr + 8#64) + BitVec.ofNat 64 (24 * (i + 1))) .full (pts.drop (i + 1))) ⊢
          PointSliceOwn m.Block (selfPtr + 8#64) .full pts := by
        simp only [hcap_pos, ↓reduceIte] at hreclose_pts
        exact Entails.trans (by sep_perm) hreclose_pts
      unfold PnRodataSlots
      ir_enter; ir_sep_rw [← hfocus_y, hreclose']; ir_steps
      have h188_un := ptsToU64_weaken_uninit (ab 0 + 188#64) (BitVec.ofNat 64 i)
      have h196_un : ptsTo (ab 0 + 196#64) .full
          (leBytes128 q0 ++ leBytes128 0x10001000100010001000100010001#128) ⊢
          |==> ptsToUninit (ab 0 + 196#64) 32 := ptsTo_weaken_uninit _ _ 32 (by simp)
      have h228_un : ptsTo (ab 0 + 228#64) .full (leBytes128 q2 ++ leBytes128 0x1000100010001#128) ⊢
          |==> ptsToUninit (ab 0 + 228#64) 32 := ptsTo_weaken_uninit _ _ 32 (by simp)
      let yv := (pt_i.value[idx16.toNat]'hlt).value
      have hhi_b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 yv >>> 8)) = (yv >>> 8).setWidth 8 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        simp [BitVec.truncate_eq_setWidth, BitVec.getLsbD_ushiftRight, hk, show 8 + k < 16 by omega,
          show 8 + k < 64 by omega]
      have hlo_b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 yv)) = yv.setWidth 8 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        simp [BitVec.truncate_eq_setWidth, hk, show k < 16 by omega]
      have hpush :
          (ptsTo bufPtr .full acc ∗
           ptsToU8 (bufPtr + BitVec.ofNat 64 (2 * i)) .full (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 yv >>> 8))) ∗
           ptsToU8 (bufPtr + BitVec.ofNat 64 (2 * i + 1)) .full (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 yv)))) =
          ptsTo bufPtr .full (acc ++ [(yv >>> 8).setWidth 8, yv.setWidth 8]) := by
        rw [hhi_b, hlo_b, ← hacc]; exact push_two_bytes_append bufPtr acc _ _ (by omega)
      have h2i_2 : BitVec.ofNat 64 (2 * i) + 2#64 = BitVec.ofNat 64 (2 * (i + 1)) := by rw [← BitVec.ofNat_add]; congr 1
      have h2i_2' : BitVec.ofNat 64 (2 * i) + (OfNat.ofNat 2 : BitVec 64) = BitVec.ofNat 64 (2 * (i + 1)) := h2i_2
      have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      rw [hi1]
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
        ir_branch_bv hbr9; swap
        · exfalso; simp only [beq_eq_false_iff_ne] at hbr9; exact hbr9 (by rw [show i + 1 = 16 by omega])
        ir_sep_rw [h188_un, h196_un, h228_un, ← h88_sp]
        have h444_re : (ptsToUninit (ab 0) 36 ∗ ptsToUninit (ab 0 + 36#64) 288 ∗
            ptsToUninit (ab 0 + 324#64) 120) = ptsToUninit (ab 0) 444 := by
          rw [show (444 : Nat) = 36 + (288 + 120) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
              BitVec.add_assoc]; rfl
        have hpack_ro : (ptsToU128 (ab 0 + 36#64) .full (word128OfBytesLE cst16_off240Atom.bytes 0) ∗
            ptsToUninit (ab 0 + 52#64) 32 ∗
            ptsToU128 (ab 0 + 84#64) .full (word128OfBytesLE cst16_off230Atom.bytes 0) ∗
            ptsToUninit (ab 0 + 100#64) 8 ∗ ptsToU64 (ab 0 + 108#64) .full 2#64 ∗
            ptsToUninit (ab 0 + 116#64) 8 ∗ ptsToU64 (ab 0 + 124#64) .full (selfPtr + 8#64) ∗
            ptsToU128 (ab 0 + 132#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
            ptsToU128 (ab 0 + 148#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
            ptsToU128 (ab 0 + 164#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
            ptsToUninit (ab 0 + 180#64) 8 ∗
            ptsToU128 (ab 0 + 276#64) .full (word128OfBytesLE cst16_off2a0Atom.bytes 0) ∗
            ptsToU128 (ab 0 + 292#64) .full (word128OfBytesLE cst16_off290Atom.bytes 0) ∗
            ptsToU128 (ab 0 + 308#64) .full (word128OfBytesLE cst16_off280Atom.bytes 0)) =
            PnRodataSlots (ab 0) selfPtr := rfl
        ir_sep_rw [hpack_ro, pnRodataSlots_to_uninit (ab 0) selfPtr, h444_re]
        rw [h2i_2, h2i_2', show 2 * (i + 1) = 32 by omega]
        refine VDec.IR.IRReaches.conseq ?_ (ir_epilogue_185 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
          hwcapStackNeed hwcapInv ab post selfPtr sretPtr bufPtr encIdx
          (acc ++ [(yv >>> 8).setWidth 8, yv.setWidth 8]) pa sa
          (ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
           PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
           RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
           RODataAtomLoaded atom193 pl ∗ RODataAtomLoaded atom194 pl ∗
           RODataAtomLoaded reduceBytesAtom pl ∗
           ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)
          hsret_b (by simp; omega) hbuf_ne ?_)
        · rw [← hpush, show 32 - 32 = 0 from rfl, ptsToUninit_zero]; sep_perm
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
        ir_branch_bv hbr9
        · exfalso; simp only [beq_iff_eq] at hbr9
          have := congrArg BitVec.toNat hbr9; simp at this; omega
        ir_sep_rw [h188_un, h196_un, h228_un, ← h88_sp]
        rw [h2i_2, h2i_2']
        simp only [word128OfBytesLE_leBytes128_append_0, word128OfBytesLE_leBytes128_append_16]
        refine VDec.IR.IRReaches.conseq ?_ (ih (i + 1) (acc ++ [(yv >>> 8).setWidth 8, yv.setWidth 8])
          q0 q2 v8 v9 v10 (by omega) (by omega) (by simp; omega) hsc (hfst.trans hstep_fst)
          (by rw [← hstep_snd]; exact hinv))
        unfold PnRodataSlots; rw [← hpush]; sep_perm
    · -- Trigger `.points → .polys` conversion: B15 → B18..B34 → B35..B144 → B145 → B184 → B11
      ir_branch_bv hbr15; swap
      · exfalso
        simp [BitVec.toNat_ofNat] at hbr15; omega
      ir_sep_rw [hreclose_pts]
      simp only [eq_self, ite_true]
      -- Pack OnesSimdSlots at ab 0 + 196..260
      have hones_pack : (ptsTo (ab 0 + 196#64) .full (leBytes128 q0 ++ leBytes128 0x10001000100010001000100010001#128) ∗
          ptsTo (ab 0 + 228#64) .full (leBytes128 q2 ++ leBytes128 0x1000100010001#128)) ⊢
          OnesSimdSlots (ab 0) := by
        unfold OnesSimdSlots ptsToU128
        rw [pack8h_ones, pack4h_ones, ptsTo_append (by simp), ptsTo_append (by simp),
            show (leBytes128 q0).length = 16 by simp, show (leBytes128 q2).length = 16 by simp,
            BitVec.add_assoc, BitVec.add_assoc]
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
          (sepConj_mono (sepExists_intro (fun q0 => ptsTo (ab 0 + 196#64) .full (leBytes128 q0)) q0)
            (sepConj_mono Entails.rfl
              (sepConj_mono (sepExists_intro (fun q2 => ptsTo (ab 0 + 228#64) .full (leBytes128 q2)) q2) Entails.rfl)))
      ir_sep_rw [hones_pack]
      -- Split uninit regions for B18..B34, B35..B144, B184
      have h36_sp : ptsToUninit (ab 0) 36 =
          (ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 24 ∗ ptsToUninit (ab 0 + 28#64) 8) := by
        rw [show (36 : Nat) = 4 + (24 + 8) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
            BitVec.add_assoc]; rfl
      have h260_sp : ptsToUninit (ab 0 + 260#64) 16 =
          (ptsToUninit (ab 0 + 260#64) 8 ∗ ptsToUninit (ab 0 + 268#64) 8) := by
        rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
      have h120_sp : ptsToUninit (ab 0 + 324#64) 120 =
          (ptsToUninit (ab 0 + 324#64) 112 ∗ ptsToUninit (ab 0 + 436#64) 8) := by
        rw [show (120 : Nat) = 112 + 8 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
      have h848_sp : ptsToUninit (ab 0 + 468#64) 848 =
          (ptsToUninit (ab 0 + 468#64) 384 ∗ ptsToUninit (ab 0 + 852#64) 16 ∗
           ptsToUninit (ab 0 + 868#64) 24 ∗ ptsToUninit (ab 0 + 892#64) 360 ∗
           ptsToUninit (ab 0 + 1252#64) 64) := by
        have h1 := ptsToUninit_add (addr := ab 0 + 468#64) (m := 384) (n := 464) (by decide)
        have h2 := ptsToUninit_add (addr := ab 0 + 852#64) (m := 16) (n := 448) (by decide)
        have h3 := ptsToUninit_add (addr := ab 0 + 868#64) (m := 24) (n := 424) (by decide)
        have h4 := ptsToUninit_add (addr := ab 0 + 892#64) (m := 360) (n := 64) (by decide)
        rw [show ab 0 + 468#64 + BitVec.ofNat 64 384 = ab 0 + 852#64 by rw [BitVec.add_assoc]; rfl] at h1
        rw [show ab 0 + 852#64 + BitVec.ofNat 64 16 = ab 0 + 868#64 by rw [BitVec.add_assoc]; rfl] at h2
        rw [show ab 0 + 868#64 + BitVec.ofNat 64 24 = ab 0 + 892#64 by rw [BitVec.add_assoc]; rfl] at h3
        rw [show ab 0 + 892#64 + BitVec.ofNat 64 360 = ab 0 + 1252#64 by rw [BitVec.add_assoc]; rfl] at h4
        rw [h1, h2, h3, h4]
      have h868_re : (ptsToUninit (ab 0 + 868#64) 24 ∗ ptsToUninit (ab 0 + 892#64) 360) =
          ptsToUninit (ab 0 + 868#64) 384 := by
        have h := ptsToUninit_add (addr := ab 0 + 868#64) (m := 24) (n := 360) (by decide)
        rw [show ab 0 + 868#64 + BitVec.ofNat 64 24 = ab 0 + 892#64 by rw [BitVec.add_assoc]; rfl] at h
        exact h.symm
      ir_sep_rw [h36_sp, h260_sp, h120_sp, h848_sp]
      have hpa_c := hpa_conv i; have hsa_c := hsa_conv i
      unfold PnRodataSlots
      refine VDec.IR.IRReaches.conseq (by sep_perm)
        (ir_init_dummies_18 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post
          selfPtr sretPtr idx16 v8 v9 v10 pa sa _ hab0_b hsc (by omega) (by omega) fun v8_1 v9_1 v10_1 hs1 => ?_)
      refine VDec.IR.IRReaches.conseq (by unfold PnRodataSlots; sep_perm)
        (ir_conv_loop_35 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post
          selfPtr pts v8_1 v9_1 v10_1 (pa - 16 * mallocPhysCost 2) (sa - 16 * mallocSlotsCost 2)
          (paEnd + evalListPhys ((pointsToPolysVal pts).drop i))
          (saEnd + evalListSlots ((pointsToPolysVal pts).drop i)) _
          halign_stor hpts_len hn_max hs1 (by omega) (by omega) fun v8_2 v9_2 v10_2 pa2 sa2 _ hpa2 hsa2 => ?_)
      ir_sep_rw [← h260_sp, ← h120_sp, h868_re]
      refine VDec.IR.IRReaches.conseq (by sep_perm)
        (ir_install_184 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post
          selfPtr sretPtr bufPtr encIdx pad0 pts i acc v8_2 v9_2 v10_2 pa2 sa2 paEnd saEnd
          (RODataAtomLoaded atom191 pl ∗ RODataAtomLoaded atom192 pl ∗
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

/-- Master IR proof (`B0 → B1 → B2 | B8 → B10 → ... → B188`) for `PolyEncoder::next_chunk`. -/
theorem ir_entry_0 (selfPtr sretPtr : BitVec 64) (pad0 pad1 : List (BitVec 8)) (enc : PolyEncoder)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrPolyNextChunkPlacement pl)
    (halign_stor : (pl.atomAddr storageAtom.id).toNat % 8 = 0)
    (hab0_b : (ab 0).toNat + 1316 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64) (hsret_b : sretPtr.toNat + 0x22 ≤ 2 ^ 64)
    (hpad0 : pad0.length = 4)
    (hwf : PolyEncoderNextChunkMaxOk enc) (hbnd : PolyEncoderNextChunkBound enc physAvail)
    (hphys : nextChunkPhysCost enc ≤ physAvail) (hslots : nextChunkSlotsCost enc ≤ slotsAvail)
    (hpost : pnCorePost m selfPtr sretPtr pad0 pad1 enc physAvail slotsAvail lseAddr dqLse lseFlag hwcapInv ⊢ post) :
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 0 [.i64 sretPtr, .i64 selfPtr]
      (VDec.IR.allocasUninit ab pnIR.allocas 0 ∗
       ptsTo (selfPtr + 4#64) .full pad0 ∗ ptsToU32 (selfPtr + 0x188#64) .full enc.idx ∗
       ptsTo (selfPtr + 0x18c#64) .full pad1 ∗
       (match enc.s with
        | .points pts => ptsToU32 selfPtr .full 0#32 ∗ PointSliceOwn m.Block (selfPtr + 8#64) .full pts
        | .polys polys => ptsToU32 selfPtr .full 1#32 ∗ PolySliceOwn m.Block (selfPtr + 8#64) .full polys) ∗
       ptsToUninit sretPtr 0x22 ∗ SpqrPolyNextChunkCodeCtx pl ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap physAvail slotsAvail)
      (pnTailPost post) := by
  ir_sep_rw [pnRoDataAtoms_of_ctx hpl]
  have halloc : VDec.IR.allocasUninit ab pnIR.allocas 0 =
      (ptsToUninit (ab 0) 444 ∗ ptsToUninit (ab 0 + 444#64) 8 ∗ ptsToUninit (ab 0 + 452#64) 8 ∗
       ptsToUninit (ab 0 + 460#64) 8 ∗ ptsToUninit (ab 0 + 468#64) 848) := by
    simp only [VDec.IR.allocasUninit, pnIR_allocas, sepConj_emp]
    have h1 := ptsToUninit_add (addr := ab 0) (m := 444) (n := 872) (by decide)
    have h2 := ptsToUninit_add (addr := ab 0 + 444#64) (m := 8) (n := 864) (by decide)
    have h3 := ptsToUninit_add (addr := ab 0 + 452#64) (m := 8) (n := 856) (by decide)
    have h4 := ptsToUninit_add (addr := ab 0 + 460#64) (m := 8) (n := 848) (by decide)
    rw [BitVec.add_assoc] at h2 h3 h4
    exact h1.trans (congrArg _ (h2.trans (congrArg _ (h3.trans (congrArg _ h4)))))
  have hcost32_p : mallocPhysCost 32 ≤ physAvail := by
    cases hs : enc.s <;> simp only [nextChunkPhysCost, hs] at hphys <;> omega
  have hcost32_s : mallocSlotsCost 32 ≤ slotsAvail := by
    cases hs : enc.s <;> simp only [nextChunkSlotsCost, hs] at hslots <;> omega
  -- B0: load idx16 at selfPtr + 0x188, call noAlloc + alloc(32, 1)
  ir_enter
  ir_sep_rw [halloc, ptsToU32_split_u16 (selfPtr + 0x188#64) enc.idx]
  ir_steps
  ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
  ir_steps
  ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
    physAvail slotsAvail) with bufPtr
  swap
  · exact ⟨by decide, by decide, by decide, by decide, hcost32_p, hcost32_s⟩
  · ir_pure_left ⟨hbuf_ne, _hbuf_al, _hbuf_bnd⟩
    ir_sep_rw [← ptsToU32_split_u16 (selfPtr + 0x188#64) enc.idx]
    ir_steps
    ir_branch_bv hbr0
    · exfalso; simp only [beq_iff_eq] at hbr0; exact hbuf_ne hbr0
    have hidx_z : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (enc.idx.setWidth 16)) =
        BitVec.zeroExtend 64 (enc.idx.setWidth 16) := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
    rw [hidx_z]
    -- B1: store 0 at ab 0 + 460, store (32, bufPtr) at ab 0 + 444, branch on tag at selfPtr
    cases hs : enc.s with
    | polys polys =>
      dsimp only
      simp only [PolyEncoderNextChunkMaxOk, hs] at hwf
      rcases hwf with ⟨hlen16, hmax⟩
      simp only [nextChunkPhysCost, hs] at hphys
      simp only [nextChunkSlotsCost, hs] at hslots
      ir_enter; ir_steps
      ir_branch_bv hbr1
      · exfalso; simp at hbr1
      refine VDec.IR.IRReaches.conseq (by sep_perm)
        (ir_polys_loop_4 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post
          selfPtr sretPtr bufPtr enc.idx polys
          (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)
          (physAvail - nextChunkPhysCost enc) (slotsAvail - nextChunkSlotsCost enc)
          (ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
           ptsTo (selfPtr + 0x18c#64) .full pad1 ∗ PnRoDataAtoms pl)
          hlen16 hmax hsret_b hbuf_ne
          (by simp only [nextChunkPhysCost, hs, evalListPhys]; omega)
          (by simp only [nextChunkSlotsCost, hs, evalListSlots]; omega)
          fun pa' sa' hpa' hsa' => ?_)
      have hout_s : (polyNextChunkVal enc).1.s = .polys polys := by
        unfold polyNextChunkVal; cases enc; simp only at hs; subst hs
        dsimp only; rw [chunkAtLoopVal_polys_fst _ _ hlen16 16 0 rfl]
      have hout_d : (polyNextChunkVal enc).2 =
          { data := (chunkAtLoopVal (enc.idx.setWidth 16) 0 16 { idx := enc.idx, s := .polys polys }).2,
            index := enc.idx.setWidth 16 } := by
        unfold polyNextChunkVal; cases enc; simp only at hs; subst hs; rfl
      refine Entails.trans ?_ hpost
      unfold pnCorePost ChunkOwn
      rw [hout_s, hs, hout_d]; dsimp only
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ (m.Heap_mono hpa' hsa'))))))))) ?_
      rw [eq_true hsret_b, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel
    | points pts =>
      dsimp only
      have hwf' := hwf; simp only [PolyEncoderNextChunkMaxOk, hs] at hwf'
      have henc_pts : enc = { idx := enc.idx, s := .points pts } := by cases enc; simp only at hs; subst hs; rfl
      have hn_max : ∀ pt ∈ pts, pt.value.length ≤ 65536 :=
        pts_le_65536_of_bound (henc_pts ▸ hphys) (henc_pts ▸ hbnd)
      simp only [nextChunkPhysCost, hs] at hphys
      simp only [nextChunkSlotsCost, hs] at hslots
      ir_enter; ir_steps
      ir_branch_bv hbr1; swap
      · exfalso; simp at hbr1
      -- B8: split ab 0 (444 B) into 36 + rodata slots + 88 + 120, load all 10 .rodata atoms
      have h444_sp : ptsToUninit (ab 0) 444 =
          (ptsToUninit (ab 0) 36 ∗ ptsToUninit (ab 0 + 36#64) 16 ∗ ptsToUninit (ab 0 + 52#64) 32 ∗
           ptsToUninit (ab 0 + 84#64) 16 ∗ ptsToUninit (ab 0 + 100#64) 8 ∗ ptsToUninit (ab 0 + 108#64) 8 ∗
           ptsToUninit (ab 0 + 116#64) 8 ∗ ptsToUninit (ab 0 + 124#64) 8 ∗ ptsToUninit (ab 0 + 132#64) 16 ∗
           ptsToUninit (ab 0 + 148#64) 16 ∗ ptsToUninit (ab 0 + 164#64) 16 ∗ ptsToUninit (ab 0 + 180#64) 8 ∗
           ptsToUninit (ab 0 + 188#64) 88 ∗ ptsToUninit (ab 0 + 276#64) 16 ∗ ptsToUninit (ab 0 + 292#64) 16 ∗
           ptsToUninit (ab 0 + 308#64) 16 ∗ ptsToUninit (ab 0 + 324#64) 120) := by
        rw [show (444 : Nat) = 36 + (16 + (32 + (16 + (8 + (8 + (8 + (8 + (16 + (16 + (16 + (8 + (88 + (16 + (16 + (16 + 120))))))))))))))) from rfl]
        repeat (rw [ptsToUninit_add (by decide)])
        simp only [BitVec.add_assoc]; rfl
      unfold PnRoDataAtoms
      ir_enter; ir_sep_rw [h444_sp]; ir_steps
      rw [pnCallees_symAddr_15]; ir_steps
      rw [pnCallees_symAddr_17]; ir_steps
      rw [pnCallees_symAddr_16]; ir_steps
      rw [pnCallees_symAddr_18]; ir_steps
      rw [pnCallees_symAddr_19]; ir_steps
      rw [pnCallees_symAddr_14]; ir_steps
      rw [pnCallees_symAddr_20]; ir_steps
      rw [pnCallees_symAddr_22]; ir_steps
      rw [pnCallees_symAddr_21]; ir_steps
      rw [pnCallees_symAddr_23]; ir_steps
      have hsimd0 : SimdRegsOk
          (BitVec.zeroExtend 128 (word64OfBytesLE cst8_off30Atom.bytes 0))
          (BitVec.zeroExtend 128 (word64OfBytesLE cst8_off28Atom.bytes 0))
          0x4000400040004#128 := by
        refine ⟨?_, ?_, by decide⟩
        · rw [cst8_off30_val]; decide
        · rw [cst8_off28_val]; decide
      have hpack_ro : (ptsTo (ab 0 + 36#64) .full (leBytes128 (word128OfBytesLE cst16_off240Atom.bytes 0)) ∗
          ptsToUninit (ab 0 + 52#64) 32 ∗
          ptsTo (ab 0 + 84#64) .full (leBytes128 (word128OfBytesLE cst16_off230Atom.bytes 0)) ∗
          ptsToUninit (ab 0 + 100#64) 8 ∗ ptsToU64 (ab 0 + 108#64) .full 2#64 ∗
          ptsToUninit (ab 0 + 116#64) 8 ∗ ptsToU64 (ab 0 + 124#64) .full (selfPtr + 8#64) ∗
          ptsTo (ab 0 + 132#64) .full (leBytes128 (word128OfBytesLE cst16_off270Atom.bytes 0)) ∗
          ptsTo (ab 0 + 148#64) .full (leBytes128 (word128OfBytesLE cst16_off260Atom.bytes 0)) ∗
          ptsTo (ab 0 + 164#64) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
          ptsToUninit (ab 0 + 180#64) 8 ∗
          ptsTo (ab 0 + 276#64) .full (leBytes128 (word128OfBytesLE cst16_off2a0Atom.bytes 0)) ∗
          ptsTo (ab 0 + 292#64) .full (leBytes128 (word128OfBytesLE cst16_off290Atom.bytes 0)) ∗
          ptsTo (ab 0 + 308#64) .full (leBytes128 (word128OfBytesLE cst16_off280Atom.bytes 0))) =
          PnRodataSlots (ab 0) selfPtr := rfl
      ir_sep_rw [hpack_ro]
      ir_undef _u0
      simp only [show (BitVec.zeroExtend 64 32#32 : BitVec 64) = 32#64 from rfl,
        show (32#64 : BitVec 64).toNat = 32 from rfl]
      refine VDec.IR.IRReaches.conseq ?_
        (ir_points_scan_10 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post
          selfPtr sretPtr bufPtr enc.idx pad0 pts _ _ _ _ _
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
            refine Entails.trans (by sep_perm) (sepConj_mono_left _ (m.Heap_mono hpa' hsa')) |>.trans (by sep_cancel))
          (fun hst pa' sa' hpa' hsa' => by
            refine Entails.trans ?_ hpost
            have henc_eq : { idx := enc.idx, s := .points pts } = enc := by cases enc; simp only at hs; subst hs; rfl
            rw [henc_eq] at hst ⊢
            unfold pnCorePost ChunkOwn
            rw [show (polyNextChunkVal enc).1.s = .polys (pointsToPolysVal pts) by rw [hst], hs]
            have hidx_c : (polyNextChunkVal enc).2.index = enc.idx.setWidth 16 := rfl
            rw [hidx_c, eq_true hsret_b, AtomSep.pure_true, AtomSep.emp_sepConj]; dsimp only
            refine Entails.trans (by sep_perm) (sepConj_mono_left _ (m.Heap_mono hpa' hsa')) |>.trans (by sep_cancel)))
      sep_cancel

end Blocks

end LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecConv
