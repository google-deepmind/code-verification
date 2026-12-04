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
public import LibsignalBinary.Proofs.Spqr.CpuCheck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkInstall -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyDropBase
import LibsignalBinary.Proofs.Spqr.PolyDrop16
import LibsignalBinary.Proofs.Spqr.PolyNextChunkInit
import LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops
import LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall
import LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisGen

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` Conversion Install & Epilogue (`PolyNextChunkTail`)

Proves:
1. `next_chunk_convert_and_install` (`0x0264 .. 0x1418 -> 0x01b8`, staging init, 16-slot
   `Point -> Poly` conversion, `drop_in_place::<[Poly; 16]>` on old `.points`, discriminant flip to
   `.polys`, and `memcpy` installation), and
2. `next_chunk_epilogue_141c` (`0x141c .. 0x1470`, writing `ChunkOwn` to `sretPtr`, deallocating
   the 32-byte temporary chunk buffer, incrementing `self.idx`, restoring callee-saved registers
   including `d8..d10`, freeing the `0x5b0` stack frame, and returning)
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkTail

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full ptsToUninit_va_bound
  emp_sepConj sepConj_assoc sepConj_elim_left sepConj_mono sepConj_mono_right
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left bupd_intro bupd_sepConj bupd_frame_r
)
open Carbon.Pure (leBytes128_word128OfBytesLE)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (
  MallocngIface freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoVerification.LibsignalSpqrV1 (Point Chunk)
open LibsignalBinary.Proofs.Spqr.Defs (
  gf16ListLeBytes PolySliceOwn PointSliceOwn ChunkOwn
)
open LibsignalBinary.Proofs.Spqr.CpuCheck (SpqrCpuInitDeps)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyEncoderNextChunkAtom dropGluePoly16Atom SpqrPolyExtDeps
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (Relocatable relocatable_polySliceOwn reaches_reloc_5th)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  SpqrDropCodeCtx pointSliceOwn_eq_flatVecSliceOwn pair_u32_pad4_to_uninit8
)
open LibsignalBinary.Proofs.Spqr.PolyDrop16 (
  dropGlueFlat16Spec_frameX16 dropGlueFlat16Spec_frameX30 drop_glue_poly16_atom_ok
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  SpqrPolyNextChunkPlacement SpqrPolyNextChunkCodeCtx
  pointsToPolysVal d11To15 d11To15_of_cs
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon (
  bv_add_ofNat_add ptsTo_u64_pair pack4h pack8h
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisOnesPure (OnesSimdSlots ptsTo_u128_pair)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkInit (next_chunk_init_polys16)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkEnumLoops (reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkTablesSmall (reaches_bupd_from_2nd)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkBasisGen (LowerStack stackBelow_join_lower)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkInstall (
  interpListPhys interpListSlots next_chunk_points_to_polys_16
)

attribute [local simp]
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
  dropGlueFlat16Spec_frameX16 dropGlueFlat16Spec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

/-! ## 1. Stack-Slot & SIMD Restore Helpers -/

@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold Carbon.Pure.readSlice Arm64.leBytes64; rfl

@[local simp] private theorem readSlice_leBytes64_single (a : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a) 0 8 = leBytes64 a := by
  unfold Carbon.Pure.readSlice Arm64.leBytes64; rfl

@[local simp] private theorem readSlice_leBytes128_pair (a b : BitVec 128) :
    Carbon.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32 = leBytes128 a ++ leBytes128 b := by
  simp [Carbon.Pure.readSlice]

theorem ldp_pair_fst (a b : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [readSlice_leBytes64_pair]; simp

theorem ldp_pair_snd (a b : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [readSlice_leBytes64_pair]; simp

theorem ldr_single_64 (a : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a) 0 8) 0 = a := by
  rw [readSlice_leBytes64_single]; simp

private theorem bytes32_eq_pair128 {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    bs = leBytes128 (word128OfBytesLE (bs.take 16) 0) ++
         leBytes128 (word128OfBytesLE (bs.drop 16) 0) := by
  have ht : 0 + 16 ≤ (bs.take 16).length := by simp [hlen]
  have hd : 0 + 16 ≤ (bs.drop 16).length := by simp [hlen]
  rw [leBytes128_word128OfBytesLE ht, leBytes128_word128OfBytesLE hd,
      List.drop_zero, List.drop_zero,
      List.take_take, Nat.min_self,
      @List.take_of_length_le _ 16 (bs.drop 16) (by simp [hlen]), List.take_append_drop]

/-- `O(1)` 5-tuple equality for `d11..d15` (`d8..d10` are restored from `SavedRegsNextChunk`). -/
abbrev d11Only (rb : MachineRegs) :=
  (rb.simd.v11.truncate 64, rb.simd.v12.truncate 64, rb.simd.v13.truncate 64,
   rb.simd.v14.truncate 64, rb.simd.v15.truncate 64)

theorem d11Only_of_d11To15 {rb rb' : MachineRegs} (h : d11To15 rb = d11To15 rb') :
    d11Only rb = d11Only rb' :=
  congrArg Prod.snd h

theorem d11Only_of_cs {rb rb' : MachineRegs} (h : CalleeSavedPreserved rb rb') :
    d11Only rb' = d11Only rb :=
  d11Only_of_d11To15 (d11To15_of_cs h)

theorem reaches_unpack_onesSimd {onExit : ProcessOutcome → Prop}
    {pc sp' : BitVec 64} {A B rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ q_d0 q_f0 : BitVec 128,
      Reaches onExit pc (A ∗ B ∗
        ptsTo (sp' + 0xd0#64) .full
          (leBytes128 q_d0 ++ leBytes128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)) ∗
        ptsTo (sp' + 0xf0#64) .full
          (leBytes128 q_f0 ++ leBytes128 (pack4h 1#16 1#16 1#16 1#16)) ∗
        rest) post) :
    Reaches onExit pc (A ∗ B ∗ OnesSimdSlots sp' ∗ rest) post := by
  unfold OnesSimdSlots
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Reaches.exists_left; intro q_f0
  apply Reaches.exists_left; intro q_d0
  refine Reaches.mono_pre
    (by sep_perm :
      _ ⊢ A ∗ B ∗
          (ptsToU128 (sp' + 0xd0#64) .full q_d0 ∗
           ptsToU128 (sp' + 0xe0#64) .full (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)) ∗
          (ptsToU128 (sp' + 0xf0#64) .full q_f0 ∗
           ptsToU128 (sp' + 0x100#64) .full (pack4h 1#16 1#16 1#16 1#16)) ∗ rest) ?_
  rw [← bv_add_ofNat_add sp' 0xd0 16, ← ptsTo_u128_pair,
      ← bv_add_ofNat_add sp' 0xf0 16, ← ptsTo_u128_pair]
  exact Reaches.mono_pre (by sep_perm) (hk q_d0 q_f0)

/-! ## 2. Full `.points -> .polys` Conversion & Installation (`0x0264 .. 0x1418 -> 0x01b8`) -/

section Tail
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {m : MallocngIface onExit pl}

set_option maxHeartbeats 800000 in
/-- Full `.points -> .polys` conversion & installation (`0x0264 .. 0x1418 -> 0x01b8`). -/
theorem next_chunk_convert_and_install [SepPersistent ctx]
    {allocSN deallocSN reallocSN hwcapStackNeed subCap : Nat}
    {lseAddr : BitVec 64} {dqLse : Dfrac} {lseFlag : BitVec 8} {hwcapInv : SepProp}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hctx : ctx ⊢ SpqrPolyNextChunkCodeCtx pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hcpu : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag 0x2319fb#64 hwcapStackNeed hwcapInv hwcapInv)
    (sp' selfPtr sretPtr idx16 : BitVec 64) (dq90 : Dfrac) (bs90 pad0 : List (BitVec 8))
    (pts : List Point) (i physAvail slotsAvail : Nat)
    (rb0 rb : MachineRegs) (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hpts_len : pts.length = 16)
    (hn_max : ∀ pt ∈ pts, pt.value.length ≤ 65536)
    (hbs90 : bs90.length = 48) (hpad0 : pad0.length = 4)
    (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hsp_align : sp'.toNat % 16 = 0) (hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (hsubCap : 464 + hwcapStackNeed + allocSN + reallocSN + deallocSN ≤ subCap)
    (hphys : 16 * mallocPhysCost 2 + interpListPhys pts ≤ physAvail)
    (hslots : 16 * mallocSlotsCost 2 + interpListSlots pts ≤ slotsAvail)
    (hx29_0 : rb0.x29 = sp' + 0x550#64)
    (hsp_c : rb.sp = sp') (hx29 : rb.x29 = rb0.x29)
    (hx24 : rb.x24 = selfPtr) (hx25 : rb.x25 = sretPtr) (hx26 : rb.x26 = idx16)
    (hv9 : rb.simd.v9.truncate 64 = 0x0003000200010000#64)
    (hv10 : rb.simd.v10.truncate 64 = 0x0004000400040004#64)
    (hd11 : d11To15 rb = d11To15 rb0)
    (hk : ∀ rb_out : MachineRegs,
      rb_out.sp = sp' → rb_out.x29 = rb0.x29 →
      rb_out.x9 = BitVec.ofNat 64 i →
      rb_out.x19 = selfPtr + 8#64 →
      rb_out.x24 = selfPtr → rb_out.x25 = sretPtr →
      rb_out.x26 = idx16 → rb_out.x27 = 24#64 →
      rb_out.simd.v1 = pack4h 1#16 1#16 1#16 1#16 →
      rb_out.simd.v3 = pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16 →
      d11To15 rb_out = d11To15 rb0 →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x1b8)
        (ctx ∗ regsOwn rb_out ∗ StackBelow sp' subCap ∗
         ptsToUninit (sp' + 0x0c#64) 4 ∗ ptsToUninit (sp' + 0x10#64) 24 ∗ ptsToUninit (sp' + 0x28#64) 8 ∗
         ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
         ptsToUninit (sp' + 0x48#64) 24 ∗ ptsToU128 (sp' + 0x60#64) .full 0x00000000000000010000000000000000#128 ∗
         ptsToUninit (sp' + 0x80#64) 8 ∗ ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
         ptsTo (sp' + 0x90#64) dq90 bs90 ∗ ptsToUninit (sp' + 0xc0#64) 8 ∗
         ptsToU64 (sp' + 0xc8#64) .full (BitVec.ofNat 64 i) ∗
         ptsToUninit (sp' + 0xd0#64) 32 ∗ ptsToUninit (sp' + 0xf0#64) 32 ∗
         ptsToUninit (sp' + 0x118#64) 8 ∗ ptsToUninit (sp' + 0x150#64) 112 ∗
         ptsToUninit (sp' + 0x1e0#64) 384 ∗ ptsToUninit (sp' + 0x360#64) 16 ∗ ptsToUninit (sp' + 0x370#64) 384 ∗
         ptsToUninit (sp' + 0x4f0#64) 24 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗ ptsToUninit (sp' + 0x538#64) 8 ∗
         ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full (leBytes32 0#32) ∗
         PolySliceOwn m.Block (selfPtr + 8#64) .full (pointsToPolysVal pts) ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         m.Heap (physAvail - (16 * mallocPhysCost 2 + interpListPhys pts))
                (slotsAvail - (16 * mallocSlotsCost 2 + interpListSlots pts)) ∗
         frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x264)
      (ctx ∗ regsOwn rb ∗ StackBelow sp' subCap ∗
       ptsToUninit (sp' + 0x0c#64) 4 ∗ ptsToUninit (sp' + 0x10#64) 24 ∗ ptsToUninit (sp' + 0x28#64) 8 ∗
       ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
       ptsToUninit (sp' + 0x48#64) 24 ∗ ptsToU128 (sp' + 0x60#64) .full 0x00000000000000010000000000000000#128 ∗
       ptsToUninit (sp' + 0x80#64) 8 ∗ ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
       ptsTo (sp' + 0x90#64) dq90 bs90 ∗ ptsToUninit (sp' + 0xc0#64) 8 ∗
       ptsToU64 (sp' + 0xc8#64) .full (BitVec.ofNat 64 i) ∗ OnesSimdSlots sp' ∗
       ptsToUninit (sp' + 0x118#64) 8 ∗ ptsToUninit (sp' + 0x150#64) 112 ∗
       ptsToUninit (sp' + 0x1e0#64) 384 ∗ ptsToUninit (sp' + 0x360#64) 16 ∗ ptsToUninit (sp' + 0x370#64) 384 ∗
       ptsToUninit (sp' + 0x4f0#64) 24 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗ ptsToUninit (sp' + 0x538#64) 8 ∗
       ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
       PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
       m.Heap physAvail slotsAvail ∗ frameR) postGoal := by
  have hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have hdrop_ctx : ctx ⊢ SpqrDropCodeCtx pl :=
    Entails.trans hctx (by unfold SpqrPolyNextChunkCodeCtx; sep_cancel)
  have hcode_drop16 : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl :=
    Entails.trans hdrop_ctx (by unfold SpqrDropCodeCtx; sep_cancel)
  have _v_13d8 := hpl.ven_next_chunk 0x13d8 (by decide)
  have _v_13e0 := hpl.ven_next_chunk 0x13e0 (by decide)
  have _v_13fc := hpl.ven_next_chunk 0x13fc (by decide)
  have hstk_alloc := stackBelow_join_lower (sp' := sp') (need := allocSN) (cap := subCap) (by omega)
  have h150_init :
      ptsToUninit (sp' + 0x150#64) 112 =
        (ptsToUninit (sp' + 0x150#64) 32 ∗ ptsToUninit (sp' + 0x170#64) 72 ∗ ptsToUninit (sp' + 0x1b8#64) 8) := by
    rw [show (112 : Nat) = 32 + (72 + 8) from rfl,
        ptsToUninit_add (by decide), bv_add_ofNat_add sp' 0x150 32,
        ptsToUninit_add (by decide), bv_add_ofNat_add sp' 0x170 72]
  have h370_split :
      ptsToUninit (sp' + 0x370#64) 384 = (ptsToUninit (sp' + 0x370#64) 24 ∗ ptsToUninit (sp' + 0x388#64) 360) := by
    rw [show (384 : Nat) = 24 + 360 from rfl, ptsToUninit_add (by decide), bv_add_ofNat_add sp' 0x370 24]
  let initFrame : SepProp :=
    LowerStack sp' allocSN subCap ∗ ptsToUninit (sp' + 0x0c#64) 4 ∗ ptsToUninit (sp' + 0x28#64) 8 ∗
    ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
    ptsToUninit (sp' + 0x48#64) 24 ∗ ptsToUninit (sp' + 0x80#64) 8 ∗
    ptsTo (sp' + 0x90#64) dq90 bs90 ∗ ptsToUninit (sp' + 0xc0#64) 8 ∗
    ptsToU64 (sp' + 0xc8#64) .full (BitVec.ofNat 64 i) ∗ OnesSimdSlots sp' ∗
    ptsToUninit (sp' + 0x118#64) 8 ∗ ptsToUninit (sp' + 0x150#64) 32 ∗ ptsToUninit (sp' + 0x1b8#64) 8 ∗
    ptsToUninit (sp' + 0x360#64) 16 ∗ ptsToUninit (sp' + 0x370#64) 24 ∗ ptsToUninit (sp' + 0x388#64) 360 ∗
    ptsToUninit (sp' + 0x4f0#64) 24 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗ ptsToUninit (sp' + 0x538#64) 8 ∗
    ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
    PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ frameR
  rw [← hstk_alloc, h150_init, h370_split]
  refine reaches_perm_from_2nd
    (next_chunk_init_polys16 m sp' selfPtr sretPtr idx16
      physAvail slotsAvail allocSN deallocSN reallocSN
      initFrame rb postGoal hpl hcode hdeps hsp_align hsp_bnd
      (by omega) (by omega) hsp_c hx24 hx25 hx26
      (fun rb_i hsp_i hx29_i hx14_i hx19_i hx25_i hx27_i hv4_i hv9_i hv10_i hd11_i => ?_))
    (by dsimp only [initFrame]; sep_perm)
  dsimp only [initFrame]
  have hv4_pack : (0x00080008000800080008000800080008#128 : BitVec 128) =
      pack8h 8#16 8#16 8#16 8#16 8#16 8#16 8#16 8#16 := by decide
  let loop16Frame : SepProp :=
    ptsToU64 (sp' + 0x10#64) .full idx16 ∗
    ptsToU64 (sp' + 0x18#64) .full sretPtr ∗
    ptsToU64 (sp' + 0x20#64) .full selfPtr ∗
    ptsToU128 (sp' + 0x60#64) .full 0x00000000000000010000000000000000#128 ∗
    ptsToU64 (sp' + 0xc8#64) .full (BitVec.ofNat 64 i) ∗
    ptsToUninit (sp' + 0x388#64) 360 ∗
    ptsToU32 selfPtr .full 0#32 ∗
    ptsTo (selfPtr + 4#64) .full pad0 ∗
    frameR
  refine reaches_perm_from_2nd
    (next_chunk_points_to_polys_16 (m := m) (subCap := subCap) hpl hctx hdeps hcpu
      sp' selfPtr dq90 bs90 pts rb0 postGoal
      hpts_len hn_max hbs90 hsp_align hsp_bnd hsubCap hx29_0
      16 0 (physAvail - 16 * mallocPhysCost 2) (slotsAvail - 16 * mallocSlotsCost 2)
      loop16Frame rb_i
      (by decide) (Nat.zero_add 16)
      (by dsimp only [List.drop]; omega) (by dsimp only [List.drop]; omega)
      hsp_i (hx29_i.trans hx29) hx14_i hx19_i hx25_i hx27_i
      (hv4_i.trans hv4_pack) (hv9_i.trans hv9) (hv10_i.trans hv10) (hd11_i.trans hd11)
      (fun rb_p hsp_p hx29_p hx19_p hx27_p hd11_p => ?_))
    (by rw [h150_init]
        dsimp only [loop16Frame, List.take, List.map, PolySliceOwn]
        simp only [Nat.mul_zero, BitVec.add_zero, emp_sepConj]
        sep_perm)
  dsimp only [loop16Frame, List.drop]
  let physEnd := physAvail - (16 * mallocPhysCost 2 + interpListPhys pts)
  let slotsEnd := slotsAvail - (16 * mallocSlotsCost 2 + interpListSlots pts)
  have hp_end : physAvail - 16 * mallocPhysCost 2 - interpListPhys pts = physEnd := Nat.sub_sub _ _ _
  have hs_end : slotsAvail - 16 * mallocSlotsCost 2 - interpListSlots pts = slotsEnd := Nat.sub_sub _ _ _
  rw [hp_end, hs_end]
  have hp16_len : (pointsToPolysVal pts).length = 16 := by
    unfold pointsToPolysVal; rw [List.length_map, hpts_len]
  have hrel : Relocatable 384 (fun p => PolySliceOwn m.Block p .full (pointsToPolysVal pts)) := by
    simpa [hp16_len] using relocatable_polySliceOwn m.Block (pointsToPolysVal pts)
  have h1e0_bnd : (sp' + 0x1e0#64).toNat + 384 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x1e0#64 : BitVec 64).toNat = 0x1e0 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have h370_bnd : (sp' + 0x370#64).toNat + 384 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x370#64 : BitVec 64).toNat = 0x370 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hself8_bnd : (selfPtr + 8#64).toNat + 384 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hrb_p : rb_p = { rb_p with
        sp := sp', x19 := selfPtr + 8#64, x27 := 24#64, x29 := sp' + 0x550#64 } := by
    have hx29' := hx29_p.trans hx29_0
    cases rb_p; dsimp only at hsp_p hx19_p hx27_p hx29'
    subst hsp_p hx19_p hx27_p hx29'; rfl
  rw [hrb_p] at hd11_p ⊢; clear hrb_p
  let tail_13cc : SepProp :=
    ptsToUninit (sp' + 0x0c#64) 4 ∗ ptsToU64 (sp' + 0x10#64) .full idx16 ∗
    ptsToU64 (sp' + 0x18#64) .full sretPtr ∗ ptsToU64 (sp' + 0x20#64) .full selfPtr ∗
    ptsToUninit (sp' + 0x28#64) 8 ∗
    ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
    ptsToUninit (sp' + 0x48#64) 24 ∗ ptsToU128 (sp' + 0x60#64) .full 0x00000000000000010000000000000000#128 ∗
    ptsToUninit (sp' + 0x80#64) 8 ∗ ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
    ptsTo (sp' + 0x90#64) dq90 bs90 ∗ ptsToUninit (sp' + 0xc0#64) 8 ∗
    ptsToU64 (sp' + 0xc8#64) .full (BitVec.ofNat 64 i) ∗ OnesSimdSlots sp' ∗
    ptsToUninit (sp' + 0x118#64) 8 ∗ ptsToUninit (sp' + 0x150#64) 112 ∗ ptsToUninit (sp' + 0x360#64) 16 ∗
    ptsToUninit (sp' + 0x4f0#64) 24 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗ ptsToUninit (sp' + 0x538#64) 8 ∗
    ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0 ∗
    PointSliceOwn m.Block (selfPtr + 8#64) .full pts ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
    m.Heap physEnd slotsEnd ∗ frameR
  refine reaches_perm_from_2nd ?_
    (by dsimp only [tail_13cc]; rw [← hstk_alloc, h370_split]; sep_perm :
      _ ⊢ StackBelow sp' subCap ∗ ptsToUninit (sp' + 0x370#64) 384 ∗
          PolySliceOwn m.Block (sp' + 0x1e0#64) .full (pointsToPolysVal pts) ∗ tail_13cc)
  refine reaches_reloc_5th hrel h1e0_bnd fun bs384 H_polys hbs384 hrec => ?_
  dsimp only [tail_13cc]
  sym_steps to 0x13d8
  have _hmc1 : bs384.length = (0x180#64 : BitVec 64).toNat ∧
      (sp' + 0x370#64).toNat + (0x180#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      (sp' + 0x1e0#64).toNat + (0x180#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    ⟨hbs384, h370_bnd, h1e0_bnd⟩
  sym_call (hdeps.memcpy_ok .full bs384)
  have hcs1 := ‹CalleeSavedPreserved _ _›
  sym_steps to 0x13e0
  rw [pointSliceOwn_eq_flatVecSliceOwn]
  have _hdrop_sn : 32 + deallocSN ≤ subCap := by omega
  have _hdrop_p : selfPtr + 8#64 = selfPtr + 8#64 ∧
      (selfPtr + 8#64).toNat + 384 ≤ 2 ^ 64 ∧
      (pts.map fun p => gf16ListLeBytes p.value).length = 16 :=
    ⟨rfl, hself8_bnd, by rw [List.length_map, hpts_len]⟩
  sym_call (drop_glue_poly16_atom_ok m (selfPtr + 8#64)
    (pts.map fun p => gf16ListLeBytes p.value) physEnd slotsEnd deallocSN
    hpl.drop hcode_drop16 hdeps.dealloc_ok)
  have hcs2 := ‹CalleeSavedPreserved _ _›
  have hd384 (addr : BitVec 64) : ptsTo addr .full bs384 ⊢ |==> ptsToUninit addr 384 := by
    rw [← hbs384]; exact ptsTo_uninit_of_full addr bs384
  have hd_pre_13f8 :
      ((ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0) ∗
       ptsTo (sp' + 0x1e0#64) .full bs384) ⊢
      |==> (ptsToUninit selfPtr 8 ∗ ptsToUninit (sp' + 0x1e0#64) 384) :=
    Entails.trans
      (sepConj_mono
        (pair_u32_pad4_to_uninit8 selfPtr 0#32 pad0 hpad0 (by omega))
        (hd384 (sp' + 0x1e0#64)))
      (bupd_sepConj _ _)
  let keep_13e4 : SepProp :=
    StackBelow sp' subCap ∗ ptsTo (sp' + 0x370#64) .full bs384 ∗
    ptsToUninit (selfPtr + 8#64) 384 ∗ H_polys ∗
    ptsToUninit (sp' + 0x0c#64) 4 ∗ ptsToU64 (sp' + 0x10#64) .full idx16 ∗
    ptsToU64 (sp' + 0x18#64) .full sretPtr ∗ ptsToU64 (sp' + 0x20#64) .full selfPtr ∗
    ptsToUninit (sp' + 0x28#64) 8 ∗
    ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
    ptsToUninit (sp' + 0x48#64) 24 ∗ ptsToU128 (sp' + 0x60#64) .full 0x00000000000000010000000000000000#128 ∗
    ptsToUninit (sp' + 0x80#64) 8 ∗ ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
    ptsTo (sp' + 0x90#64) dq90 bs90 ∗ ptsToUninit (sp' + 0xc0#64) 8 ∗
    ptsToU64 (sp' + 0xc8#64) .full (BitVec.ofNat 64 i) ∗ OnesSimdSlots sp' ∗
    ptsToUninit (sp' + 0x118#64) 8 ∗ ptsToUninit (sp' + 0x150#64) 112 ∗ ptsToUninit (sp' + 0x360#64) 16 ∗
    ptsToUninit (sp' + 0x4f0#64) 24 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗ ptsToUninit (sp' + 0x538#64) 8 ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
    m.Heap physEnd slotsEnd ∗ frameR
  refine reaches_bupd_from_2nd
    (Q_rest := (ptsToUninit selfPtr 8 ∗ ptsToUninit (sp' + 0x1e0#64) 384) ∗ keep_13e4) ?_
    (Entails.trans (by dsimp only [keep_13e4]; sep_cancel :
        _ ⊢ ((ptsToU32 selfPtr .full 0#32 ∗ ptsTo (selfPtr + 4#64) .full pad0) ∗
             ptsTo (sp' + 0x1e0#64) .full bs384) ∗ keep_13e4)
      (Entails.trans (sepConj_mono hd_pre_13f8 Entails.rfl) (bupd_frame_r _ _)))
  dsimp only [keep_13e4]
  sym_steps to 0x13fc
  have _hmc2 : bs384.length = (0x180#64 : BitVec 64).toNat ∧
      (selfPtr + 8#64).toNat + (0x180#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      (sp' + 0x370#64).toNat + (0x180#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    ⟨hbs384, hself8_bnd, h370_bnd⟩
  sym_call (hdeps.memcpy_ok .full bs384)
  have hcs3 := ‹CalleeSavedPreserved _ _›
  have hrec_self := hrec (selfPtr + 8#64) hself8_bnd
  sep_rw [hrec_self]
  have hself_tag :
      ptsTo selfPtr .full (leBytes64 1#64) =
        (ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full (leBytes32 0#32)) := by
    have h64 : leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 := by decide
    rw [h64, ptsTo_append (by change 4 + 4 ≤ 2 ^ 64; decide)]; rfl
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl, hself_tag]
  have h10_pair :
      (ptsToU64 (sp' + 0x10#64) .full idx16 ∗ ptsToU64 (sp' + 0x18#64) .full sretPtr) =
      ptsTo (sp' + 0x10#64) .full (leBytes64 idx16 ++ leBytes64 sretPtr) := by
    rw [← bv_add_ofNat_add sp' 0x10 8, ← ptsTo_u64_pair]
  let tail_1400 : SepProp :=
    StackBelow sp' subCap ∗ ptsTo (sp' + 0x10#64) .full (leBytes64 idx16 ++ leBytes64 sretPtr) ∗
    ptsToU64 (sp' + 0x20#64) .full selfPtr ∗ ptsToU64 (sp' + 0xc8#64) .full (BitVec.ofNat 64 i) ∗
    ptsTo (sp' + 0x370#64) .full bs384 ∗ ptsToUninit (sp' + 0x0c#64) 4 ∗ ptsToUninit (sp' + 0x28#64) 8 ∗
    ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
    ptsToUninit (sp' + 0x48#64) 24 ∗ ptsToU128 (sp' + 0x60#64) .full 0x00000000000000010000000000000000#128 ∗
    ptsToUninit (sp' + 0x80#64) 8 ∗ ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
    ptsTo (sp' + 0x90#64) dq90 bs90 ∗ ptsToUninit (sp' + 0xc0#64) 8 ∗ ptsToUninit (sp' + 0x118#64) 8 ∗
    ptsToUninit (sp' + 0x150#64) 112 ∗ ptsToUninit (sp' + 0x1e0#64) 384 ∗ ptsToUninit (sp' + 0x360#64) 16 ∗
    ptsToUninit (sp' + 0x4f0#64) 24 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗ ptsToUninit (sp' + 0x538#64) 8 ∗
    ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full (leBytes32 0#32) ∗
    PolySliceOwn m.Block (selfPtr + 8#64) .full (pointsToPolysVal pts) ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
    m.Heap physEnd slotsEnd ∗ frameR
  refine Reaches.mono_pre
    (by dsimp only [tail_1400]; rw [← h10_pair]; sep_cancel :
      _ ⊢ ctx ∗ regsOwn _ ∗ OnesSimdSlots sp' ∗ tail_1400) ?_
  refine reaches_unpack_onesSimd fun q_d0 q_f0 => ?_
  dsimp only [tail_1400]
  sym_steps to 0x1b8
  have hd_10_24 :
      (ptsTo (sp' + 0x10#64) .full (leBytes64 idx16 ++ leBytes64 sretPtr) ∗
       ptsToU64 (sp' + 0x20#64) .full selfPtr) ⊢
      |==> ptsToUninit (sp' + 0x10#64) 24 := by
    rw [show (24 : Nat) = 16 + 8 from rfl,
        ptsToUninit_add (by decide), bv_add_ofNat_add sp' 0x10 16]
    exact Entails.trans
      (sepConj_mono (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _))
      (bupd_sepConj _ _)
  have hd_simd :
      (ptsTo (sp' + 0xd0#64) .full
         (leBytes128 q_d0 ++ leBytes128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)) ∗
       ptsTo (sp' + 0xf0#64) .full
         (leBytes128 q_f0 ++ leBytes128 (pack4h 1#16 1#16 1#16 1#16))) ⊢
      |==> (ptsToUninit (sp' + 0xd0#64) 32 ∗ ptsToUninit (sp' + 0xf0#64) 32) :=
    Entails.trans
      (sepConj_mono (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _))
      (bupd_sepConj _ _)
  have hd_all :
      ((ptsTo (sp' + 0x10#64) .full (leBytes64 idx16 ++ leBytes64 sretPtr) ∗
        ptsToU64 (sp' + 0x20#64) .full selfPtr) ∗
       (ptsTo (sp' + 0xd0#64) .full
          (leBytes128 q_d0 ++ leBytes128 (pack8h 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16)) ∗
        ptsTo (sp' + 0xf0#64) .full
          (leBytes128 q_f0 ++ leBytes128 (pack4h 1#16 1#16 1#16 1#16))) ∗
       ptsTo (sp' + 0x370#64) .full bs384) ⊢
      |==> (ptsToUninit (sp' + 0x10#64) 24 ∗
            (ptsToUninit (sp' + 0xd0#64) 32 ∗ ptsToUninit (sp' + 0xf0#64) 32) ∗
            ptsToUninit (sp' + 0x370#64) 384) :=
    Entails.trans
      (sepConj_mono hd_10_24 (sepConj_mono hd_simd (hd384 (sp' + 0x370#64))))
      (Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) (bupd_sepConj _ _))
  let keep_1b8 : SepProp :=
    StackBelow sp' subCap ∗ ptsToUninit (sp' + 0x0c#64) 4 ∗ ptsToUninit (sp' + 0x28#64) 8 ∗
    ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
    ptsToUninit (sp' + 0x48#64) 24 ∗ ptsToU128 (sp' + 0x60#64) .full 0x00000000000000010000000000000000#128 ∗
    ptsToUninit (sp' + 0x80#64) 8 ∗ ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
    ptsTo (sp' + 0x90#64) dq90 bs90 ∗ ptsToUninit (sp' + 0xc0#64) 8 ∗
    ptsToU64 (sp' + 0xc8#64) .full (BitVec.ofNat 64 i) ∗
    ptsToUninit (sp' + 0x118#64) 8 ∗ ptsToUninit (sp' + 0x150#64) 112 ∗
    ptsToUninit (sp' + 0x1e0#64) 384 ∗ ptsToUninit (sp' + 0x360#64) 16 ∗
    ptsToUninit (sp' + 0x4f0#64) 24 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗ ptsToUninit (sp' + 0x538#64) 8 ∗
    ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full (leBytes32 0#32) ∗
    PolySliceOwn m.Block (selfPtr + 8#64) .full (pointsToPolysVal pts) ∗
    ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
    m.Heap physEnd slotsEnd ∗ frameR
  refine reaches_bupd_from_2nd
    (Q_rest := (ptsToUninit (sp' + 0x10#64) 24 ∗
                (ptsToUninit (sp' + 0xd0#64) 32 ∗ ptsToUninit (sp' + 0xf0#64) 32) ∗
                ptsToUninit (sp' + 0x370#64) 384) ∗ keep_1b8)
    ?_
    (Entails.trans (by dsimp only [keep_1b8]; sep_perm : _ ⊢ _ ∗ keep_1b8)
      (Entails.trans (sepConj_mono hd_all Entails.rfl) (bupd_frame_r _ _)))
  dsimp only [keep_1b8, physEnd, slotsEnd]
  refine Reaches.mono_pre
    (by sep_cancel :
      _ ⊢ ctx ∗ regsOwn _ ∗ StackBelow sp' subCap ∗
          ptsToUninit (sp' + 0x0c#64) 4 ∗ ptsToUninit (sp' + 0x10#64) 24 ∗ ptsToUninit (sp' + 0x28#64) 8 ∗
          ptsToU128 (sp' + 0x30#64) .full (pack8h 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16) ∗
          ptsToUninit (sp' + 0x48#64) 24 ∗ ptsToU128 (sp' + 0x60#64) .full 0x00000000000000010000000000000000#128 ∗
          ptsToUninit (sp' + 0x80#64) 8 ∗ ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
          ptsTo (sp' + 0x90#64) dq90 bs90 ∗ ptsToUninit (sp' + 0xc0#64) 8 ∗
          ptsToU64 (sp' + 0xc8#64) .full (BitVec.ofNat 64 i) ∗
          ptsToUninit (sp' + 0xd0#64) 32 ∗ ptsToUninit (sp' + 0xf0#64) 32 ∗
          ptsToUninit (sp' + 0x118#64) 8 ∗ ptsToUninit (sp' + 0x150#64) 112 ∗
          ptsToUninit (sp' + 0x1e0#64) 384 ∗ ptsToUninit (sp' + 0x360#64) 16 ∗ ptsToUninit (sp' + 0x370#64) 384 ∗
          ptsToUninit (sp' + 0x4f0#64) 24 ∗ ptsToUninit (sp' + 0x510#64) 8 ∗ ptsToUninit (sp' + 0x538#64) 8 ∗
          ptsToU32 selfPtr .full 1#32 ∗ ptsTo (selfPtr + 4#64) .full (leBytes32 0#32) ∗
          PolySliceOwn m.Block (selfPtr + 8#64) .full (pointsToPolysVal pts) ∗
          ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
          m.Heap (physAvail - (16 * mallocPhysCost 2 + interpListPhys pts))
                 (slotsAvail - (16 * mallocSlotsCost 2 + interpListSlots pts)) ∗
          frameR) ?_
  exact hk _ rfl hx29_0.symm rfl rfl rfl rfl rfl rfl rfl rfl
    ((d11To15_of_cs hcs3).trans ((d11To15_of_cs hcs2).trans ((d11To15_of_cs hcs1).trans hd11_p)))

/-! ## 3. Saved Callee-Saved Frame & Shared Epilogue (`0x141c .. 0x1470`) -/

/-- Callee-saved register spill slots `[sp0 + 0x530 .. 0x538]` and `[sp0 + 0x540 .. 0x5b0]`
(`sp0 = rb0.sp - 0x5b0#64`). -/
@[expose] def SavedRegsNextChunk (rb0 : MachineRegs) (sp0 : BitVec 64) : SepProp :=
  ptsToU64 (sp0 + 0x530#64) .full (rb0.simd.v10.truncate 64) ∗
  ptsTo (sp0 + 0x540#64) .full
    (leBytes64 (rb0.simd.v9.truncate 64) ++ leBytes64 (rb0.simd.v8.truncate 64)) ∗
  ptsTo (sp0 + 0x550#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp0 + 0x560#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (sp0 + 0x570#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (sp0 + 0x580#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (sp0 + 0x590#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (sp0 + 0x5a0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

/-- Standard `AbiCallOk.of_exact_stack` postcondition predicate for `polyEncoderNextChunkAtom`. -/
@[expose] def AbiPostGoal (rb0 : MachineRegs) (stackTotal : Nat) (postSep : SepProp) :
    BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp stackTotal ∗ postSep

set_option maxHeartbeats 600000 in
/-- Shared epilogue (`0x141c .. 0x1470`) reached by both `.polys` (`0x0088`) and `.points` (`0x01ac`):
writes `ChunkOwn` to `sretPtr`, frees the 32-byte temporary `outVecPtr` buffer, increments
`self.idx` at `selfPtr + 0x188#64`, restores `x19..x30` and `d8..d10`, frees the `0x5b0` stack
frame, and returns to `rb0.x30`. -/
theorem next_chunk_epilogue_141c [SepPersistent ctx]
    {allocSN deallocSN reallocSN stackRem : Nat}
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (rb0 rb_cur : MachineRegs)
    (selfPtr sretPtr outVecPtr : BitVec 64)
    (encIdx : BitVec 32) (chunk : Chunk)
    (physCur slotsCur physFloor slotsFloor : Nat)
    (postRest postGoalSep : SepProp)
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x5b0 ≤ rb0.sp.toNat)
    (hst_dealloc : deallocSN ≤ stackRem)
    (hout_ne : outVecPtr ≠ 0#64)
    (hphys_fl : physFloor ≤ physCur) (hslots_fl : slotsFloor ≤ slotsCur)
    (hsp_cur : rb_cur.sp = rb0.sp - 0x5b0#64)
    (hx20 : rb_cur.x20 = 0x20#64)
    (hx24 : rb_cur.x24 = selfPtr)
    (hx25 : rb_cur.x25 = sretPtr)
    (hx26 : rb_cur.x26.truncate 16 = chunk.index)
    (hd11 : d11Only rb_cur = d11Only rb0)
    (hpost :
      (ChunkOwn sretPtr .full chunk ∗
       ptsToU32 (selfPtr + 0x188#64) .full (encIdx + 1#32) ∗
       m.Heap physFloor slotsFloor ∗
       postRest) ⊢ postGoalSep) :
    let sp' := rb0.sp - 0x5b0#64
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x141c)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow sp' stackRem ∗
       ptsToUninit sp' 0x1c8 ∗
       ptsToU64 (sp' + 0x1c8#64) .full 0x20#64 ∗
       ptsToU64 (sp' + 0x1d0#64) .full outVecPtr ∗
       ptsToU64 (sp' + 0x1d8#64) .full 0x20#64 ∗
       ptsToUninit (sp' + 0x1e0#64) 0x350 ∗
       ptsToUninit (sp' + 0x538#64) 8 ∗
       SavedRegsNextChunk rb0 sp' ∗
       ptsTo outVecPtr .full chunk.data.toList ∗
       m.Block outVecPtr 32 ∗
       ptsToUninit sretPtr 0x22 ∗
       ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
       m.Heap physCur slotsCur ∗
       postRest)
      (AbiPostGoal rb0 (0x5b0 + stackRem) postGoalSep) := by
  intro sp'
  have _v_143c := hpl.ven_next_chunk 0x143c (by decide)
  have hsp'_toNat : sp'.toNat = rb0.sp.toNat - 0x5b0 := by
    dsimp only [sp']; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have _hsp'_align : sp'.toNat % 16 = 0 := by omega
  have _hsp'_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have _hsp80_al : ((rb0.sp - 0x5b0#64) + 0x530#64).toNat % 16 = 0 := by
    have heq : (rb0.sp - 0x5b0#64) + 0x530#64 = rb0.sp - 0x80#64 := by
      rw [BitVec.sub_eq_add_neg rb0.sp 0x5b0#64, BitVec.add_assoc,
          show (-0x5b0#64 : BitVec 64) + 0x530#64 = -0x80#64 by decide, ← BitVec.sub_eq_add_neg]
    have h80 : (0x80#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; change 0x80 ≤ rb0.sp.toNat; omega
    rw [heq, BitVec.toNat_sub_of_le h80]; change (rb0.sp.toNat - 0x80) % 16 = 0; omega
  refine Reaches.assert_pure (φ := sretPtr.toNat + 0x22 ≤ USER_VA_LIMIT)
    (Entails.trans (by sep_cancel : _ ⊢ ptsToUninit sretPtr 0x22)
      (ptsToUninit_va_bound (by decide : 0 < 0x22))) fun hsret_va => ?_
  have hsret_bnd : sretPtr.toNat + 0x22 ≤ 2 ^ 64 :=
    Nat.le_trans hsret_va (by decide : USER_VA_LIMIT ≤ 2 ^ 64)
  have hsret_split :
      ptsToUninit sretPtr 0x22 = (ptsToUninit sretPtr 32 ∗ ptsToUninit (sretPtr + 0x20#64) 2) := by
    simpa using ptsToUninit_add (addr := sretPtr) (m := 32) (n := 2) (by decide)
  have h1c8_pair :
      (ptsToU64 (sp' + 0x1c8#64) .full 0x20#64 ∗ ptsToU64 (sp' + 0x1d0#64) .full outVecPtr) =
      ptsTo (sp' + 0x1c8#64) .full (leBytes64 0x20#64 ++ leBytes64 outVecPtr) := by
    rw [← bv_add_ofNat_add sp' 0x1c8 8, ← ptsTo_u64_pair]
  set dataBs := chunk.data.toList
  have hdata32 : dataBs.length = 32 := chunk.data.2
  have hdata_pair := bytes32_eq_pair128 hdata32
  have hrb_cur : rb_cur = { rb_cur with
        sp := sp', x20 := 0x20#64, x24 := selfPtr, x25 := sretPtr } := by
    cases rb_cur; dsimp only at hsp_cur hx20 hx24 hx25
    subst hsp_cur hx20 hx24 hx25; rfl
  rw [hrb_cur] at hx26 hd11 ⊢; clear hrb_cur
  rw [hsret_split]
  refine reaches_perm_from_2nd ?_
    (by rw [← h1c8_pair]; sep_perm :
      _ ⊢ StackBelow sp' stackRem ∗
          ptsTo (sp' + 0x1c8#64) .full (leBytes64 0x20#64 ++ leBytes64 outVecPtr) ∗
          ptsTo outVecPtr .full dataBs ∗
          ptsToUninit sretPtr 32 ∗ ptsToUninit (sretPtr + 0x20#64) 2 ∗
          (ptsToUninit sp' 0x1c8 ∗ ptsToU64 (sp' + 0x1d8#64) .full 0x20#64 ∗
           ptsToUninit (sp' + 0x1e0#64) 0x350 ∗ ptsToUninit (sp' + 0x538#64) 8 ∗
           SavedRegsNextChunk rb0 sp' ∗ m.Block outVecPtr 32 ∗
           ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗ m.Heap physCur slotsCur ∗ postRest))
  conv => arg 3; rw [hdata_pair]
  sym_steps to 0x143c
  conv => arg 3; simp only [← hdata_pair]
  have hu16_idx :
      ptsTo (sretPtr + 0x20#64) .full (leBytes16 (rb_cur.x26.truncate 16)) =
        ptsToU16 (sretPtr + 0x20#64) .full chunk.index := by
    rw [hx26]; rfl
  rw [hu16_idx]
  have hpack_chunk :
      (ptsTo sretPtr .full dataBs ∗ ptsToU16 (sretPtr + 0x20#64) .full chunk.index) ⊢
        ChunkOwn sretPtr .full chunk := by
    unfold ChunkOwn
    exact pure_sepConj_intro_left hsret_bnd (by dsimp only [dataBs]; sep_cancel)
  have hd_out : ptsTo outVecPtr .full dataBs ⊢ |==> ptsToUninit outVecPtr 32 := by
    rw [← hdata32]; exact ptsTo_uninit_of_full outVecPtr dataBs
  let keep_143c : SepProp :=
    StackBelow sp' stackRem ∗ m.Block outVecPtr 32 ∗ m.Heap physCur slotsCur ∗
    ChunkOwn sretPtr .full chunk ∗ ptsToU32 (selfPtr + 0x188#64) .full encIdx ∗
    ptsToUninit sp' 0x1c8 ∗ ptsTo (sp' + 0x1c8#64) .full (leBytes64 0x20#64 ++ leBytes64 outVecPtr) ∗
    ptsToU64 (sp' + 0x1d8#64) .full 0x20#64 ∗ ptsToUninit (sp' + 0x1e0#64) 0x350 ∗
    ptsToUninit (sp' + 0x538#64) 8 ∗ SavedRegsNextChunk rb0 sp' ∗ postRest
  refine reaches_bupd_from_2nd
    (Q_rest := ptsToUninit outVecPtr 32 ∗ keep_143c) ?_
    (Entails.trans
      (by sep_rw [hpack_chunk]; dsimp only [keep_143c]; sep_perm :
        _ ⊢ ptsTo outVecPtr .full dataBs ∗ keep_143c)
      (Entails.trans (sepConj_mono hd_out Entails.rfl) (bupd_frame_r _ _)))
  dsimp only [keep_143c]
  have _h32 : (0x20#64 : BitVec 64).toNat = 32 := rfl
  sym_call (hdeps.dealloc_ok outVecPtr 32 physCur slotsCur)
  have hcs_d := ‹CalleeSavedPreserved _ _›
  have hheap_fl := m.Heap_mono
    (phys := physCur + freePhysRefund 32) (phys' := physFloor)
    (slots := slotsCur) (slots' := slotsFloor)
    (by omega) hslots_fl
  sep_rw [hheap_fl]
  have hd11_all := (d11Only_of_cs hcs_d).trans hd11
  have _hd11 := congrArg (fun x => x.1) hd11_all
  have _hd12 := congrArg (fun x => x.2.1) hd11_all
  have _hd13 := congrArg (fun x => x.2.2.1) hd11_all
  have _hd14 := congrArg (fun x => x.2.2.2.1) hd11_all
  have _hd15 := congrArg (fun x => x.2.2.2.2) hd11_all
  dsimp only [sp', SavedRegsNextChunk, AbiPostGoal] at hcs_d ⊢
  sym_steps to 0x1470
  sym_stack_free
  rw [Nat.add_comm stackRem 0x5b0]
  unfold AbiPostGoal
  sym_ret
  exact Entails.trans (Entails.trans (by sep_cancel) hpost) (bupd_intro postGoalSep)

end Tail

end LibsignalBinary.Proofs.Spqr.PolyNextChunkTail
