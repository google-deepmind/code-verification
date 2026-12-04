/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7b
import GeneratedLean.ProtocolAtoms

/-!
# `P035` (`SignalMessage::try_from`) Final Clone, `SignalMessage` Assembly, & `rk` Drop (`CodecsWireMsg7e`)

Proves `PqReadyOwn`, `AddrReadyOwn`, `SmPkScratchOwn`, and the `+0x6e8..+0x774 -> +0x6bc/+0x450`
`Box::<[u8]>::try_clone_from_ref_in` + 120-byte `SignalMessageOwn` assembly + `ratchet_key`
deallocation tail for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg7e

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add Reaches
  sepConj_assoc sepConj_mono_left
  sepExists sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (PublicKey SignalMessage)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCodecsCtx ProtocolRatchetPqxdhCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn OptBoxSliceOwn RustVecU8Own PublicKeyAt SignalMessageOwn
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  BoxSliceRetOwn rustBoxSliceOwn_of_ret
  boxSliceTryCloneSpec_frameX16 boxSliceTryCloneSpec_frameX30
  box_slice_try_clone_ratchet_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (bytesMergeStepPhys)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  mallocPhysCost_le_stepPhys mallocSlotsCost_le_32
  SmCalleeSavedArea Simd9To15Eq smSubStackNeed smTryFromStackNeed
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (
  reaches_forget_any reaches_materialize_any
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (
  smTryFromAtom add_off_bd reaches_with_regs reaches_sep_pure
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a (
  w64_pair_0 w64_pair_8 OptVecHeapOwn CleanupVecOwn
  repack_rustVecU8_from_heapOwn pack_rustVecU8_empty sm_epilogue_at_450
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7b (
  sm_post_stack_bounds simd9To15_after_sym_call simd9To15_of_eq
  reaches_merge_uninit reaches_forget_u64 reaches_forget_u32
  reaches_cleanup_elim rk_capW_zero_of_none_or_zero bv64_ne_zero_of_pos
  sm_dealloc_at_6bc
)

attribute [local simp]
  boxSliceTryCloneSpec_frameX16 boxSliceTryCloneSpec_frameX30

attribute [local irreducible] smSubStackNeed smTryFromStackNeed

/-! ## 1. `PqReadyOwn`, `AddrReadyOwn`, `SmPkScratchOwn`, & 32-Byte Slice Normalizers -/

/-- Unified heap resource for `pq_ratchet = pOut.pqRatchet.getD []` after `+0x5b4..+0x5d4`. -/
@[expose] def PqReadyOwn (block : BitVec 64 → Nat → SepProp)
    (capW ptrW lenW : BitVec 64) (pqBs : List (BitVec 8)) : SepProp :=
  (⌜capW = 0#64 ∧ ptrW = 1#64 ∧ lenW = 0#64 ∧ pqBs = []⌝ ∗ emp) ∨ₛ
  (⌜lenW = BitVec.ofNat 64 pqBs.length⌝ ∗ OptVecHeapOwn block capW ptrW (some pqBs))

theorem pack_pqReady_to_vec (block : BitVec 64 → Nat → SepProp)
    {hdr capW ptrW lenW : BitVec 64} {pqBs : List (BitVec 8)}
    (hhdr : hdr.toNat + 24 ≤ 2 ^ 64) :
    (PqReadyOwn block capW ptrW lenW pqBs ∗
      ptsToU64 hdr .full capW ∗ ptsToU64 (hdr + 8#64) .full ptrW ∗
      ptsToU64 (hdr + 16#64) .full lenW) ⊢
      RustVecU8Own block hdr .full pqBs := by
  unfold PqReadyOwn
  rw [Carbon.sepOr_sepConj_left]
  refine Carbon.sepOr_elim ?_ ?_
  · simp only [sepConj_assoc]
    refine Carbon.pure_sepConj_elim_left fun ⟨hc, hp, hl, hnil⟩ => ?_
    subst hc hp hl hnil
    exact Entails.trans (by sep_frame) (pack_rustVecU8_empty block hhdr)
  · simp only [sepConj_assoc]
    refine Carbon.pure_sepConj_elim_left fun hl => ?_
    subst hl
    exact repack_rustVecU8_from_heapOwn block hhdr

/-- Unified heap resource for `addresses : Option (Box<[u8]>)` at `+0x6e8`. -/
@[expose] def AddrReadyOwn (block : BitVec 64 → Nat → SepProp)
    (w0 w1 : BitVec 64) (optAddr : Option (List (BitVec 8))) : SepProp :=
  match optAddr with
  | none => ⌜w0 = 0#64⌝ ∗ emp
  | some addrBs => BoxSliceRetOwn block w0 w1 addrBs

theorem pack_addrReady_to_optBox (block : BitVec 64 → Nat → SepProp)
    {hdr w0 w1 : BitVec 64} {optAddr : Option (List (BitVec 8))}
    (hhdr : hdr.toNat + 16 ≤ 2 ^ 64) :
    (AddrReadyOwn block w0 w1 optAddr ∗
      ptsToU64 hdr .full w0 ∗ ptsToU64 (hdr + 8#64) .full w1) ⊢
      OptBoxSliceOwn block hdr .full optAddr := by
  cases optAddr with
  | none =>
    dsimp only [AddrReadyOwn, OptBoxSliceOwn]
    simp only [sepConj_assoc]
    refine Carbon.pure_sepConj_elim_left fun hw0 => ?_
    subst hw0
    let F : List (BitVec 8) → SepProp := fun tl =>
      ⌜hdr.toNat + 16 ≤ 2 ^ 64 ∧ tl.length = 8⌝ ∗
      ptsToU64 hdr .full 0#64 ∗ ptsTo (hdr + 8#64) .full tl
    refine Entails.trans ?_ (sepExists_intro F (leBytes64 w1))
    dsimp only [F, ptsToU64]
    have hp : hdr.toNat + 16 ≤ 2 ^ 64 ∧ (leBytes64 w1).length = 8 := ⟨hhdr, rfl⟩
    sep_frame
  | some addrBs =>
    dsimp only [AddrReadyOwn, OptBoxSliceOwn]
    exact Entails.trans (by sep_frame) (rustBoxSliceOwn_of_ret hhdr)

/-- Stack scratch slots holding the 32 bytes of `pk : PublicKey` and `rkCap` across `+0x570..+0x74c`. -/
@[expose] def SmPkScratchOwn (spF : BitVec 64) (rkCap : Nat)
    (p : List (BitVec 8)) : SepProp :=
  ∃ₛ s9 s10 s11 s12 s13 s14 s15 s22 s23 s31 : BitVec 8,
    ptsTo spF .full
      (leBytes32 ((p.getD 7 0#8).zeroExtend 32) ++
       leBytes32 ((p.getD 8 0#8).zeroExtend 32)) ∗
    ptsTo (spF + 0x30#64) .full
      (leBytes64 (Arm64.word64OfBytesLE
        [p.getD 15 0#8, p.getD 16 0#8, p.getD 17 0#8, p.getD 18 0#8,
         p.getD 19 0#8, p.getD 20 0#8, p.getD 21 0#8, p.getD 22 0#8] 0) ++
       leBytes64 (BitVec.ofNat 64 rkCap)) ∗
    ptsTo (spF + 0x50#64) .full
      [p.getD 23 0#8, p.getD 24 0#8, p.getD 25 0#8, p.getD 26 0#8,
       p.getD 27 0#8, p.getD 28 0#8, p.getD 29 0#8, p.getD 30 0#8,
       p.getD 31 0#8, s9, s10, s11, s12, s13, s14, s15,
       p.getD 9 0#8, p.getD 10 0#8, p.getD 11 0#8, p.getD 12 0#8,
       p.getD 13 0#8, p.getD 14 0#8, s22, s23,
       p.getD 0 0#8, p.getD 1 0#8, p.getD 2 0#8, p.getD 3 0#8,
       p.getD 4 0#8, p.getD 5 0#8, p.getD 6 0#8, s31]

theorem list_len32_ex : ∀ {bs : List (BitVec 8)}, bs.length = 32 →
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
            b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
    b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 ::
    b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 ::
    b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: [], _ =>
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩

theorem zext64_trunc8 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by
  revert b; decide

theorem trunc8_zext64_zext32 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) = b := by
  revert b; decide

theorem trunc32_zext64 (w : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by
  bv_omega

theorem trunc16_zext64 (w : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 64 w) = w := by
  bv_omega

theorem le16_w16 (b0 b1 : BitVec 8) (rest : List (BitVec 8)) :
    Arm64.leBytes16 (Arm64.word16OfBytesLE (b0 :: b1 :: rest) 0) = [b0, b1] :=
  Carbon.Pure.leBytes16_word16OfBytesLE (xs := b0 :: b1 :: rest) (off := 0) (by simp)

theorem le32_w32 (b0 b1 b2 b3 : BitVec 8) (rest : List (BitVec 8)) :
    Arm64.leBytes32 (Arm64.word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest) 0) = [b0, b1, b2, b3] :=
  Carbon.Pure.leBytes32_word32OfBytesLE (xs := b0 :: b1 :: b2 :: b3 :: rest) (off := 0) (by simp)

theorem le64_w64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) :
    Arm64.leBytes64
      (Arm64.word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0) =
      [b0, b1, b2, b3, b4, b5, b6, b7] :=
  Carbon.Pure.leBytes64_word64OfBytesLE
    (xs := b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) (off := 0) (by simp)

theorem w32_pair_0 (a b : BitVec 32) :
    Arm64.word32OfBytesLE (Carbon.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8) 0 = a :=
  Carbon.Pure.word32OfBytesLE_leBytes32 a

theorem w32_pair_4 (a b : BitVec 32) :
    Arm64.word32OfBytesLE (Carbon.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8) 4 = b :=
  Carbon.Pure.word32OfBytesLE_leBytes32 b

theorem getD_singleton (b d : BitVec 8) : [b].getD 0 d = b := rfl

theorem lsr4_verByte_trunc8 (verByte : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true then
            BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 verByte >>> 4))
          else if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.SBFM) = true then
            BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 verByte).sshiftRight 4)
          else
            BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64 verByte >>> 4 &&&
                  BitVec.ofNat 64 (Nat.shiftLeft 1 28 - 1)))))) = verByte >>> 4 := by
  revert verByte; decide

macro "norm_sm_slice" : tactic => `(tactic|
  (try conv in (ptsTo _ .full (Carbon.Pure.writeSlice _ _ _)) =>
    arg 3
    (conv =>
      arg 3
      dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
      (try simp only [w32_pair_0, w32_pair_4, w64_pair_0, w64_pair_8,
        trunc8_zext64_zext32, trunc32_zext64, trunc16_zext64, getD_singleton, zext64_trunc8,
        le16_w16, le32_w32, le64_w64, List.cons_append, List.nil_append]))
    dsimp only [Carbon.Pure.writeSlice, List.length_cons, List.length_nil,
      List.drop, List.take, List.cons_append, List.nil_append]))

/-! ## 2. Final Assembly & `rk` Deallocation (`+0x6e8..+0x774 -> +0x6bc/+0x450`) -/

private theorem split_sret_120 (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 120 =
      (ptsToUninit sretPtr 16 ∗
        ptsToUninit (sretPtr + 0x10#64) 16 ∗
        ptsToUninit (sretPtr + 0x20#64) 16 ∗
        ptsToUninit (sretPtr + 0x30#64) 8 ∗
        ptsToUninit (sretPtr + 0x38#64) 32 ∗
        ptsToUninit (sretPtr + 0x58#64) 16 ∗
        ptsToUninit (sretPtr + 0x68#64) 8 ∗
        ptsToUninit (sretPtr + 0x70#64) 1 ∗
        ptsToUninit (sretPtr + 0x71#64) 7) := by
  rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 104) (by decide),
      ptsToUninit_add (addr := sretPtr + 0x10#64) (m := 16) (n := 88) (by decide),
      ptsToUninit_add (addr := sretPtr + 0x10#64 + 16#64) (m := 16) (n := 72) (by decide),
      ptsToUninit_add (addr := sretPtr + 0x10#64 + 16#64 + 16#64) (m := 8) (n := 64) (by decide),
      ptsToUninit_add (addr := sretPtr + 0x10#64 + 16#64 + 16#64 + 8#64) (m := 32) (n := 32) (by decide),
      ptsToUninit_add (addr := sretPtr + 0x10#64 + 16#64 + 16#64 + 8#64 + 32#64) (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := sretPtr + 0x10#64 + 16#64 + 16#64 + 8#64 + 32#64 + 16#64) (m := 8) (n := 8) (by decide),
      ptsToUninit_add (addr := sretPtr + 0x10#64 + 16#64 + 16#64 + 8#64 + 32#64 + 16#64 + 8#64) (m := 1) (n := 7) (by decide)]
  simp only [BitVec.add_assoc]
  rfl

private theorem split_pair_u64 (p a b : BitVec 64) (_hp : p.toNat + 16 ≤ 2 ^ 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  rw [ptsTo_append (by dsimp [leBytes64]; omega), show (leBytes64 a).length = 8 from rfl]
  rfl

private theorem split_pair_u32 (p : BitVec 64) (a b : BitVec 32) (_hp : p.toNat + 8 ≤ 2 ^ 64) :
    ptsTo p .full (leBytes32 a ++ leBytes32 b) =
      (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b) := by
  rw [ptsTo_append (by dsimp [leBytes32]; omega), show (leBytes32 a).length = 4 from rfl]
  rfl

set_option maxHeartbeats 400000 in
private theorem sm_pack_and_drop_at_76c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r76c : MachineRegs)
    (spF sretPtr slicePtr rkPtrW ctBoxPtr ctBoxLen serPtr serLen pqCapW pqPtrW pqLenW addrW0 addrW1 : BitVec 64)
    (dqSlice : Dfrac) (rkCap pa3 sa3 : Nat)
    (verByte : BitVec 8) (cnt prevCnt : BitVec 32) (pk : PublicKey)
    (ctBs pqBs bs sp0Bs sp30Bs sp50Bs pad7 : List (BitVec 8))
    (optAddr : Option (List (BitVec 8)))
    (Rest Post : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64) (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hrk63 : rkCap < 2 ^ 63)
    (hsp0_len : sp0Bs.length = 8) (hsp30_len : sp30Bs.length = 16)
    (hsp50_len : sp50Bs.length = 32) (hpad7 : pad7.length = 7)
    (hsp_76c : r76c.sp = spF) (hx1_76c : r76c.x1 = BitVec.ofNat 64 rkCap)
    (hx23_76c : r76c.x23 = rkPtrW) (hsimd76c : Simd9To15Eq rb0 r76c)
    (hpost3 : SignalMessageOwn m.Block sretPtr .full
      { messageVersion := verByte >>> 4
        senderRatchetKey := pk
        counter := cnt
        previousCounter := prevCnt
        ciphertext := ctBs
        pqRatchet := pqBs
        addresses := optAddr
        serialized := bs } optAddr ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa3 sa3 ∗ Rest ⊢ Post) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x76c#64)
      (ctx ∗ regsOwn r76c ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsTo spF .full sp0Bs ∗ ptsToUninit (spF + 0x08#64) 12 ∗
        ptsToU32 (spF + 0x14#64) .full cnt ∗ ptsToUninit (spF + 0x18#64) 20 ∗
        ptsToU32 (spF + 0x2c#64) .full prevCnt ∗
        ptsTo (spF + 0x30#64) .full sp30Bs ∗
        ptsToU64 (spF + 0x40#64) .full addrW1 ∗ ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
        ptsTo (spF + 0x50#64) .full sp50Bs ∗
        ptsToUninit (spF + 0x70#64) 208 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        ptsTo sretPtr .full (leBytes64 pqCapW ++ leBytes64 pqPtrW) ∗
        ptsTo (sretPtr + 0x10#64) .full (leBytes64 pqLenW ++ leBytes64 ctBoxPtr) ∗
        ptsTo (sretPtr + 0x20#64) .full (leBytes64 ctBoxLen ++ leBytes64 serPtr) ∗
        ptsTo (sretPtr + 0x30#64) .full (leBytes64 serLen) ∗
        ptsTo (sretPtr + 0x38#64) .full pk.bytes.toList ∗
        ptsTo (sretPtr + 0x58#64) .full (leBytes64 addrW0 ++ leBytes64 addrW1) ∗
        ptsTo (sretPtr + 0x68#64) .full (leBytes32 cnt ++ leBytes32 prevCnt) ∗
        ptsTo (sretPtr + 0x70#64) .full [verByte >>> 4] ∗
        ptsTo (sretPtr + 0x71#64) .full pad7 ∗
        BoxSliceRetOwn m.Block ctBoxPtr ctBoxLen ctBs ∗
        BoxSliceRetOwn m.Block serPtr serLen bs ∗
        PqReadyOwn m.Block pqCapW pqPtrW pqLenW pqBs ∗
        AddrReadyOwn m.Block addrW0 addrW1 optAddr ∗
        CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap pa3 sa3 ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  let sm : SignalMessage :=
    { messageVersion := verByte >>> 4
      senderRatchetKey := pk
      counter := cnt
      previousCounter := prevCnt
      ciphertext := ctBs
      pqRatchet := pqBs
      addresses := optAddr
      serialized := bs }
  have hs00 := split_pair_u64 sretPtr pqCapW pqPtrW (by omega)
  have hs10 := split_pair_u64 (sretPtr + 0x10#64) pqLenW ctBoxPtr (add_off_bd (off := 0x10) (by omega))
  have hs20 := split_pair_u64 (sretPtr + 0x20#64) ctBoxLen serPtr (add_off_bd (off := 0x20) (by omega))
  have hs58 := split_pair_u64 (sretPtr + 0x58#64) addrW0 addrW1 (add_off_bd (off := 0x58) (by omega))
  have hs68 := split_pair_u32 (sretPtr + 0x68#64) cnt prevCnt (add_off_bd (off := 0x68) (by omega))
  rw [show (sretPtr + 0x10#64) + 8#64 = sretPtr + 0x18#64 by bv_omega] at hs10
  rw [show (sretPtr + 0x20#64) + 8#64 = sretPtr + 0x28#64 by bv_omega] at hs20
  rw [show (sretPtr + 0x68#64) + 4#64 = sretPtr + 0x6c#64 by bv_omega] at hs68
  have hpack_pq : (PqReadyOwn m.Block pqCapW pqPtrW pqLenW pqBs ∗
      ptsToU64 sretPtr .full pqCapW ∗ ptsToU64 (sretPtr + 8#64) .full pqPtrW ∗
      ptsToU64 (sretPtr + 0x10#64) .full pqLenW) ⊢
      RustVecU8Own m.Block sretPtr .full sm.pqRatchet :=
    pack_pqReady_to_vec m.Block (by omega)
  have hpack_ct : (ptsToU64 (sretPtr + 0x18#64) .full ctBoxPtr ∗
      ptsToU64 (sretPtr + 0x20#64) .full ctBoxLen ∗
      BoxSliceRetOwn m.Block ctBoxPtr ctBoxLen ctBs) ⊢
      RustBoxSliceOwn m.Block (sretPtr + 0x18#64) .full sm.ciphertext := by
    simpa [BitVec.add_assoc] using
      rustBoxSliceOwn_of_ret (block := m.Block) (hdrPtr := sretPtr + 0x18#64)
        (add_off_bd (off := 0x18) (by omega))
  have hpack_ser : (ptsToU64 (sretPtr + 0x28#64) .full serPtr ∗
      ptsToU64 (sretPtr + 0x30#64) .full serLen ∗
      BoxSliceRetOwn m.Block serPtr serLen bs) ⊢
      RustBoxSliceOwn m.Block (sretPtr + 0x28#64) .full sm.serialized := by
    simpa [BitVec.add_assoc] using
      rustBoxSliceOwn_of_ret (block := m.Block) (hdrPtr := sretPtr + 0x28#64)
        (add_off_bd (off := 0x28) (by omega))
  have hpack_pk : ptsTo (sretPtr + 0x38#64) .full pk.bytes.toList ⊢
      PublicKeyAt (sretPtr + 0x38#64) .full sm.senderRatchetKey := by
    unfold PublicKeyAt; dsimp only [sm]
    exact pure_sepConj_intro_left (add_off_bd (off := 0x38) (by omega)) Entails.rfl
  have hpack_addr : (AddrReadyOwn m.Block addrW0 addrW1 optAddr ∗
      ptsToU64 (sretPtr + 0x58#64) .full addrW0 ∗
      ptsToU64 ((sretPtr + 0x58#64) + 8#64) .full addrW1) ⊢
      OptBoxSliceOwn m.Block (sretPtr + 0x58#64) .full optAddr :=
    pack_addrReady_to_optBox m.Block (add_off_bd (off := 0x58) (by omega))
  have hpack_sm :
      (RustVecU8Own m.Block sretPtr .full sm.pqRatchet ∗
        RustBoxSliceOwn m.Block (sretPtr + 0x18#64) .full sm.ciphertext ∗
        RustBoxSliceOwn m.Block (sretPtr + 0x28#64) .full sm.serialized ∗
        PublicKeyAt (sretPtr + 0x38#64) .full sm.senderRatchetKey ∗
        OptBoxSliceOwn m.Block (sretPtr + 0x58#64) .full optAddr ∗
        ptsToU32 (sretPtr + 0x68#64) .full cnt ∗
        ptsToU32 (sretPtr + 0x6c#64) .full prevCnt ∗
        ptsToU8 (sretPtr + 0x70#64) .full (verByte >>> 4) ∗
        ptsTo (sretPtr + 0x71#64) .full pad7) ⊢
      SignalMessageOwn m.Block sretPtr .full sm optAddr := by
    unfold SignalMessageOwn
    let M : List (BitVec 8) → SepProp := fun pd =>
      ⌜sretPtr.toNat + 120 ≤ 2 ^ 64 ∧ pd.length = 7⌝ ∗
      RustVecU8Own m.Block sretPtr .full sm.pqRatchet ∗
      RustBoxSliceOwn m.Block (sretPtr + 0x18#64) .full sm.ciphertext ∗
      RustBoxSliceOwn m.Block (sretPtr + 0x28#64) .full sm.serialized ∗
      PublicKeyAt (sretPtr + 0x38#64) .full sm.senderRatchetKey ∗
      OptBoxSliceOwn m.Block (sretPtr + 0x58#64) .full optAddr ∗
      ptsToU32 (sretPtr + 0x68#64) .full sm.counter ∗
      ptsToU32 (sretPtr + 0x6c#64) .full sm.previousCounter ∗
      ptsToU8 (sretPtr + 0x70#64) .full sm.messageVersion ∗
      ptsTo (sretPtr + 0x71#64) .full pd
    exact Entails.trans (pure_sepConj_intro_left ⟨hsret, hpad7⟩ Entails.rfl)
      (sepExists_intro M pad7)
  rw [hs00, hs10, hs20, hs58, hs68]
  have h70_u8 : ptsTo (sretPtr + 0x70#64) .full [verByte >>> 4] =
      ptsToU8 (sretPtr + 0x70#64) .full (verByte >>> 4) := rfl
  have h30_u64 : ptsTo (sretPtr + 0x30#64) .full (leBytes64 serLen) =
      ptsToU64 (sretPtr + 0x30#64) .full serLen := rfl
  rw [h70_u8, h30_u64]
  sep_rw [hpack_pq]; sep_rw [hpack_ct]; sep_rw [hpack_ser]
  sep_rw [hpack_pk]; sep_rw [hpack_addr]; sep_rw [hpack_sm]
  refine reaches_forget_any spF sp0Bs 8 hsp0_len (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x14#64) cnt (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x2c#64) prevCnt (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (spF + 0x30#64) sp30Bs 16 hsp30_len (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x40#64) addrW1 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x48#64) pqPtrW (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (spF + 0x50#64) sp50Bs 32 hsp50_len (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 8 12 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 20 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 24 20 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 44 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 48 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 64 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 72 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 80 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 112 208 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hr76c_eq : r76c = { r76c with sp := spF, x1 := BitVec.ofNat 64 rkCap, x23 := rkPtrW } := by
    cases r76c; dsimp at hsp_76c hx1_76c hx23_76c; subst hsp_76c hx1_76c hx23_76c; rfl
  refine reaches_cleanup_elim m.Block (BitVec.ofNat 64 rkCap) rkPtrW
    (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun allocCap h1 h63 hcw hnz _hbnd => ?_)
  · have hz := rk_capW_zero_of_none_or_zero hrk63 h0
    rw [hr76c_eq]; sym_branch hcbz
    · refine reaches_with_regs fun r450 hr450 => ?_
      refine Reaches.mono_pre ?_
        (sm_epilogue_at_450 m rb0 r450 spF Post hcodecs hsp0 h432_le hspF_def
          (by rw [hr450])
          (simd9To15_of_eq hsimd76c (by rw [hr450]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
      sep_rw [hpost3]; sep_frame
    · rw [hz] at hcbz; simp at hcbz
  · rw [hr76c_eq]; sym_branch hcbz
    · rw [hcw, bv64_ne_zero_of_pos h1 h63] at hcbz; cases hcbz
    · sym_steps to 0x6bc
      refine reaches_with_regs fun r6bc hr6bc => ?_
      refine Reaches.mono_pre ?_
        (sm_dealloc_at_6bc m rb0 r6bc spF rkPtrW allocCap pa3 sa3
          (SignalMessageOwn m.Block sretPtr .full sm optAddr ∗ ptsTo slicePtr dqSlice bs ∗ Rest)
          Post hpl hcodecs hrt hm hsp0 h432_le hspF_def hnz
          (by rw [hr6bc]) (by rw [hr6bc]) (by rw [hr6bc]; exact hcw)
          (simd9To15_of_eq hsimd76c (by rw [hr6bc]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
          (by sep_rw [hpost3]; sep_frame))
      sep_frame

set_option maxHeartbeats 1200000 in
/-- Clones `serialized : Box<[u8]>` (`+0x6e8..+0x6f4`), writes the `120`-byte `SignalMessageOwn`
into `sretPtr` (`+0x6f8..+0x768`), frees `rk`'s temporary heap buffer (`+0x76c..+0x774 -> +0x6bc`),
and finishes at `sm_epilogue_at_450`. -/
theorem sm_assemble_at_6e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs)
    (spF sretPtr slicePtr rkPtrW ctBoxPtr ctBoxLen pqCapW pqPtrW pqLenW addrW0 addrW1 : BitVec 64)
    (dqSlice : Dfrac) (rkCap pa2 sa2 physOut slotsOut : Nat)
    (verByte : BitVec 8) (cnt prevCnt : BitVec 32) (pk : PublicKey)
    (ctBs pqBs bs : List (BitVec 8)) (optAddr : Option (List (BitVec 8)))
    (Rest Post : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hratchet : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64) (hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hbs9 : 9 ≤ bs.length) (hbs32 : bs.length < 2 ^ 32)
    (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hrk63 : rkCap < 2 ^ 63)
    (hpa2 : bytesMergeStepPhys bs.length + physOut ≤ pa2)
    (hsa2 : 32 + slotsOut ≤ sa2)
    (hr_sp : r.sp = spF) (hx19 : r.x19 = sretPtr)
    (hx20 : r.x20 = BitVec.ofNat 64 bs.length) (hx21 : r.x21 = slicePtr)
    (hx22 : r.x22 = addrW0) (hx23 : r.x23 = rkPtrW)
    (hx24 : r.x24 = ctBoxPtr) (hx25 : r.x25 = pqCapW)
    (hx26 : r.x26 = verByte.zeroExtend 64)
    (hx27 : r.x27 = ctBoxLen) (hx28 : r.x28 = pqLenW)
    (hsimd : Simd9To15Eq rb0 r)
    (hpost : ∀ pa3 sa3 : Nat, physOut ≤ pa3 → slotsOut ≤ sa3 →
      SignalMessageOwn m.Block sretPtr .full
        { messageVersion := verByte >>> 4
          senderRatchetKey := pk
          counter := cnt
          previousCounter := prevCnt
          ciphertext := ctBs
          pqRatchet := pqBs
          addresses := optAddr
          serialized := bs } optAddr ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa3 sa3 ∗ Rest ⊢ Post) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x6e8#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        SmPkScratchOwn spF rkCap pk.bytes.toList ∗
        ptsToUninit (spF + 0x08#64) 12 ∗
        ptsToU32 (spF + 0x14#64) .full cnt ∗
        ptsToUninit (spF + 0x18#64) 20 ∗
        ptsToU32 (spF + 0x2c#64) .full prevCnt ∗
        ptsToU64 (spF + 0x40#64) .full addrW1 ∗
        ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
        ptsToUninit (spF + 0x70#64) 208 ∗
        ptsToUninit (spF + 0x148#64) 8 ∗
        BoxSliceRetOwn m.Block ctBoxPtr ctBoxLen ctBs ∗
        PqReadyOwn m.Block pqCapW pqPtrW pqLenW pqBs ∗
        AddrReadyOwn m.Block addrW0 addrW1 optAddr ∗
        CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
        ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa2 sa2 ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hven6f0 := hpl.no_veneers smTryFromAtom.id 0x6f0
  have hsb_clone := (sm_post_stack_bounds m).2.2.2
  have hsp_al : spF.toNat % 16 = 0 := by
    rw [hspF_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h432_le)]
    change (rb0.sp.toNat - 432) % 16 = 0; omega
  have hbs_ne0 : bs.length ≠ 0 := by omega
  have hbs_max : bs.length ≤ MAX_MALLOC_REQ := by
    unfold MAX_MALLOC_REQ; omega
  have hmp_le : mallocPhysCost bs.length ≤ bytesMergeStepPhys bs.length :=
    mallocPhysCost_le_stepPhys (Nat.le_refl _)
  have hms_le : mallocSlotsCost bs.length ≤ 32 := mallocSlotsCost_le_32 bs.length
  have hr_eq : r =
      { r with sp := spF, x19 := sretPtr, x20 := BitVec.ofNat 64 bs.length, x21 := slicePtr,
               x22 := addrW0, x23 := rkPtrW, x24 := ctBoxPtr, x25 := pqCapW,
               x26 := verByte.zeroExtend 64, x27 := ctBoxLen, x28 := pqLenW } := by
    cases r
    dsimp at hr_sp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28
    subst hr_sp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28; rfl
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗
      regsOwn { r with sp := spF, x19 := sretPtr, x20 := BitVec.ofNat 64 bs.length,
                       x21 := slicePtr, x22 := addrW0, x23 := rkPtrW, x24 := ctBoxPtr,
                       x25 := pqCapW, x26 := verByte.zeroExtend 64, x27 := ctBoxLen,
                       x28 := pqLenW } ∗
      StackBelow spF (smSubStackNeed m) ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa2 sa2 ∗
      SmCalleeSavedArea spF rb0 ∗ SmPkScratchOwn spF rkCap pk.bytes.toList ∗
      ptsToUninit (spF + 0x08#64) 12 ∗ ptsToU32 (spF + 0x14#64) .full cnt ∗
      ptsToUninit (spF + 0x18#64) 20 ∗ ptsToU32 (spF + 0x2c#64) .full prevCnt ∗
      ptsToU64 (spF + 0x40#64) .full addrW1 ∗ ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
      ptsToUninit (spF + 0x70#64) 208 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
      BoxSliceRetOwn m.Block ctBoxPtr ctBoxLen ctBs ∗
      PqReadyOwn m.Block pqCapW pqPtrW pqLenW pqBs ∗
      AddrReadyOwn m.Block addrW0 addrW1 optAddr ∗
      CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
      ptsToUninit sretPtr 120 ∗ Rest by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  sym_steps
  have hpure_clone : slicePtr = slicePtr ∧
      BitVec.ofNat 64 bs.length = BitVec.ofNat 64 bs.length ∧
      bs.length ≤ MAX_MALLOC_REQ ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      (if bs.length = 0 then True
       else mallocPhysCost bs.length ≤ pa2 ∧ mallocSlotsCost bs.length ≤ sa2) :=
    ⟨rfl, rfl, hbs_max, hslice_bd, by split <;> omega⟩
  sym_call (box_slice_try_clone_ratchet_ok m slicePtr dqSlice bs pa2 sa2 hpl hratchet hrt hm)
  have hcs_cl : CalleeSavedPreserved _ _ := ‹_›
  simp only [hbs_ne0, ↓reduceIte]
  refine reaches_with_regs fun rCl hrCl => ?_
  let serPtr := rCl.x0
  let serLen := rCl.x1
  have hx0_eq : _ = serPtr := (congrArg MachineRegs.x0 hrCl).symm; dsimp only at hx0_eq
  have hx1_eq : _ = serLen := (congrArg MachineRegs.x1 hrCl).symm; dsimp only at hx1_eq
  rw [hx0_eq, hx1_eq]
  have hser_nz_peek : BoxSliceRetOwn m.Block serPtr serLen bs ⊢
      ⌜serPtr ≠ 0#64⌝ ∗ BoxSliceRetOwn m.Block serPtr serLen bs := by
    unfold BoxSliceRetOwn
    exact Carbon.pure_sepConj_elim_left fun hp =>
      pure_sepConj_intro_left hp.2.1 (pure_sepConj_intro_left hp Entails.rfl)
  refine reaches_sep_pure (serPtr ≠ 0#64)
    (by dsimp [serPtr, serLen]; sep_rw [hser_nz_peek]; sep_frame; exact Entails.rfl)
    fun hser_nz => ?_
  sym_branch hcbz0
  · exact absurd (beq_iff_eq.mp hcbz0) hser_nz
  · -- Unpack `pk.bytes.toList` (`32` B), `SmPkScratchOwn`, and `sretPtr` (`120` B):
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
            p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, hpk32⟩ :=
      list_len32_ex pk.bytes.toList_length
    rw [hpk32]
    unfold SmPkScratchOwn
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    iterate 10 (
      rw [sepExists_sepConj_left]
      iterate 7 rw [sepExists_sepConj_right]
      refine Reaches.exists_left fun _ => ?_)
    rename_i s9 s10 s11 s12 s13 s14 s15 s22 s23 s31
    rw [split_sret_120 sretPtr]
    refine reaches_materialize_any (sretPtr + 0x38#64) 32 (by sep_frame; exact Entails.rfl)
      fun init32 hinit32 => ?_
    obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15,
            u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31, hinit⟩ :=
      list_len32_ex hinit32
    subst hinit
    refine reaches_materialize_any (sretPtr + 0x71#64) 7 (by sep_frame; exact Entails.rfl)
      fun pad7 hpad7 => ?_
    -- Step `+0x6f8..+0x768` instruction by instruction with `norm_sm_slice`:
    have hrCl_eq : rCl =
        { rCl with sp := spF, x0 := serPtr, x1 := serLen, x19 := sretPtr,
                   x22 := addrW0, x23 := rkPtrW, x24 := ctBoxPtr, x25 := pqCapW,
                   x26 := verByte.zeroExtend 64, x27 := ctBoxLen, x28 := pqLenW } := by
      dsimp only [serPtr, serLen]; rw [hrCl]
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗
        regsOwn { rCl with sp := spF, x0 := serPtr, x1 := serLen, x19 := sretPtr,
                           x22 := addrW0, x23 := rkPtrW, x24 := ctBoxPtr, x25 := pqCapW,
                           x26 := verByte.zeroExtend 64, x27 := ctBoxLen, x28 := pqLenW } ∗
        ptsTo spF .full (leBytes32 (p7.zeroExtend 32) ++ leBytes32 (p8.zeroExtend 32)) ∗
        ptsToU32 (spF + 0x14#64) .full cnt ∗
        ptsToU32 (spF + 0x2c#64) .full prevCnt ∗
        ptsTo (spF + 0x30#64) .full
          (leBytes64 (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ++
           leBytes64 (BitVec.ofNat 64 rkCap)) ∗
        ptsToU64 (spF + 0x40#64) .full addrW1 ∗
        ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
        ptsTo (spF + 0x50#64) .full
          [p23, p24, p25, p26, p27, p28, p29, p30, p31,
           s9, s10, s11, s12, s13, s14, s15, p9, p10, p11, p12, p13, p14, s22, s23,
           p0, p1, p2, p3, p4, p5, p6, s31] ∗
        ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 16 ∗
        ptsToUninit (sretPtr + 0x20#64) 16 ∗ ptsToUninit (sretPtr + 0x30#64) 8 ∗
        ptsTo (sretPtr + 0x38#64) .full
          [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15,
           u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31] ∗
        ptsToUninit (sretPtr + 0x58#64) 16 ∗ ptsToUninit (sretPtr + 0x68#64) 8 ∗
        ptsToUninit (sretPtr + 0x70#64) 1 ∗ ptsTo (sretPtr + 0x71#64) .full pad7 ∗
        StackBelow spF (smSubStackNeed m) ∗ SmCalleeSavedArea spF rb0 ∗
        ptsToUninit (spF + 0x08#64) 12 ∗ ptsToUninit (spF + 0x18#64) 20 ∗
        ptsToUninit (spF + 0x70#64) 208 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        BoxSliceRetOwn m.Block ctBoxPtr ctBoxLen ctBs ∗
        BoxSliceRetOwn m.Block serPtr serLen bs ∗
        PqReadyOwn m.Block pqCapW pqPtrW pqLenW pqBs ∗
        AddrReadyOwn m.Block addrW0 addrW1 optAddr ∗
        CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap (pa2 - mallocPhysCost bs.length) (sa2 - mallocSlotsCost bs.length) ∗ Rest by
        dsimp only [serPtr, serLen]
        sep_rw [Entails.of_eq (congrArg regsOwn hrCl_eq)]; sep_frame) ?_
    iterate 29 (sym_step; norm_sm_slice)
    rw [lsr4_verByte_trunc8 verByte, ← hpk32]
    refine reaches_with_regs fun r76c hr76c => ?_
    have hsimd76c : Simd9To15Eq rb0 r76c :=
      simd9To15_after_sym_call hsimd hcs_cl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by rw [hr76c, hrCl]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    have hpa3 : physOut ≤ pa2 - mallocPhysCost bs.length := by omega
    have hsa3 : slotsOut ≤ sa2 - mallocSlotsCost bs.length := by omega
    refine Reaches.mono_pre ?_
      (sm_pack_and_drop_at_76c m rb0 r76c spF sretPtr slicePtr rkPtrW ctBoxPtr ctBoxLen
        serPtr serLen pqCapW pqPtrW pqLenW addrW0 addrW1 dqSlice rkCap
        (pa2 - mallocPhysCost bs.length) (sa2 - mallocSlotsCost bs.length)
        verByte cnt prevCnt pk ctBs pqBs bs
        (leBytes32 (p7.zeroExtend 32) ++ leBytes32 (p8.zeroExtend 32))
        (leBytes64 (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ++
          leBytes64 (BitVec.ofNat 64 rkCap))
        [p23, p24, p25, p26, p27, p28, p29, p30, p31,
         s9, s10, s11, s12, s13, s14, s15, p9, p10, p11, p12, p13, p14, s22, s23,
         p0, p1, p2, p3, p4, p5, p6, s31]
        pad7 optAddr Rest Post
        hpl hcodecs hrt hm hsp0 h432_le hspF_def hsret hrk63
        rfl rfl rfl hpad7
        (by rw [hr76c]) (by rw [hr76c]) (by rw [hr76c]) hsimd76c
        (hpost (pa2 - mallocPhysCost bs.length) (sa2 - mallocSlotsCost bs.length) hpa3 hsa3))
    sep_frame

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg7e
