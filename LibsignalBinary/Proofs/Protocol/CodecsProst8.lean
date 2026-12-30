/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst4 -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5SkipFieldDecomp
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.CodecsProst2
import LibsignalBinary.Proofs.Protocol.CodecsProst3
import LibsignalBinary.Proofs.Protocol.CodecsProst5
import LibsignalBinary.Proofs.Protocol.CodecsProst6
import LibsignalBinary.Proofs.Protocol.CodecsProst7

/-!
# `prost::encoding::skip_field` Contract (`Protocol.CodecsProst8`)

Proves the top-level `0-sorry` `AbiCallOk` contract `prost_skip_field_atom_ok` (`P042`,
`prostSkipFieldSpec`) for `prostSkipFieldAtom` via ProofLib V5 (`MidProg` / `wpProgCallN`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst8

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left pure_sepConj_elim_left
  sepExists_elim ptsTo_append ptsToUninit_add ptsTo_uninit_of_full bupd_intro bupd_mono bupd_trans)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (Val BlockId AllocaId SymId CallConvTable V4CallSpec wpBlockTerm wpOps wpTerm Op Term)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx arm64V4Arch aapcs64CallConv arm64CallConvTableOf
  Arm64AbiLowerSoundTermNoTpidrWith arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls fnUsesTlsBase)
open ProofLib.Arm64.V4.Bridges (callConvToCallSig?_aapcs64C mkV4GprSpec)
open ProofLib.Core.V5 (MidProg midAllocaRes progArchN wpProgCallN wpBlockTerm_bupd_of_absorbsN blockAbsorbsBupd)
open ProofLib.Arm64.V5 (Arm64ExtSound arm64ExtSound_empty arm64ExtSound_withCallFam_abiCallOk_gpr
  Arm64ProgLinkedDepth arm64ProgLinkedDepth_single abiCallOk_of_wpProgCallN_noTpidr bupd_pair)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint skipBytes skipScalar skipField skipGroup)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open GeneratedLean.VDec.ProtoV5SkipFieldDecomp (protoSkipField_hints protoSkipField_l1 protoSkipField_l2
  protoSkipField_cert1 protoSkipField_cert2)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore decodeVarintSlowSym decodeErrorFromKindSym)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorInnerOwn ProstKindNonOwning)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire SliceRefOwn DecodeVarintSlowPost
  decodeVarintSlowCallSpec prostDecodeErrorFromCallSpec invalidVarintKindWord)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (decodeVarintSliceAtom prostSkipFieldAtom
  ProstBufCursorOwn ProstDecodeErr0Own prostDecodeErr0Own_peek_nz decodeVarintSliceSpec prostSkipFieldSpec)
open LibsignalBinary.Proofs.Protocol.CodecsProst2 (prostKindNonOwning_of_word prostDecodeErr0Own_of_inner
  ptsToU64_pair_eq cursor_advance_bound slice16_to_uninit varintSlow_some_iff
  decodeVarint_none_of_varintSlow_none ptsTo_split_last_at_m1 decodeVarintAux_suffix)
open LibsignalBinary.Proofs.Protocol.CodecsProst3 (decode_varint_slice_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsProst4 (DecodeVarintSlowOk)
open LibsignalBinary.Proofs.Protocol.CodecsProst5 (drop_chain suffix_of_drop_k skipField_some_suffix
  skipGroup_of_decodeVarint_none skipGroup_of_key_ge32 skipGroup_of_wt_none skipGroup_of_tag_zero
  skipGroup_endGroup skipGroup_nonEndGroup cursor_chain_ptr ptsTo_split_at_drop
  wireType_ofNat_of_lt6 wireType_ofNat_of_ge6 key_and7_toNat key_hi32_iff)
open LibsignalBinary.Proofs.Protocol.CodecsProst6 (ptsToU64_0_split32 ptsToU64_1_split32)
open LibsignalBinary.Proofs.Protocol.CodecsProst7 (cursor_adv1 decodeVarint_1byte_ok decodeVarint_some_adv)

/-! ## 1. Pure & Spatial Helpers -/

private theorem bupd_u {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    ptsTo a .full bs ⊢ |==> ptsToUninit a n := by subst h; exact ptsTo_uninit_of_full a bs

private theorem bupd_u64 (a v : BitVec 64) : ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 := bupd_u (by simp)

private theorem bupd_join_u {A B : SepProp} {a a' : BitVec 64} {m n : Nat}
    (h1 : A ⊢ |==> ptsToUninit a m) (h2 : B ⊢ |==> ptsToUninit a' n)
    (h : m + n ≤ 2 ^ 64 := by decide +kernel) (ha : a' = a + BitVec.ofNat 64 m := by bv_omega) :
    (A ∗ B) ⊢ |==> ptsToUninit a (m + n) := by
  subst ha; exact Entails.trans (bupd_pair h1 h2) (bupd_mono (Entails.of_eq (ptsToUninit_add h).symm))

private theorem uninit_split2 {a a' : BitVec 64} {m n : Nat}
    (h : m + n ≤ 2 ^ 64 := by decide +kernel) (ha : a' = a + BitVec.ofNat 64 m := by bv_omega) :
    ptsToUninit a (m + n) = (ptsToUninit a m ∗ ptsToUninit a' n) := by subst ha; exact ptsToUninit_add h

private theorem sp48_merge_8 (sp0 w : BitVec 64) (pad40 : List (BitVec 8)) (hpad : pad40.length = 40) :
    (ptsToU64 sp0 .full w ∗ ptsTo (sp0 + 8#64) .full pad40) = ptsTo sp0 .full (leBytes64 w ++ pad40) := by
  dsimp only [ptsToU64]
  simpa only [AtomSep.length_leBytes64] using (ptsTo_append (addr := sp0) (dq := .full) (bs1 := leBytes64 w) (bs2 := pad40) (by simp [hpad])).symm

private theorem sp48_merge_16 (sp0 w0 w1 : BitVec 64) (pad32 : List (BitVec 8)) (hpad : pad32.length = 32) :
    (ptsToU64 sp0 .full w0 ∗ ptsToU64 (sp0 + 8#64) .full w1 ∗ ptsTo (sp0 + 16#64) .full pad32) =
      ptsTo sp0 .full (leBytes64 w0 ++ (leBytes64 w1 ++ pad32)) := by
  rw [← sepConj_assoc, ← ptsToU64_pair_eq sp0 w0 w1]
  simpa only [List.length_append, AtomSep.length_leBytes64, List.append_assoc] using
    (ptsTo_append (addr := sp0) (dq := .full) (bs1 := leBytes64 w0 ++ leBytes64 w1) (bs2 := pad32) (by simp [hpad])).symm

private theorem cur_pack (bufPtrPtr slicePtr dataPtr : BitVec 64) (bs : List (BitVec 8))
    (hbpp : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl : slicePtr.toNat + 16 ≤ 2 ^ 64) (hdata : dataPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length)) ⊢
      ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs := pure_sepConj_intro_left ⟨hbpp, hsl, hdata⟩ Entails.rfl

private theorem wt_and_ff (x : BitVec 64) {wt : WireType} (hx : x.truncate 8 = BitVec.ofNat 8 wt.toNat) :
    x.truncate 32 &&& 0xff#32 = BitVec.ofNat 32 wt.toNat := by
  have hff : ∀ j : Fin 32, (0xff#32 : BitVec 32).getLsbD j.1 = decide (j.1 < 8) := by decide +kernel
  have h1 : x.truncate 32 &&& 0xff#32 = (x.truncate 8).zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; have hfi := hff ⟨i, hi⟩
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8 <;> simp [h8, hfi]
  rw [h1, hx]; cases wt <;> decide +kernel

private theorem lsr_w_3_toNat {key : BitVec 64} (hlt : key.toNat < 2 ^ 32) : ((key.truncate 32) >>> 3).toNat = key.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]

private theorem bupd_sp48_0 (sp0 val n : BitVec 64) (h : sp0.toNat + 48 ≤ 2 ^ 64) :
    (ptsToU32 sp0 .full 0#32 ∗ ptsToU32 (sp0 + 4#64) .full 0#32 ∗ ptsToU64 (sp0 + 8#64) .full val ∗
     ptsToU64 (sp0 + 16#64) .full n ∗ ptsToUninit (sp0 + 24#64) 24) ⊢ |==> ptsToUninit sp0 48 := by
  sep_rw [Entails.of_eq (ptsToU64_0_split32 sp0 (by omega)).symm]
  exact Entails.trans (by sep_perm) (bupd_join_u (bupd_u64 sp0 0#64)
    (bupd_join_u (bupd_u64 (sp0 + 8#64) val) (bupd_join_u (bupd_u64 (sp0 + 16#64) n) (bupd_intro (ptsToUninit (sp0 + 24#64) 24)))))

private theorem bupd_sp48_1 (sp0 boxPtr : BitVec 64) (pad8 : List (BitVec 8)) (h : sp0.toNat + 48 ≤ 2 ^ 64) (hpad8 : pad8.length = 8) :
    (ptsToU32 sp0 .full 1#32 ∗ ptsToU32 (sp0 + 4#64) .full 0#32 ∗ ptsToU64 (sp0 + 8#64) .full boxPtr ∗
     ptsTo (sp0 + 16#64) .full pad8 ∗ ptsToUninit (sp0 + 24#64) 24) ⊢ |==> ptsToUninit sp0 48 := by
  sep_rw [Entails.of_eq (ptsToU64_1_split32 sp0 (by omega)).symm]
  exact Entails.trans (by sep_perm) (bupd_join_u (bupd_u64 sp0 1#64)
    (bupd_join_u (bupd_u64 (sp0 + 8#64) boxPtr) (bupd_join_u (bupd_u (a := sp0 + 16#64) hpad8) (bupd_intro (ptsToUninit (sp0 + 24#64) 24)))))

private theorem ptsTo_peel1 (p : BitVec 64) (dq : Dfrac) (b0 : BitVec 8) (r : List (BitVec 8)) (h : p.toNat + (b0 :: r).length ≤ 2 ^ 64) :
    ptsTo p dq (b0 :: r) = (ptsTo p dq [b0] ∗ ptsTo (p + 1#64) dq r) := by
  have h1 := ptsTo_append (addr := p) (dq := dq) (bs1 := [b0]) (bs2 := r) (by simp at h ⊢; omega)
  rwa [show ([b0] : List (BitVec 8)).length = 1 from rfl] at h1

private theorem nil_of_len_beq0 {bs : List (BitVec 8)} (hlt : bs.length < 2 ^ 64) (he : (BitVec.ofNat 64 bs.length == 0#64) = true) : bs = [] := by
  cases bs with | nil => rfl | cons _ _ =>
    exfalso; have ht := congrArg BitVec.toNat (beq_iff_eq.mp he); rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht; simp at ht

private theorem gt10_to_ge11 {n : Nat} (hlt : n < 2 ^ 64) (h : BitVec.ult 10#64 (BitVec.ofNat 64 n) = true) : 11 ≤ n := by
  have hlt' : (10#64 : BitVec 64) < BitVec.ofNat 64 n := by simpa [BitVec.ult] using h
  rw [BitVec.lt_def] at hlt'; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hlt'; omega

private theorem bit7_false_of_sext32 {b : BitVec 8} (h : ¬(((b.signExtend 32).zeroExtend 64 &&& 0x80000000#64 != 0#64) = true)) :
    b.getLsbD 7 = false := by
  have hz : (b.signExtend 32).zeroExtend 64 &&& 0x80000000#64 = 0#64 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr h)
  revert hz; bv_solve

private theorem bit7_false_of_sext64 {b : BitVec 8} (h : ¬((b.signExtend 64 &&& 0x8000000000000000#64 != 0#64) = true)) :
    b.getLsbD 7 = false := by
  have hz : b.signExtend 64 &&& 0x8000000000000000#64 = 0#64 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr h)
  revert hz; bv_solve

private theorem ptsTo_encodeLE_w64 (a v : BitVec 64) : ptsTo a .full (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 a .full v := rfl

/-! ## 2. ProofLib V5 `MidProg` & Depth-Indexed Machine Linking -/

private def skipCallConvs : CallConvTable Arm64Loc :=
  arm64CallConvTableOf
    [(0, aapcs64CallConv 4 1 0 0 false),
     (1, aapcs64CallConv 3 0 0 0 false),
     (2, aapcs64CallConv 1 2 0 0 false),
     (3, aapcs64CallConv 1 1 0 0 false)]

private def skipSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr decodeVarintSliceAtom.id
  | 1 => pl.atomAddr prostSkipFieldAtom.id
  | 2 => pl.symAddr decodeVarintSlowSym
  | _ => pl.symAddr decodeErrorFromKindSym

private def skipStackOf (mallocStackNeed : Nat) (d : Nat) : SymId → Nat
  | 0 => 112 + mallocStackNeed
  | 1 => 96 * d + 192 + mallocStackNeed
  | 2 => 96 + mallocStackNeed
  | _ => 32 + mallocStackNeed

private def skipProg : MidProg :=
  MidProg.add MidProg.empty 1 { fn := protoSkipField_l2, cc := 0 }

private def slicePre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac) :
    (BitVec 64 × BitVec 64 × List (BitVec 8) × Nat × Nat) → List (BitVec 64) → SepProp
  | (o, d, bs, pA, sA), [x0, x1, x2] =>
      (decodeVarintSliceSpec m.Heap m.Block o d dq bs pA sA m.mallocStackNeed).pre { x0 := x0, x1 := x1, x2 := x2 }
  | _, _ => ⌜False⌝

private def slicePost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac) :
    (BitVec 64 × BitVec 64 × List (BitVec 8) × Nat × Nat) → List (BitVec 64) → List (BitVec 64) → SepProp
  | (o, d, bs, pA, sA), _, _ =>
      (decodeVarintSliceSpec m.Heap m.Block o d dq bs pA sA m.mallocStackNeed).post {} {}

private def slowPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac) :
    (BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × Nat × Nat) → List (BitVec 64) → SepProp
  | (bp, sl, d, bs, pA, sA), [x0] =>
      ⌜x0 = bp ∧ bs.length < 2 ^ 64 ∧ d.toNat + bs.length ≤ 2 ^ 64 ∧
        mallocPhysCost 72 ≤ pA ∧ mallocSlotsCost 72 ≤ sA⌝ ∗
      ptsToU64 bp .full sl ∗ ptsToU64 sl .full d ∗
      ptsToU64 (sl + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo d dq bs ∗ m.Heap pA sA
  | _, _ => ⌜False⌝

private def slowPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac) :
    (BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × Nat × Nat) → List (BitVec 64) → List (BitVec 64) → SepProp
  | (bp, sl, d, bs, pA, sA), _, [r0, r1] =>
      DecodeVarintSlowPost bp sl d .full dq bs
        (⌜mallocPhysCost 72 ≤ pA ∧ mallocSlotsCost 72 ≤ sA⌝ ∗ m.Heap pA sA)
        (fun kindBs boxPtr => ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
          m.Heap (pA - mallocPhysCost 72) (sA - mallocSlotsCost 72))
        { x0 := r0, x1 := r1 }
  | _, _, _ => ⌜False⌝

private def errFromPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : (BitVec 64 × List (BitVec 8) × Nat × Nat) → List (BitVec 64) → SepProp
  | (kp, kbs, pA, sA), [x0] => (prostDecodeErrorFromCallSpec m.Heap m.Block kp .full kbs pA sA (32 + m.mallocStackNeed)).pre { x0 := x0 }
  | _, _ => ⌜False⌝

private def errFromPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : (BitVec 64 × List (BitVec 8) × Nat × Nat) → List (BitVec 64) → List (BitVec 64) → SepProp
  | (kp, kbs, pA, sA), _, [r0] => (prostDecodeErrorFromCallSpec m.Heap m.Block kp .full kbs pA sA (32 + m.mallocStackNeed)).post {} { x0 := r0 }
  | _, _, _ => ⌜False⌝

private def skipExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac) : Arm64EnvCtx :=
  (((Arm64EnvCtx.empty (skipSymAddr pl) skipCallConvs)
    |>.withCallFam 0 1 (fun p => mkV4GprSpec 1 3 0 (slicePre m dq p) (slicePost m dq p)))
    |>.withCallFam 2 2 (fun p => mkV4GprSpec 2 1 2 (slowPre m dq p) (slowPost m dq p)))
    |>.withCallFam 3 3 (fun p => mkV4GprSpec 3 1 1 (errFromPre m p) (errFromPost m p))

private theorem skipExt_slice {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac) (p : BitVec 64 × BitVec 64 × List (BitVec 8) × Nat × Nat) :
    (skipExt m dq).calls 0 1 (mkV4GprSpec 1 3 0 (slicePre m dq p) (slicePost m dq p)) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩))

private theorem skipExt_slow {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac) (p : BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × Nat × Nat) :
    (skipExt m dq).calls 2 2 (mkV4GprSpec 2 1 2 (slowPre m dq p) (slowPost m dq p)) :=
  Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩)

private theorem skipExt_errFrom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac) (p : BitVec 64 × List (BitVec 8) × Nat × Nat) :
    (skipExt m dq).calls 3 3 (mkV4GprSpec 3 1 1 (errFromPre m p) (errFromPost m p)) :=
  Or.inl ⟨rfl, rfl, p, rfl⟩

private theorem protoSkipField_noTls : fnUsesTlsBase protoSkipField_l1 = false := by decide +kernel

private theorem skipExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (dq : Dfrac)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m) (hslow : DecodeVarintSlowOk onExit pl ctx m) (d : Nat) :
    Arm64ExtSound onExit ctx (skipExt m dq) (skipStackOf m.mallocStackNeed d) .sysv := by
  unfold skipExt
  refine arm64ExtSound_withCallFam_abiCallOk_gpr
    (abiSpec := fun ⟨kp, kbs, pA, sA⟩ => prostDecodeErrorFromCallSpec m.Heap m.Block kp .full kbs pA sA (32 + m.mallocStackNeed))
    (arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun ⟨bp, sl, dp, bs, pA, sA⟩ => decodeVarintSlowCallSpec (96 + m.mallocStackNeed) bp sl dp .full dq bs
        (⌜mallocPhysCost 72 ≤ pA ∧ mallocSlotsCost 72 ≤ sA⌝ ∗ m.Heap pA sA)
        (fun kindBs boxPtr => ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗ m.Heap (pA - mallocPhysCost 72) (sA - mallocSlotsCost 72)))
      (arm64ExtSound_withCallFam_abiCallOk_gpr
        (abiSpec := fun ⟨o, dp, bs, pA, sA⟩ => decodeVarintSliceSpec m.Heap m.Block o dp dq bs pA sA m.mallocStackNeed)
        (arm64ExtSound_empty (skipSymAddr pl) skipCallConvs (skipStackOf m.mallocStackNeed d)) rfl
        (fun _ => by simp only [decodeVarintSliceSpec, skipStackOf]; omega)
        (fun ⟨_, _, _, _, _⟩ _ => Entails.rfl)
        (fun ⟨_, _, bs, _, _⟩ _ _ => by dsimp only [slicePost, decodeVarintSliceSpec]; cases decodeVarint bs <;> exact Entails.rfl)
        (fun ⟨o, dp, bs, pA, sA⟩ => by
          simpa only [Arm64EnvCtx.empty, skipSymAddr] using decode_varint_slice_atom_ok m o dp dq bs pA sA hpl hcodecs hwire))
      rfl
      (fun _ => by simp only [decodeVarintSlowCallSpec, skipStackOf]; omega)
      (fun ⟨_, _, _, _, _, _⟩ _ => by
        dsimp only [slowPre, decodeVarintSlowCallSpec, SliceRefOwn]
        refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ => pure_sepConj_intro_left ⟨h1, h2, h3⟩ ?_
        exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨h4, h5⟩ Entails.rfl)))))
      (fun ⟨bp, sl, dp, bs, pA, sA⟩ rb rb' => by
        change _ ⊢ slowPost m dq (bp, sl, dp, bs, pA, sA) [rb.x0] [rb'.x0, rb'.x1]
        dsimp only [slowPost, decodeVarintSlowCallSpec, DecodeVarintSlowPost]; cases varintSlow bs <;> exact Entails.rfl)
      (fun ⟨bp, sl, dp, bs, pA, sA⟩ => by
        simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, skipSymAddr] using hslow bp sl dp .full dq bs pA sA))
    rfl
    (fun _ => by simp only [prostDecodeErrorFromCallSpec, skipStackOf]; omega)
    (fun ⟨_, _, _, _⟩ _ => Entails.rfl)
    (fun ⟨_, _, _, _⟩ _ _ => Entails.rfl)
    (fun ⟨kp, kbs, pA, sA⟩ => by
      simpa only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, skipSymAddr] using hwire.prost_err_from_ok kp .full kbs pA sA)

private theorem skipLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [hPers : SepPersistent ctx] (m : MallocngIface onExit pl) (dq : Dfrac)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m) (hslow : DecodeVarintSlowOk onExit pl ctx m) :
    Arm64ProgLinkedDepth onExit ctx skipProg (skipExt m dq) (skipStackOf m.mallocStackNeed) .sysv := by
  have hCode : ctx ⊢ CodeAtomLoaded prostSkipFieldAtom pl := Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  have hVen : ctx ⊢ AtomVeneersLoaded prostSkipFieldAtom pl := Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  refine arm64ProgLinkedDepth_single (fun d => skipExt_sound m dq hpl hcodecs hwire hslow d) rfl ?_
  intro d envCtx _ _ _ hEnv
  rw [show skipStackOf m.mallocStackNeed (d + 1) 1 = protoSkipField_hints.frameSize + (96 * d + 192 + m.mallocStackNeed) by
    simp only [skipStackOf, protoSkipField_hints]; omega]
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit prostSkipFieldAtom pl ctx
    skipCallConvs (aapcs64CallConv 4 1 0 0 false) protoSkipField_hints protoSkipField_l1 envCtx
    (96 * d + 192 + m.mallocStackNeed) (fun desc => skipStackOf m.mallocStackNeed d desc.sym)
    rfl (fun _ h => h) protoSkipField_noTls hCode hVen protoSkipField_cert1
    (fun desc hmem => by
      simp only [protoSkipField_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> (simp only [skipStackOf]; omega))
    (fun desc calleeCc sig spec hmem hLk hSig hCall => by
      simp only [protoSkipField_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;>
        (dsimp only at hLk hSig hCall ⊢; refine ⟨rfl, ?_⟩
         first | rw [LinkPlacement.resolveTarget_atom_zero] | rw [LinkPlacement.resolveTarget_sym_zero]
         exact hEnv _ _ calleeCc sig spec hLk hSig hCall))
    (fun _ h => by cases h)
  exact (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := protoSkipField_l2) (fnLo := protoSkipField_l1)
    (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased ctx hPers protoSkipField_l1 protoSkipField_l2
      (ProofLib.V4.L2.L2Hints.canonical .erased) (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch) protoSkipField_cert2) hL1).forget

/-! ## 3. Shared Block Helpers (`skip_blk*`) -/

private structure SkipCtx (ab : AllocaId → BitVec 64) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : Prop where
  sp0 : (ab 0).toNat + 48 ≤ 2 ^ 64
  bs_lt : bs.length < 2 ^ 64
  p_le : mallocPhysCost 72 ≤ physAvail
  s_le : mallocSlotsCost 72 ≤ slotsAvail
  bpp_bd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64
  sl_bd : slicePtr.toNat + 16 ≤ 2 ^ 64
  data_bd : dataPtr.toNat + bs.length ≤ 2 ^ 64

private theorem midAllocaRes_48 (ab : AllocaId → BitVec 64) :
    midAllocaRes AtomSep.IPM.instIpmLogicAtomSep protoSkipField_l2.allocas ab = (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp) := rfl

private theorem alloca48_intro (ab : AllocaId → BitVec 64) (h : (ab 0).toNat + 48 ≤ 2 ^ 64) :
    ptsToUninit (ab 0) 48 ⊢ midAllocaRes AtomSep.IPM.instIpmLogicAtomSep protoSkipField_l2.allocas ab := by
  rw [midAllocaRes_48]; exact pure_sepConj_intro_left h (by sep_perm)

private theorem pure_drop (P : Prop) : (⌜P⌝ : SepProp) ⊢ emp := AtomSep.pure_elim fun _ => Entails.rfl

private theorem slow_none_elim {A B C D E F G : SepProp} {P : Prop} (h : P → (A ∗ B ∗ C ∗ D ∗ E ∗ F) ⊢ G) :
    (A ∗ B ∗ C ∗ D ∗ ⌜P⌝ ∗ E ∗ F) ⊢ G := Entails.trans (by sep_perm) (pure_sepConj_elim_left h)

private theorem bupd_sp48_0_frame (ab : AllocaId → BitVec 64) (val n : BitVec 64) (hsp0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (F : SepProp) :
    (ptsToU32 (ab 0) .full 0#32 ∗ ptsToU32 (ab 0 + 4#64) .full 0#32 ∗ ptsToU64 (ab 0 + 8#64) .full val ∗
     ptsToU64 (ab 0 + 16#64) .full n ∗ ptsToUninit (ab 0 + 24#64) 24 ∗ F) ⊢ |==> (ptsToUninit (ab 0) 48 ∗ F) :=
  Entails.trans (by sep_perm) (Entails.trans (bupd_pair (bupd_sp48_0 (ab 0) val n hsp0) (bupd_intro F)) (bupd_mono (by sep_perm)))

private theorem ptsTo_split_last_m1 (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (hne : bs ≠ []) (hlt : bs.length < 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq bs.dropLast ∗ ptsTo (p + BitVec.ofNat 64 bs.length + 0xffffffffffffffff#64) dq [bs.getLast hne]) := by
  obtain ⟨pLast, hpLast, hspl⟩ := ptsTo_split_last_at_m1 p dq bs hne hlt
  rwa [show pLast = p + BitVec.ofNat 64 bs.length + 0xffffffffffffffff#64 by bv_omega] at hspl

section SkipBlocks
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {m : MallocngIface onExit pl} {wt : WireType} {tag : BitVec 32} {depth d : Nat}
  {bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
  {physAvail slotsAvail : Nat} {ab : AllocaId → BitVec 64}

private def skipValPost (m : MallocngIface onExit pl) (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : List Val → SepProp
  | [.int .w64 r0] => (prostSkipFieldSpec m.Heap m.Block wt tag depth bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail m.mallocStackNeed).post {} { x0 := r0 }
  | _ => ⌜False⌝

private abbrev skipPost (m : MallocngIface onExit pl) (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (ab : AllocaId → BitVec 64) (r : List Val) : SepProp :=
  |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep protoSkipField_l2.allocas ab ∗
    skipValPost m wt tag depth bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail r)

private abbrev skipWpBlk (m : MallocngIface onExit pl) (dq : Dfrac) (d : Nat)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArchN arm64V4Arch .erased skipProg (skipExt m dq) { tlsBase := 0#64 } (fun o _ => onExit o) d)
    .erased (skipExt m dq) { tlsBase := 0#64 } protoSkipField_l2 ab post post (fun o _ => onExit o) blk args

local notation "skipSt(" slA ", " slB ")" =>
  (ptsToUninit (ab 0) 48 ∗ ptsToU64 bufPtrPtr Dfrac.full slicePtr ∗ ptsToU64 slicePtr Dfrac.full slA ∗
   ptsToU64 (slicePtr + 8#64) Dfrac.full slB ∗ ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail)

local notation "skipStB(" slA ", " slB ", " bs' ")" =>
  (ptsToUninit (ab 0) 48 ∗ ptsToU64 bufPtrPtr Dfrac.full slicePtr ∗ ptsToU64 slicePtr Dfrac.full slA ∗
   ptsToU64 (slicePtr + 8#64) Dfrac.full slB ∗ ptsTo dataPtr dq bs' ∗ m.Heap physAvail slotsAvail)

private theorem skipWpBlk_bupd_pre {k : List Val → SepProp} {blk : BlockId} {args : List Val} {P Q : SepProp}
    (hBupd : P ⊢ |==> Q)
    (hCont : Q ⊢ skipWpBlk m dq d ab (fun r => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep protoSkipField_l2.allocas ab ∗ k r)) blk args)
    (hAbs : blockAbsorbsBupd protoSkipField_l2 16 blk true = true := by decide +kernel) :
    P ⊢ skipWpBlk m dq d ab (fun r => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep protoSkipField_l2.allocas ab ∗ k r)) blk args :=
  Entails.trans hBupd (Entails.trans (bupd_mono hCont)
    (wpBlockTerm_bupd_of_absorbsN (A := arm64V4Arch) (fun _ _ => Entails.of_eq (bupd_trans _)) hAbs))

private theorem skip_materialize_call {sym : SymId} {cc : ProofLib.V4.CallConvId} {argVars : List ProofLib.V4.VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} (addr : BitVec 64) (len : Nat) (R : SepProp)
    (h : ∀ bs' : List (BitVec 8), bs'.length = len → (ptsTo addr .full bs' ∗ R) ⊢
      wpOps (progArchN arm64V4Arch .erased skipProg (skipExt m dq) { tlsBase := 0#64 } (fun o _ => onExit o) d)
        .erased (skipExt m dq) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k) :
    (ptsToUninit addr len ∗ R) ⊢
      wpOps (progArchN arm64V4Arch .erased skipProg (skipExt m dq) { tlsBase := 0#64 } (fun o _ => onExit o) d)
        .erased (skipExt m dq) { tlsBase := 0#64 } ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  (ProofLib.Core.V5.instElimUninitWpOpsProgCallN arm64V4Arch skipProg (skipExt m dq) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) d sym cc argVars rest env k).elim_uninit addr len R h

private theorem bupd_slow_err (m : MallocngIface onExit pl) (slicePtr slA slB errBox : BitVec 64)
    (padBs : List (BitVec 8)) (hpad : padBs.length = 40) :
    (ptsToU64 slicePtr .full slA ∗ ptsToU64 (slicePtr + 8#64) .full slB ∗
     ProstDecodeErrorInnerOwn m.Block errBox (leBytes64 invalidVarintKindWord ++ padBs) 0 []) ⊢
    |==> (ptsToUninit slicePtr 16 ∗ ProstDecodeErr0Own m.Block errBox) := by
  sep_rw [prostDecodeErr0Own_of_inner m.Block errBox (leBytes64 invalidVarintKindWord ++ padBs)
    (prostKindNonOwning_of_word (k := 1) padBs hpad (by decide +kernel) rfl)]
  exact Entails.trans (by sep_perm) (Entails.trans (bupd_pair (slice16_to_uninit slicePtr slA slB) (bupd_intro _)) (bupd_mono (by sep_perm)))

private theorem skip_blk46 (errBox : BitVec 64) (hc : SkipCtx ab bufPtrPtr slicePtr dataPtr bs physAvail slotsAvail)
    (hnone : skipField (2 * bs.length + 2) depth tag.toNat wt bs = none) :
    (ptsToUninit (ab 0) 48 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
     ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block errBox ∗ m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)) ⊢
    skipWpBlk m dq d ab (skipPost m wt tag depth bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab) 46 [.int .w64 errBox] := by
  prog_steps_block; dsimp only [skipPost, skipValPost, prostSkipFieldSpec]; simp only [hnone]
  sep_rw [alloca48_intro ab hc.sp0]; exact Entails.trans (by sep_perm) (bupd_intro _)

private theorem skip_blk58_ops (kindBs : List (BitVec 8)) (slA slB : BitVec 64)
    (hc : SkipCtx ab bufPtrPtr slicePtr dataPtr bs physAvail slotsAvail)
    (hnone : skipField (2 * bs.length + 2) depth tag.toNat wt bs = none) (hklen : kindBs.length = 48) (hkind_no : ProstKindNonOwning kindBs) :
    (ptsTo (ab 0) .full kindBs ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full slA ∗
     ptsToU64 (slicePtr + 8#64) .full slB ∗ ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) ⊢
    wpOps (progArchN arm64V4Arch .erased skipProg (skipExt m dq) { tlsBase := 0#64 } (fun o _ => onExit o) d)
      .erased (skipExt m dq) { tlsBase := 0#64 } ab (fun o _ => onExit o) [.call 3 3 [0]] [.int .w64 (ab 0)]
      (fun env' => wpTerm (progArchN arm64V4Arch .erased skipProg (skipExt m dq) { tlsBase := 0#64 } (fun o _ => onExit o) d)
        .erased (skipExt m dq) 58 (skipWpBlk m dq d ab (skipPost m wt tag depth bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab))
        (skipPost m wt tag depth bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab)
        (skipPost m wt tag depth bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab) (.ret [0]) env') := by
  have ⟨_, _, hp_le, hs_le, _, _, _⟩ := hc
  prog_ext_call! (skipExt_errFrom m dq (ab 0, kindBs, physAvail, slotsAvail)) => errBox
  prog_steps_block; dsimp only [skipPost, skipValPost, prostSkipFieldSpec]; simp only [hnone]
  sep_rw [prostDecodeErr0Own_of_inner m.Block errBox kindBs hkind_no]
  exact Entails.trans (by sep_perm)
    (Entails.trans (bupd_pair (Entails.trans (bupd_u (a := ab 0) (bs := kindBs) (n := 48) hklen) (bupd_mono (alloca48_intro ab hc.sp0)))
      (bupd_pair (slice16_to_uninit slicePtr slA slB) (bupd_intro _))) (bupd_mono (by sep_perm)))

private theorem skip_blk58_16 (k : Nat) (w1 slA slB : BitVec 64)
    (hc : SkipCtx ab bufPtrPtr slicePtr dataPtr bs physAvail slotsAvail)
    (hnone : skipField (2 * bs.length + 2) depth tag.toNat wt bs = none) (hk : k < 11) :
    (ptsToU64 (ab 0) .full (0x8000000000000000#64 + BitVec.ofNat 64 k) ∗ ptsToU64 (ab 0 + 8#64) .full w1 ∗ ptsToUninit (ab 0 + 16#64) 32 ∗
     ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full slA ∗ ptsToU64 (slicePtr + 8#64) .full slB ∗
     ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) ⊢
    skipWpBlk m dq d ab (skipPost m wt tag depth bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab) 58 [] := by
  prog_steps_block
  refine Entails.trans (by sep_perm) (skip_materialize_call (ab 0 + 16#64) 32 _ fun pad32 hpad32 => ?_)
  refine Entails.trans ?_ (skip_blk58_ops (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ (leBytes64 w1 ++ pad32)) slA slB
    hc hnone (by simp [hpad32]) (prostKindNonOwning_of_word (leBytes64 w1 ++ pad32) (by simp [hpad32]) hk rfl))
  sep_rw [Entails.of_eq (sp48_merge_16 (ab 0) (0x8000000000000000#64 + BitVec.ofNat 64 k) w1 pad32 hpad32)]; sep_perm

private theorem skip_blk57 (k : Nat) (slA slB : BitVec 64)
    (hc : SkipCtx ab bufPtrPtr slicePtr dataPtr bs physAvail slotsAvail)
    (hnone : skipField (2 * bs.length + 2) depth tag.toNat wt bs = none) (hk : k < 11) :
    skipSt(slA, slB) ⊢
    skipWpBlk m dq d ab (skipPost m wt tag depth bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab)
      57 [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  refine Entails.trans (by rw [uninit_split2 (a := ab 0) (a' := ab 0 + 8#64) (m := 8) (n := 40)]; sep_perm) ?_
  prog_steps_block; prog_steps_block
  refine Entails.trans (by sep_perm) (skip_materialize_call (ab 0 + 8#64) 40 _ fun pad40 hpad40 => ?_)
  refine Entails.trans ?_ (skip_blk58_ops (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ pad40) slA slB
    hc hnone (by simp [hpad40]) (prostKindNonOwning_of_word pad40 hpad40 hk rfl))
  rw [ptsTo_encodeLE_w64]
  sep_rw [Entails.of_eq (sp48_merge_8 (ab 0) (0x8000000000000000#64 + BitVec.ofNat 64 k) pad40 hpad40)]; sep_perm

private theorem skip_blk34 (slA slB : BitVec 64) (hc : SkipCtx ab bufPtrPtr slicePtr dataPtr bs physAvail slotsAvail)
    (hnone : skipField (2 * bs.length + 2) depth tag.toNat wt bs = none) :
    skipSt(slA, slB) ⊢ skipWpBlk m dq d ab (skipPost m wt tag depth bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab) 34 [] := by
  prog_steps_block
  rw [show (0x8000000000000001#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 1 by decide +kernel]
  exact skip_blk57 1 slA slB hc hnone (by decide +kernel)

private theorem skip_blk45 (slA slB boxPtr : BitVec 64) (pad8 : List (BitVec 8))
    (hc : SkipCtx ab bufPtrPtr slicePtr dataPtr bs physAvail slotsAvail)
    (hnone : skipField (2 * bs.length + 2) depth tag.toNat wt bs = none) (hpad8 : pad8.length = 8) :
    (ptsToU32 (ab 0) .full 1#32 ∗ ptsToU32 (ab 0 + 4#64) .full 0#32 ∗ ptsToU64 (ab 0 + 8#64) .full boxPtr ∗
     ptsTo (ab 0 + 16#64) .full pad8 ∗ ptsToUninit (ab 0 + 24#64) 24 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
     ptsToU64 slicePtr .full slA ∗ ptsToU64 (slicePtr + 8#64) .full slB ∗ ptsTo dataPtr dq bs ∗
     ProstDecodeErr0Own m.Block boxPtr ∗ m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)) ⊢
    skipWpBlk m dq d ab (skipPost m wt tag depth bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab) 45 [] := by
  prog_steps_block
  refine skipWpBlk_bupd_pre (Q := ptsToUninit (ab 0) 48 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
    ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block boxPtr ∗ m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)) ?_ (skip_blk46 boxPtr hc hnone)
  exact Entails.trans (by sep_perm) (Entails.trans (bupd_pair (bupd_sp48_1 (ab 0) boxPtr pad8 hc.sp0 hpad8)
    (bupd_pair (slice16_to_uninit slicePtr slA slB) (bupd_intro _))) (bupd_mono (by sep_perm)))

private theorem skip_blk59 (curBs : List (BitVec 8)) (n : BitVec 64)
    (hc : SkipCtx ab bufPtrPtr slicePtr dataPtr bs physAvail slotsAvail) (hcur_le : curBs.length ≤ bs.length) (hn_le : n.toNat ≤ curBs.length)
    (hsome : skipField (2 * bs.length + 2) depth tag.toNat wt bs = some (curBs.drop n.toNat)) :
    skipSt(dataPtr + BitVec.ofNat 64 (bs.length - curBs.length), BitVec.ofNat 64 curBs.length) ⊢
    skipWpBlk m dq d ab (skipPost m wt tag depth bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab)
      59 [.int .w64 n, .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 curBs.length)] := by
  prog_steps_block; dsimp only [skipPost, skipValPost, prostSkipFieldSpec]; simp only [hsome]
  have hlen_d : (curBs.drop n.toNat).length = curBs.length - n.toNat := List.length_drop
  have hptr : dataPtr + BitVec.ofNat 64 (bs.length - curBs.length) + n = dataPtr + BitVec.ofNat 64 (bs.length - (curBs.drop n.toNat).length) := by
    rw [hlen_d]; conv_lhs => rw [show n = BitVec.ofNat 64 n.toNat by apply BitVec.eq_of_toNat_eq; simp]
    have hcc := cursor_chain_ptr dataPtr hc.bs_lt hcur_le (show curBs.length - n.toNat ≤ curBs.length by omega)
    rwa [show curBs.length - (curBs.length - n.toNat) = n.toNat by omega] at hcc
  have hrem : BitVec.ofNat 64 curBs.length - n = BitVec.ofNat 64 (curBs.drop n.toNat).length := by
    rw [hlen_d]; apply BitVec.eq_of_toNat_eq
    have hle_bv : n ≤ BitVec.ofNat 64 curBs.length := by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hc.bs_lt; omega)]; exact hn_le
    rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hc.bs_lt; omega), Nat.mod_eq_of_lt (by have := hc.bs_lt; omega)]
  rw [hptr, hrem, ptsTo_encodeLE_w64, ptsTo_encodeLE_w64]
  have hadv := cursor_advance_bound hc.data_bd (by rw [hlen_d]; omega : bs.length - (curBs.drop n.toNat).length ≤ bs.length)
  rw [show bs.length - (bs.length - (curBs.drop n.toNat).length) = (curBs.drop n.toNat).length by omega] at hadv
  sep_rw [alloca48_intro ab hc.sp0]
  sep_rw [cur_pack bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - (curBs.drop n.toNat).length)) (curBs.drop n.toNat) hc.bpp_bd hc.sl_bd hadv]
  refine Entails.trans ?_ (Entails.trans (sepConj_mono_right _ (pure_sepConj_intro_left trivial Entails.rfl)) (bupd_intro _))
  sep_perm

private theorem skip_blk41 (curBs : List (BitVec 8)) (hc : SkipCtx ab bufPtrPtr slicePtr dataPtr bs physAvail slotsAvail)
    (hcur_le : curBs.length ≤ bs.length) (hsome : skipField (2 * bs.length + 2) depth tag.toNat wt bs = some curBs) :
    skipSt(dataPtr + BitVec.ofNat 64 (bs.length - curBs.length), BitVec.ofNat 64 curBs.length) ⊢
    skipWpBlk m dq d ab (skipPost m wt tag depth bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab) 41 [.int .w64 bufPtrPtr] := by
  prog_steps_block
  exact Entails.trans (by sep_perm) (skip_blk59 curBs 0#64 hc hcur_le (by simp) (by simpa using hsome))

private theorem skip_blk55 (curBs : List (BitVec 8)) (n : BitVec 64)
    (hc : SkipCtx ab bufPtrPtr slicePtr dataPtr bs physAvail slotsAvail) (hcur_le : curBs.length ≤ bs.length)
    (hskip : skipField (2 * bs.length + 2) depth tag.toNat wt bs = skipBytes n.toNat curBs) :
    skipSt(dataPtr + BitVec.ofNat 64 (bs.length - curBs.length), BitVec.ofNat 64 curBs.length) ⊢
    skipWpBlk m dq d ab (skipPost m wt tag depth bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab) 55 [.int .w64 n, .int .w64 bufPtrPtr] := by
  prog_steps_block; prog_branch
  · rename_i hle
    have hn_le : n.toNat ≤ curBs.length := by rw [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hc.bs_lt; omega)] at hle; exact hle
    exact Entails.trans (by sep_perm) (skip_blk59 curBs n hc hcur_le hn_le (by rw [hskip]; unfold skipBytes; simp [Nat.not_lt.mpr hn_le]))
  · rename_i hle
    have hn_gt : curBs.length < n.toNat := by rw [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hc.bs_lt; omega)] at hle; omega
    prog_steps_block
    rw [show (0x8000000000000007#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 7 by decide +kernel]
    exact Entails.trans (by sep_perm) (skip_blk57 7 (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length))
      (BitVec.ofNat 64 curBs.length) hc (by rw [hskip]; unfold skipBytes; simp [hn_gt]) (by decide +kernel))

/-! ## 4. Wire-Type Phase Lemmas (`.varint`, `.lengthDelimited`, `.startGroup`) -/

private theorem skip_varint (depth' : Nat) (hc : SkipCtx ab bufPtrPtr slicePtr dataPtr bs physAvail slotsAvail) :
    skipSt(dataPtr, BitVec.ofNat 64 bs.length) ⊢
    skipWpBlk m dq (depth' + 1) ab (skipPost m .varint tag (depth' + 1) bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab) 9 [.int .w64 bufPtrPtr] := by
  have ⟨hsp0, hbs_lt, hp_le, hs_le, _, _, hdata_bd⟩ := hc
  prog_steps_block; prog_branch
  · rename_i hempty; have hnil := nil_of_len_beq0 hbs_lt hempty; subst hnil
    exact skip_blk34 dataPtr (BitVec.ofNat 64 [].length) hc (by unfold skipField; rfl)
  · rename_i hempty
    cases bs with
    | nil => simp at hempty
    | cons b0 rest0 =>
      have hpeel := ptsTo_peel1 dataPtr dq b0 rest0 hdata_bd
      refine Entails.trans (by rw [hpeel]; sep_perm) ?_
      prog_steps_block; prog_branch
      · rename_i hb7
        have hB37 : (∃ hne : b0 :: rest0 ≠ [], 11 ≤ (b0 :: rest0).length ∨ ((b0 :: rest0).getLast hne).getLsbD 7 = false) →
            skipStB(dataPtr, BitVec.ofNat 64 (b0 :: rest0).length, b0 :: rest0) ⊢
            skipWpBlk m dq (depth' + 1) ab (skipPost m .varint tag (depth' + 1) bufPtrPtr slicePtr dataPtr dq (b0 :: rest0) physAvail slotsAvail ab)
              37 [.int .w64 dataPtr, .int .w64 (BitVec.ofNat 64 (b0 :: rest0).length), .int .w64 bufPtrPtr, .int .w64 slicePtr] := by
          intro hcond
          refine Entails.trans (by rw [uninit_split2 (a := ab 0) (a' := ab 0 + 24#64) (m := 24) (n := 24)]; sep_perm) ?_
          prog_steps_block
          prog_ext_call! (skipExt_slice m dq (ab 0, dataPtr, b0 :: rest0, physAvail, slotsAvail)) => _
          · exact ⟨rfl, rfl, rfl, hcond, hbs_lt, by omega, hdata_bd, hp_le, hs_le⟩
          cases hdec : decodeVarint (b0 :: rest0) with
          | some p =>
            obtain ⟨val, bs'⟩ := p; dsimp only []
            obtain ⟨hle', hnot_lt, hsub_len⟩ := decodeVarint_some_adv hdec hbs_lt
            refine Entails.trans (by rw [ptsToU64_0_split32 (ab 0) (by omega)]; sep_perm) ?_
            prog_steps_block; prog_steps_block
            prog_branch_false by rw [Bool.eq_false_iff]; simpa [BitVec.ult] using hnot_lt
            prog_steps_block
            refine skipWpBlk_bupd_pre (Q := skipStB(dataPtr, BitVec.ofNat 64 (b0 :: rest0).length, b0 :: rest0))
              (Entails.trans (by sep_perm) (Entails.trans (bupd_sp48_0_frame ab val (BitVec.ofNat 64 ((b0 :: rest0).length - bs'.length)) hsp0 _) (bupd_mono (by sep_perm)))) ?_
            prog_steps_block; rw [hsub_len, ptsTo_encodeLE_w64, ptsTo_encodeLE_w64]
            exact Entails.trans (by sep_perm) (skip_blk41 bs' hc hle' (by unfold skipField skipScalar; simp [hdec]))
          | none =>
            dsimp only []; simp only [AtomSep.sepExists_sepConj_left, sepConj_assoc]
            refine sepExists_elim fun boxPtr => sepExists_elim fun pad8 => pure_sepConj_elim_left fun hpad8 => ?_
            refine Entails.trans (by rw [ptsToU64_1_split32 (ab 0) (by omega)]; sep_perm) ?_
            prog_steps_block
            exact Entails.trans (by sep_perm) (skip_blk45 dataPtr (BitVec.ofNat 64 (b0 :: rest0).length) boxPtr pad8 hc (by unfold skipField skipScalar; simp [hdec]) hpad8)
        prog_steps_block; prog_branch
        · rename_i hgt10; refine Entails.trans ?_ (hB37 ⟨by simp, Or.inl (gt10_to_ge11 hbs_lt hgt10)⟩); sep_rw [Entails.of_eq hpeel.symm]; sep_perm
        · have hneL : b0 :: rest0 ≠ [] := by simp
          have hspl := ptsTo_split_last_m1 dataPtr dq (b0 :: rest0) hneL hbs_lt
          refine Entails.trans (by sep_rw [Entails.of_eq hpeel.symm]; rw [hspl]; sep_perm) ?_
          prog_steps_block; prog_branch
          · prog_steps_block; refine Entails.trans (by sep_rw [Entails.of_eq hspl.symm]; sep_perm) ?_
            prog_ext_call! (skipExt_slow m dq (bufPtrPtr, slicePtr, dataPtr, b0 :: rest0, physAvail, slotsAvail)) => (rv0, rv1)
            dsimp only [DecodeVarintSlowPost, SliceRefOwn]
            cases hvs : varintSlow (b0 :: rest0) with
            | some p =>
              obtain ⟨val, k⟩ := p; dsimp only []; simp only [sepConj_assoc]
              refine pure_sepConj_elim_left fun ⟨hrv0, hrv1⟩ => ?_; subst rv0 rv1
              sep_rw [pure_drop (mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail)]
              have ⟨_, hk_le, hdec⟩ := (varintSlow_some_iff (b0 :: rest0) val k).mp hvs
              let bs' := (b0 :: rest0).drop k; have hlen' : bs'.length = (b0 :: rest0).length - k := List.length_drop
              have hk_eq : (b0 :: rest0).length - bs'.length = k := by omega
              prog_steps_block; rw [← hlen', ← hk_eq]
              exact Entails.trans (by sep_perm) (skip_blk41 bs' hc (by omega) (by unfold skipField skipScalar; simp [hdec, bs']))
            | none =>
              dsimp only []; simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right, sepConj_assoc]
              refine sepExists_elim fun padBs => slow_none_elim fun ⟨hrv0, hpadBs⟩ => ?_; subst rv0
              have hdec_none := decodeVarint_none_of_varintSlow_none hvs
              prog_steps_block; prog_steps_block; dsimp only [skipPost, skipValPost, prostSkipFieldSpec]
              simp only [show skipField (2 * (b0 :: rest0).length + 2) (depth' + 1) tag.toNat .varint (b0 :: rest0) = none by unfold skipField skipScalar; simp [hdec_none]]
              sep_rw [alloca48_intro ab hsp0]
              exact Entails.trans (by sep_perm) (Entails.trans (bupd_pair (bupd_slow_err m slicePtr
                (dataPtr + BitVec.ofNat 64 (min 10 (b0 :: rest0).length))
                (BitVec.ofNat 64 ((b0 :: rest0).length - min 10 (b0 :: rest0).length)) rv1 padBs hpadBs) (bupd_intro _)) (bupd_mono (by sep_perm)))
          · rename_i hlast7; refine Entails.trans ?_ (hB37 ⟨hneL, Or.inr (bit7_false_of_sext32 hlast7)⟩); sep_rw [Entails.of_eq hspl.symm]; sep_perm
      · rename_i hb7
        have hdec1 := decodeVarint_1byte_ok rest0 (bit7_false_of_sext32 hb7)
        obtain ⟨hsub1, hk1⟩ := cursor_adv1 b0 rest0 hbs_lt
        prog_steps_block; prog_enter; prog_steps_block
        refine Entails.trans ?_ (skip_blk41 rest0 hc (by simp) (by unfold skipField skipScalar; simp [hdec1]))
        sep_rw [Entails.of_eq hpeel.symm]; rw [hsub1, ← hk1, ptsTo_encodeLE_w64, ptsTo_encodeLE_w64]; sep_perm

private theorem skip_lenDelim (depth' : Nat) (hc : SkipCtx ab bufPtrPtr slicePtr dataPtr bs physAvail slotsAvail) :
    skipSt(dataPtr, BitVec.ofNat 64 bs.length) ⊢
    skipWpBlk m dq (depth' + 1) ab (skipPost m .lengthDelimited tag (depth' + 1) bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab) 13 [.int .w64 bufPtrPtr] := by
  have ⟨hsp0, hbs_lt, hp_le, hs_le, _, _, hdata_bd⟩ := hc
  prog_steps_block; prog_branch
  · rename_i hempty; have hnil := nil_of_len_beq0 hbs_lt hempty; subst hnil
    exact skip_blk34 dataPtr (BitVec.ofNat 64 [].length) hc (by unfold skipField; rfl)
  · rename_i hempty
    cases bs with
    | nil => simp at hempty
    | cons b0 rest0 =>
      have hpeel := ptsTo_peel1 dataPtr dq b0 rest0 hdata_bd
      refine Entails.trans (by rw [hpeel]; sep_perm) ?_
      prog_steps_block; prog_branch
      · rename_i hb7
        have hB44 : (∃ hne : b0 :: rest0 ≠ [], 11 ≤ (b0 :: rest0).length ∨ ((b0 :: rest0).getLast hne).getLsbD 7 = false) →
            skipStB(dataPtr, BitVec.ofNat 64 (b0 :: rest0).length, b0 :: rest0) ⊢
            skipWpBlk m dq (depth' + 1) ab (skipPost m .lengthDelimited tag (depth' + 1) bufPtrPtr slicePtr dataPtr dq (b0 :: rest0) physAvail slotsAvail ab)
              44 [.int .w64 dataPtr, .int .w64 (BitVec.ofNat 64 (b0 :: rest0).length), .int .w64 bufPtrPtr, .int .w64 slicePtr] := by
          intro hcond
          refine Entails.trans (by rw [uninit_split2 (a := ab 0) (a' := ab 0 + 24#64) (m := 24) (n := 24)]; sep_perm) ?_
          prog_steps_block
          prog_ext_call! (skipExt_slice m dq (ab 0, dataPtr, b0 :: rest0, physAvail, slotsAvail)) => _
          · exact ⟨rfl, rfl, rfl, hcond, hbs_lt, by omega, hdata_bd, hp_le, hs_le⟩
          cases hdec : decodeVarint (b0 :: rest0) with
          | some p =>
            obtain ⟨lenV, bs'⟩ := p; dsimp only []
            obtain ⟨hle', hnot_lt, hsub_len⟩ := decodeVarint_some_adv hdec hbs_lt
            refine Entails.trans (by rw [ptsToU64_0_split32 (ab 0) (by omega)]; sep_perm) ?_
            prog_steps_block; prog_steps_block
            prog_branch_false by rw [Bool.eq_false_iff]; simpa [BitVec.ult] using hnot_lt
            prog_steps_block
            refine skipWpBlk_bupd_pre (Q := skipStB(dataPtr, BitVec.ofNat 64 (b0 :: rest0).length, b0 :: rest0))
              (Entails.trans (by sep_perm) (Entails.trans (bupd_sp48_0_frame ab lenV (BitVec.ofNat 64 ((b0 :: rest0).length - bs'.length)) hsp0 _) (bupd_mono (by sep_perm)))) ?_
            prog_steps_block; rw [hsub_len, ptsTo_encodeLE_w64, ptsTo_encodeLE_w64]
            exact Entails.trans (by sep_perm) (skip_blk55 bs' lenV hc hle' (by unfold skipField skipScalar; simp [hdec]))
          | none =>
            dsimp only []; simp only [AtomSep.sepExists_sepConj_left, sepConj_assoc]
            refine sepExists_elim fun boxPtr => sepExists_elim fun pad8 => pure_sepConj_elim_left fun hpad8 => ?_
            refine Entails.trans (by rw [ptsToU64_1_split32 (ab 0) (by omega)]; sep_perm) ?_
            prog_steps_block
            exact Entails.trans (by sep_perm) (skip_blk45 dataPtr (BitVec.ofNat 64 (b0 :: rest0).length) boxPtr pad8 hc (by unfold skipField skipScalar; simp [hdec]) hpad8)
        prog_steps_block; prog_branch
        · rename_i hgt10; refine Entails.trans ?_ (hB44 ⟨by simp, Or.inl (gt10_to_ge11 hbs_lt hgt10)⟩); sep_rw [Entails.of_eq hpeel.symm]; sep_perm
        · have hneL : b0 :: rest0 ≠ [] := by simp
          have hspl := ptsTo_split_last_m1 dataPtr dq (b0 :: rest0) hneL hbs_lt
          refine Entails.trans (by sep_rw [Entails.of_eq hpeel.symm]; rw [hspl]; sep_perm) ?_
          prog_steps_block; prog_branch
          · prog_steps_block; refine Entails.trans (by sep_rw [Entails.of_eq hspl.symm]; sep_perm) ?_
            prog_ext_call! (skipExt_slow m dq (bufPtrPtr, slicePtr, dataPtr, b0 :: rest0, physAvail, slotsAvail)) => (rv0, rv1)
            dsimp only [DecodeVarintSlowPost, SliceRefOwn]
            cases hvs : varintSlow (b0 :: rest0) with
            | some p =>
              obtain ⟨lenV, k⟩ := p; dsimp only []; simp only [sepConj_assoc]
              refine pure_sepConj_elim_left fun ⟨hrv0, hrv1⟩ => ?_; subst rv0 rv1
              sep_rw [pure_drop (mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail)]
              have ⟨_, hk_le, hdec⟩ := (varintSlow_some_iff (b0 :: rest0) lenV k).mp hvs
              let bs' := (b0 :: rest0).drop k; have hlen' : bs'.length = (b0 :: rest0).length - k := List.length_drop
              have hk_eq : (b0 :: rest0).length - bs'.length = k := by omega
              prog_steps_block; prog_steps_block; rw [← hlen', ← hk_eq]
              exact Entails.trans (by sep_perm) (skip_blk55 bs' lenV hc (by omega) (by unfold skipField skipScalar; simp [hdec, bs']))
            | none =>
              dsimp only []; simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right, sepConj_assoc]
              refine sepExists_elim fun padBs => slow_none_elim fun ⟨hrv0, hpadBs⟩ => ?_; subst rv0
              have hdec_none := decodeVarint_none_of_varintSlow_none hvs
              prog_steps_block
              refine skipWpBlk_bupd_pre (Q := ptsToUninit (ab 0) 48 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
                ptsTo dataPtr dq (b0 :: rest0) ∗ ProstDecodeErr0Own m.Block rv1 ∗ m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72))
                (Entails.trans (by sep_perm) (Entails.trans (bupd_pair (bupd_slow_err m slicePtr
                  (dataPtr + BitVec.ofNat 64 (min 10 (b0 :: rest0).length))
                  (BitVec.ofNat 64 ((b0 :: rest0).length - min 10 (b0 :: rest0).length)) rv1 padBs hpadBs) (bupd_intro _)) (bupd_mono (by sep_perm))))
                (skip_blk46 rv1 hc (by unfold skipField skipScalar; simp [hdec_none]))
          · rename_i hlast7; refine Entails.trans ?_ (hB44 ⟨hneL, Or.inr (bit7_false_of_sext32 hlast7)⟩); sep_rw [Entails.of_eq hspl.symm]; sep_perm
      · rename_i hb7
        have hdec1 := decodeVarint_1byte_ok rest0 (bit7_false_of_sext64 hb7)
        obtain ⟨hsub1, hk1⟩ := cursor_adv1 b0 rest0 hbs_lt
        prog_steps_block; prog_enter; prog_steps_block
        refine Entails.trans ?_ (skip_blk55 rest0 (b0.signExtend 64) hc (by simp) (by unfold skipField skipScalar; simp [hdec1]))
        sep_rw [Entails.of_eq hpeel.symm]; rw [hsub1, ← hk1, ptsTo_encodeLE_w64, ptsTo_encodeLE_w64]; sep_perm

private abbrev skipIH (m : MallocngIface onExit pl) (bufPtrPtr slicePtr : BitVec 64) (dq : Dfrac) (physAvail slotsAvail depth' : Nat) : Prop :=
  ∀ (wtI : WireType) (tagI : BitVec 32) (dpI : BitVec 64) (bsI : List (BitVec 8)) (w0I x1I x3I : BitVec 64),
    (prostSkipFieldSpec m.Heap m.Block wtI tagI depth' bufPtrPtr slicePtr dpI dq bsI physAvail slotsAvail m.mallocStackNeed).pre
      { x0 := w0I, x1 := x1I, x2 := bufPtrPtr, x3 := x3I } ⊢
    wpProgCallN arm64V4Arch .erased skipProg (skipExt m dq) { tlsBase := 0#64 } (fun o _ => onExit o) (depth' + 1) 1 0
      [.int .w64 w0I, .int .w64 x1I, .int .w64 bufPtrPtr, .int .w64 x3I]
      (skipValPost m wtI tagI depth' bufPtrPtr slicePtr dpI dq bsI physAvail slotsAvail)

private abbrev skipLoopIH (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (tag : BitVec 32)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail depth' n' : Nat) : Prop :=
  ∀ (curBs : List (BitVec 8)), curBs.length ≤ n' → curBs.length ≤ bs.length → curBs = bs.drop (bs.length - curBs.length) →
    skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .startGroup bs = skipGroup (2 * curBs.length + 1) (depth' + 1) tag.toNat curBs →
    (ptsToUninit (ab 0) 48 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
     ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) ∗
     ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length) ∗ ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) ⊢
    skipWpBlk m dq (depth' + 1) ab (skipPost m .startGroup tag (depth' + 1) bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab)
      17 [.int .w64 bufPtrPtr, .int .w64 ((BitVec.ofNat 32 depth').zeroExtend 64), .int .w64 (tag.zeroExtend 64)]

private theorem skip_startGroup_key (depth' n' : Nat) (b0 : BitVec 8) (rest0 : List (BitVec 8))
    (ih : skipIH m bufPtrPtr slicePtr dq physAvail slotsAvail depth')
    (ih_loop : skipLoopIH m ab tag bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail depth' n')
    (hc : SkipCtx ab bufPtrPtr slicePtr dataPtr bs physAvail slotsAvail)
    (hdepth'_lt : depth' < 2 ^ 32) (hle_n : (b0 :: rest0).length ≤ n' + 1) (hcur_le : (b0 :: rest0).length ≤ bs.length)
    (hinv : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .startGroup bs = skipGroup (2 * (b0 :: rest0).length + 1) (depth' + 1) tag.toNat (b0 :: rest0))
    (key : BitVec 64) (rest : List (BitVec 8)) (hdec : decodeVarint (b0 :: rest0) = some (key, rest))
    (hrest_lt : rest.length < (b0 :: rest0).length) (hrest_drop : rest = bs.drop (bs.length - rest.length)) :
    skipSt(dataPtr + BitVec.ofNat 64 (bs.length - rest.length), BitVec.ofNat 64 rest.length) ⊢
    skipWpBlk m dq (depth' + 1) ab (skipPost m .startGroup tag (depth' + 1) bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab)
      26 [.int .w64 key, .int .w64 bufPtrPtr, .int .w64 ((BitVec.ofNat 32 depth').zeroExtend 64), .int .w64 (tag.zeroExtend 64)] := by
  have ⟨_, hbs_lt, hp_le, hs_le, hbpp_bd, hsl_bd, hdata_bd⟩ := hc
  prog_steps_block; prog_branch
  · rename_i hhi
    have hge32 : 2 ^ 32 ≤ key.toNat := by by_contra hlt; exact (bne_iff_ne.mp hhi) (beq_iff_eq.mp (key_hi32_iff.mpr (by omega)))
    refine Entails.trans (by rw [uninit_split2 (a := ab 0) (a' := ab 0 + 8#64) (m := 8) (n := 40), uninit_split2 (a := ab 0 + 8#64) (a' := ab 0 + 16#64) (m := 8) (n := 32)]; sep_perm) ?_
    prog_steps_block; prog_enter; prog_steps_block
    rw [show (9223372036854775817#64 - 5#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 4 by decide +kernel, ptsTo_encodeLE_w64, ptsTo_encodeLE_w64]
    exact Entails.trans (by sep_perm) (skip_blk58_16 4 key (dataPtr + BitVec.ofNat 64 (bs.length - rest.length))
      (BitVec.ofNat 64 rest.length) hc (by rw [hinv]; exact skipGroup_of_key_ge32 hdec hge32) (by decide +kernel))
  · rename_i hhi
    have hlt32 : key.toNat < 2 ^ 32 := key_hi32_iff.mp (by simpa [bne_eq_false_iff_eq, beq_iff_eq] using Bool.eq_false_iff.mpr hhi)
    prog_steps_block; prog_branch
    · rename_i hwt_ge
      have hwt_none : WireType.ofNat? (key.toNat % 8) = none := by rw [← key_and7_toNat]; exact wireType_ofNat_of_ge6 (BitVec.ule_iff_le.mp hwt_ge)
      refine Entails.trans (by rw [uninit_split2 (a := ab 0) (a' := ab 0 + 8#64) (m := 8) (n := 40), uninit_split2 (a := ab 0 + 8#64) (a' := ab 0 + 16#64) (m := 8) (n := 32)]; sep_perm) ?_
      prog_steps_block
      rw [show (0x8000000000000003#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 3 by decide +kernel, ptsTo_encodeLE_w64, ptsTo_encodeLE_w64]
      exact Entails.trans (by sep_perm) (skip_blk58_16 3 (key &&& 7#64) (dataPtr + BitVec.ofNat 64 (bs.length - rest.length))
        (BitVec.ofNat 64 rest.length) hc (by rw [hinv]; exact skipGroup_of_wt_none hdec hlt32 hwt_none) (by decide +kernel))
    · rename_i hwt_ge
      have hlt6 : (key &&& 7#64) < 6#64 := by rw [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat] at hwt_ge; rw [BitVec.lt_def, BitVec.toNat_ofNat]; omega
      obtain ⟨wtI, hwtI_some0, hwtI_eq⟩ := wireType_ofNat_of_lt6 hlt6
      have hwtI_some : WireType.ofNat? (key.toNat % 8) = some wtI := by rwa [← key_and7_toNat]
      prog_steps_block; prog_branch
      · rename_i htag0
        have ht0 : key.toNat / 8 = 0 := by have htn := congrArg BitVec.toNat (beq_iff_eq.mp htag0); rwa [lsr_w_3_toNat hlt32] at htn
        prog_steps_block
        rw [show (9223372036854775817#64 - 4#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 5 by decide +kernel]
        exact Entails.trans (by sep_perm) (skip_blk57 5 (dataPtr + BitVec.ofNat 64 (bs.length - rest.length))
          (BitVec.ofNat 64 rest.length) hc (by rw [hinv]; exact skipGroup_of_tag_zero hdec hlt32 hwtI_some ht0) (by decide +kernel))
      · rename_i htag0
        let tagI : BitVec 32 := (key.truncate 32) >>> 3
        have htagI_nat : tagI.toNat = key.toNat / 8 := lsr_w_3_toNat hlt32
        have htagI_pos : 1 ≤ key.toNat / 8 := by
          have hne : tagI ≠ 0#32 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr htag0)
          by_contra hlt1; exact hne (BitVec.eq_of_toNat_eq (by rw [htagI_nat]; change _ = 0; omega))
        have htz : ∀ v : BitVec 32, (v.zeroExtend 64).truncate 32 = v := fun v => by apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]
        prog_steps_block; prog_branch
        · rename_i hend
          have hwtI_end : wtI = .endGroup := by have h4 := beq_iff_eq.mp hend; rw [hwtI_eq] at h4; cases wtI <;> simp [WireType.toNat] at h4 ⊢
          subst hwtI_end; prog_steps_block; prog_branch
          · rename_i htne
            have ht_ne : key.toNat / 8 ≠ tag.toNat := by rw [← htagI_nat]; intro h; exact bne_iff_ne.mp htne (BitVec.eq_of_toNat_eq h)
            prog_steps_block
            rw [show (9223372036854775817#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 9 by decide +kernel]
            exact Entails.trans (by sep_perm) (skip_blk57 9 (dataPtr + BitVec.ofNat 64 (bs.length - rest.length))
              (BitVec.ofNat 64 rest.length) hc (by rw [hinv, skipGroup_endGroup hdec hlt32 hwtI_some htagI_pos]; simp [ht_ne]) (by decide +kernel))
          · rename_i htne
            have ht_eq : key.toNat / 8 = tag.toNat := by rw [← htagI_nat]; exact congrArg BitVec.toNat (bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr htne))
            prog_steps_block
            exact Entails.trans (by sep_perm) (skip_blk41 rest hc (by omega) (by rw [hinv, skipGroup_endGroup hdec hlt32 hwtI_some htagI_pos]; simp [ht_eq]))
        · rename_i hend
          have hwtI_ne : wtI ≠ .endGroup := by intro h; subst h; rw [hwtI_eq] at hend; simp [WireType.toNat] at hend
          have hinner := skipGroup_nonEndGroup (depth' := depth') (tag := tag.toNat) hdec hlt32 hwtI_some hwtI_ne htagI_pos
          have hsplit_r := ptsTo_split_at_drop (dq := dq) hdata_bd (by omega : rest.length ≤ bs.length) hrest_drop
          have hr_bd : (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)).toNat + rest.length ≤ 2 ^ 64 := by
            have hadv := cursor_advance_bound hdata_bd (by omega : bs.length - rest.length ≤ bs.length)
            rwa [show bs.length - (bs.length - rest.length) = rest.length by omega] at hadv
          have hwt_t8 : (BitVec.zeroExtend 64 (BitVec.truncate 32 (key &&& 7#64))).truncate 8 = BitVec.ofNat 8 wtI.toNat := by rw [hwtI_eq]; cases wtI <;> decide +kernel
          prog_steps_block
          have hIh := ih wtI tagI (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (key &&& 7#64))) (tagI.zeroExtend 64) ((BitVec.ofNat 32 depth').zeroExtend 64)
          dsimp only [prostSkipFieldSpec] at hIh
          have hIh' := Entails.trans (pure_sepConj_intro_left ⟨hwt_t8, htz tagI, rfl, htz (BitVec.ofNat 32 depth'), hdepth'_lt, by omega, hp_le, hs_le⟩ Entails.rfl) hIh
          refine Entails.trans (by rw [hsplit_r]; sep_rw [cur_pack bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest hbpp_bd hsl_bd hr_bd]; sep_perm) ?_
          prog_call! hIh'; intro rets
          match rets with
          | [.int .w64 rv] =>
            dsimp only [skipValPost, prostSkipFieldSpec]
            cases hsf : skipField (2 * rest.length + 2) depth' tagI.toNat wtI rest with
            | some nextBs =>
              dsimp only []; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hrv0 => ?_; subst rv
              obtain ⟨hnext_le, hnext_drop⟩ := skipField_some_suffix hsf
              have hnext_d := drop_chain (by omega : rest.length ≤ bs.length) hrest_drop hnext_le hnext_drop
              prog_steps_block; dsimp only [ProstBufCursorOwn]; simp only [sepConj_assoc]
              refine pure_sepConj_elim_left fun _ => ?_
              refine Entails.trans ?_ (ih_loop nextBs (by omega) hnext_d.1 hnext_d.2 (by rw [hinv, hinner, ← htagI_nat, hsf]))
              sep_rw [Entails.of_eq hsplit_r.symm]; rw [cursor_chain_ptr dataPtr hbs_lt (by omega) hnext_le]; sep_perm
            | none =>
              dsimp only []; sep_rw [prostDecodeErr0Own_peek_nz m.Block rv]
              refine pure_sepConj_elim_left fun hrv_ne => ?_
              prog_steps_block
              prog_branch_false by exact beq_eq_false_iff_ne.mpr hrv_ne
              prog_steps_block
              refine Entails.trans ?_ (skip_blk46 rv hc (by rw [hinv, hinner, ← htagI_nat, hsf]))
              sep_rw [Entails.of_eq hsplit_r.symm]; sep_perm
          | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _ | .v128 _ :: _ | .bool _ :: _ | .int .w64 _ :: _ :: _ =>
            dsimp only [skipValPost]; exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)

private theorem skip_startGroup (depth' : Nat) (ih : skipIH m bufPtrPtr slicePtr dq physAvail slotsAvail depth')
    (hc : SkipCtx ab bufPtrPtr slicePtr dataPtr bs physAvail slotsAvail) (hdepth'_lt : depth' < 2 ^ 32) :
    ∀ (n : Nat), skipLoopIH m ab tag bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail depth' n := by
  have ⟨hsp0, hbs_lt, hp_le, hs_le, _, _, hdata_bd⟩ := hc
  intro n; induction n with
  | zero =>
    intro curBs hle0 _ _ hinv; have hnil : curBs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hnil; prog_steps_block
    exact skip_blk34 (dataPtr + BitVec.ofNat 64 (bs.length - [].length)) (BitVec.ofNat 64 [].length) hc (by rw [hinv]; exact skipGroup_of_decodeVarint_none rfl)
  | succ n' ih_loop =>
    intro curBs hle_n hcur_le hcur_drop hinv; prog_steps_block; prog_branch
    · rename_i hempty; have hnil := nil_of_len_beq0 (by omega) hempty; subst hnil
      exact skip_blk34 (dataPtr + BitVec.ofNat 64 (bs.length - [].length)) (BitVec.ofNat 64 [].length) hc (by rw [hinv]; exact skipGroup_of_decodeVarint_none rfl)
    · rename_i hempty
      cases curBs with
      | nil => simp at hempty
      | cons b0 rest0 =>
        let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length)
        have hcur_bd : curPtr.toNat + (b0 :: rest0).length ≤ 2 ^ 64 := by
          have hadv := cursor_advance_bound hdata_bd (by omega : bs.length - (b0 :: rest0).length ≤ bs.length)
          rwa [show bs.length - (bs.length - (b0 :: rest0).length) = (b0 :: rest0).length by omega] at hadv
        have hsplit_cur : ptsTo dataPtr dq bs = (ptsTo dataPtr dq (bs.take (bs.length - (b0 :: rest0).length)) ∗ ptsTo curPtr dq (b0 :: rest0)) :=
          ptsTo_split_at_drop (dq := dq) hdata_bd hcur_le hcur_drop
        have hB26 := skip_startGroup_key depth' n' b0 rest0 ih ih_loop hc hdepth'_lt hle_n hcur_le hinv
        have hpeel := ptsTo_peel1 curPtr dq b0 rest0 hcur_bd
        refine Entails.trans (by rw [hsplit_cur, hpeel]; sep_perm) ?_
        prog_steps_block; prog_branch
        · rename_i hb7
          have hB22 : (∃ hne : b0 :: rest0 ≠ [], 11 ≤ (b0 :: rest0).length ∨ ((b0 :: rest0).getLast hne).getLsbD 7 = false) →
              skipSt(curPtr, BitVec.ofNat 64 (b0 :: rest0).length) ⊢
              skipWpBlk m dq (depth' + 1) ab (skipPost m .startGroup tag (depth' + 1) bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab)
                22 [.int .w64 curPtr, .int .w64 (BitVec.ofNat 64 (b0 :: rest0).length), .int .w64 bufPtrPtr,
                    .int .w64 ((BitVec.ofNat 32 depth').zeroExtend 64), .int .w64 (tag.zeroExtend 64), .int .w64 slicePtr] := by
            intro hcond
            refine Entails.trans (by rw [uninit_split2 (a := ab 0) (a' := ab 0 + 24#64) (m := 24) (n := 24), hsplit_cur]; sep_perm) ?_
            prog_steps_block
            prog_ext_call! (skipExt_slice m dq (ab 0, curPtr, b0 :: rest0, physAvail, slotsAvail)) => _
            · exact ⟨rfl, rfl, rfl, hcond, by omega, by omega, hcur_bd, hp_le, hs_le⟩
            cases hdec : decodeVarint (b0 :: rest0) with
            | some p =>
              obtain ⟨key, rest⟩ := p; dsimp only []
              obtain ⟨hle', hnot_lt, hsub_len⟩ := decodeVarint_some_adv hdec (by omega)
              obtain ⟨_, _, hk_le, hdrop_r⟩ := decodeVarintAux_suffix (b0 :: rest0) 0 0 key rest hdec
              have hrest_lt : rest.length < (b0 :: rest0).length := by rw [hdrop_r, List.length_drop]; omega
              have hrest_d := drop_chain hcur_le hcur_drop (by omega) (suffix_of_drop_k hk_le hdrop_r).2
              refine Entails.trans (by rw [ptsToU64_0_split32 (ab 0) (by omega)]; sep_perm) ?_
              prog_steps_block; prog_steps_block
              prog_branch_false by rw [Bool.eq_false_iff]; simpa [BitVec.ult] using hnot_lt
              prog_steps_block
              refine skipWpBlk_bupd_pre (Q := skipSt(curPtr, BitVec.ofNat 64 (b0 :: rest0).length)) ?_ ?_
              · sep_rw [Entails.of_eq hsplit_cur.symm]
                exact Entails.trans (by sep_perm) (Entails.trans (bupd_sp48_0_frame ab key (BitVec.ofNat 64 ((b0 :: rest0).length - rest.length)) hsp0 _) (bupd_mono (by sep_perm)))
              · prog_steps_block
                rw [hsub_len, ptsTo_encodeLE_w64, ptsTo_encodeLE_w64,
                  show curPtr + BitVec.ofNat 64 ((b0 :: rest0).length - rest.length) = dataPtr + BitVec.ofNat 64 (bs.length - rest.length) from cursor_chain_ptr dataPtr hbs_lt hcur_le hle']
                exact Entails.trans (by sep_perm) (hB26 key rest hdec hrest_lt hrest_d.2)
            | none =>
              dsimp only []; simp only [AtomSep.sepExists_sepConj_left, sepConj_assoc]
              refine sepExists_elim fun boxPtr => sepExists_elim fun pad8 => pure_sepConj_elim_left fun hpad8 => ?_
              refine Entails.trans (by rw [ptsToU64_1_split32 (ab 0) (by omega)]; sep_perm) ?_
              prog_steps_block
              refine Entails.trans ?_ (skip_blk45 curPtr (BitVec.ofNat 64 (b0 :: rest0).length) boxPtr pad8 hc (by rw [hinv]; exact skipGroup_of_decodeVarint_none hdec) hpad8)
              sep_rw [Entails.of_eq hsplit_cur.symm]; sep_perm
          prog_steps_block; prog_branch
          · rename_i hgt10
            refine Entails.trans ?_ (hB22 ⟨by simp, Or.inl (gt10_to_ge11 (by omega) hgt10)⟩)
            sep_rw [Entails.of_eq hpeel.symm]; sep_rw [Entails.of_eq hsplit_cur.symm]; sep_perm
          · have hneL : b0 :: rest0 ≠ [] := by simp
            have hspl := ptsTo_split_last_m1 curPtr dq (b0 :: rest0) hneL (by omega)
            refine Entails.trans (by sep_rw [Entails.of_eq hpeel.symm]; rw [hspl]; sep_perm) ?_
            prog_steps_block; prog_branch
            · prog_steps_block; refine Entails.trans (by sep_rw [Entails.of_eq hspl.symm]; sep_perm) ?_
              prog_ext_call! (skipExt_slow m dq (bufPtrPtr, slicePtr, curPtr, b0 :: rest0, physAvail, slotsAvail)) => (rv0, rv1)
              · exact ⟨rfl, by omega, hcur_bd, hp_le, hs_le⟩
              dsimp only [DecodeVarintSlowPost, SliceRefOwn]
              cases hvs : varintSlow (b0 :: rest0) with
              | some p =>
                obtain ⟨key, k⟩ := p; dsimp only []; simp only [sepConj_assoc]
                refine pure_sepConj_elim_left fun ⟨hrv0, hrv1⟩ => ?_; subst rv0 rv1
                sep_rw [pure_drop (mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail)]
                have ⟨_, hk_le, hdec⟩ := (varintSlow_some_iff (b0 :: rest0) key k).mp hvs
                let rest := (b0 :: rest0).drop k; have hlen' : rest.length = (b0 :: rest0).length - k := List.length_drop
                have hrest_d := drop_chain hcur_le hcur_drop (by rw [hlen']; omega) (suffix_of_drop_k hk_le rfl).2
                prog_steps_block
                refine Entails.trans ?_ (hB26 key rest (by simpa [rest] using hdec) (by omega) hrest_d.2)
                sep_rw [Entails.of_eq hsplit_cur.symm]
                rw [← hlen', show curPtr + BitVec.ofNat 64 k = dataPtr + BitVec.ofNat 64 (bs.length - rest.length) by
                  rw [show k = (b0 :: rest0).length - rest.length by omega]; exact cursor_chain_ptr dataPtr hbs_lt hcur_le (by omega)]
                sep_perm
              | none =>
                dsimp only []; simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right, sepConj_assoc]
                refine sepExists_elim fun padBs => slow_none_elim fun ⟨hrv0, hpadBs⟩ => ?_; subst rv0
                have hdec_none := decodeVarint_none_of_varintSlow_none hvs
                prog_steps_block; prog_steps_block
                refine skipWpBlk_bupd_pre (Q := ptsToUninit (ab 0) 48 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
                  ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block rv1 ∗ m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)) ?_
                  (skip_blk46 rv1 hc (by rw [hinv]; exact skipGroup_of_decodeVarint_none hdec_none))
                sep_rw [Entails.of_eq hsplit_cur.symm]
                exact Entails.trans (by sep_perm) (Entails.trans (bupd_pair (bupd_slow_err m slicePtr
                  (curPtr + BitVec.ofNat 64 (min 10 (b0 :: rest0).length))
                  (BitVec.ofNat 64 ((b0 :: rest0).length - min 10 (b0 :: rest0).length)) rv1 padBs hpadBs) (bupd_intro _)) (bupd_mono (by sep_perm)))
            · rename_i hlast7
              refine Entails.trans ?_ (hB22 ⟨hneL, Or.inr (bit7_false_of_sext32 hlast7)⟩)
              sep_rw [Entails.of_eq hspl.symm]; sep_rw [Entails.of_eq hsplit_cur.symm]; sep_perm
        · rename_i hb7
          have hdec1 := decodeVarint_1byte_ok rest0 (bit7_false_of_sext64 hb7)
          obtain ⟨hsub1, hk1⟩ := cursor_adv1 b0 rest0 (by omega)
          have hrest_d := drop_chain hcur_le hcur_drop (by simp) (by rw [hk1]; rfl : rest0 = (b0 :: rest0).drop ((b0 :: rest0).length - rest0.length))
          prog_steps_block; prog_enter; prog_steps_block
          refine Entails.trans ?_ (hB26 (b0.signExtend 64) rest0 hdec1 (by simp) hrest_d.2)
          sep_rw [Entails.of_eq hpeel.symm]; sep_rw [Entails.of_eq hsplit_cur.symm]
          rw [hsub1, show curPtr + 1#64 = dataPtr + BitVec.ofNat 64 (bs.length - rest0.length) by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 ((b0 :: rest0).length - rest0.length) by rw [hk1]]
            exact cursor_chain_ptr dataPtr hbs_lt hcur_le (by simp), ptsTo_encodeLE_w64, ptsTo_encodeLE_w64]
          sep_perm

end SkipBlocks

/-! ## 5. Depth-Indexed `skipField_wp` & Top-Level `prost_skip_field_atom_ok` (`P042`) -/

private theorem skipField_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bufPtrPtr slicePtr : BitVec 64) (dq : Dfrac)
    (physAvail slotsAvail : Nat) :
    ∀ (depth : Nat) (wt : WireType) (tag : BitVec 32) (dataPtr : BitVec 64)
      (bs : List (BitVec 8)) (w0Arg x1Arg x3Arg : BitVec 64),
      (prostSkipFieldSpec m.Heap m.Block wt tag depth bufPtrPtr slicePtr dataPtr dq bs
        physAvail slotsAvail m.mallocStackNeed).pre { x0 := w0Arg, x1 := x1Arg, x2 := bufPtrPtr, x3 := x3Arg } ⊢
        wpProgCallN arm64V4Arch .erased skipProg (skipExt m dq) { tlsBase := 0#64 }
          (fun o _ => onExit o) (depth + 1) 1 0
          [.int .w64 w0Arg, .int .w64 x1Arg, .int .w64 bufPtrPtr, .int .w64 x3Arg]
          (skipValPost m wt tag depth bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail) := by
  intro depth; induction depth with
  | zero =>
    intro wt tag dataPtr bs w0Arg x1Arg x3Arg
    dsimp only [prostSkipFieldSpec, ProstBufCursorOwn]
    refine pure_sepConj_elim_left fun ⟨_, _, _, hx3, _, hbs_lt, hp_le, hs_le⟩ => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hbpp_bd, hsl_bd, hdata_bd⟩ => ?_
    prog_inline; intro ab _
    conv_lhs => rw [midAllocaRes_48, AtomSep.sepConj_comm, sepConj_assoc]
    refine pure_sepConj_elim_left fun hsp0 => ?_
    have hc : SkipCtx ab bufPtrPtr slicePtr dataPtr bs physAvail slotsAvail := ⟨hsp0, hbs_lt, hp_le, hs_le, hbpp_bd, hsl_bd, hdata_bd⟩
    prog_steps_block; rw [hx3]; prog_branch_true; prog_steps_block
    rw [show (9223372036854775817#64 - 7#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 2 by decide +kernel]
    exact Entails.trans (by sep_perm) (skip_blk57 2 dataPtr (BitVec.ofNat 64 bs.length) hc (by unfold skipField; simp) (by decide +kernel))
  | succ depth' ih =>
    intro wt tag dataPtr bs w0Arg x1Arg x3Arg
    dsimp only [prostSkipFieldSpec, ProstBufCursorOwn]
    refine pure_sepConj_elim_left fun ⟨hx0_wt, hx1_tag, _, hx3, hdepth_lt, hbs_lt, hp_le, hs_le⟩ => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hbpp_bd, hsl_bd, hdata_bd⟩ => ?_
    have hdepth'_lt : depth' < 2 ^ 32 := by omega
    prog_inline; intro ab _
    conv_lhs => rw [midAllocaRes_48, AtomSep.sepConj_comm, sepConj_assoc]
    refine pure_sepConj_elim_left fun hsp0 => ?_
    have hc : SkipCtx ab bufPtrPtr slicePtr dataPtr bs physAvail slotsAvail := ⟨hsp0, hbs_lt, hp_le, hs_le, hbpp_bd, hsl_bd, hdata_bd⟩
    have hd_ne0 : (BitVec.ofNat 32 (depth' + 1) == 0#32) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have ht := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepth_lt] at ht; simp at ht
    prog_steps_block; rw [hx3]
    prog_branch_false by exact hd_ne0
    prog_steps_block; rw [wt_and_ff w0Arg hx0_wt]
    cases wt with
    | varint =>
      prog_branch_false by decide +kernel
      prog_steps_block; exact Entails.trans (by sep_perm) (skip_varint depth' hc)
    | sixtyFourBit =>
      prog_branch_false by decide +kernel
      prog_steps_block; prog_steps_block; prog_steps_block
      refine Entails.trans ?_ (skip_blk55 bs 8#64 hc (Nat.le_refl _) ?_)
      · rw [Nat.sub_self, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; sep_perm
      · unfold skipField; rfl
    | lengthDelimited =>
      prog_branch_false by decide +kernel
      prog_steps_block; prog_steps_block; exact Entails.trans (by sep_perm) (skip_lenDelim depth' hc)
    | startGroup =>
      prog_branch_true by decide +kernel
      prog_steps_block; prog_steps_block; prog_steps_block
      have hsub_d : BitVec.ofNat 32 (depth' + 1) - 1#32 = BitVec.ofNat 32 depth' := by
        apply BitVec.eq_of_toNat_eq
        have hle1 : 1#32 ≤ BitVec.ofNat 32 (depth' + 1) := by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepth_lt]; omega
        rw [BitVec.toNat_sub_of_le hle1]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepth_lt, Nat.mod_eq_of_lt hdepth'_lt]; omega
      rw [hx1_tag, hx3, hsub_d]
      refine Entails.trans ?_ (skip_startGroup depth' ih hc hdepth'_lt bs.length bs (Nat.le_refl _) (Nat.le_refl _)
        (by rw [Nat.sub_self]; rfl) (by unfold skipField; rfl))
      rw [Nat.sub_self, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; sep_perm
    | endGroup =>
      prog_branch_true by decide +kernel
      prog_steps_block; prog_steps_block; prog_steps_block
      rw [show (9223372036854775817#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 9 by decide +kernel]
      refine Entails.trans ?_ (skip_blk57 9 dataPtr (BitVec.ofNat 64 bs.length) hc ?_ (by decide +kernel))
      · sep_perm
      · unfold skipField; rfl
    | thirtyTwoBit =>
      prog_branch_true by decide +kernel
      prog_steps_block; prog_steps_block
      refine Entails.trans ?_ (skip_blk55 bs 4#64 hc (Nat.le_refl _) ?_)
      · rw [Nat.sub_self, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; sep_perm
      · unfold skipField; rfl

private theorem matchGprList_elim {n : Nat} {vals : List Val} {pre : List (BitVec 64) → SepProp} {Q : List Val → SepProp}
    (h : ∀ xs : List (BitVec 64), xs.length = n → pre xs ⊢ Q (xs.map (Val.int .w64))) :
    ProofLib.Arm64.V4.Bridges.matchGprList n vals pre ⊢ Q vals := by
  induction n generalizing vals pre Q with
  | zero => cases vals with | nil => exact h [] rfl | cons _ _ => exact AtomSep.pure_elim False.elim
  | succ n ih =>
    cases vals with | nil => exact AtomSep.pure_elim False.elim | cons v rest =>
      cases v with
      | int w x =>
        cases w <;> try exact AtomSep.pure_elim False.elim
        exact ih (Q := fun r => Q (.int .w64 x :: r)) fun xs hx => h (x :: xs) (by simp [hx])
      | _ => exact AtomSep.pure_elim False.elim

private theorem matchGprList_elim4 {vals : List Val} {pre : List (BitVec 64) → SepProp} {Q : List Val → SepProp}
    (h : ∀ x0 x1 x2 x3, pre [x0, x1, x2, x3] ⊢ Q [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3]) :
    ProofLib.Arm64.V4.Bridges.matchGprList 4 vals pre ⊢ Q vals :=
  matchGprList_elim fun xs hx => by
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hx
    exact h x0 x1 x2 x3

/-- `0-sorry` `AbiCallOk` contract for `prost::encoding::skip_field::<&mut &[u8]>`
(`prostSkipFieldAtom`, `P042`). -/
theorem prost_skip_field_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : DecodeVarintSlowOk onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr prostSkipFieldAtom.id) ctx
      (prostSkipFieldSpec m.Heap m.Block wt tag depth bufPtrPtr slicePtr dataPtr dq bs
        physAvail slotsAvail m.mallocStackNeed) := by
  let topPre : List (BitVec 64) → SepProp
    | [x0, x1, x2, x3] => (prostSkipFieldSpec m.Heap m.Block wt tag depth bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail m.mallocStackNeed).pre { x0 := x0, x1 := x1, x2 := x2, x3 := x3 }
    | _ => ⌜False⌝
  let topPost : List (BitVec 64) → List (BitVec 64) → SepProp
    | _, [r0] => (prostSkipFieldSpec m.Heap m.Block wt tag depth bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail m.mallocStackNeed).post {} { x0 := r0 }
    | _, _ => ⌜False⌝
  let spec := mkV4GprSpec 0 4 1 topPre topPost
  have hOk := abiCallOk_of_wpProgCallN_noTpidr (skipLinked m dq hpl hcodecs hwire hslow) (sym := 1) (ccId := 0)
    (spec := spec) (depth + 1) rfl
    (callConvToCallSig?_aapcs64C 4 1 (skipStackOf m.mallocStackNeed (depth + 1) 1) .sysv (by omega) (by omega))
    (fun args => by
      dsimp only [spec, mkV4GprSpec]
      refine matchGprList_elim4 (Q := fun a => wpProgCallN arm64V4Arch .erased skipProg (skipExt m dq) { tlsBase := 0#64 }
        (fun o _ => onExit o) (depth + 1) 1 0 a
        (fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 4 a fun xs => ProofLib.Arm64.V4.Bridges.matchGprList 1 rets (topPost xs)))
        fun w0 x1 x2 x3 => ?_
      dsimp only [topPre, prostSkipFieldSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hd, hbs, hp, hs⟩ => ?_; subst x2
      refine Entails.trans (pure_sepConj_intro_left ⟨hx0, hx1, rfl, hx3, hd, hbs, hp, hs⟩ Entails.rfl)
        (Entails.trans (skipField_wp m bufPtrPtr slicePtr dq physAvail slotsAvail depth wt tag dataPtr bs w0 x1 x3) ?_)
      refine ProofLib.Core.V5.wpProgCallN_mono_k arm64V4Arch .erased skipProg (skipExt m dq) { tlsBase := 0#64 }
        (fun o _ => onExit o) (depth + 1) (fun rets => ?_) 1 0 _
      match rets with
      | [.int .w64 _] => exact Entails.rfl
      | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _ | .v128 _ :: _ | .bool _ :: _ | .int .w64 _ :: _ :: _ =>
        exact AtomSep.pure_elim False.elim)
  refine AbiCallOk.conseq
    (by simp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, skipStackOf, prostSkipFieldSpec]; omega)
    (fun rb => by
      simp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, spec, mkV4GprSpec, ProofLib.Arm64.V4.readCallConvArgs,
        aapcs64CallConv, ProofLib.Arm64.V4.mkArm64CallConv, ProofLib.Arm64.V4.aapcs64GprLocs, ProofLib.Arm64.V4.aapcs64VecLocs,
        List.take, List.append_nil, List.map]; exact Entails.rfl)
    (fun rb rb' => by
      simp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, spec, mkV4GprSpec, ProofLib.Arm64.V4.readCallConvArgs,
        ProofLib.Arm64.V4.readCallConvRets, aapcs64CallConv, ProofLib.Arm64.V4.mkArm64CallConv,
        ProofLib.Arm64.V4.aapcs64GprLocs, ProofLib.Arm64.V4.aapcs64VecLocs, List.take, List.append_nil, List.map]; exact Entails.rfl)
    hOk

end LibsignalBinary.Proofs.Protocol.CodecsProst8
