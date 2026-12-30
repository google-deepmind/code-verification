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
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5Int32MergeDecomp
import GeneratedLean.VDec.ProtoV5Uint64MergeDecomp
import LibsignalBinary.Proofs.Protocol.CodecsProst2
import LibsignalBinary.Proofs.Protocol.CodecsProst3
import LibsignalBinary.Proofs.Protocol.CodecsProst6
import LibsignalBinary.Proofs.Protocol.CodecsProst7

/-!
# `prost::encoding::int32::merge` & `uint64::merge` Contracts (`Protocol.CodecsProst4`)

Proves `0-sorry` `AbiCallOk` contracts `prost_int32_merge_atom_ok` (`P050`, `prostInt32MergeSpec`)
and `prost_uint64_merge_atom_ok` (`P051`, `prostUint64MergeSpec`) via `ProofLib.Arm64.V5` (`MidProg`
Tier 0) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.CodecsProst4

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_mono sepConj_mono_right pure_sepConj_intro_left ptsTo_append ptsTo_uninit_of_full
  bupd_intro bupd_mono bupd_pair ptsToU64_to_uninit ptsToUninit_add)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open GeneratedLean.VDec.ProtoV5Int32MergeDecomp (prostInt32Merge_cc prostInt32Merge_ccTable prostInt32Merge_hints prostInt32Merge_l1 prostInt32Merge_atom_ok)
open GeneratedLean.VDec.ProtoV5Uint64MergeDecomp (prostUint64Merge_l1 prostUint64Merge_atom_ok)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire ProtocolExtSpqr SliceRefOwn decodeVarintSlowCallSpec DecodeVarintSlowPost invalidVarintKindWord)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (prostInt32MergeAtom prostUint64MergeAtom ProstBufCursorOwn ProstDecodeErr0Own mergeVarintField decodeVarintSliceSpec prostInt32MergeSpec prostUint64MergeSpec)
open LibsignalBinary.Proofs.Protocol.CodecsProst2 (prostKindNonOwning_of_word prostDecodeErr0Own_of_inner cursor_advance_bound slice16_to_uninit varintSlow_some_iff decodeVarint_none_of_varintSlow_none signExtend64_bit63 signExtend32_ze64_bit31 ptsTo_split_last_at_m1)
open LibsignalBinary.Proofs.Protocol.CodecsProst3 (decode_varint_slice_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsProst6 (ptsToU64_0_split32 ptsToU64_1_split32)
open LibsignalBinary.Proofs.Protocol.CodecsProst7 (cursor_adv1 decodeVarint_1byte_ok decodeVarint_some_adv)

public section

/-- Standalone `decode_varint_slow` external contract (`rfl`-identical to
`ProtocolExtSpqr.decode_varint_slow_ok` without quantifying over `spqrInitB2A`). -/
@[expose] def DecodeVarintSlowOk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop :=
  ∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
    AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
        (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
          m.Heap physAvail slotsAvail)
        (fun kindBs boxPtr =>
          ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
          m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))

theorem decodeVarintSlowOk_of_spqr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A) :
    DecodeVarintSlowOk onExit pl ctx m :=
  hspqr.decode_varint_slow_ok

end

/-! ## 1. Shared Pure & Spatial Helpers -/

private theorem wt_and_eq_zero_iff {x : BitVec 64} {wt : WireType}
    (hx : x.truncate 8 = BitVec.ofNat 8 wt.toNat) :
    ((x.truncate 32 &&& 0xff#32) == 0#32) = true ↔ wt = .varint := by
  have h1 : x.truncate 32 &&& 0xff#32 = (x.truncate 8).zeroExtend 32 := by bv_solve
  rw [h1, hx]; cases wt <;> decide

private theorem mergeVarintField_ne {wt : WireType} (hwt : wt ≠ .varint) (bs : List (BitVec 8)) :
    mergeVarintField wt bs = none := by
  unfold mergeVarintField; cases wt <;> simp_all

private theorem sp48_merge_pref (sp0 w : BitVec 64) (pref pad : List (BitVec 8))
    (hpref : pref.length ≤ 40) (hpad : pad.length = 40 - pref.length) :
    (ptsToU64 sp0 .full w ∗ ptsTo (sp0 + 8#64) .full pref ∗
     ptsTo (sp0 + 8#64 + BitVec.ofNat 64 pref.length) .full pad) =
      ptsTo sp0 .full (leBytes64 w ++ (pref ++ pad)) := by
  have h1 := ptsTo_append (addr := sp0 + 8#64) (dq := .full) (bs1 := pref) (bs2 := pad) (by omega)
  have h2 := ptsTo_append (addr := sp0) (dq := .full) (bs1 := leBytes64 w) (bs2 := pref ++ pad) (by simp [hpad]; omega)
  simp only [AtomSep.length_leBytes64] at h2; dsimp only [ptsToU64]; rw [← h1, ← h2]

private theorem tail_pack_2 (sp0 : BitVec 64) (b0 b1 : BitVec 8) :
    (ptsToU8 (sp0 + 8#64) .full b0 ∗ ptsToU8 (sp0 + 9#64) .full b1) = ptsTo (sp0 + 8#64) .full [b0, b1] := by
  dsimp only [ptsToU8]
  have h := ptsTo_append (addr := sp0 + 8#64) (dq := .full) (bs1 := [b0]) (bs2 := [b1]) (by simp)
  simp only [List.length_singleton, List.singleton_append] at h
  rw [show sp0 + 8#64 + 1#64 = sp0 + 9#64 by bv_omega] at h; exact h.symm

private theorem cur_pack (bufPtrPtr slicePtr dataPtr : BitVec 64) (bs : List (BitVec 8))
    (hbpp : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hdata : dataPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length)) ⊢ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs :=
  pure_sepConj_intro_left ⟨hbpp, hsl, hdata⟩ Entails.rfl

private theorem bupd_u {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    ptsTo a .full bs ⊢ |==> ptsToUninit a n := by subst h; exact ptsTo_uninit_of_full a bs

private theorem sp48_reclaim_err (sp0 boxPtr : BitVec 64) (pad8 : List (BitVec 8)) (hpad8 : pad8.length = 8) :
    (ptsToU64 sp0 .full 1#64 ∗ ptsToU64 (sp0 + 8#64) .full boxPtr ∗
     ptsTo (sp0 + 16#64) .full pad8 ∗ ptsToUninit (sp0 + 24#64) 24) ⊢ |==> ptsToUninit sp0 48 := by
  refine Entails.trans (bupd_pair (ptsToU64_to_uninit sp0 1#64)
    (bupd_pair (ptsToU64_to_uninit (sp0 + 8#64) boxPtr) (bupd_pair (bupd_u hpad8) (bupd_intro _)))) (bupd_mono ?_)
  have h1 : ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 8 = ptsToUninit sp0 16 := (ptsToUninit_add (by decide)).symm
  have h2 : ptsToUninit sp0 16 ∗ ptsToUninit (sp0 + 16#64) 8 = ptsToUninit sp0 24 := (ptsToUninit_add (by decide)).symm
  have h3 : ptsToUninit sp0 24 ∗ ptsToUninit (sp0 + 24#64) 24 = ptsToUninit sp0 48 := (ptsToUninit_add (by decide)).symm
  rw [← h3, ← h2, ← h1]; sep_perm

private theorem bit63_false_of_and_msb {v : BitVec 64}
    (h : ¬((v &&& 0x8000000000000000#64) != 0#64) = true) : v.getLsbD 63 = false := by bv_solve
private theorem bit31_false_of_and {v : BitVec 64}
    (h : ¬((v &&& 0x80000000#64) != 0#64) = true) : v.getLsbD 31 = false := by bv_solve

private theorem bv64_gt10_toNat {n : Nat} (hlt : n < 2 ^ 64)
    (h : (decide (10#64 ≤ BitVec.ofNat 64 n) && !(BitVec.ofNat 64 n - 10#64 == 0#64)) = true) : 11 ≤ n := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  have h1 := h.1; rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1
  have hne : n ≠ 10 := fun hn => h.2 (by subst hn; decide); omega

/-! ## 2. Unified `MergeKind` & V5 `MidProg` Environment / Linking -/

private inductive MergeKind | i32 (oldVal : BitVec 32) | u64 (oldVal : BitVec 64)

private def MergeKind.atom : MergeKind → CodeAtom | .i32 _ => prostInt32MergeAtom | .u64 _ => prostUint64MergeAtom
private def MergeKind.l1 : MergeKind → V4Fn | .i32 _ => prostInt32Merge_l1 | .u64 _ => prostUint64Merge_l1
private def MergeKind.b7 : MergeKind → V4Block | .i32 _ => prostInt32Merge_l1.blocks[7]! | .u64 _ => prostUint64Merge_l1.blocks[7]!
private def MergeKind.b14 : MergeKind → V4Block | .i32 _ => prostInt32Merge_l1.blocks[14]! | .u64 _ => prostUint64Merge_l1.blocks[14]!
private def MergeKind.oldCell (valPtr : BitVec 64) : MergeKind → SepProp | .i32 v => ptsToU32 valPtr .full v | .u64 v => ptsToU64 valPtr .full v
private def MergeKind.newCell (valPtr v : BitVec 64) : MergeKind → SepProp | .i32 _ => ptsToU32 valPtr .full (v.truncate 32) | .u64 _ => ptsToU64 valPtr .full v

private def MergeKind.abiSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : MergeKind → AtomSep.AbiSpec
  | .i32 v => prostInt32MergeSpec m.Heap m.Block wt valPtr bufPtrPtr slicePtr dataPtr dq v bs physAvail slotsAvail m.mallocStackNeed
  | .u64 v => prostUint64MergeSpec m.Heap m.Block wt valPtr bufPtrPtr slicePtr dataPtr dq v bs physAvail slotsAvail m.mallocStackNeed

private def mergeFnOf (b7 b14 : V4Block) : V4Fn :=
  { prostInt32Merge_l1 with blocks := (prostInt32Merge_l1.blocks.set 7 b7).set 14 b14 }

private def mergeMidProg (b7 b14 : V4Block) : MidProg :=
  MidProg.empty.add 3 {
    fn := mergeFnOf b7 b14, cc := 0,
    abPred := FrameChunksAbLayout prostInt32Merge_hints.frameSize prostInt32Merge_hints.chunks
  }

private abbrev errFromSymStr : String :=
  "_RNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4from"

private def mergeSymAddr (pl : LinkPlacement) (selfAtom : CodeAtom) : SymId → BitVec 64
  | 0 => pl.symAddr errFromSymStr
  | 1 => pl.atomAddr LibsignalBinary.Generated.Protocol.rNvNtNtCslxaXlBbp2xk_5prost8encoding6varint19decode_varint_sliceAtomId
  | 2 => pl.symAddr decodeVarintSlowSym
  | _ => pl.atomAddr selfAtom.id

private def mergeStackOf (mallocSN : Nat) : SymId → Nat
  | 0 => 32 + mallocSN | 1 => 112 + mallocSN | 2 => 96 + mallocSN | _ => 80 + (112 + mallocSN)

private def errFromV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (kindPtr : BitVec 64) (kindBs : List (BitVec 8)) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 1
    (fun xs => ⌜xs = [kindPtr] ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ kindBs.length = 48 ∧
      mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ ptsTo kindPtr .full kindBs ∗ m.Heap pa sa)
    (fun _ rs => match rs with
      | [errBox] => ptsTo kindPtr .full kindBs ∗ ProstDecodeErrorInnerOwn m.Block errBox kindBs 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)
      | _ => ⌜False⌝)

private def decSliceV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 0
    (fun xs => ⌜xs = [sretPtr, dataPtr, BitVec.ofNat 64 bs.length] ∧
      (∃ hne : bs ≠ [], 11 ≤ bs.length ∨ (bs.getLast hne).getLsbD 7 = false) ∧
      bs.length < 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗
      ptsToUninit sretPtr 24 ∗ ptsTo dataPtr dq bs ∗ m.Heap pa sa)
    (fun _ _ => (decodeVarintSliceSpec m.Heap m.Block sretPtr dataPtr dq bs pa sa m.mallocStackNeed).post default default)

private def decSlowV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outerPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 1 2
    (fun xs => ⌜xs = [outerPtr] ∧ bs.length < 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗
      ptsToU64 outerPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo dataPtr dq bs ∗ m.Heap pa sa)
    (fun _ rs => match rs with
      | [rv0, rv1] =>
        DecodeVarintSlowPost outerPtr slicePtr dataPtr .full dq bs
          (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
          (fun kindBs boxPtr => ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
            m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))
          { x0 := rv0, x1 := rv1 }
      | _ => ⌜False⌝)

private def mergeExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac) (selfAtom : CodeAtom) : Arm64EnvCtx where
  symAddr := mergeSymAddr pl selfAtom
  callConvs := prostInt32Merge_ccTable
  calls := fun s c sp =>
    (s = 0 ∧ c = 1 ∧ ∃ kindPtr kindBs pa sa, sp = errFromV4Spec m kindPtr kindBs pa sa) ∨
    (s = 1 ∧ c = 2 ∧ ∃ sretPtr dataPtr bs pa sa, sp = decSliceV4Spec m sretPtr dataPtr dq bs pa sa) ∨
    (s = 2 ∧ c = 3 ∧ ∃ outerPtr slicePtr dataPtr bs pa sa, sp = decSlowV4Spec m outerPtr slicePtr dataPtr dq bs pa sa)
  callsInd := fun _ _ _ => False

private theorem mergeExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (dq : Dfrac) (selfAtom : CodeAtom)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m) (hslow : DecodeVarintSlowOk onExit pl ctx m) :
    Arm64ExtSound onExit ctx (mergeExt m dq selfAtom) (mergeStackOf m.mallocStackNeed) .sysv := by
  intro s cId cc sig sp hCall hLookup hSig
  rcases hCall with ⟨rfl, rfl, kindPtr, kindBs, pa, sa, rfl⟩ |
    ⟨rfl, rfl, sretPtr, dataPtr, bs, pa, sa, rfl⟩ |
    ⟨rfl, rfl, outerPtr, slicePtr, dataPtr, bs, pa, sa, rfl⟩
  · have hcc : cc = aapcs64CallConv 1 1 0 0 false := (Option.some.inj hLookup).symm
    subst hcc; have hsig : sig = CallSig.c 1 1 (32 + m.mallocStackNeed) .sysv := by simpa [mergeStackOf] using hSig.symm
    subst hsig
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 1) (nRets := 1) (Nat.le_refl _)
      (fun _ => AtomSep.pure_sepConj_elim_left fun ⟨hx, h1, h2, h3, h4⟩ => by
        injection hx with hx0; exact pure_sepConj_intro_left ⟨hx0, h1, h2, h3, h4⟩ Entails.rfl)
      (fun _ _ => Entails.rfl) (hwire.prost_err_from_ok kindPtr .full kindBs pa sa)
  · have hcc : cc = aapcs64CallConv 3 0 0 0 false := (Option.some.inj hLookup).symm
    subst hcc; have hsig : sig = CallSig.c 3 0 (112 + m.mallocStackNeed) .sysv := by simpa [mergeStackOf] using hSig.symm
    subst hsig
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 0) (Nat.le_refl _)
      (fun _ => AtomSep.pure_sepConj_elim_left fun ⟨hx, hcond, hlt, hsr, hdt, hp, hs⟩ => by
        injection hx with hx0 hx'; injection hx' with hx1 hx''; injection hx'' with hx2
        exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, hcond, hlt, hsr, hdt, hp, hs⟩ Entails.rfl)
      (fun _ _ => by dsimp only [decodeVarintSliceSpec]; cases decodeVarint bs <;> exact Entails.rfl)
      (decode_varint_slice_atom_ok m sretPtr dataPtr dq bs pa sa hpl hcodecs hwire)
  · have hcc : cc = aapcs64CallConv 1 2 0 0 false := (Option.some.inj hLookup).symm
    subst hcc; have hsig : sig = CallSig.c 1 2 (96 + m.mallocStackNeed) .sysv := by simpa [mergeStackOf] using hSig.symm
    subst hsig
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 1) (nRets := 2) (Nat.le_refl _)
      (fun _ => AtomSep.pure_sepConj_elim_left fun ⟨hx, hlt, hdt, hp, hs⟩ => by
        injection hx with hx0; dsimp only [decodeVarintSlowCallSpec, SliceRefOwn]
        exact pure_sepConj_intro_left ⟨hx0, hlt, hdt⟩
          (Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hp, hs⟩ Entails.rfl))))))
      (fun _ _ => by dsimp only [aapcs64GprVals, decodeVarintSlowCallSpec, DecodeVarintSlowPost]; cases varintSlow bs <;> exact Entails.rfl)
      (hslow outerPtr slicePtr dataPtr .full dq bs pa sa)

private theorem merge_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (dq : Dfrac) (kind : MergeKind)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m) (hslow : DecodeVarintSlowOk onExit pl ctx m) :
    Arm64ProgLinked onExit ctx (mergeMidProg kind.b7 kind.b14)
      (mergeExt m dq kind.atom) (mergeStackOf m.mallocStackNeed) .sysv := by
  have hCode : ctx ⊢ CodeAtomLoaded kind.atom pl := by
    cases kind <;> exact Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  have hChk : checkArm64Atom kind.atom prostInt32Merge_ccTable prostInt32Merge_hints kind.l1 = true := by
    cases kind; exact prostInt32Merge_atom_ok; exact prostUint64Merge_atom_ok
  have hNoTls : fnUsesTlsBase kind.l1 = false := by cases kind <;> (dsimp only [MergeKind.l1]; decide)
  have hNoStxr : ProofLib.V4.fnHasNoStoreExcl kind.l1 = true := by cases kind <;> (dsimp only [MergeKind.l1]; decide +kernel)
  have hNoJump : kind.atom.relocs.all (fun r => r.kind != .jump26) = true := by
    cases kind <;> (dsimp only [MergeKind.atom]; decide)
  have hL1Eq : kind.l1 = mergeFnOf kind.b7 kind.b14 := by cases kind <;> rfl
  have hCc : kind.l1.cc = 0 := by cases kind <;> rfl
  refine arm64ProgLinked_add (arm64ProgLinked_empty (mergeExt_sound m dq kind.atom hpl hcodecs hwire hslow))
    (cc := prostInt32Merge_cc) rfl fun envCtx _ _ _ hEnvCalls => ?_
  have hVen : ctx ⊢ AtomLiveVeneersLoaded kind.atom prostInt32Merge_hints pl :=
    Entails.trans (AtomSep.affine_elim ctx) (atomLiveVeneersLoaded_of_noVeneers (hpl.no_veneers kind.atom.id))
  have hLowerL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit kind.atom pl ctx
    prostInt32Merge_ccTable prostInt32Merge_cc prostInt32Merge_hints kind.l1 envCtx
    (112 + m.mallocStackNeed) (fun d => mergeStackOf m.mallocStackNeed d.sym)
    (by rw [hCc]; rfl) (fun _ h => h) hNoTls hCode hVen hChk
    (by intro d hd; simp only [prostInt32Merge_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> simp only [mergeStackOf] <;> omega)
    (by intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [prostInt32Merge_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · exact ⟨rfl, by simpa [mergeExt, mergeSymAddr] using hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall⟩
        · exact ⟨rfl, by simpa [mergeExt, mergeSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall⟩
        · exact ⟨rfl, by simpa [mergeExt, mergeSymAddr, decodeVarintSlowSym] using hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall⟩)
    (hTailTop := Or.inr (Or.inl hNoJump))
    (hNoStxr := hNoStxr)
  dsimp only [mergeExt, mergeSymAddr, mergeStackOf, prostInt32Merge_hints] at hLowerL1 ⊢
  simpa only [hL1Eq] using hLowerL1

/-! ## 3. Shared V5 `MidProg` Body Proof & Exported `AbiCallOk` Contracts -/

private def mergePost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (kind : MergeKind) (wt : WireType)
    (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (rs : List (BitVec 64)) : SepProp :=
  match rs with
  | [r0] =>
    match mergeVarintField wt bs with
    | some (val, bs') =>
      ⌜r0 = 0#64⌝ ∗ kind.newCell valPtr val ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
    | none =>
      kind.oldCell valPtr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block r0 ∗
      m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)
  | _ => ⌜False⌝

private def mergeBlockCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (kind : MergeKind) (wt : WireType)
    (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) :
    MidBlockCtx arm64V4Arch .erased where
  prog := mergeMidProg kind.b7 kind.b14
  ext := mergeExt m dq kind.atom
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := mergeFnOf kind.b7 kind.b14
  ab := ab
  post := fun rets =>
    |==> (midAllocaRes arm64V4Arch.logic (mergeFnOf kind.b7 kind.b14).allocas ab ∗
      matchGprList 1 rets (mergePost m kind wt valPtr bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail))

section BodyProof

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {m : MallocngIface onExit pl} {kind : MergeKind} {wt : WireType}
  {valPtr bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac}
  {bs : List (BitVec 8)} {physAvail slotsAvail : Nat} {ab : AllocaId → BitVec 64}

private theorem merge_ret_err (hsp0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (errBox : BitVec 64)
    {P Psp Psl : SepProp} (hnone : mergeVarintField wt bs = none)
    (hSp : Psp ⊢ |==> ptsToUninit (ab 0) 48) (hSl : Psl ⊢ |==> ptsToUninit slicePtr 16)
    (hIn : P ⊢ Psp ∗ Psl ∗ kind.oldCell valPtr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block errBox ∗
      m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)) :
    P ⊢ (mergeBlockCtx m kind wt valPtr bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab).post
      [.int .w64 errBox] := by
  dsimp only [mergeBlockCtx, matchGprList, mergePost]; rw [hnone]; dsimp only
  have hAllocEq : midAllocaRes arm64V4Arch.logic (mergeFnOf kind.b7 kind.b14).allocas ab =
      (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp) := rfl
  rw [hAllocEq]
  refine Entails.trans hIn (Entails.trans (bupd_pair hSp (bupd_pair hSl (bupd_intro _))) (bupd_mono ?_))
  exact Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 48 ∗ _)
    (sepConj_mono (pure_sepConj_intro_left hsp0 (by sep_perm)) (by sep_perm))

private theorem merge_blk7 (hsp0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (val : BitVec 64) (bs' : List (BitVec 8)) (hsome : mergeVarintField wt bs = some (val, bs')) :
    (ptsToUninit (ab 0) 48 ∗ kind.oldCell valPtr ∗
     ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
     ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) ⊢
      (mergeBlockCtx m kind wt valPtr bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab).wpBlk
        7 [.int .w64 val, .int .w64 valPtr] := by
  cases kind <;> (
    dsimp only [mergeBlockCtx, MergeKind.b7, MergeKind.b14, MergeKind.oldCell, MergeKind.newCell]
    prog_enter; prog_steps_block
    dsimp only [matchGprList, mergePost, MergeKind.newCell, Val.encodeLE, ptsToU32]; prog_reclaim
    rw [hsome]; exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl Entails.rfl))

private theorem merge_blk2 (hsp0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hp_le : mallocPhysCost 72 ≤ physAvail) (hs_le : mallocSlotsCost 72 ≤ slotsAvail)
    (k : Nat) (pref : List (BitVec 8)) (hnone : mergeVarintField wt bs = none)
    (hk : k < 11) (hpref : pref.length ≤ 40) :
    (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full pref ∗
     ptsToUninit (ab 0 + 8#64 + BitVec.ofNat 64 pref.length) (40 - pref.length) ∗ kind.oldCell valPtr ∗
     ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
     ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo dataPtr dq bs ∗
     m.Heap physAvail slotsAvail) ⊢
      (mergeBlockCtx m kind wt valPtr bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab).wpBlk
        2 [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  let c := mergeBlockCtx m kind wt valPtr bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab
  change _ ⊢ c.wpBlk 2 _; prog_enter; prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (ab 0 + 8#64 + BitVec.ofNat 64 pref.length) (40 - pref.length) ∗
    (ptsToU64 (ab 0) .full (0x8000000000000000#64 + BitVec.ofNat 64 k) ∗ ptsTo (ab 0 + 8#64) .full pref ∗
     kind.oldCell valPtr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
     ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail))
    ((instElimUninitWpOpsProgCall arm64V4Arch c.prog c.ext c.cfg c.ab c.onExit 0 1 [1] [] _ _).elim_uninit
      (ab 0 + 8#64 + BitVec.ofNat 64 pref.length) (40 - pref.length) _ fun pad hpad => ?_)
  change (ptsTo (ab 0 + 8#64 + BitVec.ofNat 64 pref.length) .full pad ∗ _) ⊢ _
  let pad40 := pref ++ pad
  have hpad40 : pad40.length = 40 := by simp [pad40, hpad]; omega
  let kindBs := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ pad40
  sep_rw [Entails.of_eq (sp48_merge_pref (ab 0) (0x8000000000000000#64 + BitVec.ofNat 64 k) pref pad hpref hpad)]
  have hExt0 : (mergeExt m dq kind.atom).calls 0 1 (errFromV4Spec m (ab 0) kindBs physAvail slotsAvail) :=
    Or.inl ⟨rfl, rfl, ab 0, kindBs, physAvail, slotsAvail, rfl⟩
  prog_ext_call! hExt0 => errBox
  · exact ⟨rfl, hsp0, by simp [kindBs, hpad40], hp_le, hs_le⟩
  prog_steps_block
  sep_apply (prostDecodeErr0Own_of_inner m.Block errBox kindBs (prostKindNonOwning_of_word pad40 hpad40 hk rfl))
  exact merge_ret_err hsp0 errBox hnone (bupd_u (a := ab 0) (bs := kindBs) (n := 48) (by simp [kindBs, hpad40]))
    (slice16_to_uninit slicePtr dataPtr (BitVec.ofNat 64 bs.length)) (by sep_perm)

private theorem merge_blk11 (hsp0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hbs_lt : bs.length < 2 ^ 64)
    (hp_le : mallocPhysCost 72 ≤ physAvail) (hs_le : mallocSlotsCost 72 ≤ slotsAvail)
    (hbpp_bd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl_bd : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hdata_bd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcond : ∃ hne : bs ≠ [], 11 ≤ bs.length ∨ (bs.getLast hne).getLsbD 7 = false) :
    (ptsToUninit (ab 0) 48 ∗ kind.oldCell valPtr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
     ptsToU64 slicePtr .full dataPtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) ⊢
      (mergeBlockCtx m kind .varint valPtr bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab).wpBlk
        11 [.int .w64 (BitVec.ofNat 64 bs.length), .int .w64 slicePtr, .int .w64 dataPtr, .int .w64 valPtr] := by
  let sp0 := ab 0
  have hsp0' : sp0.toNat + 48 ≤ 2 ^ 64 := hsp0
  prog_enter; prog_alloca_split sp0 into [24, 24]; prog_steps_block
  have hExt1 : (mergeExt m dq kind.atom).calls 1 2 (decSliceV4Spec m sp0 dataPtr dq bs physAvail slotsAvail) :=
    Or.inr (Or.inl ⟨rfl, rfl, sp0, dataPtr, bs, physAvail, slotsAvail, rfl⟩)
  prog_ext_call! hExt1 => _
  · exact ⟨rfl, hcond, hbs_lt, by omega, hdata_bd, hp_le, hs_le⟩
  cases hdec : decodeVarint bs with
  | some p =>
    obtain ⟨val, bs'⟩ := p; dsimp only
    obtain ⟨hle', _, hsub_len⟩ := decodeVarint_some_adv hdec hbs_lt
    sep_rw [Entails.of_eq (ptsToU64_0_split32 sp0 (by omega))]; prog_steps_block; prog_enter; prog_steps_block
    prog_branch_false by
      simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt,
        Nat.mod_eq_of_lt (by omega : bs.length - bs'.length < 2 ^ 64),
        show bs.length - bs'.length ≤ bs.length by omega, decide_true, Bool.not_true]
    have hadv := cursor_advance_bound hdata_bd (by omega : bs.length - bs'.length ≤ bs.length)
    rw [show bs.length - (bs.length - bs'.length) = bs'.length by omega] at hadv
    cases kind <;> (
      dsimp only [mergeBlockCtx, MergeKind.b7, MergeKind.b14, MergeKind.oldCell, MergeKind.newCell]
      prog_enter; prog_steps_block
      sep_rw [Entails.of_eq (ptsToU64_0_split32 sp0 (by omega)).symm]
      dsimp only [matchGprList, mergePost, mergeVarintField, MergeKind.newCell, Val.encodeLE, ptsToU32]; prog_reclaim
      simp only [beq_self_eq_true, ↓reduceIte, hdec]; rw [hsub_len]
      sep_rw [cur_pack bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' hbpp_bd hsl_bd hadv]
      exact Entails.trans (by sep_perm) (pure_sepConj_intro_left trivial Entails.rfl))
  | none =>
    dsimp only
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun boxPtr => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun pad8 => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜pad8.length = 8⌝ ∗ _) (AtomSep.pure_sepConj_elim_left fun hpad8 => ?_)
    sep_rw [Entails.of_eq (ptsToU64_1_split32 sp0 (by omega))]; prog_steps_block; prog_enter; prog_steps_block
    sep_rw [Entails.of_eq (ptsToU64_1_split32 sp0 (by omega)).symm]
    exact merge_ret_err hsp0 boxPtr (by unfold mergeVarintField; simp [hdec])
      (sp48_reclaim_err sp0 boxPtr pad8 hpad8)
      (slice16_to_uninit slicePtr dataPtr (BitVec.ofNat 64 bs.length)) (by sep_perm)

private theorem prost_merge_wp (w0Arg : BitVec 64)
    (hx0_wt : w0Arg.truncate 8 = BitVec.ofNat 8 wt.toNat) (hbs_lt : bs.length < 2 ^ 64)
    (hp_le : mallocPhysCost 72 ≤ physAvail) (hs_le : mallocSlotsCost 72 ≤ slotsAvail)
    (hbpp_bd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl_bd : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hdata_bd : dataPtr.toNat + bs.length ≤ 2 ^ 64) :
    (kind.oldCell valPtr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
     ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) ⊢
      wpProgCall arm64V4Arch .erased (mergeMidProg kind.b7 kind.b14) (mergeExt m dq kind.atom) { tlsBase := 0#64 }
        (fun o _ => onExit o) 3 0 [Val.int .w64 w0Arg, Val.int .w64 valPtr, Val.int .w64 bufPtrPtr]
        (fun rets => matchGprList 1 rets
          (mergePost m kind wt valPtr bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail)) := by
  refine wpProgCall_enter (A := arm64V4Arch) (P := mergeMidProg kind.b7 kind.b14) (sym := 3) (mf := {
    fn := mergeFnOf kind.b7 kind.b14, cc := 0,
    abPred := FrameChunksAbLayout prostInt32Merge_hints.frameSize prostInt32Merge_hints.chunks
  }) rfl rfl fun ab _hab => ?_
  let sp0 := ab 0
  have hAllocEq : midAllocaRes arm64V4Arch.logic (mergeFnOf kind.b7 kind.b14).allocas ab =
      (⌜sp0.toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit sp0 48 ∗ emp) := rfl
  rw [hAllocEq]
  change (_ ∗ (⌜sp0.toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit sp0 48 ∗ emp)) ⊢
    (mergeBlockCtx m kind wt valPtr bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail ab).wpFn _
  refine Entails.trans (by sep_perm : _ ⊢ ⌜sp0.toNat + 48 ≤ 2 ^ 64⌝ ∗ _)
    (AtomSep.pure_sepConj_elim_left fun hsp0 => ?_)
  prog_enter; prog_steps_block; prog_branch
  · -- wt = .varint -> Block 4
    rename_i hwt_br
    have hwt : wt = .varint := (wt_and_eq_zero_iff hx0_wt).mp hwt_br
    subst hwt; prog_steps_block; prog_branch
    · -- bs = [] -> Block 8 -> Block 2
      rename_i hempty
      have hnil : bs = [] := by
        cases bs with | nil => rfl | cons _ _ =>
          have ht := congrArg BitVec.toNat (beq_iff_eq.mp hempty)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt] at ht; simp at ht
      subst hnil
      prog_alloca_split sp0 into [8, 40]; prog_steps_block
      rw [show (0x8000000000000001#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 1 by decide]
      refine Entails.trans ?_ (merge_blk2 hsp0 hp_le hs_le 1 [] rfl (by decide) (by decide))
      have hnilPts : (emp : SepProp) ⊢ ptsTo (sp0 + 8#64) .full [] := Entails.of_eq (AtomSep.ptsTo_nil (sp0 + 8#64) .full).symm
      rw [show sp0 + 8#64 + BitVec.ofNat 64 ([] : List (BitVec 8)).length = sp0 + 8#64 by simp]
      sep_apply hnilPts; sep_perm
    · -- bs = b0 :: rest0 -> Block 5
      rename_i hempty
      cases bs with
      | nil => exact (hempty rfl).elim
      | cons b0 rest0 =>
        have hpeel : ptsTo dataPtr dq (b0 :: rest0) = (ptsTo dataPtr dq [b0] ∗ ptsTo (dataPtr + 1#64) dq rest0) := by
          have h := ptsTo_append (addr := dataPtr) (dq := dq) (bs1 := [b0]) (bs2 := rest0) (by simp at hdata_bd ⊢; omega)
          rwa [show ([b0] : List (BitVec 8)).length = 1 from rfl] at h
        sep_rw [Entails.of_eq hpeel]; prog_steps_block; prog_branch
        · -- Multi-byte -> Block 9 -> Block 11 or Block 10 -> Block 15 (decode_varint_slow)
          rename_i hb7
          prog_steps_block; prog_branch
          · rename_i hgt10
            sep_rw [Entails.of_eq hpeel.symm]
            exact Entails.trans (by sep_perm)
              (merge_blk11 hsp0 hbs_lt hp_le hs_le hbpp_bd hsl_bd hdata_bd ⟨by simp, Or.inl (bv64_gt10_toNat hbs_lt hgt10)⟩)
          · rename_i hgt10
            have hneL : b0 :: rest0 ≠ [] := by simp
            obtain ⟨pLast, hpLast, hspl⟩ := ptsTo_split_last_at_m1 dataPtr dq (b0 :: rest0) hneL hbs_lt
            rw [show pLast = dataPtr + BitVec.ofNat 64 (b0 :: rest0).length + (-1#64 : BitVec 64) by bv_omega] at hspl
            sep_rw [Entails.of_eq hpeel.symm]; sep_rw [Entails.of_eq hspl]
            prog_steps_block; prog_branch
            · -- Block 15: decode_varint_slow
              rename_i hlast7
              prog_steps_block; sep_rw [Entails.of_eq hspl.symm]
              have hExt2 : (mergeExt m dq kind.atom).calls 2 3
                  (decSlowV4Spec m bufPtrPtr slicePtr dataPtr dq (b0 :: rest0) physAvail slotsAvail) :=
                Or.inr (Or.inr ⟨rfl, rfl, bufPtrPtr, slicePtr, dataPtr, b0 :: rest0, physAvail, slotsAvail, rfl⟩)
              prog_ext_call! hExt2 => (rv0, rv1)
              cases hvs : varintSlow (b0 :: rest0) with
              | some p =>
                obtain ⟨val, k⟩ := p; dsimp only [SliceRefOwn]
                refine Entails.trans (by sep_perm : _ ⊢ ⌜rv0 = 0#64 ∧ rv1 = val⌝ ∗ _)
                  (AtomSep.pure_sepConj_elim_left fun ⟨hrv0, hrv1⟩ => ?_)
                subst rv0 rv1
                refine Entails.trans (by sep_perm : _ ⊢ ⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ _)
                  (AtomSep.pure_sepConj_elim_left fun _ => ?_)
                prog_steps_block; prog_enter; prog_steps 2
                have ⟨_, hk_le, hdec⟩ := (varintSlow_some_iff (b0 :: rest0) val k).mp hvs
                let bs' := (b0 :: rest0).drop k
                have hlen' : bs'.length = (b0 :: rest0).length - k := List.length_drop
                refine Entails.trans ?_ (merge_blk7 hsp0 val bs' (by unfold mergeVarintField; simp [hdec, bs']))
                rw [show (b0 :: rest0).length - bs'.length = k by omega, ← hlen']
                sep_rw [cur_pack bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 k) bs' hbpp_bd hsl_bd
                  (by rw [hlen']; exact cursor_advance_bound hdata_bd hk_le)]
                sep_perm
              | none =>
                dsimp only [SliceRefOwn]
                simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
                refine AtomSep.sepExists_elim fun padBs => ?_
                refine Entails.trans (by sep_perm : _ ⊢ ⌜rv0 = 1#64 ∧ padBs.length = 40⌝ ∗ _)
                  (AtomSep.pure_sepConj_elim_left fun ⟨hrv0, hpadBs⟩ => ?_)
                subst rv0; prog_steps_block; prog_enter; prog_steps_block
                have hdec_none := decodeVarint_none_of_varintSlow_none hvs
                sep_apply (prostDecodeErr0Own_of_inner m.Block rv1 (leBytes64 invalidVarintKindWord ++ padBs)
                  (prostKindNonOwning_of_word padBs hpadBs (by decide) rfl))
                exact merge_ret_err hsp0 rv1 (by unfold mergeVarintField; simp [hdec_none]) (bupd_intro _)
                  (slice16_to_uninit slicePtr (dataPtr + BitVec.ofNat 64 (min 10 (b0 :: rest0).length))
                    (BitVec.ofNat 64 ((b0 :: rest0).length - min 10 (b0 :: rest0).length))) (by sep_perm)
            · rename_i hlast7
              sep_rw [Entails.of_eq hspl.symm]
              exact Entails.trans (by sep_perm)
                (merge_blk11 hsp0 hbs_lt hp_le hs_le hbpp_bd hsl_bd hdata_bd
                  ⟨hneL, Or.inr (by rw [← signExtend32_ze64_bit31]; exact bit31_false_of_and hlast7)⟩)
        · -- 1-byte fast path -> Block 6 -> Block 7
          rename_i hb7
          have hdec1 := decodeVarint_1byte_ok rest0 (by rw [← signExtend64_bit63]; exact bit63_false_of_and_msb hb7)
          obtain ⟨hsub1, hk1⟩ := cursor_adv1 b0 rest0 hbs_lt
          prog_steps_block
          refine Entails.trans ?_ (merge_blk7 hsp0 (b0.signExtend 64) rest0 (by unfold mergeVarintField; simp [hdec1]))
          rw [hsub1, hk1]; sep_rw [Entails.of_eq hpeel.symm]
          sep_rw [cur_pack bufPtrPtr slicePtr (dataPtr + 1#64) rest0 hbpp_bd hsl_bd
            (by rw [show rest0.length = (b0 :: rest0).length - 1 by simp]; exact cursor_advance_bound hdata_bd (by simp))]
          sep_perm
  · -- wt ≠ .varint -> Block 1 -> Block 2
    rename_i hwt_br
    have hwt_ne : wt ≠ .varint := fun h => hwt_br ((wt_and_eq_zero_iff hx0_wt).mpr h)
    prog_alloca_split sp0 into [8, 1, 1, 38]; prog_steps_block
    sep_rw [Entails.of_eq (tail_pack_2 sp0 (w0Arg.truncate 8) (BitVec.truncate 8 0#64))]
    refine Entails.trans ?_ (merge_blk2 hsp0 hp_le hs_le 6 [w0Arg.truncate 8, BitVec.truncate 8 0#64]
      (mergeVarintField_ne hwt_ne bs) (by decide) (by simp))
    rw [show sp0 + 8#64 + BitVec.ofNat 64 [w0Arg.truncate 8, BitVec.truncate 8 0#64].length = sp0 + 10#64 by simp [BitVec.add_assoc]]
    sep_perm

end BodyProof

private theorem prost_merge_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (kind : MergeKind) (wt : WireType)
    (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m) (hslow : DecodeVarintSlowOk onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr kind.atom.id) ctx
      (kind.abiSpec m wt valPtr bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail) := by
  refine abiCallOk_of_wpProgCall_gpr (nArgs := 3) (nRets := 1) (sym := 3) (ccId := 0) (tp := 0#64)
    (merge_prog_linked m dq kind hpl hcodecs hwire hslow) rfl
    (by cases kind <;> (simp only [mergeStackOf, MergeKind.abiSpec, prostInt32MergeSpec, prostUint64MergeSpec]; omega))
    (fun xs =>
      ⌜∃ w0Arg, xs = [w0Arg, valPtr, bufPtrPtr] ∧ w0Arg.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
        bs.length < 2 ^ 64 ∧ mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail ∧
        bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      kind.oldCell valPtr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail)
    (fun _ rs => mergePost m kind wt valPtr bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail rs)
    (fun rb0 => by
      cases kind <;> (
        dsimp only [MergeKind.abiSpec, MergeKind.oldCell, prostInt32MergeSpec, prostUint64MergeSpec, ProstBufCursorOwn, aapcs64GprVals]
        refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, hlt, hp, hs⟩ => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ _)
          (AtomSep.pure_sepConj_elim_left fun ⟨hbpp, hsl, hdt⟩ => ?_)
        exact pure_sepConj_intro_left ⟨rb0.x0, by subst hx1 hx2; rfl, hx0, hlt, hp, hs, hbpp, hsl, hdt⟩ (by sep_perm)))
    (fun _ _ => by cases kind <;> (dsimp only [aapcs64GprVals, mergePost, MergeKind.abiSpec, MergeKind.oldCell, MergeKind.newCell, prostInt32MergeSpec, prostUint64MergeSpec]; cases mergeVarintField wt bs <;> exact Entails.rfl))
    fun xs _ => Entails.trans (AtomSep.sepConj_elim_right _ _)
      (AtomSep.pure_sepConj_elim_left fun ⟨w0Arg, hxs, hx0_wt, hbs_lt, hp_le, hs_le, hbpp_bd, hsl_bd, hdata_bd⟩ => by
        subst hxs; dsimp only [List.map]
        exact prost_merge_wp w0Arg hx0_wt hbs_lt hp_le hs_le hbpp_bd hsl_bd hdata_bd)

public section

/-- `0-sorry` `AbiCallOk` contract for `prost::encoding::int32::merge` (`prostInt32MergeAtom`, `P050`). -/
theorem prost_int32_merge_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wt : WireType)
    (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldVal : BitVec 32) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : DecodeVarintSlowOk onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr prostInt32MergeAtom.id) ctx
      (prostInt32MergeSpec m.Heap m.Block wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs
        physAvail slotsAvail m.mallocStackNeed) :=
  prost_merge_atom_ok m (.i32 oldVal) wt valPtr bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail hpl hcodecs hwire hslow

/-- `0-sorry` `AbiCallOk` contract for `prost::encoding::uint64::merge` (`prostUint64MergeAtom`, `P051`). -/
theorem prost_uint64_merge_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wt : WireType)
    (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldVal : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : DecodeVarintSlowOk onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr prostUint64MergeAtom.id) ctx
      (prostUint64MergeSpec m.Heap m.Block wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs
        physAvail slotsAvail m.mallocStackNeed) :=
  prost_merge_atom_ok m (.u64 oldVal) wt valPtr bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail hpl hcodecs hwire hslow

end

end LibsignalBinary.Proofs.Protocol.CodecsProst4
