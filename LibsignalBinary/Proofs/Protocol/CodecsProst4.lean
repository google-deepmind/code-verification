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
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
import ProofLib.VDec
import GeneratedLean.VDec.ProtoInt32MergeDecomp
import GeneratedLean.VDec.ProtoUint64MergeDecomp
import LibsignalBinary.Proofs.Protocol.CodecsProst2
import LibsignalBinary.Proofs.Protocol.CodecsProst3
import LibsignalBinary.Proofs.Protocol.CodecsProst6
import LibsignalBinary.Proofs.Protocol.CodecsProst7

/-!
# `prost::encoding::int32::merge` & `uint64::merge` Contracts (`Protocol.CodecsProst4`)

Proves `0-sorry` `AbiCallOk` contracts `prost_int32_merge_atom_ok` (`P050`, `prostInt32MergeSpec`)
and `prost_uint64_merge_atom_ok` (`P051`, `prostUint64MergeSpec`) via `ProofLib.VDec` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst4

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepConj_mono sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VDec.IR (IRReaches wpOps_call0 wpOps_call1 wpOps_call2 sepPure_intro)
open VDec.Lift (
  abiCallSpec calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
)
open VDec.High (fuse_sub_HI fuse_sub_CC)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open GeneratedLean.VDec.ProtoInt32MergeDecomp (
  protoInt32MergeMachCFG protoInt32MergeHints protoInt32MergeIR protoInt32Merge_decompiled
)
open GeneratedLean.VDec.ProtoUint64MergeDecomp (
  protoUint64MergeMachCFG protoUint64MergeHints protoUint64MergeIR protoUint64Merge_decompiled
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore decodeVarintSlowSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire ProtocolExtSpqr SliceRefOwn
  decodeVarintSlowCallSpec prostDecodeErrorFromCallSpec invalidVarintKindWord
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostInt32MergeAtom prostUint64MergeAtom
  ProstBufCursorOwn ProstDecodeErr0Own mergeVarintField
  decodeVarintSliceSpec prostInt32MergeSpec prostUint64MergeSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProst2 (
  prostKindNonOwning_of_word prostDecodeErr0Own_of_inner
  cursor_advance_bound slice16_to_uninit
  varintSlow_some_iff decodeVarint_none_of_varintSlow_none
  signExtend64_bit63 signExtend32_ze64_bit31 ptsTo_peel_at ptsTo_split_last_at_m1
)
open LibsignalBinary.Proofs.Protocol.CodecsProst3 (decode_varint_slice_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsProst6 (ptsToU64_0_split32 ptsToU64_1_split32)
open LibsignalBinary.Proofs.Protocol.CodecsProst7 (
  cursor_adv1 decodeVarint_1byte_ok decodeVarint_some_adv
)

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

/-! ## 1. Shared Pure & Spatial Helpers -/

private theorem bupd_u {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    ptsTo a .full bs ⊢ |==> ptsToUninit a n := by subst h; exact ptsTo_uninit_of_full a bs

private theorem bupd_u64 (a v : BitVec 64) : ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 := bupd_u (by simp)

private theorem bupd_join_u {A B : SepProp} {a a' : BitVec 64} {m n : Nat}
    (h1 : A ⊢ |==> ptsToUninit a m) (h2 : B ⊢ |==> ptsToUninit a' n)
    (h : m + n ≤ 2 ^ 64 := by decide) (ha : a' = a + BitVec.ofNat 64 m := by bv_omega) :
    (A ∗ B) ⊢ |==> ptsToUninit a (m + n) := by
  subst ha; exact Entails.trans (VDec.IR.bupd_sepConj_mono h1 h2) (AtomSep.bupd_mono (Entails.of_eq (ptsToUninit_add h).symm))

private theorem uninit_split2 {a a' : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64 := by decide)
    (ha : a' = a + BitVec.ofNat 64 m := by bv_omega) :
    ptsToUninit a (m + n) = (ptsToUninit a m ∗ ptsToUninit a' n) := by
  subst ha; exact ptsToUninit_add h

private theorem wt_and_eq_zero_iff {x : BitVec 64} {wt : WireType}
    (hx : x.truncate 8 = BitVec.ofNat 8 wt.toNat) :
    ((x.truncate 32 &&& 0xff#32) == 0#32) = true ↔ wt = .varint := by
  have hff : ∀ j : Fin 32, (0xff#32 : BitVec 32).getLsbD j.1 = decide (j.1 < 8) := by decide
  have h1 : x.truncate 32 &&& 0xff#32 = (x.truncate 8).zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hfi := hff ⟨i, hi⟩
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8 <;> simp [h8, hfi]
  rw [h1, hx]; cases wt <;> decide

private theorem mergeVarintField_ne {wt : WireType} (hwt : wt ≠ .varint) (bs : List (BitVec 8)) :
    mergeVarintField wt bs = none := by
  unfold mergeVarintField; cases wt <;> simp_all

private theorem sp48_split_wt (sp0 : BitVec 64) :
    ptsToUninit sp0 48 = (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 1 ∗
      ptsToUninit (sp0 + 9#64) 1 ∗ ptsToUninit (sp0 + 10#64) 38) := by
  rw [uninit_split2 (a := sp0) (a' := sp0 + 8#64) (m := 8) (n := 40),
      uninit_split2 (a := sp0 + 8#64) (a' := sp0 + 9#64) (m := 1) (n := 39),
      uninit_split2 (a := sp0 + 9#64) (a' := sp0 + 10#64) (m := 1) (n := 38)]

private theorem sp48_merge_8 (sp0 w : BitVec 64) (pad40 : List (BitVec 8)) (hpad : pad40.length = 40) :
    (ptsToU64 sp0 .full w ∗ ptsTo (sp0 + 8#64) .full pad40) = ptsTo sp0 .full (leBytes64 w ++ pad40) := by
  dsimp only [ptsToU64]
  have h := ptsTo_append (addr := sp0) (dq := .full) (bs1 := leBytes64 w) (bs2 := pad40) (by simp [hpad])
  simpa only [AtomSep.length_leBytes64] using h.symm

private theorem cur_pack (bufPtrPtr slicePtr dataPtr : BitVec 64) (bs : List (BitVec 8))
    (hbpp : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hdata : dataPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length)) ⊢
      ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs :=
  pure_sepConj_intro_left ⟨hbpp, hsl, hdata⟩ Entails.rfl

private theorem fuse_and32_EQ (a b : BitVec 32) :
    Arm64.ConditionHolds .EQ (AtomSep.logicalPState (a &&& b)) = ((a &&& b) == 0#32) := by
  simp [Arm64.ConditionHolds, AtomSep.logicalPState]

private theorem merge_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (dq : Dfrac)
    (atom : AtomSep.ObjLink.CodeAtom)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m) (hslow : DecodeVarintSlowOk onExit pl ctx m) :
    VDec.Lift.CalleeAbiEnv onExit atom pl ctx (112 + m.mallocStackNeed) protoInt32MergeMachCFG.symSigs
      (calleeEnvOfList pl protoInt32MergeMachCFG.symSigs [
        fun s => ∃ outerPtr slicePtr dataPtr bs pa sa,
          s = abiCallSpec 1 2 (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr slicePtr dataPtr .full dq bs
            (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
            (fun kindBs boxPtr => ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
              m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))),
        fun s => ∃ kindPtr kindBs pa sa,
          s = abiCallSpec 1 1 (prostDecodeErrorFromCallSpec m.Heap m.Block kindPtr .full kindBs pa sa (32 + m.mallocStackNeed)),
        fun s => ∃ sretPtr dataPtr bs pa sa,
          s = abiCallSpec 3 0 (decodeVarintSliceSpec m.Heap m.Block sretPtr dataPtr dq bs pa sa m.mallocStackNeed)
      ]) protoInt32MergeMachCFG.sretSyms := by
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      fun _ ⟨op, sp, dp, bs, pa, sa, hs⟩ =>
        ⟨_, hs, ⟨fun _ => rfl, fun _ _ => by dsimp only [decodeVarintSlowCallSpec, LibsignalBinary.Proofs.Protocol.DefsSpecsWire.DecodeVarintSlowPost]; cases varintSlow bs <;> rfl⟩,
         by dsimp only [decodeVarintSlowCallSpec]; omega, hslow op sp dp .full dq bs pa sa⟩
  | 1 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      fun _ ⟨kp, kb, pa, sa, hs⟩ =>
        ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp only [prostDecodeErrorFromCallSpec]; omega,
         hwire.prost_err_from_ok kp .full kb pa sa⟩
  | 2 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      fun _ ⟨sr, dp, bs, pa, sa, hs⟩ =>
        ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
         Nat.le_refl _,
         decode_varint_slice_atom_ok m sr dp dq bs pa sa hpl hcodecs hwire⟩
  | _ + 3 => cases h

/-! ## 2. Shared VDec Proof Macro for `int32::merge` & `uint64::merge` -/

local macro "prove_merge_varint_vdec" atom:ident cfg:ident hints:ident ir:ident decomp:ident spec:ident valCell:ident : tactic =>
  `(tactic| (
    intro onExit pl ctx _ m wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs physAvail slotsAvail hpl hcodecs hwire hslow
    have hcode : ctx ⊢ CodeAtomLoaded $atom pl :=
      Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
    let mcs := 112 + m.mallocStackNeed
    let callees := calleeEnvOfList pl protoInt32MergeMachCFG.symSigs [
      fun s => ∃ outerPtr slicePtr dataPtr bs pa sa,
        s = abiCallSpec 1 2 (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr slicePtr dataPtr .full dq bs
          (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
          (fun kindBs boxPtr => ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
            m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))),
      fun s => ∃ kindPtr kindBs pa sa,
        s = abiCallSpec 1 1 (prostDecodeErrorFromCallSpec m.Heap m.Block kindPtr .full kindBs pa sa (32 + m.mallocStackNeed)),
      fun s => ∃ sretPtr dataPtr bs pa sa,
        s = abiCallSpec 3 0 (decodeVarintSliceSpec m.Heap m.Block sretPtr dataPtr dq bs pa sa m.mallocStackNeed)
    ]
    refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
      $atom $cfg $hints $ir callees
      ($spec m.Heap m.Block wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs physAvail slotsAvail m.mallocStackNeed)
      3 1 mcs hcode $decomp (by decide) rfl (by decide) (by decide)
      (by dsimp only [prostInt32MergeSpec, prostUint64MergeSpec, protoInt32MergeHints, protoUint64MergeHints, mcs]; omega)
      ⟨fun _ => rfl, fun _ _ => by dsimp only [prostInt32MergeSpec, prostUint64MergeSpec]; cases mergeVarintField wt bs <;> rfl⟩
      (merge_callees_ok m dq $atom hpl hcodecs hwire hslow)
      ?_ (by decide)
      (VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only [mcs]; omega))
    intro ab args hab
    let sp0 := ab 0
    have ⟨_, hab0_bnd⟩ := hab.1 0 48 rfl
    have hsp0_48 : sp0.toNat + 48 ≤ 2 ^ 64 := by
      have : USER_VA_LIMIT = 2 ^ 48 := rfl; dsimp only [sp0]; omega
    rcases hpack : VDec.Lift.packArgsAux {} 0 3 args with _ | rb0
    · change IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsAux {} 0 3 args) ⌜False⌝ _ ∗ _) _
      rw [hpack]; dsimp only [Option.elim]; ir_pure_left h; exact h.elim
    rcases args with _ | ⟨v0, r0⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v0 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r0 with _ | ⟨v1, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v1 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r1 with _ | ⟨v2, r2⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v2 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r2 with _ | _ <;> try simp [VDec.Lift.packArgsAux] at hpack
    rename_i w0Arg x1Arg x2Arg
    change IRReaches _ _ _ _ _ _ (($spec m.Heap m.Block wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs physAvail slotsAvail m.mallocStackNeed).pre { x0 := w0Arg, x1 := x1Arg, x2 := x2Arg } ∗ ptsToUninit (ab 0) 48 ∗ emp) _
    dsimp only [prostInt32MergeSpec, prostUint64MergeSpec, ProstBufCursorOwn]
    ir_pure_left ⟨hx0_wt, hx1, hx2, hval_bd, hbs_lt, hp_le, hs_le⟩
    ir_pure_left ⟨hbpp_bd, hsl_bd, hdata_bd⟩
    subst x1Arg x2Arg
    let tpost := (abiCallSpec 3 1 ($spec m.Heap m.Block wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs physAvail slotsAvail m.mallocStackNeed)).post
      [.i64 w0Arg, .i64 valPtr, .i64 bufPtrPtr]
    let post := fun retVals => tpost retVals ∗ VDec.IR.allocasUninit ab ($ir).allocas 0
    change IRReaches $ir callees ab post 0 _ _ tpost
    have hret_err : ∀ (errBox : BitVec 64), mergeVarintField wt bs = none →
        IRReaches $ir callees ab post 3 [.i64 errBox]
          (ptsToUninit sp0 48 ∗ $valCell valPtr .full oldVal ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
           ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block errBox ∗
           m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)) tpost := by
      intro errBox hnone; ir_enter
      dsimp only [post, tpost, abiCallSpec, VDec.Lift.abiCallPost, prostInt32MergeSpec, prostUint64MergeSpec, VDec.IR.allocasUninit, protoInt32MergeIR, protoUint64MergeIR]
      simp only [hnone]; sep_perm
    have hB2 : ∀ (k : Nat) (pad40 : List (BitVec 8)), mergeVarintField wt bs = none →
        k < 11 → pad40.length = 40 →
        IRReaches $ir callees ab post 2 [.i64 (0x8000000000000000#64 + BitVec.ofNat 64 k)]
          (ptsToUninit sp0 8 ∗ ptsTo (sp0 + 8#64) .full pad40 ∗ $valCell valPtr .full oldVal ∗
           ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
           ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo dataPtr dq bs ∗
           m.Heap physAvail slotsAvail) tpost := by
      intro k pad40 hnone hk hpad40
      let kindBs := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ pad40
      have hkind_no := prostKindNonOwning_of_word pad40 hpad40 hk rfl
      ir_enter; ir_steps
      refine VDec.IR.wpOps.conseq (by sep_rw [Entails.of_eq (sp48_merge_8 sp0 (0x8000000000000000#64 + BitVec.ofNat 64 k) pad40 hpad40)]; sep_perm) ?_
      refine wpOps_call1 (spec := abiCallSpec 1 1 (prostDecodeErrorFromCallSpec m.Heap m.Block sp0 .full kindBs physAvail slotsAvail (32 + m.mallocStackNeed)))
        (R := $valCell valPtr .full oldVal ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo dataPtr dq bs)
        ⟨sp0, kindBs, physAvail, slotsAvail, rfl⟩
        (by ir_abi_simp; dsimp only [prostDecodeErrorFromCallSpec]
            exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepPure_intro ⟨rfl, hsp0_48, by simp [kindBs, hpad40], hp_le, hs_le⟩ Entails.rfl)))
        fun errBox => ?_
      ir_abi_simp; dsimp only [prostDecodeErrorFromCallSpec]; ir_steps
      ir_sep_rw [bupd_u (a := sp0) (bs := kindBs) (n := 48) (by simp [kindBs, hpad40])]
      ir_sep_rw [slice16_to_uninit slicePtr dataPtr (BitVec.ofNat 64 bs.length)]
      ir_sep_apply (prostDecodeErr0Own_of_inner m.Block errBox kindBs hkind_no)
      exact IRReaches.conseq (by sep_perm) (hret_err errBox hnone)
    have hB7 : ∀ (val : BitVec 64) (bs' : List (BitVec 8)),
        mergeVarintField wt bs = some (val, bs') → bs'.length ≤ bs.length →
        IRReaches $ir callees ab post 7 [.i64 valPtr, .i64 val]
          (ptsToUninit sp0 48 ∗ $valCell valPtr .full oldVal ∗
           ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
           ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) tpost := by
      intro val bs' hsome _; ir_enter; ir_steps
      dsimp only [post, tpost, abiCallSpec, VDec.Lift.abiCallPost, prostInt32MergeSpec, prostUint64MergeSpec, VDec.IR.allocasUninit, protoInt32MergeIR, protoUint64MergeIR]
      simp only [hsome]; exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left trivial Entails.rfl))
    -- B0: wire-type check
    ir_enter; ir_steps; rw [fuse_and32_EQ]; constructor <;> intro hwt_br
    · have hwt : wt = .varint := (wt_and_eq_zero_iff hx0_wt).mp hwt_br; subst hwt
      ir_enter; ir_steps; constructor <;> intro hempty
      · -- bs = [] -> B8 -> B2
        have hnil : bs = [] := by
          cases bs with
          | nil => rfl
          | cons b r =>
            exfalso; have ht := congrArg BitVec.toNat (beq_iff_eq.mp hempty)
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt] at ht; simp at ht
        subst hnil
        refine IRReaches.materialize_uninit_pre (sp0 + 8#64) 40
          (by rw [uninit_split2 (a := sp0) (a' := sp0 + 8#64) (m := 8) (n := 40)]; sep_perm) fun pad40 hpad40 => ?_
        ir_enter; ir_steps
        rw [show (9223372036854775809#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 1 by decide]
        exact IRReaches.conseq (by sep_perm) (hB2 1 pad40 rfl (by decide) hpad40)
      · -- bs non-empty -> B5
        cases bs with
        | nil => simp at hempty
        | cons b0 rest0 =>
          have hpeel : ptsTo dataPtr dq (b0 :: rest0) = (ptsTo dataPtr dq [b0] ∗ ptsTo (dataPtr + 1#64) dq rest0) := by
            have h := ptsTo_append (addr := dataPtr) (dq := dq) (bs1 := [b0]) (bs2 := rest0) (by simp at hdata_bd ⊢; omega)
            rwa [show ([b0] : List (BitVec 8)).length = 1 from rfl] at h
          refine IRReaches.conseq (by rw [hpeel]; sep_perm) ?_
          ir_enter; ir_steps; constructor <;> intro hb7
          · -- Multi-byte: B9 -> B11 (decode_varint_slice) or B10 -> B15 (decode_varint_slow)
            have hB11 : (∃ hne : b0 :: rest0 ≠ [], 11 ≤ (b0 :: rest0).length ∨ ((b0 :: rest0).getLast hne).getLsbD 7 = false) →
                IRReaches $ir callees ab post 11
                  [.i64 dataPtr, .i64 (BitVec.ofNat 64 (b0 :: rest0).length), .i64 slicePtr, .i64 valPtr]
                  (ptsToUninit sp0 48 ∗ $valCell valPtr .full oldVal ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
                   ptsToU64 slicePtr .full dataPtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest0).length) ∗
                   ptsTo dataPtr dq (b0 :: rest0) ∗ m.Heap physAvail slotsAvail) tpost := by
              intro hcond; ir_enter; ir_steps
              refine VDec.IR.wpOps.conseq (by rw [uninit_split2 (a := sp0) (a' := sp0 + 24#64) (m := 24) (n := 24)]; sep_perm) ?_
              refine wpOps_call0 (spec := abiCallSpec 3 0 (decodeVarintSliceSpec m.Heap m.Block sp0 dataPtr dq (b0 :: rest0) physAvail slotsAvail m.mallocStackNeed))
                (R := ptsToUninit (sp0 + 24#64) 24 ∗ $valCell valPtr .full oldVal ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
                  ptsToU64 slicePtr .full dataPtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest0).length))
                ⟨sp0, dataPtr, b0 :: rest0, physAvail, slotsAvail, rfl⟩
                (by ir_abi_simp; dsimp only [decodeVarintSliceSpec]
                    exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepPure_intro ⟨rfl, rfl, rfl, hcond, hbs_lt, by omega, hdata_bd, hp_le, hs_le⟩ Entails.rfl))) ?_
              ir_abi_simp; dsimp only [decodeVarintSliceSpec]
              cases hdec : decodeVarint (b0 :: rest0) with
              | some p =>
                obtain ⟨val, bs'⟩ := p; dsimp only
                obtain ⟨hle', hnot_lt, hsub_len⟩ := decodeVarint_some_adv hdec hbs_lt
                refine VDec.IR.wpOps.conseq (by rw [ptsToU64_0_split32 sp0 (by omega)]; sep_perm) ?_
                ir_steps; refine ⟨fun _ => ?_, Bool.noConfusion⟩
                ir_enter; ir_steps; rw [fuse_sub_CC, decide_eq_false hnot_lt]
                refine ⟨Bool.noConfusion, fun _ => ?_⟩
                refine IRReaches.bupd_post ?_
                ir_enter; ir_steps
                have hfor : (ptsToU32 sp0 .full 0#32 ∗ ptsToU32 (sp0 + 4#64) .full 0#32 ∗
                    ptsToU64 (sp0 + 8#64) .full val ∗ ptsToU64 (sp0 + 16#64) .full (BitVec.ofNat 64 ((b0 :: rest0).length - bs'.length)) ∗
                    ptsToUninit (sp0 + 24#64) 24) ⊢ |==> ptsToUninit sp0 48 := by
                  sep_rw [Entails.of_eq (ptsToU64_0_split32 sp0 (by omega)).symm]
                  exact Entails.trans (by sep_perm) (bupd_join_u (bupd_u64 sp0 0#64)
                    (bupd_join_u (bupd_u64 (sp0 + 8#64) val) (bupd_join_u (bupd_u64 (sp0 + 16#64) (BitVec.ofNat 64 ((b0 :: rest0).length - bs'.length))) (bupd_intro (ptsToUninit (sp0 + 24#64) 24)))))
                refine Entails.trans (by sep_perm) (Entails.trans (VDec.IR.bupd_sepConj_mono hfor (bupd_intro _)) (AtomSep.bupd_mono ?_))
                dsimp only [post, tpost, abiCallSpec, VDec.Lift.abiCallPost, prostInt32MergeSpec, prostUint64MergeSpec, VDec.IR.allocasUninit, protoInt32MergeIR, protoUint64MergeIR, mergeVarintField]
                simp only [beq_self_eq_true, ↓reduceIte, hdec]
                rw [hsub_len]
                have hadv := cursor_advance_bound hdata_bd (by omega : (b0 :: rest0).length - bs'.length ≤ (b0 :: rest0).length)
                rw [show (b0 :: rest0).length - ((b0 :: rest0).length - bs'.length) = bs'.length by omega] at hadv
                sep_rw [cur_pack bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 ((b0 :: rest0).length - bs'.length)) bs' hbpp_bd hsl_bd hadv]
                exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left trivial Entails.rfl))
              | none =>
                dsimp only; ir_exists boxPtr; ir_exists pad8; ir_pure_left hpad8
                refine VDec.IR.wpOps.conseq (by rw [ptsToU64_1_split32 sp0 (by omega)]; sep_perm) ?_
                ir_steps; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                refine IRReaches.bupd_post ?_
                ir_enter; ir_steps
                have hfor : (ptsToU32 sp0 .full 1#32 ∗ ptsToU32 (sp0 + 4#64) .full 0#32 ∗
                    ptsToU64 (sp0 + 8#64) .full boxPtr ∗ ptsTo (sp0 + 16#64) .full pad8 ∗
                    ptsToUninit (sp0 + 24#64) 24) ⊢ |==> ptsToUninit sp0 48 := by
                  sep_rw [Entails.of_eq (ptsToU64_1_split32 sp0 (by omega)).symm]
                  exact Entails.trans (by sep_perm) (bupd_join_u (bupd_u64 sp0 1#64)
                    (bupd_join_u (bupd_u64 (sp0 + 8#64) boxPtr) (bupd_join_u (bupd_u (a := sp0 + 16#64) hpad8) (bupd_intro (ptsToUninit (sp0 + 24#64) 24)))))
                have hsl_u := slice16_to_uninit slicePtr dataPtr (BitVec.ofNat 64 (b0 :: rest0).length)
                refine Entails.trans (by sep_perm) (Entails.trans (VDec.IR.bupd_sepConj_mono hfor (VDec.IR.bupd_sepConj_mono hsl_u (bupd_intro _))) (AtomSep.bupd_mono ?_))
                dsimp only [post, tpost, abiCallSpec, VDec.Lift.abiCallPost, prostInt32MergeSpec, prostUint64MergeSpec, VDec.IR.allocasUninit, protoInt32MergeIR, protoUint64MergeIR, mergeVarintField]
                simp only [beq_self_eq_true, ↓reduceIte, hdec]
                sep_perm
            ir_enter; ir_steps; rw [fuse_sub_HI]; constructor <;> intro hgt10
            · have h11 : 11 ≤ (b0 :: rest0).length := by
                have hlt := decide_eq_true_eq.mp hgt10
                simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt] at hlt; omega
              exact IRReaches.conseq (by sep_rw [Entails.of_eq hpeel.symm]; sep_perm) (hB11 ⟨by simp, Or.inl h11⟩)
            · have hneL : b0 :: rest0 ≠ [] := by simp
              obtain ⟨pLast, hpLast, hspl⟩ := ptsTo_split_last_at_m1 dataPtr dq (b0 :: rest0) hneL hbs_lt
              have hpLast' : pLast = dataPtr + BitVec.ofNat 64 (b0 :: rest0).length + 18446744073709551615#64 := by bv_omega
              rw [hpLast'] at hspl
              refine IRReaches.conseq (by sep_rw [Entails.of_eq hpeel.symm]; rw [hspl]; sep_perm) ?_
              ir_enter; ir_steps; constructor <;> intro hlast7
              · -- B15: decode_varint_slow
                ir_enter; ir_steps
                refine wpOps_call2 (spec := abiCallSpec 1 2 (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) bufPtrPtr slicePtr dataPtr .full dq (b0 :: rest0)
                  (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail)
                  (fun kindBs boxPtr => ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
                    m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72))))
                  (R := ptsToUninit sp0 48 ∗ $valCell valPtr .full oldVal)
                  ⟨bufPtrPtr, slicePtr, dataPtr, b0 :: rest0, physAvail, slotsAvail, rfl⟩
                  (by ir_abi_simp; dsimp only [decodeVarintSlowCallSpec, SliceRefOwn]; sep_rw [Entails.of_eq hspl.symm]
                      exact Entails.trans (by sep_perm) (sepConj_mono_left _
                        (sepPure_intro ⟨rfl, hbs_lt, hdata_bd⟩ (sepConj_mono_right _
                          (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hp_le, hs_le⟩ Entails.rfl)))))))
                  fun rv0 rv1 => ?_
                ir_abi_simp; dsimp only [decodeVarintSlowCallSpec, LibsignalBinary.Proofs.Protocol.DefsSpecsWire.DecodeVarintSlowPost, SliceRefOwn]
                cases hvs : varintSlow (b0 :: rest0) with
                | some p =>
                  obtain ⟨val, k⟩ := p; dsimp only; ir_pure_left ⟨hrv0, hrv1⟩; subst rv0 rv1
                  ir_pure_left _; ir_steps
                  have ⟨_, hk_le, hdec⟩ := (varintSlow_some_iff (b0 :: rest0) val k).mp hvs
                  let bs' := (b0 :: rest0).drop k
                  have hlen' : bs'.length = (b0 :: rest0).length - k := List.length_drop
                  have hk_eq : (b0 :: rest0).length - bs'.length = k := by omega
                  refine ⟨Bool.noConfusion, fun _ => ?_⟩
                  ir_enter
                  refine IRReaches.conseq ?_ (hB7 val bs' (by unfold mergeVarintField; simp [hdec, bs']) (by omega))
                  rw [hk_eq, ← hlen']
                  sep_rw [cur_pack bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 k) bs' hbpp_bd hsl_bd
                    (by rw [hlen']; exact cursor_advance_bound hdata_bd hk_le)]
                  sep_perm
                | none =>
                  dsimp only; ir_exists padBs; ir_pure_left ⟨hrv0, hpadBs⟩; subst rv0; ir_steps
                  refine ⟨fun _ => ?_, Bool.noConfusion⟩
                  have hdec_none := decodeVarint_none_of_varintSlow_none hvs
                  ir_sep_rw [slice16_to_uninit slicePtr
                    (dataPtr + BitVec.ofNat 64 (min 10 (b0 :: rest0).length))
                    (BitVec.ofNat 64 ((b0 :: rest0).length - min 10 (b0 :: rest0).length))]
                  ir_sep_apply (prostDecodeErr0Own_of_inner m.Block rv1 (leBytes64 invalidVarintKindWord ++ padBs)
                    (prostKindNonOwning_of_word padBs hpadBs (by decide) rfl))
                  exact IRReaches.conseq (by sep_perm) (hret_err rv1 (by unfold mergeVarintField; simp [hdec_none]))
              · exact IRReaches.conseq (by sep_rw [Entails.of_eq hspl.symm]; sep_perm)
                  (hB11 ⟨hneL, Or.inr (by rw [← signExtend32_ze64_bit31]; exact hlast7)⟩)
          · -- 1-byte fast path: B6 -> B7
            have hdec1 := decodeVarint_1byte_ok rest0 (by rw [← signExtend64_bit63]; exact hb7)
            obtain ⟨hsub1, hk1⟩ := cursor_adv1 b0 rest0 hbs_lt
            ir_enter; ir_steps
            refine IRReaches.conseq ?_ (hB7 (b0.signExtend 64) rest0 (by unfold mergeVarintField; simp [hdec1]) (by simp))
            rw [hsub1, hk1]
            sep_rw [Entails.of_eq hpeel.symm]
            sep_rw [cur_pack bufPtrPtr slicePtr (dataPtr + 1#64) rest0 hbpp_bd hsl_bd
              (by rw [show rest0.length = (b0 :: rest0).length - 1 by simp]; exact cursor_advance_bound hdata_bd (by simp))]
            sep_perm
    · -- wt ≠ .varint -> B1 -> B2
      have hwt_ne : wt ≠ .varint := fun h => Bool.eq_false_iff.mp hwt_br ((wt_and_eq_zero_iff hx0_wt).mpr h)
      refine IRReaches.materialize_uninit_pre (sp0 + 10#64) 38
        (by rw [sp48_split_wt sp0]; sep_perm) fun pad38 hpad38 => ?_
      ir_enter; ir_steps
      have hpad40 : (w0Arg.truncate 8 :: BitVec.truncate 8 0#32 :: pad38).length = 40 := by simp [hpad38]
      rw [show (6#64 &&& 0xffffffffffff#64 ||| 0x8000000000000000#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 6 by decide]
      refine IRReaches.conseq ?_ (hB2 6 (w0Arg.truncate 8 :: BitVec.truncate 8 0#32 :: pad38) (mergeVarintField_ne hwt_ne bs) (by decide) hpad40)
      have htail : (AtomSep.ptsToU8 (sp0 + 8#64) .full (w0Arg.truncate 8) ∗
          AtomSep.ptsToU8 (sp0 + 9#64) .full (BitVec.truncate 8 0#32) ∗ ptsTo (sp0 + 10#64) .full pad38) =
          ptsTo (sp0 + 8#64) .full (w0Arg.truncate 8 :: BitVec.truncate 8 0#32 :: pad38) := by
        dsimp only [AtomSep.ptsToU8]
        have h1 := ptsTo_append (addr := sp0 + 8#64) (dq := .full) (bs1 := [w0Arg.truncate 8]) (bs2 := BitVec.truncate 8 0#32 :: pad38) (by simp [hpad38])
        have h2 := ptsTo_append (addr := sp0 + 9#64) (dq := .full) (bs1 := [BitVec.truncate 8 0#32]) (bs2 := pad38) (by simp [hpad38])
        simp only [List.length_singleton, List.singleton_append] at h1 h2
        rw [show sp0 + 8#64 + 1#64 = sp0 + 9#64 by bv_omega] at h1
        rw [show sp0 + 9#64 + 1#64 = sp0 + 10#64 by bv_omega] at h2
        rw [h1, h2]
      sep_rw [Entails.of_eq htail]; sep_perm
  ))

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
        physAvail slotsAvail m.mallocStackNeed) := by
  revert onExit pl ctx ‹SepPersistent ctx› m wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs physAvail slotsAvail hpl hcodecs hwire hslow
  prove_merge_varint_vdec prostInt32MergeAtom protoInt32MergeMachCFG protoInt32MergeHints
    protoInt32MergeIR protoInt32Merge_decompiled prostInt32MergeSpec ptsToU32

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
        physAvail slotsAvail m.mallocStackNeed) := by
  revert onExit pl ctx ‹SepPersistent ctx› m wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs physAvail slotsAvail hpl hcodecs hwire hslow
  prove_merge_varint_vdec prostUint64MergeAtom protoUint64MergeMachCFG protoUint64MergeHints
    protoUint64MergeIR protoUint64Merge_decompiled prostUint64MergeSpec ptsToU64

end LibsignalBinary.Proofs.Protocol.CodecsProst4
