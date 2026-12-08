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
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst4 -- proof-setup: allow-public-import
import ProofLib.VDec
import GeneratedLean.VDec.ProtoSkipFieldDecomp
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.CodecsProst2
import LibsignalBinary.Proofs.Protocol.CodecsProst3
import LibsignalBinary.Proofs.Protocol.CodecsProst5
import LibsignalBinary.Proofs.Protocol.CodecsProst6
import LibsignalBinary.Proofs.Protocol.CodecsProst7

/-!
# `prost::encoding::skip_field` Contract (`Protocol.CodecsProst8`)

Proves the top-level `0-sorry` `AbiCallOk` contract `prost_skip_field_atom_ok` (`P042`,
`prostSkipFieldSpec`) for `prostSkipFieldAtom` via `ProofLib.VDec` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst8

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VDec.IR (IRReaches wpOps_call0 wpOps_call1 wpOps_call2 sepPure_intro)
open VDec.Lift (
  abiCallSpec calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
)
open VDec.High (fuse_sub_HI fuse_sub_CC fuse_sub_CS fuse_sub_LS fuse_sub_EQ fuse_sub_NE)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeVarint skipBytes skipScalar skipField skipGroup
)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open GeneratedLean.VDec.ProtoSkipFieldDecomp (
  protoSkipFieldMachCFG protoSkipFieldHints protoSkipFieldIR protoSkipField_decompiled
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire SliceRefOwn DecodeVarintSlowPost
  decodeVarintSlowCallSpec prostDecodeErrorFromCallSpec invalidVarintKindWord
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostSkipFieldAtom ProstBufCursorOwn ProstDecodeErr0Own prostDecodeErr0Own_peek_nz
  decodeVarintSliceSpec prostSkipFieldSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProst2 (
  prostKindNonOwning_of_word prostDecodeErr0Own_of_inner
  ptsToU64_pair_eq cursor_advance_bound slice16_to_uninit
  varintSlow_some_iff decodeVarint_none_of_varintSlow_none
  signExtend64_bit63 signExtend32_ze64_bit31 ptsTo_split_last_at_m1
)
open LibsignalBinary.Proofs.Protocol.CodecsProst3 (decode_varint_slice_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsProst4 (DecodeVarintSlowOk)
open LibsignalBinary.Proofs.Protocol.CodecsProst5 (
  drop_chain suffix_of_drop_k skipField_some_suffix
  skipGroup_of_decodeVarint_none skipGroup_of_key_ge32 skipGroup_of_wt_none
  skipGroup_of_tag_zero skipGroup_endGroup
  skipGroup_nonEndGroup cursor_chain_ptr ptsTo_split_at_drop
  wireType_ofNat_of_lt6 wireType_ofNat_of_ge6 key_and7_toNat key_hi32_iff
)
open LibsignalBinary.Proofs.Protocol.CodecsProst6 (ptsToU64_0_split32 ptsToU64_1_split32)
open LibsignalBinary.Proofs.Protocol.CodecsProst7 (
  cursor_adv1 decodeVarint_1byte_ok decodeVarint_some_adv
)

/-! ## 1. Pure & Spatial Helpers -/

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

private theorem sp48_merge_8 (sp0 w : BitVec 64) (pad40 : List (BitVec 8)) (hpad : pad40.length = 40) :
    (ptsToU64 sp0 .full w ∗ ptsTo (sp0 + 8#64) .full pad40) = ptsTo sp0 .full (leBytes64 w ++ pad40) := by
  dsimp only [ptsToU64]
  have h := ptsTo_append (addr := sp0) (dq := .full) (bs1 := leBytes64 w) (bs2 := pad40) (by simp [hpad])
  simpa only [AtomSep.length_leBytes64] using h.symm

private theorem sp48_merge_16 (sp0 w0 w1 : BitVec 64) (pad32 : List (BitVec 8)) (hpad : pad32.length = 32) :
    (ptsToU64 sp0 .full w0 ∗ ptsToU64 (sp0 + 8#64) .full w1 ∗ ptsTo (sp0 + 16#64) .full pad32) =
      ptsTo sp0 .full (leBytes64 w0 ++ (leBytes64 w1 ++ pad32)) := by
  rw [← sepConj_assoc, ← ptsToU64_pair_eq sp0 w0 w1]
  have h := ptsTo_append (addr := sp0) (dq := .full) (bs1 := leBytes64 w0 ++ leBytes64 w1) (bs2 := pad32) (by simp [hpad])
  simpa only [List.length_append, AtomSep.length_leBytes64, List.append_assoc] using h.symm

private theorem cur_pack (bufPtrPtr slicePtr dataPtr : BitVec 64) (bs : List (BitVec 8))
    (hbpp : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hdata : dataPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length)) ⊢
      ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs :=
  pure_sepConj_intro_left ⟨hbpp, hsl, hdata⟩ Entails.rfl

private theorem wt_and_ff (x : BitVec 64) {wt : WireType}
    (hx : x.truncate 8 = BitVec.ofNat 8 wt.toNat) :
    x.truncate 32 &&& 0xff#32 = BitVec.ofNat 32 wt.toNat := by
  have hff : ∀ j : Fin 32, (0xff#32 : BitVec 32).getLsbD j.1 = decide (j.1 < 8) := by decide
  have h1 : x.truncate 32 &&& 0xff#32 = (x.truncate 8).zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hfi := hff ⟨i, hi⟩
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8 <;> simp [h8, hfi]
  rw [h1, hx]; cases wt <;> decide

private theorem lsr_w_3_toNat {key : BitVec 64} (hlt : key.toNat < 2 ^ 32) :
    ((key.truncate 32) >>> 3).toNat = key.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]

private theorem bupd_sp48_0 (sp0 val n : BitVec 64) (h : sp0.toNat + 48 ≤ 2 ^ 64) :
    (ptsToU32 sp0 .full 0#32 ∗ ptsToU32 (sp0 + 4#64) .full 0#32 ∗
     ptsToU64 (sp0 + 8#64) .full val ∗ ptsToU64 (sp0 + 16#64) .full n ∗
     ptsToUninit (sp0 + 24#64) 24) ⊢ |==> ptsToUninit sp0 48 := by
  sep_rw [Entails.of_eq (ptsToU64_0_split32 sp0 (by omega)).symm]
  exact Entails.trans (by sep_perm) (bupd_join_u (bupd_u64 sp0 0#64)
    (bupd_join_u (bupd_u64 (sp0 + 8#64) val) (bupd_join_u (bupd_u64 (sp0 + 16#64) n) (bupd_intro (ptsToUninit (sp0 + 24#64) 24)))))

private theorem ptsTo_peel1 (p : BitVec 64) (dq : Dfrac) (b0 : BitVec 8) (r : List (BitVec 8))
    (h : p.toNat + (b0 :: r).length ≤ 2 ^ 64) :
    ptsTo p dq (b0 :: r) = (ptsTo p dq [b0] ∗ ptsTo (p + 1#64) dq r) := by
  have h1 := ptsTo_append (addr := p) (dq := dq) (bs1 := [b0]) (bs2 := r) (by simp at h ⊢; omega)
  rwa [show ([b0] : List (BitVec 8)).length = 1 from rfl] at h1

private theorem nil_of_len_beq0 {bs : List (BitVec 8)} (hlt : bs.length < 2 ^ 64)
    (he : (BitVec.ofNat 64 bs.length == 0#64) = true) : bs = [] := by
  cases bs with | nil => rfl | cons b r =>
    exfalso; have ht := congrArg BitVec.toNat (beq_iff_eq.mp he)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht; simp at ht

private theorem gt10_to_ge11 {n : Nat} (hlt : n < 2 ^ 64) (h : decide (10#64 < BitVec.ofNat 64 n) = true) :
    11 ≤ n := by
  have h1 := decide_eq_true_eq.mp h
  simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1; omega

private abbrev skipCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac) (selfPred : VDec.IR.IRCallSpec → Prop) : VDec.IR.CalleeEnv :=
  calleeEnvOfList pl protoSkipFieldMachCFG.symSigs [
    fun s => ∃ outerPtr slicePtr dataPtr bs pa sa,
      s = abiCallSpec 1 2 (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr slicePtr dataPtr .full dq bs
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun kindBs boxPtr => ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))),
    fun s => ∃ kindPtr kindBs pa sa,
      s = abiCallSpec 1 1 (prostDecodeErrorFromCallSpec m.Heap m.Block kindPtr .full kindBs pa sa (32 + m.mallocStackNeed)),
    selfPred,
    fun s => ∃ sretPtr dataPtr bs pa sa,
      s = abiCallSpec 3 0 (decodeVarintSliceSpec m.Heap m.Block sretPtr dataPtr dq bs pa sa m.mallocStackNeed)
  ]

private theorem unpack_args4_ok {args : List VDec.IR.Val} {rb0 : AtomSep.MachineRegs}
    (h : VDec.Lift.packArgsAux {} 0 4 args = some rb0) :
    ∃ w0 x1 x2 x3 : BitVec 64, args = [.i64 w0, .i64 x1, .i64 x2, .i64 x3] ∧
      rb0 = { x0 := w0, x1 := x1, x2 := x2, x3 := x3 } := by
  rcases args with _ | ⟨v0, r0⟩; · simp [VDec.Lift.packArgsAux] at h
  cases v0 <;> try simp [VDec.Lift.packArgsAux] at h
  rcases r0 with _ | ⟨v1, r1⟩; · simp [VDec.Lift.packArgsAux] at h
  cases v1 <;> try simp [VDec.Lift.packArgsAux] at h
  rcases r1 with _ | ⟨v2, r2⟩; · simp [VDec.Lift.packArgsAux] at h
  cases v2 <;> try simp [VDec.Lift.packArgsAux] at h
  rcases r2 with _ | ⟨v3, r3⟩; · simp [VDec.Lift.packArgsAux] at h
  cases v3 <;> try simp [VDec.Lift.packArgsAux] at h
  rcases r3 with _ | _ <;> try simp [VDec.Lift.packArgsAux] at h
  exact ⟨_, _, _, _, rfl, h.symm⟩

private theorem skip_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (dq : Dfrac)
    (mcs : Nat) (hmcs : 112 + m.mallocStackNeed ≤ mcs)
    (selfPred : VDec.IR.IRCallSpec → Prop)
    (hself : ∀ s, selfPred s → ∃ spec : AtomSep.AbiSpec,
      s = abiCallSpec 4 1 spec ∧ VDec.Lift.OnlyArgsRets 4 1 spec ∧ spec.stackNeed ≤ mcs ∧
      AbiCallOk onExit (pl.atomAddr prostSkipFieldAtom.id) ctx spec)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m) (hslow : DecodeVarintSlowOk onExit pl ctx m) :
    VDec.Lift.CalleeAbiEnv onExit prostSkipFieldAtom pl ctx mcs protoSkipFieldMachCFG.symSigs
      (skipCallees m dq selfPred) protoSkipFieldMachCFG.sretSyms := by
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      fun _ ⟨op, sp, dp, bs, pa, sa, hs⟩ =>
        ⟨_, hs, ⟨fun _ => rfl, fun _ _ => by dsimp only [decodeVarintSlowCallSpec, DecodeVarintSlowPost]; cases varintSlow bs <;> rfl⟩,
         by dsimp only [decodeVarintSlowCallSpec]; omega, hslow op sp dp .full dq bs pa sa⟩
  | 1 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      fun _ ⟨kp, kb, pa, sa, hs⟩ =>
        ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp only [prostDecodeErrorFromCallSpec]; omega,
         hwire.prost_err_from_ok kp .full kb pa sa⟩
  | 2 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers _ r.offset) hself
  | 3 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers _ r.offset)
      fun _ ⟨sr, dp, bs, pa, sa, hs⟩ =>
        ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
         by dsimp only [decodeVarintSliceSpec]; omega,
         decode_varint_slice_atom_ok m sr dp dq bs pa sa hpl hcodecs hwire⟩
  | _ + 4 => cases h

/-! ## 2. Top-Level `prost_skip_field_atom_ok` (`P042`) -/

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
  have hcode : ctx ⊢ CodeAtomLoaded prostSkipFieldAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  induction depth generalizing wt tag dataPtr bs with
  | zero =>
    let mcs := 192 + m.mallocStackNeed
    let callees := skipCallees m dq (fun _ => False)
    refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
      prostSkipFieldAtom protoSkipFieldMachCFG protoSkipFieldHints protoSkipFieldIR callees
      (prostSkipFieldSpec m.Heap m.Block wt tag 0 bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail m.mallocStackNeed)
      4 1 mcs hcode protoSkipField_decompiled (by decide) rfl (by decide) (by decide)
      (by dsimp only [prostSkipFieldSpec, protoSkipFieldHints, mcs]; omega)
      ⟨fun _ => rfl, fun _ _ => by dsimp only [prostSkipFieldSpec]; cases skipField (2 * bs.length + 2) 0 tag.toNat wt bs <;> rfl⟩
      (skip_callees_ok m dq mcs (by dsimp only [mcs]; omega) (fun _ => False) (fun _ h => h.elim) hpl hcodecs hwire hslow)
      ?_ (by decide)
      (VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only [mcs]; omega))
    intro ab args hab
    let sp0 := ab 0
    have ⟨_, hab0_bnd⟩ := hab.1 0 48 rfl
    have hsp0_48 : sp0.toNat + 48 ≤ 2 ^ 64 := by have : USER_VA_LIMIT = 2 ^ 48 := rfl; dsimp only [sp0]; omega
    rcases hpack : VDec.Lift.packArgsAux {} 0 4 args with _ | rb0
    · change IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsAux {} 0 4 args) ⌜False⌝ _ ∗ _) _
      rw [hpack]; dsimp only [Option.elim]; ir_pure_left h; exact h.elim
    obtain ⟨w0Arg, x1Arg, x2Arg, x3Arg, rfl, rfl⟩ := unpack_args4_ok hpack
    change IRReaches _ _ _ _ _ _ ((prostSkipFieldSpec m.Heap m.Block wt tag 0 bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail m.mallocStackNeed).pre { x0 := w0Arg, x1 := x1Arg, x2 := x2Arg, x3 := x3Arg } ∗ ptsToUninit sp0 48 ∗ emp) _
    dsimp only [prostSkipFieldSpec, ProstBufCursorOwn]
    ir_pure_left ⟨_, _, hx2, hx3, _, _, hp_le, hs_le⟩
    ir_pure_left ⟨_, _, _⟩; subst x2Arg
    let tpost := (abiCallSpec 4 1 (prostSkipFieldSpec m.Heap m.Block wt tag 0 bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail m.mallocStackNeed)).post
      [.i64 w0Arg, .i64 x1Arg, .i64 bufPtrPtr, .i64 x3Arg]
    let post := fun rv => tpost rv ∗ VDec.IR.allocasUninit ab protoSkipFieldIR.allocas 0
    change IRReaches protoSkipFieldIR callees ab post 0 _ _ tpost
    ir_enter; rw [hx3]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
    refine IRReaches.materialize_uninit_pre (sp0 + 8#64) 40
      (by rw [uninit_split2 (a := sp0) (a' := sp0 + 8#64) (m := 8) (n := 40)]; sep_perm) fun pad40 hpad40 => ?_
    ir_enter; ir_enter; ir_steps; ir_enter
    let kindBs := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 2) ++ pad40
    have hkind_no := prostKindNonOwning_of_word pad40 hpad40 (k := 2) (by decide) rfl
    refine VDec.IR.wpOps.conseq (by
      rw [show ((9#64 &&& 281474976710655#64 ||| 9223372036854775808#64) - 7#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 2 by decide]
      sep_rw [Entails.of_eq (sp48_merge_8 sp0 (0x8000000000000000#64 + BitVec.ofNat 64 2) pad40 hpad40)]; sep_perm) ?_
    refine wpOps_call1 (spec := abiCallSpec 1 1 (prostDecodeErrorFromCallSpec m.Heap m.Block sp0 .full kindBs physAvail slotsAvail (32 + m.mallocStackNeed)))
      (R := ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dataPtr ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo dataPtr dq bs)
      ⟨sp0, kindBs, physAvail, slotsAvail, rfl⟩
      (by ir_abi_simp; dsimp only [prostDecodeErrorFromCallSpec]
          exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepPure_intro ⟨rfl, hsp0_48, by simp [kindBs, hpad40], hp_le, hs_le⟩ Entails.rfl)))
      fun errBox => ?_
    ir_abi_simp; dsimp only [prostDecodeErrorFromCallSpec]
    ir_sep_rw [bupd_u (a := sp0) (bs := kindBs) (n := 48) (by simp [kindBs, hpad40])]
    ir_sep_rw [slice16_to_uninit slicePtr dataPtr (BitVec.ofNat 64 bs.length)]
    ir_sep_apply (prostDecodeErr0Own_of_inner m.Block errBox kindBs hkind_no)
    ir_steps
    dsimp only [post, tpost, abiCallSpec, VDec.Lift.abiCallPost, prostSkipFieldSpec, VDec.IR.allocasUninit, protoSkipFieldIR]
    have hnone : skipField (2 * bs.length + 2) 0 tag.toNat wt bs = none := by unfold skipField; simp
    simp only [hnone]; sep_perm
  | succ depth' ih =>
    let mcs := 96 * (depth' + 1) + 192 + m.mallocStackNeed
    let selfPred : VDec.IR.IRCallSpec → Prop := fun s =>
      ∃ wtI tagI dpI bsI, s = abiCallSpec 4 1
        (prostSkipFieldSpec m.Heap m.Block wtI tagI depth' bufPtrPtr slicePtr dpI dq bsI physAvail slotsAvail m.mallocStackNeed)
    let callees := skipCallees m dq selfPred
    refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
      prostSkipFieldAtom protoSkipFieldMachCFG protoSkipFieldHints protoSkipFieldIR callees
      (prostSkipFieldSpec m.Heap m.Block wt tag (depth' + 1) bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail m.mallocStackNeed)
      4 1 mcs hcode protoSkipField_decompiled (by decide) rfl (by decide) (by decide)
      (by dsimp only [prostSkipFieldSpec, protoSkipFieldHints, mcs]; omega)
      ⟨fun _ => rfl, fun _ _ => by dsimp only [prostSkipFieldSpec]; cases skipField (2 * bs.length + 2) (depth' + 1) tag.toNat wt bs <;> rfl⟩
      (skip_callees_ok m dq mcs (by dsimp only [mcs]; omega) selfPred
        (fun _ ⟨wtI, tagI, dpI, bsI, hs⟩ =>
          ⟨_, hs, ⟨fun _ => rfl, fun _ _ => by dsimp only [prostSkipFieldSpec]; cases skipField (2 * bsI.length + 2) depth' tagI.toNat wtI bsI <;> rfl⟩,
           by dsimp only [prostSkipFieldSpec, mcs]; omega, ih wtI tagI dpI bsI⟩)
        hpl hcodecs hwire hslow)
      ?_ (by decide)
      (VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only [mcs]; omega))
    intro ab args hab
    let sp0 := ab 0
    have ⟨_, hab0_bnd⟩ := hab.1 0 48 rfl
    have hsp0_48 : sp0.toNat + 48 ≤ 2 ^ 64 := by have : USER_VA_LIMIT = 2 ^ 48 := rfl; dsimp only [sp0]; omega
    rcases hpack : VDec.Lift.packArgsAux {} 0 4 args with _ | rb0
    · change IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsAux {} 0 4 args) ⌜False⌝ _ ∗ _) _
      rw [hpack]; dsimp only [Option.elim]; ir_pure_left h; exact h.elim
    obtain ⟨w0Arg, x1Arg, x2Arg, x3Arg, rfl, rfl⟩ := unpack_args4_ok hpack
    change IRReaches _ _ _ _ _ _ ((prostSkipFieldSpec m.Heap m.Block wt tag (depth' + 1) bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail m.mallocStackNeed).pre { x0 := w0Arg, x1 := x1Arg, x2 := x2Arg, x3 := x3Arg } ∗ ptsToUninit sp0 48 ∗ emp) _
    dsimp only [prostSkipFieldSpec, ProstBufCursorOwn]
    ir_pure_left ⟨hx0_wt, hx1_tag, hx2, hx3, hdepth_lt, hbs_lt, hp_le, hs_le⟩
    ir_pure_left ⟨hbpp_bd, hsl_bd, hdata_bd⟩; subst x2Arg
    have hdepth'_lt : depth' < 2 ^ 32 := by omega
    let tpost := (abiCallSpec 4 1 (prostSkipFieldSpec m.Heap m.Block wt tag (depth' + 1) bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail m.mallocStackNeed)).post
      [.i64 w0Arg, .i64 x1Arg, .i64 bufPtrPtr, .i64 x3Arg]
    let post := fun rv => tpost rv ∗ VDec.IR.allocasUninit ab protoSkipFieldIR.allocas 0
    change IRReaches protoSkipFieldIR callees ab post 0 _ _ tpost
    -- Shared exit/error helpers
    have hB46 : ∀ (errBox : BitVec 64), skipField (2 * bs.length + 2) (depth' + 1) tag.toNat wt bs = none →
        IRReaches protoSkipFieldIR callees ab post 46 [.i64 errBox]
          (ptsToUninit sp0 48 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
           ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block errBox ∗
           m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)) tpost := by
      intro errBox hnone; ir_enter
      dsimp only [post, tpost, abiCallSpec, VDec.Lift.abiCallPost, prostSkipFieldSpec, VDec.IR.allocasUninit, protoSkipFieldIR]
      simp only [hnone]; sep_perm
    have hB58 : ∀ (kindBs : List (BitVec 8)) (slA slB : BitVec 64),
        skipField (2 * bs.length + 2) (depth' + 1) tag.toNat wt bs = none →
        kindBs.length = 48 → LibsignalBinary.Proofs.Protocol.DefsLayout.ProstKindNonOwning kindBs →
        IRReaches protoSkipFieldIR callees ab post 58 []
          (ptsTo sp0 .full kindBs ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
           ptsToU64 slicePtr .full slA ∗ ptsToU64 (slicePtr + 8#64) .full slB ∗
           ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) tpost := by
      intro kindBs slA slB hnone hklen hkind_no; ir_enter
      refine wpOps_call1 (spec := abiCallSpec 1 1 (prostDecodeErrorFromCallSpec m.Heap m.Block sp0 .full kindBs physAvail slotsAvail (32 + m.mallocStackNeed)))
        (R := ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full slA ∗
          ptsToU64 (slicePtr + 8#64) .full slB ∗ ptsTo dataPtr dq bs)
        ⟨sp0, kindBs, physAvail, slotsAvail, rfl⟩
        (by ir_abi_simp; dsimp only [prostDecodeErrorFromCallSpec]
            exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepPure_intro ⟨rfl, hsp0_48, hklen, hp_le, hs_le⟩ Entails.rfl)))
        fun errBox => ?_
      ir_abi_simp; dsimp only [prostDecodeErrorFromCallSpec]
      ir_sep_rw [bupd_u (a := sp0) (bs := kindBs) (n := 48) hklen]
      ir_sep_rw [slice16_to_uninit slicePtr slA slB]
      ir_sep_apply (prostDecodeErr0Own_of_inner m.Block errBox kindBs hkind_no)
      ir_steps
      dsimp only [post, tpost, abiCallSpec, VDec.Lift.abiCallPost, prostSkipFieldSpec, VDec.IR.allocasUninit, protoSkipFieldIR]
      simp only [hnone]; sep_perm
    have hB57 : ∀ (k : Nat) (slA slB : BitVec 64),
        skipField (2 * bs.length + 2) (depth' + 1) tag.toNat wt bs = none → k < 11 →
        IRReaches protoSkipFieldIR callees ab post 57 [.i64 (0x8000000000000000#64 + BitVec.ofNat 64 k)]
          (ptsToUninit sp0 48 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
           ptsToU64 slicePtr .full slA ∗ ptsToU64 (slicePtr + 8#64) .full slB ∗
           ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) tpost := by
      intro k slA slB hnone hk
      refine IRReaches.materialize_uninit_pre (sp0 + 8#64) 40
        (by rw [uninit_split2 (a := sp0) (a' := sp0 + 8#64) (m := 8) (n := 40)]; sep_perm) fun pad40 hpad40 => ?_
      ir_enter; ir_steps
      refine IRReaches.conseq ?_ (hB58 (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ pad40) slA slB hnone
        (by simp [hpad40]) (prostKindNonOwning_of_word pad40 hpad40 hk rfl))
      sep_rw [Entails.of_eq (sp48_merge_8 sp0 (0x8000000000000000#64 + BitVec.ofNat 64 k) pad40 hpad40)]; sep_perm
    have hB34 : ∀ (slA slB : BitVec 64), skipField (2 * bs.length + 2) (depth' + 1) tag.toNat wt bs = none →
        IRReaches protoSkipFieldIR callees ab post 34 []
          (ptsToUninit sp0 48 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
           ptsToU64 slicePtr .full slA ∗ ptsToU64 (slicePtr + 8#64) .full slB ∗
           ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) tpost := by
      intro slA slB hnone; ir_enter
      rw [show (9223372036854775809#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 1 by decide]
      exact hB57 1 slA slB hnone (by decide)
    have hB45 : ∀ (slA slB : BitVec 64) (boxPtr : BitVec 64) (pad8 : List (BitVec 8)),
        skipField (2 * bs.length + 2) (depth' + 1) tag.toNat wt bs = none → pad8.length = 8 →
        IRReaches protoSkipFieldIR callees ab post 45 []
          (ptsToU32 sp0 .full 1#32 ∗ ptsToU32 (sp0 + 4#64) .full 0#32 ∗
           ptsToU64 (sp0 + 8#64) .full boxPtr ∗ ptsTo (sp0 + 16#64) .full pad8 ∗ ptsToUninit (sp0 + 24#64) 24 ∗
           ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full slA ∗ ptsToU64 (slicePtr + 8#64) .full slB ∗
           ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block boxPtr ∗
           m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)) tpost := by
      intro slA slB boxPtr pad8 hnone hpad8; ir_enter; ir_steps
      have hfor : (ptsToU32 sp0 .full 1#32 ∗ ptsToU32 (sp0 + 4#64) .full 0#32 ∗
          ptsToU64 (sp0 + 8#64) .full boxPtr ∗ ptsTo (sp0 + 16#64) .full pad8 ∗
          ptsToUninit (sp0 + 24#64) 24) ⊢ |==> ptsToUninit sp0 48 := by
        sep_rw [Entails.of_eq (ptsToU64_1_split32 sp0 (by omega)).symm]
        exact Entails.trans (by sep_perm) (bupd_join_u (bupd_u64 sp0 1#64)
          (bupd_join_u (bupd_u64 (sp0 + 8#64) boxPtr) (bupd_join_u (bupd_u (a := sp0 + 16#64) hpad8) (bupd_intro (ptsToUninit (sp0 + 24#64) 24)))))
      ir_sep_rw [hfor]; ir_sep_rw [slice16_to_uninit slicePtr slA slB]
      exact IRReaches.conseq (by sep_perm) (hB46 boxPtr hnone)
    have hB59 : ∀ (curBs : List (BitVec 8)) (n : BitVec 64),
        curBs.length ≤ bs.length → n.toNat ≤ curBs.length →
        skipField (2 * bs.length + 2) (depth' + 1) tag.toNat wt bs = some (curBs.drop n.toNat) →
        IRReaches protoSkipFieldIR callees ab post 59
          [.i64 slicePtr, .i64 (BitVec.ofNat 64 curBs.length), .i64 n]
          (ptsToUninit sp0 48 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
           ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) ∗
           ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length) ∗
           ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) tpost := by
      intro curBs n hcur_le hn_le hsome; ir_enter; ir_steps
      dsimp only [post, tpost, abiCallSpec, VDec.Lift.abiCallPost, prostSkipFieldSpec, VDec.IR.allocasUninit, protoSkipFieldIR]
      simp only [hsome]
      have hlen_d : (curBs.drop n.toNat).length = curBs.length - n.toNat := List.length_drop
      have hptr : dataPtr + BitVec.ofNat 64 (bs.length - curBs.length) + n =
          dataPtr + BitVec.ofNat 64 (bs.length - (curBs.drop n.toNat).length) := by
        rw [hlen_d]
        have hn : n = BitVec.ofNat 64 n.toNat := by apply BitVec.eq_of_toNat_eq; simp
        conv_lhs => rw [hn]
        have hcc := cursor_chain_ptr dataPtr hbs_lt hcur_le (show curBs.length - n.toNat ≤ curBs.length by omega)
        rw [show curBs.length - (curBs.length - n.toNat) = n.toNat by omega] at hcc; exact hcc
      have hrem : BitVec.ofNat 64 curBs.length - n = BitVec.ofNat 64 (curBs.drop n.toNat).length := by
        rw [hlen_d]; apply BitVec.eq_of_toNat_eq
        have hle_bv : n ≤ BitVec.ofNat 64 curBs.length := by
          rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hn_le
        rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hptr, hrem]
      have hadv := cursor_advance_bound hdata_bd (by rw [hlen_d]; omega : bs.length - (curBs.drop n.toNat).length ≤ bs.length)
      rw [show bs.length - (bs.length - (curBs.drop n.toNat).length) = (curBs.drop n.toNat).length by omega] at hadv
      sep_rw [cur_pack bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - (curBs.drop n.toNat).length)) (curBs.drop n.toNat) hbpp_bd hsl_bd hadv]
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left trivial Entails.rfl))
    have hB41 : ∀ (curBs : List (BitVec 8)), curBs.length ≤ bs.length →
        skipField (2 * bs.length + 2) (depth' + 1) tag.toNat wt bs = some curBs →
        IRReaches protoSkipFieldIR callees ab post 41 [.i64 bufPtrPtr]
          (ptsToUninit sp0 48 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
           ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) ∗
           ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length) ∗
           ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) tpost := by
      intro curBs hcur_le hsome; ir_enter; ir_steps
      exact IRReaches.conseq (by sep_perm) (hB59 curBs 0#64 hcur_le (by simp) (by simpa using hsome))
    have hB55 : ∀ (curBs : List (BitVec 8)) (n : BitVec 64), curBs.length ≤ bs.length →
        skipField (2 * bs.length + 2) (depth' + 1) tag.toNat wt bs = skipBytes n.toNat curBs →
        IRReaches protoSkipFieldIR callees ab post 55 [.i64 bufPtrPtr, .i64 n]
          (ptsToUninit sp0 48 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
           ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) ∗
           ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length) ∗
           ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) tpost := by
      intro curBs n hcur_le hskip; ir_enter; ir_steps; rw [fuse_sub_LS]; constructor <;> intro hle
      · have hn_le : n.toNat ≤ curBs.length := by
          have h := decide_eq_true_eq.mp hle
          rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; exact h
        have hsome : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat wt bs = some (curBs.drop n.toNat) := by
          rw [hskip]; unfold skipBytes; simp [Nat.not_lt.mpr hn_le]
        exact IRReaches.conseq (by sep_perm) (hB59 curBs n hcur_le hn_le hsome)
      · have hn_gt : curBs.length < n.toNat := by
          have h := decide_eq_false_iff_not.mp hle
          rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; omega
        have hnone : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat wt bs = none := by
          rw [hskip]; unfold skipBytes; simp [hn_gt]
        ir_enter
        rw [show (9223372036854775815#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 7 by decide]
        exact IRReaches.conseq (by sep_perm) (hB57 7 (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) (BitVec.ofNat 64 curBs.length) hnone (by decide))
    -- B0: depth != 0
    have hd_ne0 : (BitVec.ofNat 32 (depth' + 1) == 0#32) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepth_lt] at ht; simp at ht
    ir_enter; rw [hx3, hd_ne0]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    -- B1: wire-type dispatch
    ir_enter; rw [wt_and_ff w0Arg hx0_wt]
    -- Shared varint-decoder for top-level `.varint` and `.lengthDelimited`
    -- (identical B9/B35/B36/B37/B61 vs B13/B42/B43/B44/B63 except slice-block ID, branch polarity, and continuation)
    cases wt with
    | varint =>
      rw [show Arm64.ConditionHolds .GT (AtomSep.subPState (BitVec.ofNat 32 WireType.varint.toNat) 2#32) = false by decide]
      refine ⟨Bool.noConfusion, fun _ => ?_⟩
      ir_enter; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      ir_enter; ir_steps; constructor <;> intro hempty
      · have hnil := nil_of_len_beq0 hbs_lt hempty; subst hnil
        exact IRReaches.conseq (by sep_cancel) (hB34 dataPtr (BitVec.ofNat 64 [].length) (by unfold skipField; rfl))
      · cases bs with
        | nil => simp at hempty
        | cons b0 rest0 =>
          have hpeel := ptsTo_peel1 dataPtr dq b0 rest0 hdata_bd
          refine IRReaches.conseq (by rw [hpeel]; sep_perm) ?_
          ir_enter; ir_steps; constructor <;> intro hb7
          · have hB37 : (∃ hne : b0 :: rest0 ≠ [], 11 ≤ (b0 :: rest0).length ∨ ((b0 :: rest0).getLast hne).getLsbD 7 = false) →
                IRReaches protoSkipFieldIR callees ab post 37
                  [.i64 dataPtr, .i64 (BitVec.ofNat 64 (b0 :: rest0).length), .i64 slicePtr, .i64 bufPtrPtr]
                  (ptsToUninit sp0 48 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
                   ptsToU64 slicePtr .full dataPtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest0).length) ∗
                   ptsTo dataPtr dq (b0 :: rest0) ∗ m.Heap physAvail slotsAvail) tpost := by
              intro hcond; ir_enter
              refine VDec.IR.wpOps.conseq (by rw [uninit_split2 (a := sp0) (a' := sp0 + 24#64) (m := 24) (n := 24)]; sep_perm) ?_
              refine wpOps_call0 (spec := abiCallSpec 3 0 (decodeVarintSliceSpec m.Heap m.Block sp0 dataPtr dq (b0 :: rest0) physAvail slotsAvail m.mallocStackNeed))
                (R := ptsToUninit (sp0 + 24#64) 24 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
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
                ir_steps; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                ir_enter; ir_steps; rw [fuse_sub_CC, decide_eq_false hnot_lt]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                ir_enter; ir_steps; ir_enter; ir_steps
                ir_sep_rw [bupd_sp48_0 sp0 val (BitVec.ofNat 64 ((b0 :: rest0).length - bs'.length)) hsp0_48]; rw [hsub_len]
                exact IRReaches.conseq (by sep_perm) (hB41 bs' hle' (by unfold skipField skipScalar; simp [hdec]))
              | none =>
                dsimp only; ir_exists boxPtr; ir_exists pad8; ir_pure_left hpad8
                refine VDec.IR.wpOps.conseq (by rw [ptsToU64_1_split32 sp0 (by omega)]; sep_perm) ?_
                ir_steps; refine ⟨fun _ => ?_, Bool.noConfusion⟩
                exact IRReaches.conseq (by sep_perm) (hB45 dataPtr (BitVec.ofNat 64 (b0 :: rest0).length) boxPtr pad8 (by unfold skipField skipScalar; simp [hdec]) hpad8)
            ir_enter; rw [fuse_sub_HI]; constructor <;> intro hgt10
            · exact IRReaches.conseq (by sep_rw [Entails.of_eq hpeel.symm]; sep_perm) (hB37 ⟨by simp, Or.inl (gt10_to_ge11 hbs_lt hgt10)⟩)
            · have hneL : b0 :: rest0 ≠ [] := by simp
              obtain ⟨pLast, hpLast, hspl⟩ := ptsTo_split_last_at_m1 dataPtr dq (b0 :: rest0) hneL hbs_lt
              have hpLast' : pLast = dataPtr + BitVec.ofNat 64 (b0 :: rest0).length + 18446744073709551615#64 := by bv_omega
              rw [hpLast'] at hspl
              refine IRReaches.conseq (by sep_rw [Entails.of_eq hpeel.symm]; rw [hspl]; sep_perm) ?_
              ir_enter; ir_steps; constructor <;> intro hlast7
              · ir_enter
                refine wpOps_call2 (spec := abiCallSpec 1 2 (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) bufPtrPtr slicePtr dataPtr .full dq (b0 :: rest0)
                  (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail)
                  (fun kindBs boxPtr => ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
                    m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72))))
                  (R := ptsToUninit sp0 48) ⟨bufPtrPtr, slicePtr, dataPtr, b0 :: rest0, physAvail, slotsAvail, rfl⟩
                  (by ir_abi_simp; dsimp only [decodeVarintSlowCallSpec, SliceRefOwn]; sep_rw [Entails.of_eq hspl.symm]
                      exact Entails.trans (by sep_perm) (sepConj_mono_left _
                        (sepPure_intro ⟨rfl, hbs_lt, hdata_bd⟩ (sepConj_mono_right _
                          (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hp_le, hs_le⟩ Entails.rfl)))))))
                  fun rv0 rv1 => ?_
                ir_abi_simp; dsimp only [decodeVarintSlowCallSpec, DecodeVarintSlowPost, SliceRefOwn]
                cases hvs : varintSlow (b0 :: rest0) with
                | some p =>
                  obtain ⟨val, k⟩ := p; dsimp only; ir_pure_left ⟨hrv0, hrv1⟩; subst rv0 rv1; ir_pure_left _; ir_steps
                  have ⟨_, hk_le, hdec⟩ := (varintSlow_some_iff (b0 :: rest0) val k).mp hvs
                  let bs' := (b0 :: rest0).drop k
                  have hlen' : bs'.length = (b0 :: rest0).length - k := List.length_drop
                  have hk_eq : (b0 :: rest0).length - bs'.length = k := by omega
                  refine ⟨fun _ => ?_, Bool.noConfusion⟩; rw [← hlen', ← hk_eq]
                  exact IRReaches.conseq (by sep_perm) (hB41 bs' (by omega) (by unfold skipField skipScalar; simp [hdec, bs']))
                | none =>
                  dsimp only; ir_exists padBs; ir_pure_left ⟨hrv0, hpadBs⟩; subst rv0; ir_steps; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                  have hdec_none := decodeVarint_none_of_varintSlow_none hvs
                  ir_sep_rw [slice16_to_uninit slicePtr (dataPtr + BitVec.ofNat 64 (min 10 (b0 :: rest0).length)) (BitVec.ofNat 64 ((b0 :: rest0).length - min 10 (b0 :: rest0).length))]
                  ir_sep_apply (prostDecodeErr0Own_of_inner m.Block rv1 (leBytes64 invalidVarintKindWord ++ padBs) (prostKindNonOwning_of_word (k := 1) padBs hpadBs (by decide) rfl))
                  ir_enter; dsimp only [post, tpost, abiCallSpec, VDec.Lift.abiCallPost, prostSkipFieldSpec, VDec.IR.allocasUninit, protoSkipFieldIR]
                  simp only [show skipField (2 * (b0 :: rest0).length + 2) (depth' + 1) tag.toNat .varint (b0 :: rest0) = none by unfold skipField skipScalar; simp [hdec_none]]; sep_perm
              · exact IRReaches.conseq (by sep_rw [Entails.of_eq hspl.symm]; sep_perm) (hB37 ⟨hneL, Or.inr (by rw [← signExtend32_ze64_bit31]; exact hlast7)⟩)
          · have hdec1 := decodeVarint_1byte_ok rest0 (by rw [← signExtend32_ze64_bit31]; exact hb7)
            obtain ⟨hsub1, hk1⟩ := cursor_adv1 b0 rest0 hbs_lt; ir_enter; ir_enter; ir_steps
            refine IRReaches.conseq ?_ (hB41 rest0 (by simp) (by unfold skipField skipScalar; simp [hdec1]))
            sep_rw [Entails.of_eq hpeel.symm]; rw [hsub1, ← hk1]; sep_perm
    | sixtyFourBit =>
      rw [show Arm64.ConditionHolds .GT (AtomSep.subPState (BitVec.ofNat 32 WireType.sixtyFourBit.toNat) 2#32) = false by decide]
      refine ⟨Bool.noConfusion, fun _ => ?_⟩; ir_enter; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      ir_enter; rw [fuse_sub_NE]; refine ⟨Bool.noConfusion, fun _ => ?_⟩; ir_enter
      exact IRReaches.conseq (by rw [Nat.sub_self, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; sep_cancel)
        (hB55 bs 8#64 (Nat.le_refl _) (by unfold skipField; rfl))
    | lengthDelimited =>
      rw [show Arm64.ConditionHolds .GT (AtomSep.subPState (BitVec.ofNat 32 WireType.lengthDelimited.toNat) 2#32) = false by decide]
      refine ⟨Bool.noConfusion, fun _ => ?_⟩; ir_enter; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      ir_enter; rw [fuse_sub_NE]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      ir_enter; ir_steps; constructor <;> intro hempty
      · have hnil := nil_of_len_beq0 hbs_lt hempty; subst hnil
        exact IRReaches.conseq (by sep_cancel) (hB34 dataPtr (BitVec.ofNat 64 [].length) (by unfold skipField; rfl))
      · cases bs with
        | nil => simp at hempty
        | cons b0 rest0 =>
          have hpeel := ptsTo_peel1 dataPtr dq b0 rest0 hdata_bd
          refine IRReaches.conseq (by rw [hpeel]; sep_perm) ?_
          ir_enter; ir_steps; constructor <;> intro hb7
          · have hB44 : (∃ hne : b0 :: rest0 ≠ [], 11 ≤ (b0 :: rest0).length ∨ ((b0 :: rest0).getLast hne).getLsbD 7 = false) →
                IRReaches protoSkipFieldIR callees ab post 44
                  [.i64 dataPtr, .i64 (BitVec.ofNat 64 (b0 :: rest0).length), .i64 slicePtr, .i64 bufPtrPtr]
                  (ptsToUninit sp0 48 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
                   ptsToU64 slicePtr .full dataPtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest0).length) ∗
                   ptsTo dataPtr dq (b0 :: rest0) ∗ m.Heap physAvail slotsAvail) tpost := by
              intro hcond; ir_enter
              refine VDec.IR.wpOps.conseq (by rw [uninit_split2 (a := sp0) (a' := sp0 + 24#64) (m := 24) (n := 24)]; sep_perm) ?_
              refine wpOps_call0 (spec := abiCallSpec 3 0 (decodeVarintSliceSpec m.Heap m.Block sp0 dataPtr dq (b0 :: rest0) physAvail slotsAvail m.mallocStackNeed))
                (R := ptsToUninit (sp0 + 24#64) 24 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
                  ptsToU64 slicePtr .full dataPtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest0).length))
                ⟨sp0, dataPtr, b0 :: rest0, physAvail, slotsAvail, rfl⟩
                (by ir_abi_simp; dsimp only [decodeVarintSliceSpec]
                    exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepPure_intro ⟨rfl, rfl, rfl, hcond, hbs_lt, by omega, hdata_bd, hp_le, hs_le⟩ Entails.rfl))) ?_
              ir_abi_simp; dsimp only [decodeVarintSliceSpec]
              cases hdec : decodeVarint (b0 :: rest0) with
              | some p =>
                obtain ⟨lenV, bs'⟩ := p; dsimp only
                obtain ⟨hle', hnot_lt, hsub_len⟩ := decodeVarint_some_adv hdec hbs_lt
                refine VDec.IR.wpOps.conseq (by rw [ptsToU64_0_split32 sp0 (by omega)]; sep_perm) ?_
                ir_steps; refine ⟨fun _ => ?_, Bool.noConfusion⟩
                ir_enter; ir_steps; rw [fuse_sub_CC, decide_eq_false hnot_lt]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                ir_enter; ir_steps; ir_enter; ir_steps
                ir_sep_rw [bupd_sp48_0 sp0 lenV (BitVec.ofNat 64 ((b0 :: rest0).length - bs'.length)) hsp0_48]; rw [hsub_len]
                exact IRReaches.conseq (by sep_perm) (hB55 bs' lenV hle' (by unfold skipField skipScalar; simp [hdec]))
              | none =>
                dsimp only; ir_exists boxPtr; ir_exists pad8; ir_pure_left hpad8
                refine VDec.IR.wpOps.conseq (by rw [ptsToU64_1_split32 sp0 (by omega)]; sep_perm) ?_
                ir_steps; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                exact IRReaches.conseq (by sep_perm) (hB45 dataPtr (BitVec.ofNat 64 (b0 :: rest0).length) boxPtr pad8 (by unfold skipField skipScalar; simp [hdec]) hpad8)
            ir_enter; rw [fuse_sub_HI]; constructor <;> intro hgt10
            · exact IRReaches.conseq (by sep_rw [Entails.of_eq hpeel.symm]; sep_perm) (hB44 ⟨by simp, Or.inl (gt10_to_ge11 hbs_lt hgt10)⟩)
            · have hneL : b0 :: rest0 ≠ [] := by simp
              obtain ⟨pLast, hpLast, hspl⟩ := ptsTo_split_last_at_m1 dataPtr dq (b0 :: rest0) hneL hbs_lt
              have hpLast' : pLast = dataPtr + BitVec.ofNat 64 (b0 :: rest0).length + 18446744073709551615#64 := by bv_omega
              rw [hpLast'] at hspl
              refine IRReaches.conseq (by sep_rw [Entails.of_eq hpeel.symm]; rw [hspl]; sep_perm) ?_
              ir_enter; ir_steps; constructor <;> intro hlast7
              · ir_enter
                refine wpOps_call2 (spec := abiCallSpec 1 2 (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) bufPtrPtr slicePtr dataPtr .full dq (b0 :: rest0)
                  (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail)
                  (fun kindBs boxPtr => ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
                    m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72))))
                  (R := ptsToUninit sp0 48) ⟨bufPtrPtr, slicePtr, dataPtr, b0 :: rest0, physAvail, slotsAvail, rfl⟩
                  (by ir_abi_simp; dsimp only [decodeVarintSlowCallSpec, SliceRefOwn]; sep_rw [Entails.of_eq hspl.symm]
                      exact Entails.trans (by sep_perm) (sepConj_mono_left _
                        (sepPure_intro ⟨rfl, hbs_lt, hdata_bd⟩ (sepConj_mono_right _
                          (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hp_le, hs_le⟩ Entails.rfl)))))))
                  fun rv0 rv1 => ?_
                ir_abi_simp; dsimp only [decodeVarintSlowCallSpec, DecodeVarintSlowPost, SliceRefOwn]
                cases hvs : varintSlow (b0 :: rest0) with
                | some p =>
                  obtain ⟨lenV, k⟩ := p; dsimp only; ir_pure_left ⟨hrv0, hrv1⟩; subst rv0 rv1; ir_pure_left _; ir_steps
                  have ⟨_, hk_le, hdec⟩ := (varintSlow_some_iff (b0 :: rest0) lenV k).mp hvs
                  let bs' := (b0 :: rest0).drop k
                  have hlen' : bs'.length = (b0 :: rest0).length - k := List.length_drop
                  have hk_eq : (b0 :: rest0).length - bs'.length = k := by omega
                  refine ⟨Bool.noConfusion, fun _ => ?_⟩; ir_enter; rw [← hlen', ← hk_eq]
                  exact IRReaches.conseq (by sep_perm) (hB55 bs' lenV (by omega) (by unfold skipField skipScalar; simp [hdec, bs']))
                | none =>
                  dsimp only; ir_exists padBs; ir_pure_left ⟨hrv0, hpadBs⟩; subst rv0; ir_steps; refine ⟨fun _ => ?_, Bool.noConfusion⟩
                  have hdec_none := decodeVarint_none_of_varintSlow_none hvs
                  ir_sep_rw [slice16_to_uninit slicePtr (dataPtr + BitVec.ofNat 64 (min 10 (b0 :: rest0).length)) (BitVec.ofNat 64 ((b0 :: rest0).length - min 10 (b0 :: rest0).length))]
                  ir_sep_apply (prostDecodeErr0Own_of_inner m.Block rv1 (leBytes64 invalidVarintKindWord ++ padBs) (prostKindNonOwning_of_word (k := 1) padBs hpadBs (by decide) rfl))
                  exact IRReaches.conseq (by sep_perm) (hB46 rv1 (by unfold skipField skipScalar; simp [hdec_none]))
              · exact IRReaches.conseq (by sep_rw [Entails.of_eq hspl.symm]; sep_perm) (hB44 ⟨hneL, Or.inr (by rw [← signExtend32_ze64_bit31]; exact hlast7)⟩)
          · have hdec1 := decodeVarint_1byte_ok rest0 (by rw [← signExtend64_bit63]; exact hb7)
            obtain ⟨hsub1, hk1⟩ := cursor_adv1 b0 rest0 hbs_lt; ir_enter; ir_enter; ir_steps
            refine IRReaches.conseq ?_ (hB55 rest0 (b0.signExtend 64) (by simp) (by unfold skipField skipScalar; simp [hdec1]))
            sep_rw [Entails.of_eq hpeel.symm]; rw [hsub1, ← hk1]; sep_perm
    | startGroup =>
      rw [show Arm64.ConditionHolds .GT (AtomSep.subPState (BitVec.ofNat 32 WireType.startGroup.toNat) 2#32) = true by decide]
      refine ⟨fun _ => ?_, Bool.noConfusion⟩
      ir_enter; rw [fuse_sub_EQ]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      ir_enter; rw [fuse_sub_NE]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      -- B16 -> B17 (.startGroup loop)
      ir_enter
      have hsub_d : BitVec.ofNat 32 (depth' + 1) - 1#32 = BitVec.ofNat 32 depth' := by
        apply BitVec.eq_of_toNat_eq
        have hle1 : 1#32 ≤ BitVec.ofNat 32 (depth' + 1) := by
          rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepth_lt]; omega
        rw [BitVec.toNat_sub_of_le hle1]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepth_lt, Nat.mod_eq_of_lt hdepth'_lt]; omega
      rw [hx1_tag, hx3, hsub_d]
      have hB17 : ∀ (n : Nat) (curBs : List (BitVec 8)), curBs.length ≤ n → curBs.length ≤ bs.length →
          curBs = bs.drop (bs.length - curBs.length) →
          skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .startGroup bs =
            skipGroup (2 * curBs.length + 1) (depth' + 1) tag.toNat curBs →
          IRReaches protoSkipFieldIR callees ab post 17
            [.i64 bufPtrPtr, .i64 (tag.zeroExtend 64), .i64 ((BitVec.ofNat 32 depth').zeroExtend 64)]
            (ptsToUninit sp0 48 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
             ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - curBs.length)) ∗
             ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 curBs.length) ∗
             ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) tpost := by
        intro n
        induction n with
        | zero =>
          intro curBs hle0 hcur_le _ hinv
          have hnil : curBs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil; ir_enter; ir_steps; refine ⟨fun _ => ?_, Bool.noConfusion⟩
          exact IRReaches.conseq (by sep_cancel) (hB34 (dataPtr + BitVec.ofNat 64 (bs.length - [].length)) (BitVec.ofNat 64 [].length) (by rw [hinv]; exact skipGroup_of_decodeVarint_none rfl))
        | succ n' ih_loop =>
          intro curBs hle_n hcur_le hcur_drop hinv
          ir_enter; ir_steps; constructor <;> intro hempty
          · have hnil := nil_of_len_beq0 (by omega) hempty; subst hnil
            exact IRReaches.conseq (by sep_cancel) (hB34 (dataPtr + BitVec.ofNat 64 (bs.length - [].length)) (BitVec.ofNat 64 [].length) (by rw [hinv]; exact skipGroup_of_decodeVarint_none rfl))
          · cases curBs with
            | nil => simp at hempty
            | cons b0 rest0 =>
              let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length)
              have hcur_bd : curPtr.toNat + (b0 :: rest0).length ≤ 2 ^ 64 := by
                have hadv := cursor_advance_bound hdata_bd (by omega : bs.length - (b0 :: rest0).length ≤ bs.length)
                rwa [show bs.length - (bs.length - (b0 :: rest0).length) = (b0 :: rest0).length by omega] at hadv
              have hsplit_cur : ptsTo dataPtr dq bs = (ptsTo dataPtr dq (bs.take (bs.length - (b0 :: rest0).length)) ∗ ptsTo curPtr dq (b0 :: rest0)) :=
                ptsTo_split_at_drop (dq := dq) hdata_bd hcur_le hcur_drop
              -- B26: after decoding key varint from (b0 :: rest0) -> (key, rest)
              have hB26 : ∀ (key : BitVec 64) (rest : List (BitVec 8)),
                  decodeVarint (b0 :: rest0) = some (key, rest) →
                  rest.length < (b0 :: rest0).length → rest = bs.drop (bs.length - rest.length) →
                  IRReaches protoSkipFieldIR callees ab post 26
                    [.i64 key, .i64 (tag.zeroExtend 64), .i64 bufPtrPtr, .i64 ((BitVec.ofNat 32 depth').zeroExtend 64)]
                    (ptsToUninit sp0 48 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
                     ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) ∗
                     ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length) ∗
                     ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) tpost := by
                intro key rest hdec hrest_lt hrest_drop
                ir_enter; constructor <;> intro hhi
                · -- key >= 2^32 -> B47 -> B57
                  have hge32 : 2 ^ 32 ≤ key.toNat := by
                    by_contra hlt; exact (bne_iff_ne.mp hhi) (beq_iff_eq.mp (key_hi32_iff.mpr (by omega)))
                  have hnone : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .startGroup bs = none := by
                    rw [hinv]; exact skipGroup_of_key_ge32 hdec hge32
                  refine IRReaches.materialize_uninit_pre (sp0 + 16#64) 32
                    (by rw [uninit_split2 (a := sp0) (a' := sp0 + 8#64) (m := 8) (n := 40),
                            uninit_split2 (a := sp0 + 8#64) (a' := sp0 + 16#64) (m := 8) (n := 32)]; sep_perm) fun pad32 hpad32 => ?_
                  ir_enter; ir_steps; ir_enter; ir_steps
                  rw [show ((9#64 &&& 281474976710655#64 ||| 9223372036854775808#64) - 5#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 4 by decide]
                  refine IRReaches.conseq ?_ (hB58 (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 4) ++ (leBytes64 key ++ pad32))
                    (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) (BitVec.ofNat 64 rest.length) hnone
                    (by simp [hpad32]) (prostKindNonOwning_of_word (k := 4) (leBytes64 key ++ pad32) (by simp [hpad32]) (by decide) rfl))
                  sep_rw [Entails.of_eq (sp48_merge_16 sp0 (0x8000000000000000#64 + BitVec.ofNat 64 4) key pad32 hpad32)]; sep_perm
                · have hlt32 : key.toNat < 2 ^ 32 := key_hi32_iff.mp (by simpa [bne_eq_false_iff_eq, beq_iff_eq] using hhi)
                  ir_enter; rw [fuse_sub_CS]; constructor <;> intro hwt_ge
                  · -- wt >= 6 -> B48 -> B58
                    have hge6 : 6#64 ≤ (key &&& 7#64) := decide_eq_true_eq.mp hwt_ge
                    have hwt_none : WireType.ofNat? (key.toNat % 8) = none := by rw [← key_and7_toNat]; exact wireType_ofNat_of_ge6 hge6
                    have hnone : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .startGroup bs = none := by
                      rw [hinv]; exact skipGroup_of_wt_none hdec hlt32 hwt_none
                    refine IRReaches.materialize_uninit_pre (sp0 + 16#64) 32
                      (by rw [uninit_split2 (a := sp0) (a' := sp0 + 16#64) (m := 16) (n := 32)]; sep_perm) fun pad32 hpad32 => ?_
                    ir_enter; ir_steps
                    rw [show (9223372036854775811#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 3 by decide]
                    refine IRReaches.conseq ?_ (hB58 (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 3) ++ (leBytes64 (key &&& 7#64) ++ pad32))
                      (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) (BitVec.ofNat 64 rest.length) hnone
                      (by simp [hpad32]) (prostKindNonOwning_of_word (k := 3) (leBytes64 (key &&& 7#64) ++ pad32) (by simp [hpad32]) (by decide) rfl))
                    sep_rw [Entails.of_eq (sp48_merge_16 sp0 (0x8000000000000000#64 + BitVec.ofNat 64 3) (key &&& 7#64) pad32 hpad32)]; sep_perm
                  · have hlt6 : (key &&& 7#64) < 6#64 := by
                      have hnot := decide_eq_false_iff_not.mp hwt_ge
                      simp only [BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat] at hnot ⊢; omega
                    obtain ⟨wtI, hwtI_some0, hwtI_eq⟩ := wireType_ofNat_of_lt6 hlt6
                    have hwtI_some : WireType.ofNat? (key.toNat % 8) = some wtI := by rwa [← key_and7_toNat]
                    ir_enter; constructor <;> intro htag0
                    · -- tag = 0 -> B49 -> B57
                      have ht0 : key.toNat / 8 = 0 := by
                        have htn := congrArg BitVec.toNat (beq_iff_eq.mp htag0)
                        rw [lsr_w_3_toNat hlt32] at htn; exact htn
                      have hnone : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .startGroup bs = none := by
                        rw [hinv]; exact skipGroup_of_tag_zero hdec hlt32 hwtI_some ht0
                      ir_enter
                      rw [show ((9#64 &&& 281474976710655#64 ||| 9223372036854775808#64) - 4#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 5 by decide]
                      exact IRReaches.conseq (by sep_perm) (hB57 5 (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) (BitVec.ofNat 64 rest.length) hnone (by decide))
                    · let tagI : BitVec 32 := (key.truncate 32) >>> 3
                      have htagI_nat : tagI.toNat = key.toNat / 8 := lsr_w_3_toNat hlt32
                      have htagI_pos : 1 ≤ key.toNat / 8 := by
                        have hne : tagI ≠ 0#32 := beq_eq_false_iff_ne.mp htag0
                        by_contra hlt1; exact hne (BitVec.eq_of_toNat_eq (by rw [htagI_nat]; change _ = 0; omega))
                      have htz : ∀ v : BitVec 32, (v.zeroExtend 64).truncate 32 = v := fun v => by
                        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]
                      ir_enter; rw [fuse_sub_EQ]; constructor <;> intro hend
                      · have hwtI_end : wtI = .endGroup := by
                          have h4 := beq_iff_eq.mp hend; rw [hwtI_eq] at h4; cases wtI <;> simp [WireType.toNat] at h4 ⊢
                        subst hwtI_end
                        -- B50: tagI != tag?
                        ir_enter; rw [fuse_sub_NE]; constructor <;> intro htne
                        · have ht_ne : key.toNat / 8 ≠ tag.toNat := by
                            rw [← htagI_nat]; intro h; apply bne_iff_ne.mp htne
                            rw [htz tagI, htz tag]; exact BitVec.eq_of_toNat_eq h
                          have hnone : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .startGroup bs = none := by
                            rw [hinv, skipGroup_endGroup hdec hlt32 hwtI_some htagI_pos]; simp [ht_ne]
                          ir_enter
                          rw [show (9#64 &&& 281474976710655#64 ||| 9223372036854775808#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 9 by decide]
                          exact IRReaches.conseq (by sep_perm) (hB57 9 (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) (BitVec.ofNat 64 rest.length) hnone (by decide))
                        · have ht_eq : key.toNat / 8 = tag.toNat := by
                            rw [← htagI_nat]; have heq := bne_eq_false_iff_eq.mp htne
                            rw [htz tagI, htz tag] at heq; exact congrArg BitVec.toNat heq
                          have hsome : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .startGroup bs = some rest := by
                            rw [hinv, skipGroup_endGroup hdec hlt32 hwtI_some htagI_pos]; simp [ht_eq]
                          ir_enter; exact IRReaches.conseq (by sep_perm) (hB41 rest (by omega) hsome)
                      · have hwtI_ne : wtI ≠ .endGroup := by
                          intro h; subst h; rw [hwtI_eq] at hend; simp [WireType.toNat] at hend
                        -- B30: recursive self-call skip_field(wtI, tagI, bufPtrPtr, depth')
                        have hinner := skipGroup_nonEndGroup (depth' := depth') (tag := tag.toNat) hdec hlt32 hwtI_some hwtI_ne htagI_pos
                        have hsplit_r := ptsTo_split_at_drop (dq := dq) hdata_bd (by omega : rest.length ≤ bs.length) hrest_drop
                        have hr_bd : (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)).toNat + rest.length ≤ 2 ^ 64 := by
                          have hadv := cursor_advance_bound hdata_bd (by omega : bs.length - rest.length ≤ bs.length)
                          rwa [show bs.length - (bs.length - rest.length) = rest.length by omega] at hadv
                        ir_enter
                        refine wpOps_call1 (spec := abiCallSpec 4 1 (prostSkipFieldSpec m.Heap m.Block wtI tagI depth' bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq rest physAvail slotsAvail m.mallocStackNeed))
                          (R := ptsToUninit sp0 48 ∗ ptsTo dataPtr dq (bs.take (bs.length - rest.length)))
                          ⟨wtI, tagI, dataPtr + BitVec.ofNat 64 (bs.length - rest.length), rest, rfl⟩
                          (by ir_abi_simp; dsimp only [prostSkipFieldSpec]; rw [hsplit_r]
                              have hwt_t8 : (BitVec.zeroExtend 64 (BitVec.truncate 32 (key &&& 7#64))).truncate 8 = BitVec.ofNat 8 wtI.toNat := by
                                rw [hwtI_eq]; cases wtI <;> decide
                              sep_rw [cur_pack bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest hbpp_bd hsl_bd hr_bd]
                              exact Entails.trans (by sep_perm) (sepConj_mono_left _
                                (sepPure_intro ⟨hwt_t8, by rw [htz tagI], rfl, by rw [htz (BitVec.ofNat 32 depth'), htz (BitVec.ofNat 32 depth')], hdepth'_lt, by omega, hp_le, hs_le⟩ Entails.rfl)))
                          fun rv => ?_
                        ir_abi_simp; dsimp only [prostSkipFieldSpec]
                        cases hsf : skipField (2 * rest.length + 2) depth' tagI.toNat wtI rest with
                        | some nextBs =>
                          dsimp only; ir_pure_left hrv0; subst rv; ir_steps
                          obtain ⟨hnext_le, hnext_drop⟩ := skipField_some_suffix hsf
                          have hnext_d := drop_chain (by omega : rest.length ≤ bs.length) hrest_drop hnext_le hnext_drop
                          have hinv' : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .startGroup bs =
                              skipGroup (2 * nextBs.length + 1) (depth' + 1) tag.toNat nextBs := by
                            rw [hinv, hinner, ← htagI_nat, hsf]
                          refine ⟨fun _ => ?_, Bool.noConfusion⟩
                          dsimp only [ProstBufCursorOwn]; ir_pure_left _
                          refine IRReaches.conseq ?_ (ih_loop nextBs (by omega) hnext_d.1 hnext_d.2 hinv')
                          sep_rw [Entails.of_eq hsplit_r.symm]; rw [cursor_chain_ptr dataPtr hbs_lt (by omega) hnext_le]; sep_perm
                        | none =>
                          dsimp only
                          have hnone : skipField (2 * bs.length + 2) (depth' + 1) tag.toNat .startGroup bs = none := by
                            rw [hinv, hinner, ← htagI_nat, hsf]
                          have hnz := prostDecodeErr0Own_peek_nz m.Block rv
                          ir_sep_apply hnz; ir_pure_left hrv_ne; ir_steps
                          have hrv_ne0 : rv ≠ 0#64 := hrv_ne
                          rw [beq_eq_false_iff_ne.mpr hrv_ne0]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                          ir_enter; exact IRReaches.conseq (by sep_rw [Entails.of_eq hsplit_r.symm]; sep_perm) (hB46 rv hnone)
              -- B18: peel b0 from curBs
              have hpeel := ptsTo_peel1 curPtr dq b0 rest0 hcur_bd
              refine IRReaches.conseq (by rw [hsplit_cur, hpeel]; sep_perm) ?_
              ir_enter; ir_steps; constructor <;> intro hb7
              · -- B20 -> B22 (slice) or B21 -> B32 (slow)
                have hB22 : (∃ hne : b0 :: rest0 ≠ [], 11 ≤ (b0 :: rest0).length ∨ ((b0 :: rest0).getLast hne).getLsbD 7 = false) →
                    IRReaches protoSkipFieldIR callees ab post 22
                      [.i64 curPtr, .i64 (BitVec.ofNat 64 (b0 :: rest0).length), .i64 slicePtr,
                       .i64 (tag.zeroExtend 64), .i64 bufPtrPtr, .i64 ((BitVec.ofNat 32 depth').zeroExtend 64)]
                      (ptsToUninit sp0 48 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
                       ptsToU64 slicePtr .full curPtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest0).length) ∗
                       ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) tpost := by
                  intro hcond; ir_enter
                  refine VDec.IR.wpOps.conseq (by rw [uninit_split2 (a := sp0) (a' := sp0 + 24#64) (m := 24) (n := 24), hsplit_cur]; sep_perm) ?_
                  refine wpOps_call0 (spec := abiCallSpec 3 0 (decodeVarintSliceSpec m.Heap m.Block sp0 curPtr dq (b0 :: rest0) physAvail slotsAvail m.mallocStackNeed))
                    (R := ptsToUninit (sp0 + 24#64) 24 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
                      ptsToU64 slicePtr .full curPtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest0).length) ∗
                      ptsTo dataPtr dq (bs.take (bs.length - (b0 :: rest0).length)))
                    ⟨sp0, curPtr, b0 :: rest0, physAvail, slotsAvail, rfl⟩
                    (by ir_abi_simp; dsimp only [decodeVarintSliceSpec]
                        exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepPure_intro ⟨rfl, rfl, rfl, hcond, by omega, by omega, hcur_bd, hp_le, hs_le⟩ Entails.rfl))) ?_
                  ir_abi_simp; dsimp only [decodeVarintSliceSpec]
                  cases hdec : decodeVarint (b0 :: rest0) with
                  | some p =>
                    obtain ⟨key, rest⟩ := p; dsimp only
                    obtain ⟨hle', hnot_lt, hsub_len⟩ := decodeVarint_some_adv hdec (by omega)
                    obtain ⟨k, hk1, hk_le, hdrop_r⟩ := LibsignalBinary.Proofs.Protocol.CodecsProst2.decodeVarintAux_suffix (b0 :: rest0) 0 0 key rest hdec
                    have hrest_lt : rest.length < (b0 :: rest0).length := by rw [hdrop_r, List.length_drop]; omega
                    have hrest_d := drop_chain hcur_le hcur_drop (by omega) (suffix_of_drop_k hk_le hdrop_r).2
                    refine VDec.IR.wpOps.conseq (by rw [ptsToU64_0_split32 sp0 (by omega)]; sep_perm) ?_
                    ir_steps; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                    ir_enter; ir_steps; rw [fuse_sub_CC, decide_eq_false hnot_lt]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
                    ir_enter; ir_steps; ir_enter; ir_steps
                    ir_sep_rw [bupd_sp48_0 sp0 key (BitVec.ofNat 64 ((b0 :: rest0).length - rest.length)) hsp0_48]; rw [hsub_len]
                    refine IRReaches.conseq ?_ (hB26 key rest hdec hrest_lt hrest_d.2)
                    sep_rw [Entails.of_eq hsplit_cur.symm]
                    rw [show curPtr + BitVec.ofNat 64 ((b0 :: rest0).length - rest.length) = dataPtr + BitVec.ofNat 64 (bs.length - rest.length) from cursor_chain_ptr dataPtr hbs_lt hcur_le hle']
                    sep_perm
                  | none =>
                    dsimp only; ir_exists boxPtr; ir_exists pad8; ir_pure_left hpad8
                    refine VDec.IR.wpOps.conseq (by rw [ptsToU64_1_split32 sp0 (by omega)]; sep_perm) ?_
                    ir_steps; refine ⟨fun _ => ?_, Bool.noConfusion⟩
                    exact IRReaches.conseq (by sep_rw [Entails.of_eq hsplit_cur.symm]; sep_perm) (hB45 curPtr (BitVec.ofNat 64 (b0 :: rest0).length) boxPtr pad8 (by rw [hinv]; exact skipGroup_of_decodeVarint_none hdec) hpad8)
                ir_enter; rw [fuse_sub_HI]; constructor <;> intro hgt10
                · exact IRReaches.conseq (by sep_rw [Entails.of_eq hpeel.symm]; sep_rw [Entails.of_eq hsplit_cur.symm]; sep_perm) (hB22 ⟨by simp, Or.inl (gt10_to_ge11 (by omega) hgt10)⟩)
                · have hneL : b0 :: rest0 ≠ [] := by simp
                  obtain ⟨pLast, hpLast, hspl⟩ := ptsTo_split_last_at_m1 curPtr dq (b0 :: rest0) hneL (by omega)
                  have hpLast' : pLast = curPtr + BitVec.ofNat 64 (b0 :: rest0).length + 18446744073709551615#64 := by bv_omega
                  rw [hpLast'] at hspl
                  refine IRReaches.conseq (by sep_rw [Entails.of_eq hpeel.symm]; rw [hspl]; sep_perm) ?_
                  ir_enter; ir_steps; constructor <;> intro hlast7
                  · -- B32: decode_varint_slow
                    ir_enter
                    refine wpOps_call2 (spec := abiCallSpec 1 2 (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) bufPtrPtr slicePtr curPtr .full dq (b0 :: rest0)
                      (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail)
                      (fun kindBs boxPtr => ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
                        m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72))))
                      (R := ptsToUninit sp0 48 ∗ ptsTo dataPtr dq (bs.take (bs.length - (b0 :: rest0).length)))
                      ⟨bufPtrPtr, slicePtr, curPtr, b0 :: rest0, physAvail, slotsAvail, rfl⟩
                      (by ir_abi_simp; dsimp only [decodeVarintSlowCallSpec, SliceRefOwn]; sep_rw [Entails.of_eq hspl.symm]
                          exact Entails.trans (by sep_perm) (sepConj_mono_left _
                            (sepPure_intro ⟨rfl, by omega, hcur_bd⟩ (sepConj_mono_right _
                              (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hp_le, hs_le⟩ Entails.rfl)))))))
                      fun rv0 rv1 => ?_
                    ir_abi_simp; dsimp only [decodeVarintSlowCallSpec, DecodeVarintSlowPost, SliceRefOwn]
                    cases hvs : varintSlow (b0 :: rest0) with
                    | some p =>
                      obtain ⟨key, k⟩ := p; dsimp only; ir_pure_left ⟨hrv0, hrv1⟩; subst rv0 rv1
                      ir_pure_left _; ir_steps
                      have ⟨hk1, hk_le, hdec⟩ := (varintSlow_some_iff (b0 :: rest0) key k).mp hvs
                      let rest := (b0 :: rest0).drop k
                      have hlen' : rest.length = (b0 :: rest0).length - k := List.length_drop
                      have hrest_d := drop_chain hcur_le hcur_drop (by rw [hlen']; omega) (suffix_of_drop_k hk_le rfl).2
                      refine ⟨fun _ => ?_, Bool.noConfusion⟩
                      refine IRReaches.conseq ?_ (hB26 key rest (by simpa [rest] using hdec) (by omega) hrest_d.2)
                      sep_rw [Entails.of_eq hsplit_cur.symm]
                      rw [← hlen',
                        show curPtr + BitVec.ofNat 64 k = dataPtr + BitVec.ofNat 64 (bs.length - rest.length) by
                          rw [show k = (b0 :: rest0).length - rest.length by omega]
                          exact cursor_chain_ptr dataPtr hbs_lt hcur_le (by omega)]
                      sep_perm
                    | none =>
                      dsimp only; ir_exists padBs; ir_pure_left ⟨hrv0, hpadBs⟩; subst rv0; ir_steps
                      refine ⟨Bool.noConfusion, fun _ => ?_⟩
                      have hdec_none := decodeVarint_none_of_varintSlow_none hvs
                      ir_enter
                      ir_sep_rw [slice16_to_uninit slicePtr
                        (curPtr + BitVec.ofNat 64 (min 10 (b0 :: rest0).length))
                        (BitVec.ofNat 64 ((b0 :: rest0).length - min 10 (b0 :: rest0).length))]
                      ir_sep_apply (prostDecodeErr0Own_of_inner m.Block rv1 (leBytes64 invalidVarintKindWord ++ padBs)
                        (prostKindNonOwning_of_word (k := 1) padBs hpadBs (by decide) rfl))
                      exact IRReaches.conseq (by sep_rw [Entails.of_eq hsplit_cur.symm]; sep_perm) (hB46 rv1 (by rw [hinv]; exact skipGroup_of_decodeVarint_none hdec_none))
                  · exact IRReaches.conseq (by sep_rw [Entails.of_eq hspl.symm]; sep_rw [Entails.of_eq hsplit_cur.symm]; sep_perm)
                      (hB22 ⟨hneL, Or.inr (by rw [← signExtend32_ze64_bit31]; exact hlast7)⟩)
              · -- 1-byte fast path: B19 -> B25 -> B26
                have hdec1 := decodeVarint_1byte_ok rest0 (by rw [← signExtend64_bit63]; exact hb7)
                obtain ⟨hsub1, hk1⟩ := cursor_adv1 b0 rest0 (by omega)
                have hrest_d := drop_chain hcur_le hcur_drop (by simp) (by rw [hk1]; rfl : rest0 = (b0 :: rest0).drop ((b0 :: rest0).length - rest0.length))
                ir_enter; ir_enter; ir_steps
                refine IRReaches.conseq ?_ (hB26 (b0.signExtend 64) rest0 hdec1 (by simp) hrest_d.2)
                sep_rw [Entails.of_eq hpeel.symm]; sep_rw [Entails.of_eq hsplit_cur.symm]
                rw [hsub1, show curPtr + 1#64 = dataPtr + BitVec.ofNat 64 (bs.length - rest0.length) by
                  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 ((b0 :: rest0).length - rest0.length) by rw [hk1]]
                  exact cursor_chain_ptr dataPtr hbs_lt hcur_le (by simp)]
                sep_perm
      exact IRReaches.conseq (by rw [Nat.sub_self, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; sep_cancel)
        (hB17 bs.length bs (Nat.le_refl _) (Nat.le_refl _) (by rw [Nat.sub_self]; rfl) (by unfold skipField; rfl))
    | endGroup =>
      rw [show Arm64.ConditionHolds .GT (AtomSep.subPState (BitVec.ofNat 32 WireType.endGroup.toNat) 2#32) = true by decide]
      refine ⟨fun _ => ?_, Bool.noConfusion⟩
      ir_enter; rw [fuse_sub_EQ]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      ir_enter; rw [fuse_sub_NE]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      ir_enter
      rw [show (9#64 &&& 281474976710655#64 ||| 9223372036854775808#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 9 by decide]
      exact IRReaches.conseq (by sep_cancel) (hB57 9 dataPtr (BitVec.ofNat 64 bs.length) (by unfold skipField; rfl) (by decide))
    | thirtyTwoBit =>
      rw [show Arm64.ConditionHolds .GT (AtomSep.subPState (BitVec.ofNat 32 WireType.thirtyTwoBit.toNat) 2#32) = true by decide]
      refine ⟨fun _ => ?_, Bool.noConfusion⟩
      ir_enter; rw [fuse_sub_EQ]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      ir_enter
      refine IRReaches.conseq (by rw [Nat.sub_self, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; sep_cancel)
        (hB55 bs 4#64 (Nat.le_refl _) (by unfold skipField; rfl))

end LibsignalBinary.Proofs.Protocol.CodecsProst8
