/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `unchunked::EkSentCt1Received` Base & Tag 1–2 Helpers (`ProtoMergeUnchunkedABase`)

Shared `Option<Authenticator>` niche-splitting and sub-message budget lemmas, unified error-epilogue
helpers (`0x78`, `0x6c`, `0x290`), and field-tag `1` (`epoch`) and `2` (`auth`) merge proofs for
`prost::encoding::message::merge<pqrpb::v1_state::unchunked::EkSentCt1Received>` over both
`.linear` (`MallocngIface`) and `.canon` (`DeserHeap0`) in `LibsignalBinary`
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunkedABase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails bupd_mono emp ptsTo ptsToU64 ptsToUninit
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left sepConj_assoc sepConj_comm
  ptsTo_append length_leBytes64 writeSlice_zero_exact
  MachineRegs CalleeSavedPreserved regsOwn StackBelow Reaches)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT
  decodeVarint decodeKey mergeUint64 mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  decodeVarint_length_lt mergeLoopBin
  protoPrefixStep_unchunked_ekSentCt1Received_mergeField)
open LibsignalBinary.Generated.Spqr (cst8_off48Atom)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn
  UnchunkedEkSentCt1ReceivedPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeAuthenticatorAtom
  mergeUnchunkedEkSentCt1ReceivedAtom prostErrStepPhys prostErrStepSlots
  ProstSubCursorOwn mergeMessage_suffix prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers veneerAt_of_all
  LoopBudget mergeLoopBin_limit_le_of_some loopBudget_step_err)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX23 SavedFrame112
  regs_with_x0 regs_with_x0_x1 err_ptr_ne_zero reaches_forget_sub_cursor
  join_pts_8_1_1 nonown_init_append spFrame_align16
  protoAuthenticatorOwn_default_of_stps cap_add_one_ne_zero)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeUint64_ne mergeUint64_err mergeUint64_ok
  mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs
  merge_authenticator_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU loopBudgetU_has_step_lin loopU_step_not_canon
  loopU_err_of_field loopU_ok_of_field
  MaybeZeroCapByteVecOwn maybeZeroCapByteVec_to_spqrByteVecOwn
  AuthFlexOwn UcEkSentCt1RecvFlexOwn ucEkSentCt1RecvFlexOwn_to_own
  prostMessageMergeUnifiedSpec SpqrProtoCodecDepsU
  err_from_uninit_u_ok err_push_wrap_u_ok sub_decode_varint_u_ok sub_message_merge_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (stackNeedU_varint_le stackNeedU_sub_le
  loopBudgetU_varint_le authStepCanon ucEkSentCt1RecvStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (sub_msg_need_le_u sub_msg_ok_loopU
  niche48_after_stps_flex)

/-- Splits a 48-byte `Option<Authenticator>` `None` slot (`vecNoneNicheWord` + 40-byte tail)
into three 16-byte `ptsTo` chunks ready for `stp` overwriting. -/
theorem niche48_split (ptr : BitVec 64) (tail : List (BitVec 8)) (htail : tail.length = 40) :
    let all := leBytes64 vecNoneNicheWord ++ tail
    (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) =
      (ptsTo ptr .full (all.take 16) ∗
       ptsTo (ptr + 16#64) .full ((all.drop 16).take 16) ∗
       ptsTo (ptr + 32#64) .full (all.drop 32)) := by
  intro all
  have hall_len : all.length = 48 := by dsimp [all]; rw [List.length_append, length_leBytes64, htail]
  have hjoin := (ptsTo_append (addr := ptr) (dq := .full)
    (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail) (by rw [length_leBytes64, htail]; decide)).symm
  rw [length_leBytes64] at hjoin
  have hall_eq : all = all.take 16 ++ ((all.drop 16).take 16 ++ all.drop 32) := by
    have h16 := (List.take_append_drop 16 all).symm
    have h32 := (List.take_append_drop 16 (all.drop 16)).symm
    rw [List.drop_drop] at h32; exact h16.trans (congrArg (all.take 16 ++ ·) h32)
  have hl0 : (all.take 16).length = 16 := by simp [hall_len]
  have hl1 : ((all.drop 16).take 16).length = 16 := by simp [hall_len]
  have hl2 : (all.drop 32).length = 16 := by simp [hall_len]
  have hs1 := ptsTo_append (addr := ptr) (dq := .full)
    (bs1 := all.take 16) (bs2 := (all.drop 16).take 16 ++ all.drop 32) (by rw [List.length_append, hl0, hl1, hl2]; decide)
  rw [hl0] at hs1
  have hs2 := ptsTo_append (addr := ptr + 16#64) (dq := .full)
    (bs1 := (all.drop 16).take 16) (bs2 := all.drop 32) (by rw [hl1, hl2]; decide)
  have h32 : (ptr + 16#64) + BitVec.ofNat 64 ((all.drop 16).take 16).length = ptr + 32#64 := by rw [hl1, BitVec.add_assoc]; rfl
  rw [h32] at hs2
  exact hjoin.trans ((congrArg (ptsTo ptr .full) hall_eq).trans (hs1.trans (by rw [hs2, ← sepConj_assoc])))

theorem niche48_after_stps (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (tail : List (BitVec 8)) (hb : ptr.toNat + 48 ≤ 2 ^ 64) (htail : tail.length = 40) :
    let all := leBytes64 vecNoneNicheWord ++ tail
    (ptsTo ptr .full (Carbon.Pure.writeSlice (all.take 16) 0 (leBytes64 0#64 ++ leBytes64 1#64)) ∗
     ptsTo (ptr + 16#64) .full (Carbon.Pure.writeSlice ((all.drop 16).take 16) 0 (leBytes64 0#64 ++ leBytes64 0#64)) ∗
     ptsTo (ptr + 32#64) .full (Carbon.Pure.writeSlice (all.drop 32) 0 (leBytes64 1#64 ++ leBytes64 0#64))) ⊢
      ProtoAuthenticatorOwn block ptr .full default := by
  intro all
  have hall_len : all.length = 48 := by dsimp [all]; rw [List.length_append, length_leBytes64, htail]
  rw [writeSlice_zero_exact (by simp [hall_len]),
      writeSlice_zero_exact (by simp [hall_len]),
      writeSlice_zero_exact (by simp [hall_len])]
  exact protoAuthenticatorOwn_default_of_stps block ptr hb

@[expose] def ProtoAuthCapRest (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (a : ProtoAuthenticator) (cap : Nat) (bufPtr : BitVec 64) : SepProp :=
  ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ ptr.toNat + 24 ≤ 2 ^ 64 ∧ a.rootKey.length ≤ cap ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  ptsToU64 (ptr + 8#64) .full bufPtr ∗
  ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
  (if cap = 0 then emp else ptsTo bufPtr .full a.rootKey ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 a.rootKey.length) (cap - a.rootKey.length) ∗ block bufPtr cap) ∗
  SpqrByteVecOwn block (ptr + 24#64) .full a.macKey

theorem protoAuthOwn_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (a : ProtoAuthenticator) :
    ProtoAuthenticatorOwn block ptr .full a ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ProtoAuthCapRest block ptr a cap bufPtr := by
  unfold ProtoAuthenticatorOwn ProtoAuthCapRest
  refine pure_sepConj_elim_left fun hb48 => ?_
  conv => lhs; lhs; unfold SpqrByteVecOwn
  rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun hprops => ?_
  rcases hprops with ⟨hb24, hlen, hcap, hne, hbuf⟩
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [↓reduceIte]
  refine pure_sepConj_intro_left hcap ?_
  have hp : ptr.toNat + 48 ≤ 2 ^ 64 ∧ ptr.toNat + 24 ≤ 2 ^ 64 ∧ a.rootKey.length ≤ cap ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 := ⟨hb48, hb24, hlen, hne, hbuf⟩
  sep_frame

theorem protoAuthOwn_close (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (a : ProtoAuthenticator)
    (cap : Nat) (bufPtr : BitVec 64) (hcap : cap < 2 ^ 63) :
    (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ProtoAuthCapRest block ptr a cap bufPtr) ⊢
      ProtoAuthenticatorOwn block ptr .full a := by
  rw [sepConj_comm]
  unfold ProtoAuthCapRest ProtoAuthenticatorOwn
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun hprops => ?_
  rcases hprops with ⟨hb48, hb24, hlen, hne, hbuf⟩
  refine pure_sepConj_intro_left hb48 ?_
  have hvec :
      (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
       ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
       (if cap = 0 then emp else ptsTo bufPtr .full a.rootKey ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 a.rootKey.length) (cap - a.rootKey.length) ∗ block bufPtr cap)) ⊢
        SpqrByteVecOwn block ptr .full a.rootKey := by
    unfold SpqrByteVecOwn
    refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    simp only [↓reduceIte]
    exact pure_sepConj_intro_left ⟨hb24, hlen, hcap, hne, hbuf⟩ (by sep_perm)
  sep_rw [hvec]; sep_perm

/-- Linear sub-message `mergePhysNeed` bound from parent `LoopBudget` (`k_sub = 1 ≤ k = 2`). -/
theorem sub_auth_need_le {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {C E pa curPhys limit depth depth' : Nat}
    {m0 curM : M} {authInit : ProtoAuthenticator} {bs0 cur rest : List (BitVec 8)}
    {tag : BitVec 32} {wt_f : WireType}
    (hgt : limit < cur.length) (hlt_dv : rest.length < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (herr_imp : ∀ e, mergeMessage ProtoAuthenticator.mergeField wt_f authInit rest depth' = .error e →
      mf curM tag wt_f rest depth' = .error e)
    (hok_imp : ∀ a' rest', mergeMessage ProtoAuthenticator.mergeField wt_f authInit rest depth' = .ok (a', rest') →
      ∃ nextM, mf curM tag wt_f rest depth' = .ok (nextM, rest'))
    (hb : LoopBudget mf C E 2 pa m0 bs0 depth curM cur limit depth' curPhys) :
    mergePhysNeed ProtoAuthenticator.mergeField C E 1 wt_f authInit rest depth' ≤ curPhys := by
  unfold mergePhysNeed
  rcases hsub : mergeMessage ProtoAuthenticator.mergeField wt_f authInit rest depth' with esub | ⟨a', rest'⟩
  · dsimp only; have hstep := loopBudget_step_err hgt hdk (herr_imp esub hsub) hb; omega
  · dsimp only
    obtain ⟨nextM, hmf_ok⟩ := hok_imp a' rest' hsub
    obtain ⟨_, _⟩ := mergeMessage_suffix hsub
    unfold LoopBudget at hb
    have hle_not : ¬ (cur.length ≤ limit) := by omega
    obtain ⟨fuel', hfuel_eq⟩ : ∃ fuel', cur.length - limit = fuel' + 1 := ⟨cur.length - limit - 1, by omega⟩
    have hbin : mergeLoopBin mf (cur.length - limit) curM cur limit depth' =
        mergeLoopBin mf fuel' nextM rest' limit depth' := by
      rw [hfuel_eq]
      conv => lhs; unfold mergeLoopBin
      simp only [hle_not, ↓reduceIte, hdk, Except.toOption, hmf_ok]
    rw [hbin] at hb
    rcases hrem : mergeLoopBin mf fuel' nextM rest' limit depth' with _ | mFinal
    · rw [hrem] at hb; dsimp only at hb
      have := Nat.mul_le_mul_left C (show rest.length - rest'.length ≤ cur.length by omega); omega
    · rw [hrem] at hb; dsimp only at hb
      have hlim_le := mergeLoopBin_limit_le_of_some hrem
      have := Nat.mul_le_mul_left C (show rest.length - rest'.length ≤ cur.length - limit by omega); omega

/-- Call-site offsets inside `mergeUnchunkedEkSentCt1ReceivedAtom`. -/
@[expose] def unchunkedEkSentCt1ReceivedCallOffs : List Nat :=
  [0x30, 0x70, 0xa8, 0x104, 0x12c, 0x144, 0x15c, 0x17c, 0x220, 0x290]

abbrev ucAMf := V1State.Unchunked.EkSentCt1Received.mergeField

section EkSentCt1ReceivedBase

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (fr0 : Bool × Bool) (msg : V1State.Unchunked.EkSentCt1Received) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat)

abbrev ucAPost (wt : WireType) (rb0 : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb0.sp (deps.stackNeedU 1 5472) ∗
    (prostMessageMergeUnifiedSpec (fun b p _ u => UcEkSentCt1RecvFlexOwn fr0 b p u)
      UnchunkedEkSentCt1ReceivedPBOwn ucAMf
      heap block wt 98 2 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      (msgPhysNeedU mode ucAMf ucEkSentCt1RecvStepCanon deps.stepPhys deps.errPhys 2 wt fr0 msg bs 98)
      (msgSlotsNeedU mode ucAMf ucEkSentCt1RecvStepCanon deps.stepSlots deps.errSlots 2 wt fr0 msg bs 98)
      (deps.stackNeedU 1 5472)).post rb0 rb'

abbrev UcAStep (off : BitVec 64) (rb0 rb : MachineRegs)
    (curF : Bool × Bool) (curM : V1State.Unchunked.EkSentCt1Received)
    (cur : List (BitVec 8)) (pa sa : Nat) : Prop :=
  Reaches onExit (pl.atomAddr mergeUnchunkedEkSentCt1ReceivedAtom.id + off)
    (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 112#64) (deps.stackNeedU 1 5472 - 112) ∗
      ptsToUninit (rb0.sp - 112#64) 48 ∗ SavedFrame112 (rb0.sp - 112#64) rb0 ∗
      UcEkSentCt1RecvFlexOwn curF block msgPtr curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
    (ucAPost deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail .lengthDelimited rb0)

abbrev UcAIH (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs) (fuel : Nat) : Prop :=
  ∀ (curF : Bool × Bool) (curM : V1State.Unchunked.EkSentCt1Received)
    (cur : List (BitVec 8)) (curPhys curSlots : Nat) (rb : MachineRegs),
    cur.length - (rest0.length - len.toNat) ≤ fuel → cur.length ≤ rest0.length →
    rb.sp = rb0.sp - 112#64 → rb.x19 = bufPtrPtr → rb.x20 = msgPtr → rb.x21 = slicePtr →
    rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat) → rb.x23 = 1#64 → CsAboveX23 rb0 rb →
    mergeLoopBin ucAMf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin ucAMf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97 →
    LoopBudgetU mode ucAMf ucEkSentCt1RecvStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
      2 physAvail slotsAvail fr0 msg bs 98 curF curM cur (rest0.length - len.toNat) 97 curPhys curSlots →
    UcAStep deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail 0x98#64 rb0 rb curF curM cur curPhys curSlots

structure UcALoopEnv (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs) : Prop where
  hcode : ctx ⊢ CodeAtomLoaded mergeUnchunkedEkSentCt1ReceivedAtom pl
  hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl
  h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl
  hven : AtomNoVeneers pl mergeUnchunkedEkSentCt1ReceivedAtom.id unchunkedEkSentCt1ReceivedCallOffs
  hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs
  hsp0 : rb0.sp.toNat % 16 = 0
  hsp_bound : 112 ≤ rb0.sp.toNat
  hbs_max : bs.length ≤ deps.maxWireLen
  hdv0 : decodeVarint bs = .ok (len, rest0)
  hr0_le : rest0.length ≤ bs.length
  hlen_le : len.toNat ≤ rest0.length

structure UcAFieldEnv (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs) (fuel : Nat)
    (curF : Bool × Bool) (curM : V1State.Unchunked.EkSentCt1Received) (cur rest : List (BitVec 8))
    (keyVal : BitVec 64) (curPhys curSlots : Nat) (rb : MachineRegs) : Prop where
  hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1
  hcur_le : cur.length ≤ rest0.length
  hgt : rest0.length - len.toNat < cur.length
  hlt_dv : rest.length < cur.length
  hrb_sp : rb.sp = rb0.sp - 112#64
  hx0 : rb.x0 = keyVal &&& 7#64
  hx19 : rb.x19 = bufPtrPtr
  hx20 : rb.x20 = msgPtr
  hx21 : rb.x21 = slicePtr
  hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat)
  hx23 : rb.x23 = 1#64
  hcs_dv : CsAboveX23 rb0 rb
  hloop_eq : mergeLoopBin ucAMf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
    mergeLoopBin ucAMf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97
  hb : LoopBudgetU mode ucAMf ucEkSentCt1RecvStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
    2 physAvail slotsAvail fr0 msg bs 98 curF curM cur (rest0.length - len.toNat) 97 curPhys curSlots

theorem ucA_err78 (hlin : mode = .linear) (wt : WireType)
    (mErr : V1State.Unchunked.EkSentCt1Received) (pa' sa' : Nat)
    (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeUnchunkedEkSentCt1ReceivedAtom pl)
    (hmm : mergeMessage ucAMf wt msg bs 98 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 112#64) (hcs0 : CsAboveX23 rb0 rb)
    (hpa' : physAvail - msgPhysNeedU mode ucAMf ucEkSentCt1RecvStepCanon deps.stepPhys deps.errPhys 2 wt fr0 msg bs 98 ≤ pa')
    (hsa' : slotsAvail - msgSlotsNeedU mode ucAMf ucEkSentCt1RecvStepCanon deps.stepSlots deps.errSlots 2 wt fr0 msg bs 98 ≤ sa') :
    Reaches onExit (pl.atomAddr mergeUnchunkedEkSentCt1ReceivedAtom.id + 0x78#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 112#64) (deps.stackNeedU 1 5472 - 112) ∗
        ptsToUninit (rb0.sp - 112#64) 48 ∗ SavedFrame112 (rb0.sp - 112#64) rb0 ∗
        UnchunkedEkSentCt1ReceivedPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x1 2 ∗ heap pa' sa')
      (ucAPost deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have ⟨hsp_al, _, _, _⟩ := spFrame_align16 112 hsp0 hsp_bound
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 112#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  unfold ucAPost prostMessageMergeUnifiedSpec; rw [hmm]
  cases hcs0; dsimp only [SavedFrame112]; sym_steps; sym_stack_free; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ mErr))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ pa'))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ sa'))
  have hp := And.intro hpa' hsa'; sep_frame

theorem ucA_err6c (hlin : mode = .linear) (wt : WireType)
    (mErr : V1State.Unchunked.EkSentCt1Received)
    (initBytes : List (BitVec 8)) (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeUnchunkedEkSentCt1ReceivedAtom pl)
    (hven : AtomNoVeneers pl mergeUnchunkedEkSentCt1ReceivedAtom.id unchunkedEkSentCt1ReceivedCallOffs)
    (hmm : mergeMessage ucAMf wt msg bs 98 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 112#64) (hcs0 : CsAboveX23 rb0 rb)
    (hinit : initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
      ∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode ucAMf ucEkSentCt1RecvStepCanon deps.stepPhys deps.errPhys 2 wt fr0 msg bs 98 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode ucAMf ucEkSentCt1RecvStepCanon deps.stepSlots deps.errSlots 2 wt fr0 msg bs 98 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeUnchunkedEkSentCt1ReceivedAtom.id + 0x6c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 112#64) (deps.stackNeedU 1 5472 - 112) ∗
        ptsTo (rb0.sp - 112#64) .full initBytes ∗
        ptsToUninit ((rb0.sp - 112#64) + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗
        SavedFrame112 (rb0.sp - 112#64) rb0 ∗ UnchunkedEkSentCt1ReceivedPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
      (ucAPost deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv70 := veneerAt_of_all hven (off := 0x70); have hstk := deps.baseCalleeStack_bounds
  have ⟨hsp_al, hsp48, _, _⟩ := spFrame_align16 112 hsp0 hsp_bound; obtain ⟨hl48, hl8, hkind⟩ := hinit
  have hneed_le : 32 + deps.allocStack ≤ deps.stackNeedU 1 5472 - 112 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 112#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x70
  sym_call (err_from_uninit_u_ok deps rfl (rb0.sp - 112#64) initBytes 2 pa sa)
  sym_steps to 0x78; sym_bind_regs rb78
  exact Reaches.mono_pre (by sep_perm)
    (ucA_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl wt mErr
      (pa - prostErrStepPhys) (sa - prostErrStepSlots) e rb0 rb78 hcode hmm hsp0 hsp_bound
      rfl (hcs0.of_sym_call rb78 ‹_›) hpa' hsa')

theorem ucA_err290 (hlin : mode = .linear) (wt : WireType)
    (mErr : V1State.Unchunked.EkSentCt1Received)
    (boxPtr : BitVec 64) (k_in pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeUnchunkedEkSentCt1ReceivedAtom pl)
    (hven : AtomNoVeneers pl mergeUnchunkedEkSentCt1ReceivedAtom.id unchunkedEkSentCt1ReceivedCallOffs)
    (hmm : mergeMessage ucAMf wt msg bs 98 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 112#64) (hx0 : rb.x0 = rb0.sp - 112#64) (hcs0 : CsAboveX23 rb0 rb)
    (hk_in : k_in ≤ 1) (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode ucAMf ucEkSentCt1RecvStepCanon deps.stepPhys deps.errPhys 2 wt fr0 msg bs 98 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode ucAMf ucEkSentCt1RecvStepCanon deps.stepSlots deps.errSlots 2 wt fr0 msg bs 98 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeUnchunkedEkSentCt1ReceivedAtom.id + 0x290#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 112#64) (deps.stackNeedU 1 5472 - 112) ∗
        ptsToU64 (rb0.sp - 112#64) .full boxPtr ∗ ptsToUninit ((rb0.sp - 112#64) + 8#64) 40 ∗
        SavedFrame112 (rb0.sp - 112#64) rb0 ∗ UnchunkedEkSentCt1ReceivedPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block boxPtr k_in ∗ heap pa sa)
      (ucAPost deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv290 := veneerAt_of_all hven (off := 0x290); have hstk := deps.baseCalleeStack_bounds
  have ⟨hsp_al, _, _, _⟩ := spFrame_align16 112 hsp0 hsp_bound
  have hneed_le : 176 + Nat.max deps.allocStack deps.reallocStack ≤ deps.stackNeedU 1 5472 - 112 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  let entry : ProstStackEntry := ⟨rb.x1, rb.x2, rb.x3, rb.x4⟩
  have hpure_push : rb.x0 = rb0.sp - 112#64 ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
      rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧ k_in ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa :=
    ⟨hx0, rfl, rfl, rfl, rfl, by omega, hp_step, hs_step⟩
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 112#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_call (err_push_wrap_u_ok deps rfl (rb0.sp - 112#64) boxPtr entry k_in pa sa)
  sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
  sep_rw [prostDecodeErrOwn_mono block boxPtr (show k_in + 1 ≤ 2 by omega)]
  unfold ucAPost prostMessageMergeUnifiedSpec; rw [hmm]
  have hcs_ret := hcs0.of_call hcs
  cases hcs0; cases hcs_ret
  dsimp only [SavedFrame112]; sym_steps; sym_stack_free; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ mErr))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ pa'))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ sa'))
  have hp : physAvail - msgPhysNeedU .linear ucAMf ucEkSentCt1RecvStepCanon deps.stepPhys deps.errPhys 2 wt fr0 msg bs 98 ≤ pa' ∧
      slotsAvail - msgSlotsNeedU .linear ucAMf ucEkSentCt1RecvStepCanon deps.stepSlots deps.errSlots 2 wt fr0 msg bs 98 ≤ sa' := ⟨by omega, by omega⟩
  sep_frame

set_option linter.unusedSectionVars false in
theorem ucA_tag1 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : UcALoopEnv deps bs rest0 len rb0)
    {fuel : Nat} (ih : UcAIH deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rest0 len rb0 fuel)
    {curF : Bool × Bool} {curM : V1State.Unchunked.EkSentCt1Received} {cur rest : List (BitVec 8)}
    {keyVal : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat} {rb : MachineRegs}
    (fe : UcAFieldEnv deps msgPtr bufPtrPtr slicePtr fr0 msg bs physAvail slotsAvail rest0 len rb0 fuel curF curM cur rest keyVal curPhys curSlots rb)
    (hwt0 : ((keyVal &&& 7#64) == 0#64) = true ↔ wt_f = .varint)
    (hdk : decodeKey cur = .ok ((1#32, wt_f), rest)) :
    UcAStep deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail 0x154#64 rb0 rb curF curM rest curPhys curSlots := by
  have hcode := env.hcode; have hven := env.hven; have hsp0 := env.hsp0; have hsp_bound := env.hsp_bound
  have hbs_max := env.hbs_max; have hdv0 := env.hdv0; have hr0_le := env.hr0_le; have hlen_le := env.hlen_le
  have hfuel := fe.hfuel; have hcur_le := fe.hcur_le; have hgt := fe.hgt; have hlt_dv := fe.hlt_dv
  have hrb_sp := fe.hrb_sp; have hx0 := fe.hx0; have hx19 := fe.hx19; have hx20 := fe.hx20
  have hx21 := fe.hx21; have hx22 := fe.hx22; have hx23 := fe.hx23; have hcs_dv := fe.hcs_dv
  have hloop_eq := fe.hloop_eq; have hb := fe.hb
  have ⟨hsp_al, hsp48, _, hsp10⟩ := spFrame_align16 112 hsp0 hsp_bound
  have hv15c := veneerAt_of_all hven (off := 0x15c); have hv220 := veneerAt_of_all hven (off := 0x220)
  have hstk := deps.baseCalleeStack_bounds; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
  have hneed_dv : deps.varintStack ≤ deps.stackNeedU 1 5472 - 112 :=
    stackNeedU_varint_le deps 1 5472 112 (by omega) (by omega)
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 112#64, x0 := keyVal &&& 7#64,
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64 } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23; rfl
  dsimp only [UcAStep]
  conv in regsOwn _ => rw [hrb_eq]
  sym_branch hwt_nz
  · have hwt_ne : wt_f ≠ .varint := fun heq =>
      (by simpa using hwt_nz : keyVal &&& 7#64 ≠ 0#64) (beq_iff_eq.mp (hwt0.mpr heq))
    have hmf : ucAMf curM 1#32 wt_f rest 97 = .error (.unexpectedWireType .varint wt_f) := by
      simp only [ucAMf, V1State.Unchunked.EkSentCt1Received.mergeField, mergeUint64_ne rest hwt_ne, Bind.bind, Except.bind]; rfl
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
      loopU_err_of_field protoPrefixStep_unchunked_ekSentCt1Received_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
    have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt hlin hb
    subst hlin
    dsimp only [msgPhysNeedU, msgSlotsNeedU] at hbp_err hbs_err
    sym_steps to 0x220
    have h10 : (rb0.sp - 112#64) + 9#64 + 1#64 = (rb0.sp - 112#64) + 10#64 := by rw [BitVec.add_assoc]; rfl
    rw [h10]
    sep_rw [Entails.of_eq (join_pts_8_1_1 (rb0.sp - 112#64) 0x8000000000000006#64 ((keyVal &&& 7#64).truncate 8) 0#8 hsp10)]
    obtain ⟨hl48, hl8, hkind⟩ := nonown_init_append 0x8000000000000006#64 [(keyVal &&& 7#64).truncate 8, 0#8] 6 (by simp)
    have hp_f : prostErrStepPhys ≤ curPhys := (by omega); have hs_f : prostErrStepSlots ≤ curSlots := (by omega)
    have hneed_le : 32 + deps.allocStack ≤ deps.stackNeedU 1 5472 - 112 := by
      dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
    sym_call (err_from_uninit_u_ok deps rfl (rb0.sp - 112#64)
      (leBytes64 0x8000000000000006#64 ++ [(keyVal &&& 7#64).truncate 8, 0#8]) 0 curPhys curSlots)
    sym_steps to 0x290; sym_bind_regs rb290
    sep_rw [ucEkSentCt1RecvFlexOwn_to_own curF block msgPtr curM]
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
      (ucA_err290 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl
        .lengthDelimited curM rb_ret.x0 0 (curPhys - prostErrStepPhys) (curSlots - prostErrStepSlots)
        e rb0 rb290 hcode hven hmm hsp0 hsp_bound rfl rfl (hcs_dv.of_sym_call rb290 ‹_›)
        (by decide) (by omega) (by omega)
        (by dsimp only [msgPhysNeedU, ucAMf]; omega)
        (by dsimp only [msgSlotsNeedU, ucAMf, mergeSlotsNeed] at hbs_err ⊢; omega)))
  · have hwt_eq : wt_f = .varint := hwt0.mp (beq_iff_eq.mpr (by simpa using hwt_nz))
    subst hwt_eq; sym_steps to 0x15c
    have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r) := by
      cases mode with
      | linear => exact Or.inl rfl
      | canon =>
        rcases hdv_chk : decodeVarint rest with edv | ⟨v, r⟩
        · have hmf_e : ucAMf curM 1#32 .varint rest 97 = .error edv := by
            simp only [ucAMf, V1State.Unchunked.EkSentCt1Received.mergeField, mergeUint64_err hdv_chk, Bind.bind, Except.bind]; rfl
          obtain ⟨hlin, _⟩ := loopU_err_of_field protoPrefixStep_unchunked_ekSentCt1Received_mergeField
            hdv0 hlen_le hgt hdk hmf_e hloop_eq hb
          nomatch hlin
        · exact Or.inr ⟨v, r, rfl⟩
    sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega) hdv_ok)
    rcases hdv_f : decodeVarint rest with edv | ⟨v, rest'⟩
    · dsimp only; sym_open_inv as ⟨pa', sa', hx0_f, hpa_sub, hsa_sub⟩
      sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x1) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
      have hmf : ucAMf curM 1#32 .varint rest 97 = .error edv := by
        simp only [ucAMf, V1State.Unchunked.EkSentCt1Received.mergeField, mergeUint64_err hdv_f, Bind.bind, Except.bind]; rfl
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
        loopU_err_of_field protoPrefixStep_unchunked_ekSentCt1Received_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq hb
      subst hlin
      conv in regsOwn _ => rw [regs_with_x0 hx0_f]
      sym_steps to 0x168; sym_branch hcbnz
      · sym_steps to 0x290; sym_bind_regs rb290
        sep_rw [ucEkSentCt1RecvFlexOwn_to_own curF block msgPtr curM]
        exact Reaches.mono_pre (by sep_perm)
          (ucA_err290 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl
            .lengthDelimited curM rb_ret.x1 0 pa' sa' e rb0 rb290 hcode hven hmm hsp0 hsp_bound
            rfl rfl (hcs_dv.of_sym_call rb290 ‹_›) (by decide) (by omega) (by omega)
            (by dsimp only [msgPhysNeedU, ucAMf] at hbp_err ⊢; omega)
            (by dsimp only [msgSlotsNeedU, ucAMf, mergeSlotsNeed] at hbs_err ⊢; omega))
      · exfalso; exact hbox_ne (by simpa using hcbnz)
    · dsimp only; sym_open_inv as ⟨hx0_f, hx1_f⟩; have hlt_v := decodeVarint_length_lt hdv_f
      have hmf : ucAMf curM 1#32 .varint rest 97 = .ok ({ curM with epoch := v }, rest') := by
        simp only [ucAMf, V1State.Unchunked.EkSentCt1Received.mergeField, mergeUint64_ok hdv_f, Bind.bind, Except.bind]; rfl
      have ⟨hloop', hb'⟩ :=
        loopU_ok_of_field protoPrefixStep_unchunked_ekSentCt1Received_mergeField hgt hdk hmf
          (costP := 0) (costS := 0) (nextF := curF) (nextPhys := curPhys) (nextSlots := curSlots)
          (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun _ => by simp [ucEkSentCt1RecvStepCanon])
          (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_eq hb
      sym_open_inv [UcEkSentCt1RecvFlexOwn] as ⟨hb_msg⟩
      conv in regsOwn _ => rw [regs_with_x0_x1 hx0_f hx1_f]
      sym_steps to 0x98; sym_bind_regs rbNext
      refine Reaches.mono_pre ?_ (ih curF { curM with epoch := v } rest' curPhys curSlots rbNext
        (by omega) (by omega) rfl rfl rfl rfl rfl rfl (hcs_dv.of_sym_call rbNext ‹_›) hloop' hb')
      dsimp only [UcEkSentCt1RecvFlexOwn]; sep_frame

set_option linter.unusedSectionVars false in
private theorem ucA_tag2_call {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : UcALoopEnv deps bs rest0 len rb0)
    {fuel : Nat} (ih : UcAIH deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rest0 len rb0 fuel)
    {curF : Bool × Bool} {curM : V1State.Unchunked.EkSentCt1Received} {authInit : ProtoAuthenticator}
    {cur rest : List (BitVec 8)} {keyVal : BitVec 64} {wt_f : WireType}
    {curPhys curSlots : Nat} {rb : MachineRegs}
    (fe : UcAFieldEnv deps msgPtr bufPtrPtr slicePtr fr0 msg bs physAvail slotsAvail rest0 len rb0 fuel curF curM cur rest keyVal curPhys curSlots rb)
    (hb_msg : msgPtr.toNat + 0x68 ≤ 2 ^ 64)
    (hauth_init : authInit = curM.auth.getD default)
    (hauth_can : mode = .canon → curM.auth = none)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((2#32, wt_f), rest)) :
    Reaches onExit (pl.atomAddr mergeUnchunkedEkSentCt1ReceivedAtom.id + 0xfc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 112#64) (deps.stackNeedU 1 5472 - 112) ∗
        ptsToUninit (rb0.sp - 112#64) 48 ∗ SavedFrame112 (rb0.sp - 112#64) rb0 ∗
        MaybeZeroCapByteVecOwn curF.1 block msgPtr curM.dk ∗
        MaybeZeroCapByteVecOwn curF.2 block (msgPtr + 0x18#64) curM.ct1 ∗
        AuthFlexOwn (mode == .canon, mode == .canon) block (msgPtr + 0x30#64) authInit ∗
        ptsToU64 (msgPtr + 0x60#64) .full curM.epoch ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (ucAPost deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := env.hcode; have hcode_auth := env.hcode_auth; have h_ro_cst8_48 := env.h_ro_cst8_48
  have hven := env.hven; have hven_auth := env.hven_auth; have hsp0 := env.hsp0; have hsp_bound := env.hsp_bound
  have hbs_max := env.hbs_max; have hdv0 := env.hdv0; have hr0_le := env.hr0_le; have hlen_le := env.hlen_le
  have hfuel := fe.hfuel; have hcur_le := fe.hcur_le; have hgt := fe.hgt; have hlt_dv := fe.hlt_dv
  have hrb_sp := fe.hrb_sp; have hx0 := fe.hx0; have hx19 := fe.hx19; have hx20 := fe.hx20
  have hx21 := fe.hx21; have hx22 := fe.hx22; have hx23 := fe.hx23; have hcs_dv := fe.hcs_dv
  have hloop_eq := fe.hloop_eq; have hb := fe.hb
  have hv104 := veneerAt_of_all hven (off := 0x104)
  have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have htr_wt := hwt_tr8.symm
  have hneed_sub : deps.stackNeedU 0 5360 ≤ deps.stackNeedU 1 5472 - 112 :=
    stackNeedU_sub_le deps 0 1 5360 5472 112 (by omega) (by omega) (by omega)
  have herr_imp : ∀ e, mergeMessage ProtoAuthenticator.mergeField wt_f authInit rest 97 = .error e →
      ucAMf curM 2#32 wt_f rest 97 = .error e := by
    intro e he; subst hauth_init; simp only [ucAMf, V1State.Unchunked.EkSentCt1Received.mergeField,
      show (2#32 == 1#32) = false from rfl, show (2#32 == 2#32) = true from rfl, ↓reduceIte,
      mergeOptMessage_err he, Bind.bind, Except.bind]; rfl
  have hok_imp : ∀ a' rest', mergeMessage ProtoAuthenticator.mergeField wt_f authInit rest 97 = .ok (a', rest') →
      ∃ nextM, ucAMf curM 2#32 wt_f rest 97 = .ok (nextM, rest') := by
    intro a' rest' hok; subst hauth_init
    exact ⟨{ curM with auth := some a' }, by
      simp only [ucAMf, V1State.Unchunked.EkSentCt1Received.mergeField,
        show (2#32 == 1#32) = false from rfl, show (2#32 == 2#32) = true from rfl, ↓reduceIte,
        mergeOptMessage_ok hok, Bind.bind, Except.bind]; rfl⟩
  have ⟨hsub_p, hsub_s, hsub_can, hcan_eq⟩ :=
    sub_msg_need_le_u (k_sub := 1) (k_par := 2) (by decide) hgt hlt_dv hdk herr_imp hok_imp
      (subSc := authStepCanon) (subF0 := (mode == .canon, mode == .canon)) (nextF := curF)
      (fun hcan f' p s hsc => by
        have hnone := hauth_can hcan
        have hdef : authInit = default := by rw [hauth_init, hnone]; rfl
        unfold ucEkSentCt1RecvStepCanon at hsc
        simp only [show (2#32 == 1#32) = false from rfl, show (2#32 == 2#32) = true from rfl,
          Bool.false_eq_true, ↓reduceIte, hnone, Option.isNone_none] at hsc
        rcases hmc : mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt_f (true, true) default rest 97 with
          _ | ⟨rf, p0, s0⟩
        · rw [hmc] at hsc; nomatch hsc
        · rw [hmc] at hsc; simp only [Option.some.injEq, Prod.mk.injEq] at hsc
          rcases hsc with ⟨rfl, rfl, rfl⟩
          exact ⟨rfl, rf, by rw [hcan, hdef]; exact hmc⟩)
      hb
  have hdepth97 : (97 : Nat) ≤ RECURSION_LIMIT := by decide
  have hrest_lt62 : rest.length < 2 ^ 62 := by omega
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 112#64, x0 := keyVal &&& 7#64,
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64 } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x104
  sym_call (sub_message_merge_u_ok (merge_authenticator_unified_atom_ok deps (msgPtr + 0x30#64) bufPtrPtr slicePtr
    (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq (mode == .canon, mode == .canon) authInit rest
    curPhys curSlots wt_f (by omega) hsub_can hcode_auth h_ro_cst8_48 hven_auth))
  rcases hsub : mergeMessage ProtoAuthenticator.mergeField wt_f authInit rest 97 with esub | ⟨a', rest'⟩
  · dsimp only; sym_open_inv as ⟨mErrAuth, pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 1)]; sym_open_inv as ⟨hbox_ne⟩
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ :=
      loopU_err_of_field protoPrefixStep_unchunked_ekSentCt1Received_mergeField hdv0 hlen_le hgt hdk
        (herr_imp esub hsub) hloop_eq hb
    subst hlin
    dsimp only [msgPhysNeedU, msgSlotsNeedU] at hpa_sub hsa_sub hbp_err hbs_err
    unfold mergePhysNeed at hpa_sub; rw [hsub] at hpa_sub; dsimp only at hpa_sub
    unfold mergeSlotsNeed mergePhysNeed at hsa_sub; rw [hsub] at hsa_sub; dsimp only at hsa_sub
    sym_branch hcbnz
    · sym_steps to 0x290; sym_bind_regs rb290
      sep_rw [maybeZeroCapByteVec_to_spqrByteVecOwn curF.1 block msgPtr curM.dk]
      sep_rw [maybeZeroCapByteVec_to_spqrByteVecOwn curF.2 block (msgPtr + 0x18#64) curM.ct1]
      refine Reaches.mono_pre ?_
        (ucA_err290 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rfl
          .lengthDelimited { curM with auth := some mErrAuth } rb_ret.x0 1 pa' sa' e rb0 rb290
          hcode hven hmm hsp0 hsp_bound rfl rfl (hcs_dv.of_sym_call rb290 ‹_›)
          (by decide) (by omega) (by omega)
          (by dsimp only [msgPhysNeedU, ucAMf]; omega)
          (by dsimp only [msgSlotsNeedU, ucAMf, mergeSlotsNeed] at hbs_err ⊢; omega))
      dsimp only [UnchunkedEkSentCt1ReceivedPBOwn, OptProtoAuthenticatorOwn]; sep_frame
    · exfalso; exact hbox_ne (by simpa using hcbnz)
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨_, _⟩ := mergeMessage_suffix hsub
    have hmf : ucAMf curM 2#32 wt_f rest 97 = .ok ({ curM with auth := some a' }, rest') := by
      subst hauth_init
      simp only [ucAMf, V1State.Unchunked.EkSentCt1Received.mergeField,
        show (2#32 == 1#32) = false from rfl, show (2#32 == 2#32) = true from rfl, ↓reduceIte,
        mergeOptMessage_ok hsub, Bind.bind, Except.bind]; rfl
    have ⟨hloop', hb'⟩ := sub_msg_ok_loopU protoPrefixStep_unchunked_ekSentCt1Received_mergeField
      hgt hlt_dv hdk hsub hmf hcan_eq hpa_sub hsa_sub hloop_eq hb
    conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
    sym_steps to 0x98; sym_bind_regs rbNext
    refine Reaches.mono_pre ?_ (ih curF { curM with auth := some a' } rest' pa' sa' rbNext
      (by omega) (by omega) rfl rfl rfl rfl rfl rfl (hcs_dv.of_sym_call rbNext ‹_›) hloop' hb')
    dsimp only [UcEkSentCt1RecvFlexOwn, OptProtoAuthenticatorOwn]; sep_frame

set_option linter.unusedSectionVars false in
theorem ucA_tag2 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : UcALoopEnv deps bs rest0 len rb0)
    {fuel : Nat} (ih : UcAIH deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail rest0 len rb0 fuel)
    {curF : Bool × Bool} {curM : V1State.Unchunked.EkSentCt1Received} {cur rest : List (BitVec 8)}
    {keyVal : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat} {rb : MachineRegs}
    (fe : UcAFieldEnv deps msgPtr bufPtrPtr slicePtr fr0 msg bs physAvail slotsAvail rest0 len rb0 fuel curF curM cur rest keyVal curPhys curSlots rb)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((2#32, wt_f), rest)) :
    UcAStep deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail 0xe4#64 rb0 rb curF curM rest curPhys curSlots := by
  have hcode := env.hcode
  have hrb_sp := fe.hrb_sp; have hx0 := fe.hx0; have hx19 := fe.hx19; have hx20 := fe.hx20
  have hx21 := fe.hx21; have hx22 := fe.hx22; have hx23 := fe.hx23; have hcs_dv := fe.hcs_dv
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 112#64, x0 := keyVal &&& 7#64,
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64 } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23; rfl
  dsimp only [UcAStep]
  conv in regsOwn _ => rw [hrb_eq]
  sym_open_inv [UcEkSentCt1RecvFlexOwn] as ⟨hb_msg⟩
  rcases hauth : curM.auth with _ | a
  · dsimp only [OptProtoAuthenticatorOwn]; sym_open_inv as ⟨tail, hb_auth, htail⟩
    sym_steps to 0xf0
    sep_rw [Entails.of_eq (niche48_split (msgPtr + 0x30#64) tail htail)]
    have h40 : (msgPtr + 0x30#64) + 16#64 = msgPtr + 0x40#64 := by rw [BitVec.add_assoc]; rfl
    have h50 : (msgPtr + 0x30#64) + 32#64 = msgPtr + 0x50#64 := by rw [BitVec.add_assoc]; rfl
    rw [h40, h50]; sym_steps to 0xfc; sym_bind_regs rbfc
    have hinit_auth := niche48_after_stps_flex (mode == .canon) block (msgPtr + 0x30#64) tail hb_auth htail
    dsimp only at hinit_auth
    rw [h40, h50] at hinit_auth; sep_rw [hinit_auth]
    refine Reaches.mono_pre (by sep_perm)
      (ucA_tag2_call deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail env ih
        (authInit := default)
        { fe with
          hrb_sp := rfl, hx0 := rfl, hx19 := rfl, hx20 := rfl,
          hx21 := rfl, hx22 := rfl, hx23 := rfl, hcs_dv := hcs_dv.of_step rbfc }
        hb_msg (by rw [hauth]; rfl) (fun _ => hauth) hwt_tr8 hdk)
  · have hlin : mode = .linear :=
      loopU_step_not_canon fe.hgt hdk (by simp [ucEkSentCt1RecvStepCanon, hauth]) fe.hb
    subst hlin
    dsimp only [OptProtoAuthenticatorOwn]
    sep_rw [protoAuthOwn_open block (msgPtr + 0x30#64) a]
    sym_open_inv as ⟨cap, bufPtr, hcap_lt⟩
    sym_steps to 0xec; sym_branch hne
    · sym_bind_regs rbfc
      sep_rw [protoAuthOwn_close block (msgPtr + 0x30#64) a cap bufPtr hcap_lt]
      refine Reaches.mono_pre (by
        rw [show AuthFlexOwn (BudgetMode.linear == BudgetMode.canon, BudgetMode.linear == BudgetMode.canon) block (msgPtr + 0x30#64) a =
          ProtoAuthenticatorOwn block (msgPtr + 0x30#64) .full a from rfl]; sep_perm)
        (ucA_tag2_call deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail env ih
          (authInit := a)
          { fe with
            hrb_sp := rfl, hx0 := rfl, hx19 := rfl, hx20 := rfl,
            hx21 := rfl, hx22 := rfl, hx23 := rfl, hcs_dv := hcs_dv.of_step rbfc }
          hb_msg (by rw [hauth]; rfl) (fun h => nomatch h) hwt_tr8 hdk)
    · exfalso; exact cap_add_one_ne_zero hcap_lt (by simpa using hne)

end EkSentCt1ReceivedBase

end LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunkedABase
