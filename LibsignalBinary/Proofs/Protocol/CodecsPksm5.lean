/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm4a -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsPksm4
import LibsignalBinary.Proofs.Protocol.CodecsPksm5a

/-!
# `PreKeySignalMessage::new` End-to-End Verification (`P033`, `Protocol.CodecsPksm5`)

Completes the `0-sorry` verification of `P033` `PreKeySignalMessage::new` (`549` words at
`pksmNewAtom` / `pksmNewSym`) in [LibsignalBinary](../../../README.md),
proving
`pksm_new_atom_ok`, `pksm_new_sym_ok`, and `pksm_new_sym_need_ok` against
`CodecsPksm1.pksmNewSpec` (`rfl`-identical to `Cli.ExtDepsProtocol1.pksmNewSpec`).
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm5

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs AbiCallOk Reaches CodeAtomLoaded
  StackBelow emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsToUninit_add
  emp_sepConj sepConj_emp sepConj_mono_right sepExists sepExists_intro sepExists_mono
  pure_sepConj_elim_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SignalMessage versionByte)
open CryptoGames.LibsignalSessionApi (KyberPayload)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx ProtocolCodecsCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustBoxSliceOwn OptBoxSliceOwn RustVecU8Own
  PublicKeyAt IdentityKeyAt SignalMessageOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_mat_uninit
  reaches_forget_ptsTo ptsToU64_pair_eq ofNat64_toNat ofNat64_eq_zero_iff vecU8ClonePhysCost
  vecU8CloneSlotsCost ClonedVecParts max_malloc_req_lt_pow63 clonedVecParts_empty
  clonedVecParts_nonempty alloc_u8_pure memcpy_u8_pure memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (Simd8Eq simd8_init simd_ch)
open LibsignalBinary.Proofs.Protocol.CoreCurve (BoxSliceRegsOwn publicKeySerializeSpec_frameX16
  publicKeySerializeSpec_frameX30 public_key_serialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (VecU8CapOwn ProtocolProstPrimitives)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (protoWirePreKeySignalMessageEncodedLen
  wirePreKeySignalMessageEncodedLenSpec_frameX16 wirePreKeySignalMessageEncodedLenSpec_frameX30
  wire_prekey_signal_message_encoded_len_ctx_ok)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (pksmNewAtom pksmNewSym OptKyberPayloadOwn
  PreKeySignalMessageResultOwn pksmBuild pksmNewSpec)
open LibsignalBinary.Proofs.Protocol.CodecsPksm4a (pksmProtoMsg optKyberLen optKyberClonePhys
  optKyberCloneSlots pksmNewPhysCost pksmNewSlotsCost pksmNewPhysNeed pksmNewSlotsNeed
  pksmNewStackNeed PksmNewBounded add_ofNat64 pubKey_serialize_len idKey_serialize_len
  pksmProtoMsg_encode_len_bound pksmNewPhysCost_le_need pksmNewSlotsCost_le_need
  ptsToU32_pair_eq reaches_forget_protoWireHdr PksmNewSavedArea OptKyberCloneParts)
open LibsignalBinary.Proofs.Protocol.CodecsPksm4 (optKyberX19 optKyberTag OptPreKeyRegs encode_pksm_wire_ok)
open LibsignalBinary.Proofs.Protocol.CodecsPksm5a (mov_w_reg trunc32_zext64
  getLsbD_63_false_of_lt leBytes32_of_len4 leBytes64_of_len8 chain_reaches pksmWireHdr
  pksmWireHdr_encodedLen_eq pack_protoWireHdr with_regs
  pksm_new_pack_sret_4c4_to_594 pksm_new_cleanup_594_to_ret)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  wirePreKeySignalMessageEncodedLenSpec_frameX16 wirePreKeySignalMessageEncodedLenSpec_frameX30

private def OptKyberIdEq (w : BitVec 32) : Option KyberPayload → Prop
  | none => True
  | some kp => w = kp.preKeyId

private theorem extract_kpId (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (w : BitVec 32) (opt : Option KyberPayload) :
    OptKyberCloneParts block p w opt ⊢
      ⌜OptKyberIdEq w opt⌝ ∗ OptKyberCloneParts block p w opt := by
  cases opt with
  | none =>
    dsimp only [OptKyberCloneParts, OptKyberIdEq]; rw [pure_eq_emp trivial, emp_sepConj]; exact Entails.rfl
  | some kp =>
    dsimp only [OptKyberCloneParts, OptKyberIdEq]
    refine pure_sepConj_elim_left fun h => ?_
    simp only [pure_eq_emp h, emp_sepConj]; exact Entails.rfl

private theorem reachesAt_ex1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {α : Type}
    {S : SepProp} {P : MachineRegs → α → Prop} {Q : MachineRegs → α → SepProp}
    (r : MachineRegs) (a : α) (hP : P r a) (hQ : S ⊢ Q r a) :
    Reaches onExit pc S (fun pc' => ⌜pc' = pc⌝ ∗ ∃ₛ r', ∃ₛ x, ⌜P r' x⌝ ∗ Q r' x) := by
  refine Reaches.conseq Entails.rfl (fun _ => sepConj_mono_right _ ?_) (Reaches.refl onExit pc S)
  have h0 : S ⊢ ⌜P r a⌝ ∗ Q r a := by rw [pure_eq_emp hP, emp_sepConj]; exact hQ
  exact Entails.trans h0 (Entails.trans (sepExists_intro (fun x => ⌜P r x⌝ ∗ Q r x) a)
    (sepExists_intro (fun r' => ∃ₛ x, ⌜P r' x⌝ ∗ Q r' x) r))

private theorem reachesAt_ex2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {α β : Type}
    {S : SepProp} {P : MachineRegs → α → β → Prop} {Q : MachineRegs → α → β → SepProp}
    (r : MachineRegs) (a : α) (b : β) (hP : P r a b) (hQ : S ⊢ Q r a b) :
    Reaches onExit pc S (fun pc' => ⌜pc' = pc⌝ ∗ ∃ₛ r', ∃ₛ x, ∃ₛ y, ⌜P r' x y⌝ ∗ Q r' x y) := by
  refine Reaches.conseq Entails.rfl (fun _ => sepConj_mono_right _ ?_) (Reaches.refl onExit pc S)
  have h0 : S ⊢ ⌜P r a b⌝ ∗ Q r a b := by rw [pure_eq_emp hP, emp_sepConj]; exact hQ
  exact Entails.trans h0 (Entails.trans (sepExists_intro (fun y => ⌜P r a y⌝ ∗ Q r a y) b)
    (Entails.trans (sepExists_intro (fun x => ∃ₛ y, ⌜P r x y⌝ ∗ Q r x y) a)
      (sepExists_intro (fun r' => ∃ₛ x, ∃ₛ y, ⌜P r' x y⌝ ∗ Q r' x y) r)))

private theorem reachesAt_ex3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {α β γ : Type}
    {S : SepProp} {P : MachineRegs → α → β → γ → Prop} {Q : MachineRegs → α → β → γ → SepProp}
    (r : MachineRegs) (a : α) (b : β) (c : γ) (hP : P r a b c) (hQ : S ⊢ Q r a b c) :
    Reaches onExit pc S
      (fun pc' => ⌜pc' = pc⌝ ∗ ∃ₛ r', ∃ₛ x, ∃ₛ y, ∃ₛ z, ⌜P r' x y z⌝ ∗ Q r' x y z) := by
  refine Reaches.conseq Entails.rfl (fun _ => sepConj_mono_right _ ?_) (Reaches.refl onExit pc S)
  have h0 : S ⊢ ⌜P r a b c⌝ ∗ Q r a b c := by rw [pure_eq_emp hP, emp_sepConj]; exact hQ
  exact Entails.trans h0 (Entails.trans (sepExists_intro (fun z => ⌜P r a b z⌝ ∗ Q r a b z) c)
    (Entails.trans (sepExists_intro (fun y => ∃ₛ z, ⌜P r a y z⌝ ∗ Q r a y z) b)
      (Entails.trans (sepExists_intro (fun x => ∃ₛ y, ∃ₛ z, ⌜P r x y z⌝ ∗ Q r x y z) a)
        (sepExists_intro (fun r' => ∃ₛ x, ∃ₛ y, ∃ₛ z, ⌜P r' x y z⌝ ∗ Q r' x y z) r))))

private theorem pack_boxSlice_raw {block : BitVec 64 → Nat → SepProp} (ptr bp : BitVec 64)
    (bs : List (BitVec 8)) (h16 : ptr.toNat + 16 ≤ 2 ^ 64) (h63 : bs.length < 2 ^ 63)
    (hne : bp ≠ 0#64) (hbnd : bp.toNat + bs.length ≤ 2 ^ 64) :
    (ptsTo ptr .full (leBytes64 bp) ∗
      ptsTo (ptr + 8#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      if bs.length = 0 then emp else ptsTo bp .full bs ∗ block bp bs.length) ⊢
    RustBoxSliceOwn block ptr .full bs := by
  dsimp only [RustBoxSliceOwn, ptsToU64]
  refine Entails.trans ?_ (sepExists_intro _ bp)
  simp only [↓reduceIte]; rw [pure_eq_emp ⟨h16, h63, hne, hbnd⟩, emp_sepConj]; sep_perm

private theorem pack_optKyber_some {block : BitVec 64 → Nat → SepProp}
    (ptr bp : BitVec 64) (kp : KyberPayload) (pad4 : List (BitVec 8))
    (h24 : ptr.toNat + 24 ≤ 2 ^ 64) (hpad : pad4.length = 4) (h63 : kp.ciphertext.length < 2 ^ 63)
    (hne : bp ≠ 0#64) (hbnd : bp.toNat + kp.ciphertext.length ≤ 2 ^ 64) :
    (ptsTo ptr .full (leBytes64 bp) ∗
      ptsTo (ptr + 8#64) .full (leBytes64 (BitVec.ofNat 64 kp.ciphertext.length)) ∗
      (if kp.ciphertext.length = 0 then emp else ptsTo bp .full kp.ciphertext ∗ block bp kp.ciphertext.length) ∗
      ptsTo (ptr + 16#64) .full (leBytes32 kp.preKeyId) ∗ ptsTo (ptr + 20#64) .full pad4) ⊢
    OptKyberPayloadOwn block ptr .full (some kp) := by
  dsimp only [OptKyberPayloadOwn, ptsToU32]; refine Entails.trans ?_ (sepExists_intro _ pad4)
  rw [pure_eq_emp ⟨h24, hpad⟩, emp_sepConj]
  sep_rw [pack_boxSlice_raw (block := block) ptr bp kp.ciphertext (by omega) h63 hne hbnd]; sep_perm

private theorem pack_sm_ser {block : BitVec 64 → Nat → SepProp}
    (smPtr bp : BitVec 64) (sm : SignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (smPad : List (BitVec 8)) (h120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hpad : smPad.length = 7)
    (h16 : (smPtr + 0x28#64).toNat + 16 ≤ 2 ^ 64) (h63 : sm.serialized.length < 2 ^ 63)
    (hne : bp ≠ 0#64) (hbnd : bp.toNat + sm.serialized.length ≤ 2 ^ 64) :
    (RustVecU8Own block smPtr .full sm.pqRatchet ∗
      RustBoxSliceOwn block (smPtr + 0x18#64) .full sm.ciphertext ∗
      ptsTo (smPtr + 0x28#64) .full (leBytes64 bp) ∗
      ptsTo (smPtr + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 sm.serialized.length)) ∗
      (if sm.serialized.length = 0 then emp else ptsTo bp .full sm.serialized ∗ block bp sm.serialized.length) ∗
      PublicKeyAt (smPtr + 0x38#64) .full sm.senderRatchetKey ∗
      OptBoxSliceOwn block (smPtr + 0x58#64) .full innerAddrs ∗
      ptsTo (smPtr + 0x68#64) .full (leBytes32 sm.counter) ∗
      ptsTo (smPtr + 0x6c#64) .full (leBytes32 sm.previousCounter) ∗
      ptsToU8 (smPtr + 0x70#64) .full sm.messageVersion ∗ ptsTo (smPtr + 0x71#64) .full smPad) ⊢
    SignalMessageOwn block smPtr .full sm innerAddrs := by
  dsimp only [SignalMessageOwn, ptsToU32]; refine Entails.trans ?_ (sepExists_intro _ smPad)
  rw [pure_eq_emp ⟨h120, hpad⟩, emp_sepConj]
  have hbs := pack_boxSlice_raw (block := block) (smPtr + 0x28#64) bp sm.serialized h16 h63 hne hbnd
  rw [show (smPtr + 0x28#64) + 8#64 = smPtr + 0x30#64 by bv_omega] at hbs; sep_rw [hbs]; sep_perm

/-! ## 1. Prologue, Clones, `PublicKey::serialize` × 2, & `outBuf` Reserve (`+0x020 .. +0x25c`) -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 350000 in
private theorem pksm_new_kyber_020_to_0e0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr : BitVec 64) (regId spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (physAvail slotsAvail stackRem : Nat) (rb r0 : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp16 : (rb.sp - 368#64).toNat % 16 = 0) (hmalloc_rem : m.mallocStackNeed ≤ stackRem)
    (hkp_req : optKyberLen kyberOpt ≤ MAX_MALLOC_REQ)
    (hpa_kp : optKyberClonePhys kyberOpt ≤ physAvail) (hsa_kp : optKyberCloneSlots kyberOpt ≤ slotsAvail)
    (hreg : rb.x1.truncate 32 = regId) (hspk : rb.x4.truncate 32 = spkId)
    (hr_sp : r0.sp = rb.sp - 368#64) (hr_fp : r0.x29 = (rb.sp - 368#64) + 272#64)
    (hr_0 : r0.x0 = rb.x0) (hr_1 : r0.x1 = rb.x1) (hr_2 : r0.x2 = rb.x2)
    (hr_3 : r0.x3 = rb.x3) (hr_4 : r0.x4 = rb.x4) (hr_5 : r0.x5 = kyberOptPtr)
    (hr_6 : r0.x6 = baseKeyPtr) (hr_7 : r0.x7 = ikPtr) (hr_8 : r0.x8 = sretPtr)
    (hsimd0 : Simd8Eq r0 rb) :
    let sp := rb.sp - 368#64
    Carbon.ReachesAt onExit (pl.atomAddr pksmNewAtom.id + 0x020#64) (pl.atomAddr pksmNewAtom.id + 0x0e0#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow sp stackRem ∗
        ptsToU64 rb.sp .full smPtr ∗ OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt ∗
        ptsToUninit (sp + 44#64) 4 ∗ ptsToUninit (sp + 48#64) 8 ∗ ptsToUninit (sp + 56#64) 8 ∗
        ptsToUninit (sp + 64#64) 8 ∗ ptsToUninit (sp + 72#64) 4 ∗ ptsToUninit (sp + 76#64) 4 ∗
        ptsToUninit (sp + 80#64) 8 ∗ ptsToUninit (sp + 88#64) 8 ∗ m.Heap physAvail slotsAvail)
      (∃ₛ r1 : MachineRegs, ∃ₛ kpClonePtr : BitVec 64, ∃ₛ kpIdWord : BitVec 32,
        ⌜r1.sp = sp ∧ r1.x29 = sp + 272#64 ∧ r1.x6 = baseKeyPtr ∧ r1.x19 = optKyberX19 kyberOpt ∧
          r1.x21 = spkId.zeroExtend 64 ∧ r1.x22 = ikPtr ∧ r1.x23 = regId.zeroExtend 64 ∧
          r1.x25 = (rb.x3.truncate 32).zeroExtend 64 ∧ r1.x26 = (rb.x0.truncate 32).zeroExtend 64 ∧
          Simd8Eq r1 rb⌝ ∗
        ctx ∗ regsOwn r1 ∗ StackBelow sp stackRem ∗
        ptsToU64 rb.sp .full smPtr ∗ OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt ∗
        OptKyberCloneParts m.Block kpClonePtr kpIdWord kyberOpt ∗
        ptsToU32 (sp + 44#64) .full kpIdWord ∗ ptsToU64 (sp + 48#64) .full kpClonePtr ∗
        ptsToUninit (sp + 56#64) 8 ∗ ptsToU64 (sp + 64#64) .full sretPtr ∗
        ptsToU32 (sp + 72#64) .full (optKyberTag kyberOpt) ∗
        ptsToU32 (sp + 76#64) .full (rb.x2.truncate 32) ∗
        ptsToU64 (sp + 80#64) .full smPtr ∗ ptsToU64 (sp + 88#64) .full kyberOptPtr ∗
        m.Heap (physAvail - optKyberClonePhys kyberOpt) (slotsAvail - optKyberCloneSlots kyberOpt)) := by
  intro sp
  have hcode : ctx ⊢ CodeAtomLoaded pksmNewAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v094 := hpl.no_veneers pksmNewAtom.id 0x094; have v0a4 := hpl.no_veneers pksmNewAtom.id 0x0a4
  have v0b8 := hpl.no_veneers pksmNewAtom.id 0x0b8
  have hr0 : r0 = { r0 with
      sp := sp, x29 := sp + 272#64, x0 := rb.x0, x1 := rb.x1, x2 := rb.x2,
      x3 := rb.x3, x4 := rb.x4, x5 := kyberOptPtr, x6 := baseKeyPtr, x7 := ikPtr, x8 := sretPtr } := by
    cases r0; dsimp only [sp] at *
    subst hr_sp hr_fp hr_0 hr_1 hr_2 hr_3 hr_4 hr_5 hr_6 hr_7 hr_8; rfl
  conv in (regsOwn r0) => rw [hr0]
  have hsp368 : sp + 368#64 = rb.sp := BitVec.sub_add_cancel rb.sp 368#64
  dsimp only [Carbon.ReachesAt]; conv in (ptsToU64 rb.sp .full smPtr) => rw [← hsp368]
  cases kyberOpt with
  | none =>
    dsimp only [optKyberX19, optKyberTag, OptKyberCloneParts, optKyberClonePhys, optKyberCloneSlots]
    conv => arg 3; dsimp only [OptKyberPayloadOwn, ptsToU64, ptsToU32]
    sym_open_inv as ⟨tail16, hky24, htail16⟩
    refine reaches_mat_uninit (sp + 44#64) 4 (by sep_cancel; exact Entails.rfl) fun pad4 hpad4 => ?_
    refine reaches_mat_uninit (sp + 48#64) 8 (by sep_cancel; exact Entails.rfl) fun pad8 hpad8 => ?_
    rw [leBytes32_of_len4 hpad4, leBytes64_of_len8 hpad8]; dsimp only [ptsToU32, ptsToU64]
    sym_steps to 0x04c; sym_branch; sym_steps to 0x0e0
    have hpack_none : (ptsTo kyberOptPtr .full (leBytes64 0#64) ∗ ptsTo (kyberOptPtr + 8#64) .full tail16) ⊢
        OptKyberPayloadOwn m.Block kyberOptPtr .full none := by
      dsimp only [OptKyberPayloadOwn, ptsToU64]; refine Entails.trans ?_ (sepExists_intro _ tail16)
      rw [pure_eq_emp ⟨hky24, htail16⟩, emp_sepConj]; exact Entails.rfl
    sep_rw [hpack_none]; apply with_regs; intro rEnd
    refine reachesAt_ex2 rEnd (word64OfBytesLE pad8 0) (word32OfBytesLE pad4 0) ?_ ?_
    · refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_, ?_, hsimd0⟩ <;>
        simp only [rEnd, mov_w_reg, trunc32_zext64, hspk, hreg]
    · simp only [Nat.sub_zero, hsp368]; sep_frame
  | some kp =>
    dsimp only [optKyberX19, optKyberTag, OptKyberCloneParts, optKyberClonePhys, optKyberCloneSlots,
      optKyberLen] at hkp_req hpa_kp hsa_kp ⊢
    conv => arg 3; dsimp only [OptKyberPayloadOwn, RustBoxSliceOwn, ptsToU64, ptsToU32]
    sym_open_inv as ⟨pad4, kpBufPtr, hky24, hpad4, _, hkp63, hkpBufNe, hkpBufBnd⟩
    sym_steps to 0x04c; sym_branch hcbz20
    · exfalso; simp [hkpBufNe] at hcbz20
    · sym_steps to 0x058; sym_branch htbz
      · sym_steps to 0x084
        by_cases hkp0 : kp.ciphertext.length = 0
        · have hkpNil : kp.ciphertext = [] := List.eq_nil_of_length_eq_zero hkp0
          simp only [vecU8ClonePhysCost, vecU8CloneSlotsCost, hkp0, ↓reduceIte] at hpa_kp hsa_kp ⊢
          sym_branch; sym_steps to 0x0e0
          have hpack_some := pack_optKyber_some (block := m.Block) kyberOptPtr kpBufPtr kp pad4
            hky24 hpad4 hkp63 hkpBufNe hkpBufBnd
          simp only [hkp0, ↓reduceIte, emp_sepConj] at hpack_some; sep_rw [hpack_some]
          dsimp only [ptsToU64, ptsToU32]; apply with_regs; intro rEnd
          refine reachesAt_ex2 rEnd 1#64 kp.preKeyId ?_ ?_
          · refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, ?_, ?_, ?_, hsimd0⟩ <;>
              simp only [rEnd, mov_w_reg, trunc32_zext64, hspk, hreg]
          · rw [← emp_sepConj (ctx ∗ _), hkpNil]; sep_rw [clonedVecParts_empty m.Block]
            simp only [hsp368]; sep_frame
        · simp only [vecU8ClonePhysCost, vecU8CloneSlotsCost, hkp0, ↓reduceIte] at hpa_kp hsa_kp ⊢
          sym_branch hcbz19
          · exfalso; exact hkp0 ((ofNat64_eq_zero_iff (Nat.lt_trans hkp63 (by decide))).mp hcbz19)
          · sym_steps to 0x094; sym_call (rt.rust_no_alloc_shim_ok (onExit := onExit) hrt)
            have hsimdA := simd_ch hcs hsimd0; sym_steps to 0x0a4
            have hpure_a := alloc_u8_pure (Nat.pos_of_ne_zero hkp0) hkp_req hpa_kp hsa_kp
            sym_call (rt.rust_alloc_ok m physAvail slotsAvail hrt hm)
            have hsimdB := simd_ch hcs hsimdA
            sym_open_inv as ⟨hkpAllocNe, _, _, hkpAllocBnd⟩
            rw [ofNat64_toNat (Nat.lt_trans hkp63 (by decide))] at hkpAllocBnd ⊢
            sym_branch hoom
            · exfalso; simp [hkpAllocNe] at hoom
            · sym_steps to 0x0b8
              have hpure_mc := memcpy_u8_pure hkp_req hkpAllocBnd hkpBufBnd
              sym_call (memcpy_in_rt .full kp.ciphertext hpl hrt)
              have hsimdC := simd_ch hcs hsimdB
              sym_open_inv as ⟨_⟩; sym_steps to 0x0e0
              refine reaches_forget_ptsTo (sp + 56#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
              have hpack_some := pack_optKyber_some (block := m.Block) kyberOptPtr kpBufPtr kp pad4
                hky24 hpad4 hkp63 hkpBufNe hkpBufBnd
              simp only [hkp0, ↓reduceIte] at hpack_some; sep_rw [hpack_some]
              set kpOut := _
              have hclone_ne : (ptsTo kpOut .full kp.ciphertext ∗ m.Block kpOut kp.ciphertext.length) ⊢
                  ⌜kp.preKeyId = kp.preKeyId⌝ ∗ ClonedVecParts m.Block kpOut kp.ciphertext := by
                rw [pure_eq_emp rfl, emp_sepConj]
                exact clonedVecParts_nonempty hkp0 hkp63 hkpAllocNe hkpAllocBnd
              sep_rw [hclone_ne]; dsimp only [ptsToU64, ptsToU32]; apply with_regs; intro rEnd
              refine reachesAt_ex2 rEnd kpOut kp.preKeyId ?_ ?_
              · refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_, ?_, hsimdC⟩ <;>
                  simp only [rEnd, mov_w_reg, trunc32_zext64, hreg, hspk]
              · simp only [hsp368]; sep_frame
      · exfalso; rw [getLsbD_63_false_of_lt hkp63] at htbz; simp at htbz

set_option maxRecDepth 4096 in
set_option maxHeartbeats 350000 in
private theorem pksm_new_ser_clone_0e0_to_1ac {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (baseKeyPtr ikPtr smPtr : BitVec 64) (dqBk dqIk : Dfrac) (regId spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey) (sm : SignalMessage)
    (innerAddrs : Option (List (BitVec 8))) (pa1 sa1 stackRem : Nat) (rb r1 : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp16 : (rb.sp - 368#64).toNat % 16 = 0) (hser_stk : 32 + m.mallocStackNeed ≤ stackRem)
    (hsm_req : sm.serialized.length ≤ MAX_MALLOC_REQ)
    (hpa_sm : 2 * mallocPhysCost 33 + vecU8ClonePhysCost sm.serialized ≤ pa1)
    (hsa_sm : 2 * mallocSlotsCost 33 + vecU8CloneSlotsCost sm.serialized ≤ sa1)
    (hr_sp : r1.sp = rb.sp - 368#64) (hr_fp : r1.x29 = (rb.sp - 368#64) + 272#64)
    (hr_6 : r1.x6 = baseKeyPtr) (hr_19 : r1.x19 = optKyberX19 kyberOpt)
    (hr_21 : r1.x21 = spkId.zeroExtend 64) (hr_22 : r1.x22 = ikPtr)
    (hr_23 : r1.x23 = regId.zeroExtend 64) (hr_25 : r1.x25 = (rb.x3.truncate 32).zeroExtend 64)
    (hr_26 : r1.x26 = (rb.x0.truncate 32).zeroExtend 64) (hsimd1 : Simd8Eq r1 rb) :
    let sp := rb.sp - 368#64
    let pa3 := pa1 - mallocPhysCost 33 - mallocPhysCost 33 - vecU8ClonePhysCost sm.serialized
    let sa3 := sa1 - mallocSlotsCost 33 - mallocSlotsCost 33 - vecU8CloneSlotsCost sm.serialized
    Carbon.ReachesAt onExit (pl.atomAddr pksmNewAtom.id + 0x0e0#64) (pl.atomAddr pksmNewAtom.id + 0x1ac#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow sp stackRem ∗
        PublicKeyAt baseKeyPtr dqBk baseKey ∗ IdentityKeyAt ikPtr dqIk ik ∗
        SignalMessageOwn m.Block smPtr .full sm innerAddrs ∗
        ptsToUninit (sp + 8#64) 8 ∗ ptsToUninit (sp + 24#64) 8 ∗ ptsToUninit (sp + 36#64) 8 ∗
        ptsToUninit (sp + 56#64) 8 ∗ ptsToU64 (sp + 80#64) .full smPtr ∗ m.Heap pa1 sa1)
      (∃ₛ r2 : MachineRegs, ∃ₛ bkSerPtr ikSerPtr smClonePtr : BitVec 64,
        ⌜r2.sp = sp ∧ r2.x29 = sp + 272#64 ∧ r2.x0 = ikSerPtr ∧ r2.x8 = 1#64 ∧
          r2.x19 = optKyberX19 kyberOpt ∧ r2.x22 = 33#64 ∧ r2.x23 = regId.zeroExtend 64 ∧
          r2.x24 = 33#64 ∧ r2.x25 = (rb.x3.truncate 32).zeroExtend 64 ∧ r2.x26 = smClonePtr ∧
          r2.x27 = BitVec.ofNat 64 sm.serialized.length ∧ r2.x28 = bkSerPtr ∧
          bkSerPtr ≠ 0#64 ∧ bkSerPtr.toNat + 33 ≤ 2 ^ 64 ∧
          ikSerPtr ≠ 0#64 ∧ ikSerPtr.toNat + 33 ≤ 2 ^ 64 ∧ Simd8Eq r2 rb⌝ ∗
        ctx ∗ regsOwn r2 ∗ StackBelow sp stackRem ∗
        PublicKeyAt baseKeyPtr dqBk baseKey ∗ IdentityKeyAt ikPtr dqIk ik ∗
        SignalMessageOwn m.Block smPtr .full sm innerAddrs ∗
        ptsTo bkSerPtr .full baseKey.serialize ∗ m.Block bkSerPtr 33 ∗
        ptsTo ikSerPtr .full ik.serialize ∗ m.Block ikSerPtr 33 ∗
        ClonedVecParts m.Block smClonePtr sm.serialized ∗
        ptsToU64 (sp + 8#64) .full ikPtr ∗ ptsToUninit (sp + 24#64) 8 ∗
        ptsToU32 (sp + 36#64) .full (rb.x0.truncate 32) ∗ ptsToU32 (sp + 40#64) .full spkId ∗
        ptsToU64 (sp + 56#64) .full baseKeyPtr ∗ ptsToU64 (sp + 80#64) .full smPtr ∗
        m.Heap pa3 sa3) := by
  intro sp pa3 sa3; dsimp only [pa3, sa3]
  have hcode : ctx ⊢ CodeAtomLoaded pksmNewAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v0e8 := hpl.no_veneers pksmNewAtom.id 0x0e8; have v0f8 := hpl.no_veneers pksmNewAtom.id 0x0f8
  have v158 := hpl.no_veneers pksmNewAtom.id 0x158; have v168 := hpl.no_veneers pksmNewAtom.id 0x168
  have v17c := hpl.no_veneers pksmNewAtom.id 0x17c
  have hmalloc_rem : m.mallocStackNeed ≤ stackRem := by omega
  have hr1 : r1 = { r1 with
      sp := sp, x29 := sp + 272#64, x6 := baseKeyPtr, x19 := optKyberX19 kyberOpt,
      x21 := spkId.zeroExtend 64, x22 := ikPtr, x23 := regId.zeroExtend 64,
      x25 := (rb.x3.truncate 32).zeroExtend 64, x26 := (rb.x0.truncate 32).zeroExtend 64 } := by
    cases r1; dsimp only [sp] at *
    subst hr_sp hr_fp hr_6 hr_19 hr_21 hr_22 hr_23 hr_25 hr_26; rfl
  conv in (regsOwn r1) => rw [hr1]
  dsimp only [Carbon.ReachesAt, IdentityKeyAt]; sym_steps to 0x0e8
  have hpure_bk : baseKeyPtr = baseKeyPtr ∧ mallocPhysCost 33 ≤ pa1 ∧ mallocSlotsCost 33 ≤ sa1 :=
    ⟨rfl, by omega, by omega⟩
  sym_call (public_key_serialize_sym_ok m baseKeyPtr dqBk baseKey pa1 sa1 hpl rt hcore hrt hm)
  have hsimdA := simd_ch hcs hsimd1; dsimp only [BoxSliceRegsOwn]
  rw [pubKey_serialize_len baseKey]; simp only [show ¬(33 = 0) by decide, ↓reduceIte]
  sym_open_inv as ⟨_, hbkNe, hbkBnd, hbkLenReg⟩; sym_steps to 0x0f8
  have hpure_ik : ikPtr = ikPtr ∧ mallocPhysCost 33 ≤ pa1 - mallocPhysCost 33 ∧
      mallocSlotsCost 33 ≤ sa1 - mallocSlotsCost 33 := ⟨rfl, by omega, by omega⟩
  sym_call (public_key_serialize_sym_ok m ikPtr dqIk ik.publicKey
    (pa1 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33) hpl rt hcore hrt hm)
  have hsimdB := simd_ch hcs hsimdA; dsimp only [BoxSliceRegsOwn]
  have hik_ser_eq : ik.publicKey.serialize = ik.serialize := rfl
  rw [hik_ser_eq, idKey_serialize_len ik]; simp only [show ¬(33 = 0) by decide, ↓reduceIte]
  sym_open_inv as ⟨_, hikNe, hikBnd, hikLenReg⟩
  conv => arg 3; dsimp only [SignalMessageOwn]
  sym_open_inv as ⟨smPad, hsm120, hsmPad⟩
  have hbox_sm : RustBoxSliceOwn m.Block (smPtr + 0x28#64) .full sm.serialized =
      ∃ₛ smBufPtr, ⌜(smPtr + 0x28#64).toNat + 16 ≤ 2 ^ 64 ∧ sm.serialized.length < 2 ^ 63 ∧
        smBufPtr ≠ 0#64 ∧ smBufPtr.toNat + sm.serialized.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 (smPtr + 0x28#64) .full smBufPtr ∗
        ptsToU64 (smPtr + 0x30#64) .full (BitVec.ofNat 64 sm.serialized.length) ∗
        if sm.serialized.length = 0 then emp else ptsTo smBufPtr .full sm.serialized ∗ m.Block smBufPtr sm.serialized.length := by
    dsimp only [RustBoxSliceOwn]; congr 1; funext smBufPtr
    rw [show (smPtr + 0x28#64) + 8#64 = smPtr + 0x30#64 by bv_omega]; simp only [↓reduceIte]
  rw [hbox_sm]; sym_open_inv as ⟨smBufPtr, hsmHdr16, hsm63, hsmBufNe, hsmBufBnd⟩
  dsimp only [ptsToU64, ptsToU32]; sym_steps to 0x104; sym_branch htbz
  · sym_steps to 0x130
    rw [← ptsToU32_pair_eq (sp + 36#64), show (sp + 36#64) + 4#64 = sp + 40#64 by bv_omega]
    dsimp only [ptsToU32]
    by_cases hsm0 : sm.serialized.length = 0
    · have hsmNil : sm.serialized = [] := List.eq_nil_of_length_eq_zero hsm0
      simp only [vecU8ClonePhysCost, vecU8CloneSlotsCost, hsm0, ↓reduceIte, Nat.sub_zero] at hpa_sm hsa_sm ⊢
      sym_branch; sym_steps to 0x1ac
      have hpack_sm := pack_sm_ser (block := m.Block) smPtr smBufPtr sm innerAddrs smPad
        hsm120 hsmPad hsmHdr16 hsm63 hsmBufNe hsmBufBnd
      simp only [hsm0, ↓reduceIte, emp_sepConj] at hpack_sm; sep_rw [hpack_sm]
      set bkOut := _; set ikOut := _
      apply with_regs; intro rEnd
      refine reachesAt_ex3 rEnd bkOut ikOut 1#64 ?_ ?_
      · refine ⟨rfl, rfl, rfl, rfl, rfl, hikLenReg, rfl, hbkLenReg, rfl, rfl, ?_, rfl,
          hbkNe, hbkBnd, hikNe, hikBnd, hsimdB⟩
        simp [rEnd]
      · rw [← emp_sepConj (ctx ∗ _), hsmNil]; sep_rw [clonedVecParts_empty m.Block]; sep_frame
    · simp only [vecU8ClonePhysCost, vecU8CloneSlotsCost, hsm0, ↓reduceIte] at hpa_sm hsa_sm ⊢
      sym_branch hcbz27
      · exfalso; exact hsm0 ((ofNat64_eq_zero_iff (Nat.lt_trans hsm63 (by decide))).mp hcbz27)
      · sym_steps to 0x158; sym_call (rt.rust_no_alloc_shim_ok (onExit := onExit) hrt)
        have hsimdC := simd_ch hcs hsimdB; sym_steps to 0x168
        have hpure_a := alloc_u8_pure (pa := pa1 - mallocPhysCost 33 - mallocPhysCost 33)
          (sa := sa1 - mallocSlotsCost 33 - mallocSlotsCost 33)
          (Nat.pos_of_ne_zero hsm0) hsm_req (by omega) (by omega)
        sym_call (rt.rust_alloc_ok m (pa1 - mallocPhysCost 33 - mallocPhysCost 33)
          (sa1 - mallocSlotsCost 33 - mallocSlotsCost 33) hrt hm)
        have hsimdD := simd_ch hcs hsimdC
        sym_open_inv as ⟨hsmAllocNe, _, _, hsmAllocBnd⟩
        rw [ofNat64_toNat (Nat.lt_trans hsm63 (by decide))] at hsmAllocBnd ⊢
        sym_branch hoom
        · exfalso; simp [hsmAllocNe] at hoom
        · sym_steps to 0x17c
          have hpure_mc := memcpy_u8_pure hsm_req hsmAllocBnd hsmBufBnd
          sym_call (memcpy_in_rt .full sm.serialized hpl hrt)
          have hsimdE := simd_ch hcs hsimdD
          sym_open_inv as ⟨_⟩; sym_steps to 0x1ac
          refine reaches_forget_ptsTo (sp + 24#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
          have hpack_sm := pack_sm_ser (block := m.Block) smPtr smBufPtr sm innerAddrs smPad
            hsm120 hsmPad hsmHdr16 hsm63 hsmBufNe hsmBufBnd
          simp only [hsm0, ↓reduceIte] at hpack_sm; sep_rw [hpack_sm]
          set smOut := _; set bkOut := _; set ikOut := _
          sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := smOut)
            hsm0 hsm63 hsmAllocNe hsmAllocBnd]
          apply with_regs; intro rEnd
          refine reachesAt_ex3 rEnd bkOut ikOut smOut ?_ ?_
          · refine ⟨rfl, rfl, rfl, rfl, rfl, hikLenReg, ?_, hbkLenReg, ?_, rfl, rfl, rfl,
              hbkNe, hbkBnd, hikNe, hikBnd, hsimdE⟩ <;>
              simp only [rEnd, mov_w_reg, trunc32_zext64]
          · sep_frame
  · exfalso; rw [getLsbD_63_false_of_lt hsm63] at htbz; simp at htbz

set_option maxRecDepth 4096 in
set_option maxHeartbeats 350000 in
private theorem pksm_new_hdr_alloc_1ac_to_25c {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (bkSerPtr ikSerPtr smClonePtr kpClonePtr : BitVec 64) (ver : BitVec 8)
    (regId spkId kpIdWord : BitVec 32) (opkId : Option (BitVec 32))
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey) (sm : SignalMessage)
    (pa3 sa3 stackRem : Nat) (rb r2 : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp16 : (rb.sp - 368#64).toNat % 16 = 0) (h368 : 368 ≤ rb.sp.toNat)
    (hsp_arg8 : rb.sp.toNat + 8 ≤ 2 ^ 64)
    (hrem16 : 16 ≤ stackRem) (hmalloc_rem : m.mallocStackNeed ≤ stackRem)
    (hbnd : PksmNewBounded kyberOpt sm)
    (hpa_cap : mallocPhysCost (1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length) ≤ pa3)
    (hsa_cap : mallocSlotsCost (1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length) ≤ sa3)
    (hver : rb.x0.truncate 8 = ver) (hopk : OptPreKeyRegs rb.x2 rb.x3 opkId)
    (hkpId : OptKyberIdEq kpIdWord kyberOpt)
    (hr_sp : r2.sp = rb.sp - 368#64) (hr_fp : r2.x29 = (rb.sp - 368#64) + 272#64)
    (hr_0 : r2.x0 = ikSerPtr) (hr_8 : r2.x8 = 1#64) (hr_19 : r2.x19 = optKyberX19 kyberOpt)
    (hr_22 : r2.x22 = 33#64) (hr_23 : r2.x23 = regId.zeroExtend 64) (hr_24 : r2.x24 = 33#64)
    (hr_25 : r2.x25 = (rb.x3.truncate 32).zeroExtend 64) (hr_26 : r2.x26 = smClonePtr)
    (hr_27 : r2.x27 = BitVec.ofNat 64 sm.serialized.length) (hr_28 : r2.x28 = bkSerPtr)
    (hsimd2 : Simd8Eq r2 rb) :
    let sp := rb.sp - 368#64
    let pm := pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm
    let cap := 1 + pm.encode.length
    Carbon.ReachesAt onExit (pl.atomAddr pksmNewAtom.id + 0x1ac#64) (pl.atomAddr pksmNewAtom.id + 0x25c#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow sp stackRem ∗
        ptsToUninit sp 8 ∗ ptsToUninit (sp + 16#64) 8 ∗ ptsToUninit (sp + 24#64) 8 ∗
        ptsToU32 (sp + 36#64) .full (rb.x0.truncate 32) ∗ ptsToU32 (sp + 40#64) .full spkId ∗
        ptsToU32 (sp + 44#64) .full kpIdWord ∗ ptsToU64 (sp + 48#64) .full kpClonePtr ∗
        ptsToU32 (sp + 72#64) .full (optKyberTag kyberOpt) ∗
        ptsToU32 (sp + 76#64) .full (rb.x2.truncate 32) ∗
        ptsToUninit (sp + 96#64) 16 ∗ ptsToUninit (sp + 112#64) 16 ∗
        ptsToUninit (sp + 128#64) 16 ∗ ptsToUninit (sp + 144#64) 16 ∗
        ptsToUninit (sp + 160#64) 16 ∗ ptsToUninit (sp + 176#64) 16 ∗
        ptsToUninit (sp + 192#64) 8 ∗ ptsToUninit (sp + 200#64) 8 ∗
        ptsToUninit (sp + 208#64) 8 ∗ ptsToUninit (sp + 216#64) 8 ∗
        ptsToUninit (sp + 224#64) 16 ∗ ptsToUninit (sp + 240#64) 8 ∗ m.Heap pa3 sa3)
      (∃ₛ r3 : MachineRegs, ∃ₛ outBuf : BitVec 64,
        ⌜r3.sp = sp ∧ r3.x29 = sp + 272#64 ∧ r3.x19 = optKyberX19 kyberOpt ∧
          r3.x20 = (rb.x2.truncate 32).zeroExtend 64 ∧ r3.x21 = spkId.zeroExtend 64 ∧
          r3.x22 = 33#64 ∧ r3.x24 = 33#64 ∧ r3.x25 = (rb.x3.truncate 32).zeroExtend 64 ∧
          r3.x27 = BitVec.ofNat 64 sm.serialized.length ∧ r3.x28 = bkSerPtr ∧
          outBuf ≠ 0#64 ∧ outBuf.toNat + cap ≤ 2 ^ 64 ∧ Simd8Eq r3 rb⌝ ∗
        ctx ∗ regsOwn r3 ∗ StackBelow sp stackRem ∗
        VecU8CapOwn (sp + 224#64) outBuf cap [versionByte ver] ∗ m.Block outBuf cap ∗
        ptsToU64 sp .full smClonePtr ∗ ptsToU64 (sp + 16#64) .full ikSerPtr ∗
        ptsToU32 (sp + 24#64) .full regId ∗ ptsToUninit (sp + 28#64) 4 ∗
        ptsToU32 (sp + 36#64) .full (rb.x0.truncate 32) ∗ ptsToU32 (sp + 40#64) .full spkId ∗
        ptsToU32 (sp + 44#64) .full kpIdWord ∗ ptsToU64 (sp + 48#64) .full kpClonePtr ∗
        ptsToU32 (sp + 72#64) .full (optKyberTag kyberOpt) ∗
        ptsToU32 (sp + 76#64) .full (rb.x2.truncate 32) ∗ ptsToUninit (sp + 96#64) 128 ∗
        m.Heap (pa3 - mallocPhysCost cap) (sa3 - mallocSlotsCost cap)) := by
  intro sp pm cap
  have hcode : ctx ⊢ CodeAtomLoaded pksmNewAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v1f0 := hpl.no_veneers pksmNewAtom.id 0x1f0; have v214 := hpl.no_veneers pksmNewAtom.id 0x214
  have v224 := hpl.no_veneers pksmNewAtom.id 0x224; have v24c := hpl.no_veneers pksmNewAtom.id 0x24c
  have hcap_max := pksmProtoMsg_encode_len_bound regId opkId spkId kyberOpt baseKey ik sm hbnd
  have hmax63 := max_malloc_req_lt_pow63
  have hcap63 : cap < 2 ^ 63 := by dsimp only [cap, pm]; omega
  have hsm63 : sm.serialized.length < 2 ^ 63 := by dsimp only [PksmNewBounded] at hbnd; omega
  have hkp63 : optKyberLen kyberOpt < 2 ^ 63 := by dsimp only [PksmNewBounded] at hbnd; omega
  have hr2 : r2 = { r2 with
      sp := sp, x29 := sp + 272#64, x0 := ikSerPtr, x8 := 1#64, x19 := optKyberX19 kyberOpt,
      x22 := 33#64, x23 := regId.zeroExtend 64, x24 := 33#64,
      x25 := (rb.x3.truncate 32).zeroExtend 64, x26 := smClonePtr,
      x27 := BitVec.ofNat 64 sm.serialized.length, x28 := bkSerPtr } := by
    cases r2; dsimp only [sp] at *
    subst hr_sp hr_fp hr_0 hr_8 hr_19 hr_22 hr_23 hr_24 hr_25 hr_26 hr_27 hr_28; rfl
  conv in (regsOwn r2) => rw [hr2]
  dsimp only [Carbon.ReachesAt]
  have hp72 : (ptsToU32 (sp + 72#64) .full (optKyberTag kyberOpt) ∗
      ptsToU32 (sp + 76#64) .full (rb.x2.truncate 32)) =
      ptsTo (sp + 72#64) .full (leBytes32 (optKyberTag kyberOpt) ++ leBytes32 (rb.x2.truncate 32)) := by
    have h := ptsToU32_pair_eq (sp + 72#64) (optKyberTag kyberOpt) (rb.x2.truncate 32)
    rwa [show (sp + 72#64) + 4#64 = sp + 76#64 by bv_omega] at h
  sep_rw [Entails.of_eq hp72]
  rw [ptsToUninit_add (addr := sp + 24#64) (m := 4) (n := 4) (by decide),
      show (sp + 24#64) + 4#64 = sp + 28#64 by bv_omega]
  dsimp only [ptsToU64, ptsToU32]; sym_steps to 0x1f0
  have hpack_hdr := pack_protoWireHdr (sp + 96#64) bkSerPtr ikSerPtr smClonePtr kpClonePtr
    rb.x2 rb.x3 sm.serialized.length regId spkId kpIdWord opkId kyberOpt
    (by dsimp only [sp]; bv_omega) hsm63 hkp63 hopk (by cases kyberOpt <;> exact hkpId)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_hdr; sep_rw [hpack_hdr]
  set hdr := pksmWireHdr bkSerPtr ikSerPtr smClonePtr kpClonePtr sm.serialized.length regId opkId spkId kyberOpt
  have hlen_eq : protoWirePreKeySignalMessageEncodedLen hdr = pm.encode.length :=
    pksmWireHdr_encodedLen_eq bkSerPtr ikSerPtr smClonePtr kpClonePtr regId opkId spkId kyberOpt
      baseKey ik sm (Nat.lt_trans hsm63 (by decide)) (Nat.lt_trans hkp63 (by decide))
  have hpure_enc1 : sp + 96#64 = sp + 96#64 ∧ protoWirePreKeySignalMessageEncodedLen hdr < 2 ^ 64 :=
    ⟨rfl, by rw [hlen_eq]; omega⟩
  sym_call (wire_prekey_signal_message_encoded_len_ctx_ok (sp + 96#64) .full hdr hcodecs)
  have hsimdA := simd_ch hcs hsimd2
  sym_open_inv as ⟨hx0_enc1⟩; rw [hlen_eq] at hx0_enc1
  sym_steps to 0x1f8; rw [hx0_enc1]; sym_branch hhs
  · exfalso
    rw [ofNat64_toNat (by omega), decide_eq_true_eq] at hhs; omega
  · have hx23_cap : BitVec.ofNat 64 pm.encode.length + 1#64 = BitVec.ofNat 64 cap := by
      have h := add_ofNat64 pm.encode.length 1
      rwa [show pm.encode.length + 1 = cap by omega] at h
    rw [hx23_cap]; sym_steps to 0x1fc; sym_branch htbz
    · sym_steps to 0x214; sym_call (rt.rust_no_alloc_shim_ok (onExit := onExit) hrt)
      have hsimdB := simd_ch hcs hsimdA; sym_steps to 0x224
      have hpure_a := alloc_u8_pure (by omega) hcap_max hpa_cap hsa_cap
      sym_call (rt.rust_alloc_ok m pa3 sa3 hrt hm)
      have hsimdC := simd_ch hcs hsimdB
      sym_open_inv as ⟨houtNe, _, _, houtBnd⟩
      rw [ofNat64_toNat (Nat.lt_trans hcap63 (by decide))] at houtBnd ⊢
      sym_branch hoom
      · exfalso; simp [houtNe] at hoom
      · rw [ptsToUninit_add (addr := _) (m := 1) (n := pm.encode.length) (by omega)]
        sym_steps to 0x24c
        have hver_orr : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) |||
              BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0 <<< 4)))) = versionByte ver := by
          subst hver; unfold versionByte CryptoGames.LibsignalSession.currentVersion; ext i hi
          have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
          rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [BitVec.truncate_eq_setWidth]
        rw [hver_orr]; set outBuf := _
        have hpack_vec : (ptsTo (sp + 224#64) .full (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 outBuf) ∗
            ptsTo (sp + 240#64) .full (leBytes64 1#64) ∗ ptsTo outBuf .full [versionByte ver] ∗
            ptsToUninit (outBuf + 1#64) pm.encode.length) ⊢
            VecU8CapOwn (sp + 224#64) outBuf cap [versionByte ver] := by
          rw [← ptsToU64_pair_eq (sp + 224#64), show (sp + 224#64) + 8#64 = sp + 232#64 by bv_omega]
          dsimp only [VecU8CapOwn, ptsToU64]
          rw [show (sp + 224#64) + 16#64 = sp + 240#64 by bv_omega, List.length_singleton,
              show cap - 1 = pm.encode.length by omega,
              pure_eq_emp ⟨by dsimp only [sp]; bv_omega, by omega, by omega, hcap63, houtNe, houtBnd⟩,
              emp_sepConj]; sep_perm
        sep_rw [hpack_vec]
        sym_call (wire_prekey_signal_message_encoded_len_ctx_ok (sp + 96#64) .full hdr hcodecs)
        have hsimdD := simd_ch hcs hsimdC
        sym_open_inv as ⟨hx0_enc2⟩; rw [hlen_eq] at hx0_enc2
        sym_steps to 0x258; rw [hx0_enc2]; sym_branch hhi
        · exfalso
          have hlt_max : pm.encode.length ≤ 0x7ffffffffffffffe := by dsimp only [cap] at hcap63; omega
          simp at hhi; omega
        · refine reaches_forget_protoWireHdr (sp + 96#64) hdr (by sep_cancel; exact Entails.rfl) ?_
          sep_rw [Entails.of_eq hp72.symm]; dsimp only [ptsToU32]
          apply with_regs; intro rEnd
          refine reachesAt_ex1 rEnd outBuf ?_ ?_
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, houtNe, houtBnd, hsimdD⟩
          · sep_frame
    · exfalso; rw [getLsbD_63_false_of_lt hcap63] at htbz; simp at htbz

/-! ## 2. Public `PreKeySignalMessage::new` Theorems (`pksm_new_atom_ok`, `pksm_new_sym_ok`) -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 350000 in
/-- Full `0-sorry` verification of `P033` `PreKeySignalMessage::new` at `pksmNewAtom`,
discharging `CodecsPksm1.pksmNewSpec` (`rfl`-identical to `Cli.ExtDepsProtocol1.pksmNewSpec`). -/
theorem pksm_new_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr : BitVec 64) (dqBk dqIk : Dfrac) (ver : BitVec 8)
    (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey) (sm : SignalMessage)
    (innerAddrs : Option (List (BitVec 8))) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hbnd : PksmNewBounded kyberOpt sm)
    (hphys_cost : pksmNewPhysCost regId opkId spkId kyberOpt baseKey ik sm ≤ physNeed)
    (hslots_cost : pksmNewSlotsCost regId opkId spkId kyberOpt baseKey ik sm ≤ slotsNeed)
    (hstk : pksmNewStackNeed m ≤ stackNeed) :
    AbiCallOk onExit (pl.atomAddr pksmNewAtom.id) ctx
      (pksmNewSpec m.Heap m.Block pksmBuild sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk
        ver regId opkId spkId kyberOpt baseKey ik sm innerAddrs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmNewAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hstk_max : Nat.max 48 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤ stackNeed - 368 := by
    dsimp only [pksmNewStackNeed] at hstk; omega
  have hrem48 : 48 ≤ stackNeed - 368 := Nat.le_trans (Nat.le_max_left _ _) hstk_max
  have hser_stk : 32 + m.mallocStackNeed ≤ stackNeed - 368 :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hstk_max)
  have hfree_stk : m.freeStackNeed ≤ stackNeed - 368 :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hstk_max)
  have hcap_max := pksmProtoMsg_encode_len_bound regId opkId spkId kyberOpt baseKey ik sm hbnd
  have hcap63 : 1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length < 2 ^ 63 :=
    Nat.lt_of_le_of_lt hcap_max max_malloc_req_lt_pow63
  have hkp_req : optKyberLen kyberOpt ≤ MAX_MALLOC_REQ := by dsimp only [PksmNewBounded] at hbnd; omega
  have hsm_req : sm.serialized.length ≤ MAX_MALLOC_REQ := by dsimp only [PksmNewBounded] at hbnd; omega
  have hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (VerifiedLibraries.MuslRust.memcpyUninitSpec dq srcBs) := fun dq srcBs => memcpy_in_rt dq srcBs hpl hrt
  apply AbiCallOk.of_exact_stack; intro rb hsp0; dsimp only [pksmNewSpec]
  sym_open_inv as ⟨hx8, hver, hreg, hopk_pre, hspk, hx5, hx6, hx7, hsp_arg8, _, hsret248, hphys, hslots⟩
  subst hx8 hx5 hx6 hx7
  have hcost_pa := Nat.le_trans hphys_cost hphys; have hcost_sa := Nat.le_trans hslots_cost hslots
  sym_stack_alloc 368; have h368_sp : 368 ≤ rb.sp.toNat := by omega
  have hsp16 : (rb.sp - 368#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h368_sp)]
    change (rb.sp.toNat - 368) % 16 = 0; omega
  stack_frame split (rb.sp - 368#64)
    [8, 8, 8, 8, 4, 8, 4, 8, 8, 8, 4, 4, 8, 8, 16, 16, 16, 16, 16, 16,
     8, 8, 8, 8, 16, 8, 24, 16, 16, 16, 16, 16, 16]
  sym_steps to 0x020
  have hsave_pack :
      (ptsTo ((rb.sp - 368#64) + 272#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
       ptsTo ((rb.sp - 368#64) + 288#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
       ptsTo ((rb.sp - 368#64) + 304#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
       ptsTo ((rb.sp - 368#64) + 320#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
       ptsTo ((rb.sp - 368#64) + 336#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
       ptsTo ((rb.sp - 368#64) + 352#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)) ⊢
      PksmNewSavedArea (rb.sp - 368#64) rb := Entails.rfl
  sep_rw [hsave_pack]
  have hopk_rb : OptPreKeyRegs rb.x2 rb.x3 opkId := by cases opkId <;> exact hopk_pre
  have hopk_zext : OptPreKeyRegs ((rb.x2.truncate 32).zeroExtend 64)
      ((rb.x3.truncate 32).zeroExtend 64) opkId := by
    cases opkId <;> simp only [OptPreKeyRegs, trunc32_zext64] <;> exact hopk_pre
  apply with_regs; intro r0
  refine chain_reaches
    (pksm_new_kyber_020_to_0e0 m rb.x8 rb.x5 rb.x6 rb.x7 smPtr regId spkId kyberOpt
      physAvail slotsAvail (stackNeed - 368) rb r0 hpl rt hcodecs hrt hm hsp16 (by omega) hkp_req
      (by dsimp only [pksmNewPhysCost] at hcost_pa; omega)
      (by dsimp only [pksmNewSlotsCost] at hcost_sa; omega)
      hreg hspk rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simd8_init rb))
    (by sep_cancel; exact Entails.rfl) ?_
  sym_open_inv as ⟨r1, kpClonePtr, kpIdWord,
    hr1_sp, hr1_fp, hr1_6, hr1_19, hr1_21, hr1_22, hr1_23, hr1_25, hr1_26, hsimd1⟩
  sep_rw [extract_kpId m.Block kpClonePtr kpIdWord kyberOpt]; sym_open_inv as ⟨hkpId⟩
  refine chain_reaches
    (pksm_new_ser_clone_0e0_to_1ac m rb.x6 rb.x7 smPtr dqBk dqIk regId spkId kyberOpt
      baseKey ik sm innerAddrs (physAvail - optKyberClonePhys kyberOpt)
      (slotsAvail - optKyberCloneSlots kyberOpt) (stackNeed - 368) rb r1 hpl rt hcore hcodecs hrt hm
      hsp16 hser_stk hsm_req (by dsimp only [pksmNewPhysCost] at hcost_pa; omega)
      (by dsimp only [pksmNewSlotsCost] at hcost_sa; omega)
      hr1_sp hr1_fp hr1_6 hr1_19 hr1_21 hr1_22 hr1_23 hr1_25 hr1_26 hsimd1)
    (by sep_cancel; exact Entails.rfl) ?_
  sym_open_inv as ⟨r2, bkSerPtr, ikSerPtr, smClonePtr,
    hr2_sp, hr2_fp, hr2_0, hr2_8, hr2_19, hr2_22, hr2_23, hr2_24, hr2_25, hr2_26, hr2_27, hr2_28,
    hbkNe, hbkBnd, hikNe, hikBnd, hsimd2⟩
  refine chain_reaches
    (pksm_new_hdr_alloc_1ac_to_25c m bkSerPtr ikSerPtr smClonePtr kpClonePtr ver regId spkId
      kpIdWord opkId kyberOpt baseKey ik sm
      (physAvail - optKyberClonePhys kyberOpt - mallocPhysCost 33 - mallocPhysCost 33 -
        vecU8ClonePhysCost sm.serialized)
      (slotsAvail - optKyberCloneSlots kyberOpt - mallocSlotsCost 33 - mallocSlotsCost 33 -
        vecU8CloneSlotsCost sm.serialized)
      (stackNeed - 368) rb r2 hpl rt hcodecs hrt hm hsp16 h368_sp hsp_arg8 (by omega) (by omega) hbnd
      (by dsimp only [pksmNewPhysCost] at hcost_pa; omega)
      (by dsimp only [pksmNewSlotsCost] at hcost_sa; omega)
      hver hopk_rb hkpId hr2_sp hr2_fp hr2_0 hr2_8 hr2_19 hr2_22 hr2_23 hr2_24 hr2_25 hr2_26 hr2_27 hr2_28 hsimd2)
    (by sep_cancel; exact Entails.rfl) ?_
  sym_open_inv as ⟨r3, outBuf,
    hr3_sp, hr3_fp, hr3_19, hr3_20, hr3_21, hr3_22, hr3_24, hr3_25, hr3_27, hr3_28,
    houtNe, houtBnd, hsimd3⟩
  have henc := encode_pksm_wire_ok m prost ver regId opkId spkId kyberOpt baseKey ik sm kpIdWord
    ((rb.x2.truncate 32).zeroExtend 64) (spkId.zeroExtend 64) ((rb.x3.truncate 32).zeroExtend 64)
    outBuf rb.x6 bkSerPtr ikSerPtr smClonePtr kpClonePtr (stackNeed - 368) emp rb r3
    hpl hcodecs hmemcpy hsp16 hrem48 hcap63 hopk_zext (trunc32_zext64 spkId)
    hbkBnd hikBnd hr3_sp hr3_fp hr3_19 hr3_20 hr3_21 hr3_22 hr3_24 hr3_25 hr3_27 hr3_28 hsimd3
  refine chain_reaches henc (by simp only [sepConj_emp]; sep_cancel; exact Entails.rfl) ?_
  simp only [sepConj_emp]
  sym_open_inv as ⟨r8,
    hr8_sp, hr8_fp, hr8_8, hr8_19, hr8_20, hr8_21, hr8_22, hr8_23, hr8_24, hr8_25, hr8_26,
    hr8_27, hr8_28, _, _, hsimd8⟩
  have hver32 : (rb.x0.truncate 32).truncate 8 = ver := by
    subst hver; ext i hi; simp [BitVec.truncate_eq_setWidth]
  set pa4 := physAvail - optKyberClonePhys kyberOpt - mallocPhysCost 33 - mallocPhysCost 33 -
    vecU8ClonePhysCost sm.serialized -
    mallocPhysCost (1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length)
  set sa4 := slotsAvail - optKyberCloneSlots kyberOpt - mallocSlotsCost 33 - mallocSlotsCost 33 -
    vecU8CloneSlotsCost sm.serialized -
    mallocSlotsCost (1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length)
  refine chain_reaches
    (pksm_new_pack_sret_4c4_to_594 m rb.x8 rb.x5 rb.x6 rb.x7 smPtr outBuf bkSerPtr smClonePtr kpClonePtr
      dqBk dqIk ver (rb.x0.truncate 32) kpIdWord regId spkId opkId kyberOpt baseKey ik sm innerAddrs
      ((rb.x2.truncate 32).zeroExtend 64) (spkId.zeroExtend 64) ((rb.x3.truncate 32).zeroExtend 64)
      pa4 sa4 (stackNeed - 368) rb r8 hpl hcodecs hrt hm hsp16 hfree_stk hsret248 hcap63
      houtNe houtBnd hver32 hopk_zext (trunc32_zext64 spkId)
      hr8_sp hr8_fp hr8_8 hr8_19 hr8_20 hr8_21 hr8_22 hr8_23 hr8_24 hr8_25 hr8_26 hr8_27 hr8_28 hsimd8)
    (by sep_cancel; exact Entails.rfl) ?_
  sym_open_inv as ⟨r9, hr9_sp, hr9_fp, hr9_20, hr9_22, hr9_24, hr9_27, hr9_28, hsimd9⟩
  let restPost : SepProp :=
    PreKeySignalMessageResultOwn m.Block rb.x8 .full
      ((pksmBuild ver regId opkId spkId kyberOpt baseKey ik sm).map (·, innerAddrs)) ∗
    ptsToU64 rb.sp .full smPtr ∗ ptsToUninit rb.x5 24 ∗
    PublicKeyAt rb.x6 dqBk baseKey ∗ IdentityKeyAt rb.x7 dqIk ik ∗ ptsToUninit smPtr 120
  have hpa_post : physAvail - physNeed ≤ pa4 := by
    dsimp only [pa4]; dsimp only [pksmNewPhysCost] at hphys_cost; omega
  have hsa_post : slotsAvail - slotsNeed ≤ sa4 := by
    dsimp only [sa4]; dsimp only [pksmNewSlotsCost] at hslots_cost; omega
  refine Reaches.conseq (by dsimp only [restPost]; sep_cancel)
    (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepExists_mono fun _ => sepExists_mono fun _ =>
          sepConj_mono_right _ (by dsimp only [restPost]; sep_perm))))))
    (pksm_new_cleanup_594_to_ret m rb.x7 rb.x6 rb.x8 smPtr rb.x5 bkSerPtr ikSerPtr smClonePtr kpClonePtr
      regId (rb.x0.truncate 32) spkId kpIdWord (rb.x2.truncate 32) kyberOpt baseKey ik sm
      pa4 sa4 physAvail slotsAvail physNeed slotsNeed stackNeed restPost rb r9
      hpl hcodecs hrt hm hsp0 h368_sp hstk hbkNe hikNe hpa_post hsa_post
      hr9_sp hr9_fp hr9_20 hr9_22 hr9_24 hr9_27 hr9_28 hsimd9)

/-- Symbol-addressed `AbiCallOk` for `P033` `PreKeySignalMessage::new` at `pl.symAddr pksmNewSym`
(via `hpl.sym_20`), discharging `CodecsPksm1.pksmNewSpec`. -/
theorem pksm_new_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr : BitVec 64) (dqBk dqIk : Dfrac) (ver : BitVec 8)
    (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey) (sm : SignalMessage)
    (innerAddrs : Option (List (BitVec 8))) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hbnd : PksmNewBounded kyberOpt sm)
    (hphys_cost : pksmNewPhysCost regId opkId spkId kyberOpt baseKey ik sm ≤ physNeed)
    (hslots_cost : pksmNewSlotsCost regId opkId spkId kyberOpt baseKey ik sm ≤ slotsNeed)
    (hstk : pksmNewStackNeed m ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr pksmNewSym) ctx
      (pksmNewSpec m.Heap m.Block pksmBuild sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk
        ver regId opkId spkId kyberOpt baseKey ik sm innerAddrs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr pksmNewSym = pl.atomAddr pksmNewAtom.id from hpl.sym_20]
  exact pksm_new_atom_ok m prost sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk
    ver regId opkId spkId kyberOpt baseKey ik sm innerAddrs
    physAvail slotsAvail physNeed slotsNeed stackNeed
    hpl rt hcore hcodecs hrt hm hbnd hphys_cost hslots_cost hstk

/-- Uniform-budget corollary for `PreKeySignalMessage::new` at `pl.symAddr pksmNewSym` taking
`pksmNewPhysNeed kyberOpt sm ≤ physNeed` and `pksmNewSlotsNeed ≤ slotsNeed`. -/
theorem pksm_new_sym_need_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr : BitVec 64) (dqBk dqIk : Dfrac) (ver : BitVec 8)
    (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey) (sm : SignalMessage)
    (innerAddrs : Option (List (BitVec 8))) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hbnd : PksmNewBounded kyberOpt sm)
    (hphys_need : pksmNewPhysNeed kyberOpt sm ≤ physNeed)
    (hslots_need : pksmNewSlotsNeed ≤ slotsNeed) (hstk : pksmNewStackNeed m ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr pksmNewSym) ctx
      (pksmNewSpec m.Heap m.Block pksmBuild sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk
        ver regId opkId spkId kyberOpt baseKey ik sm innerAddrs
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  pksm_new_sym_ok m prost sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr dqBk dqIk
    ver regId opkId spkId kyberOpt baseKey ik sm innerAddrs
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl rt hcore hcodecs hrt hm hbnd
    (Nat.le_trans (pksmNewPhysCost_le_need regId opkId spkId kyberOpt baseKey ik sm hbnd) hphys_need)
    (Nat.le_trans (pksmNewSlotsCost_le_need regId opkId spkId kyberOpt baseKey ik sm) hslots_need) hstk

end LibsignalBinary.Proofs.Protocol.CodecsPksm5
