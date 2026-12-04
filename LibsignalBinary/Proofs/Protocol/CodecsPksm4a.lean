/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.SessionClone2
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a

/-!
# `PreKeySignalMessage::new` Budgets, `RelocAt` Instances, & Packers (`Protocol.CodecsPksm4a`)

Defines the pure protobuf model `pksmProtoMsg`, heap/stack budgets (`pksmNewPhysCost`,
`pksmNewPhysNeed`, `pksmNewSlotsCost`, `pksmNewSlotsNeed`, `pksmNewStackNeed`, `PksmNewBounded`),
`RelocAt` byte-relocation instances and SIMD slice recombination packers for `SignalMessageOwn`
(`120` B) and `OptKyberPayloadOwn` (`24` B), and stack header packers/reclaimers for `P033`
`PreKeySignalMessage::new` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm4a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow
  SepProp SepPersistent Entails Reaches regsOwn emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full
  sepExists sepExists_intro sepExists_elim sepExists_mono
  sepImp_intro sepImp_mp
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc emp_sepConj sepConj_mono_left sepConj_mono_right
  bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SignalMessage)
open CryptoGames.LibsignalSessionApi (KyberPayload ProtoPreKeySignalMessage)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustBoxSliceOwn OptBoxSliceOwn RustVecU8Own
  PublicKeyAt SignalMessageOwn
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_forget_ptsTo reaches_merge_uninit ptsToU64_pair_eq
  RelocAt reloc_ptsTo reloc_pure reloc_frame_r reloc_exists reloc_pair reloc_congr reloc_vecU8
  vecU8ClonePhysCost vecU8CloneSlotsCost ClonedVecParts max_malloc_req_lt_pow63
)
open LibsignalBinary.Proofs.Protocol.SessionClone2 (
  leBytes128_slice leBytes64_slice drop_take_merge
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (bytesMergeStepPhys)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen_bounds optU32FieldLen optBytesFieldLen
  WireVecSlot OptWireVecSlotAt OptU32WordAt
  ProtoWirePreKeySignalMessageHdr ProtoWirePreKeySignalMessageAt
  protoWirePreKeySignalMessageEncodedLen
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (
  OptPreKeyIdAt OptKyberPayloadOwn
  protoWirePreKeySignalMessageEncodedLen_eq
  cap_ne_len_of_lt cap_sub_len_not_lt
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  mallocPhysCost_le_stepPhys bytesMergeStepPhys_mono mallocSlotsCost_le_32
)

/-! ## 1. Pure Protobuf Model, Heap/Stack Budgets, & `encode.length` Bounds -/

@[expose] def pksmProtoMsg (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey)
    (sm : SignalMessage) : ProtoPreKeySignalMessage :=
  { registrationId := some regId
    preKeyId := opkId
    signedPreKeyId := some spkId
    kyberPreKeyId := kyberOpt.map (·.preKeyId)
    kyberCiphertext := kyberOpt.map (·.ciphertext)
    baseKey := some baseKey.serialize
    identityKey := some ik.serialize
    message := some sm.serialized }

@[expose] def optKyberLen : Option KyberPayload → Nat
  | none => 0
  | some kp => kp.ciphertext.length

@[expose] def optKyberClonePhys : Option KyberPayload → Nat
  | none => 0
  | some kp => vecU8ClonePhysCost kp.ciphertext

@[expose] def optKyberCloneSlots : Option KyberPayload → Nat
  | none => 0
  | some kp => vecU8CloneSlotsCost kp.ciphertext

@[expose] def pksmNewPhysCost (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey)
    (sm : SignalMessage) : Nat :=
  optKyberClonePhys kyberOpt +
  mallocPhysCost 33 +
  mallocPhysCost 33 +
  vecU8ClonePhysCost sm.serialized +
  mallocPhysCost (1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length)

@[expose] def pksmNewSlotsCost (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey)
    (sm : SignalMessage) : Nat :=
  optKyberCloneSlots kyberOpt +
  mallocSlotsCost 33 +
  mallocSlotsCost 33 +
  vecU8CloneSlotsCost sm.serialized +
  mallocSlotsCost (1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length)

/-- Uniform physical-memory upper bound parameterized solely by `kyberOpt` and `sm`. -/
@[expose] def pksmNewPhysNeed (kyberOpt : Option KyberPayload) (sm : SignalMessage) : Nat :=
  bytesMergeStepPhys (optKyberLen kyberOpt) +
  2 * bytesMergeStepPhys 33 +
  bytesMergeStepPhys sm.serialized.length +
  bytesMergeStepPhys (sm.serialized.length + optKyberLen kyberOpt + 256)

/-- Uniform VA-slot upper bound (`5 * 32 = 160`). -/
@[expose] def pksmNewSlotsNeed : Nat := 160

@[expose] def pksmNewStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  368 + Nat.max 48 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed)

@[expose] def PksmNewBounded (kyberOpt : Option KyberPayload) (sm : SignalMessage) : Prop :=
  sm.serialized.length + optKyberLen kyberOpt + 256 ≤ MAX_MALLOC_REQ

theorem pubKey_serialize_len (pk : PublicKey) : pk.serialize.length = 33 := by
  simp [PublicKey.serialize]

theorem idKey_serialize_len (ik : IdentityKey) : ik.serialize.length = 33 :=
  pubKey_serialize_len ik.publicKey

private theorem optU32FieldLen_le_11 (opt : Option (BitVec 32)) : optU32FieldLen opt ≤ 11 := by
  cases opt with
  | none => decide
  | some v =>
    have hb := (varintLen_bounds (v.zeroExtend 64)).2
    simp only [optU32FieldLen]; omega

private theorem optBytesFieldLen_le (opt : Option Nat) :
    optBytesFieldLen opt ≤ match opt with | none => 0 | some n => 11 + n := by
  cases opt with
  | none => decide
  | some n =>
    have hb := (varintLen_bounds (BitVec.ofNat 64 n)).2
    simp only [optBytesFieldLen]; omega

theorem pksmProtoMsg_encode_len_le (regId : BitVec 32) (opkId : Option (BitVec 32))
    (spkId : BitVec 32) (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey)
    (sm : SignalMessage) (hbnd : PksmNewBounded kyberOpt sm) :
    1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length ≤
      sm.serialized.length + optKyberLen kyberOpt + 256 := by
  have hlt63 := max_malloc_req_lt_pow63
  let pm := pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm
  let hdr : ProtoWirePreKeySignalMessageHdr :=
    { kyberCiphertext := kyberOpt.map fun kp =>
        { cap := kp.ciphertext.length, bufPtr := 1#64, len := kp.ciphertext.length }
      baseKey := some { cap := 33, bufPtr := 1#64, len := 33 }
      identityKey := some { cap := 33, bufPtr := 1#64, len := 33 }
      message := some { cap := sm.serialized.length, bufPtr := 1#64, len := sm.serialized.length }
      registrationId := some regId
      preKeyId := opkId
      signedPreKeyId := some spkId
      kyberPreKeyId := kyberOpt.map (·.preKeyId) }
  have heq : protoWirePreKeySignalMessageEncodedLen hdr = pm.encode.length := by
    refine protoWirePreKeySignalMessageEncodedLen_eq hdr pm rfl
      (by simp [hdr, pm, pksmProtoMsg, pubKey_serialize_len])
      (by simp [hdr, pm, pksmProtoMsg, idKey_serialize_len])
      (by simp [hdr, pm, pksmProtoMsg]) rfl rfl rfl
      (by cases kyberOpt <;> rfl)
      (fun v hv => by simp [pm, pksmProtoMsg] at hv; subst hv; rw [pubKey_serialize_len]; decide)
      (fun v hv => by simp [pm, pksmProtoMsg] at hv; subst hv; rw [idKey_serialize_len]; decide)
      (fun v hv => by simp [pm, pksmProtoMsg] at hv; subst hv; unfold PksmNewBounded at hbnd; omega)
      (fun v hv => by
        cases kyberOpt with
        | none => simp [pm, pksmProtoMsg] at hv
        | some kp =>
          simp [pm, pksmProtoMsg] at hv; subst hv
          dsimp only [PksmNewBounded, optKyberLen] at hbnd; omega)
  rw [← heq]
  unfold protoWirePreKeySignalMessageEncodedLen
  have h1 := optU32FieldLen_le_11 hdr.preKeyId
  have h2 := optBytesFieldLen_le (hdr.baseKey.map WireVecSlot.len)
  have h3 := optBytesFieldLen_le (hdr.identityKey.map WireVecSlot.len)
  have h4 := optBytesFieldLen_le (hdr.message.map WireVecSlot.len)
  have h5 := optU32FieldLen_le_11 hdr.registrationId
  have h6 := optU32FieldLen_le_11 hdr.signedPreKeyId
  have h7 := optU32FieldLen_le_11 hdr.kyberPreKeyId
  have h8 := optBytesFieldLen_le (hdr.kyberCiphertext.map WireVecSlot.len)
  cases kyberOpt <;>
    simp only [hdr, optKyberLen, Option.map_none, Option.map_some] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
    omega

theorem pksmProtoMsg_encode_len_bound (regId : BitVec 32) (opkId : Option (BitVec 32))
    (spkId : BitVec 32) (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey)
    (sm : SignalMessage) (hbnd : PksmNewBounded kyberOpt sm) :
    1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length ≤ MAX_MALLOC_REQ :=
  Nat.le_trans (pksmProtoMsg_encode_len_le regId opkId spkId kyberOpt baseKey ik sm hbnd) hbnd

theorem pksmNewPhysCost_le_need (regId : BitVec 32) (opkId : Option (BitVec 32))
    (spkId : BitVec 32) (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey)
    (sm : SignalMessage) (hbnd : PksmNewBounded kyberOpt sm) :
    pksmNewPhysCost regId opkId spkId kyberOpt baseKey ik sm ≤ pksmNewPhysNeed kyberOpt sm := by
  unfold pksmNewPhysCost pksmNewPhysNeed
  have hk : optKyberClonePhys kyberOpt ≤ bytesMergeStepPhys (optKyberLen kyberOpt) := by
    cases kyberOpt with
    | none => exact Nat.zero_le _
    | some kp =>
      dsimp only [optKyberClonePhys, optKyberLen, vecU8ClonePhysCost]
      split
      · exact Nat.zero_le _
      · exact mallocPhysCost_le_stepPhys kp.ciphertext.length
  have h33 := mallocPhysCost_le_stepPhys 33
  have hsm : vecU8ClonePhysCost sm.serialized ≤ bytesMergeStepPhys sm.serialized.length := by
    dsimp only [vecU8ClonePhysCost]
    split
    · exact Nat.zero_le _
    · exact mallocPhysCost_le_stepPhys sm.serialized.length
  have hout := Nat.le_trans (mallocPhysCost_le_stepPhys _)
    (bytesMergeStepPhys_mono (pksmProtoMsg_encode_len_le regId opkId spkId kyberOpt baseKey ik sm hbnd))
  omega

theorem pksmNewSlotsCost_le_need (regId : BitVec 32) (opkId : Option (BitVec 32))
    (spkId : BitVec 32) (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey)
    (sm : SignalMessage) :
    pksmNewSlotsCost regId opkId spkId kyberOpt baseKey ik sm ≤ pksmNewSlotsNeed := by
  unfold pksmNewSlotsCost pksmNewSlotsNeed
  have hk : optKyberCloneSlots kyberOpt ≤ 32 := by
    cases kyberOpt with
    | none => decide
    | some kp =>
      dsimp only [optKyberCloneSlots, vecU8CloneSlotsCost]
      split
      · decide
      · exact mallocSlotsCost_le_32 kp.ciphertext.length
  have h33 := mallocSlotsCost_le_32 33
  have hsm : vecU8CloneSlotsCost sm.serialized ≤ 32 := by
    dsimp only [vecU8CloneSlotsCost]
    split
    · decide
    · exact mallocSlotsCost_le_32 sm.serialized.length
  have hout := mallocSlotsCost_le_32 (1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length)
  omega

/-! ## 2. Arithmetic & Branch Helpers for `VecU8CapOwn` Encoding -/

theorem mov_w_from_zext32 (v : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| v.zeroExtend 64)) = v.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h32 : i < 32 <;> simp [BitVec.truncate_eq_setWidth, h32]

theorem add_ofNat64 (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  rw [← BitVec.ofNat_add]

theorem not_cap_beq {len cap : Nat}
    (h : (BitVec.ofNat 64 cap == BitVec.ofNat 64 len) = true)
    (hle : len + 1 ≤ cap) (hc : cap < 2 ^ 64) : False :=
  Bool.false_ne_true (cap_ne_len_of_lt hle hc ▸ h)

theorem not_cap_sub_lt {used n cap : Nat}
    (h : decide (BitVec.ofNat 64 cap - BitVec.ofNat 64 used < BitVec.ofNat 64 n) = true)
    (hle : used + n ≤ cap) (hc : cap < 2 ^ 64) : False :=
  cap_sub_len_not_lt hle hc (decide_eq_true_eq.mp h)

theorem cmn1_false_of_lt63 {n : Nat} (hlt : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 1#64 == 0#64) = false := by
  rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]
  intro heq
  have ht := congrArg BitVec.toNat heq
  have hlt64 : n < 2 ^ 64 := by omega
  have hlt64' : n + 1 < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
      show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hlt64', show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
  omega

/-! ## 3. Dealloc, Uninit, `RelocAt`, & SIMD Slice Reconstruction Helpers -/

@[expose] def freeBlockNoRefundSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

@[simp] theorem freeBlockNoRefundSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeBlockNoRefundSpec heap block ptr req pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem freeBlockNoRefundSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeBlockNoRefundSpec heap block ptr req pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dealloc_no_refund_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

private theorem pure_eq_true {P : Prop} (h : P) : (⌜P⌝ : SepProp) = ⌜True⌝ :=
  congrArg Carbon.pure (propext ⟨fun _ => trivial, fun _ => h⟩)

theorem reaches_finish_tail_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb1 : MachineRegs) (ptr : BitVec 64) (req pa sa stackCap : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : m.freeStackNeed ≤ stackCap)
    (hx30 : rb1.x30 = rb0.x30) (hcs01 : CalleeSavedPreserved rb0 rb1)
    (hpre : ptr ≠ 0#64 ∧ rb1.x0 = ptr)
    (hframe : P ⊢ ctx ∗ regsOwn rb1 ∗ StackBelow rb0.sp stackCap ∗
      ((ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa) ∗ R)) :
    Reaches onExit (pl.symAddr rustDeallocSym) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp stackCap ∗
        (R ∗ m.Heap pa sa)) := by
  have hsp1 : rb1.sp = rb0.sp := hcs01.sp_eq
  have hdealloc := dealloc_no_refund_in_runtime_ctx m ptr req pa sa hpl hrt hm
  have hcall := (hdealloc.frame R) rb1 stackCap (hsp1 ▸ hsp0) hcap
  dsimp only [AbiSpec.frame, freeBlockNoRefundSpec] at hcall
  rw [hsp1, hx30, pure_eq_true ⟨hpre.2, hpre.1⟩] at hcall
  refine Reaches.mono_pre (Entails.trans hframe (by sep_frame)) (Reaches.mono_post ?_ hcall)
  intro pc'
  refine sepConj_mono_right _ (sepExists_mono fun rb2 => ?_)
  exact pure_sepConj_elim_left fun hcs12 =>
    pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs01 hcs12) (by sep_perm)

theorem reaches_forget_vecHdr24 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (p w0 w1 w2 : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 24 ∗ R) post) : Reaches onExit pc P post := by
  have h16 : (ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) =
      ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2) := by
    dsimp only [ptsToU64]
    have h := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := leBytes64 w1) (bs2 := leBytes64 w2) (by simp)
    rw [show (leBytes64 w1).length = 8 by simp, show (p + 8#64) + 8#64 = p + 16#64 by bv_omega] at h
    exact h.symm
  have h24 : (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2)) =
      ptsTo p .full (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) := by
    dsimp only [ptsToU64]
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := leBytes64 w1 ++ leBytes64 w2) (by simp)
    rw [show (leBytes64 w0).length = 8 by simp] at h
    exact h.symm
  refine reaches_forget_ptsTo p 24 (bs := leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2))
    (Entails.trans hperm ?_) (by simp) hk
  rw [h16, h24]; exact Entails.rfl

theorem reloc_hdr16 (dq : Dfrac) (w0 w1 : BitVec 64) :
    RelocAt (fun p => ptsToU64 p dq w0 ∗ ptsToU64 (p + 8#64) dq w1) dq 16 := by
  have hl : (leBytes64 w0).length = 8 := by simp
  refine reloc_congr (fun _ => rfl)
    (hl ▸ reloc_pair (reloc_ptsTo dq (leBytes64 w0)) (reloc_ptsTo dq (leBytes64 w1)))

theorem reloc_boxSlice (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs : List (BitVec 8)) :
    RelocAt (fun p => RustBoxSliceOwn block p dq bs) dq 16 := by
  dsimp only [RustBoxSliceOwn]
  refine reloc_exists fun bufPtr => ?_
  intro src dst hdst; dsimp only
  refine pure_sepConj_elim_left fun ⟨_, h63, hne, hbnd⟩ => ?_
  let H := if bs.length = 0 then emp else (ptsTo bufPtr dq bs ∗ if dq = .full then block bufPtr bs.length else emp)
  have h := reloc_frame_r H (reloc_hdr16 dq bufPtr (BitVec.ofNat 64 bs.length)) src dst hdst
  dsimp only at h
  have ha : (ptsToU64 src dq bufPtr ∗ ptsToU64 (src + 8#64) dq (BitVec.ofNat 64 bs.length) ∗ H) =
      ((ptsToU64 src dq bufPtr ∗ ptsToU64 (src + 8#64) dq (BitVec.ofNat 64 bs.length)) ∗ H) := by
    simp only [sepConj_assoc]
  rw [ha]
  refine Entails.trans h (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp ⟨hdst, h63, hne, hbnd⟩, emp_sepConj]
  exact Entails.trans (sepImp_mp _ _) (by simp only [sepConj_assoc, H]; exact Entails.rfl)

theorem reloc_optBoxSlice (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (opt : Option (List (BitVec 8))) :
    RelocAt (fun p => OptBoxSliceOwn block p dq opt) dq 16 := by
  cases opt with
  | some bs => exact reloc_boxSlice block dq bs
  | none =>
    dsimp only [OptBoxSliceOwn]
    refine reloc_exists fun tail => ?_
    intro src dst hdst; dsimp only
    refine pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_
    have hr16 : RelocAt (fun p => ptsToU64 p dq 0#64 ∗ ptsTo (p + 8#64) dq tail) dq 16 := by
      have hp := reloc_pair (reloc_ptsTo dq (leBytes64 0#64)) (reloc_ptsTo dq tail)
      rw [show (leBytes64 0#64).length = 8 by simp, hlen] at hp
      exact reloc_congr (fun _ => rfl) hp
    have h := hr16 src dst hdst
    dsimp only at h
    refine Entails.trans h (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    rw [pure_eq_emp ⟨hdst, hlen⟩, emp_sepConj]
    exact sepImp_mp _ _

theorem reloc_publicKey (dq : Dfrac) (pk : PublicKey) :
    RelocAt (fun p => PublicKeyAt p dq pk) dq 32 := by
  dsimp only [PublicKeyAt]
  refine reloc_pure ?_
  have hr := reloc_ptsTo dq pk.bytes.toList
  rwa [show pk.bytes.toList.length = 32 by simp] at hr

theorem reloc_signalMessage (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (sm : SignalMessage) (addrs : Option (List (BitVec 8))) :
    RelocAt (fun p => SignalMessageOwn block p dq sm addrs) dq 120 := by
  dsimp only [SignalMessageOwn]
  refine reloc_exists fun pad => ?_
  intro src dst hdst; dsimp only
  refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
  have h1 := reloc_pair (reloc_vecU8 block dq sm.pqRatchet) (reloc_boxSlice block dq sm.ciphertext)
  have h2 := reloc_pair h1 (reloc_boxSlice block dq sm.serialized)
  have h3 := reloc_pair h2 (reloc_publicKey dq sm.senderRatchetKey)
  have h4 := reloc_pair h3 (reloc_optBoxSlice block dq addrs)
  have h5 := reloc_pair h4 ((show (leBytes32 sm.counter).length = 4 by simp) ▸ reloc_ptsTo dq (leBytes32 sm.counter))
  have h6 := reloc_pair h5 ((show (leBytes32 sm.previousCounter).length = 4 by simp) ▸ reloc_ptsTo dq (leBytes32 sm.previousCounter))
  have h7 := reloc_pair h6 ((show ([sm.messageVersion] : List (BitVec 8)).length = 1 by rfl) ▸ reloc_ptsTo dq [sm.messageVersion])
  have h8 := reloc_pair h7 (hpad ▸ reloc_ptsTo dq pad)
  have h9 : RelocAt (fun p =>
      RustVecU8Own block p dq sm.pqRatchet ∗
      RustBoxSliceOwn block (p + 0x18#64) dq sm.ciphertext ∗
      RustBoxSliceOwn block (p + 0x28#64) dq sm.serialized ∗
      PublicKeyAt (p + 0x38#64) dq sm.senderRatchetKey ∗
      OptBoxSliceOwn block (p + 0x58#64) dq addrs ∗
      ptsToU32 (p + 0x68#64) dq sm.counter ∗
      ptsToU32 (p + 0x6c#64) dq sm.previousCounter ∗
      ptsToU8 (p + 0x70#64) dq sm.messageVersion ∗
      ptsTo (p + 0x71#64) dq pad) dq 120 := by
    refine reloc_congr (fun p => ?_) h8
    simp only [Nat.reduceAdd, sepConj_assoc]; rfl
  refine Entails.trans (h9 src dst hdst) (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp ⟨hdst, hpad⟩, emp_sepConj]
  exact sepImp_mp _ _

theorem reloc_optKyberPayload (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (opt : Option KyberPayload) :
    RelocAt (fun p => OptKyberPayloadOwn block p dq opt) dq 24 := by
  cases opt with
  | none =>
    dsimp only [OptKyberPayloadOwn]
    refine reloc_exists fun tail16 => ?_
    intro src dst hdst; dsimp only
    refine pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_
    have hr24 : RelocAt (fun p => ptsToU64 p dq 0#64 ∗ ptsTo (p + 8#64) dq tail16) dq 24 := by
      have hp := reloc_pair (reloc_ptsTo dq (leBytes64 0#64)) (reloc_ptsTo dq tail16)
      rw [show (leBytes64 0#64).length = 8 by simp, hlen] at hp
      exact reloc_congr (fun _ => rfl) hp
    have h := hr24 src dst hdst
    dsimp only at h
    refine Entails.trans h (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    rw [pure_eq_emp ⟨hdst, hlen⟩, emp_sepConj]
    exact sepImp_mp _ _
  | some kp =>
    dsimp only [OptKyberPayloadOwn]
    refine reloc_exists fun pad4 => ?_
    intro src dst hdst; dsimp only
    refine pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_
    have h1 := reloc_pair (reloc_boxSlice block dq kp.ciphertext)
      ((show (leBytes32 kp.preKeyId).length = 4 by simp) ▸ reloc_ptsTo dq (leBytes32 kp.preKeyId))
    have h2 := reloc_pair h1 (hlen ▸ reloc_ptsTo dq pad4)
    have h3 : RelocAt (fun p =>
        RustBoxSliceOwn block p dq kp.ciphertext ∗
        ptsToU32 (p + 16#64) dq kp.preKeyId ∗
        ptsTo (p + 20#64) dq pad4) dq 24 := by
      refine reloc_congr (fun p => ?_) h2
      simp only [Nat.reduceAdd, sepConj_assoc]; rfl
    refine Entails.trans (h3 src dst hdst) (sepExists_mono fun raw => sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    rw [pure_eq_emp ⟨hdst, hlen⟩, emp_sepConj]
    exact sepImp_mp _ _

theorem reconstruct_120_sm (bs : List (BitVec 8)) (p : BitVec 64) (hbs : bs.length = 120) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 16) 0) ++
        leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 16 16) 0)) ∗
     ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 32 16) 0) ++
        leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 48 16) 0)) ∗
     ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 64 16) 0) ++
        leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 80 16) 0)) ∗
     ptsTo (p + 96#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 96 16) 0)) ∗
     ptsTo (p + 112#64) .full (leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice bs 112 8) 0))) ⊢
    ptsTo p .full bs := by
  rw [leBytes128_slice bs 0 (by omega), leBytes128_slice bs 16 (by omega),
      leBytes128_slice bs 32 (by omega), leBytes128_slice bs 48 (by omega),
      leBytes128_slice bs 64 (by omega), leBytes128_slice bs 80 (by omega),
      leBytes128_slice bs 96 (by omega), leBytes64_slice bs 112 (by omega)]
  rw [drop_take_merge bs 0 16 16, drop_take_merge bs 32 16 16, drop_take_merge bs 64 16 16]
  have a1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 32) (bs2 := (bs.drop 32).take 32) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 32).length = 32 by simp [hbs], drop_take_merge bs 0 32 32] at a1
  have a2 := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 64) (bs2 := (bs.drop 64).take 32) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 64).length = 64 by simp [hbs], drop_take_merge bs 0 64 32] at a2
  have a3 := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 96) (bs2 := (bs.drop 96).take 16) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 96).length = 96 by simp [hbs], drop_take_merge bs 0 96 16] at a3
  have a4 := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 112) (bs2 := (bs.drop 112).take 8) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 112).length = 112 by simp [hbs], drop_take_merge bs 0 112 8,
      List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 120)] at a4
  simp only [Nat.reduceAdd] at a1 a2 a3 a4
  sep_rw [Entails.of_eq a1]; sep_rw [Entails.of_eq a2]; sep_rw [Entails.of_eq a3]; sep_rw [Entails.of_eq a4]
  exact Entails.rfl

theorem reconstruct_24_kyber (bs : List (BitVec 8)) (p : BitVec 64) (hbs : bs.length = 24) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 16) 0)) ∗
     ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice bs 16 8) 0))) ⊢
    ptsTo p .full bs := by
  rw [leBytes128_slice bs 0 (by omega), leBytes64_slice bs 16 (by omega)]
  have a1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 16) (bs2 := (bs.drop 16).take 8) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 16).length = 16 by simp [hbs], drop_take_merge bs 0 16 8,
      List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 24)] at a1
  exact Entails.of_eq a1

theorem reconstruct_32_pk (bs : List (BitVec 8)) (p : BitVec 64) (hbs : bs.length = 32) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 16) 0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 16 16) 0))) ⊢
    ptsTo p .full bs := by
  rw [leBytes128_slice bs 0 (by omega), leBytes128_slice bs 16 (by omega)]
  have a1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 16) (bs2 := (bs.drop 16).take 16) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 16).length = 16 by simp [hbs], drop_take_merge bs 0 16 16,
      List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 32)] at a1
  exact Entails.of_eq a1

theorem ptsToU32_pair_eq (addr : BitVec 64) (v0 v1 : BitVec 32) :
    (ptsToU32 addr .full v0 ∗ ptsToU32 (addr + 4#64) .full v1) =
      ptsTo addr .full (leBytes32 v0 ++ leBytes32 v1) := by
  dsimp only [ptsToU32]
  have h := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes32 v0) (bs2 := leBytes32 v1) (by simp)
  rw [show (leBytes32 v0).length = 4 by simp] at h
  exact h.symm

theorem pack_optPreKeyId (ptr : BitVec 64) (wTag wVal : BitVec 32) (opkId : Option (BitVec 32))
    (hbnd : ptr.toNat + 8 ≤ 2 ^ 64)
    (hopk : match opkId with | none => wTag = 0#32 | some id => wTag = 1#32 ∧ wVal = id) :
    ptsTo ptr .full (leBytes32 wTag ++ leBytes32 wVal) ⊢ OptPreKeyIdAt ptr .full opkId := by
  rw [← ptsToU32_pair_eq]
  cases opkId with
  | none =>
    subst hopk
    dsimp only [OptPreKeyIdAt, ptsToU32]
    refine Entails.trans ?_ (sepExists_intro _ (leBytes32 wVal))
    rw [pure_eq_emp ⟨hbnd, by simp⟩, emp_sepConj]; exact Entails.rfl
  | some id =>
    obtain ⟨ht, hv⟩ := hopk; subst ht hv
    dsimp only [OptPreKeyIdAt]
    rw [pure_eq_emp hbnd, emp_sepConj]; exact Entails.rfl

theorem pack_optU32WordAt (ptr : BitVec 64) (wTag wVal : BitVec 32) (opt : Option (BitVec 32))
    (hbnd : ptr.toNat + 8 ≤ 2 ^ 64)
    (hopt : match opt with | none => wTag = 0#32 | some id => wTag = 1#32 ∧ wVal = id) :
    ptsTo ptr .full (leBytes32 wTag ++ leBytes32 wVal) ⊢ OptU32WordAt ptr .full opt := by
  rw [← ptsToU32_pair_eq]
  cases opt with
  | none =>
    subst hopt
    dsimp only [OptU32WordAt, ptsToU32]
    refine Entails.trans ?_ (sepExists_intro _ (leBytes32 wVal))
    rw [pure_eq_emp ⟨hbnd, by simp⟩, emp_sepConj]; exact Entails.rfl
  | some id =>
    obtain ⟨ht, hv⟩ := hopt; subst ht hv
    dsimp only [OptU32WordAt]
    rw [pure_eq_emp hbnd, emp_sepConj]; exact Entails.rfl

theorem pack_boxSlice_nonempty {block : BitVec 64 → Nat → SepProp}
    (hdrPtr bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hhdr : hdrPtr.toNat + 16 ≤ 2 ^ 64) (hne0 : bs.length ≠ 0)
    (h63 : bs.length < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
     ptsTo bufPtr .full bs ∗ block bufPtr bs.length) ⊢
    RustBoxSliceOwn block hdrPtr .full bs := by
  rw [← ptsToU64_pair_eq]
  dsimp only [RustBoxSliceOwn]
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hne0, ↓reduceIte]
  rw [pure_eq_emp ⟨hhdr, h63, hne, hbnd⟩, emp_sepConj]
  sep_perm

theorem reaches_forget_protoWireHdr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (ptr : BitVec 64) (hdr : ProtoWirePreKeySignalMessageHdr)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ProtoWirePreKeySignalMessageAt ptr .full hdr ∗ R)
    (hk : Reaches onExit pc (ptsToUninit ptr 128 ∗ R) post) : Reaches onExit pc P post := by
  have slot_uninit : ∀ (q : BitVec 64) (o : Option WireVecSlot),
      OptWireVecSlotAt q .full o ⊢ |==> ptsToUninit q 24 := by
    intro q o; cases o with
    | none =>
      dsimp only [OptWireVecSlotAt, ptsToU64]
      refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_
      have ha := (ptsTo_append (addr := q) (dq := .full) (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail) (by simp [hlen])).symm
      rw [show (leBytes64 vecNoneNicheWord).length = 8 by simp] at ha
      rw [ha]
      have hu := ptsTo_uninit_of_full q (leBytes64 vecNoneNicheWord ++ tail)
      rwa [show (leBytes64 vecNoneNicheWord ++ tail).length = 24 by simp [hlen]] at hu
    | some s =>
      dsimp only [OptWireVecSlotAt]
      refine pure_sepConj_elim_left fun _ => ?_
      have h16 := ptsToU64_pair_eq (q + 8#64) s.bufPtr (BitVec.ofNat 64 s.len)
      rw [show (q + 8#64) + 8#64 = q + 16#64 by bv_omega] at h16
      rw [h16]
      dsimp only [ptsToU64]
      have h24 := (ptsTo_append (addr := q) (dq := .full) (bs1 := leBytes64 (BitVec.ofNat 64 s.cap))
        (bs2 := leBytes64 s.bufPtr ++ leBytes64 (BitVec.ofNat 64 s.len)) (by simp)).symm
      rw [show (leBytes64 (BitVec.ofNat 64 s.cap)).length = 8 by simp] at h24
      rw [h24]
      have hu := ptsTo_uninit_of_full q (leBytes64 (BitVec.ofNat 64 s.cap) ++ (leBytes64 s.bufPtr ++ leBytes64 (BitVec.ofNat 64 s.len)))
      rwa [show (leBytes64 (BitVec.ofNat 64 s.cap) ++ (leBytes64 s.bufPtr ++ leBytes64 (BitVec.ofNat 64 s.len))).length = 24 by simp] at hu
  have u32_uninit : ∀ (q : BitVec 64) (o : Option (BitVec 32)),
      OptU32WordAt q .full o ⊢ |==> ptsToUninit q 8 := by
    intro q o; cases o with
    | none =>
      dsimp only [OptU32WordAt, ptsToU32]
      refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_
      have ha := (ptsTo_append (addr := q) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := pad) (by simp [hlen])).symm
      rw [show (leBytes32 0#32).length = 4 by simp] at ha
      rw [ha]
      have hu := ptsTo_uninit_of_full q (leBytes32 0#32 ++ pad)
      rwa [show (leBytes32 0#32 ++ pad).length = 8 by simp [hlen]] at hu
    | some v =>
      dsimp only [OptU32WordAt]
      refine pure_sepConj_elim_left fun _ => ?_
      rw [ptsToU32_pair_eq]
      have hu := ptsTo_uninit_of_full q (leBytes32 1#32 ++ leBytes32 v)
      rwa [show (leBytes32 1#32 ++ leBytes32 v).length = 8 by simp] at hu
  refine Reaches.mono_pre hperm ?_
  dsimp only [ProtoWirePreKeySignalMessageAt]
  rw [sepConj_assoc]; refine Reaches.pure_left fun _ => ?_
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ OptWireVecSlotAt ptr .full hdr.kyberCiphertext ∗ _) (Entails.trans (sepConj_mono_left _ (slot_uninit _ _)) (bupd_frame_r _ _))) ?_
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ OptWireVecSlotAt (ptr + 0x18#64) .full hdr.baseKey ∗ _) (Entails.trans (sepConj_mono_left _ (slot_uninit _ _)) (bupd_frame_r _ _))) ?_
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ OptWireVecSlotAt (ptr + 0x30#64) .full hdr.identityKey ∗ _) (Entails.trans (sepConj_mono_left _ (slot_uninit _ _)) (bupd_frame_r _ _))) ?_
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ OptWireVecSlotAt (ptr + 0x48#64) .full hdr.message ∗ _) (Entails.trans (sepConj_mono_left _ (slot_uninit _ _)) (bupd_frame_r _ _))) ?_
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ OptU32WordAt (ptr + 0x60#64) .full hdr.registrationId ∗ _) (Entails.trans (sepConj_mono_left _ (u32_uninit _ _)) (bupd_frame_r _ _))) ?_
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ OptU32WordAt (ptr + 0x68#64) .full hdr.preKeyId ∗ _) (Entails.trans (sepConj_mono_left _ (u32_uninit _ _)) (bupd_frame_r _ _))) ?_
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ OptU32WordAt (ptr + 0x70#64) .full hdr.signedPreKeyId ∗ _) (Entails.trans (sepConj_mono_left _ (u32_uninit _ _)) (bupd_frame_r _ _))) ?_
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ OptU32WordAt (ptr + 0x78#64) .full hdr.kyberPreKeyId ∗ _) (Entails.trans (sepConj_mono_left _ (u32_uninit _ _)) (bupd_frame_r _ _))) ?_
  refine reaches_merge_uninit ptr 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 48 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 72 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 96 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 104 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 112 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 120 8 (by decide) (by sep_frame) hk

/-! ## 4. Saved Frame Envelope & Cloned Kyber Helper -/

@[expose] def PksmNewSavedArea (spF : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (spF + 272#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spF + 288#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (spF + 304#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (spF + 320#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (spF + 336#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spF + 352#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

@[expose] def OptKyberCloneParts (block : BitVec 64 → Nat → SepProp)
    (kpClonePtr : BitVec 64) (kpIdWord : BitVec 32) : Option KyberPayload → SepProp
  | none => emp
  | some kp => ⌜kpIdWord = kp.preKeyId⌝ ∗ ClonedVecParts block kpClonePtr kp.ciphertext

end LibsignalBinary.Proofs.Protocol.CodecsPksm4a
