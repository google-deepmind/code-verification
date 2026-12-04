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
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm4 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone2

/-!
# `PreKeySignalMessage::new` Output Assembly & Cleanup Epilogue (`+0x4c4..+0x608`, `Protocol.CodecsPksm5a`)

Proves shared layout/header packers and the `+0x4c4..+0x608` output-assembly and temporary-buffer
deallocation epilogue of `P033` `PreKeySignalMessage::new` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm5a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs Reaches
  CalleeSavedPreserved CodeAtomLoaded StackBelow emp regsOwn
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add
  emp_sepConj sepConj_comm sepConj_mono_right sepImp_mp
  sepExists sepExists_intro sepExists_mono pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SignalMessage versionByte currentVersion)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCodecsCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustBoxSliceOwn PublicKeyAt IdentityKeyAt SignalMessageOwn
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_mat_uninit reaches_forget_ptsTo ptsToU64_pair_eq
  ofNat64_eq_zero_iff ClonedVecParts
)
open LibsignalBinary.Proofs.Protocol.SessionClone2 (
  leBytes128_pair_of_len32 leBytes128_slice drop_take_merge
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  reachesAt_reg Simd8Eq simd_ch csp_of_keep
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  OptWireVecSlotAt ProtoWirePreKeySignalMessageHdr ProtoWirePreKeySignalMessageAt
  protoWirePreKeySignalMessageEncodedLen
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (
  pksmNewAtom OptPreKeyIdAt OptKyberPayloadOwn
  PreKeySignalMessageOwn PreKeySignalMessageResultOwn
  pksmBuild protoWirePreKeySignalMessageEncodedLen_eq
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm4a (
  pksmProtoMsg optKyberLen pksmNewStackNeed pubKey_serialize_len idKey_serialize_len
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_finish_tail_dealloc reaches_forget_vecHdr24
  reloc_signalMessage reloc_optKyberPayload reconstruct_120_sm reconstruct_24_kyber
  ptsToU32_pair_eq pack_optPreKeyId pack_optU32WordAt pack_boxSlice_nonempty
  PksmNewSavedArea OptKyberCloneParts
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm4 (
  PksmVecDoneHdr optKyberX19 optKyberTag OptPreKeyRegs
)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-! ## 1. Pure, Register, & Stack-Header Packing Helpers -/

theorem mov_w_reg (v : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| v)) =
      (v.truncate 32).zeroExtend 64 := by simp

theorem trunc32_zext64 (w : BitVec 32) : (w.zeroExtend 64).truncate 32 = w := by bv_omega

theorem version_orr_eq {w0 : BitVec 64} {ver : BitVec 8} (hver : w0.truncate 8 = ver) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 w0) <<< 4))) = versionByte ver := by
  subst hver; unfold versionByte currentVersion; ext i hi
  have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [BitVec.truncate_eq_setWidth]

theorem getLsbD_63_false_of_lt {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD_ofNat]; simp only [Nat.lt_succ_self]; exact Nat.testBit_lt_two_pow hn

theorem slt_one_of_pos {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 n) 1#64 = false := by
  simp [BitVec.slt, BitVec.toInt, BitVec.toNat_ofNat]; omega

theorem leBytes32_of_len4 {addr : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 4) :
    ptsTo addr .full bs = ptsToU32 addr .full (word32OfBytesLE bs 0) := by
  dsimp only [ptsToU32]
  rw [Carbon.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]

theorem leBytes64_of_len8 {addr : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 8) :
    ptsTo addr .full bs = ptsToU64 addr .full (word64OfBytesLE bs 0) := by
  dsimp only [ptsToU64]
  rw [Carbon.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]

theorem chain_reaches {onExit : ProcessOutcome → Prop} {pc0 pc1 : BitVec 64}
    {P A Q F : SepProp} {post : BitVec 64 → SepProp}
    (h1 : Carbon.ReachesAt onExit pc0 pc1 A Q)
    (hsplit : P ⊢ A ∗ F) (h2 : Reaches onExit pc1 (Q ∗ F) post) :
    Reaches onExit pc0 P post :=
  Reaches.mono_pre hsplit ((Carbon.ReachesAt.frame F h1).to_reaches h2)

@[expose] def pksmWireHdr (bkSerPtr ikSerPtr smClonePtr kpClonePtr : BitVec 64) (smLen : Nat)
    (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) : ProtoWirePreKeySignalMessageHdr :=
  { kyberCiphertext := kyberOpt.map fun kp => ⟨kp.ciphertext.length, kpClonePtr, kp.ciphertext.length⟩
    baseKey := some ⟨33, bkSerPtr, 33⟩, identityKey := some ⟨33, ikSerPtr, 33⟩
    message := some ⟨smLen, smClonePtr, smLen⟩, registrationId := some regId
    preKeyId := opkId, signedPreKeyId := some spkId, kyberPreKeyId := kyberOpt.map (·.preKeyId) }

theorem pksmWireHdr_encodedLen_eq (bkSerPtr ikSerPtr smClonePtr kpClonePtr : BitVec 64)
    (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey) (sm : SignalMessage)
    (hsm64 : sm.serialized.length < 2 ^ 64) (hkp64 : optKyberLen kyberOpt < 2 ^ 64) :
    protoWirePreKeySignalMessageEncodedLen
        (pksmWireHdr bkSerPtr ikSerPtr smClonePtr kpClonePtr sm.serialized.length
          regId opkId spkId kyberOpt) =
      (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length := by
  refine protoWirePreKeySignalMessageEncodedLen_eq _ _ rfl
    (by simp [pksmWireHdr, pksmProtoMsg, pubKey_serialize_len])
    (by simp [pksmWireHdr, pksmProtoMsg, idKey_serialize_len])
    rfl rfl rfl rfl (by cases kyberOpt <;> rfl)
    (by rintro _ ⟨rfl⟩; simp [pubKey_serialize_len]) (by rintro _ ⟨rfl⟩; simp [idKey_serialize_len])
    (by rintro _ ⟨rfl⟩; exact hsm64)
    (by cases kyberOpt with
        | none => simp [pksmProtoMsg]
        | some kp => simp [pksmProtoMsg, optKyberLen] at hkp64 ⊢; exact hkp64)

theorem pack_protoWireHdr (ptr bkSerPtr ikSerPtr smClonePtr kpClonePtr w20 w25 : BitVec 64)
    (smLen : Nat) (regId spkId kpIdWord : BitVec 32) (opkId : Option (BitVec 32))
    (kyberOpt : Option KyberPayload)
    (hbnd : ptr.toNat + 128 ≤ 2 ^ 64) (hsm63 : smLen < 2 ^ 63) (hkp63 : optKyberLen kyberOpt < 2 ^ 63)
    (hopk : OptPreKeyRegs w20 w25 opkId)
    (hkpId : match kyberOpt with | none => True | some kp => kpIdWord = kp.preKeyId) :
    (ptsTo ptr .full (leBytes64 (optKyberX19 kyberOpt) ++ leBytes64 kpClonePtr) ∗
     ptsTo (ptr + 16#64) .full (leBytes64 (optKyberX19 kyberOpt) ++ leBytes64 33#64) ∗
     ptsTo (ptr + 32#64) .full (leBytes64 bkSerPtr ++ leBytes64 33#64) ∗
     ptsTo (ptr + 48#64) .full (leBytes64 33#64 ++ leBytes64 ikSerPtr) ∗
     ptsTo (ptr + 64#64) .full (leBytes64 33#64 ++ leBytes64 (BitVec.ofNat 64 smLen)) ∗
     ptsTo (ptr + 80#64) .full (leBytes64 smClonePtr ++ leBytes64 (BitVec.ofNat 64 smLen)) ∗
     ptsTo (ptr + 96#64) .full (leBytes32 1#32 ++ leBytes32 regId) ∗
     ptsTo (ptr + 104#64) .full (leBytes32 (w20.truncate 32) ++ leBytes32 (w25.truncate 32)) ∗
     ptsTo (ptr + 112#64) .full (leBytes32 1#32 ++ leBytes32 spkId) ∗
     ptsTo (ptr + 120#64) .full (leBytes32 (optKyberTag kyberOpt) ++ leBytes32 kpIdWord)) ⊢
    ProtoWirePreKeySignalMessageAt ptr .full
      (pksmWireHdr bkSerPtr ikSerPtr smClonePtr kpClonePtr smLen regId opkId spkId kyberOpt) := by
  rw [← ptsToU64_pair_eq ptr, ← ptsToU64_pair_eq (ptr + 16#64), ← ptsToU64_pair_eq (ptr + 32#64),
      ← ptsToU64_pair_eq (ptr + 48#64), ← ptsToU64_pair_eq (ptr + 64#64), ← ptsToU64_pair_eq (ptr + 80#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hslot_kc : (ptsToU64 ptr .full (optKyberX19 kyberOpt) ∗ ptsToU64 (ptr + 8#64) .full kpClonePtr ∗
      ptsToU64 (ptr + 16#64) .full (optKyberX19 kyberOpt)) ⊢
      OptWireVecSlotAt ptr .full (kyberOpt.map fun kp => ⟨kp.ciphertext.length, kpClonePtr, kp.ciphertext.length⟩) := by
    cases kyberOpt with
    | none =>
      dsimp only [optKyberX19, OptWireVecSlotAt, Option.map]
      have h16 := ptsToU64_pair_eq (ptr + 8#64) kpClonePtr vecNoneNicheWord
      rw [show (ptr + 8#64) + 8#64 = ptr + 16#64 by bv_omega] at h16
      refine Entails.trans ?_ (sepExists_intro _ (leBytes64 kpClonePtr ++ leBytes64 vecNoneNicheWord))
      rw [pure_eq_emp ⟨by omega, by simp⟩, emp_sepConj, ← h16]; sep_perm
    | some kp =>
      dsimp only [optKyberX19, optKyberLen, OptWireVecSlotAt, Option.map] at hkp63 ⊢
      rw [pure_eq_emp ⟨by omega, hkp63, hkp63⟩, emp_sepConj]; sep_perm
  have hslot_bk : (ptsToU64 (ptr + 24#64) .full 33#64 ∗ ptsToU64 (ptr + 32#64) .full bkSerPtr ∗
      ptsToU64 (ptr + 40#64) .full 33#64) ⊢ OptWireVecSlotAt (ptr + 0x18#64) .full (some ⟨33, bkSerPtr, 33⟩) := by
    dsimp only [OptWireVecSlotAt]; rw [pure_eq_emp ⟨by bv_omega, by decide, by decide⟩, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hslot_ik : (ptsToU64 (ptr + 48#64) .full 33#64 ∗ ptsToU64 (ptr + 56#64) .full ikSerPtr ∗
      ptsToU64 (ptr + 64#64) .full 33#64) ⊢ OptWireVecSlotAt (ptr + 0x30#64) .full (some ⟨33, ikSerPtr, 33⟩) := by
    dsimp only [OptWireVecSlotAt]; rw [pure_eq_emp ⟨by bv_omega, by decide, by decide⟩, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hslot_sm : (ptsToU64 (ptr + 72#64) .full (BitVec.ofNat 64 smLen) ∗ ptsToU64 (ptr + 80#64) .full smClonePtr ∗
      ptsToU64 (ptr + 88#64) .full (BitVec.ofNat 64 smLen)) ⊢ OptWireVecSlotAt (ptr + 0x48#64) .full (some ⟨smLen, smClonePtr, smLen⟩) := by
    dsimp only [OptWireVecSlotAt]; rw [pure_eq_emp ⟨by bv_omega, hsm63, hsm63⟩, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hu_reg := pack_optU32WordAt (ptr + 0x60#64) 1#32 regId (some regId) (by bv_omega) ⟨rfl, rfl⟩
  have hu_opk := pack_optU32WordAt (ptr + 0x68#64) (w20.truncate 32) (w25.truncate 32) opkId
    (by bv_omega) (by cases opkId <;> exact hopk)
  have hu_spk := pack_optU32WordAt (ptr + 0x70#64) 1#32 spkId (some spkId) (by bv_omega) ⟨rfl, rfl⟩
  have hu_kpk := pack_optU32WordAt (ptr + 0x78#64) (optKyberTag kyberOpt) kpIdWord
    (kyberOpt.map (·.preKeyId)) (by bv_omega) (by cases kyberOpt with | none => rfl | some kp => exact ⟨rfl, hkpId⟩)
  dsimp only [ProtoWirePreKeySignalMessageAt, pksmWireHdr]; rw [pure_eq_emp hbnd, emp_sepConj]
  sep_rw [hslot_kc]; sep_rw [hslot_bk]; sep_rw [hslot_ik]; sep_rw [hslot_sm]
  sep_rw [hu_reg]; sep_rw [hu_opk]; sep_rw [hu_spk]; sep_rw [hu_kpk]; sep_perm

private theorem mp_wand_r (A B : SepProp) : (A ∗ (A -∗ B)) ⊢ B := by
  rw [sepConj_comm]; exact sepImp_mp A B

private theorem uninit_248_sret_split (p : BitVec 64) :
    ptsToUninit p 248 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 32 ∗ ptsToUninit (p + 64#64) 32 ∗
       ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 8 ∗ ptsToUninit (p + 120#64) 8 ∗
       ptsToUninit (p + 128#64) 16 ∗ ptsToUninit (p + 144#64) 16 ∗ ptsToUninit (p + 160#64) 8 ∗
       ptsToUninit (p + 168#64) 16 ∗ ptsToUninit (p + 184#64) 16 ∗ ptsToUninit (p + 200#64) 16 ∗
       ptsToUninit (p + 216#64) 16 ∗ ptsToUninit (p + 232#64) 8 ∗ ptsToUninit (p + 240#64) 1 ∗
       ptsToUninit (p + 241#64) 7) := by
  rw [ptsToUninit_add (addr := p) (m := 32) (n := 216) (by decide),
      ptsToUninit_add (addr := p + 32#64) (m := 32) (n := 184) (by decide),
      ptsToUninit_add (addr := p + 32#64 + 32#64) (m := 32) (n := 152) (by decide),
      ptsToUninit_add (addr := p + 32#64 + 32#64 + 32#64) (m := 16) (n := 136) (by decide),
      ptsToUninit_add (addr := p + 32#64 + 32#64 + 32#64 + 16#64) (m := 8) (n := 128) (by decide),
      ptsToUninit_add (addr := p + 32#64 + 32#64 + 32#64 + 16#64 + 8#64) (m := 8) (n := 120) (by decide),
      ptsToUninit_add (addr := p + 32#64 + 32#64 + 32#64 + 16#64 + 8#64 + 8#64) (m := 16) (n := 104) (by decide),
      ptsToUninit_add (addr := p + 32#64 + 32#64 + 32#64 + 16#64 + 8#64 + 8#64 + 16#64) (m := 16) (n := 88) (by decide),
      ptsToUninit_add (addr := p + 32#64 + 32#64 + 32#64 + 16#64 + 8#64 + 8#64 + 16#64 + 16#64) (m := 8) (n := 80) (by decide),
      ptsToUninit_add (addr := p + 32#64 + 32#64 + 32#64 + 16#64 + 8#64 + 8#64 + 16#64 + 16#64 + 8#64) (m := 16) (n := 64) (by decide),
      ptsToUninit_add (addr := p + 32#64 + 32#64 + 32#64 + 16#64 + 8#64 + 8#64 + 16#64 + 16#64 + 8#64 + 16#64) (m := 16) (n := 48) (by decide),
      ptsToUninit_add (addr := p + 32#64 + 32#64 + 32#64 + 16#64 + 8#64 + 8#64 + 16#64 + 16#64 + 8#64 + 16#64 + 16#64) (m := 16) (n := 32) (by decide),
      ptsToUninit_add (addr := p + 32#64 + 32#64 + 32#64 + 16#64 + 8#64 + 8#64 + 16#64 + 16#64 + 8#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := p + 32#64 + 32#64 + 32#64 + 16#64 + 8#64 + 8#64 + 16#64 + 16#64 + 8#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 8) (n := 8) (by decide),
      ptsToUninit_add (addr := p + 32#64 + 32#64 + 32#64 + 16#64 + 8#64 + 8#64 + 16#64 + 16#64 + 8#64 + 16#64 + 16#64 + 16#64 + 16#64 + 8#64) (m := 1) (n := 7) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem sret_ldp32_eq (bs : List (BitVec 8)) (off : Nat) (h : off + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs off 32) 0) ++
      leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs off 32) 16) =
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs off 16) 0) ++
      leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs (off + 16) 16) 0) := by
  rw [leBytes128_pair_of_len32 (by simp [Carbon.Pure.readSlice]; omega),
      leBytes128_slice bs off (by omega), leBytes128_slice bs (off + 16) (by omega),
      drop_take_merge bs off 16 16]
  rfl

private theorem stur_pair128_pk (p : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 32) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) ⊢ ptsTo p .full bs := by
  have ha := (ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes128 (word128OfBytesLE bs 0))
    (bs2 := leBytes128 (word128OfBytesLE bs 16)) (by simp)).symm
  rw [show (leBytes128 (word128OfBytesLE bs 0)).length = 16 by simp] at ha
  rw [ha, leBytes128_pair_of_len32 hbs]; exact Entails.rfl

private theorem pack_sret_248 (block : BitVec 64 → Nat → SepProp)
    (sretPtr outBuf w20 w21 w25 : BitVec 64) (ver : BitVec 8) (verWord regId spkId : BitVec 32)
    (opkId : Option (BitVec 32)) (kyberOpt : Option KyberPayload)
    (baseKey : PublicKey) (ik : IdentityKey) (sm : SignalMessage)
    (innerAddrs : Option (List (BitVec 8))) (bsSm bsKy pad7 serBs : List (BitVec 8)) (cap : Nat)
    (hser_eq : serBs = versionByte ver :: (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode)
    (hcap_eq : cap = 1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length)
    (hsret248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hbsSm : bsSm.length = 120)
    (hbsKy : bsKy.length = 24) (hpad7 : pad7.length = 7)
    (hcap63 : cap < 2 ^ 63) (houtNe : outBuf ≠ 0#64) (houtBnd : outBuf.toNat + cap ≤ 2 ^ 64)
    (hver : verWord.truncate 8 = ver) (hopk : OptPreKeyRegs w20 w25 opkId) (hw21 : w21.truncate 32 = spkId) :
    (ptsTo sretPtr .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bsSm 0 32) 0) ++
        leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bsSm 0 32) 16)) ∗
     ptsTo (sretPtr + 32#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bsSm 32 32) 0) ++
        leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bsSm 32 32) 16)) ∗
     ptsTo (sretPtr + 64#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bsSm 64 32) 0) ++
        leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bsSm 64 32) 16)) ∗
     ptsTo (sretPtr + 96#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bsSm 96 16) 0)) ∗
     ptsTo (sretPtr + 112#64) .full (leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice bsSm 112 8) 0)) ∗
     (ptsTo sretPtr .full bsSm -∗ SignalMessageOwn block sretPtr .full sm innerAddrs) ∗
     ptsTo (sretPtr + 120#64) .full (leBytes32 (w20.truncate 32) ++ leBytes32 (w25.truncate 32)) ∗
     ptsTo (sretPtr + 128#64) .full (leBytes64 outBuf ++ leBytes64 (BitVec.ofNat 64 cap)) ∗
     ptsTo outBuf .full serBs ∗ block outBuf cap ∗
     ptsTo (sretPtr + 144#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bsKy 0 16) 0)) ∗
     ptsTo (sretPtr + 160#64) .full (leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice bsKy 16 8) 0)) ∗
     (ptsTo (sretPtr + 0x90#64) .full bsKy -∗ OptKyberPayloadOwn block (sretPtr + 0x90#64) .full kyberOpt) ∗
     ptsTo (sretPtr + 168#64) .full (leBytes128 (word128OfBytesLE baseKey.bytes.toList 0)) ∗
     ptsTo (sretPtr + 184#64) .full (leBytes128 (word128OfBytesLE baseKey.bytes.toList 16)) ∗
     ptsTo (sretPtr + 200#64) .full (leBytes128 (word128OfBytesLE ik.publicKey.bytes.toList 0)) ∗
     ptsTo (sretPtr + 216#64) .full (leBytes128 (word128OfBytesLE ik.publicKey.bytes.toList 16)) ∗
     ptsTo (sretPtr + 232#64) .full (leBytes32 regId ++ leBytes32 (w21.truncate 32)) ∗
     ptsTo (sretPtr + 240#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 64 verWord)] ∗
     ptsTo (sretPtr + 241#64) .full pad7) ⊢
    PreKeySignalMessageResultOwn block sretPtr .full
      ((pksmBuild ver regId opkId spkId kyberOpt baseKey ik sm).map (·, innerAddrs)) := by
  have hser_cap : serBs.length = cap := by simp [hser_eq, hcap_eq]; omega
  have hser_ne : serBs.length ≠ 0 := by simp [hser_eq]
  rw [sret_ldp32_eq bsSm 0 (by omega), sret_ldp32_eq bsSm 32 (by omega), sret_ldp32_eq bsSm 64 (by omega)]
  sep_rw [reconstruct_120_sm bsSm sretPtr hbsSm]
  sep_rw [mp_wand_r (ptsTo sretPtr .full bsSm) (SignalMessageOwn block sretPtr .full sm innerAddrs)]
  rw [show sretPtr + 160#64 = (sretPtr + 0x90#64) + 16#64 by bv_omega,
      show sretPtr + 144#64 = sretPtr + 0x90#64 from rfl]
  sep_rw [reconstruct_24_kyber bsKy (sretPtr + 0x90#64) hbsKy]
  sep_rw [mp_wand_r (ptsTo (sretPtr + 0x90#64) .full bsKy)
    (OptKyberPayloadOwn block (sretPtr + 0x90#64) .full kyberOpt)]
  rw [show sretPtr + 184#64 = (sretPtr + 0xa8#64) + 16#64 by bv_omega,
      show sretPtr + 216#64 = (sretPtr + 0xc8#64) + 16#64 by bv_omega]
  sep_rw [stur_pair128_pk (sretPtr + 0xa8#64) baseKey.bytes.toList baseKey.bytes.toList_length]
  sep_rw [stur_pair128_pk (sretPtr + 0xc8#64) ik.publicKey.bytes.toList ik.publicKey.bytes.toList_length]
  sep_rw [pack_optPreKeyId (sretPtr + 0x78#64) (w20.truncate 32) (w25.truncate 32) opkId
    (by bv_omega) (by cases opkId <;> exact hopk)]
  have hbox := pack_boxSlice_nonempty (block := block) (hdrPtr := sretPtr + 0x80#64)
    (bufPtr := outBuf) (bs := serBs)
    (by bv_omega) hser_ne (by rw [hser_cap]; exact hcap63) houtNe (by rw [hser_cap]; exact houtBnd)
  rw [hser_cap] at hbox; sep_rw [hbox]
  rw [hw21, ← ptsToU32_pair_eq (sretPtr + 0xe8#64),
      show (sretPtr + 0xe8#64) + 4#64 = sretPtr + 0xec#64 by bv_omega]
  have hver8 : BitVec.truncate 8 (BitVec.zeroExtend 64 verWord) = ver := by
    subst hver; ext i hi; simp [BitVec.truncate_eq_setWidth]
  rw [hver8, hser_eq]
  dsimp only [pksmBuild, Except.map, PreKeySignalMessageResultOwn,
    PreKeySignalMessageOwn, PreKeySignalMessage.new, IdentityKeyAt, PublicKeyAt, ptsToU8, pksmProtoMsg]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  rw [pure_eq_emp ⟨hsret248, hpad7⟩,
      pure_eq_emp (by bv_omega : (sretPtr + 0xa8#64).toNat + 32 ≤ 2 ^ 64),
      pure_eq_emp (by bv_omega : (sretPtr + 0xc8#64).toNat + 32 ≤ 2 ^ 64)]
  simp only [emp_sepConj]; sep_perm

private theorem simd8Eq_upd {r0 r1 rb : MachineRegs} (h0 : Simd8Eq r0 rb)
    (h8 : r1.simd.v8 = r0.simd.v8 := by rfl) (h9 : r1.simd.v9 = r0.simd.v9 := by rfl)
    (h10 : r1.simd.v10 = r0.simd.v10 := by rfl) (h11 : r1.simd.v11 = r0.simd.v11 := by rfl)
    (h12 : r1.simd.v12 = r0.simd.v12 := by rfl) (h13 : r1.simd.v13 = r0.simd.v13 := by rfl)
    (h14 : r1.simd.v14 = r0.simd.v14 := by rfl) (h15 : r1.simd.v15 = r0.simd.v15 := by rfl) :
    Simd8Eq r1 rb := by
  dsimp only [Simd8Eq] at h0 ⊢; rw [h8, h9, h10, h11, h12, h13, h14, h15]; exact h0

class HasRegsOwn (S : SepProp) (r : outParam MachineRegs) : Prop where
instance instHasRegsOwnSelf (r : MachineRegs) : HasRegsOwn (regsOwn r) r := ⟨⟩
instance (priority := 100) instHasRegsOwnLeft {A B : SepProp} {r : MachineRegs} [HasRegsOwn A r] :
    HasRegsOwn (A ∗ B) r := ⟨⟩
instance (priority := 50) instHasRegsOwnRight {A B : SepProp} {r : MachineRegs} [HasRegsOwn B r] :
    HasRegsOwn (A ∗ B) r := ⟨⟩

theorem with_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Q : SepProp} {r : MachineRegs} [HasRegsOwn Q r] {post : BitVec 64 → SepProp}
    (hk : let _ := r; Reaches onExit pc Q post) : Reaches onExit pc Q post := hk

/-! ## 2. Output Assembly & Deallocation Epilogue (`+0x4c4 .. +0x608`) -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 350000 in
theorem pksm_new_pack_sret_4c4_to_594 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr outBuf bkSerPtr smClonePtr kpClonePtr : BitVec 64)
    (dqBk dqIk : Dfrac) (ver : BitVec 8) (verWord kpIdWord regId spkId : BitVec 32)
    (opkId : Option (BitVec 32)) (kyberOpt : Option KyberPayload)
    (baseKey : PublicKey) (ik : IdentityKey) (sm : SignalMessage)
    (innerAddrs : Option (List (BitVec 8)))
    (w20 w21 w25 : BitVec 64) (pa sa stackRem : Nat) (rb r8 : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp16 : (rb.sp - 368#64).toNat % 16 = 0) (hfree : m.freeStackNeed ≤ stackRem)
    (hsret248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hcap63 : 1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length < 2 ^ 63)
    (houtNe : outBuf ≠ 0#64)
    (houtBnd : outBuf.toNat + (1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length) ≤ 2 ^ 64)
    (hver : verWord.truncate 8 = ver) (hopk : OptPreKeyRegs w20 w25 opkId) (hw21 : w21.truncate 32 = spkId)
    (hr_sp : r8.sp = rb.sp - 368#64) (hr_fp : r8.x29 = (rb.sp - 368#64) + 272#64)
    (hr_8 : r8.x8 = baseKeyPtr) (hr_19 : r8.x19 = optKyberX19 kyberOpt)
    (hr_20 : r8.x20 = w20) (hr_21 : r8.x21 = w21) (hr_22 : r8.x22 = 33#64)
    (hr_23 : r8.x23 = BitVec.ofNat 64 (1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length))
    (hr_24 : r8.x24 = 33#64) (hr_25 : r8.x25 = w25)
    (hr_26 : r8.x26 = BitVec.ofNat 64 (1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length))
    (hr_27 : r8.x27 = BitVec.ofNat 64 sm.serialized.length) (hr_28 : r8.x28 = bkSerPtr)
    (hsimd8 : Simd8Eq r8 rb) :
    let sp := rb.sp - 368#64
    let pm := pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm
    let cap := 1 + pm.encode.length
    Carbon.ReachesAt onExit (pl.atomAddr pksmNewAtom.id + 0x4c4#64) (pl.atomAddr pksmNewAtom.id + 0x594#64)
      (ctx ∗ regsOwn r8 ∗ StackBelow sp stackRem ∗ ptsToUninit sretPtr 248 ∗
        SignalMessageOwn m.Block smPtr .full sm innerAddrs ∗
        OptKyberPayloadOwn m.Block kyberOptPtr .full kyberOpt ∗
        PublicKeyAt baseKeyPtr dqBk baseKey ∗ IdentityKeyAt ikPtr dqIk ik ∗
        PksmVecDoneHdr (sp + 224#64) outBuf cap ∗
        ptsTo outBuf .full (versionByte ver :: pm.encode) ∗ m.Block outBuf cap ∗
        OptKyberCloneParts m.Block kpClonePtr kpIdWord kyberOpt ∗
        ptsToU64 sp .full smClonePtr ∗ ptsToU64 (sp + 8#64) .full ikPtr ∗
        ptsToU32 (sp + 24#64) .full regId ∗ ptsToU32 (sp + 36#64) .full verWord ∗
        ptsToU64 (sp + 48#64) .full kpClonePtr ∗ ptsToU64 (sp + 64#64) .full sretPtr ∗
        ptsToU64 (sp + 80#64) .full smPtr ∗ ptsToU64 (sp + 88#64) .full kyberOptPtr ∗ m.Heap pa sa)
      (∃ₛ r9 : MachineRegs,
        ⌜r9.sp = sp ∧ r9.x29 = sp + 272#64 ∧ r9.x20 = smClonePtr ∧
          r9.x22 = 33#64 ∧ r9.x24 = 33#64 ∧
          r9.x27 = BitVec.ofNat 64 sm.serialized.length ∧ r9.x28 = bkSerPtr ∧ Simd8Eq r9 rb⌝ ∗
        ctx ∗ regsOwn r9 ∗ StackBelow sp stackRem ∗
        PreKeySignalMessageResultOwn m.Block sretPtr .full
          ((pksmBuild ver regId opkId spkId kyberOpt baseKey ik sm).map (·, innerAddrs)) ∗
        ptsToUninit smPtr 120 ∗ ptsToUninit kyberOptPtr 24 ∗
        PublicKeyAt baseKeyPtr dqBk baseKey ∗ IdentityKeyAt ikPtr dqIk ik ∗
        ptsToUninit (sp + 224#64) 24 ∗
        ptsToU64 sp .full smClonePtr ∗ ptsToU64 (sp + 8#64) .full ikPtr ∗
        ptsToU32 (sp + 24#64) .full regId ∗ ptsToU32 (sp + 36#64) .full verWord ∗
        ptsToU64 (sp + 48#64) .full kpClonePtr ∗ ptsToU64 (sp + 64#64) .full sretPtr ∗
        ptsTo (sp + 80#64) .full (leBytes64 smPtr ++ leBytes64 kyberOptPtr) ∗ m.Heap pa sa) := by
  intro sp pm cap
  have hcode : ctx ⊢ CodeAtomLoaded pksmNewAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v590 := hpl.no_veneers pksmNewAtom.id 0x590
  have hr8 : r8 = { r8 with
      sp := sp, x29 := sp + 272#64, x8 := baseKeyPtr, x19 := optKyberX19 kyberOpt,
      x20 := w20, x21 := w21, x22 := 33#64, x23 := BitVec.ofNat 64 cap,
      x24 := 33#64, x25 := w25, x26 := BitVec.ofNat 64 cap,
      x27 := BitVec.ofNat 64 sm.serialized.length, x28 := bkSerPtr } := by
    cases r8; dsimp only [sp, pm, cap] at *
    subst hr_sp hr_fp hr_8 hr_19 hr_20 hr_21 hr_22 hr_23 hr_24 hr_25 hr_26 hr_27 hr_28; rfl
  conv in (regsOwn r8) => rw [hr8]
  dsimp only [Carbon.ReachesAt, PksmVecDoneHdr]; sym_open_inv as ⟨wLenDone⟩
  have hsp232' : (sp + 224#64) + 8#64 = sp + 232#64 := by bv_omega
  have hsp240' : (sp + 224#64) + 16#64 = sp + 240#64 := by bv_omega
  rw [hsp232', hsp240']; dsimp only [ptsToU64]
  sym_steps to 0x4cc; sym_branch hls
  · refine reaches_forget_vecHdr24 (sp + 224#64) (BitVec.ofNat 64 cap) outBuf wLenDone
      (by dsimp only [ptsToU64]; rw [hsp232', hsp240']; sep_cancel; exact Entails.rfl) ?_
    have hrel_sm := reloc_signalMessage m.Block .full sm innerAddrs smPtr sretPtr (by omega)
    have hrel_ky := reloc_optKyberPayload m.Block .full kyberOpt kyberOptPtr (sretPtr + 0x90#64) (by bv_omega)
    dsimp only at hrel_sm hrel_ky; sep_rw [hrel_sm]; sep_rw [hrel_ky]
    dsimp only [IdentityKeyAt, PublicKeyAt]
    sym_open_inv as ⟨bsKy, bsSm, hbsKy, hbsSm, hbkBnd, hikBnd⟩
    rw [uninit_248_sret_split sretPtr]
    refine reaches_mat_uninit (sretPtr + 241#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_
    have hpair80 : (ptsTo (sp + 80#64) .full (leBytes64 smPtr) ∗
        ptsTo (sp + 88#64) .full (leBytes64 kyberOptPtr)) =
        ptsTo (sp + 80#64) .full (leBytes64 smPtr ++ leBytes64 kyberOptPtr) := by
      have h := ptsToU64_pair_eq (sp + 80#64) smPtr kyberOptPtr
      dsimp only [ptsToU64] at h; rwa [show (sp + 80#64) + 8#64 = sp + 88#64 by bv_omega] at h
    sep_rw [Entails.of_eq hpair80]; dsimp only [ptsToU32]
    have hbkLen32 : baseKey.bytes.toList.length = 32 := baseKey.bytes.toList_length
    have hikLen32 : ik.publicKey.bytes.toList.length = 32 := ik.publicKey.bytes.toList_length
    sym_steps to 0x580
    sep_rw [pack_sret_248 m.Block sretPtr outBuf w20 w21 w25 ver verWord regId spkId opkId
      kyberOpt baseKey ik sm innerAddrs bsSm bsKy pad7 (versionByte ver :: pm.encode) cap rfl rfl
      hsret248 hbsSm hbsKy hpad7 hcap63 houtNe houtBnd hver hopk hw21]
    refine reaches_forget_ptsTo smPtr 120 (by sep_cancel; exact Entails.rfl) hbsSm ?_
    refine reaches_forget_ptsTo kyberOptPtr 24 (by sep_cancel; exact Entails.rfl) hbsKy ?_
    have hsimd580 : Simd8Eq _ rb := simd8Eq_upd hsimd8
    cases kyberOpt with
    | none =>
      dsimp only [optKyberX19, OptKyberCloneParts]; sym_branch
      apply reachesAt_reg
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd580⟩
      · rw [pure_eq_emp hbkBnd, pure_eq_emp hikBnd]; simp only [emp_sepConj]; sep_frame
    | some kp =>
      dsimp only [optKyberX19, OptKyberCloneParts, ClonedVecParts]
      sym_open_inv as ⟨_, hkp63, hkpNe, _⟩
      by_cases hkp0 : kp.ciphertext.length = 0
      · simp only [hkp0, ↓reduceIte]; sym_branch
        apply reachesAt_reg
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd580⟩
        · rw [pure_eq_emp hbkBnd, pure_eq_emp hikBnd]; simp only [emp_sepConj]; sep_frame
      · simp only [hkp0, ↓reduceIte]; sym_branch hlt
        · exfalso
          have hf := slt_one_of_pos (Nat.pos_of_ne_zero hkp0) hkp63
          simp [hf] at hlt
        · sym_steps to 0x590
          refine reaches_forget_ptsTo kpClonePtr kp.ciphertext.length (by sep_cancel; exact Entails.rfl) rfl ?_
          have hpure_free : kpClonePtr = kpClonePtr ∧ kpClonePtr ≠ 0#64 := ⟨rfl, hkpNe⟩
          sym_call (dealloc_no_refund_in_runtime_ctx m kpClonePtr kp.ciphertext.length pa sa hpl hrt hm)
          have hsimd594 := simd_ch hcs hsimd580
          apply reachesAt_reg
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd594⟩
          · rw [pure_eq_emp hbkBnd, pure_eq_emp hikBnd]; simp only [emp_sepConj]; sep_frame
  · exfalso; simp at hls

set_option maxRecDepth 4096 in
set_option maxHeartbeats 350000 in
theorem pksm_new_cleanup_594_to_ret {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ikPtr baseKeyPtr sretPtr smPtr kyberOptPtr bkSerPtr ikSerPtr smClonePtr kpClonePtr : BitVec 64)
    (regId verWord spkId kpIdWord opkTagWord : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey) (sm : SignalMessage)
    (pa sa physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (restPost : SepProp) (rb r9 : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb.sp.toNat % 16 = 0) (h368 : 368 ≤ rb.sp.toNat) (hstk : pksmNewStackNeed m ≤ stackNeed)
    (hbkNe : bkSerPtr ≠ 0#64) (hikNe : ikSerPtr ≠ 0#64)
    (hpa_post : physAvail - physNeed ≤ pa) (hsa_post : slotsAvail - slotsNeed ≤ sa)
    (hr_sp : r9.sp = rb.sp - 368#64) (hr_fp : r9.x29 = (rb.sp - 368#64) + 272#64)
    (hr_20 : r9.x20 = smClonePtr) (hr_22 : r9.x22 = 33#64) (hr_24 : r9.x24 = 33#64)
    (hr_27 : r9.x27 = BitVec.ofNat 64 sm.serialized.length) (hr_28 : r9.x28 = bkSerPtr)
    (hsimd9 : Simd8Eq r9 rb) :
    let sp := rb.sp - 368#64
    let stackRem := stackNeed - 368
    Reaches onExit (pl.atomAddr pksmNewAtom.id + 0x594#64)
      (ctx ∗ regsOwn r9 ∗ StackBelow sp stackRem ∗
        ptsTo bkSerPtr .full baseKey.serialize ∗ m.Block bkSerPtr 33 ∗
        ptsTo ikSerPtr .full ik.serialize ∗ m.Block ikSerPtr 33 ∗
        ClonedVecParts m.Block smClonePtr sm.serialized ∗
        ptsToU64 sp .full smClonePtr ∗ ptsToU64 (sp + 8#64) .full ikPtr ∗
        ptsToU64 (sp + 16#64) .full ikSerPtr ∗ ptsToU32 (sp + 24#64) .full regId ∗
        ptsToUninit (sp + 28#64) 4 ∗ ptsToUninit (sp + 32#64) 4 ∗
        ptsToU32 (sp + 36#64) .full verWord ∗ ptsToU32 (sp + 40#64) .full spkId ∗
        ptsToU32 (sp + 44#64) .full kpIdWord ∗ ptsToU64 (sp + 48#64) .full kpClonePtr ∗
        ptsToU64 (sp + 56#64) .full baseKeyPtr ∗ ptsToU64 (sp + 64#64) .full sretPtr ∗
        ptsToU32 (sp + 72#64) .full (optKyberTag kyberOpt) ∗ ptsToU32 (sp + 76#64) .full opkTagWord ∗
        ptsTo (sp + 80#64) .full (leBytes64 smPtr ++ leBytes64 kyberOptPtr) ∗
        ptsToUninit (sp + 96#64) 128 ∗ ptsToUninit (sp + 224#64) 24 ∗
        ptsToUninit (sp + 248#64) 24 ∗ PksmNewSavedArea sp rb ∗ restPost ∗ m.Heap pa sa)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa' sa' : Nat,
          ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
          restPost ∗ m.Heap pa' sa')) := by
  intro sp stackRem
  have hcode : ctx ⊢ CodeAtomLoaded pksmNewAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v5a4 := hpl.no_veneers pksmNewAtom.id 0x5a4
  have v5b8 := hpl.no_veneers pksmNewAtom.id 0x5b8
  have v5e8 := hpl.no_veneers pksmNewAtom.id 0x5e8
  have hsp16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hstk_max : Nat.max 48 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤ stackNeed - 368 := by
    dsimp only [pksmNewStackNeed] at hstk; omega
  have hfree_rem : m.freeStackNeed ≤ stackRem :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hstk_max)
  have hfree_full : m.freeStackNeed ≤ stackNeed := Nat.le_trans hfree_rem (Nat.sub_le _ _)
  have h368_stk : 368 ≤ stackNeed := by dsimp only [pksmNewStackNeed] at hstk; omega
  have hr9 : r9 = { r9 with
      sp := sp, x29 := sp + 272#64, x20 := smClonePtr, x22 := 33#64, x24 := 33#64,
      x27 := BitVec.ofNat 64 sm.serialized.length, x28 := bkSerPtr } := by
    cases r9; dsimp only [sp] at *; subst hr_sp hr_fp hr_20 hr_22 hr_24 hr_27 hr_28; rfl
  conv in (regsOwn r9) => rw [hr9]
  dsimp only [ClonedVecParts, PksmNewSavedArea, ptsToU64, ptsToU32]
  sym_open_inv as ⟨hsm63, hsmNe, _⟩
  sym_steps to 0x594; sym_branch; sym_steps to 0x5a4
  refine reaches_forget_ptsTo bkSerPtr 33 (by sep_cancel; exact Entails.rfl) (pubKey_serialize_len baseKey) ?_
  have hpure_bk : bkSerPtr = bkSerPtr ∧ bkSerPtr ≠ 0#64 := ⟨rfl, hbkNe⟩
  sym_call (dealloc_no_refund_in_runtime_ctx m bkSerPtr 33 pa sa hpl hrt hm)
  have hsimdA := simd_ch hcs hsimd9
  sym_branch; sym_steps to 0x5b8
  refine reaches_forget_ptsTo ikSerPtr 33 (by sep_cancel; exact Entails.rfl) (idKey_serialize_len ik) ?_
  have hpure_ik : ikSerPtr = ikSerPtr ∧ ikSerPtr ≠ 0#64 := ⟨rfl, hikNe⟩
  sym_call (dealloc_no_refund_in_runtime_ctx m ikSerPtr 33 pa sa hpl hrt hm)
  have hsimdB := simd_ch hcs hsimdA
  by_cases hsm0 : sm.serialized.length = 0
  · simp only [hsm0, ↓reduceIte]; sym_branch; sym_block
    dsimp only [sp, stackRem]; stack_frame join (rb.sp - 368#64); sym_stack_free
    apply reachesAt_reg
    · exact csp_of_keep (BitVec.sub_add_cancel rb.sp 368#64) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdB
    · sep_cancel
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      refine pure_sepConj_intro_left ⟨hpa_post, hsa_post⟩ ?_; sep_frame
  · simp only [hsm0, ↓reduceIte]; sym_branch hcbz27
    · exfalso; exact hsm0 ((ofNat64_eq_zero_iff (Nat.lt_trans hsm63 (by decide))).mp hcbz27)
    · sym_steps to 0x5e8
      dsimp only [sp, stackRem]; stack_frame join (rb.sp - 368#64); sym_stack_free
      refine reaches_forget_ptsTo smClonePtr sm.serialized.length (by sep_cancel; exact Entails.rfl) rfl ?_
      sym_jump; apply with_regs; intro rTail
      refine Reaches.conseq Entails.rfl
        (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
          sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
        (reaches_finish_tail_dealloc m rb rTail smClonePtr sm.serialized.length
          pa sa stackNeed hpl hrt hm hsp0 hfree_full rfl
          (csp_of_keep (BitVec.sub_add_cancel rb.sp 368#64) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimdB)
          ⟨hsmNe, rfl⟩ (by dsimp only [rTail]; sep_cancel; exact Entails.rfl))
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      refine pure_sepConj_intro_left ⟨hpa_post, hsa_post⟩ ?_; sep_frame

end LibsignalBinary.Proofs.Protocol.CodecsPksm5a
