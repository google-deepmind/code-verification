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
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm3b -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionClone2
import LibsignalBinary.Proofs.Protocol.CodecsPksm2a
import LibsignalBinary.Proofs.Protocol.CodecsPksm2b
import LibsignalBinary.Proofs.Protocol.CodecsPksm2c
import LibsignalBinary.Proofs.Protocol.CodecsPksm3c
import LibsignalBinary.Proofs.Protocol.CodecsPksm4a

/-!
# `P028` (`PreKeySignalMessage::try_from`) Assembly & Error Epilogues (`+0x918..+0xae0`, `Protocol.CodecsPksm3d`)

Proves `SignalMessageOwn` `8 + 112`-byte relocation, `+0x9fc` / `+0xa74` error epilogues,
`+0xa98` Kyber box cleanup, and `+0x918..+0x9f8` `serialized` clone + `248`-byte
`PreKeySignalMessageOwn` assembly in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm3d

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved Reaches StackBelow
  emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add
  sepConj_assoc emp_sepConj sepConj_mono_right sepExists sepExists_intro sepExists_elim sepExists_sepConj_left
  sepImp_intro sepImp_mp pure_sepConj_intro_left pure_sepConj_elim_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SignalMessage SignalProtocolError preKyberVersion currentVersion)
open CryptoGames.LibsignalSessionApi (KyberPayload ProtoPreKeySignalMessage PreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (decodeProto kyberOk kyberPayloadOf pksmParse)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCodecsCtx ProtocolRatchetPqxdhCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word RustBoxSliceOwn OptBoxSliceOwn
  RustVecU8Own PublicKeyAt IdentityKeyAt SignalProtocolErrorAnyOwn SignalMessageOwn)
open LibsignalBinary.Proofs.Protocol.AllocGrow (BoxSliceRetOwn rustBoxSliceOwn_of_ret boxSliceTryCloneSpec_frameX16
  boxSliceTryCloneSpec_frameX30 box_slice_try_clone_ratchet_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (list_len32_expand zext64_trunc8 trunc16_zext64 le16_w16 le32_w32 le64_w64)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (RelocAt reloc_ptsTo reloc_frame_r reloc_pair reloc_congr)
open LibsignalBinary.Proofs.Protocol.SessionClone2 (leBytes128_slice leBytes64_slice drop_take_merge)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (optU32Tag)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (Simd9To15Eq)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (pksmTryFromAtom OptPreKeyIdAt OptKyberPayloadOwn PreKeySignalMessageOwn PreKeySignalMessageOptOwn)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (PksmCalleeSavedArea simd9To15Eq_after_call)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2b (reaches_with_regs)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2c (add_off_bd)
open LibsignalBinary.Proofs.Protocol.CodecsPksm3a (SomeCleanupVecOwn OptBoxSliceRegOwn PksmFrameAtAac PksmCleanupEnv
  bv64_ne_zero_of_pos reaches_rw_regs reaches_entails_rest reaches_forget_bytes_r reaches_forget_u64_r
  reaches_forget_u32_r reaches_merge_uninit_r reaches_someCleanup_r simd9To15_of_simd_eq)
open LibsignalBinary.Proofs.Protocol.CodecsPksm3b (PksmBaseKeySpill reaches_materialize_r
  pksm_cleanup_from_ac0 pksm_cleanup_from_ab0 pksm_cleanup_from_aac pksm_dealloc_at_aa4_to_aac)
open LibsignalBinary.Proofs.Protocol.CodecsPksm3c (merge_uninit_80_slots merge_uninit_400_slots)
open LibsignalBinary.Proofs.Protocol.CodecsPksm4a (reloc_hdr16 reloc_boxSlice reloc_optBoxSlice reloc_publicKey ptsToU32_pair_eq pack_optPreKeyId)

attribute [local simp] boxSliceTryCloneSpec_frameX16 boxSliceTryCloneSpec_frameX30
attribute [local irreducible] PreKeySignalMessageOptOwn PksmCalleeSavedArea

/-! ## 1. Pure `pksmParse`, Pair-Load, & `SignalMessageOwn` `8 + 112`-Byte Relocation Helpers -/

theorem pksmParse_none_of_ik_err {vb : BitVec 8} {body bk ik msg : List (BitVec 8)} {sid : BitVec 32}
    {p : ProtoPreKeySignalMessage} {baseKey : PublicKey} {err : SignalProtocolError}
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4)) (hdec : decodeProto body = some p)
    (hbk : p.baseKey = some bk) (hik : p.identityKey = some ik) (hmsg : p.message = some msg) (hsid : p.signedPreKeyId = some sid)
    (hkyb : kyberOk (vb >>> 4) p = true) (hdes_bk : PublicKey.deserialize bk = .ok baseKey) (herr : PublicKey.deserialize ik = .error err) :
    pksmParse (vb :: body) = none := by unfold pksmParse; simp [hlo, hhi, hdec, hbk, hik, hmsg, hsid, hkyb, hdes_bk, herr]

theorem pksmParse_none_of_sm_err {vb : BitVec 8} {body bk ik msg : List (BitVec 8)} {sid : BitVec 32}
    {p : ProtoPreKeySignalMessage} {baseKey idKey : PublicKey} {err : SignalProtocolError}
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4)) (hdec : decodeProto body = some p)
    (hbk : p.baseKey = some bk) (hik : p.identityKey = some ik) (hmsg : p.message = some msg) (hsid : p.signedPreKeyId = some sid)
    (hkyb : kyberOk (vb >>> 4) p = true) (hdes_bk : PublicKey.deserialize bk = .ok baseKey) (hdes_ik : PublicKey.deserialize ik = .ok idKey)
    (herr : SignalMessage.tryFrom protoSignalCodec msg = .error err) :
    pksmParse (vb :: body) = none := by unfold pksmParse; simp [hlo, hhi, hdec, hbk, hik, hmsg, hsid, hkyb, hdes_bk, hdes_ik, herr]

theorem pksmParse_some_of_ok {vb : BitVec 8} {body bk ik msg : List (BitVec 8)} {sid : BitVec 32}
    {p : ProtoPreKeySignalMessage} {baseKey idKey : PublicKey} {inner : SignalMessage}
    (hlo : ¬ (vb >>> 4 < preKyberVersion)) (hhi : ¬ (currentVersion < vb >>> 4)) (hdec : decodeProto body = some p)
    (hbk : p.baseKey = some bk) (hik : p.identityKey = some ik) (hmsg : p.message = some msg) (hsid : p.signedPreKeyId = some sid)
    (hkyb : kyberOk (vb >>> 4) p = true) (hdes_bk : PublicKey.deserialize bk = .ok baseKey) (hdes_ik : PublicKey.deserialize ik = .ok idKey)
    (hsm : SignalMessage.tryFrom protoSignalCodec msg = .ok inner) :
    pksmParse (vb :: body) = some
      { messageVersion := vb >>> 4, registrationId := p.registrationId.getD 0#32, preKeyId := p.preKeyId,
        signedPreKeyId := sid, kyberPayload := kyberPayloadOf p.kyberPreKeyId p.kyberCiphertext,
        baseKey := baseKey, identityKey := ⟨idKey⟩, message := inner, serialized := vb :: body } := by
  unfold pksmParse; simp [hlo, hhi, hdec, hbk, hik, hmsg, hsid, hkyb, hdes_bk, hdes_ik, hsm]

@[simp] theorem w32_pair_0 (a b : BitVec 32) : word32OfBytesLE (Carbon.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8) 0 = a :=
  Carbon.Pure.word32OfBytesLE_leBytes32 a

@[simp] theorem w32_pair_4 (a b : BitVec 32) : word32OfBytesLE (Carbon.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8) 4 = b :=
  Carbon.Pure.word32OfBytesLE_leBytes32 b

theorem csel_optU32_getD (opt : Option (BitVec 32)) (val : BitVec 32) (hv : ∀ v, opt = some v → val = v) :
    BitVec.truncate 32 (if ConditionHolds .NE (Carbon.logicalPState (optU32Tag opt &&& 1#32)) = true then val.zeroExtend 64 else 0#64) = opt.getD 0#32 := by
  cases opt with
  | none =>
    simp only [Carbon.conditionHolds_NE_logicalPState, Option.getD_none]
    dsimp only [optU32Tag]
    simp only [show ((0#32 &&& 1#32) != 0#32) = false by decide, Bool.false_eq_true, ↓reduceIte]; rfl
  | some v =>
    rw [hv v rfl]
    simp only [Carbon.conditionHolds_NE_logicalPState, Option.getD_some]
    dsimp only [optU32Tag]
    simp only [show ((1#32 &&& 1#32) != 0#32) = true by decide, ↓reduceIte]; bv_omega

private theorem and1_optU32Tag_32 (opt : Option (BitVec 32)) : (optU32Tag opt &&& 1#32) = optU32Tag opt := by
  cases opt <;> (dsimp only [optU32Tag]; decide)

private theorem vb64_lsr4_trunc8 (vb : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (vb.zeroExtend 64 >>> 4))) = vb >>> 4 := by
  revert vb; decide

theorem w64_readSlice0_eq (bs : List (BitVec 8)) (hbs : 8 ≤ bs.length) : word64OfBytesLE (Carbon.Pure.readSlice bs 0 8) 0 = word64OfBytesLE bs 0 := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hbs; rfl

theorem cmn2_ne_of_ne_neg2 {w : BitVec 64} (hne : w ≠ resultOkNeg2Word) : ConditionHolds .NE (Carbon.addPState w 2#64) = true := by
  rw [Carbon.conditionHolds_NE_addPState, bne_iff_ne]; unfold resultOkNeg2Word at hne; bv_omega

private theorem leBytes128_slice32_0 (bs : List (BitVec 8)) (off : Nat) (h : off + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs off 32) 0) = (bs.drop off).take 16 := by
  dsimp only [Carbon.Pure.readSlice]; rw [Carbon.Pure.leBytes128_word128OfBytesLE (xs := (bs.drop off).take 32) (off := 0) (by simp; omega)]; simp [List.take_take]

private theorem leBytes128_slice32_16 (bs : List (BitVec 8)) (off : Nat) (h : off + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs off 32) 16) = (bs.drop (off + 16)).take 16 := by
  dsimp only [Carbon.Pure.readSlice]; rw [Carbon.Pure.leBytes128_word128OfBytesLE (xs := (bs.drop off).take 32) (off := 16) (by simp; omega)]
  rw [List.drop_take]; simp

private theorem reconstruct_32_direct (bs : List (BitVec 8)) (p : BitVec 64) (hbs : bs.length = 32) :
    ptsTo p .full (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ⊢ ptsTo p .full bs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega),
      Carbon.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega),
      drop_take_merge bs 0 16 16, List.drop_zero, List.take_of_length_le (by omega)]
  exact Entails.rfl

private theorem reconstruct_32_ldp_stur (bs : List (BitVec 8)) (p : BitVec 64) (hbs : bs.length = 32) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗ ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) ⊢ ptsTo p .full bs := by
  have j := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes128 (word128OfBytesLE bs 0)) (bs2 := leBytes128 (word128OfBytesLE bs 16)) (by simp)).symm
  rw [show (leBytes128 _).length = 16 by simp] at j; exact Entails.trans (Entails.of_eq j) (reconstruct_32_direct bs p hbs)

private theorem reconstruct_48_spe_ik (bs : List (BitVec 8)) (p : BitVec 64) (hbs : bs.length = 48) :
    (ptsTo p .full (leBytes64 (word64OfBytesLE bs 0)) ∗ ptsTo (p + 8#64) .full ((bs.drop 8).take 32) ∗
     ptsTo (p + 40#64) .full (leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice bs 40 8) 0))) ⊢ ptsTo p .full bs := by
  have h0 : leBytes64 (word64OfBytesLE bs 0) = (bs.drop 0).take 8 := by rw [← w64_readSlice0_eq bs (by omega)]; exact leBytes64_slice bs 0 (by omega)
  rw [h0, leBytes64_slice bs 40 (by omega)]
  have a1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 8) (bs2 := (bs.drop 8).take 32) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 8).length = 8 by simp [hbs], drop_take_merge bs 0 8 32] at a1
  have a2 := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 40) (bs2 := (bs.drop 40).take 8) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 40).length = 40 by simp [hbs], drop_take_merge bs 0 40 8, List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 48)] at a2
  simp only [Nat.reduceAdd] at a1 a2; sep_rw [Entails.of_eq a1]; sep_rw [Entails.of_eq a2]; exact Entails.rfl

theorem reconstruct_48_sp (bs : List (BitVec 8)) (p : BitVec 64) (hbs : bs.length = 48) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 16) 0) ++ leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 16 16) 0)) ∗
     ptsTo (p + 0x20#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 32 16) 0))) ⊢ ptsTo p .full bs := by
  rw [leBytes128_slice bs 0 (by omega), leBytes128_slice bs 16 (by omega), leBytes128_slice bs 32 (by omega), drop_take_merge bs 0 16 16]
  have a1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 32) (bs2 := (bs.drop 32).take 16) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 32).length = 32 by simp [hbs], drop_take_merge bs 0 32 16, List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 48)] at a1
  exact Entails.of_eq a1

private theorem reconstruct_48_ldp_q3 (bs : List (BitVec 8)) (p : BitVec 64) (hbs : bs.length = 48) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 0)) ∗
     ptsTo (p + 0x10#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 16)) ∗
     ptsTo (p + 0x20#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 32 16) 0))) ⊢ ptsTo p .full bs := by
  rw [leBytes128_slice32_0 bs 0 (by omega), leBytes128_slice32_16 bs 0 (by omega), Nat.zero_add, ← leBytes128_slice bs 0 (by omega), ← leBytes128_slice bs 16 (by omega)]
  have j := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 16) 0)) (bs2 := leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 16 16) 0)) (by simp)).symm
  rw [show (leBytes128 _).length = 16 by simp] at j; sep_rw [Entails.of_eq j]; exact reconstruct_48_sp bs p hbs

theorem unpack_signalMessage_8_112 (block : BitVec 64 → Nat → SepProp)
    (sm : SignalMessage) (addrs : Option (List (BitVec 8))) (src dst : BitVec 64) (hdst : dst.toNat + 120 ≤ 2 ^ 64) :
    SignalMessageOwn block src .full sm addrs ⊢
      ∃ₛ cap : Nat, ∃ₛ raw112 : List (BitVec 8),
        ⌜cap < 2 ^ 63 ∧ raw112.length = 112⌝ ∗ ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsTo (src + 8#64) .full raw112 ∗
        ((ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsTo (dst + 8#64) .full raw112) -∗ SignalMessageOwn block dst .full sm addrs) := by
  conv_lhs => dsimp only [SignalMessageOwn, RustVecU8Own]
  refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_; rw [sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
  conv_lhs => simp only [sepConj_assoc, ↓reduceIte]
  refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hbnz, hbbnd⟩ => ?_
  let Hpq := if cap = 0 then emp else ptsTo bufPtr .full sm.pqRatchet ∗ (ptsToUninit (bufPtr + BitVec.ofNat 64 sm.pqRatchet.length) (cap - sm.pqRatchet.length) ∗ block bufPtr cap)
  have h1 := reloc_pair (reloc_frame_r Hpq (reloc_hdr16 .full bufPtr (BitVec.ofNat 64 sm.pqRatchet.length))) (reloc_boxSlice block .full sm.ciphertext)
  have h2 := reloc_pair (reloc_pair (reloc_pair h1 (reloc_boxSlice block .full sm.serialized)) (reloc_publicKey .full sm.senderRatchetKey)) (reloc_optBoxSlice block .full addrs)
  have h3 := reloc_pair (reloc_pair h2 ((show (leBytes32 sm.counter).length = 4 by simp) ▸ reloc_ptsTo .full (leBytes32 sm.counter))) ((show (leBytes32 sm.previousCounter).length = 4 by simp) ▸ reloc_ptsTo .full (leBytes32 sm.previousCounter))
  have h8 := reloc_pair (reloc_pair h3 ((show ([sm.messageVersion] : List (BitVec 8)).length = 1 from rfl) ▸ reloc_ptsTo .full [sm.messageVersion])) (hpad ▸ reloc_ptsTo .full pad)
  let TailAt : BitVec 64 → SepProp := fun q =>
    (ptsToU64 q .full bufPtr ∗ ptsToU64 (q + 8#64) .full (BitVec.ofNat 64 sm.pqRatchet.length) ∗ Hpq) ∗
    RustBoxSliceOwn block (q + 0x10#64) .full sm.ciphertext ∗ RustBoxSliceOwn block (q + 0x20#64) .full sm.serialized ∗
    PublicKeyAt (q + 0x30#64) .full sm.senderRatchetKey ∗ OptBoxSliceOwn block (q + 0x50#64) .full addrs ∗
    ptsToU32 (q + 0x60#64) .full sm.counter ∗ ptsToU32 (q + 0x64#64) .full sm.previousCounter ∗ ptsToU8 (q + 0x68#64) .full sm.messageVersion ∗ ptsTo (q + 0x69#64) .full pad
  have hrel112 : RelocAt TailAt .full 112 := reloc_congr (fun q => by dsimp only [TailAt]; simp only [Nat.reduceAdd, sepConj_assoc]; rfl) h8
  have hdst8 : (dst + 8#64).toNat + 112 ≤ 2 ^ 64 := add_off_bd (off := 8) hdst
  change (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bufPtr ∗ ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 sm.pqRatchet.length) ∗ Hpq ∗
    RustBoxSliceOwn block (src + 0x18#64) .full sm.ciphertext ∗ RustBoxSliceOwn block (src + 0x28#64) .full sm.serialized ∗ PublicKeyAt (src + 0x38#64) .full sm.senderRatchetKey ∗
    OptBoxSliceOwn block (src + 0x58#64) .full addrs ∗ ptsToU32 (src + 0x68#64) .full sm.counter ∗ ptsToU32 (src + 0x6c#64) .full sm.previousCounter ∗
    ptsToU8 (src + 0x70#64) .full sm.messageVersion ∗ ptsTo (src + 0x71#64) .full pad) ⊢ _
  rw [show (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bufPtr ∗ ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 sm.pqRatchet.length) ∗ Hpq ∗
    RustBoxSliceOwn block (src + 0x18#64) .full sm.ciphertext ∗ RustBoxSliceOwn block (src + 0x28#64) .full sm.serialized ∗ PublicKeyAt (src + 0x38#64) .full sm.senderRatchetKey ∗
    OptBoxSliceOwn block (src + 0x58#64) .full addrs ∗ ptsToU32 (src + 0x68#64) .full sm.counter ∗ ptsToU32 (src + 0x6c#64) .full sm.previousCounter ∗
    ptsToU8 (src + 0x70#64) .full sm.messageVersion ∗ ptsTo (src + 0x71#64) .full pad) = (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ TailAt (src + 8#64)) by
    dsimp only [TailAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]]
  refine Entails.trans (sepConj_mono_right _ (hrel112 (src + 8#64) (dst + 8#64) hdst8)) ?_
  rw [Carbon.sepExists_sepConj_right]; refine sepExists_elim fun raw112 => ?_
  rw [show (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ (⌜raw112.length = 112⌝ ∗ ptsTo (src + 8#64) .full raw112 ∗ (ptsTo (dst + 8#64) .full raw112 -∗ TailAt (dst + 8#64)))) =
    (⌜raw112.length = 112⌝ ∗ ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsTo (src + 8#64) .full raw112 ∗ (ptsTo (dst + 8#64) .full raw112 -∗ TailAt (dst + 8#64))) by sep_perm]
  refine pure_sepConj_elim_left fun hlen112 => ?_
  let OutB : Nat → List (BitVec 8) → SepProp := fun c r112 =>
    ⌜c < 2 ^ 63 ∧ r112.length = 112⌝ ∗ ptsToU64 src .full (BitVec.ofNat 64 c) ∗ ptsTo (src + 8#64) .full r112 ∗
    ((ptsToU64 dst .full (BitVec.ofNat 64 c) ∗ ptsTo (dst + 8#64) .full r112) -∗ SignalMessageOwn block dst .full sm addrs)
  refine Entails.trans ?_ (Entails.trans (sepExists_intro (OutB cap) raw112) (sepExists_intro (fun c => sepExists (OutB c)) cap))
  dsimp only [OutB]; refine pure_sepConj_intro_left ⟨hc63, hlen112⟩ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  have hmp : ((ptsTo (dst + 8#64) .full raw112 -∗ TailAt (dst + 8#64)) ∗ (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsTo (dst + 8#64) .full raw112)) ⊢
      ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ TailAt (dst + 8#64) := by
    rw [show ((ptsTo (dst + 8#64) .full raw112 -∗ TailAt (dst + 8#64)) ∗ (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsTo (dst + 8#64) .full raw112)) =
      (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ((ptsTo (dst + 8#64) .full raw112 -∗ TailAt (dst + 8#64)) ∗ ptsTo (dst + 8#64) .full raw112)) by sep_perm]
    exact sepConj_mono_right _ (sepImp_mp _ _)
  refine Entails.trans hmp ?_; dsimp only [SignalMessageOwn, TailAt]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans ?_ (sepExists_intro _ pad); refine pure_sepConj_intro_left ⟨hdst, hpad⟩ ?_
  have hvec_dst : (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ (ptsToU64 (dst + 8#64) .full bufPtr ∗
      ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 sm.pqRatchet.length) ∗ Hpq)) ⊢ RustVecU8Own block dst .full sm.pqRatchet := by
    let VecB : Nat → BitVec 64 → SepProp := fun c bp =>
      ⌜dst.toNat + 24 ≤ 2 ^ 64 ∧ sm.pqRatchet.length ≤ c ∧ c < 2 ^ 63 ∧ bp ≠ 0#64 ∧ bp.toNat + c ≤ 2 ^ 64⌝ ∗
      ptsToU64 dst .full (BitVec.ofNat 64 c) ∗ ptsToU64 (dst + 8#64) .full bp ∗ ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 sm.pqRatchet.length) ∗
      (if c = 0 then emp else ptsTo bp .full sm.pqRatchet ∗
        if Dfrac.full = .full then ptsToUninit (bp + BitVec.ofNat 64 sm.pqRatchet.length) (c - sm.pqRatchet.length) ∗ block bp c else emp)
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (Entails.trans (sepExists_intro (VecB cap) bufPtr) (sepExists_intro (fun c => sepExists (VecB c)) cap))
    dsimp only [VecB, Hpq]; simp only [↓reduceIte]; exact pure_sepConj_intro_left ⟨by omega, hle, hc63, hbnz, hbbnd⟩ (by sep_frame)
  rw [← sepConj_assoc]
  sep_rw [hvec_dst]; sep_frame

theorem reconstruct_112_stack (bs : List (BitVec 8)) (p : BitVec 64) (hbs : bs.length = 112) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 16) 0) ++ leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 16 16) 0)) ∗
     ptsTo (p + 0x20#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 32 16) 0)) ∗
     ptsTo (p + 0x30#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 48 16) 0) ++ leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 64 16) 0)) ∗
     ptsTo (p + 0x50#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 80 16) 0) ++ leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 96 16) 0))) ⊢ ptsTo p .full bs := by
  rw [leBytes128_slice bs 0 (by omega), leBytes128_slice bs 16 (by omega), leBytes128_slice bs 32 (by omega),
      leBytes128_slice bs 48 (by omega), leBytes128_slice bs 64 (by omega), leBytes128_slice bs 80 (by omega),
      leBytes128_slice bs 96 (by omega), drop_take_merge bs 0 16 16, drop_take_merge bs 48 16 16, drop_take_merge bs 80 16 16]
  have a1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 32) (bs2 := (bs.drop 32).take 16) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 32).length = 32 by simp [hbs], drop_take_merge bs 0 32 16] at a1
  have a2 := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 48) (bs2 := (bs.drop 48).take 32) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 48).length = 48 by simp [hbs], drop_take_merge bs 0 48 32] at a2
  have a3 := (ptsTo_append (addr := p) (dq := .full) (bs1 := (bs.drop 0).take 80) (bs2 := (bs.drop 80).take 32) (by simp [hbs])).symm
  rw [show ((bs.drop 0).take 80).length = 80 by simp [hbs], drop_take_merge bs 0 80 32, List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 112)] at a3
  simp only [Nat.reduceAdd] at a1 a2 a3; sep_rw [Entails.of_eq a1]; sep_rw [Entails.of_eq a2]; sep_rw [Entails.of_eq a3]; exact Entails.rfl

private theorem reconstruct_112_ldp_q7 (bs : List (BitVec 8)) (p : BitVec 64) (hbs : bs.length = 112) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 0)) ∗ ptsTo (p + 0x10#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 32) 16)) ∗
     ptsTo (p + 0x20#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 32 16) 0)) ∗ ptsTo (p + 0x30#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 48 32) 0)) ∗
     ptsTo (p + 0x40#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 48 32) 16)) ∗ ptsTo (p + 0x50#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 80 32) 0)) ∗
     ptsTo (p + 0x60#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 80 32) 16))) ⊢ ptsTo p .full bs := by
  rw [leBytes128_slice32_0 bs 0 (by omega), leBytes128_slice32_16 bs 0 (by omega), leBytes128_slice32_0 bs 48 (by omega), leBytes128_slice32_16 bs 48 (by omega),
      leBytes128_slice32_0 bs 80 (by omega), leBytes128_slice32_16 bs 80 (by omega)]; simp only [Nat.zero_add, Nat.reduceAdd]
  rw [← leBytes128_slice bs 0 (by omega), ← leBytes128_slice bs 16 (by omega), ← leBytes128_slice bs 48 (by omega),
      ← leBytes128_slice bs 64 (by omega), ← leBytes128_slice bs 80 (by omega), ← leBytes128_slice bs 96 (by omega)]
  have j0 := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 16) 0)) (bs2 := leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 16 16) 0)) (by simp)).symm
  rw [show (leBytes128 _).length = 16 by simp] at j0
  have j3 := (ptsTo_append (addr := p + 0x30#64) (dq := .full) (bs1 := leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 48 16) 0)) (bs2 := leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 64 16) 0)) (by simp)).symm
  rw [show (leBytes128 _).length = 16 by simp, show (p + 0x30#64) + 16#64 = p + 0x40#64 by bv_omega] at j3
  have j5 := (ptsTo_append (addr := p + 0x50#64) (dq := .full) (bs1 := leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 80 16) 0)) (bs2 := leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 96 16) 0)) (by simp)).symm
  rw [show (leBytes128 _).length = 16 by simp, show (p + 0x50#64) + 16#64 = p + 0x60#64 by bv_omega] at j5
  sep_rw [Entails.of_eq j0]; sep_rw [Entails.of_eq j3]; sep_rw [Entails.of_eq j5]; exact Entails.trans (by sep_perm) (reconstruct_112_stack bs p hbs)

/-! ## 2. `+0xa98..+0xaac` Kyber Box Cleanup, Frame Reclaimer, & `+0x9fc` / `+0xa74` Error Epilogues -/

private theorem boxSliceRetOwn_ptr_ne_zero {block : BitVec 64 → Nat → SepProp} {p l : BitVec 64} {bs : List (BitVec 8)} :
    BoxSliceRetOwn block p l bs ⊢ ⌜p ≠ 0#64⌝ ∗ BoxSliceRetOwn block p l bs := by
  dsimp only [BoxSliceRetOwn]; exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h.2.1 (pure_sepConj_intro_left h Entails.rfl)

private theorem pksm_free_kyber_at_a98 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (ptrBk ptrMsg ptrIk : BitVec 64) (kp : KyberPayload)
    (hsp_r : r.sp = e.spF) (hx29 : r.x29 = e.spF + 0x200#64) (hsimd : Simd9To15Eq e.rb0 r) (hOut : Out ∗ m.Heap e.pa e.sa ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0xa98#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗ PksmFrameAtAac e.spF ptrBk ptrMsg ptrIk ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        BoxSliceRetOwn m.Block r.x28 r.x25 kp.ciphertext ∗ SomeCleanupVecOwn m.Block r.x22 ptrMsg ∗
        SomeCleanupVecOwn m.Block r.x26 ptrIk ∗ SomeCleanupVecOwn m.Block r.x23 ptrBk ∗ m.Heap e.pa e.sa ∗ Out) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have _ := e.spF_al; dsimp only [BoxSliceRetOwn]; sym_open_inv as ⟨h63, hnz28, _, hx25_eq⟩
  by_cases hz : kp.ciphertext.length = 0
  · simp only [hz, ↓reduceIte, emp_sepConj] at hx25_eq ⊢; sym_branch hb25
    · refine reaches_with_regs fun r1 hr1 => ?_
      rw [show r.x22 = r1.x22 by rw [hr1], show r.x26 = r1.x26 by rw [hr1], show r.x23 = r1.x23 by rw [hr1]]
      exact Reaches.mono_pre (by sep_perm) (pksm_cleanup_from_aac e r1 ptrBk ptrMsg ptrIk (by rw [hr1]; exact hsp_r) (by rw [hr1]; exact hx29) (simd9To15_of_simd_eq hsimd (by rw [hr1])) hOut)
    · simp [hx25_eq] at hb25
  · have hpos : 1 ≤ kp.ciphertext.length := by omega
    simp only [hz, ↓reduceIte]; sym_branch hb25
    · rw [hx25_eq, bv64_ne_zero_of_pos hpos h63] at hb25; cases hb25
    · refine reaches_forget_bytes_r r.x28 kp.ciphertext kp.ciphertext.length rfl (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0xaa4; refine reaches_with_regs fun r1 hr1 => ?_
      rw [show r.x22 = r1.x22 by rw [hr1], show r.x26 = r1.x26 by rw [hr1], show r.x23 = r1.x23 by rw [hr1]]
      exact Reaches.mono_pre (by sep_perm) (pksm_dealloc_at_aa4_to_aac e r1 r.x28 ptrBk ptrMsg ptrIk kp.ciphertext.length
        (by rw [hr1]; exact hsp_r) (by rw [hr1]; exact hx29) (by rw [hr1]) (by rw [hr1]; exact hx25_eq) hnz28 (simd9To15_of_simd_eq hsimd (by rw [hr1])) hOut)

private theorem pack_sret_none_wand {block : BitVec 64 → Nat → SepProp} {sretPtr : BitVec 64} {raw48 tail192 : List (BitVec 8)}
    (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (ht192 : tail192.length = 192) :
    (ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsTo (sretPtr + 8#64) .full raw48 ∗
      (ptsTo (sretPtr + 8#64) .full raw48 -∗ SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full) ∗
      ptsTo (sretPtr + 0x38#64) .full tail192) ⊢ PreKeySignalMessageOptOwn block sretPtr none := by
  have hmp : (ptsTo (sretPtr + 8#64) .full raw48 ∗ (ptsTo (sretPtr + 8#64) .full raw48 -∗ SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full)) ⊢
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full := by rw [Carbon.sepConj_comm]; exact sepImp_mp _ _
  unfold PreKeySignalMessageOptOwn
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 sretPtr .full vecNoneNicheWord ∗
    (ptsTo (sretPtr + 8#64) .full raw48 ∗ (ptsTo (sretPtr + 8#64) .full raw48 -∗ SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full)) ∗ ptsTo (sretPtr + 0x38#64) .full tail192) ?_
  sep_rw [hmp]; refine Entails.trans ?_ (sepExists_intro _ tail192)
  exact pure_sepConj_intro_left ⟨hsret, ht192⟩ (by sep_frame)

private theorem spill8ac_to_frameAac_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (spF : BitVec 64) (bs32 : List (BitVec 8)) (w10 w14 w18 w1c w30 w34 : BitVec 32)
    (w20 w38 ptrBk ptrMsg ptrIk : BitVec 64) (hsp608 : spF.toNat + 608 ≤ 2 ^ 64) (hbs32 : bs32.length = 32)
    (hperm : Rest ⊢ (ptsToUninit spF 12 ∗ PksmBaseKeySpill spF bs32 ∗
      ptsToU32 (spF + 0x10#64) .full w10 ∗ ptsToU32 (spF + 0x14#64) .full w14 ∗ ptsToU32 (spF + 0x18#64) .full w18 ∗ ptsToU32 (spF + 0x1c#64) .full w1c ∗
      ptsToU64 (spF + 0x20#64) .full w20 ∗ ptsToUninit (spF + 0x28#64) 8 ∗ ptsToU32 (spF + 0x30#64) .full w30 ∗ ptsToU32 (spF + 0x34#64) .full w34 ∗
      ptsToU64 (spF + 0x38#64) .full w38 ∗ ptsToUninit (spF + 0x40#64) 4 ∗ ptsToU64 (spF + 0x50#64) .full ptrBk ∗ ptsToU64 (spF + 0x58#64) .full ptrMsg ∗
      ptsToUninit (spF + 0x69#64) 7 ∗ ptsToUninit (spF + 0x76#64) 2 ∗ ptsToUninit (spF + 0x7f#64) 1 ∗ ptsToUninit (spF + 0x80#64) 368 ∗ ptsToU64 (spF + 0x1f8#64) .full ptrIk) ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (PksmFrameAtAac spF ptrBk ptrMsg ptrIk ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post := by
  refine reaches_entails_rest hperm ?_; unfold PksmBaseKeySpill
  refine reaches_forget_u32_r (spF + 0x0c#64) _ (by sep_frame; exact Entails.rfl) <| reaches_forget_u32_r (spF + 0x44#64) _ (by sep_frame; exact Entails.rfl) <|
    reaches_forget_bytes_r (spF + 0x48#64) ((bs32.drop 15).take 8) 8 (by simp [hbs32]) (by sep_frame; exact Entails.rfl) <|
    reaches_forget_bytes_r (spF + 0x60#64) ((bs32.drop 23).take 8) 8 (by simp [hbs32]) (by sep_frame; exact Entails.rfl) <|
    reaches_forget_bytes_r (spF + 0x68#64) ((bs32.drop 31).take 1) 1 (by simp [hbs32]) (by sep_frame; exact Entails.rfl) <|
    reaches_forget_bytes_r (spF + 0x70#64) ((bs32.drop 9).take 4) 4 (by simp [hbs32]) (by sep_frame; exact Entails.rfl) <|
    reaches_forget_bytes_r (spF + 0x74#64) ((bs32.drop 13).take 2) 2 (by simp [hbs32]) (by sep_frame; exact Entails.rfl) <|
    reaches_forget_bytes_r (spF + 0x78#64) (bs32.take 7) 7 (by simp [hbs32]) (by sep_frame; exact Entails.rfl) <|
    reaches_forget_u32_r (spF + 0x10#64) _ (by sep_frame; exact Entails.rfl) <| reaches_forget_u32_r (spF + 0x14#64) _ (by sep_frame; exact Entails.rfl) <|
    reaches_forget_u32_r (spF + 0x18#64) _ (by sep_frame; exact Entails.rfl) <| reaches_forget_u32_r (spF + 0x1c#64) _ (by sep_frame; exact Entails.rfl) <|
    reaches_forget_u64_r (spF + 0x20#64) _ (by sep_frame; exact Entails.rfl) <| reaches_forget_u32_r (spF + 0x30#64) _ (by sep_frame; exact Entails.rfl) <|
    reaches_forget_u32_r (spF + 0x34#64) _ (by sep_frame; exact Entails.rfl) <| reaches_forget_u64_r (spF + 0x38#64) _ (by sep_frame; exact Entails.rfl) ?_
  exact reaches_entails_rest (by unfold PksmFrameAtAac; sep_rw [Entails.of_eq (merge_uninit_80_slots spF hsp608)]; sep_rw [Entails.of_eq (merge_uninit_400_slots spF hsp608)]; sep_perm) hk

set_option maxHeartbeats 350000 in
theorem pksm_ik_err_at_9fc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (sretPtr ptrBk ptrMsg ptrIk : BitVec 64)
    (raw48 : List (BitVec 8)) (baseKey : PublicKey) (kyberOpt : Option KyberPayload)
    (w10 w14 w18 w1c w30 w34 : BitVec 32) (w20 w38 : BitVec 64)
    (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (hraw48 : raw48.length = 48)
    (hsp_r : r.sp = e.spF) (hx29_r : r.x29 = e.spF + 0x200#64) (hx19_r : r.x19 = sretPtr)
    (hx8_r : r.x8 = word64OfBytesLE raw48 0) (hsimd_r : Simd9To15Eq e.rb0 r)
    (hOut : PreKeySignalMessageOptOwn m.Block sretPtr none ∗ Out ∗ m.Heap e.pa e.sa ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x9fc#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗
        ptsToUninit e.spF 12 ∗ PksmBaseKeySpill e.spF baseKey.bytes.toList ∗
        ptsToU32 (e.spF + 0x10#64) .full w10 ∗ ptsToU32 (e.spF + 0x14#64) .full w14 ∗ ptsToU32 (e.spF + 0x18#64) .full w18 ∗ ptsToU32 (e.spF + 0x1c#64) .full w1c ∗
        ptsToU64 (e.spF + 0x20#64) .full w20 ∗ ptsToUninit (e.spF + 0x28#64) 8 ∗ ptsToU32 (e.spF + 0x30#64) .full w30 ∗ ptsToU32 (e.spF + 0x34#64) .full w34 ∗
        ptsToU64 (e.spF + 0x38#64) .full w38 ∗ ptsToUninit (e.spF + 0x40#64) 4 ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗ ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗
        ptsToUninit (e.spF + 0x69#64) 7 ∗ ptsToUninit (e.spF + 0x76#64) 2 ∗ ptsToUninit (e.spF + 0x7f#64) 1 ∗
        ptsTo (e.spF + 0x80#64) .full ((raw48.drop 8).take 32) ∗ ptsToUninit (e.spF + 0xa0#64) 136 ∗
        ptsTo (e.spF + 0x128#64) .full raw48 ∗ ptsToUninit (e.spF + 0x158#64) 152 ∗ ptsToU64 (e.spF + 0x1f8#64) .full ptrIk ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        (ptsTo (sretPtr + 8#64) .full raw48 -∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full) ∗
        ptsToUninit sretPtr 248 ∗ OptBoxSliceRegOwn m.Block r.x28 r.x25 kyberOpt ∗
        SomeCleanupVecOwn m.Block r.x22 ptrMsg ∗ SomeCleanupVecOwn m.Block r.x26 ptrIk ∗ SomeCleanupVecOwn m.Block r.x23 ptrBk ∗ m.Heap e.pa e.sa ∗ Out) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hsp608 := e.sp608_bd; have hspF_al := e.spF_al
  have h80_32 : (e.spF + 0x80#64).toNat + 32 ≤ 2 ^ 64 := add_off_bd (off := 0x80) (by omega)
  have h128_48 : (e.spF + 0x128#64).toNat + 48 ≤ 2 ^ 64 := add_off_bd (off := 0x128) (by omega)
  have hmid32 : ((raw48.drop 8).take 32).length = 32 := by simp [hraw48]
  rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 232) (by decide), ptsToUninit_add (addr := sretPtr + 16#64) (m := 32) (n := 200) (by decide), ptsToUninit_add (addr := sretPtr + 16#64 + 32#64) (m := 8) (n := 192) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_materialize_r (sretPtr + 0x38#64) 192 (by sep_frame; exact Entails.rfl) fun tail192 ht192 => ?_
  refine reaches_rw_regs (show r = { r with sp := e.spF, x29 := e.spF + 0x200#64, x19 := sretPtr, x8 := word64OfBytesLE raw48 0 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx8_r; subst hsp_r hx29_r hx19_r hx8_r; rfl) ?_
  sym_steps to 0xa14
  have hsret0 : ptsTo sretPtr .full (leBytes64 vecNoneNicheWord ++ leBytes64 (word64OfBytesLE raw48 0)) =
      (ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsTo (sretPtr + 8#64) .full (leBytes64 (word64OfBytesLE raw48 0))) := by
    rw [ptsTo_append (by simp), show (leBytes64 vecNoneNicheWord).length = 8 by simp]; rfl
  have hm10 := reconstruct_32_direct ((raw48.drop 8).take 32) (sretPtr + 0x10#64) hmid32
  have hrec48 := reconstruct_48_spe_ik raw48 (sretPtr + 8#64) hraw48
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm10 hrec48 ⊢
  have hpack := pack_sret_none_wand (block := m.Block) (sretPtr := sretPtr) (raw48 := raw48) (tail192 := tail192) hsret ht192
  refine reaches_entails_rest (by dsimp only [ptsToU64, vecNoneNicheWord] at hsret0 hpack; sep_rw [Entails.of_eq hsret0]; sep_rw [hm10]; sep_rw [hrec48]; sep_rw [hpack]; exact Entails.rfl) <|
    reaches_forget_bytes_r (e.spF + 0x80#64) _ 32 hmid32 (by sep_frame; exact Entails.rfl) <|
    reaches_forget_bytes_r (e.spF + 0x128#64) raw48 48 hraw48 (by sep_frame; exact Entails.rfl) ?_
  have hm368 : (ptsToUninit (e.spF + 0x80#64) 32 ∗ ptsToUninit (e.spF + 0xa0#64) 136 ∗ ptsToUninit (e.spF + 0x128#64) 48 ∗ ptsToUninit (e.spF + 0x158#64) 152) = ptsToUninit (e.spF + 0x80#64) 368 := by
    conv_rhs => rw [ptsToUninit_add (addr := e.spF + 0x80#64) (m := 32) (n := 336) (by decide), ptsToUninit_add (addr := e.spF + 0x80#64 + 32#64) (m := 136) (n := 200) (by decide), ptsToUninit_add (addr := e.spF + 0x80#64 + 32#64 + 136#64) (m := 48) (n := 152) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_entails_rest (by sep_rw [Entails.of_eq hm368]; exact Entails.rfl) <|
    spill8ac_to_frameAac_r e.spF baseKey.bytes.toList w10 w14 w18 w1c w30 w34 w20 w38 ptrBk ptrMsg ptrIk hsp608 baseKey.bytes.toList_length (by sep_frame; exact Entails.rfl) ?_
  cases kyberOpt with
  | none =>
    dsimp only [OptBoxSliceRegOwn]; sym_open_inv as ⟨hx28_0⟩; conv in regsOwn _ => rw [hx28_0]
    sym_branch hb; sym_steps to 0xaac; refine reaches_with_regs fun r1 hr1 => ?_
    rw [show r.x22 = r1.x22 by rw [hr1], show r.x26 = r1.x26 by rw [hr1], show r.x23 = r1.x23 by rw [hr1]]
    exact Reaches.mono_pre (by sep_perm) (pksm_cleanup_from_aac (Out := PreKeySignalMessageOptOwn m.Block sretPtr none ∗ Out) e r1 ptrBk ptrMsg ptrIk
      (by rw [hr1]) (by rw [hr1]) (by rw [hr1]; exact hsimd_r) (by rw [sepConj_assoc]; exact hOut))
  | some kp =>
    dsimp only [OptBoxSliceRegOwn]
    refine Reaches.assert_pure (φ := r.x28 ≠ 0#64) (by sep_rw [boxSliceRetOwn_ptr_ne_zero]; sep_frame) fun hnz28 => ?_
    sym_branch hb
    · refine reaches_with_regs fun r1 hr1 => ?_
      rw [show r.x28 = r1.x28 by rw [hr1], show r.x25 = r1.x25 by rw [hr1], show r.x22 = r1.x22 by rw [hr1], show r.x26 = r1.x26 by rw [hr1], show r.x23 = r1.x23 by rw [hr1]]
      exact Reaches.mono_pre (by sep_perm) (pksm_free_kyber_at_a98 (Out := PreKeySignalMessageOptOwn m.Block sretPtr none ∗ Out) e r1 ptrBk ptrMsg ptrIk kp
        (by rw [hr1]) (by rw [hr1]) (by rw [hr1]; exact hsimd_r) (by rw [sepConj_assoc]; exact hOut))
    · simp only [bne_eq_false_iff_eq] at hb; exact absurd hb hnz28

set_option maxHeartbeats 350000 in
theorem pksm_sm_err_at_a74 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (sretPtr ptrBk ptrMsg ptrIk kyberPtr kyberLen : BitVec 64)
    (raw48 tail64 : List (BitVec 8)) (baseKey idKey : PublicKey) (kyberOpt : Option KyberPayload)
    (w10 w14 w18 w1c w30 w34 : BitVec 32) (w20 : BitVec 64) (pa_sm sa_sm : Nat)
    (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (hraw48 : raw48.length = 48) (ht64 : tail64.length = 64)
    (hpa_e : e.pa ≤ pa_sm) (hsa_e : e.sa ≤ sa_sm)
    (hsp_r : r.sp = e.spF) (hx29_r : r.x29 = e.spF + 0x200#64) (hx19_r : r.x19 = sretPtr)
    (hx28_r : r.x28 = kyberPtr) (hsimd_r : Simd9To15Eq e.rb0 r)
    (hOut : ∀ paOut saOut, e.pa ≤ paOut → e.sa ≤ saOut →
      PreKeySignalMessageOptOwn m.Block sretPtr none ∗ Out ∗ m.Heap paOut saOut ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0xa74#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗
        ptsToUninit e.spF 12 ∗ PksmBaseKeySpill e.spF baseKey.bytes.toList ∗
        ptsToU32 (e.spF + 0x10#64) .full w10 ∗ ptsToU32 (e.spF + 0x14#64) .full w14 ∗ ptsToU32 (e.spF + 0x18#64) .full w18 ∗ ptsToU32 (e.spF + 0x1c#64) .full w1c ∗
        ptsToU64 (e.spF + 0x20#64) .full w20 ∗ ptsToUninit (e.spF + 0x28#64) 8 ∗ ptsToU32 (e.spF + 0x30#64) .full w30 ∗ ptsToU32 (e.spF + 0x34#64) .full w34 ∗
        ptsToU64 (e.spF + 0x38#64) .full kyberLen ∗ ptsToUninit (e.spF + 0x40#64) 4 ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗ ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗
        ptsToUninit (e.spF + 0x69#64) 7 ∗ ptsToUninit (e.spF + 0x76#64) 2 ∗ ptsToUninit (e.spF + 0x7f#64) 1 ∗
        ptsTo (e.spF + 0x80#64) .full idKey.bytes.toList ∗ ptsTo (e.spF + 0xa0#64) .full raw48 ∗ ptsToUninit (e.spF + 0xd0#64) 88 ∗
        ptsToU64 (e.spF + 0x128#64) .full vecNoneNicheWord ∗ ptsTo (e.spF + 0x130#64) .full raw48 ∗ ptsTo (e.spF + 0x160#64) .full tail64 ∗ ptsToUninit (e.spF + 0x1a0#64) 80 ∗
        ptsToU64 (e.spF + 0x1f8#64) .full ptrIk ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        (ptsTo (sretPtr + 8#64) .full raw48 -∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full) ∗
        ptsToUninit sretPtr 248 ∗ OptBoxSliceRegOwn m.Block kyberPtr kyberLen kyberOpt ∗
        SomeCleanupVecOwn m.Block r.x22 ptrMsg ∗ SomeCleanupVecOwn m.Block r.x26 ptrIk ∗ SomeCleanupVecOwn m.Block r.x23 ptrBk ∗ m.Heap pa_sm sa_sm ∗ Out) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hsp608 := e.sp608_bd; have hspF_al := e.spF_al
  have ha0_48 : (e.spF + 0xa0#64).toNat + 48 ≤ 2 ^ 64 := add_off_bd (off := 0xa0) (by omega)
  rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 240) (by decide), ptsToUninit_add (addr := sretPtr + 8#64) (m := 16) (n := 224) (by decide), ptsToUninit_add (addr := sretPtr + 8#64 + 16#64) (m := 16) (n := 208) (by decide), ptsToUninit_add (addr := sretPtr + 8#64 + 16#64 + 16#64) (m := 16) (n := 192) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_materialize_r (sretPtr + 0x38#64) 192 (by sep_frame; exact Entails.rfl) fun tail192 ht192 => ?_
  refine reaches_rw_regs (show r = { r with sp := e.spF, x29 := e.spF + 0x200#64, x19 := sretPtr, x28 := kyberPtr } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx28_r; subst hsp_r hx29_r hx19_r hx28_r; rfl) ?_
  sym_steps to 0xa94
  have hrec48 := reconstruct_48_ldp_q3 raw48 (sretPtr + 8#64) hraw48
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrec48 ⊢
  have hpack := pack_sret_none_wand (block := m.Block) (sretPtr := sretPtr) (raw48 := raw48) (tail192 := tail192) hsret ht192
  have hheap_down := m.Heap_mono hpa_e hsa_e
  refine reaches_entails_rest (by dsimp only [ptsToU64] at hpack; sep_rw [hrec48]; sep_rw [hpack]; sep_rw [hheap_down]; exact Entails.rfl) <|
    reaches_forget_bytes_r (e.spF + 0x80#64) _ 32 idKey.bytes.toList_length (by sep_frame; exact Entails.rfl) <|
    reaches_forget_bytes_r (e.spF + 0xa0#64) raw48 48 hraw48 (by sep_frame; exact Entails.rfl) <|
    reaches_forget_u64_r (e.spF + 0x128#64) _ (by sep_frame; exact Entails.rfl) <|
    reaches_forget_bytes_r (e.spF + 0x130#64) raw48 48 hraw48 (by sep_frame; exact Entails.rfl) <|
    reaches_forget_bytes_r (e.spF + 0x160#64) tail64 64 ht64 (by sep_frame; exact Entails.rfl) ?_
  have hm368 : (ptsToUninit (e.spF + 0x80#64) 32 ∗ ptsToUninit (e.spF + 0xa0#64) 48 ∗ ptsToUninit (e.spF + 0xd0#64) 88 ∗ ptsToUninit (e.spF + 0x128#64) 8 ∗ ptsToUninit (e.spF + 0x130#64) 48 ∗ ptsToUninit (e.spF + 0x160#64) 64 ∗ ptsToUninit (e.spF + 0x1a0#64) 80) = ptsToUninit (e.spF + 0x80#64) 368 := by
    conv_rhs =>
      rw [ptsToUninit_add (addr := e.spF + 0x80#64) (m := 32) (n := 336) (by decide), ptsToUninit_add (addr := e.spF + 0x80#64 + 32#64) (m := 48) (n := 288) (by decide), ptsToUninit_add (addr := e.spF + 0x80#64 + 32#64 + 48#64) (m := 88) (n := 200) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [ptsToUninit_add (addr := e.spF + 0x128#64) (m := 8) (n := 192) (by decide), ptsToUninit_add (addr := e.spF + 0x128#64 + 8#64) (m := 48) (n := 144) (by decide), ptsToUninit_add (addr := e.spF + 0x128#64 + 8#64 + 48#64) (m := 64) (n := 80) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_entails_rest (by sep_rw [Entails.of_eq hm368]; exact Entails.rfl) <|
    spill8ac_to_frameAac_r e.spF baseKey.bytes.toList w10 w14 w18 w1c w30 w34 w20 kyberLen ptrBk ptrMsg ptrIk hsp608 baseKey.bytes.toList_length (by sep_frame; exact Entails.rfl) ?_
  cases kyberOpt with
  | none =>
    dsimp only [OptBoxSliceRegOwn]; sym_open_inv as ⟨hk0⟩; subst hk0; sym_branch hb; refine reaches_with_regs fun r1 hr1 => ?_
    rw [show r.x22 = r1.x22 by rw [hr1], show r.x26 = r1.x26 by rw [hr1], show r.x23 = r1.x23 by rw [hr1]]
    exact Reaches.mono_pre (by sep_perm) (pksm_cleanup_from_aac (Out := PreKeySignalMessageOptOwn m.Block sretPtr none ∗ Out) e r1 ptrBk ptrMsg ptrIk
      (by rw [hr1]) (by rw [hr1]) (by rw [hr1]; exact hsimd_r) (by rw [sepConj_assoc]; exact hOut e.pa e.sa (Nat.le_refl _) (Nat.le_refl _)))
  | some kp =>
    dsimp only [OptBoxSliceRegOwn]
    refine Reaches.assert_pure (φ := kyberPtr ≠ 0#64) (by sep_rw [boxSliceRetOwn_ptr_ne_zero]; sep_frame) fun hnz28 => ?_
    sym_branch hb
    · rw [beq_iff_eq] at hb; exact absurd hb hnz28
    · refine reaches_with_regs fun r1 hr1 => ?_
      rw [show kyberPtr = r1.x28 by rw [hr1], show kyberLen = r1.x25 by rw [hr1], show r.x22 = r1.x22 by rw [hr1], show r.x26 = r1.x26 by rw [hr1], show r.x23 = r1.x23 by rw [hr1]]
      exact Reaches.mono_pre (by sep_perm) (pksm_free_kyber_at_a98 (Out := PreKeySignalMessageOptOwn m.Block sretPtr none ∗ Out) e r1 ptrBk ptrMsg ptrIk kp
        (by rw [hr1]) (by rw [hr1]) (by rw [hr1]; exact hsimd_r) (by rw [sepConj_assoc]; exact hOut e.pa e.sa (Nat.le_refl _) (Nat.le_refl _)))

/-! ## 3. `+0x918..+0x9f8` `serialized` Clone & `248`-Byte `PreKeySignalMessageOwn` Assembly -/

private theorem split_sret_248 (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 248 =
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 0x08#64) 16 ∗ ptsToUninit (sretPtr + 0x18#64) 16 ∗ ptsToUninit (sretPtr + 0x28#64) 16 ∗
       ptsToUninit (sretPtr + 0x38#64) 16 ∗ ptsToUninit (sretPtr + 0x48#64) 16 ∗ ptsToUninit (sretPtr + 0x58#64) 16 ∗ ptsToUninit (sretPtr + 0x68#64) 16 ∗
       ptsToUninit (sretPtr + 0x78#64) 8 ∗ ptsToUninit (sretPtr + 0x80#64) 16 ∗ ptsToUninit (sretPtr + 0x90#64) 16 ∗ ptsToUninit (sretPtr + 0xa0#64) 4 ∗
       ptsToUninit (sretPtr + 0xa4#64) 4 ∗ ptsToUninit (sretPtr + 0xa8#64) 4 ∗ ptsToUninit (sretPtr + 0xac#64) 3 ∗ ptsToUninit (sretPtr + 0xaf#64) 1 ∗
       ptsToUninit (sretPtr + 0xb0#64) 1 ∗ ptsToUninit (sretPtr + 0xb1#64) 4 ∗ ptsToUninit (sretPtr + 0xb5#64) 2 ∗ ptsToUninit (sretPtr + 0xb7#64) 8 ∗
       ptsToUninit (sretPtr + 0xbf#64) 8 ∗ ptsToUninit (sretPtr + 0xc7#64) 1 ∗ ptsToUninit (sretPtr + 0xc8#64) 16 ∗ ptsToUninit (sretPtr + 0xd8#64) 16 ∗
       ptsToUninit (sretPtr + 0xe8#64) 8 ∗ ptsToUninit (sretPtr + 0xf0#64) 1 ∗ ptsToUninit (sretPtr + 0xf1#64) 7) := by
  rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 240) (by decide), ptsToUninit_add (addr := sretPtr + 8#64) (m := 16) (n := 224) (by decide), ptsToUninit_add (addr := sretPtr + 8#64 + 16#64) (m := 16) (n := 208) (by decide), ptsToUninit_add (addr := sretPtr + 8#64 + 16#64 + 16#64) (m := 16) (n := 192) (by decide), ptsToUninit_add (addr := sretPtr + 8#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 176) (by decide), ptsToUninit_add (addr := sretPtr + 8#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 160) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := sretPtr + 0x58#64) (m := 16) (n := 144) (by decide), ptsToUninit_add (addr := sretPtr + 0x58#64 + 16#64) (m := 16) (n := 128) (by decide), ptsToUninit_add (addr := sretPtr + 0x58#64 + 16#64 + 16#64) (m := 8) (n := 120) (by decide), ptsToUninit_add (addr := sretPtr + 0x58#64 + 16#64 + 16#64 + 8#64) (m := 16) (n := 104) (by decide), ptsToUninit_add (addr := sretPtr + 0x58#64 + 16#64 + 16#64 + 8#64 + 16#64) (m := 16) (n := 88) (by decide), ptsToUninit_add (addr := sretPtr + 0x58#64 + 16#64 + 16#64 + 8#64 + 16#64 + 16#64) (m := 4) (n := 84) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := sretPtr + 0xa4#64) (m := 4) (n := 80) (by decide), ptsToUninit_add (addr := sretPtr + 0xa4#64 + 4#64) (m := 4) (n := 76) (by decide), ptsToUninit_add (addr := sretPtr + 0xa4#64 + 4#64 + 4#64) (m := 3) (n := 73) (by decide), ptsToUninit_add (addr := sretPtr + 0xa4#64 + 4#64 + 4#64 + 3#64) (m := 1) (n := 72) (by decide), ptsToUninit_add (addr := sretPtr + 0xa4#64 + 4#64 + 4#64 + 3#64 + 1#64) (m := 1) (n := 71) (by decide), ptsToUninit_add (addr := sretPtr + 0xa4#64 + 4#64 + 4#64 + 3#64 + 1#64 + 1#64) (m := 4) (n := 67) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := sretPtr + 0xb5#64) (m := 2) (n := 65) (by decide), ptsToUninit_add (addr := sretPtr + 0xb5#64 + 2#64) (m := 8) (n := 57) (by decide), ptsToUninit_add (addr := sretPtr + 0xb5#64 + 2#64 + 8#64) (m := 8) (n := 49) (by decide), ptsToUninit_add (addr := sretPtr + 0xb5#64 + 2#64 + 8#64 + 8#64) (m := 1) (n := 48) (by decide), ptsToUninit_add (addr := sretPtr + 0xb5#64 + 2#64 + 8#64 + 8#64 + 1#64) (m := 16) (n := 32) (by decide), ptsToUninit_add (addr := sretPtr + 0xb5#64 + 2#64 + 8#64 + 8#64 + 1#64 + 16#64) (m := 16) (n := 16) (by decide), ptsToUninit_add (addr := sretPtr + 0xb5#64 + 2#64 + 8#64 + 8#64 + 1#64 + 16#64 + 16#64) (m := 8) (n := 8) (by decide), ptsToUninit_add (addr := sretPtr + 0xb5#64 + 2#64 + 8#64 + 8#64 + 1#64 + 16#64 + 16#64 + 8#64) (m := 1) (n := 7) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem pack_baseKey_32 (p : BitVec 64) (pk : PublicKey)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (hp32 : p.toNat + 32 ≤ 2 ^ 64)
    (hbs : pk.bytes.toList = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) :
    (ptsTo p .full [b0, b1, b2] ∗ ptsTo (p + 3#64) .full [b3, b4, b5, b6] ∗ ptsTo (p + 7#64) .full [b7] ∗ ptsTo (p + 8#64) .full [b8] ∗
     ptsTo (p + 9#64) .full [b9, b10, b11, b12] ∗ ptsTo (p + 13#64) .full [b13, b14] ∗ ptsTo (p + 15#64) .full [b15, b16, b17, b18, b19, b20, b21, b22] ∗
     ptsTo (p + 23#64) .full [b23, b24, b25, b26, b27, b28, b29, b30] ∗ ptsTo (p + 31#64) .full [b31]) ⊢ PublicKeyAt p .full pk := by
  dsimp only [PublicKeyAt]; refine pure_sepConj_intro_left hp32 ?_; rw [hbs]
  have j1 := (ptsTo_append (addr := p + 23#64) (dq := .full) (bs1 := [b23, b24, b25, b26, b27, b28, b29, b30]) (bs2 := [b31]) (by simp)).symm
  rw [show ([b23, b24, b25, b26, b27, b28, b29, b30] : List (BitVec 8)).length = 8 from rfl, show (p + 23#64) + 8#64 = p + 31#64 by bv_omega] at j1
  have j2 := (ptsTo_append (addr := p + 15#64) (dq := .full) (bs1 := [b15, b16, b17, b18, b19, b20, b21, b22]) (bs2 := [b23, b24, b25, b26, b27, b28, b29, b30, b31]) (by simp)).symm
  rw [show ([b15, b16, b17, b18, b19, b20, b21, b22] : List (BitVec 8)).length = 8 from rfl, show (p + 15#64) + 8#64 = p + 23#64 by bv_omega] at j2
  have j3 := (ptsTo_append (addr := p + 13#64) (dq := .full) (bs1 := [b13, b14]) (bs2 := [b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) (by simp)).symm
  rw [show ([b13, b14] : List (BitVec 8)).length = 2 from rfl, show (p + 13#64) + 2#64 = p + 15#64 by bv_omega] at j3
  have j4 := (ptsTo_append (addr := p + 9#64) (dq := .full) (bs1 := [b9, b10, b11, b12]) (bs2 := [b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) (by simp)).symm
  rw [show ([b9, b10, b11, b12] : List (BitVec 8)).length = 4 from rfl, show (p + 9#64) + 4#64 = p + 13#64 by bv_omega] at j4
  have j5 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := [b8]) (bs2 := [b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) (by simp)).symm
  rw [show ([b8] : List (BitVec 8)).length = 1 from rfl, show (p + 8#64) + 1#64 = p + 9#64 by bv_omega] at j5
  have j6 := (ptsTo_append (addr := p + 7#64) (dq := .full) (bs1 := [b7]) (bs2 := [b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) (by simp)).symm
  rw [show ([b7] : List (BitVec 8)).length = 1 from rfl, show (p + 7#64) + 1#64 = p + 8#64 by bv_omega] at j6
  have j7 := (ptsTo_append (addr := p + 3#64) (dq := .full) (bs1 := [b3, b4, b5, b6]) (bs2 := [b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) (by simp)).symm
  rw [show ([b3, b4, b5, b6] : List (BitVec 8)).length = 4 from rfl, show (p + 3#64) + 4#64 = p + 7#64 by bv_omega] at j7
  have j8 := (ptsTo_append (addr := p) (dq := .full) (bs1 := [b0, b1, b2]) (bs2 := [b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) (by simp)).symm
  rw [show ([b0, b1, b2] : List (BitVec 8)).length = 3 from rfl] at j8
  simp only [List.cons_append, List.nil_append] at j1 j2 j3 j4 j5 j6 j7 j8
  sep_rw [Entails.of_eq j1]; sep_rw [Entails.of_eq j2]; sep_rw [Entails.of_eq j3]; sep_rw [Entails.of_eq j4]
  sep_rw [Entails.of_eq j5]; sep_rw [Entails.of_eq j6]; sep_rw [Entails.of_eq j7]; sep_rw [Entails.of_eq j8]; exact Entails.rfl

private theorem pack_optKyber_none_at_90 (block : BitVec 64 → Nat → SepProp)
    (ptr ptrW lenW : BitVec 64) (kpkVal : BitVec 32) (pad4 : List (BitVec 8)) (h24 : ptr.toNat + 24 ≤ 2 ^ 64) (hpad : pad4.length = 4) :
    (ptsToU64 ptr .full ptrW ∗ ptsToU64 (ptr + 8#64) .full lenW ∗ ptsToU32 (ptr + 16#64) .full kpkVal ∗ ptsTo (ptr + 20#64) .full pad4 ∗ OptBoxSliceRegOwn block ptrW lenW none) ⊢
    OptKyberPayloadOwn block ptr .full none := by
  dsimp only [OptBoxSliceRegOwn, OptKyberPayloadOwn]
  rw [show (ptsToU64 ptr .full ptrW ∗ ptsToU64 (ptr + 8#64) .full lenW ∗ ptsToU32 (ptr + 16#64) .full kpkVal ∗ ptsTo (ptr + 20#64) .full pad4 ∗ (⌜ptrW = 0#64⌝ ∗ emp)) =
    (⌜ptrW = 0#64⌝ ∗ ptsToU64 ptr .full ptrW ∗ ptsToU64 (ptr + 8#64) .full lenW ∗ ptsToU32 (ptr + 16#64) .full kpkVal ∗ ptsTo (ptr + 20#64) .full pad4) by sep_perm]
  refine pure_sepConj_elim_left fun hp0 => ?_; subst hp0
  have j1 := (ptsTo_append (addr := ptr + 16#64) (dq := .full) (bs1 := leBytes32 kpkVal) (bs2 := pad4) (by simp [hpad])).symm
  rw [show (leBytes32 kpkVal).length = 4 by simp, show (ptr + 16#64) + 4#64 = ptr + 20#64 by bv_omega] at j1
  have j2 := (ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := leBytes64 lenW) (bs2 := leBytes32 kpkVal ++ pad4) (by simp [hpad])).symm
  rw [show (leBytes64 lenW).length = 8 by simp, show (ptr + 8#64) + 8#64 = ptr + 16#64 by bv_omega] at j2
  dsimp only [ptsToU64, ptsToU32]; sep_rw [Entails.of_eq j1]; sep_rw [Entails.of_eq j2]
  refine Entails.trans ?_ (sepExists_intro _ (leBytes64 lenW ++ (leBytes32 kpkVal ++ pad4)))
  exact pure_sepConj_intro_left ⟨h24, by simp [hpad]⟩ (by sep_frame)

private theorem pack_optKyber_at_90 (block : BitVec 64 → Nat → SepProp)
    (ptr ptrW lenW : BitVec 64) (kpkVal : BitVec 32) (pad4 : List (BitVec 8))
    (kpkOpt : Option (BitVec 32)) (kctOpt : Option (List (BitVec 8)))
    (h24 : ptr.toNat + 24 ≤ 2 ^ 64) (hpad : pad4.length = 4) (hkpk_v : ∀ k, kpkOpt = some k → kpkVal = k) :
    (ptsTo ptr .full (leBytes64 ptrW ++ leBytes64 lenW) ∗ ptsToU32 (ptr + 16#64) .full kpkVal ∗ ptsTo (ptr + 20#64) .full pad4 ∗
     OptBoxSliceRegOwn block ptrW lenW (kyberPayloadOf kpkOpt kctOpt)) ⊢ OptKyberPayloadOwn block ptr .full (kyberPayloadOf kpkOpt kctOpt) := by
  rw [ptsTo_append (by simp), show (leBytes64 ptrW).length = 8 by simp, sepConj_assoc]
  cases hkpk : kpkOpt with
  | none => exact pack_optKyber_none_at_90 block ptr ptrW lenW kpkVal pad4 h24 hpad
  | some kId =>
    cases hkct : kctOpt with
    | none => exact pack_optKyber_none_at_90 block ptr ptrW lenW kpkVal pad4 h24 hpad
    | some kct =>
      dsimp only [kyberPayloadOf, OptBoxSliceRegOwn, OptKyberPayloadOwn]; rw [hkpk_v kId hkpk]
      have hbox := rustBoxSliceOwn_of_ret (block := block) (hdrPtr := ptr) (retPtr := ptrW) (retLen := lenW) (bs := kct) (by omega)
      dsimp only [ptsToU64] at hbox
      refine Entails.trans (by sep_perm : _ ⊢ (ptsTo ptr .full (leBytes64 ptrW) ∗ ptsTo (ptr + 8#64) .full (leBytes64 lenW) ∗ BoxSliceRetOwn block ptrW lenW kct) ∗ ptsToU32 (ptr + 16#64) .full kId ∗ ptsTo (ptr + 20#64) .full pad4) ?_
      sep_rw [hbox]; refine Entails.trans ?_ (sepExists_intro _ pad4)
      exact pure_sepConj_intro_left ⟨h24, hpad⟩ (by sep_frame)

set_option maxHeartbeats 400000 in
private theorem pksm_pack_from_95c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx PostRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r95c : MachineRegs) (sretPtr slicePtr retPtr retLen : BitVec 64) (dqSlice : Dfrac)
    (vb : BitVec 8) (protoBs raw112 pad4 pad7 : List (BitVec 8)) (pOut : ProtoPreKeySignalMessage)
    (sid kpkVal pkVal : BitVec 32) (msgLen pqCap pa_rem sa_rem : Nat)
    (capBk ptrBk capIk ptrIk capMsg ptrMsg kyberPtr kyberLen : BitVec 64)
    (baseKey idKey : PublicKey) (inner : SignalMessage)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (hraw112 : raw112.length = 112) (hpad4 : pad4.length = 4) (hpad7 : pad7.length = 7)
    (hbs_eq : baseKey.bytes.toList = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
    (hkpk_v : ∀ k, pOut.kyberPreKeyId = some k → kpkVal = k) (hpk_v : ∀ v, pOut.preKeyId = some v → pkVal = v)
    (hpa_e : e.pa ≤ pa_rem) (hsa_e : e.sa ≤ sa_rem)
    (hr_eq : r95c = { r95c with x0 := retPtr, x1 := retLen, x8 := pkVal.zeroExtend 64, x9 := (word32OfBytesLE [b3, b4, b5, b6] 0).zeroExtend 64, x10 := (pOut.registrationId.getD 0#32).zeroExtend 64, x11 := (optU32Tag pOut.preKeyId).zeroExtend 64, x19 := sretPtr, x22 := capMsg, x23 := capBk, x26 := capIk, x27 := vb.zeroExtend 64, x28 := kyberPtr, x29 := e.spF + 0x200#64, sp := e.spF, simd := { r95c.simd with v0 := word128OfBytesLE idKey.bytes.toList 0, v1 := word128OfBytesLE idKey.bytes.toList 16 } })
    (hsimd : Simd9To15Eq e.rb0 r95c)
    (hparse_ok : pksmParse (vb :: protoBs) = some { messageVersion := vb >>> 4, registrationId := pOut.registrationId.getD 0#32, preKeyId := pOut.preKeyId, signedPreKeyId := sid, kyberPayload := kyberPayloadOf pOut.kyberPreKeyId pOut.kyberCiphertext, baseKey := baseKey, identityKey := ⟨idKey⟩, message := inner, serialized := vb :: protoBs })
    (hPostOut : ∀ paOut saOut, e.pa ≤ paOut → e.sa ≤ saOut → PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse (vb :: protoBs)) ∗ (ptsTo slicePtr dqSlice (vb :: protoBs) ∗ PostRest) ∗ m.Heap paOut saOut ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x95c#64)
      (ctx ∗ regsOwn r95c ∗ StackBelow e.spF (e.stackCap - 608) ∗
        ptsToUninit e.spF 12 ∗ ptsTo (e.spF + 0x0c#64) .full (leBytes32 (b7.zeroExtend 32) ++ leBytes32 kpkVal) ∗ ptsTo (e.spF + 0x14#64) .full (leBytes32 (optU32Tag pOut.preKeyId) ++ leBytes32 pkVal) ∗
        ptsToU32 (e.spF + 0x1c#64) .full sid ∗ ptsToU64 (e.spF + 0x20#64) .full (BitVec.ofNat 64 msgLen) ∗ ptsToUninit (e.spF + 0x28#64) 8 ∗ ptsToU32 (e.spF + 0x30#64) .full (optU32Tag pOut.registrationId) ∗
        ptsToU32 (e.spF + 0x34#64) .full (pOut.registrationId.getD 0#32) ∗ ptsToU64 (e.spF + 0x38#64) .full kyberLen ∗ ptsToUninit (e.spF + 0x40#64) 4 ∗ ptsToU32 (e.spF + 0x44#64) .full (b8.zeroExtend 32) ∗
        ptsTo (e.spF + 0x48#64) .full [b15, b16, b17, b18, b19, b20, b21, b22] ∗ ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗ ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗
        ptsTo (e.spF + 0x60#64) .full [b23, b24, b25, b26, b27, b28, b29, b30] ∗ ptsTo (e.spF + 0x68#64) .full [b31] ∗ ptsToUninit (e.spF + 0x69#64) 7 ∗
        ptsTo (e.spF + 0x70#64) .full [b9, b10, b11, b12] ∗ ptsTo (e.spF + 0x74#64) .full [b13, b14] ∗ ptsToUninit (e.spF + 0x76#64) 2 ∗ ptsTo (e.spF + 0x78#64) .full [b0, b1, b2, b3, b4, b5, b6] ∗
        ptsToUninit (e.spF + 0x7f#64) 1 ∗ ptsTo (e.spF + 0x80#64) .full idKey.bytes.toList ∗ ptsTo (e.spF + 0xa0#64) .full raw112 ∗ ptsToUninit (e.spF + 0x110#64) 224 ∗ ptsToU64 (e.spF + 0x1f8#64) .full ptrIk ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        ((ptsToU64 sretPtr .full (BitVec.ofNat 64 pqCap) ∗ ptsTo (sretPtr + 8#64) .full raw112) -∗ SignalMessageOwn m.Block sretPtr .full inner inner.addresses) ∗
        ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 pqCap)) ∗
        ptsToUninit (sretPtr + 0x08#64) 16 ∗ ptsToUninit (sretPtr + 0x18#64) 16 ∗ ptsToUninit (sretPtr + 0x28#64) 16 ∗
        ptsToUninit (sretPtr + 0x38#64) 16 ∗ ptsToUninit (sretPtr + 0x48#64) 16 ∗ ptsToUninit (sretPtr + 0x58#64) 16 ∗
        ptsToUninit (sretPtr + 0x68#64) 16 ∗ ptsToUninit (sretPtr + 0x78#64) 8 ∗ ptsToUninit (sretPtr + 0x80#64) 16 ∗
        ptsToUninit (sretPtr + 0x90#64) 16 ∗ ptsToUninit (sretPtr + 0xa0#64) 4 ∗ ptsTo (sretPtr + 0xa4#64) .full pad4 ∗
        ptsTo (sretPtr + 0xa8#64) .full [b0, b1, b2] ∗ ptsToUninit (sretPtr + 0xab#64) 4 ∗
        ptsToUninit (sretPtr + 0xaf#64) 1 ∗ ptsToUninit (sretPtr + 0xb0#64) 1 ∗ ptsToUninit (sretPtr + 0xb1#64) 4 ∗
        ptsToUninit (sretPtr + 0xb5#64) 2 ∗ ptsToUninit (sretPtr + 0xb7#64) 8 ∗ ptsToUninit (sretPtr + 0xbf#64) 8 ∗
        ptsToUninit (sretPtr + 0xc7#64) 1 ∗ ptsToUninit (sretPtr + 0xc8#64) 16 ∗ ptsToUninit (sretPtr + 0xd8#64) 16 ∗
        ptsToUninit (sretPtr + 0xe8#64) 8 ∗ ptsToUninit (sretPtr + 0xf0#64) 1 ∗ ptsTo (sretPtr + 0xf1#64) .full pad7 ∗
        BoxSliceRetOwn m.Block retPtr retLen (vb :: protoBs) ∗ ptsTo slicePtr dqSlice (vb :: protoBs) ∗
        SomeCleanupVecOwn m.Block capBk ptrBk ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗ SomeCleanupVecOwn m.Block capMsg ptrMsg ∗
        OptBoxSliceRegOwn m.Block kyberPtr kyberLen (kyberPayloadOf pOut.kyberPreKeyId pOut.kyberCiphertext) ∗ m.Heap pa_rem sa_rem ∗ PostRest) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hsp608 := e.sp608_bd; have hspF_al := e.spF_al
  have ha0_112 : (e.spF + 0xa0#64).toNat + 112 ≤ 2 ^ 64 := add_off_bd (off := 0xa0) (by omega)
  have hid_len : idKey.bytes.toList.length = 32 := idKey.bytes.toList_length
  refine reaches_rw_regs hr_eq ?_
  sym_steps to 0x9f4; dsimp only [Carbon.Pure.readSlice, List.drop, List.take, List.headD]
  simp only [zext64_trunc8, trunc16_zext64, le16_w16, le32_w32, le64_w64, and1_optU32Tag_32, vb64_lsr4_trunc8]
  have hsm_q7 := reconstruct_112_ldp_q7 raw112 (sretPtr + 8#64) hraw112
  have hik_pk := reconstruct_32_ldp_stur idKey.bytes.toList (sretPtr + 0xc8#64) hid_len
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsm_q7 hik_pk ⊢
  have hsm_mp : (ptsToU64 sretPtr .full (BitVec.ofNat 64 pqCap) ∗ ptsTo (sretPtr + 8#64) .full raw112 ∗
      ((ptsToU64 sretPtr .full (BitVec.ofNat 64 pqCap) ∗ ptsTo (sretPtr + 8#64) .full raw112) -∗ SignalMessageOwn m.Block sretPtr .full inner inner.addresses)) ⊢
      SignalMessageOwn m.Block sretPtr .full inner inner.addresses := by rw [← sepConj_assoc, Carbon.sepConj_comm]; exact sepImp_mp _ _
  have hopk := pack_optPreKeyId (sretPtr + 0x78#64) (optU32Tag pOut.preKeyId) pkVal pOut.preKeyId (add_off_bd (off := 0x78) (by omega)) (by cases hp : pOut.preKeyId with | none => rfl | some v => exact ⟨rfl, hpk_v v hp⟩)
  have hser_box : (ptsTo (sretPtr + 0x80#64) .full (leBytes64 retPtr ++ leBytes64 retLen) ∗ BoxSliceRetOwn m.Block retPtr retLen (vb :: protoBs)) ⊢
      RustBoxSliceOwn m.Block (sretPtr + 0x80#64) .full (vb :: protoBs) := by
    rw [ptsTo_append (by simp), show (leBytes64 retPtr).length = 8 by simp, sepConj_assoc]
    exact rustBoxSliceOwn_of_ret (block := m.Block) (hdrPtr := sretPtr + 0x80#64) (retPtr := retPtr) (retLen := retLen) (bs := vb :: protoBs) (add_off_bd (off := 0x80) (by omega))
  have hkyb_pack := pack_optKyber_at_90 m.Block (sretPtr + 0x90#64) kyberPtr kyberLen kpkVal pad4 pOut.kyberPreKeyId pOut.kyberCiphertext (add_off_bd (off := 0x90) (by omega)) hpad4 hkpk_v
  have hbk_pack := pack_baseKey_32 (sretPtr + 0xa8#64) baseKey b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 (add_off_bd (off := 0xa8) (by omega)) hbs_eq
  have hik_at : ptsTo (sretPtr + 0xc8#64) .full idKey.bytes.toList ⊢ IdentityKeyAt (sretPtr + 0xc8#64) .full ⟨idKey⟩ := pure_sepConj_intro_left (add_off_bd (off := 0xc8) (by omega)) Entails.rfl
  have he8_sp := (ptsToU32_pair_eq (sretPtr + 0xe8#64) (pOut.registrationId.getD 0#32) sid).symm
  have hp0c := ptsToU32_pair_eq (e.spF + 0x0c#64) (b7.zeroExtend 32) kpkVal
  have hp14 := ptsToU32_pair_eq (e.spF + 0x14#64) (optU32Tag pOut.preKeyId) pkVal
  have hspill_eq : PksmBaseKeySpill e.spF baseKey.bytes.toList =
      (ptsToU32 (e.spF + 0x0c#64) .full (b7.zeroExtend 32) ∗ ptsToU32 (e.spF + 0x44#64) .full (b8.zeroExtend 32) ∗
       ptsTo (e.spF + 0x48#64) .full [b15, b16, b17, b18, b19, b20, b21, b22] ∗ ptsTo (e.spF + 0x60#64) .full [b23, b24, b25, b26, b27, b28, b29, b30] ∗
       ptsTo (e.spF + 0x68#64) .full [b31] ∗ ptsTo (e.spF + 0x70#64) .full [b9, b10, b11, b12] ∗
       ptsTo (e.spF + 0x74#64) .full [b13, b14] ∗ ptsTo (e.spF + 0x78#64) .full [b0, b1, b2, b3, b4, b5, b6]) := by unfold PksmBaseKeySpill; rw [hbs_eq]; rfl
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hkyb_pack hbk_pack he8_sp hp0c hp14
  have hpm_pack : (SignalMessageOwn m.Block sretPtr .full inner inner.addresses ∗ OptPreKeyIdAt (sretPtr + 0x78#64) .full pOut.preKeyId ∗
      RustBoxSliceOwn m.Block (sretPtr + 0x80#64) .full (vb :: protoBs) ∗ OptKyberPayloadOwn m.Block (sretPtr + 0x90#64) .full (kyberPayloadOf pOut.kyberPreKeyId pOut.kyberCiphertext) ∗
      PublicKeyAt (sretPtr + 0xa8#64) .full baseKey ∗ IdentityKeyAt (sretPtr + 0xc8#64) .full ⟨idKey⟩ ∗ ptsToU32 (sretPtr + 0xe8#64) .full (pOut.registrationId.getD 0#32) ∗
      ptsToU32 (sretPtr + 0xec#64) .full sid ∗ ptsToU8 (sretPtr + 0xf0#64) .full (vb >>> 4) ∗ ptsTo (sretPtr + 0xf1#64) .full pad7) ⊢
      PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse (vb :: protoBs)) := by
    rw [hparse_ok]; unfold PreKeySignalMessageOptOwn PreKeySignalMessageOwn
    refine Entails.trans ?_ (sepExists_intro _ pad7)
    exact pure_sepConj_intro_left ⟨hsret, hpad7⟩ (by sep_frame)
  refine reaches_entails_rest (by
      dsimp only [ptsToU64, ptsToU32, ptsToU8] at hsm_mp hkyb_pack he8_sp hpm_pack ⊢
      sep_rw [hsm_q7]; sep_rw [hsm_mp]; sep_rw [hopk]; sep_rw [hser_box]; sep_rw [hkyb_pack]; sep_rw [hbk_pack]; sep_rw [hik_pk]; sep_rw [hik_at]; sep_rw [Entails.of_eq he8_sp]; sep_rw [hpm_pack]
      sep_rw [Entails.of_eq hp0c.symm]; sep_rw [Entails.of_eq hp14.symm]; sep_rw [Entails.of_eq hspill_eq.symm]; exact Entails.rfl) <|
    reaches_forget_bytes_r (e.spF + 0x80#64) _ 32 hid_len (by sep_frame; exact Entails.rfl) <|
    reaches_forget_bytes_r (e.spF + 0xa0#64) raw112 112 hraw112 (by sep_frame; exact Entails.rfl) ?_
  have hm368 : (ptsToUninit (e.spF + 0x80#64) 32 ∗ ptsToUninit (e.spF + 0xa0#64) 112 ∗ ptsToUninit (e.spF + 0x110#64) 224) = ptsToUninit (e.spF + 0x80#64) 368 := by
    conv_rhs => rw [ptsToUninit_add (addr := e.spF + 0x80#64) (m := 32) (n := 336) (by decide), ptsToUninit_add (addr := e.spF + 0x80#64 + 32#64) (m := 112) (n := 224) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hheap_down := m.Heap_mono hpa_e hsa_e
  refine reaches_entails_rest (by sep_rw [Entails.of_eq hm368]; sep_rw [hheap_down]; exact Entails.rfl) <|
    spill8ac_to_frameAac_r e.spF baseKey.bytes.toList kpkVal (optU32Tag pOut.preKeyId) pkVal sid (optU32Tag pOut.registrationId) (pOut.registrationId.getD 0#32) (BitVec.ofNat 64 msgLen) kyberLen ptrBk ptrMsg ptrIk hsp608 baseKey.bytes.toList_length (by sep_frame; exact Entails.rfl) ?_
  refine reaches_someCleanup_r m.Block capMsg ptrMsg (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun allocMsg h1 h63 hcw hnz _ => ?_)
  · conv in regsOwn _ => rw [h0]
    sym_branch hb; sym_steps to 0xac0; refine reaches_with_regs fun rEnd hrEnd => ?_
    rw [show capIk = rEnd.x26 by rw [hrEnd], show capBk = rEnd.x23 by rw [hrEnd]]
    exact Reaches.mono_pre (by sep_perm) (pksm_cleanup_from_ac0 (Out := PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse (vb :: protoBs)) ∗ (ptsTo slicePtr dqSlice (vb :: protoBs) ∗ PostRest)) e rEnd ptrBk ptrMsg ptrIk
      (by rw [hrEnd]) (by rw [hrEnd]) (by rw [hrEnd]; exact hsimd) (by rw [sepConj_assoc]; exact hPostOut e.pa e.sa (Nat.le_refl _) (Nat.le_refl _)))
  · sym_branch hb
    · refine reaches_with_regs fun rEnd hrEnd => ?_
      rw [show capIk = rEnd.x26 by rw [hrEnd], show capBk = rEnd.x23 by rw [hrEnd]]
      exact Reaches.mono_pre (by sep_perm) (pksm_cleanup_from_ab0 (Out := PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse (vb :: protoBs)) ∗ (ptsTo slicePtr dqSlice (vb :: protoBs) ∗ PostRest)) e rEnd ptrBk ptrMsg ptrIk allocMsg
        (by rw [hrEnd]) (by rw [hrEnd]) (by rw [hrEnd]; exact hcw) hnz (by rw [hrEnd]; exact hsimd) (by rw [sepConj_assoc]; exact hPostOut e.pa e.sa (Nat.le_refl _) (Nat.le_refl _)))
    · simp only [bne_eq_false_iff_eq] at hb; rw [hcw] at hb
      have hne := bv64_ne_zero_of_pos h1 h63; simp [hb] at hne

set_option maxHeartbeats 400000 in
theorem pksm_clone_and_pack_at_918 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx PostRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (vb : BitVec 8) (protoBs raw112 : List (BitVec 8)) (pOut : ProtoPreKeySignalMessage)
    (sid kpkVal pkVal : BitVec 32) (msgLen pqCap pa_sm sa_sm : Nat)
    (capBk ptrBk capIk ptrIk capMsg ptrMsg kyberPtr kyberLen : BitVec 64)
    (baseKey idKey : PublicKey) (inner : SignalMessage)
    (hratchet : ctx ⊢ ProtocolRatchetPqxdhCtx pl) (hclone_stk : 48 + m.mallocStackNeed ≤ e.stackCap - 608)
    (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (hbs32 : (vb :: protoBs).length < 2 ^ 32)
    (hslice_bd : slicePtr.toNat + (vb :: protoBs).length ≤ 2 ^ 64) (hraw112 : raw112.length = 112)
    (hkpk_v : ∀ k, pOut.kyberPreKeyId = some k → kpkVal = k) (hpk_v : ∀ v, pOut.preKeyId = some v → pkVal = v)
    (hpa_sm : mallocPhysCost (vb :: protoBs).length + e.pa ≤ pa_sm) (hsa_sm : mallocSlotsCost (vb :: protoBs).length + e.sa ≤ sa_sm)
    (hsp_r : r.sp = e.spF) (hx29_r : r.x29 = e.spF + 0x200#64) (hx19_r : r.x19 = sretPtr)
    (hx20_r : r.x20 = BitVec.ofNat 64 (vb :: protoBs).length) (hx21_r : r.x21 = slicePtr)
    (hx22_r : r.x22 = capMsg) (hx23_r : r.x23 = capBk) (hx24_r : r.x24 = e.spF + 0x128#64)
    (hx25_r : r.x25 = BitVec.ofNat 64 pqCap) (hx26_r : r.x26 = capIk)
    (hx27_r : r.x27 = vb.zeroExtend 64) (hx28_r : r.x28 = kyberPtr) (hsimd_r : Simd9To15Eq e.rb0 r)
    (hparse_ok : pksmParse (vb :: protoBs) = some
      { messageVersion := vb >>> 4, registrationId := pOut.registrationId.getD 0#32, preKeyId := pOut.preKeyId,
        signedPreKeyId := sid, kyberPayload := kyberPayloadOf pOut.kyberPreKeyId pOut.kyberCiphertext,
        baseKey := baseKey, identityKey := ⟨idKey⟩, message := inner, serialized := vb :: protoBs })
    (hPostOut : ∀ paOut saOut, e.pa ≤ paOut → e.sa ≤ saOut →
      PreKeySignalMessageOptOwn m.Block sretPtr (pksmParse (vb :: protoBs)) ∗
        (ptsTo slicePtr dqSlice (vb :: protoBs) ∗ PostRest) ∗ m.Heap paOut saOut ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x918#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗
        ptsToUninit e.spF 12 ∗ PksmBaseKeySpill e.spF baseKey.bytes.toList ∗
        ptsToU32 (e.spF + 0x10#64) .full kpkVal ∗ ptsToU32 (e.spF + 0x14#64) .full (optU32Tag pOut.preKeyId) ∗ ptsToU32 (e.spF + 0x18#64) .full pkVal ∗ ptsToU32 (e.spF + 0x1c#64) .full sid ∗
        ptsToU64 (e.spF + 0x20#64) .full (BitVec.ofNat 64 msgLen) ∗ ptsToUninit (e.spF + 0x28#64) 8 ∗ ptsToU32 (e.spF + 0x30#64) .full (optU32Tag pOut.registrationId) ∗
        ptsToU32 (e.spF + 0x34#64) .full (pOut.registrationId.getD 0#32) ∗ ptsToU64 (e.spF + 0x38#64) .full kyberLen ∗ ptsToUninit (e.spF + 0x40#64) 4 ∗
        ptsToU64 (e.spF + 0x50#64) .full ptrBk ∗ ptsToU64 (e.spF + 0x58#64) .full ptrMsg ∗
        ptsToUninit (e.spF + 0x69#64) 7 ∗ ptsToUninit (e.spF + 0x76#64) 2 ∗ ptsToUninit (e.spF + 0x7f#64) 1 ∗
        ptsTo (e.spF + 0x80#64) .full idKey.bytes.toList ∗
        ptsTo (e.spF + 0xa0#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice raw112 0 16) 0) ++ leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice raw112 16 16) 0)) ∗
        ptsTo (e.spF + 0xc0#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice raw112 32 16) 0)) ∗
        ptsToUninit (e.spF + 0xd0#64) 32 ∗ ptsToUninit (e.spF + 0xf0#64) 32 ∗ ptsToUninit (e.spF + 0x110#64) 32 ∗
        ptsTo (e.spF + 0x130#64) .full raw112 ∗ ptsToUninit (e.spF + 0x1a0#64) 80 ∗ ptsToU64 (e.spF + 0x1f8#64) .full ptrIk ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        ((ptsToU64 sretPtr .full (BitVec.ofNat 64 pqCap) ∗ ptsTo (sretPtr + 8#64) .full raw112) -∗ SignalMessageOwn m.Block sretPtr .full inner inner.addresses) ∗
        ptsToUninit sretPtr 248 ∗ ptsTo slicePtr dqSlice (vb :: protoBs) ∗
        SomeCleanupVecOwn m.Block capBk ptrBk ∗ SomeCleanupVecOwn m.Block capIk ptrIk ∗ SomeCleanupVecOwn m.Block capMsg ptrMsg ∗
        OptBoxSliceRegOwn m.Block kyberPtr kyberLen (kyberPayloadOf pOut.kyberPreKeyId pOut.kyberCiphertext) ∗ m.Heap pa_sm sa_sm ∗ PostRest) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv938 := e.hpl.no_veneers pksmTryFromAtom.id 0x938; have hsp608 := e.sp608_bd; have hspF_al := e.spF_al
  have h130_112 : (e.spF + 0x130#64).toNat + 112 ≤ 2 ^ 64 := add_off_bd (off := 0x130) (by omega)
  have h80_32 : (e.spF + 0x80#64).toNat + 32 ≤ 2 ^ 64 := add_off_bd (off := 0x80) (by omega)
  have h78_7 : (e.spF + 0x78#64).toNat + 7 ≤ 2 ^ 64 := add_off_bd (off := 0x78) (by omega)
  have hid_len : idKey.bytes.toList.length = 32 := idKey.bytes.toList_length
  have hbs_ne0 : (vb :: protoBs).length ≠ 0 := by simp
  have hbs_max : (vb :: protoBs).length ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; omega
  refine reaches_rw_regs
    (show r =
      { r with
        sp := e.spF, x29 := e.spF + 0x200#64, x19 := sretPtr, x20 := BitVec.ofNat 64 (vb :: protoBs).length,
        x21 := slicePtr, x22 := capMsg, x23 := capBk, x24 := e.spF + 0x128#64,
        x25 := BitVec.ofNat 64 pqCap, x26 := capIk, x27 := vb.zeroExtend 64, x28 := kyberPtr } by
      cases r; dsimp at hsp_r hx29_r hx19_r hx20_r hx21_r hx22_r hx23_r hx24_r hx25_r hx26_r hx27_r hx28_r
      subst hsp_r hx29_r hx19_r hx20_r hx21_r hx22_r hx23_r hx24_r hx25_r hx26_r hx27_r hx28_r; rfl) ?_
  sym_steps to 0x938
  have hrec_sp := reconstruct_112_stack raw112 (e.spF + 0xa0#64) hraw112
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrec_sp ⊢
  refine reaches_entails_rest (by sep_rw [hrec_sp]; exact Entails.rfl) <|
    reaches_forget_bytes_r (e.spF + 0x130#64) raw112 112 hraw112 (by sep_frame; exact Entails.rfl) <|
    reaches_merge_uninit_r (e.spF + 0x110#64) 32 112 (by decide) (by rw [show (e.spF + 0x110#64) + 32#64 = e.spF + 0x130#64 by bv_omega]; sep_frame; exact Entails.rfl) <|
    reaches_merge_uninit_r (e.spF + 0x110#64) 144 80 (by decide) (by rw [show (e.spF + 0x110#64) + 144#64 = e.spF + 0x1a0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  have hpure_clone : (if (vb :: protoBs).length = 0 then True else mallocPhysCost (vb :: protoBs).length ≤ pa_sm ∧ mallocSlotsCost (vb :: protoBs).length ≤ sa_sm) := by
    simp only [hbs_ne0, ↓reduceIte]; exact ⟨by omega, by omega⟩
  have hcl_pa_e : mallocPhysCost (protoBs.length + 1) + e.pa ≤ pa_sm := by simpa only [List.length_cons] using hpa_sm
  have hcl_sa_e : mallocSlotsCost (protoBs.length + 1) + e.sa ≤ sa_sm := by simpa only [List.length_cons] using hsa_sm
  have hcl_pa : mallocPhysCost (protoBs.length + 1) ≤ pa_sm := by omega
  have hcl_sa : mallocSlotsCost (protoBs.length + 1) ≤ sa_sm := by omega
  have hcl_max : protoBs.length + 1 ≤ MAX_MALLOC_REQ := by simpa only [List.length_cons] using hbs_max
  sym_call (box_slice_try_clone_ratchet_ok m slicePtr dqSlice (vb :: protoBs) pa_sm sa_sm e.hpl hratchet e.hrt e.hm)
  have hcs_cl : CalleeSavedPreserved _ _ := ‹_›
  have hsimd_cl : Simd9To15Eq e.rb0 rb_ret := by refine simd9To15Eq_after_call ?_ hcs_cl; exact hsimd_r
  refine Reaches.assert_pure (φ := rb_ret.x0 ≠ 0#64) (by sep_rw [boxSliceRetOwn_ptr_ne_zero]; sep_frame) fun hret_nz => ?_
  sym_branch hb_oom
  · rw [beq_iff_eq] at hb_oom; exact absurd hb_oom hret_nz
  · rcases list_len32_expand baseKey.bytes.toList_length with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, hbs_eq⟩
    have hspill_eq : PksmBaseKeySpill e.spF baseKey.bytes.toList =
        (ptsToU32 (e.spF + 0x0c#64) .full (b7.zeroExtend 32) ∗ ptsToU32 (e.spF + 0x44#64) .full (b8.zeroExtend 32) ∗
         ptsTo (e.spF + 0x48#64) .full [b15, b16, b17, b18, b19, b20, b21, b22] ∗ ptsTo (e.spF + 0x60#64) .full [b23, b24, b25, b26, b27, b28, b29, b30] ∗
         ptsTo (e.spF + 0x68#64) .full [b31] ∗ ptsTo (e.spF + 0x70#64) .full [b9, b10, b11, b12] ∗
         ptsTo (e.spF + 0x74#64) .full [b13, b14] ∗ ptsTo (e.spF + 0x78#64) .full [b0, b1, b2, b3, b4, b5, b6]) := by unfold PksmBaseKeySpill; rw [hbs_eq]; rfl
    have hp0c := ptsToU32_pair_eq (e.spF + 0x0c#64) (b7.zeroExtend 32) kpkVal
    have hp14 := ptsToU32_pair_eq (e.spF + 0x14#64) (optU32Tag pOut.preKeyId) pkVal
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp0c hp14; rw [split_sret_248 sretPtr]
    refine reaches_entails_rest (by sep_rw [Entails.of_eq hspill_eq]; sep_rw [Entails.of_eq hp0c]; sep_rw [Entails.of_eq hp14]; exact Entails.rfl) <|
      reaches_materialize_r (sretPtr + 0xa4#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 =>
      reaches_materialize_r (sretPtr + 0xf1#64) 7 (by sep_frame; exact Entails.rfl) fun pad7 hpad7 => ?_
    sym_steps to 0x95c; dsimp only [Carbon.Pure.readSlice, List.drop, List.take]; simp only [le32_w32]
    have ha8_sp : ptsTo (sretPtr + 0xa8#64) .full [b0, b1, b2, b3] = (ptsTo (sretPtr + 0xa8#64) .full [b0, b1, b2] ∗ ptsTo (sretPtr + 0xab#64) .full [b3]) := by
      have h := ptsTo_append (addr := sretPtr + 0xa8#64) (dq := .full) (bs1 := [b0, b1, b2]) (bs2 := [b3]) (by dsimp; omega)
      rwa [show ([b0, b1, b2] : List (BitVec 8)).length = 3 from rfl, show (sretPtr + 0xa8#64) + 3#64 = sretPtr + 0xab#64 by bv_omega] at h
    refine reaches_entails_rest (by sep_rw [Entails.of_eq ha8_sp]; exact Entails.rfl) <|
      reaches_forget_bytes_r (sretPtr + 0xab#64) [b3] 1 rfl (by sep_frame; exact Entails.rfl) <|
      reaches_merge_uninit_r (sretPtr + 0xab#64) 1 3 (by decide) (by rw [show (sretPtr + 0xab#64) + 1#64 = sretPtr + 0xac#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_with_regs fun r95c hr95c => ?_
    simp only [Nat.reduceAdd]
    exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32]; sep_perm)
      (pksm_pack_from_95c e r95c sretPtr slicePtr rb_ret.x0 rb_ret.x1 dqSlice vb protoBs raw112 pad4 pad7 pOut
        sid kpkVal pkVal msgLen pqCap (pa_sm - mallocPhysCost (protoBs.length + 1)) (sa_sm - mallocSlotsCost (protoBs.length + 1))
        capBk ptrBk capIk ptrIk capMsg ptrMsg kyberPtr kyberLen baseKey idKey inner
        b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
        hsret hraw112 hpad4 hpad7 hbs_eq hkpk_v hpk_v (by omega) (by omega)
        (by rw [hr95c]; rfl) (by rw [hr95c]; exact hsimd_cl) hparse_ok hPostOut)

end LibsignalBinary.Proofs.Protocol.CodecsPksm3d
