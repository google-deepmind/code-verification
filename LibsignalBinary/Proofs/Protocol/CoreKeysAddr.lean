/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.RecordCodecs.RecordCodecs -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5Core10Decomp
import GeneratedLean.VDec.ProtoV5Core11Decomp
import GeneratedLean.VDec.ProtoV5Core12Decomp
import GeneratedLean.VDec.ProtoV5Core13Decomp
import GeneratedLean.VDec.ProtoV5Core14Decomp
import GeneratedLean.VDec.ProtoV5Core15Decomp
import GeneratedLean.VDec.ProtoV5Core16Decomp
import GeneratedLean.VDec.ProtoV5Core17Decomp

/-!
# `libsignal-core::address` & `libsignal-protocol::{identity_key, kem}` Leaf Verification

Proves `0-sorry` layout-generic `AbiCallOk` contracts for the 8 address, `IdentityKey`, and
ML-KEM-1024 leaf atoms in `ProtocolCoreCtx` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace LibsignalBinary.Proofs.Protocol.CoreKeysAddr
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit CodeAtomLoaded sepExists sepExists_intro sepConj_mono_left pure_sepConj_intro_left ptsTo_append ptsToUninit_add)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpy_uninit_sym_ok)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (rustAllocSym rustDeallocSym rustNoAllocShimSym)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SignalProtocolError)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse pniPrefix pniPrefix_word hyphenatedLength tryParseHyphenated serviceIdParse kindByte)
open CryptoVerification.RecordCodecs (decodeIdentityKey)
open LibsignalBinary.Generated.Protocol (rNvMs7_NtCsam87zzszM7h_14libsignal_core7addressNtB5_9ServiceId28parse_from_service_id_stringAtom rNvXs_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB4_11IdentityKeyINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey6decodeAtom rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_accountAtom rNvXs4_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_6PublicNtB5_7KeyKind10key_lengthAtom rNvMsi_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_7KeyPair23from_public_and_privateAtom rNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtB9_3kem7KeyPairNtB5_12KeyPairSerde23from_public_and_privateAtom rNvMsj_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_10Ciphertext9serializeAtom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx maxLogLevelFilterSym subtleBlackBoxDalekSym uuidTryParseSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord resultOkNeg2Word RustBoxSliceOwn RustVecU8Own PublicKeyAt IdentityKeyAt KemKeyPairOwn ServiceIdAt ProtocolAddressOwn SpeMatchesModel SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn SignalProtocolErrorOwn ResultNeg2AnyErrOwn ResultNeg2Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx ProtocolExtWire UuidTryParseOutOwn)
open LibsignalBinary.Proofs.Protocol.CoreCurve (subtleBlackBoxU8Spec BoxSliceRegsOwn CurvePubKeyResultOwn publicKeyEqSym publicKeyTryFromSym public_key_eq_sym_ok public_key_try_from_sym_ok)
@[expose] def serviceIdParseSym : String := "_RNvMs7_NtCsam87zzszM7h_14libsignal_core7addressNtB5_9ServiceId28parse_from_service_id_string"
@[expose] def identityKeyTryFromSym : String := "_RNvXs_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB4_11IdentityKeyINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from"
@[expose] def identityKeyDecodeSym : String := "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey6decode"
@[expose] def identityKeyIsSameAccountSym : String := "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account"
@[expose] def kemPublicKeyLengthSym : String := "_RNvXs4_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_6PublicNtB5_7KeyKind10key_length"
@[expose] def kemKeyPairFromPubPrivSym : String := "_RNvMsi_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_7KeyPair23from_public_and_private"
@[expose] def kemKeyPairSerdeFromPubPrivSym : String := "_RNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtB9_3kem7KeyPairNtB5_12KeyPairSerde23from_public_and_private"
@[expose] def kemCiphertextSerializeSym : String := "_RNvMsj_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_10Ciphertext9serialize"
private theorem len_leBytes64 (w : BitVec 64) : (Arm64.leBytes64 w).length = 8 := rfl
@[expose] def ServiceIdOptOwn (sretPtr : BitVec 64) (dq : Dfrac) (opt : Option (Bool × List.Vector (BitVec 8) 16)) : SepProp :=
  match opt with
  | some sid => ServiceIdAt sretPtr dq sid
  | none => ∃ₛ tail16 : List (BitVec 8), ⌜sretPtr.toNat + 17 ≤ 2 ^ 64 ∧ tail16.length = 16⌝ ∗ ptsTo sretPtr dq (2#8 :: tail16)
@[expose] def serviceIdParseSpec (sretPtr strPtr : BitVec 64) (dqStr : Dfrac) (str : List (BitVec 8)) : AbiSpec := { stackNeed := (1104), pre := (fun rb => ⌜rb.x8 = sretPtr ∧ rb.x0 = strPtr ∧ rb.x1 = BitVec.ofNat 64 str.length ∧ str.length < 2 ^ 63 ∧ sretPtr.toNat + 17 ≤ 2 ^ 64 ∧ strPtr.toNat + str.length ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 17 ∗ ptsTo strPtr dqStr str), post := (fun _ _ => ServiceIdOptOwn sretPtr .full (serviceIdParse uuidTryParse str) ∗ ptsTo strPtr dqStr str) }
#derive_abi_frames serviceIdParseSpec
private theorem serviceIdParse_lt4 {str : List (BitVec 8)} (h : str.length < 4) : serviceIdParse uuidTryParse str = none := by unfold serviceIdParse tryParseHyphenated hyphenatedLength; rw [pniPrefix_word]; rcases str with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> (simp at h ⊢; try omega)
private theorem word32_eq_pni_iff (b0 b1 b2 b3 : BitVec 8) : Arm64.word32OfBytesLE [b0, b1, b2, b3] 0 = 0x3a494e50#32 ↔ [b0, b1, b2, b3] = [0x50#8, 0x4e#8, 0x49#8, 0x3a#8] := by
  constructor
  · intro hw; have hle := congrArg Arm64.leBytes32 hw; rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp)] at hle; exact hle
  · intro hl; injection hl with h0 hl; injection hl with h1 hl; injection hl with h2 hl
    injection hl with h3 _; subst h0 h1 h2 h3; decide
private theorem cmn_neg1_ne {tag : BitVec 32} (hne : tag ≠ 0xffffffff#32) : tag + 1#32 ≠ 0#32 := by intro heq; apply hne; bv_omega
private theorem pack_sid_none {p : BitVec 64} {tail16 : List (BitVec 8)} (hp : p.toNat + 17 ≤ 2 ^ 64) (ht : tail16.length = 16) : ptsTo p .full (2#8 :: tail16) ⊢ ServiceIdOptOwn p .full none := by dsimp only [ServiceIdOptOwn]; refine Entails.trans ?_ (sepExists_intro _ tail16); sep_cancel
private theorem ptsTo_eq_u128 (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (h : bs.length = 16) :
    ptsTo addr dq bs = AtomSep.ptsToU128 addr dq (Arm64.word128OfBytesLE bs 0) := by
  rw [AtomSep.ptsToU128, AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp [List.take_of_length_le (Nat.le_of_eq h)]
private theorem sid_uuid_split (p : BitVec 64) (u : List.Vector (BitVec 8) 16) :
    ptsTo p .full (leBytes32 0xffffffff#32 ++ u.toList) =
      (ptsToU32 p .full 0xffffffff#32 ∗ AtomSep.ptsToU128 (p + 4#64) .full (Arm64.word128OfBytesLE u.toList 0)) := by
  rw [ptsTo_append (by simp [Arm64.leBytes32, u.toList_length]), ptsTo_eq_u128 _ _ _ u.toList_length]; rfl
private theorem sid_byte_join (p : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) (h : bs.length = 16) :
    (ptsTo p .full [b] ∗ ptsTo (p + 1#64) .full bs) = ptsTo p .full (b :: bs) := by
  change _ = ptsTo p .full ([b] ++ bs); rw [ptsTo_append (by simp [h])]; rfl
private theorem sid_u8_split (p : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) (h : bs.length = 16) :
    ptsTo p .full (b :: bs) = (ptsToU8 p .full b ∗ ptsTo (p + 1#64) .full bs) := (sid_byte_join p b bs h).symm
private def v4UuidPre (strPtr sretPtr : BitVec 64) (dq : Dfrac) (str : List (BitVec 8)) : BitVec 64 → List (BitVec 64) → SepProp
  | x8, [x0, x1] => ⌜x0 = strPtr ∧ x1 = BitVec.ofNat 64 str.length ∧ x8 = sretPtr ∧ str.length < 2 ^ 64 ∧ strPtr.toNat + str.length ≤ 2 ^ 64 ∧ sretPtr.toNat % 4 = 0 ∧ sretPtr.toNat + 20 ≤ 2 ^ 64⌝ ∗ ptsTo strPtr dq str ∗ ptsToUninit sretPtr 20
  | _, _ => ⌜False⌝
private def v4UuidPost (strPtr sretPtr : BitVec 64) (dq : Dfrac) (str : List (BitVec 8)) : BitVec 64 → List (BitVec 64) → SepProp :=
  fun _ _ => ptsTo strPtr dq str ∗ UuidTryParseOutOwn sretPtr (uuidTryParse str)
private theorem fnSpecAt_uuid {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (ccId : ProofLib.V4.CallConvId) (strPtr sretPtr : BitVec 64) (dq : Dfrac) (str : List (BitVec 8)) (wire : ProtocolExtWire onExit pl ctx m) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr uuidTryParseSym) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (ProofLib.Arm64.V4.aapcs64SretCallSig 2 1024 .sysv) (ProofLib.Arm64.V5.mkV4SretSpec ccId 2 (v4UuidPre strPtr sretPtr dq str) (v4UuidPost strPtr sretPtr dq str))) :=
  AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk_sret (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (wire.uuid_try_parse_ok strPtr sretPtr dq str)
private def v4SidParsePre (sretPtr strPtr : BitVec 64) (dqStr : Dfrac) (str : List (BitVec 8)) : BitVec 64 → List (BitVec 64) → SepProp
  | x8, [x0, x1] => ⌜x8 = sretPtr ∧ x0 = strPtr ∧ x1 = BitVec.ofNat 64 str.length ∧ str.length < 2 ^ 63 ∧ sretPtr.toNat + 17 ≤ 2 ^ 64 ∧ strPtr.toNat + str.length ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 17 ∗ ptsTo strPtr dqStr str
  | _, _ => ⌜False⌝
private def v4SidParsePost (sretPtr strPtr : BitVec 64) (dqStr : Dfrac) (str : List (BitVec 8)) : BitVec 64 → List (BitVec 64) → SepProp :=
  fun _ _ => ServiceIdOptOwn sretPtr .full (serviceIdParse uuidTryParse str) ∗ ptsTo strPtr dqStr str
theorem service_id_parse_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (sretPtr strPtr : BitVec 64) (dqStr : Dfrac) (str : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (wire : ProtocolExtWire onExit pl ctx m) (hcore : ctx ⊢ ProtocolCoreCtx pl) : AbiCallOk onExit (pl.atomAddr rNvMs7_NtCsam87zzszM7h_14libsignal_core7addressNtB5_9ServiceId28parse_from_service_id_stringAtom.id) ctx (serviceIdParseSpec sretPtr strPtr dqStr str) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs7_NtCsam87zzszM7h_14libsignal_core7addressNtB5_9ServiceId28parse_from_service_id_stringAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded rNvMs7_NtCsam87zzszM7h_14libsignal_core7addressNtB5_9ServiceId28parse_from_service_id_stringAtom pl := Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  let symAddr : ProofLib.V4.SymId → BitVec 64 | 0 => pl.symAddr uuidTryParseSym | 1 => pl.atomAddr rNvMs7_NtCsam87zzszM7h_14libsignal_core7addressNtB5_9ServiceId28parse_from_service_id_stringAtom.id | _ => 0#64
  let stackOf : ProofLib.V4.SymId → Nat | 0 => 1024 | 1 => 1104 | _ => 0
  let uuidFam : BitVec 64 × BitVec 64 × List (BitVec 8) → ProofLib.V4.V4CallSpec SepProp := fun p => ProofLib.Arm64.V5.mkV4SretSpec 1 2 (v4UuidPre p.1 p.2.1 dqStr p.2.2) (v4UuidPost p.1 p.2.1 dqStr p.2.2)
  let ext : ProofLib.Arm64.V4.Arm64EnvCtx := (ProofLib.Arm64.V4.Arm64EnvCtx.empty symAddr GeneratedLean.VDec.ProtoV5Core17Decomp.protoCore17_ccTable).withCallFam 0 1 uuidFam
  have hExtSound : ProofLib.Arm64.V5.Arm64ExtSound onExit ctx ext stackOf .sysv := ProofLib.Arm64.V5.arm64ExtSound_withCallFam (ProofLib.Arm64.V5.arm64ExtSound_empty symAddr GeneratedLean.VDec.ProtoV5Core17Decomp.protoCore17_ccTable stackOf) rfl rfl (fun p => fnSpecAt_uuid 1 p.1 p.2.1 dqStr p.2.2 wire)
  let P := ProofLib.Core.V5.MidProg.add ProofLib.Core.V5.MidProg.empty 1 { fn := GeneratedLean.VDec.ProtoV5Core17Decomp.protoCore17_l2, cc := 0, abPred := ProofLib.Arm64.V4.FrameChunksAbLayout GeneratedLean.VDec.ProtoV5Core17Decomp.protoCore17_hints.frameSize GeneratedLean.VDec.ProtoV5Core17Decomp.protoCore17_hints.chunks }
  have hLinked : ProofLib.Arm64.V5.Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    ProofLib.Arm64.V5.arm64ProgLinked_add (ProofLib.Arm64.V5.arm64ProgLinked_empty hExtSound) rfl fun envCtx _ _ _ hEnvCalls =>
      GeneratedLean.VDec.ProtoV5Core17Decomp.protoCore17_lowerSoundWith onExit pl ctx envCtx 1024 (fun d => stackOf d.sym) hcode hven
        (fun d hd => by simp [GeneratedLean.VDec.ProtoV5Core17Decomp.protoCore17_hints] at hd; subst hd; exact Nat.le_refl _)
        (ProofLib.Arm64.V5.Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by simp [GeneratedLean.VDec.ProtoV5Core17Decomp.protoCore17_hints] at hd; subst hd; exact ⟨rfl, rfl, by simp [ext, symAddr, ProofLib.Arm64.V4.Arm64EnvCtx.empty, uuidTryParseSym]⟩)
  refine ProofLib.Arm64.V5.abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 2)
    hLinked rfl (Nat.le_refl _) (v4SidParsePre sretPtr strPtr dqStr str) (v4SidParsePost sretPtr strPtr dqStr str) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_ (by rfl)
  intro sret xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> try (simp at hlen; done)
  dsimp only [v4SidParsePre, v4SidParsePost]
  ipm enter as [hCtx, pure h1, hSret, hStr]; rcases h1 with ⟨rfl, rfl, rfl, hlen63, hsret17, hstr_bnd⟩; ipm exit
  rw [ptsToUninit_add (addr := sret) (m := 1) (n := 16) (by decide)]
  prog_materialize (sret + 1#64); intro tail16 htail16
  prog_inline; intro ab hab
  have hab_al : (ab 0 + 16#64).toNat % 4 = 0 := by
    rcases hab with ⟨sp0, hsp_al, hab_eq⟩; rw [hab_eq]
    have h0 : ProofLib.Arm64.V4.frameChunksAb sp0 GeneratedLean.VDec.ProtoV5Core17Decomp.protoCore17_hints.frameSize GeneratedLean.VDec.ProtoV5Core17Decomp.protoCore17_hints.chunks 0 = sp0 + BitVec.ofInt 64 (-80) := rfl
    rw [h0]; bv_omega
  prog_alloca_split (ab 0) into [16, 20, 12]
  ipm enter as [hRest, pure hab_bnd, hAll]; have hab16_bnd : (ab 0 + 16#64).toNat + 20 ≤ 2 ^ 64 := (by bv_omega); ipm exit
  have hEnc2 : ProofLib.V4.Val.encodeLE .w8 (.int .w8 2#8) = [2#8] := rfl
  have hEnc1 : ProofLib.V4.Val.encodeLE .w8 (.int .w8 1#8) = [1#8] := rfl
  have hEnc0 : ProofLib.V4.Val.encodeLE .w8 (.int .w8 0#8) = [0#8] := rfl
  by_cases h4 : str.length < 4
  · rw [serviceIdParse_lt4 h4]
    prog_steps; prog_branch_true by simp [BitVec.ult]; omega
    prog_steps; prog_reclaim; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    rw [hEnc2]; sep_rw [Entails.of_eq (sid_byte_join sret 2#8 tail16 htail16)]; sep_rw [pack_sid_none hsret17 htail16]; sep_cancel
  · rcases str with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest4⟩⟩⟩⟩ <;> try (exfalso; simp at h4; done)
    have hstr4 : ptsTo x0 dqStr (b0 :: b1 :: b2 :: b3 :: rest4) =
        (ptsToU32 x0 dqStr (Arm64.word32OfBytesLE [b0, b1, b2, b3] 0) ∗ ptsTo (x0 + 4#64) dqStr rest4) := by
      change ptsTo x0 dqStr ([b0, b1, b2, b3] ++ rest4) = _
      rw [ptsTo_append (by simp at hstr_bnd ⊢; omega), ptsToU32, AtomSep.Pure.leBytes32_word32OfBytesLE (by simp)]; rfl
    sep_rw [Entails.of_eq hstr4]
    prog_steps; prog_branch_false by simp [BitVec.ult] at hlen63 ⊢; omega
    prog_steps
    by_cases hpni : [b0, b1, b2, b3] = [0x50#8, 0x4e#8, 0x49#8, 0x3a#8]
    · rcases hpni with ⟨rfl, rfl, rfl, rfl⟩
      have hpfx : pniPrefix.isPrefixOf (0x50#8 :: 0x4e#8 :: 0x49#8 :: 0x3a#8 :: rest4) = true := by rw [pniPrefix_word]; rfl
      have hpfx_len : pniPrefix.length = 4 := by rw [pniPrefix_word]; rfl
      prog_branch_true by decide
      by_cases h36 : rest4.length = 36
      · rw [show serviceIdParse uuidTryParse (0x50#8 :: 0x4e#8 :: 0x49#8 :: 0x3a#8 :: rest4) = (uuidTryParse rest4).map (fun u => (true, u)) by
          simp [serviceIdParse, hpfx, hpfx_len, tryParseHyphenated, hyphenatedLength, h36]]
        prog_steps; prog_branch_false by simp [h36]
        prog_steps
        have hu_bnd : (x0 + 4#64).toNat + rest4.length ≤ 2 ^ 64 := by simp at hstr_bnd; bv_omega
        prog_ext_call! (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ 0 1 uuidFam (x0 + 4#64, ab 0 + 16#64, rest4)) => _
        · dsimp only; exact ⟨rfl, by simp [h36], rfl, by omega, hu_bnd, hab_al, hab16_bnd⟩
        dsimp only
        cases hu : uuidTryParse rest4 with
        | some u =>
          dsimp only [v4UuidPost, UuidTryParseOutOwn, Option.map, ServiceIdOptOwn, ServiceIdAt, kindByte]
          sep_rw [Entails.of_eq (sid_uuid_split (ab 0 + 16#64) u)]
          rw [show ab 0 + 16#64 + 4#64 = ab 0 + 20#64 by bv_omega]
          sep_rw [Entails.of_eq (ptsTo_eq_u128 (sret + 1#64) .full tail16 htail16)]
          prog_steps; prog_reclaim; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          rw [hEnc1]; sep_rw [Entails.of_eq (ptsTo_eq_u128 (sret + 1#64) .full u.toList u.toList_length).symm]
          sep_rw [Entails.of_eq (sid_byte_join sret 1#8 u.toList u.toList_length)]; sep_rw [Entails.of_eq hstr4.symm]; sep_cancel
        | none =>
          dsimp only [v4UuidPost, UuidTryParseOutOwn, Option.map]
          ipm enter as [[hStr4, ⟨tag, pure htag_ne, hTag, hU16⟩], hRest]; ipm exit
          sep_rw [Entails.of_eq (show ptsTo (ab 0 + 16#64) .full (leBytes32 tag) = ptsToU32 (ab 0 + 16#64) .full tag from rfl)]
          prog_steps; prog_branch_false by simp only [beq_eq_false_iff_ne]; exact cmn_neg1_ne htag_ne
          prog_steps; prog_reclaim; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          rw [hEnc2]; sep_rw [Entails.of_eq (sid_byte_join sret 2#8 tail16 htail16)]; sep_rw [pack_sid_none hsret17 htail16]
          sep_rw [Entails.of_eq hstr4.symm]; sep_cancel
      · rw [show serviceIdParse uuidTryParse (0x50#8 :: 0x4e#8 :: 0x49#8 :: 0x3a#8 :: rest4) = none by
          simp [serviceIdParse, hpfx, hpfx_len, tryParseHyphenated, hyphenatedLength, h36]]
        prog_steps; prog_branch_true by simp only [bne_iff_ne]; intro heq; have ht := congrArg BitVec.toNat heq; simp at hlen63 ht; omega
        prog_steps; prog_reclaim; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
        rw [hEnc2]; sep_rw [Entails.of_eq (sid_byte_join sret 2#8 tail16 htail16)]; sep_rw [pack_sid_none hsret17 htail16]
        sep_rw [Entails.of_eq hstr4.symm]; sep_cancel
    · have hpfx_f : pniPrefix.isPrefixOf (b0 :: b1 :: b2 :: b3 :: rest4) = false := by
        rw [pniPrefix_word]; cases h : List.isPrefixOf [0x50#8, 0x4e#8, 0x49#8, 0x3a#8] (b0 :: b1 :: b2 :: b3 :: rest4)
        · rfl
        · exfalso; simp [List.isPrefixOf] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact hpni rfl
      prog_branch_false by simp only [beq_eq_false_iff_ne]; intro heq; exact hpni ((word32_eq_pni_iff b0 b1 b2 b3).mp heq)
      sep_rw [Entails.of_eq hstr4.symm]; set fullStr := b0 :: b1 :: b2 :: b3 :: rest4
      by_cases h36 : fullStr.length = 36
      · rw [show serviceIdParse uuidTryParse fullStr = (uuidTryParse fullStr).map (fun u => (false, u)) by
          simp [serviceIdParse, hpfx_f, tryParseHyphenated, hyphenatedLength, h36]]
        prog_steps; prog_branch_false by simp [h36]
        prog_steps
        prog_ext_call! (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ 0 1 uuidFam (x0, ab 0 + 16#64, fullStr)) => _
        · dsimp only; exact ⟨rfl, rfl, rfl, by omega, hstr_bnd, hab_al, hab16_bnd⟩
        dsimp only
        cases hu : uuidTryParse fullStr with
        | some u =>
          dsimp only [v4UuidPost, UuidTryParseOutOwn, Option.map, ServiceIdOptOwn, ServiceIdAt, kindByte]
          sep_rw [Entails.of_eq (sid_uuid_split (ab 0 + 16#64) u)]
          rw [show ab 0 + 16#64 + 4#64 = ab 0 + 20#64 by bv_omega]
          sep_rw [Entails.of_eq (ptsTo_eq_u128 (sret + 1#64) .full tail16 htail16)]
          prog_steps; prog_reclaim; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          rw [hEnc0]; sep_rw [Entails.of_eq (ptsTo_eq_u128 (sret + 1#64) .full u.toList u.toList_length).symm]
          sep_rw [Entails.of_eq (sid_byte_join sret 0#8 u.toList u.toList_length)]; sep_cancel
        | none =>
          dsimp only [v4UuidPost, UuidTryParseOutOwn, Option.map]
          ipm enter as [[hStrFull, ⟨tag, pure htag_ne, hTag, hU16⟩], hRest]; ipm exit
          sep_rw [Entails.of_eq (show ptsTo (ab 0 + 16#64) .full (leBytes32 tag) = ptsToU32 (ab 0 + 16#64) .full tag from rfl)]
          prog_steps; prog_branch_true by simp only [bne_iff_ne]; exact cmn_neg1_ne htag_ne
          prog_steps; prog_reclaim; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          rw [hEnc2]; sep_rw [Entails.of_eq (sid_byte_join sret 2#8 tail16 htail16)]; sep_rw [pack_sid_none hsret17 htail16]; sep_cancel
      · rw [show serviceIdParse uuidTryParse fullStr = none by
          simp [serviceIdParse, hpfx_f, tryParseHyphenated, hyphenatedLength, h36]]
        prog_steps; prog_branch_true by simp only [bne_iff_ne]; intro heq; have ht := congrArg BitVec.toNat heq; simp at hlen63 ht; omega
        prog_steps; prog_reclaim; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
        rw [hEnc2]; sep_rw [Entails.of_eq (sid_byte_join sret 2#8 tail16 htail16)]; sep_rw [pack_sid_none hsret17 htail16]; sep_cancel
theorem service_id_parse_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (sretPtr strPtr : BitVec 64) (dqStr : Dfrac) (str : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (wire : ProtocolExtWire onExit pl ctx m) (hcore : ctx ⊢ ProtocolCoreCtx pl) : AbiCallOk onExit (pl.symAddr serviceIdParseSym) ctx (serviceIdParseSpec sretPtr strPtr dqStr str) := by rw [show pl.symAddr serviceIdParseSym = _ from hpl.sym_35]; exact service_id_parse_atom_ok sretPtr strPtr dqStr str hpl wire hcore
@[expose] def identityKeyDecodeSpec (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) : AbiSpec := { stackNeed := (96), pre := (fun rb => ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 63 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 48 ∗ ptsTo slicePtr dqSlice bs), post := (fun _ _ => ptsTo slicePtr dqSlice bs ∗ ResultNeg2Own block 32 IdentityKeyAt sretPtr .full (decodeIdentityKey bs)) }
#derive_abi_frames identityKeyDecodeSpec
private theorem pk_deserialize_cases (bs : List (BitVec 8)) : (∃ pk, PublicKey.deserialize bs = .ok pk) ∨ PublicKey.deserialize bs = .error .noKeyTypeIdentifier ∨ (∃ t, PublicKey.deserialize bs = .error (.badKeyType t)) ∨ (∃ n, PublicKey.deserialize bs = .error (.badKeyLength n)) := by
  unfold PublicKey.deserialize; cases bs with
  | nil => exact Or.inr (Or.inl rfl)
  | cons b0 rest =>
    by_cases hb0 : b0 = CryptoGames.LibsignalSession.djbType
    · subst hb0; simp only [ne_eq, not_true_eq_false, ↓reduceIte]; by_cases h32 : 32 ≤ rest.length
      · simp only [h32, ↓reduceDIte]; exact Or.inl ⟨_, rfl⟩
      · simp only [h32, ↓reduceDIte]; exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
    · simp only [ne_eq, hb0, not_false_eq_true, ↓reduceIte]; exact Or.inr (Or.inr (Or.inl ⟨b0, rfl⟩))
private theorem pack_ik_err_v5 {block : BitVec 64 → Nat → SepProp} {P : SepProp} {p : BitVec 64}
    (tag : Nat) (w1 w2 : BitVec 64) {mid32 : List (BitVec 8)} {err : SignalProtocolError}
    (hp : P ⊢ ptsTo p .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 w1)) ∗
              ptsTo (p + 8#64) .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 w2)) ∗
              ptsTo (p + 16#64) .full mid32)
    (hp48 : p.toNat + 48 ≤ 2 ^ 64) (htag : w1 = speTagBaseWord + BitVec.ofNat 64 tag)
    (hcopy : DefsLayout.isSpeCopyTag tag = true)
    (hm : ∀ rv, (∀ pl40, rv ≠ .copy 23 pl40) → SpeMatchesModel rv err)
    (hne : tag ≠ 23) (hmid : mid32.length = 32) : P ⊢ SignalProtocolErrorOwn block p .full err := by
  refine Entails.trans hp ?_
  subst htag; dsimp only [SignalProtocolErrorOwn]
  refine Entails.trans ?_ (sepExists_intro _ (.copy tag (leBytes64 w2 ++ mid32)))
  refine pure_sepConj_intro_left (hm _ (fun _ h => by injection h with h'; exact hne h')) ?_
  dsimp only [SignalProtocolErrorValOwn, ptsToU64]
  refine pure_sepConj_intro_left ⟨hp48, hcopy, by simp [Arm64.leBytes64, hmid]⟩ ?_
  rw [ptsTo_append (bs1 := leBytes64 w2) (by simp [Arm64.leBytes64, hmid])]; simp only [len_leBytes64, BitVec.add_assoc]; sep_cancel
private theorem sret40_8_to_8_8_32 (p : BitVec 64) (out40 pad8 : List (BitVec 8)) (hout : out40.length = 40) (hpad : pad8.length = 8) :
    (ptsTo p .full out40 ∗ ptsTo (p + 40#64) .full pad8) =
    (ptsTo p .full (out40.take 8) ∗ ptsTo (p + 8#64) .full ((out40.drop 8).take 8) ∗
     ptsTo (p + 16#64) .full (out40.drop 16 ++ pad8)) := by
  have h1 : out40 = out40.take 8 ++ ((out40.drop 8).take 8 ++ out40.drop 16) := by
    rw [show out40.drop 16 = (out40.drop 8).drop 8 by simp, List.take_append_drop, List.take_append_drop]
  have ht1 : (out40.take 8).length = 8 := by simp [hout]
  have ht2 : ((out40.drop 8).take 8).length = 8 := by simp [hout]
  have hd16 : (out40.drop 16).length = 24 := by simp [hout]
  conv_lhs => rw [h1, ptsTo_append (by simp [ht1, ht2, hd16]), ptsTo_append (by simp [ht2, hd16])]
  rw [ht1, ht2, AtomSep.sepConj_assoc, AtomSep.sepConj_assoc,
      show p + 8#64 + 8#64 = p + 16#64 by bv_omega,
      show p + 40#64 = p + 16#64 + BitVec.ofNat 64 (out40.drop 16).length by rw [hd16]; bv_omega,
      ← ptsTo_append (by simp [hd16, hpad])]
private theorem pk_err0_split (p : BitVec 64) :
    ptsToU64 (p + 8#64 + 8#64) .full 0#64 =
      (ptsToU8 (p + 16#64) .full 0#8 ∗ ptsToU8 (p + 17#64) .full 0#8 ∗ ptsTo (p + 18#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
  have h0 : leBytes64 0#64 = [0#8] ++ ([0#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by decide
  rw [ptsToU64, show p + 8#64 + 8#64 = p + 16#64 by bv_omega, h0, ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [ptsToU8, List.length_singleton, BitVec.add_assoc]; rfl
private theorem pk_err1_split (p : BitVec 64) (t : BitVec 8) :
    ptsTo (p + 8#64 + 8#64) .full [1#8, t] = (ptsToU8 (p + 16#64) .full 1#8 ∗ ptsToU8 (p + 17#64) .full t) := by
  change ptsTo (p + 8#64 + 8#64) .full ([1#8] ++ [t]) = _
  rw [show p + 8#64 + 8#64 = p + 16#64 by bv_omega, ptsTo_append (by simp)]
  simp only [ptsToU8, List.length_singleton, BitVec.add_assoc]; rfl
private theorem pk_err2_split (p : BitVec 64) :
    ptsToU64 (p + 8#64 + 8#64) .full 2#64 =
      (ptsToU8 (p + 16#64) .full 2#8 ∗ ptsTo (p + 17#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
  have h2 : leBytes64 2#64 = [2#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by decide
  rw [ptsToU64, show p + 8#64 + 8#64 = p + 16#64 by bv_omega, h2, ptsTo_append (by simp)]
  simp only [ptsToU8, List.length_singleton, BitVec.add_assoc]; rfl
private theorem ik_in41_join (p : BitVec 64) (pre8 pk : List (BitVec 8)) (hpre8 : pre8.length = 8) (hpk : pk.length = 32) :
    (ptsTo p .full pre8 ∗ ptsToU8 (p + 8#64) .full 0#8 ∗ ptsTo (p + 8#64 + 1#64) .full pk) =
      ptsTo p .full (pre8 ++ (0#8 :: pk)) := by
  have h1 : (ptsToU8 (p + 8#64) .full 0#8 ∗ ptsTo (p + 8#64 + 1#64) .full pk) = ptsTo (p + 8#64) .full (0#8 :: pk) := by
    change _ = ptsTo (p + 8#64) .full ([0#8] ++ pk); rw [ptsTo_append (by simp [hpk])]; rfl
  rw [h1, ptsTo_append (by simp [hpre8, hpk])]; simp [hpre8]
private theorem ik_b8_split (p : BitVec 64) (b8 pk : List (BitVec 8)) (hb8 : b8.length = 40) (hdrop : b8.drop 8 = pk) :
    ptsTo p .full b8 = (ptsToU64 p .full (Arm64.word64OfBytesLE (b8.take 8) 0) ∗ ptsTo (p + 8#64) .full pk) := by
  have ht8 : (b8.take 8).length = 8 := by simp [hb8]
  have hpk : pk.length = 32 := by rw [← hdrop]; simp [hb8]
  have hle : Arm64.leBytes64 (Arm64.word64OfBytesLE (b8.take 8) 0) = b8.take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]; simp [List.take_of_length_le (Nat.le_of_eq ht8)]
  conv_lhs => rw [← List.take_append_drop 8 b8, hdrop]
  rw [ptsTo_append (by simp [ht8, hpk]), ht8, ptsToU64, hle]

private theorem rw_buf_patch_at {a : BitVec 64} {bs p : List (BitVec 8)} {off k n : Nat}
    {P R Q : SepProp} (hperm : P ⊢ ptsTo a .full (bs.take off ++ p ++ bs.drop (off + k)) ∗ R)
    (hp : p.length = k) (hbs : bs.length = n) (hle : off + k ≤ n)
    (hk : ∀ buf : List (BitVec 8), buf = bs.take off ++ p ++ bs.drop (off + k) → buf.length = n → (ptsTo a .full buf ∗ R) ⊢ Q) :
    P ⊢ Q :=
  Entails.trans hperm (hk _ rfl (by simp [hbs, hp]; omega))

private theorem getElem_patch_k {bs p : List (BitVec 8)} {off k i : Nat} (hpk : p.length = k) (hlen : off + k ≤ bs.length) (hi : i < (bs.take off ++ p ++ bs.drop (off + k)).length) :
    (bs.take off ++ p ++ bs.drop (off + k))[i] = if h1 : i < off then bs[i]'(by omega) else if h2 : i < off + k then p[i - off]'(by omega) else bs[i]'(by simp [hpk] at hi; omega) := by
  subst hpk; have htake : (bs.take off).length = off := by simp; omega
  have htp : (bs.take off ++ p).length = off + p.length := by simp [htake]
  rw [List.getElem_append]; split
  · rw [List.getElem_append]; split
    · simp [show i < off by omega]
    · simp [show ¬ i < off by omega, show i < off + p.length by omega, htake]
  · simp only [show ¬ i < off by omega, show ¬ i < off + p.length by omega, ↓reduceDIte, htp, List.getElem_drop]; congr 1; omega
private theorem sret_ik_copy_eq (out40 in41 pk b1 b2 b3 b4 b5 b6 b7 b8 : List (BitVec 8)) (hout : out40.length = 40) (hin : in41.length = 41) (hpk : in41.drop 9 = pk)
    (hb1 : b1 = out40.take 8 ++ (in41.drop 9).take 4 ++ out40.drop (8 + 4)) (hb2 : b2 = b1.take 11 ++ (in41.drop 12).take 4 ++ b1.drop (11 + 4))
    (hb3 : b3 = b2.take 15 ++ (in41.drop 16).take 2 ++ b2.drop (15 + 2)) (hb4 : b4 = b3.take 21 ++ (in41.drop 22).take 2 ++ b3.drop (21 + 2))
    (hb5 : b5 = b4.take 17 ++ (in41.drop 18).take 4 ++ b4.drop (17 + 4)) (hb6 : b6 = b5.take 23 ++ (in41.drop 24).take 8 ++ b5.drop (23 + 8))
    (hb7 : b7 = b6.take 31 ++ (in41.drop 32).take 8 ++ b6.drop (31 + 8)) (hb8 : b8 = b7.take 39 ++ [in41[40]] ++ b7.drop (39 + 1)) : b8.drop 8 = pk := by
  have hpk_len : pk.length = 32 := by rw [← hpk]; simp [hin]
  have h1 : b1.length = 40 := by rw [hb1]; simp [hout, hin]
  have h2 : b2.length = 40 := by rw [hb2]; simp [h1, hin]
  have h3 : b3.length = 40 := by rw [hb3]; simp [h2, hin]
  have h4 : b4.length = 40 := by rw [hb4]; simp [h3, hin]
  have h5 : b5.length = 40 := by rw [hb5]; simp [h4, hin]
  have h6 : b6.length = 40 := by rw [hb6]; simp [h5, hin]
  have h7 : b7.length = 40 := by rw [hb7]; simp [h6, hin]
  have h8 : b8.length = 40 := by rw [hb8]; simp [h7]
  have step : ∀ {bs p : List (BitVec 8)} {off k j : Nat} {res : List (BitVec 8)}, (hres : res = bs.take off ++ p ++ bs.drop (off + k)) → (hp : p.length = k) → (hbs : bs.length = 40) → (hle : off + k ≤ 40) → (hj : j < res.length) → res[j] = if h1 : j < off then bs[j]'(by subst hres; simp [hbs, hp] at hj; omega) else if h2 : j < off + k then p[j - off]'(by omega) else bs[j]'(by subst hres; simp [hbs, hp] at hj; omega) := by
    intro _ _ _ _ _ _ hres hp hbs hle hj; subst hres; exact getElem_patch_k hp (by omega) hj
  apply List.ext_getElem (by simp [h8, hpk_len]); intro k hk1 hk2
  have hk32 : k < 32 := by omega
  have hpk_get : pk[k] = in41[9 + k]'(by omega) := by subst hpk; simp
  rw [List.getElem_drop, hpk_get, step hb8 rfl h7 (by omega)]
  by_cases c8 : 8 + k = 39
  · have hk31 : k = 31 := by omega
    subst hk31; simp
  · simp only [show 8 + k < 39 by omega, ↓reduceDIte]; rw [step hb7 (by simp [hin]) h6 (by omega)]
    by_cases c7 : 8 + k < 31
    · simp only [c7, ↓reduceDIte]; rw [step hb6 (by simp [hin]) h5 (by omega)]
      by_cases c6 : 8 + k < 23
      · simp only [c6, ↓reduceDIte]; rw [step hb5 (by simp [hin]) h4 (by omega)]
        by_cases c5 : 8 + k < 17
        · simp only [c5, ↓reduceDIte]; rw [step hb4 (by simp [hin]) h3 (by omega)]
          simp only [show 8 + k < 21 by omega, ↓reduceDIte]; rw [step hb3 (by simp [hin]) h2 (by omega)]
          by_cases c3 : 8 + k < 15
          · simp only [c3, ↓reduceDIte]; rw [step hb2 (by simp [hin]) h1 (by omega)]
            by_cases c2 : 8 + k < 11
            · simp only [c2, ↓reduceDIte]; rw [step hb1 (by simp [hin]) hout (by omega)]
              simp only [show ¬ 8 + k < 8 by omega, show 8 + k < 8 + 4 by omega, ↓reduceDIte, List.getElem_take, List.getElem_drop]; congr 1; omega
            · simp only [c2, show 8 + k < 11 + 4 by omega, ↓reduceDIte, List.getElem_take, List.getElem_drop]; congr 1; omega
          · simp only [c3, show 8 + k < 15 + 2 by omega, ↓reduceDIte, List.getElem_take, List.getElem_drop]; congr 1; omega
        · by_cases c5b : 8 + k < 21
          · simp only [c5, show 8 + k < 17 + 4 by omega, ↓reduceDIte, List.getElem_take, List.getElem_drop]; congr 1; omega
          · simp only [c5, show ¬ 8 + k < 17 + 4 by omega, ↓reduceDIte]; rw [step hb4 (by simp [hin]) h3 (by omega)]
            simp only [show ¬ 8 + k < 21 by omega, show 8 + k < 21 + 2 by omega, ↓reduceDIte, List.getElem_take, List.getElem_drop]; congr 1; omega
      · simp only [c6, show 8 + k < 23 + 8 by omega, ↓reduceDIte, List.getElem_take, List.getElem_drop]; congr 1; omega
    · simp only [c7, show 8 + k < 31 + 8 by omega, ↓reduceDIte, List.getElem_take, List.getElem_drop]; congr 1; omega
private def v4PkDeserPre (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) : BitVec 64 → List (BitVec 64) → SepProp
  | x8, [x0, x1] => ⌜x8 = sretPtr ∧ x0 = slicePtr ∧ x1 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 63 ∧ sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 40 ∗ ptsTo slicePtr dqSlice bs
  | _, _ => ⌜False⌝
private def v4PkDeserPost (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) : BitVec 64 → List (BitVec 64) → SepProp :=
  fun _ _ => ptsTo slicePtr dqSlice bs ∗ CurvePubKeyResultOwn sretPtr .full (PublicKey.deserialize bs)
private def v4IkPre (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) : BitVec 64 → List (BitVec 64) → SepProp
  | x8, [x0, x1] => ⌜x8 = sretPtr ∧ x0 = slicePtr ∧ x1 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 63 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 48 ∗ ptsTo slicePtr dqSlice bs
  | _, _ => ⌜False⌝
private def v4IkPost (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) : BitVec 64 → List (BitVec 64) → SepProp :=
  fun _ _ => ptsTo slicePtr dqSlice bs ∗ ResultNeg2Own block 32 IdentityKeyAt sretPtr .full (decodeIdentityKey bs)
private theorem fnSpecAt_pk_try_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (ccId : ProofLib.V4.CallConvId) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0) (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr publicKeyTryFromSym) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (ProofLib.Arm64.V4.aapcs64SretCallSig 2 0 .sysv) (ProofLib.Arm64.V5.mkV4SretSpec ccId 2 (v4PkDeserPre sretPtr slicePtr dqSlice bs) (v4PkDeserPost sretPtr slicePtr dqSlice bs))) :=
  AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk_sret (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (public_key_try_from_sym_ok sretPtr slicePtr dqSlice bs hpl hcore hlog hlog_align hlog_bnd)
theorem identity_key_try_from_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB4_11IdentityKeyINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom.id)
      ctx (identityKeyDecodeSpec block sretPtr slicePtr dqSlice bs) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvXs_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB4_11IdentityKeyINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded rNvXs_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB4_11IdentityKeyINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom pl := Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  let symAddr : ProofLib.V4.SymId → BitVec 64 | 0 => pl.symAddr publicKeyTryFromSym | 1 => pl.atomAddr rNvXs_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB4_11IdentityKeyINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom.id | _ => 0#64
  let stackOf : ProofLib.V4.SymId → Nat | 0 => 0 | 1 => 96 | _ => 0
  let pkFam : BitVec 64 → ProofLib.V4.V4CallSpec SepProp := fun sp => ProofLib.Arm64.V5.mkV4SretSpec 1 2 (v4PkDeserPre sp slicePtr dqSlice bs) (v4PkDeserPost sp slicePtr dqSlice bs)
  let ext : ProofLib.Arm64.V4.Arm64EnvCtx := (ProofLib.Arm64.V4.Arm64EnvCtx.empty symAddr GeneratedLean.VDec.ProtoV5Core16Decomp.protoCore16_ccTable).withCallFam 0 1 pkFam
  have hExtSound : ProofLib.Arm64.V5.Arm64ExtSound onExit ctx ext stackOf .sysv := ProofLib.Arm64.V5.arm64ExtSound_withCallFam (ProofLib.Arm64.V5.arm64ExtSound_empty symAddr GeneratedLean.VDec.ProtoV5Core16Decomp.protoCore16_ccTable stackOf) rfl rfl (fun sp => fnSpecAt_pk_try_from 1 sp slicePtr dqSlice bs hpl hcore hlog hlog_align hlog_bnd)
  let P := ProofLib.Core.V5.MidProg.add ProofLib.Core.V5.MidProg.empty 1 { fn := GeneratedLean.VDec.ProtoV5Core16Decomp.protoCore16_l2, cc := 0, abPred := ProofLib.Arm64.V4.FrameChunksAbLayout GeneratedLean.VDec.ProtoV5Core16Decomp.protoCore16_hints.frameSize GeneratedLean.VDec.ProtoV5Core16Decomp.protoCore16_hints.chunks }
  have hLinked : ProofLib.Arm64.V5.Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    ProofLib.Arm64.V5.arm64ProgLinked_add (ProofLib.Arm64.V5.arm64ProgLinked_empty hExtSound) rfl fun envCtx _ _ _ hEnvCalls =>
      GeneratedLean.VDec.ProtoV5Core16Decomp.protoCore16_lowerSoundWith onExit pl ctx envCtx 0 (fun d => stackOf d.sym) hcode hven
        (fun d hd => by simp [GeneratedLean.VDec.ProtoV5Core16Decomp.protoCore16_hints] at hd; subst hd; exact Nat.le_refl _)
        (ProofLib.Arm64.V5.Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by simp [GeneratedLean.VDec.ProtoV5Core16Decomp.protoCore16_hints] at hd; subst hd; exact ⟨rfl, rfl, by simp [ext, symAddr, ProofLib.Arm64.V4.Arm64EnvCtx.empty, publicKeyTryFromSym]⟩)
  refine ProofLib.Arm64.V5.abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 2)
    hLinked rfl (Nat.le_refl _) (v4IkPre sretPtr slicePtr dqSlice bs) (v4IkPost block sretPtr slicePtr dqSlice bs) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_ (by rfl)
  intro sret xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> try (simp at hlen; done)
  dsimp only [v4IkPre, v4IkPost, decodeIdentityKey]
  ipm enter as [hCtx, pure h1, hSret, hSlice]; rcases h1 with ⟨rfl, rfl, rfl, hlen63, hsret48, hslice_bnd⟩; ipm exit
  rw [ptsToUninit_add (addr := sret) (m := 40) (n := 8) (by decide)]
  prog_materialize sret; intro out40 hout40; prog_materialize (sret + 40#64); intro pad8 hpad8
  prog_inline; intro ab hab
  have hab1_eq : ab 1 = ab 0 + 88#64 := by
    rcases hab with ⟨sp0, _, hab_eq⟩; rw [hab_eq]
    have h0 : ProofLib.Arm64.V4.frameChunksAb sp0 GeneratedLean.VDec.ProtoV5Core16Decomp.protoCore16_hints.frameSize GeneratedLean.VDec.ProtoV5Core16Decomp.protoCore16_hints.chunks 0 = sp0 + BitVec.ofInt 64 (-96) := rfl
    have h1 : ProofLib.Arm64.V4.frameChunksAb sp0 GeneratedLean.VDec.ProtoV5Core16Decomp.protoCore16_hints.frameSize GeneratedLean.VDec.ProtoV5Core16Decomp.protoCore16_hints.chunks 1 = sp0 + BitVec.ofInt 64 (-8) := rfl
    rw [h0, h1]; bv_omega
  prog_alloca_split (ab 0) into [8, 40, 8, 1, 7]; prog_alloca_split (ab 1) into [4, 2, 2]
  ipm enter as [hRest, pure hab_bnd, hAll0, pure hab1_bnd, hAll1, hEmp]; have hab8_bnd : (ab 0 + 8#64).toNat + 40 ≤ 2 ^ 64 := (by bv_omega); ipm exit
  rw [show ab (0 + 1) = ab 1 from rfl] at hab1_bnd ⊢
  prog_steps; prog_ext_call! (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ 0 1 pkFam (ab 0 + 8#64)) => _
  dsimp only [v4PkDeserPost]
  rcases pk_deserialize_cases bs with ⟨pk, hdes⟩ | hdes | ⟨t, hdes⟩ | ⟨n, hdes⟩
  · rw [hdes]; dsimp only [Except.map, CurvePubKeyResultOwn, ResultNeg2Own, IdentityKeyAt, PublicKeyAt]
    ipm enter as [[hSl, ⟨pad7, pure hpad7_info, hTag, [pure hpk_bnd, hPk], hPad7⟩], hRest]; rcases hpad7_info with ⟨_, hpad7_len⟩; ipm exit
    prog_steps; prog_materialize (ab 0); intro pre8 hpre8
    have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
    set in41 := pre8 ++ (0#8 :: pk.bytes.toList) with hin41_def
    have hin_len : in41.length = 41 := by simp [hin41_def, hpre8, hpk_len]
    sep_rw [Entails.of_eq (ik_in41_join (ab 0) pre8 pk.bytes.toList hpre8 hpk_len)]; rw [← hin41_def]
    rw [show ab 1 + 4#64 = ab 0 + 92#64 by rw [hab1_eq]; bv_omega,
        show ab 1 + 6#64 = ab 0 + 94#64 by rw [hab1_eq]; bv_omega, hab1_eq]
    prog_steps; repeat rw [ProofLib.V4.Val.encodeLE_decodeLE _ (by simp [hin_len])]
    refine rw_buf_patch_at (by sep_cancel; exact Entails.rfl) (by simp [hin_len]) hout40 (by omega) fun b1 hb1 hb1_len => ?_
    prog_steps; repeat rw [ProofLib.V4.Val.encodeLE_decodeLE _ (by simp [hin_len])]
    refine rw_buf_patch_at (by sep_cancel; exact Entails.rfl) (by simp [hin_len]) hb1_len (by omega) fun b2 hb2 hb2_len => ?_
    prog_steps; repeat rw [ProofLib.V4.Val.encodeLE_decodeLE _ (by simp [hin_len])]
    refine rw_buf_patch_at (by sep_cancel; exact Entails.rfl) (by simp [hin_len]) hb2_len (by omega) fun b3 hb3 hb3_len => ?_
    prog_steps; repeat rw [ProofLib.V4.Val.encodeLE_decodeLE _ (by simp [hin_len])]
    refine rw_buf_patch_at (by sep_cancel; exact Entails.rfl) (by simp [hin_len]) hb3_len (by omega) fun b4 hb4 hb4_len => ?_
    prog_steps; repeat rw [ProofLib.V4.Val.encodeLE_decodeLE _ (by simp [hin_len])]
    refine rw_buf_patch_at (by sep_cancel; exact Entails.rfl) (by simp [hin_len]) hb4_len (by omega) fun b5 hb5 hb5_len => ?_
    prog_steps; repeat rw [ProofLib.V4.Val.encodeLE_decodeLE _ (by simp [hin_len])]
    refine rw_buf_patch_at (by sep_cancel; exact Entails.rfl) (by simp [hin_len]) hb5_len (by omega) fun b6 hb6 hb6_len => ?_
    prog_steps; repeat rw [ProofLib.V4.Val.encodeLE_decodeLE _ (by simp [hin_len])]
    refine rw_buf_patch_at (by sep_cancel; exact Entails.rfl) (by simp [hin_len]) hb6_len (by omega) fun b7 hb7 hb7_len => ?_
    prog_steps; refine rw_buf_patch_at (by sep_cancel; exact Entails.rfl) (by rfl) hb7_len (by omega) fun b8 hb8 hb8_len => ?_
    have hb8_drop := sret_ik_copy_eq out40 in41 pk.bytes.toList b1 b2 b3 b4 b5 b6 b7 b8 hout40 hin_len (by rw [hin41_def, List.drop_append]; simp [hpre8]) hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8
    sep_rw [Entails.of_eq (ik_b8_split sret b8 pk.bytes.toList hb8_len hb8_drop)]
    prog_steps
    have hl_a : (List.take 8 (List.drop 32 in41)).length = 8 := by simp [hin_len]
    have hl_b : (List.take 4 (List.drop 18 in41)).length = 4 := by simp [hin_len]
    have hl_c : (List.take 2 (List.drop 22 in41)).length = 2 := by simp [hin_len]
    rw [show ab 0 + 8#64 + 33#64 = ab 0 + 41#64 by bv_omega,
        show ab 0 + 88#64 = ab 1 from hab1_eq.symm,
        show ab 0 + 92#64 = ab 1 + 4#64 by rw [hab1_eq]; bv_omega,
        show ab 0 + 94#64 = ab 1 + 6#64 by rw [hab1_eq]; bv_omega,
        show ab 1 = ab (0 + 1) from rfl]
    prog_reclaim; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    sep_rw [Entails.of_eq (show ptsTo sret .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 (-2#64))) = ptsToU64 sret .full resultOkNeg2Word from rfl)]
    sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad8); sep_cancel; all_goals (first | assumption | omega | bv_omega)
  · rw [hdes]; dsimp only [Except.map, CurvePubKeyResultOwn, ResultNeg2Own]
    ipm enter as [[hSl, ⟨pad7, tail24, pure hinfo, hTag, hPad7, hZero, hTail⟩], hRest]; rcases hinfo with ⟨_, hpad7_len, htail24_len⟩; ipm exit
    have ht0 : (out40.take 8).length = 8 := (by simp [hout40]); have ht1 : ((out40.drop 8).take 8).length = 8 := by simp [hout40]
    sep_rw [Entails.of_eq (sret40_8_to_8_8_32 sret out40 pad8 hout40 hpad8)]; sep_rw [Entails.of_eq (pk_err0_split (ab 0))]
    prog_steps; rw [show ab 0 + 8#64 + 1#64 = ab 0 + 9#64 by bv_omega, show ab 0 + 8#64 + 16#64 = ab 0 + 24#64 by bv_omega, show ab 1 = ab (0 + 1) from rfl]
    prog_reclaim; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; sep_cancel
    exact pack_ik_err_v5 (err := .noKeyTypeIdentifier) 7 _ _ (by sep_cancel) hsret48 (by decide) (by decide) (fun _ h => h) (by decide) (by simp [hout40, hpad8])
  · rw [hdes]; dsimp only [Except.map, CurvePubKeyResultOwn, ResultNeg2Own]
    ipm enter as [[hSl, ⟨pad7, tail30, pure hinfo, hTag, hPad7, hTwo, hTail⟩], hRest]; rcases hinfo with ⟨_, hpad7_len, htail30_len⟩; ipm exit
    have ht0 : (out40.take 8).length = 8 := (by simp [hout40]); have ht1 : ((out40.drop 8).take 8).length = 8 := by simp [hout40]
    sep_rw [Entails.of_eq (sret40_8_to_8_8_32 sret out40 pad8 hout40 hpad8)]; sep_rw [Entails.of_eq (pk_err1_split (ab 0) t)]
    prog_steps; rw [show ab 0 + 8#64 + 1#64 = ab 0 + 9#64 by bv_omega, show ab 0 + 8#64 + 10#64 = ab 0 + 18#64 by bv_omega, show ab 1 = ab (0 + 1) from rfl]
    prog_reclaim; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; sep_cancel
    exact pack_ik_err_v5 (err := .badKeyType t) 8 _ _ (by sep_cancel) hsret48 (by decide) (by decide) (fun _ h => h) (by decide) (by simp [hout40, hpad8])
  · rw [hdes]; dsimp only [Except.map, CurvePubKeyResultOwn, ResultNeg2Own]
    ipm enter as [[hSl, ⟨pad7, tail16, pure hinfo, hTag, hPad7, hTwo, hLen, hTail⟩], hRest]; rcases hinfo with ⟨_, hpad7_len, htail16_len⟩; ipm exit
    have ht0 : (out40.take 8).length = 8 := (by simp [hout40]); have ht1 : ((out40.drop 8).take 8).length = 8 := by simp [hout40]
    sep_rw [Entails.of_eq (sret40_8_to_8_8_32 sret out40 pad8 hout40 hpad8)]; sep_rw [Entails.of_eq (pk_err2_split (ab 0))]
    sep_rw [Entails.of_eq (show ptsToU64 (ab 0 + 8#64 + 16#64) .full (BitVec.ofNat 64 n) = ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 n) by simp only [BitVec.add_assoc]; rfl)]
    prog_steps; rw [show ab 0 + 8#64 + 1#64 = ab 0 + 9#64 by bv_omega, show ab 0 + 8#64 + 24#64 = ab 0 + 32#64 by bv_omega, show ab 1 = ab (0 + 1) from rfl]
    prog_reclaim; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; sep_cancel
    exact pack_ik_err_v5 (err := .badKeyLength n) 9 _ _ (by sep_cancel) hsret48 (by decide) (by decide) (fun _ h => h) (by decide) (by simp [hout40, hpad8])
theorem identity_key_try_from_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr identityKeyTryFromSym) ctx
      (identityKeyDecodeSpec block sretPtr slicePtr dqSlice bs) := by
  rw [show pl.symAddr identityKeyTryFromSym = _ from hpl.sym_60]; exact identity_key_try_from_atom_ok block sretPtr slicePtr dqSlice bs hpl hcore hlog hlog_align hlog_bnd
theorem identity_key_decode_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit
      (pl.atomAddr rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey6decodeAtom.id)
      ctx (identityKeyDecodeSpec block sretPtr slicePtr dqSlice bs) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey6decodeAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey6decodeAtom pl := Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  let symAddr : ProofLib.V4.SymId → BitVec 64 | 0 => pl.symAddr publicKeyTryFromSym | 1 => pl.atomAddr rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey6decodeAtom.id | _ => 0#64
  let stackOf : ProofLib.V4.SymId → Nat | 0 => 0 | 1 => 96 | _ => 0
  let pkFam : BitVec 64 → ProofLib.V4.V4CallSpec SepProp := fun sp => ProofLib.Arm64.V5.mkV4SretSpec 1 2 (v4PkDeserPre sp slicePtr dqSlice bs) (v4PkDeserPost sp slicePtr dqSlice bs)
  let ext : ProofLib.Arm64.V4.Arm64EnvCtx := (ProofLib.Arm64.V4.Arm64EnvCtx.empty symAddr GeneratedLean.VDec.ProtoV5Core11Decomp.protoCore11_ccTable).withCallFam 0 1 pkFam
  have hExtSound : ProofLib.Arm64.V5.Arm64ExtSound onExit ctx ext stackOf .sysv := ProofLib.Arm64.V5.arm64ExtSound_withCallFam (ProofLib.Arm64.V5.arm64ExtSound_empty symAddr GeneratedLean.VDec.ProtoV5Core11Decomp.protoCore11_ccTable stackOf) rfl rfl (fun sp => fnSpecAt_pk_try_from 1 sp slicePtr dqSlice bs hpl hcore hlog hlog_align hlog_bnd)
  let P := ProofLib.Core.V5.MidProg.add ProofLib.Core.V5.MidProg.empty 1 { fn := GeneratedLean.VDec.ProtoV5Core11Decomp.protoCore11_l2, cc := 0, abPred := ProofLib.Arm64.V4.FrameChunksAbLayout GeneratedLean.VDec.ProtoV5Core11Decomp.protoCore11_hints.frameSize GeneratedLean.VDec.ProtoV5Core11Decomp.protoCore11_hints.chunks }
  have hLinked : ProofLib.Arm64.V5.Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    ProofLib.Arm64.V5.arm64ProgLinked_add (ProofLib.Arm64.V5.arm64ProgLinked_empty hExtSound) rfl fun envCtx _ _ _ hEnvCalls =>
      GeneratedLean.VDec.ProtoV5Core11Decomp.protoCore11_lowerSoundWith onExit pl ctx envCtx 0 (fun d => stackOf d.sym) hcode hven
        (fun d hd => by simp [GeneratedLean.VDec.ProtoV5Core11Decomp.protoCore11_hints] at hd; subst hd; exact Nat.le_refl _)
        (ProofLib.Arm64.V5.Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by simp [GeneratedLean.VDec.ProtoV5Core11Decomp.protoCore11_hints] at hd; subst hd; exact ⟨rfl, rfl, by simp [ext, symAddr, ProofLib.Arm64.V4.Arm64EnvCtx.empty, publicKeyTryFromSym]⟩)
  refine ProofLib.Arm64.V5.abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 2)
    hLinked rfl (Nat.le_refl _) (v4IkPre sretPtr slicePtr dqSlice bs) (v4IkPost block sretPtr slicePtr dqSlice bs) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_ (by rfl)
  intro sret xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> try (simp at hlen; done)
  dsimp only [v4IkPre, v4IkPost, decodeIdentityKey]
  ipm enter as [hCtx, pure h1, hSret, hSlice]; rcases h1 with ⟨rfl, rfl, rfl, hlen63, hsret48, hslice_bnd⟩; ipm exit
  rw [ptsToUninit_add (addr := sret) (m := 40) (n := 8) (by decide)]
  prog_materialize sret; intro out40 hout40; prog_materialize (sret + 40#64); intro pad8 hpad8
  prog_inline; intro ab hab
  have hab1_eq : ab 1 = ab 0 + 88#64 := by
    rcases hab with ⟨sp0, _, hab_eq⟩; rw [hab_eq]
    have h0 : ProofLib.Arm64.V4.frameChunksAb sp0 GeneratedLean.VDec.ProtoV5Core11Decomp.protoCore11_hints.frameSize GeneratedLean.VDec.ProtoV5Core11Decomp.protoCore11_hints.chunks 0 = sp0 + BitVec.ofInt 64 (-96) := rfl
    have h1 : ProofLib.Arm64.V4.frameChunksAb sp0 GeneratedLean.VDec.ProtoV5Core11Decomp.protoCore11_hints.frameSize GeneratedLean.VDec.ProtoV5Core11Decomp.protoCore11_hints.chunks 1 = sp0 + BitVec.ofInt 64 (-8) := rfl
    rw [h0, h1]; bv_omega
  prog_alloca_split (ab 0) into [8, 40, 8, 1, 7]; prog_alloca_split (ab 1) into [4, 2, 2]
  ipm enter as [hRest, pure hab_bnd, hAll0, pure hab1_bnd, hAll1, hEmp]; have hab8_bnd : (ab 0 + 8#64).toNat + 40 ≤ 2 ^ 64 := (by bv_omega); ipm exit
  rw [show ab (0 + 1) = ab 1 from rfl] at hab1_bnd ⊢
  prog_steps; prog_ext_call! (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ 0 1 pkFam (ab 0 + 8#64)) => _
  dsimp only [v4PkDeserPost]
  rcases pk_deserialize_cases bs with ⟨pk, hdes⟩ | hdes | ⟨t, hdes⟩ | ⟨n, hdes⟩
  · rw [hdes]; dsimp only [Except.map, CurvePubKeyResultOwn, ResultNeg2Own, IdentityKeyAt, PublicKeyAt]
    ipm enter as [[hSl, ⟨pad7, pure hpad7_info, hTag, [pure hpk_bnd, hPk], hPad7⟩], hRest]; rcases hpad7_info with ⟨_, hpad7_len⟩; ipm exit
    prog_steps; prog_materialize (ab 0); intro pre8 hpre8
    have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
    set in41 := pre8 ++ (0#8 :: pk.bytes.toList) with hin41_def
    have hin_len : in41.length = 41 := by simp [hin41_def, hpre8, hpk_len]
    sep_rw [Entails.of_eq (ik_in41_join (ab 0) pre8 pk.bytes.toList hpre8 hpk_len)]; rw [← hin41_def]
    rw [show ab 1 + 4#64 = ab 0 + 92#64 by rw [hab1_eq]; bv_omega,
        show ab 1 + 6#64 = ab 0 + 94#64 by rw [hab1_eq]; bv_omega, hab1_eq]
    prog_steps; repeat rw [ProofLib.V4.Val.encodeLE_decodeLE _ (by simp [hin_len])]
    refine rw_buf_patch_at (by sep_cancel; exact Entails.rfl) (by simp [hin_len]) hout40 (by omega) fun b1 hb1 hb1_len => ?_
    prog_steps; repeat rw [ProofLib.V4.Val.encodeLE_decodeLE _ (by simp [hin_len])]
    refine rw_buf_patch_at (by sep_cancel; exact Entails.rfl) (by simp [hin_len]) hb1_len (by omega) fun b2 hb2 hb2_len => ?_
    prog_steps; repeat rw [ProofLib.V4.Val.encodeLE_decodeLE _ (by simp [hin_len])]
    refine rw_buf_patch_at (by sep_cancel; exact Entails.rfl) (by simp [hin_len]) hb2_len (by omega) fun b3 hb3 hb3_len => ?_
    refine rw_buf_patch_at (a := ab 0) (by sep_cancel; exact Entails.rfl) (by simp [hin_len]) hin_len (by omega) fun in41_a _ hin_a_len => ?_
    prog_steps; repeat rw [ProofLib.V4.Val.encodeLE_decodeLE _ (by simp [hin_len])]
    refine rw_buf_patch_at (by sep_cancel; exact Entails.rfl) (by simp [hin_len]) hb3_len (by omega) fun b4 hb4 hb4_len => ?_
    prog_steps; repeat rw [ProofLib.V4.Val.encodeLE_decodeLE _ (by simp [hin_len])]
    refine rw_buf_patch_at (a := ab 0) (by sep_cancel; exact Entails.rfl) (by simp [hin_len]) hin_a_len (by omega) fun in41_b _ hin_b_len => ?_
    refine rw_buf_patch_at (by sep_cancel; exact Entails.rfl) (by simp [hin_len]) hb4_len (by omega) fun b5 hb5 hb5_len => ?_
    prog_steps; repeat rw [ProofLib.V4.Val.encodeLE_decodeLE _ (by simp [hin_len])]
    refine rw_buf_patch_at (by sep_cancel; exact Entails.rfl) (by simp [hin_len]) hb5_len (by omega) fun b6 hb6 hb6_len => ?_
    prog_steps; repeat rw [ProofLib.V4.Val.encodeLE_decodeLE _ (by simp [hin_len])]
    refine rw_buf_patch_at (by sep_cancel; exact Entails.rfl) (by simp [hin_len]) hb6_len (by omega) fun b7 hb7 hb7_len => ?_
    prog_steps; refine rw_buf_patch_at (by sep_cancel; exact Entails.rfl) (by rfl) hb7_len (by omega) fun b8 hb8 hb8_len => ?_
    have hb8_drop := sret_ik_copy_eq out40 in41 pk.bytes.toList b1 b2 b3 b4 b5 b6 b7 b8 hout40 hin_len (by rw [hin41_def, List.drop_append]; simp [hpre8]) hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8
    sep_rw [Entails.of_eq (ik_b8_split sret b8 pk.bytes.toList hb8_len hb8_drop)]
    prog_steps
    have hl_a : (List.take 8 (List.drop 32 in41)).length = 8 := by simp [hin_len]
    have hl_b : (List.take 4 (List.drop 18 in41)).length = 4 := by simp [hin_len]
    have hl_c : (List.take 2 (List.drop 22 in41)).length = 2 := by simp [hin_len]
    rw [show ab 0 + 8#64 + 33#64 = ab 0 + 41#64 by bv_omega,
        show ab 0 + 88#64 = ab 1 from hab1_eq.symm,
        show ab 0 + 92#64 = ab 1 + 4#64 by rw [hab1_eq]; bv_omega,
        show ab 0 + 94#64 = ab 1 + 6#64 by rw [hab1_eq]; bv_omega]
    rw [show ab 1 = ab (0 + 1) from rfl] at hab1_bnd ⊢
    prog_reclaim; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    sep_rw [Entails.of_eq (show ptsTo sret .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 (-2#64))) = ptsToU64 sret .full resultOkNeg2Word from rfl)]
    sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad8); sep_cancel; all_goals (first | assumption | omega | bv_omega)
  · rw [hdes]; dsimp only [Except.map, CurvePubKeyResultOwn, ResultNeg2Own]
    ipm enter as [[hSl, ⟨pad7, tail24, pure hinfo, hTag, hPad7, hZero, hTail⟩], hRest]; rcases hinfo with ⟨_, hpad7_len, htail24_len⟩; ipm exit
    have ht0 : (out40.take 8).length = 8 := (by simp [hout40]); have ht1 : ((out40.drop 8).take 8).length = 8 := by simp [hout40]
    sep_rw [Entails.of_eq (sret40_8_to_8_8_32 sret out40 pad8 hout40 hpad8)]; sep_rw [Entails.of_eq (pk_err0_split (ab 0))]
    prog_steps; rw [show ab 0 + 8#64 + 1#64 = ab 0 + 9#64 by bv_omega, show ab 0 + 8#64 + 16#64 = ab 0 + 24#64 by bv_omega]; rw [show ab 1 = ab (0 + 1) from rfl] at hab1_bnd ⊢
    prog_reclaim; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; sep_cancel
    exact pack_ik_err_v5 (err := .noKeyTypeIdentifier) 7 _ _ (by sep_cancel) hsret48 (by decide) (by decide) (fun _ h => h) (by decide) (by simp [hout40, hpad8])
  · rw [hdes]; dsimp only [Except.map, CurvePubKeyResultOwn, ResultNeg2Own]
    ipm enter as [[hSl, ⟨pad7, tail30, pure hinfo, hTag, hPad7, hTwo, hTail⟩], hRest]; rcases hinfo with ⟨_, hpad7_len, htail30_len⟩; ipm exit
    have ht0 : (out40.take 8).length = 8 := (by simp [hout40]); have ht1 : ((out40.drop 8).take 8).length = 8 := by simp [hout40]
    sep_rw [Entails.of_eq (sret40_8_to_8_8_32 sret out40 pad8 hout40 hpad8)]; sep_rw [Entails.of_eq (pk_err1_split (ab 0) t)]
    prog_steps; rw [show ab 0 + 8#64 + 1#64 = ab 0 + 9#64 by bv_omega, show ab 0 + 8#64 + 10#64 = ab 0 + 18#64 by bv_omega]; rw [show ab 1 = ab (0 + 1) from rfl] at hab1_bnd ⊢
    prog_reclaim; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; sep_cancel
    exact pack_ik_err_v5 (err := .badKeyType t) 8 _ _ (by sep_cancel) hsret48 (by decide) (by decide) (fun _ h => h) (by decide) (by simp [hout40, hpad8])
  · rw [hdes]; dsimp only [Except.map, CurvePubKeyResultOwn, ResultNeg2Own]
    ipm enter as [[hSl, ⟨pad7, tail16, pure hinfo, hTag, hPad7, hTwo, hLen, hTail⟩], hRest]; rcases hinfo with ⟨_, hpad7_len, htail16_len⟩; ipm exit
    have ht0 : (out40.take 8).length = 8 := (by simp [hout40]); have ht1 : ((out40.drop 8).take 8).length = 8 := by simp [hout40]
    sep_rw [Entails.of_eq (sret40_8_to_8_8_32 sret out40 pad8 hout40 hpad8)]; sep_rw [Entails.of_eq (pk_err2_split (ab 0))]
    sep_rw [Entails.of_eq (show ptsToU64 (ab 0 + 8#64 + 16#64) .full (BitVec.ofNat 64 n) = ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 n) by simp only [BitVec.add_assoc]; rfl)]
    prog_steps; rw [show ab 0 + 8#64 + 1#64 = ab 0 + 9#64 by bv_omega, show ab 0 + 8#64 + 24#64 = ab 0 + 32#64 by bv_omega]; rw [show ab 1 = ab (0 + 1) from rfl] at hab1_bnd ⊢
    prog_reclaim; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; sep_cancel
    exact pack_ik_err_v5 (err := .badKeyLength n) 9 _ _ (by sep_cancel) hsret48 (by decide) (by decide) (fun _ h => h) (by decide) (by simp [hout40, hpad8])
theorem identity_key_decode_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr identityKeyDecodeSym) ctx
      (identityKeyDecodeSpec block sretPtr slicePtr dqSlice bs) := by
  rw [show pl.symAddr identityKeyDecodeSym = _ from hpl.sym_01]; exact identity_key_decode_atom_ok block sretPtr slicePtr dqSlice bs hpl hcore hlog hlog_align hlog_bnd
@[expose] def isSameAccountBool (ikA : IdentityKey) (nameA : List (BitVec 8)) (ikB : IdentityKey) (nameB : List (BitVec 8)) : Bool :=
  (ikA == ikB) &&
  match serviceIdParse uuidTryParse nameA, serviceIdParse uuidTryParse nameB with
  | some sidA, some sidB => sidA == sidB
  | _, _ => false
@[expose] def identityKeyIsSameAccountSpec (block : BitVec 64 → Nat → SepProp) (ikAPtr addrAPtr ikBPtr addrBPtr : BitVec 64) (dqIkA dqAddrA dqIkB dqAddrB : Dfrac) (ikA : IdentityKey) (nameA : List (BitVec 8)) (devA : BitVec 32) (ikB : IdentityKey) (nameB : List (BitVec 8)) (devB : BitVec 32) : AbiSpec where
  stackNeed := 1184
  pre := fun rb => ⌜rb.x0 = ikAPtr ∧ rb.x1 = addrAPtr ∧ rb.x2 = ikBPtr ∧ rb.x3 = addrBPtr⌝ ∗ IdentityKeyAt ikAPtr dqIkA ikA ∗ ProtocolAddressOwn block addrAPtr dqAddrA nameA devA ∗ IdentityKeyAt ikBPtr dqIkB ikB ∗ ProtocolAddressOwn block addrBPtr dqAddrB nameB devB
  post := fun _ rb' => ⌜rb'.x0 = if isSameAccountBool ikA nameA ikB nameB then 1#64 else 0#64⌝ ∗
    IdentityKeyAt ikAPtr dqIkA ikA ∗ ProtocolAddressOwn block addrAPtr dqAddrA nameA devA ∗ IdentityKeyAt ikBPtr dqIkB ikB ∗ ProtocolAddressOwn block addrBPtr dqAddrB nameB devB
#derive_abi_frames identityKeyIsSameAccountSpec
private theorem vec_buf_ptsTo (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) (hle : bs.length ≤ cap) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) : (if cap = 0 then emp else ptsTo bufPtr dq bs ∗ (if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)) = (ptsTo bufPtr dq bs ∗ (if cap = 0 then emp else if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)) ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64 := by
  refine ⟨?_, by omega⟩
  by_cases hc : cap = 0
  · subst hc; have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs; simp [AtomSep.ptsTo_nil]
  · simp [hc]
private theorem v5_demote_at {P R Q : SepProp} [AtomSep.IPM.ElimBupd Q] {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n) (hk : (ptsToUninit addr n ∗ R) ⊢ Q) : P ⊢ Q := by
  subst hlen
  refine Entails.trans hperm (Entails.trans (sepConj_mono_left R (AtomSep.IPM.ptsTo_to_uninit addr bs)) ?_)
  exact Entails.trans (AtomSep.bupd_frame_r _ _) (Entails.trans (AtomSep.bupd_mono hk) (@AtomSep.IPM.ElimBupd.elim_bupd SepProp _ Q _))
private theorem sid_split_u8_u64_u64 (p : BitVec 64) (k : Bool) (u : List.Vector (BitVec 8) 16) :
    ptsTo p .full (kindByte k :: u.toList) =
      (ptsToU8 p .full (kindByte k) ∗ ptsToU64 (p + 1#64) .full (Arm64.word64OfBytesLE u.toList 0) ∗
       ptsToU64 (p + 9#64) .full (Arm64.word64OfBytesLE u.toList 8)) := by
  have h16 : u.toList.length = 16 := u.toList_length
  have hlo : Arm64.leBytes64 (Arm64.word64OfBytesLE u.toList 0) = u.toList.take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]; simp
  have hhi : Arm64.leBytes64 (Arm64.word64OfBytesLE u.toList 8) = u.toList.drop 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]; exact List.take_of_length_le (by simp [h16])
  have hsplit : kindByte k :: u.toList = [kindByte k] ++ (u.toList.take 8 ++ u.toList.drop 8) := by
    rw [List.take_append_drop]; rfl
  rw [hsplit, ptsTo_append (by simp [h16]), ptsTo_append (by simp [h16])]
  simp only [ptsToU8, ptsToU64, hlo, hhi, List.length_singleton, List.length_take, h16, Nat.min_eq_left (by decide : 8 ≤ 16), BitVec.add_assoc]; rfl
private theorem uuid16_words_eq_iff' (uA uB : List.Vector (BitVec 8) 16) :
    (Arm64.word64OfBytesLE uA.toList 0 == Arm64.word64OfBytesLE uB.toList 0 &&
     Arm64.word64OfBytesLE uA.toList 8 == Arm64.word64OfBytesLE uB.toList 8) = (uA == uB) := by
  by_cases heq : uA = uB
  · subst heq; simp
  · rw [beq_eq_false_iff_ne.mpr heq, Bool.eq_false_iff]; intro hand; simp only [Bool.and_eq_true, beq_iff_eq] at hand
    apply heq; apply List.Vector.eq
    have ht1 := congrArg Arm64.leBytes64 hand.1; have ht2 := congrArg Arm64.leBytes64 hand.2
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [uA.toList_length]), AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [uB.toList_length])] at ht1
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [uA.toList_length]), AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [uB.toList_length])] at ht2
    simp only [List.drop_zero] at ht1
    rw [← List.take_append_drop 8 uA.toList, ← List.take_append_drop 8 uB.toList, ht1]
    have hdA : (uA.toList.drop 8).take 8 = uA.toList.drop 8 := List.take_of_length_le (by simp [uA.toList_length])
    have hdB : (uB.toList.drop 8).take 8 = uB.toList.drop 8 := List.take_of_length_le (by simp [uB.toList_length])
    rw [hdA, hdB] at ht2; rw [ht2]
private theorem repack_proto_addr (block : BitVec 64 → Nat → SepProp) (p buf : BitVec 64) (dq : Dfrac)
    (cap : Nat) (name pad : List (BitVec 8)) (dev : BitVec 32)
    (hp32 : p.toNat + 32 ≤ 2 ^ 64) (hpad : pad.length = 4) (hp24 : p.toNat + 24 ≤ 2 ^ 64)
    (hle : name.length ≤ cap) (hcap63 : cap < 2 ^ 63) (hbuf_ne : buf ≠ 0#64) (hbuf_cap : buf.toNat + cap ≤ 2 ^ 64) :
    (ptsToU32 (p + 24#64) dq dev ∗ ptsTo (p + 28#64) dq pad ∗
     ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) dq buf ∗
     ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 name.length) ∗ ptsTo buf dq name ∗
     (if cap = 0 then emp else if dq = .full then ptsToUninit (buf + BitVec.ofNat 64 name.length) (cap - name.length) ∗ block buf cap else emp)) ⊢
    ProtocolAddressOwn block p dq name dev := by
  dsimp only [ProtocolAddressOwn, RustVecU8Own]
  sep_rw [Entails.of_eq (vec_buf_ptsTo block dq cap buf name hle hbuf_cap).1.symm]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨hp32, hpad⟩ ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ cap))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ buf))
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hp24, hle, hcap63, hbuf_ne, hbuf_cap⟩ Entails.rfl))
  sep_cancel

private def v4PkEqPre (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (pkA pkB : PublicKey) : List (BitVec 64) → SepProp
  | [x0, x1] => ⌜x0 = ptrA ∧ x1 = ptrB⌝ ∗ PublicKeyAt ptrA dqA pkA ∗ PublicKeyAt ptrB dqB pkB
  | _ => ⌜False⌝
private def v4PkEqPost (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (pkA pkB : PublicKey) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r] => ⌜r = if pkA == pkB then 1#64 else 0#64⌝ ∗ PublicKeyAt ptrA dqA pkA ∗ PublicKeyAt ptrB dqB pkB
  | _, _ => ⌜False⌝
private theorem fnSpecAt_pk_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (ccId : ProofLib.V4.CallConvId) (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (pkA pkB : PublicKey) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr publicKeyEqSym) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 1 80 .sysv) (ProofLib.Arm64.V4.Bridges.mkV4GprSpec ccId 2 1 (v4PkEqPre ptrA ptrB dqA dqB pkA pkB) (v4PkEqPost ptrA ptrB dqA dqB pkA pkB))) :=
  ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (public_key_eq_sym_ok ptrA ptrB dqA dqB pkA pkB hpl hcore hbb)
private theorem fnSpecAt_sid_parse {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (ccId : ProofLib.V4.CallConvId) (sretPtr strPtr : BitVec 64) (dqStr : Dfrac) (str : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (wire : ProtocolExtWire onExit pl ctx m) (hcore : ctx ⊢ ProtocolCoreCtx pl) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr serviceIdParseSym) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (ProofLib.Arm64.V4.aapcs64SretCallSig 2 1104 .sysv) (ProofLib.Arm64.V5.mkV4SretSpec ccId 2 (v4SidParsePre sretPtr strPtr dqStr str) (v4SidParsePost sretPtr strPtr dqStr str))) :=
  AtomSep.ABI.V2.FnSpecAt.ofAbiCallOk_sret (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (service_id_parse_sym_ok sretPtr strPtr dqStr str hpl wire hcore)
theorem identity_key_is_same_account_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (ikAPtr addrAPtr ikBPtr addrBPtr : BitVec 64) (dqIkA dqAddrA dqIkB dqAddrB : Dfrac) (ikA : IdentityKey) (nameA : List (BitVec 8)) (devA : BitVec 32) (ikB : IdentityKey) (nameB : List (BitVec 8)) (devB : BitVec 32) (hpl : ProtocolPlacementCore pl) (wire : ProtocolExtWire onExit pl ctx m) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) : AbiCallOk onExit (pl.atomAddr rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_accountAtom.id) ctx (identityKeyIsSameAccountSpec m.Block ikAPtr addrAPtr ikBPtr addrBPtr dqIkA dqAddrA dqIkB dqAddrB ikA nameA devA ikB nameB devB) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_accountAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_accountAtom pl := Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  let symAddr : ProofLib.V4.SymId → BitVec 64 | 0 => pl.symAddr publicKeyEqSym | 1 => pl.symAddr serviceIdParseSym | 2 => pl.atomAddr rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_accountAtom.id | _ => 0#64
  let stackOf : ProofLib.V4.SymId → Nat | 0 => 80 | 1 => 1104 | 2 => 1184 | _ => 0
  let pkEqSpec := ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 2 1 (v4PkEqPre ikAPtr ikBPtr dqIkA dqIkB ikA.publicKey ikB.publicKey) (v4PkEqPost ikAPtr ikBPtr dqIkA dqIkB ikA.publicKey ikB.publicKey)
  let sidFam : BitVec 64 × BitVec 64 × Dfrac × List (BitVec 8) → ProofLib.V4.V4CallSpec SepProp := fun p => ProofLib.Arm64.V5.mkV4SretSpec 2 2 (v4SidParsePre p.1 p.2.1 p.2.2.1 p.2.2.2) (v4SidParsePost p.1 p.2.1 p.2.2.1 p.2.2.2)
  let ext := ((ProofLib.Arm64.V4.Arm64EnvCtx.empty symAddr GeneratedLean.VDec.ProtoV5Core10Decomp.protoCore10_ccTable).withCall 0 1 pkEqSpec).withCallFam 1 2 sidFam
  have hExtSound : ProofLib.Arm64.V5.Arm64ExtSound onExit ctx ext stackOf .sysv :=
    ProofLib.Arm64.V5.arm64ExtSound_withCallFam (ProofLib.Arm64.V5.arm64ExtSound_withCall (ProofLib.Arm64.V5.arm64ExtSound_empty symAddr GeneratedLean.VDec.ProtoV5Core10Decomp.protoCore10_ccTable stackOf) rfl rfl (fnSpecAt_pk_eq 1 ikAPtr ikBPtr dqIkA dqIkB ikA.publicKey ikB.publicKey hpl hcore hbb)) rfl rfl (fun p => fnSpecAt_sid_parse 2 p.1 p.2.1 p.2.2.1 p.2.2.2 hpl wire hcore)
  let P := ProofLib.Core.V5.MidProg.add ProofLib.Core.V5.MidProg.empty 2 { fn := GeneratedLean.VDec.ProtoV5Core10Decomp.protoCore10_l2, cc := 0, abPred := ProofLib.Arm64.V4.FrameChunksAbLayout GeneratedLean.VDec.ProtoV5Core10Decomp.protoCore10_hints.frameSize GeneratedLean.VDec.ProtoV5Core10Decomp.protoCore10_hints.chunks }
  have hLinked : ProofLib.Arm64.V5.Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    ProofLib.Arm64.V5.arm64ProgLinked_add (ProofLib.Arm64.V5.arm64ProgLinked_empty hExtSound) rfl fun envCtx _ _ _ hEnvCalls =>
      GeneratedLean.VDec.ProtoV5Core10Decomp.protoCore10_lowerSoundWith onExit pl ctx envCtx 1104 (fun d => stackOf d.sym) hcode hven
        (fun d hd => by simp [GeneratedLean.VDec.ProtoV5Core10Decomp.protoCore10_hints] at hd; rcases hd with rfl | rfl <;> decide)
        (ProofLib.Arm64.V5.Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by simp [GeneratedLean.VDec.ProtoV5Core10Decomp.protoCore10_hints] at hd; rcases hd with rfl | rfl <;> exact ⟨rfl, rfl, by simp [ext, symAddr, ProofLib.Arm64.V4.Arm64EnvCtx.empty, publicKeyEqSym, serviceIdParseSym]⟩)
  let preFn : List (BitVec 64) → SepProp
    | [x0, x1, x2, x3] => ⌜x0 = ikAPtr ∧ x1 = addrAPtr ∧ x2 = ikBPtr ∧ x3 = addrBPtr⌝ ∗ IdentityKeyAt ikAPtr dqIkA ikA ∗ ProtocolAddressOwn m.Block addrAPtr dqAddrA nameA devA ∗ IdentityKeyAt ikBPtr dqIkB ikB ∗ ProtocolAddressOwn m.Block addrBPtr dqAddrB nameB devB
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp
    | _, [r] => ⌜r = if isSameAccountBool ikA nameA ikB nameB then 1#64 else 0#64⌝ ∗ IdentityKeyAt ikAPtr dqIkA ikA ∗ ProtocolAddressOwn m.Block addrAPtr dqAddrA nameA devA ∗ IdentityKeyAt ikBPtr dqIkB ikB ∗ ProtocolAddressOwn m.Block addrBPtr dqAddrB nameB devB
    | _, _ => ⌜False⌝
  refine ProofLib.Arm64.V5.abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 4) (nRets := 1) hLinked rfl (Nat.le_refl _) preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> try (simp at hlen; done)
  dsimp only [preFn, postFn]; ipm enter as [hCtx, pure h1, hIkA, hAddrA, hIkB, hAddrB]; rcases h1 with ⟨rfl, rfl, rfl, rfl⟩; ipm exit
  prog_inline; intro ab _hab; prog_alloca_split (ab 0) into [12, 17, 3]
  ipm enter as [hRest, pure hab_bnd, hAll]; have hab12_bnd : (ab 0 + 12#64).toNat + 17 ≤ 2 ^ 64 := (by bv_omega); ipm exit
  dsimp only [IdentityKeyAt]; prog_steps
  prog_ext_call! (Or.inr (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ 0 1 pkEqSpec)) => pkRet
  ipm enter as [[pure hpkRet, hPkA, hPkB], hRest]
  have hik_beq : (ikA.publicKey == ikB.publicKey) = (ikA == ikB) := by cases ikA; cases ikB; simp
  rw [hik_beq] at hpkRet; ipm exit
  by_cases hik : ikA = ikB
  · have hik_t : (ikA == ikB) = true := beq_iff_eq.mpr hik; simp [hik_t] at hpkRet; subst hpkRet; simp only [isSameAccountBool, hik_t, Bool.true_and]
    conv_lhs => dsimp only [ProtocolAddressOwn, RustVecU8Own]
    ipm enter as [hE1, [hPkA, hPkB], hE2, [[hE3, [hCtx, ⟨padA, pure hadA_info, ⟨capA, bufA, pure hvecA_info, hACap, hABuf, hALen, hABufOwn⟩, hA24, hA28⟩], ⟨padB, pure hadB_info, ⟨capB, bufB, pure hvecB_info, hBCap, hBBuf, hBLen, hBBufOwn⟩, hB24, hB28⟩], hAll, hE4]]
    rcases hadA_info with ⟨hadA_bnd, hpadA_len⟩; rcases hvecA_info with ⟨hadA24, hleA, hcapA63, hbufA_ne, hbufA_cap⟩
    rcases hadB_info with ⟨hadB_bnd, hpadB_len⟩; rcases hvecB_info with ⟨hadB24, hleB, hcapB63, hbufB_ne, hbufB_cap⟩; ipm exit
    obtain ⟨hvecA, hbufA_bnd⟩ := vec_buf_ptsTo m.Block dqAddrA capA bufA nameA hleA hbufA_cap
    obtain ⟨hvecB, hbufB_bnd⟩ := vec_buf_ptsTo m.Block dqAddrB capB bufB nameB hleB hbufB_cap
    sep_rw [Entails.of_eq hvecA]; sep_rw [Entails.of_eq hvecB]
    have hrepackA := repack_proto_addr m.Block x1 bufA dqAddrA capA nameA padA devA hadA_bnd hpadA_len hadA24 hleA hcapA63 hbufA_ne hbufA_cap
    have hrepackB := repack_proto_addr m.Block x3 bufB dqAddrB capB nameB padB devB hadB_bnd hpadB_len hadB24 hleB hcapB63 hbufB_ne hbufB_cap
    prog_steps
    prog_ext_call! (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ 1 2 sidFam (ab 0 + 12#64, bufA, dqAddrA, nameA)) => _
    · dsimp only; exact ⟨rfl, rfl, rfl, by omega, hab12_bnd, hbufA_bnd⟩
    dsimp only [v4SidParsePost]
    cases hsA : serviceIdParse uuidTryParse nameA with
    | none =>
      dsimp only [ServiceIdOptOwn]
      ipm enter as [[⟨tailA, pure htailA_info, hSidA⟩, hNameA], hRest]
      rcases htailA_info with ⟨_, htailA_len⟩; ipm exit
      sep_rw [Entails.of_eq (sid_u8_split (ab 0 + 12#64) 2#8 tailA htailA_len)]
      rw [show ab 0 + 12#64 + 1#64 = ab 0 + 13#64 by bv_omega]
      prog_steps; prog_reclaim; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      sep_rw [hrepackA]; sep_rw [hrepackB]; sep_cancel; rfl
    | some sidA =>
      rcases sidA with ⟨kA, uA⟩
      dsimp only [ServiceIdOptOwn, ServiceIdAt]
      ipm enter as [[[pure _, hSidA], hNameA], hRest]; ipm exit
      have hspA := sid_split_u8_u64_u64 (ab 0 + 12#64) kA uA
      have hspA' : (ptsToU8 (ab 0 + 12#64) .full (kindByte kA) ∗
          ptsToU64 (ab 0 + 13#64) .full (Arm64.word64OfBytesLE uA.toList 0) ∗
          ptsToU64 (ab 0 + 21#64) .full (Arm64.word64OfBytesLE uA.toList 8)) =
          ptsTo (ab 0 + 12#64) .full (kindByte kA :: uA.toList) := by
        rw [← show ab 0 + 12#64 + 1#64 = ab 0 + 13#64 by bv_omega, ← show ab 0 + 12#64 + 9#64 = ab 0 + 21#64 by bv_omega]
        exact hspA.symm
      sep_rw [Entails.of_eq hspA]
      rw [show ab 0 + 12#64 + 1#64 = ab 0 + 13#64 by bv_omega, show ab 0 + 12#64 + 9#64 = ab 0 + 21#64 by bv_omega]
      cases kA <;> {
        simp only [kindByte, ↓reduceIte, Bool.false_eq_true] at hspA' ⊢
        prog_steps
        sep_rw [Entails.of_eq hspA']
        refine v5_demote_at (addr := ab 0 + 12#64) (n := 17) (by sep_cancel; exact Entails.rfl) (by simp [uA.toList_length]) ?_
        prog_ext_call! (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ 1 2 sidFam (ab 0 + 12#64, bufB, dqAddrB, nameB)) => _
        · dsimp only; exact ⟨rfl, rfl, rfl, by omega, hab12_bnd, hbufB_bnd⟩
        dsimp only [v4SidParsePost]
        cases hsB : serviceIdParse uuidTryParse nameB with
        | none =>
          dsimp only [ServiceIdOptOwn]
          ipm enter as [[⟨tailB, pure htailB_info, hSidB⟩, hNameB], hRest]
          rcases htailB_info with ⟨_, htailB_len⟩; ipm exit
          sep_rw [Entails.of_eq (sid_u8_split (ab 0 + 12#64) 2#8 tailB htailB_len)]
          rw [show ab 0 + 12#64 + 1#64 = ab 0 + 13#64 by bv_omega]
          prog_steps; prog_reclaim; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          sep_rw [hrepackA]; sep_rw [hrepackB]; sep_cancel; try rfl
        | some sidB =>
          rcases sidB with ⟨kB, uB⟩
          dsimp only [ServiceIdOptOwn, ServiceIdAt]
          ipm enter as [[[pure _, hSidB], hNameB], hRest]; ipm exit
          sep_rw [Entails.of_eq (sid_split_u8_u64_u64 (ab 0 + 12#64) kB uB)]
          rw [show ab 0 + 12#64 + 1#64 = ab 0 + 13#64 by bv_omega, show ab 0 + 12#64 + 9#64 = ab 0 + 21#64 by bv_omega]
          cases kB <;> {
            simp only [kindByte, ↓reduceIte, Bool.false_eq_true]
            prog_steps; prog_reclaim; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
            sep_rw [hrepackA]; sep_rw [hrepackB]; sep_cancel
            first
            | rfl
            | (by_cases hu : uA = uB
               · subst hu; simp
               · have hiff := uuid16_words_eq_iff' uA uB; rw [beq_eq_false_iff_ne.mpr hu] at hiff
                 by_cases hw0 : Arm64.word64OfBytesLE uA.toList 0 = Arm64.word64OfBytesLE uB.toList 0
                 · have hw8 : Arm64.word64OfBytesLE uA.toList 8 ≠ Arm64.word64OfBytesLE uB.toList 8 := by intro h8; simp [hw0, h8] at hiff
                   simp [hw0, hw8, hu]
                 · simp [hw0, hu])
          }
      }
  · -- `ikA != ikB`
    have hik_f : (ikA == ikB) = false := beq_eq_false_iff_ne.mpr hik
    simp [hik_f] at hpkRet; subst hpkRet
    simp only [isSameAccountBool, hik_f, Bool.false_and]
    prog_steps
    prog_reclaim
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    sep_cancel
theorem identity_key_is_same_account_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (ikAPtr addrAPtr ikBPtr addrBPtr : BitVec 64) (dqIkA dqAddrA dqIkB dqAddrB : Dfrac) (ikA : IdentityKey) (nameA : List (BitVec 8)) (devA : BitVec 32) (ikB : IdentityKey) (nameB : List (BitVec 8)) (devB : BitVec 32) (hpl : ProtocolPlacementCore pl) (wire : ProtocolExtWire onExit pl ctx m) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) : AbiCallOk onExit (pl.symAddr identityKeyIsSameAccountSym) ctx (identityKeyIsSameAccountSpec m.Block ikAPtr addrAPtr ikBPtr addrBPtr dqIkA dqAddrA dqIkB dqAddrB ikA nameA devA ikB nameB devB) := by
  rw [show pl.symAddr identityKeyIsSameAccountSym = _ from hpl.sym_00]; exact identity_key_is_same_account_atom_ok ikAPtr addrAPtr ikBPtr addrBPtr
    dqIkA dqAddrA dqIkB dqAddrB ikA nameA devA ikB nameB devB hpl wire hcore hbb
@[expose] def kemPublicKeyLengthSpec : AbiSpec := { stackNeed := (0), pre := (fun _ => emp), post := (fun _ rb' => ⌜rb'.x0 = 1568#64⌝) }
#derive_abi_frames kemPublicKeyLengthSpec
theorem kem_public_key_length_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hcore : ctx ⊢ ProtocolCoreCtx pl) : AbiCallOk onExit (pl.atomAddr rNvXs4_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_6PublicNtB5_7KeyKind10key_lengthAtom.id) ctx kemPublicKeyLengthSpec := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvXs4_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_6PublicNtB5_7KeyKind10key_lengthAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded rNvXs4_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_6PublicNtB5_7KeyKind10key_lengthAtom pl :=
    Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noRelocs rfl)
  refine ProofLib.Arm64.V5.abiCallOk_of_funcIR_buf_noTpidr_gpr_cc
    (plan := ProofLib.Core.V5.Mem2RegPlan.empty)
    (ProofLib.Core.V5.checkMem2Reg_empty _) rfl (Nat.le_refl 0)
    (GeneratedLean.VDec.ProtoV5Core14Decomp.protoCore14_lowerSound onExit pl ctx
      (ProofLib.Arm64.V4.Arm64EnvCtx.empty (fun _ => 0#64) GeneratedLean.VDec.ProtoV5Core14Decomp.protoCore14_ccTable)
      hcode hven)
    (fun _ => emp) (fun _ rs => ⌜rs = [1568#64]⌝)
    (fun _ => Entails.rfl)
    (fun _ _ => by
      dsimp only [kemPublicKeyLengthSpec, GeneratedLean.VDec.ProtoV5Core14Decomp.protoCore14_cc,
        List.length_cons, List.length_nil, ProofLib.Arm64.V5.aapcs64GprVals]
      exact AtomSep.pure_elim fun h => by injection h with h0; exact AtomSep.pure_intro h0)
    (fun xs ab hlen => by
      cases xs with
      | nil =>
        refine ProofLib.Arm64.V5.bufWitness_intro
          (raw := ProofLib.Core.V5.BufRawSem.empty)
          (hLe := ProofLib.Core.V5.instBufRawLeEmpty _)
          (m₀ := []) (m₁ := []) (F := emp) (rets := [.int .w64 1568#64]) ?_
          (by simp [ProofLib.Core.V5.interpBufMem]; exact Entails.rfl)
          (by simp [ProofLib.Core.V5.interpBufMem, GeneratedLean.VDec.ProtoV5Core14Decomp.protoCore14_cc,
            ProofLib.Arm64.V4.Bridges.matchGprList]; exact Entails.rfl)
        buf_enter; buf_steps; exact ⟨⟨_, rfl⟩, rfl⟩
      | cons _ _ => simp [GeneratedLean.VDec.ProtoV5Core14Decomp.protoCore14_cc] at hlen)
theorem kem_public_key_length_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) : AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec := by rw [show pl.symAddr kemPublicKeyLengthSym = _ from hpl.sym_54]; exact kem_public_key_length_atom_ok hcore
@[expose] def kemKeyPairDecode (pubBs privBs : List (BitVec 8)) : Option (List (BitVec 8) × List (BitVec 8)) :=
  if pubBs.head? == some 8#8 && pubBs.length == 1569 &&
     privBs.head? == some 8#8 && privBs.length == 3169 then
    some (pubBs.drop 1, privBs.drop 1)
  else none
@[expose] def kemKeyPairHeapAfter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (pubBs privBs : List (BitVec 8)) (physAvail slotsAvail : Nat) : SepProp :=
  if pubBs.head? == some 8#8 && pubBs.length == 1569 then
    if privBs.head? == some 8#8 && privBs.length == 3169 then
      m.Heap (physAvail - mallocPhysCost 1568 - mallocPhysCost 3168)
        (slotsAvail - mallocSlotsCost 1568 - mallocSlotsCost 3168)
    else
      m.Heap (physAvail - mallocPhysCost 1568 + freePhysRefund 1568)
        (slotsAvail - mallocSlotsCost 1568)
  else
    m.Heap physAvail slotsAvail
@[expose] def kemKeyPairFromPubPrivSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 64 + m.mallocStackNeed + m.freeStackNeed
  pre := fun rb => ⌜rb.x8 = sretPtr ∧ rb.x0 = pubPtr ∧ rb.x1 = BitVec.ofNat 64 pubBs.length ∧ rb.x2 = privPtr ∧ rb.x3 = BitVec.ofNat 64 privBs.length ∧ pubBs.length < 2 ^ 63 ∧ privBs.length < 2 ^ 63 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ pubPtr.toNat + pubBs.length ≤ 2 ^ 64 ∧ privPtr.toNat + privBs.length ≤ 2 ^ 64 ∧ mallocPhysCost 1568 + mallocPhysCost 3168 ≤ physAvail ∧ mallocSlotsCost 1568 + mallocSlotsCost 3168 ≤ slotsAvail⌝ ∗ ptsToUninit sretPtr 48 ∗ ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ => ResultNeg2AnyErrOwn m.Block 32 (fun p dq (ek, dk) => KemKeyPairOwn m.Block p dq ek dk)
      sretPtr .full (kemKeyPairDecode pubBs privBs) ∗
    ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs ∗ kemKeyPairHeapAfter m pubBs privBs physAvail slotsAvail
#derive_abi_frames kemKeyPairFromPubPrivSpec
private def v4ShimPre : List (BitVec 64) → SepProp := fun _ => emp
private def v4ShimPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ => emp
private def v4AllocPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : List (BitVec 64) → SepProp
  | [sz, al] => ⌜1 ≤ sz.toNat ∧ sz.toNat ≤ MAX_MALLOC_REQ ∧ al.toNat ≤ 16 ∧ al.toNat ≤ sz.toNat ∧ mallocPhysCost sz.toNat ≤ physAvail ∧ mallocSlotsCost sz.toNat ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail
  | _ => ⌜False⌝
private def v4AllocPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [sz, _], [p] => ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + sz.toNat ≤ Arm64.USER_VA_LIMIT ∧ p.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit p sz.toNat ∗ m.Block p sz.toNat ∗ m.Heap (physAvail - mallocPhysCost sz.toNat) (slotsAvail - mallocSlotsCost sz.toNat)
  | _, _ => ⌜False⌝
private def v4MemcpyPre (dq : Dfrac) (bs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src, n] => ⌜bs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat ∗ ptsTo src dq bs
  | _ => ⌜False⌝
private def v4MemcpyPost (dq : Dfrac) (bs : List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], [r] => ptsTo dst .full bs ∗ ptsTo src dq bs ∗ ⌜r = dst⌝
  | _, _ => ⌜False⌝
private def v4FreeBlockPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (ptr : BitVec 64) (req physAvail slotsAvail : Nat) : List (BitVec 64) → SepProp
  | [p, _, _] => ⌜p = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap physAvail slotsAvail
  | _ => ⌜False⌝
private def v4FreeBlockPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (req physAvail slotsAvail : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, _ => m.Heap (physAvail + freePhysRefund req) slotsAvail
private theorem fnSpecAt_shim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (ccId : ProofLib.V4.CallConvId) (rt : RuntimeSatisfiesModule pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr rustNoAllocShimSym) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 0 0 0 .sysv) (ProofLib.Arm64.V4.Bridges.mkV4GprSpec ccId 0 0 v4ShimPre v4ShimPost)) :=
  ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (rt.rust_no_alloc_shim_ok hrt)
private theorem fnSpecAt_alloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (ccId : ProofLib.V4.CallConvId) (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) (rt : RuntimeSatisfiesModule pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr rustAllocSym) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 1 m.mallocStackNeed .sysv) (ProofLib.Arm64.V4.Bridges.mkV4GprSpec ccId 2 1 (v4AllocPre m physAvail slotsAvail) (v4AllocPost m physAvail slotsAvail))) :=
  ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (rt.rust_alloc_ok m physAvail slotsAvail hrt hm)
private theorem fnSpecAt_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (ccId : ProofLib.V4.CallConvId) (dq : Dfrac) (bs : List (BitVec 8)) (rt : RuntimeSatisfiesModule pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "memcpy") (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv) (ProofLib.Arm64.V4.Bridges.mkV4GprSpec ccId 3 1 (v4MemcpyPre dq bs) (v4MemcpyPost dq bs))) :=
  ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)) (memcpy_uninit_sym_ok dq bs rt.placement.sym_memcpy))
private theorem fnSpecAt_free_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (ccId : ProofLib.V4.CallConvId) (m : MallocngIface onExit pl) (ptr : BitVec 64) (req physAvail slotsAvail : Nat) (rt : RuntimeSatisfiesModule pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr rustDeallocSym) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 0 m.freeStackNeed .sysv) (ProofLib.Arm64.V4.Bridges.mkV4GprSpec ccId 3 0 (v4FreeBlockPre m ptr req physAvail slotsAvail) (v4FreeBlockPost m req physAvail slotsAvail))) :=
  ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (rt.rust_dealloc_block_ok m ptr req physAvail slotsAvail hrt hm)
private def v4KemPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (physAvail slotsAvail : Nat) : BitVec 64 → List (BitVec 64) → SepProp
  | x8, [x0, x1, x2, x3] => ⌜x8 = sretPtr ∧ x0 = pubPtr ∧ x1 = BitVec.ofNat 64 pubBs.length ∧ x2 = privPtr ∧ x3 = BitVec.ofNat 64 privBs.length ∧ pubBs.length < 2 ^ 63 ∧ privBs.length < 2 ^ 63 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ pubPtr.toNat + pubBs.length ≤ 2 ^ 64 ∧ privPtr.toNat + privBs.length ≤ 2 ^ 64 ∧ mallocPhysCost 1568 + mallocPhysCost 3168 ≤ physAvail ∧ mallocSlotsCost 1568 + mallocSlotsCost 3168 ≤ slotsAvail⌝ ∗ ptsToUninit sretPtr 48 ∗ ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs ∗ m.Heap physAvail slotsAvail
  | _, _ => ⌜False⌝
private def v4KemPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (physAvail slotsAvail : Nat) : BitVec 64 → List (BitVec 64) → SepProp :=
  fun _ _ => ResultNeg2AnyErrOwn m.Block 32 (fun p dq (ek, dk) => KemKeyPairOwn m.Block p dq ek dk) sretPtr .full (kemKeyPairDecode pubBs privBs) ∗ ptsTo pubPtr dqPub pubBs ∗ ptsTo privPtr dqPriv privBs ∗ kemKeyPairHeapAfter m pubBs privBs physAvail slotsAvail

private theorem pack_err_spe_v5 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (tag : Nat)
    (w1 : BitVec 64) {w2 w3 : BitVec 64} (m24 m32 m40 : List (BitVec 8))
    (hp48 : p.toNat + 48 ≤ 2 ^ 64) (hm24 : m24.length = 8) (hm32 : m32.length = 8) (hm40 : m40.length = 8)
    (htag : w1 = speTagBaseWord + BitVec.ofNat 64 tag) (hcopy : DefsLayout.isSpeCopyTag tag = true) :
    (ptsTo p .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 w1)) ∗
     ptsTo (p + 8#64) .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 w2)) ∗
     ptsTo (p + 16#64) .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 w3)) ∗
     ptsTo (p + 24#64) .full m24 ∗ ptsTo (p + 32#64) .full m32 ∗ ptsTo (p + 40#64) .full m40) ⊢
    SignalProtocolErrorAnyOwn block p .full := by
  subst htag; dsimp only [SignalProtocolErrorAnyOwn]
  refine Entails.trans ?_ (sepExists_intro _ (.copy tag (leBytes64 w2 ++ (leBytes64 w3 ++ (m24 ++ (m32 ++ m40))))))
  dsimp only [SignalProtocolErrorValOwn, ptsToU64]
  refine pure_sepConj_intro_left ⟨hp48, hcopy, by simp [Arm64.leBytes64, hm24, hm32, hm40]⟩ ?_
  rw [ptsTo_append (bs1 := leBytes64 w2) (by simp [Arm64.leBytes64, hm24, hm32, hm40]),
      ptsTo_append (bs1 := leBytes64 w3) (by simp [Arm64.leBytes64, hm24, hm32, hm40]),
      ptsTo_append (bs1 := m24) (by simp [hm24, hm32, hm40]),
      ptsTo_append (bs1 := m32) (by simp [hm32, hm40])]
  simp only [len_leBytes64, hm24, hm32, BitVec.add_assoc]; sep_cancel
private theorem bupd_of_demote {P Q A B R : SepProp}
    (hp : P ⊢ A ∗ R) (hdem : A ⊢ |==> B) (hq : B ∗ R ⊢ Q) : P ⊢ |==> Q :=
  Entails.trans hp (Entails.trans (sepConj_mono_left _ hdem)
    (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono hq)))
private theorem sret48_split6 (sret : BitVec 64) : ptsToUninit sret 48 =
    (ptsToUninit sret 8 ∗ ptsToUninit (sret + 8#64) 8 ∗ ptsToUninit (sret + 16#64) 8 ∗
     ptsToUninit (sret + 24#64) 8 ∗ ptsToUninit (sret + 32#64) 8 ∗ ptsToUninit (sret + 40#64) 8) := by
  rw [ptsToUninit_add (addr := sret) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := sret + 8#64) (m := 8) (n := 32) (by decide), show sret + 8#64 + 8#64 = sret + 16#64 by bv_omega,
      ptsToUninit_add (addr := sret + 16#64) (m := 8) (n := 24) (by decide), show sret + 16#64 + 8#64 = sret + 24#64 by bv_omega,
      ptsToUninit_add (addr := sret + 24#64) (m := 8) (n := 16) (by decide), show sret + 24#64 + 8#64 = sret + 32#64 by bv_omega,
      ptsToUninit_add (addr := sret + 32#64) (m := 8) (n := 8) (by decide), show sret + 32#64 + 8#64 = sret + 40#64 by bv_omega]
private theorem box_slice_v5 (block : BitVec 64 → Nat → SepProp) (dst ptr : BitVec 64) (bs : List (BitVec 8))
    (n : Nat) (hlen : bs.length = n) (hn : n ≠ 0) (hn63 : n < 2 ^ 63)
    (hdst16 : dst.toNat + 16 ≤ 2 ^ 64) (hptr_ne : ptr ≠ 0#64) (hptr_bnd : ptr.toNat + n ≤ 2 ^ 64) :
    (ptsTo dst .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 ptr)) ∗
     ptsTo (dst + 8#64) .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 n))) ∗
     ptsTo ptr .full bs ∗ block ptr n) ⊢ RustBoxSliceOwn block dst .full bs := by
  dsimp only [RustBoxSliceOwn]; simp only [hlen, hn, ↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ ptr)
  refine pure_sepConj_intro_left ⟨hdst16, hn63, hptr_ne, hptr_bnd⟩ ?_; sep_cancel

theorem kem_key_pair_from_public_and_private_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr rNvMsi_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_7KeyPair23from_public_and_privateAtom.id) ctx (kemKeyPairFromPubPrivSpec m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMsi_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_7KeyPair23from_public_and_privateAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded rNvMsi_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_7KeyPair23from_public_and_privateAtom pl := Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  let symAddr : ProofLib.V4.SymId → BitVec 64
    | 0 => pl.symAddr rustNoAllocShimSym | 1 => pl.symAddr rustAllocSym | 2 => pl.symAddr "memcpy" | 3 => pl.symAddr rustDeallocSym
    | 4 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc5alloc18handle_alloc_error" | 5 => pl.atomAddr rNvMsi_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_7KeyPair23from_public_and_privateAtom.id | _ => 0#64
  let stackOf : ProofLib.V4.SymId → Nat | 1 => m.mallocStackNeed | 3 => m.freeStackNeed | 5 => 64 + (m.mallocStackNeed + m.freeStackNeed) | _ => 0
  let shimSpec := ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 0 0 v4ShimPre v4ShimPost
  let allocFam : Nat × Nat → ProofLib.V4.V4CallSpec SepProp := fun p => ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 2 1 (v4AllocPre m p.1 p.2) (v4AllocPost m p.1 p.2)
  let mcFam : Dfrac × List (BitVec 8) → ProofLib.V4.V4CallSpec SepProp := fun p => ProofLib.Arm64.V4.Bridges.mkV4GprSpec 3 3 1 (v4MemcpyPre p.1 p.2) (v4MemcpyPost p.1 p.2)
  let freeFam : BitVec 64 → ProofLib.V4.V4CallSpec SepProp := fun ptr => ProofLib.Arm64.V4.Bridges.mkV4GprSpec 4 3 0 (v4FreeBlockPre m ptr 1568 (physAvail - mallocPhysCost 1568) (slotsAvail - mallocSlotsCost 1568)) (v4FreeBlockPost m 1568 (physAvail - mallocPhysCost 1568) (slotsAvail - mallocSlotsCost 1568))
  let ext := ((((ProofLib.Arm64.V4.Arm64EnvCtx.empty symAddr GeneratedLean.VDec.ProtoV5Core12Decomp.protoCore12_ccTable).withCall 0 1 shimSpec).withCallFam 1 2 allocFam).withCallFam 2 3 mcFam).withCallFam 3 4 freeFam
  have hExtSound : ProofLib.Arm64.V5.Arm64ExtSound onExit ctx ext stackOf .sysv :=
    ProofLib.Arm64.V5.arm64ExtSound_withCallFam (ProofLib.Arm64.V5.arm64ExtSound_withCallFam (ProofLib.Arm64.V5.arm64ExtSound_withCallFam (ProofLib.Arm64.V5.arm64ExtSound_withCall (ProofLib.Arm64.V5.arm64ExtSound_empty symAddr GeneratedLean.VDec.ProtoV5Core12Decomp.protoCore12_ccTable stackOf) rfl rfl (fnSpecAt_shim 1 rt hrt)) rfl rfl (fun p => fnSpecAt_alloc 2 m p.1 p.2 rt hrt hm)) rfl rfl (fun p => fnSpecAt_memcpy 3 p.1 p.2 rt hrt)) rfl rfl (fun ptr => fnSpecAt_free_block 4 m ptr 1568 (physAvail - mallocPhysCost 1568) (slotsAvail - mallocSlotsCost 1568) rt hrt hm)
  let P := ProofLib.Core.V5.MidProg.add ProofLib.Core.V5.MidProg.empty 5 { fn := GeneratedLean.VDec.ProtoV5Core12Decomp.protoCore12_l2, cc := 0, abPred := ProofLib.Arm64.V4.FrameChunksAbLayout GeneratedLean.VDec.ProtoV5Core12Decomp.protoCore12_hints.frameSize GeneratedLean.VDec.ProtoV5Core12Decomp.protoCore12_hints.chunks }
  have hLinked : ProofLib.Arm64.V5.Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    ProofLib.Arm64.V5.arm64ProgLinked_add (ProofLib.Arm64.V5.arm64ProgLinked_empty hExtSound) rfl fun envCtx _ _ _ hEnvCalls =>
      GeneratedLean.VDec.ProtoV5Core12Decomp.protoCore12_lowerSoundWith onExit pl ctx envCtx (m.mallocStackNeed + m.freeStackNeed) (fun d => stackOf d.sym) hcode hven
        (fun d hd => by simp [GeneratedLean.VDec.ProtoV5Core12Decomp.protoCore12_hints] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp only [stackOf] <;> omega)
        (ProofLib.Arm64.V5.Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by simp [GeneratedLean.VDec.ProtoV5Core12Decomp.protoCore12_hints] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, by simp [ext, symAddr, ProofLib.Arm64.V4.Arm64EnvCtx.empty, rustNoAllocShimSym, rustAllocSym, rustDeallocSym]⟩)
  refine ProofLib.Arm64.V5.abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 5) (ccId := 0) (nArgs := 4)
    hLinked rfl (by simp only [stackOf, kemKeyPairFromPubPrivSpec]; omega) (v4KemPre m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs physAvail slotsAvail) (v4KemPost m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs physAvail slotsAvail) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_ (by rfl)
  intro sret xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> try (simp at hlen; done)
  dsimp only [v4KemPre, v4KemPost]
  ipm enter as [hCtx, pure h1, hSret, hPub, hPriv, hHeap]; rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, hpub63, hpriv63, hsret48, hpub_bnd, hpriv_bnd, hphys, hslots⟩; ipm exit
  rw [sret48_split6 sret]
  prog_materialize (sret + 24#64); intro m24 hm24
  prog_materialize (sret + 32#64); intro m32 hm32
  prog_materialize (sret + 40#64); intro pad8 hpad8
  cases pubBs with
  | nil =>
    rw [show kemKeyPairDecode [] privBs = none by simp [kemKeyPairDecode]]
    dsimp only [kemKeyPairHeapAfter]
    rw [show (([] : List (BitVec 8)).head? == some 8#8 && ([] : List (BitVec 8)).length == 1569) = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, ResultNeg2AnyErrOwn]
    prog_inline; intro ab _hab; prog_steps; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    sep_rw [pack_err_spe_v5 m.Block sret 7 9223372036854775815#64 m24 m32 pad8 hsret48 hm24 hm32 hpad8 (by decide) (by decide)]
    sep_cancel
  | cons b0 ek =>
    have hx1_ne0 : BitVec.ofNat 64 (b0 :: ek).length ≠ 0#64 := by
      intro heq; have ht := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; simp at ht
    have hpub_cons : ptsTo x0 dqPub (b0 :: ek) = (ptsToU8 x0 dqPub b0 ∗ ptsTo (x0 + 1#64) dqPub ek) := by
      change ptsTo x0 dqPub ([b0] ++ ek) = _; rw [ptsTo_append (by simp at hpub_bnd ⊢; omega)]; rfl
    sep_rw [Entails.of_eq hpub_cons]
    by_cases hb0 : b0 = 8#8
    · subst hb0
      by_cases hek : ek.length = 1568
      · dsimp only [kemKeyPairHeapAfter]
        rw [show ((8#8 :: ek).head? == some 8#8 && (8#8 :: ek).length == 1569) = true by simp [hek]]; simp only [↓reduceIte]
        prog_inline; intro ab _hab
        prog_steps; prog_branch_false by simp only [beq_eq_false_iff_ne]; exact hx1_ne0
        prog_steps; prog_branch_false by simp [hek]
        prog_steps
        prog_ext_call! (Or.inr (Or.inr (Or.inr (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ 0 1 shimSpec)))) => _
        prog_steps
        prog_ext_call! (Or.inr (Or.inr (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ 1 2 allocFam (physAvail, slotsAvail)))) => ekPtr
        · dsimp only; exact ⟨by decide, by decide, by decide, by decide,
            by change mallocPhysCost 1568 ≤ physAvail; omega, by change mallocSlotsCost 1568 ≤ slotsAvail; omega⟩
        dsimp only [v4AllocPost]
        ipm enter as [[pure hek_info, hEkUninit, hEkBlk, hHeap1], hRest]
        rcases hek_info with ⟨hek_ne, hek_al, hek_va, hek_bnd⟩
        have hek_bnd' : ekPtr.toNat + 1568 ≤ 2 ^ 64 := by simpa using hek_bnd
        ipm exit
        prog_steps; prog_branch_false by simp only [beq_eq_false_iff_ne]; exact hek_ne
        prog_steps
        have hpub1_bnd : (x0 + 1#64).toNat + 1568 ≤ 2 ^ 64 := by simp [hek] at hpub_bnd; bv_omega
        prog_ext_call! (Or.inr (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ 2 3 mcFam (dqPub, ek))) => mc1Ret
        dsimp only [v4MemcpyPost]; ipm enter as [[hEkMem, hPubTail, pure hmc1Ret], hRest]; ipm exit
        rw [show (1568#64 : BitVec 64).toNat = 1568 from rfl]
        have hdem : ptsTo ekPtr .full ek ⊢ |==> ptsToUninit ekPtr 1568 := by rw [← hek]; exact AtomSep.IPM.ptsTo_to_uninit ekPtr ek
        cases privBs with
        | nil =>
          rw [show kemKeyPairDecode (8#8 :: ek) [] = none by simp [kemKeyPairDecode],
              show (([] : List (BitVec 8)).head? == some 8#8 && ([] : List (BitVec 8)).length == 3169) = false from rfl]
          simp only [Bool.false_eq_true, ↓reduceIte, ResultNeg2AnyErrOwn]
          prog_steps
          refine ProofLib.Arm64.V5.arm64WpProgTerm_tailCall_ext_bupd
            (F := SignalProtocolErrorAnyOwn m.Block sret .full ∗ ptsTo x0 dqPub (8#8 :: ek) ∗ ptsTo x2 dqPriv [])
            rfl (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ 3 4 freeFam ekPtr) ?_ ?_
          · dsimp only [freeFam, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, ProofLib.V4.envGetList,
              ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64, v4FreeBlockPre]
            sep_rw [Entails.of_eq hpub_cons.symm]
            sep_rw [pack_err_spe_v5 m.Block sret 7 9223372036854775815#64 m24 m32 pad8 hsret48 hm24 hm32 hpad8 (by decide) (by decide)]
            refine bupd_of_demote (R := SignalProtocolErrorAnyOwn m.Block sret .full ∗ ptsTo x0 dqPub (8#8 :: ek) ∗
              ptsTo x2 dqPriv [] ∗ m.Block ekPtr 1568 ∗ m.Heap (physAvail - mallocPhysCost 1568) (slotsAvail - mallocSlotsCost 1568))
              (by sep_cancel) hdem (by rw [AtomSep.sepConj_assoc]; refine pure_sepConj_intro_left ⟨rfl, hek_ne⟩ ?_; sep_cancel)
          · intro rets; dsimp only [freeFam, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, ProofLib.V4.envGetList,
              ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
            cases rets with
            | nil => dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, v4FreeBlockPost]; sep_cancel
            | cons _ _ => dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; ipm enter as [pure hf, _]; exact False.elim hf
        | cons c0 dk =>
          have hx3_ne0 : BitVec.ofNat 64 (c0 :: dk).length ≠ 0#64 := by
            intro heq; have ht := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; simp at ht
          have hpriv_cons : ptsTo x2 dqPriv (c0 :: dk) = (ptsToU8 x2 dqPriv c0 ∗ ptsTo (x2 + 1#64) dqPriv dk) := by
            change ptsTo x2 dqPriv ([c0] ++ dk) = _; rw [ptsTo_append (by simp at hpriv_bnd ⊢; omega)]; rfl
          sep_rw [Entails.of_eq hpriv_cons]
          by_cases hc0 : c0 = 8#8
          · subst hc0
            by_cases hdk : dk.length = 3168
            · rw [show kemKeyPairDecode (8#8 :: ek) (8#8 :: dk) = some (ek, dk) by simp [kemKeyPairDecode, hek, hdk],
                  show ((8#8 :: dk).head? == some 8#8 && (8#8 :: dk).length == 3169) = true by simp [hdk]]
              simp only [↓reduceIte, ResultNeg2AnyErrOwn, KemKeyPairOwn]
              prog_steps; prog_branch_false by simp only [beq_eq_false_iff_ne]; exact hx3_ne0
              prog_steps; prog_branch_false by simp [hdk]
              prog_steps
              prog_ext_call! (Or.inr (Or.inr (Or.inr (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ 0 1 shimSpec)))) => _
              prog_steps
              prog_ext_call (Or.inr (Or.inr (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ 1 2 allocFam
                (physAvail - mallocPhysCost 1568, slotsAvail - mallocSlotsCost 1568)))) with
                (ptsToU8 x2 dqPriv 8#8 ∗ ptsTo (x2 + 1#64) dqPriv dk ∗ ptsTo ekPtr .full ek ∗
                 ptsTo (x0 + 1#64) dqPub ek ∗ m.Block ekPtr 1568 ∗ ptsToU8 x0 dqPub 8#8 ∗
                 ptsTo (sret + 40#64) .full pad8 ∗ ptsTo (sret + 32#64) .full m32 ∗ ptsTo (sret + 24#64) .full m24 ∗
                 ptsToUninit sret 8 ∗ ptsToUninit (sret + 8#64) 8 ∗ ptsToUninit (sret + 16#64) 8)
              · dsimp only [allocFam, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, ProofLib.V4.envGetList,
                  ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64, v4AllocPre]
                rw [AtomSep.sepConj_assoc]
                refine pure_sepConj_intro_left ⟨by decide, by decide, by decide, by decide,
                  by change mallocPhysCost 3168 ≤ _; omega, by change mallocSlotsCost 3168 ≤ _; omega⟩ ?_; sep_cancel
              intro rets
              dsimp only [allocFam, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, ProofLib.V4.envGetList,
                ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
              rcases rets with _ | ⟨r0, _ | _⟩
              · dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; ipm enter as [pure hf, _]; exact False.elim hf
              · cases r0 with
                | int w dkPtr =>
                  cases w with
                  | w64 =>
                    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, v4AllocPost]
                    ipm enter as [[pure hdk_info, hDkUninit, hDkBlk, hHeap2], hRest]
                    rcases hdk_info with ⟨hdk_ne, hdk_al, hdk_va, hdk_bnd⟩
                    have hdk_bnd' : dkPtr.toNat + 3168 ≤ 2 ^ 64 := by simpa using hdk_bnd
                    ipm exit
                    prog_steps; prog_branch_false by simp only [beq_eq_false_iff_ne]; exact hdk_ne
                    prog_steps
                    have hpriv1_bnd : (x2 + 1#64).toNat + 3168 ≤ 2 ^ 64 := by simp [hdk] at hpriv_bnd; bv_omega
                    prog_ext_call! (Or.inr (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ 2 3 mcFam (dqPriv, dk))) => mc2Ret
                    dsimp only [v4MemcpyPost]; ipm enter as [[hDkMem, hPrivTail, pure hmc2Ret], hRest]; ipm exit
                    rw [show (3168#64 : BitVec 64).toNat = 3168 from rfl]
                    prog_steps; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
                    sep_rw [Entails.of_eq hpub_cons.symm]; sep_rw [Entails.of_eq hpriv_cons.symm]
                    sep_rw [Entails.of_eq (show ptsTo sret .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 (-2#64))) = ptsToU64 sret .full resultOkNeg2Word from rfl)]
                    rw [show sret + 16#64 = (sret + 8#64) + 8#64 by bv_omega, show sret + 32#64 = (sret + 24#64) + 8#64 by bv_omega]
                    sep_rw [box_slice_v5 m.Block (sret + 8#64) ekPtr ek 1568 hek (by decide) (by decide) (by bv_omega) hek_ne hek_bnd']
                    sep_rw [box_slice_v5 m.Block (sret + 24#64) dkPtr dk 3168 hdk (by decide) (by decide) (by bv_omega) hdk_ne hdk_bnd']
                    rw [show sret + 8#64 + 16#64 = sret + 24#64 by bv_omega]
                    sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad8); sep_cancel
                    all_goals (first | assumption | omega | bv_omega)
                  | _ => dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; ipm enter as [pure hf, _]; exact False.elim hf
                | _ => dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; ipm enter as [pure hf, _]; exact False.elim hf
              · cases r0 with
                | int w _ => cases w <;> (dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; ipm enter as [pure hf, _]; exact False.elim hf)
                | _ => dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; ipm enter as [pure hf, _]; exact False.elim hf
            · rw [show kemKeyPairDecode (8#8 :: ek) (8#8 :: dk) = none by simp [kemKeyPairDecode, hdk],
                  show ((8#8 :: dk).head? == some 8#8 && (8#8 :: dk).length == 3169) = false by simp [hdk]]
              simp only [Bool.false_eq_true, ↓reduceIte, ResultNeg2AnyErrOwn]
              prog_steps; prog_branch_false by simp only [beq_eq_false_iff_ne]; exact hx3_ne0
              prog_steps; prog_branch_true by simp only [bne_iff_ne]; intro heq; have ht := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; simp at ht; omega
              prog_steps
              refine ProofLib.Arm64.V5.arm64WpProgTerm_tailCall_ext_bupd
                (F := SignalProtocolErrorAnyOwn m.Block sret .full ∗ ptsTo x0 dqPub (8#8 :: ek) ∗ ptsTo x2 dqPriv (8#8 :: dk))
                rfl (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ 3 4 freeFam ekPtr) ?_ ?_
              · dsimp only [freeFam, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, ProofLib.V4.envGetList,
                  ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64, v4FreeBlockPre]
                sep_rw [Entails.of_eq hpub_cons.symm]; sep_rw [Entails.of_eq hpriv_cons.symm]
                sep_rw [pack_err_spe_v5 m.Block sret 33 9223372036854775841#64 m24 m32 pad8 hsret48 hm24 hm32 hpad8 (by decide) (by decide)]
                refine bupd_of_demote (R := SignalProtocolErrorAnyOwn m.Block sret .full ∗ ptsTo x0 dqPub (8#8 :: ek) ∗
                  ptsTo x2 dqPriv (8#8 :: dk) ∗ m.Block ekPtr 1568 ∗ m.Heap (physAvail - mallocPhysCost 1568) (slotsAvail - mallocSlotsCost 1568))
                  (by sep_cancel) hdem (by rw [AtomSep.sepConj_assoc]; refine pure_sepConj_intro_left ⟨rfl, hek_ne⟩ ?_; sep_cancel)
              · intro rets; dsimp only [freeFam, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, ProofLib.V4.envGetList,
                  ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
                cases rets with
                | nil => dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, v4FreeBlockPost]; sep_cancel
                | cons _ _ => dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; ipm enter as [pure hf, _]; exact False.elim hf
          · rw [show kemKeyPairDecode (8#8 :: ek) (c0 :: dk) = none by simp [kemKeyPairDecode, hc0],
                show ((c0 :: dk).head? == some 8#8 && (c0 :: dk).length == 3169) = false by simp [hc0]]
            simp only [Bool.false_eq_true, ↓reduceIte, ResultNeg2AnyErrOwn]
            prog_steps; prog_branch_false by simp only [beq_eq_false_iff_ne]; exact hx3_ne0
            prog_steps; prog_branch_true by simp only [bne_iff_ne]; intro heq; apply hc0; have htr := congrArg (BitVec.truncate 8) heq; simpa using htr
            prog_steps
            refine ProofLib.Arm64.V5.arm64WpProgTerm_tailCall_ext_bupd
              (F := SignalProtocolErrorAnyOwn m.Block sret .full ∗ ptsTo x0 dqPub (8#8 :: ek) ∗ ptsTo x2 dqPriv (c0 :: dk))
              rfl (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ 3 4 freeFam ekPtr) ?_ ?_
            · dsimp only [freeFam, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, ProofLib.V4.envGetList,
                ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64, v4FreeBlockPre]
              sep_rw [Entails.of_eq hpub_cons.symm]; sep_rw [Entails.of_eq hpriv_cons.symm]
              sep_rw [pack_err_spe_v5 m.Block sret 31 9223372036854775839#64 m24 m32 pad8 hsret48 hm24 hm32 hpad8 (by decide) (by decide)]
              refine bupd_of_demote (R := SignalProtocolErrorAnyOwn m.Block sret .full ∗ ptsTo x0 dqPub (8#8 :: ek) ∗
                ptsTo x2 dqPriv (c0 :: dk) ∗ m.Block ekPtr 1568 ∗ m.Heap (physAvail - mallocPhysCost 1568) (slotsAvail - mallocSlotsCost 1568))
                (by sep_cancel) hdem (by rw [AtomSep.sepConj_assoc]; refine pure_sepConj_intro_left ⟨rfl, hek_ne⟩ ?_; sep_cancel)
            · intro rets; dsimp only [freeFam, ProofLib.Arm64.V4.Bridges.mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, ProofLib.V4.envGetList,
                ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
              cases rets with
              | nil => dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, v4FreeBlockPost]; sep_cancel
              | cons _ _ => dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; ipm enter as [pure hf, _]; exact False.elim hf
      · rw [show kemKeyPairDecode (8#8 :: ek) privBs = none by simp [kemKeyPairDecode, hek]]
        dsimp only [kemKeyPairHeapAfter]; rw [show ((8#8 :: ek).head? == some 8#8 && (8#8 :: ek).length == 1569) = false by simp [hek]]
        simp only [Bool.false_eq_true, ↓reduceIte, ResultNeg2AnyErrOwn]
        prog_inline; intro ab _hab
        prog_steps; prog_branch_false by simp only [beq_eq_false_iff_ne]; exact hx1_ne0
        prog_steps; prog_branch_true by simp only [bne_iff_ne]; intro heq; have ht := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; simp at ht; omega
        prog_steps; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; sep_rw [Entails.of_eq hpub_cons.symm]
        sep_rw [pack_err_spe_v5 m.Block sret 33 9223372036854775841#64 m24 m32 pad8 hsret48 hm24 hm32 hpad8 (by decide) (by decide)]; sep_cancel
    · rw [show kemKeyPairDecode (b0 :: ek) privBs = none by simp [kemKeyPairDecode, hb0]]
      dsimp only [kemKeyPairHeapAfter]; rw [show ((b0 :: ek).head? == some 8#8 && (b0 :: ek).length == 1569) = false by simp [hb0]]
      simp only [Bool.false_eq_true, ↓reduceIte, ResultNeg2AnyErrOwn]
      prog_inline; intro ab _hab
      prog_steps; prog_branch_false by simp only [beq_eq_false_iff_ne]; exact hx1_ne0
      prog_steps; prog_branch_true by simp only [bne_iff_ne]; intro heq; apply hb0; have htr := congrArg (BitVec.truncate 8) heq; simpa using htr
      prog_steps; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; sep_rw [Entails.of_eq hpub_cons.symm]
      sep_rw [pack_err_spe_v5 m.Block sret 31 9223372036854775839#64 m24 m32 pad8 hsret48 hm24 hm32 hpad8 (by decide) (by decide)]; sep_cancel
theorem kem_key_pair_from_public_and_private_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr kemKeyPairFromPubPrivSym) ctx (kemKeyPairFromPubPrivSpec m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs physAvail slotsAvail) := by
  rw [show pl.symAddr kemKeyPairFromPubPrivSym = _ from hpl.sym_47]; exact kem_key_pair_from_public_and_private_atom_ok m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs
    physAvail slotsAvail hpl rt hcore hrt hm
theorem kem_key_pair_serde_from_public_and_private_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr rNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtB9_3kem7KeyPairNtB5_12KeyPairSerde23from_public_and_privateAtom.id) ctx (kemKeyPairFromPubPrivSpec m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtB9_3kem7KeyPairNtB5_12KeyPairSerde23from_public_and_privateAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded rNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtB9_3kem7KeyPairNtB5_12KeyPairSerde23from_public_and_privateAtom pl := Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  have hcallee := kem_key_pair_from_public_and_private_sym_ok m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs physAvail slotsAvail hpl rt hcore hrt hm
  let preFn := v4KemPre m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs physAvail slotsAvail
  let postFn := v4KemPost m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs physAvail slotsAvail
  let callees : List (ProofLib.Arm64.V5.Arm64ExtCallee onExit ctx GeneratedLean.VDec.ProtoV5Core15Decomp.protoCore15_ccTable) :=
    [ ProofLib.Arm64.V5.Arm64ExtCallee.ofAbiCallOkSret 0 1 4 (pl.symAddr kemKeyPairFromPubPrivSym) preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hcallee (hCc := by decide +kernel) ]
  refine ProofLib.Arm64.V5.abiCallOk_of_midFn_ext_sret_first (ccTable := GeneratedLean.VDec.ProtoV5Core15Decomp.protoCore15_ccTable)
    1 0 4 GeneratedLean.VDec.ProtoV5Core15Decomp.protoCore15_l2 callees (0 + (64 + m.mallocStackNeed + m.freeStackNeed)) preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      GeneratedLean.VDec.ProtoV5Core15Decomp.protoCore15_lowerSoundWith onExit pl ctx envCtx (64 + m.mallocStackNeed + m.freeStackNeed)
        (fun d => ProofLib.Arm64.V5.Arm64ExtCallee.stackOf 1 (0 + (64 + m.mallocStackNeed + m.freeStackNeed)) callees d.sym) hcode hven
        (fun d hd => by simp [GeneratedLean.VDec.ProtoV5Core15Decomp.protoCore15_hints] at hd; subst hd; dsimp only [callees, ProofLib.Arm64.V5.Arm64ExtCallee.stackOf, List.foldr, ProofLib.Arm64.V5.Arm64ExtCallee.ofAbiCallOkSret, kemKeyPairFromPubPrivSpec]; exact Nat.le_refl _)
        (fun d calleeCc sig spec hd hLk hSig hCall => by simp [GeneratedLean.VDec.ProtoV5Core15Decomp.protoCore15_hints] at hd; subst hd; exact ⟨rfl, by simpa [callees, ProofLib.Arm64.V5.Arm64ExtCallee.symAddrOf, ProofLib.Arm64.V5.Arm64ExtCallee.ofAbiCallOkSret, kemKeyPairFromPubPrivSym] using hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall⟩))
    (fun sret xs hlen => by
      rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> try (simp at hlen; done)
      prog_inline; intro ab _; prog_steps_block
      refine ProofLib.Arm64.V5.arm64WpProgTerm_tailCall_ext (F := ctx) rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self ..) ?_ ?_
      · change (ctx ∗ preFn sret [x0, x1, x2, x3]) ⊢ (preFn sret [x0, x1, x2, x3] ∗ ctx); sep_perm
      · intro rets; cases rets with
        | nil => change (postFn sret [x0, x1, x2, x3] ∗ ctx) ⊢ postFn sret [x0, x1, x2, x3]; sep_cancel
        | cons _ _ => change (⌜False⌝ ∗ ctx) ⊢ _; exact AtomSep.pure_sepConj_elim_left False.elim)
    (hEntryCc := by decide +kernel) (hSig := by rfl) (hStack := by simp [kemKeyPairFromPubPrivSpec])
    (hNodup := by dsimp only [callees, List.map, ProofLib.Arm64.V5.Arm64ExtCallee.ofAbiCallOkSret]; decide +kernel)
    (hSelfNotIn := by dsimp only [callees, List.map, ProofLib.Arm64.V5.Arm64ExtCallee.ofAbiCallOkSret]; decide +kernel)
theorem kem_key_pair_serde_from_public_and_private_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr kemKeyPairSerdeFromPubPrivSym) ctx (kemKeyPairFromPubPrivSpec m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs physAvail slotsAvail) := by
  rw [show pl.symAddr kemKeyPairSerdeFromPubPrivSym = _ from hpl.sym_59]; exact kem_key_pair_serde_from_public_and_private_atom_ok m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs physAvail slotsAvail hpl rt hcore hrt hm
@[expose] def kemCiphertextSerializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (dq : Dfrac) (ct : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec := { stackNeed := (48 + m.mallocStackNeed), pre := (fun rb => ⌜rb.x0 = selfPtr ∧ ct.length = 1568 ∧ mallocPhysCost 1569 ≤ physAvail ∧ mallocSlotsCost 1569 ≤ slotsAvail⌝ ∗ RustBoxSliceOwn m.Block selfPtr dq ct ∗ m.Heap physAvail slotsAvail), post := (fun _ rb' => RustBoxSliceOwn m.Block selfPtr dq ct ∗ BoxSliceRegsOwn m.Block rb'.x0 rb'.x1 (8#8 :: ct) ∗ m.Heap (physAvail - mallocPhysCost 1569) (slotsAvail - mallocSlotsCost 1569)) }
#derive_abi_frames kemCiphertextSerializeSpec
theorem kem_ciphertext_serialize_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (dq : Dfrac) (ct : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr rNvMsj_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_10Ciphertext9serializeAtom.id) ctx (kemCiphertextSerializeSpec m selfPtr dq ct physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMsj_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_10Ciphertext9serializeAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded rNvMsj_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_10Ciphertext9serializeAtom pl := Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  let symAddr : ProofLib.V4.SymId → BitVec 64
    | 0 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" | 1 => pl.symAddr rustNoAllocShimSym | 2 => pl.symAddr rustAllocSym | 3 => pl.symAddr "memcpy"
    | 4 => pl.atomAddr LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_389AtomId | 5 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
    | 6 => pl.atomAddr rNvMsj_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_10Ciphertext9serializeAtom.id | _ => 0#64
  let stackOf : ProofLib.V4.SymId → Nat | 2 => m.mallocStackNeed | 6 => 48 + m.mallocStackNeed | _ => 0
  let ext := (((ProofLib.Arm64.V4.Arm64EnvCtx.empty symAddr GeneratedLean.VDec.ProtoV5Core13Decomp.protoCore13_ccTable).withCall 1 2 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 0 0 v4ShimPre v4ShimPost)).withCall 2 3 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 3 2 1 (v4AllocPre m physAvail slotsAvail) (v4AllocPost m physAvail slotsAvail))).withCall 3 4 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 4 3 1 (v4MemcpyPre dq ct) (v4MemcpyPost dq ct))
  have hExtSound : ProofLib.Arm64.V5.Arm64ExtSound onExit ctx ext stackOf .sysv :=
    ProofLib.Arm64.V5.arm64ExtSound_withCall (ProofLib.Arm64.V5.arm64ExtSound_withCall (ProofLib.Arm64.V5.arm64ExtSound_withCall (ProofLib.Arm64.V5.arm64ExtSound_empty symAddr GeneratedLean.VDec.ProtoV5Core13Decomp.protoCore13_ccTable stackOf) rfl rfl (fnSpecAt_shim 2 rt hrt)) rfl rfl (fnSpecAt_alloc 3 m physAvail slotsAvail rt hrt hm)) rfl rfl (fnSpecAt_memcpy 4 dq ct rt hrt)
  let P := ProofLib.Core.V5.MidProg.add ProofLib.Core.V5.MidProg.empty 6 { fn := GeneratedLean.VDec.ProtoV5Core13Decomp.protoCore13_l2, cc := 0, abPred := ProofLib.Arm64.V4.FrameChunksAbLayout GeneratedLean.VDec.ProtoV5Core13Decomp.protoCore13_hints.frameSize GeneratedLean.VDec.ProtoV5Core13Decomp.protoCore13_hints.chunks }
  have hLinked : ProofLib.Arm64.V5.Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    ProofLib.Arm64.V5.arm64ProgLinked_add (ProofLib.Arm64.V5.arm64ProgLinked_empty hExtSound) rfl fun envCtx hSym _ _ hEnvCalls =>
      GeneratedLean.VDec.ProtoV5Core13Decomp.protoCore13_lowerSoundWith onExit pl ctx envCtx m.mallocStackNeed (fun d => stackOf d.sym) hcode hven
        (fun d hd => by simp [GeneratedLean.VDec.ProtoV5Core13Decomp.protoCore13_hints] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp [stackOf])
        (ProofLib.Arm64.V5.Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by simp [GeneratedLean.VDec.ProtoV5Core13Decomp.protoCore13_hints] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, by simp [ext, symAddr, ProofLib.Arm64.V4.Arm64EnvCtx.empty, rustNoAllocShimSym, rustAllocSym]⟩)
        (fun d hd => by simp [GeneratedLean.VDec.ProtoV5Core13Decomp.protoCore13_hints] at hd; subst hd; rw [hSym]; simp [ext, symAddr, ProofLib.Arm64.V4.Arm64EnvCtx.empty])
  let preFn : List (BitVec 64) → SepProp
    | [x0] => ⌜x0 = selfPtr ∧ ct.length = 1568 ∧ mallocPhysCost 1569 ≤ physAvail ∧ mallocSlotsCost 1569 ≤ slotsAvail⌝ ∗ RustBoxSliceOwn m.Block selfPtr dq ct ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp
    | _, [r0, r1] => RustBoxSliceOwn m.Block selfPtr dq ct ∗ BoxSliceRegsOwn m.Block r0 r1 (8#8 :: ct) ∗ m.Heap (physAvail - mallocPhysCost 1569) (slotsAvail - mallocSlotsCost 1569)
    | _, _ => ⌜False⌝
  refine ProofLib.Arm64.V5.abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 6) (ccId := 0) (nArgs := 1) (nRets := 2) hLinked rfl (Nat.le_refl _) preFn postFn (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | _⟩ <;> try (simp at hlen; done)
  dsimp only [preFn, RustBoxSliceOwn]
  ipm enter as [hCtx, pure h1, ⟨inBufPtr, pure h2, hPtr, hLen, hBuf⟩, hHeap]
  rcases h1 with ⟨rfl, hct_len, hphys, hslots⟩; rcases h2 with ⟨hself16, _, hbuf_ne, hbuf_bnd⟩
  simp only [hct_len, show ¬(1568 = 0) by decide, ↓reduceIte] at hbuf_bnd ⊢; ipm exit
  prog_inline; intro ab _; prog_steps; prog_ext_call! => _; prog_steps; prog_ext_call! => outPtr
  ipm enter as [[pure h3, hOutUninit, hOutBlk, hHeap'], hRest]; rcases h3 with ⟨hout_ne, _, _, hout_bnd⟩; have hout_bnd' : outPtr.toNat + 1569 ≤ 2 ^ 64 := hout_bnd; ipm exit
  prog_steps; prog_branch
  rw [show (1569#64 : BitVec 64).toNat = 1569 from rfl, ptsToUninit_add (addr := outPtr) (m := 1) (n := 1568) (by decide)]
  prog_steps
  have hmc_dst : (outPtr + 1#64).toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 := by rw [BitVec.toNat_add]; change (outPtr.toNat + 1) % 2 ^ 64 + 1568 ≤ 2 ^ 64; omega
  rw [show ptsToUninit (outPtr + 1#64) 1568 = ptsToUninit (outPtr + 1#64) (1568#64 : BitVec 64).toNat from rfl]
  prog_ext_call! => mcRet; ipm enter as [[hOutTail, hInBuf, pure _], hRest]; ipm exit
  prog_steps
  dsimp only [postFn, RustBoxSliceOwn, BoxSliceRegsOwn, ProofLib.Core.V5.midAllocaRes, ProofLib.Arm64.V4.Bridges.matchGprList]
  simp only [List.length_cons, hct_len, show ¬(1568 = 0) by decide, show ¬(1568 + 1 = 0) by decide, ↓reduceIte]
  have hjoin1569 : (ptsTo outPtr .full [8#8] ∗ ptsTo (outPtr + 1#64) .full ct) = ptsTo outPtr .full (8#8 :: ct) := by
    change _ = ptsTo outPtr .full ([8#8] ++ ct); rw [ptsTo_append (by simp [hct_len] at hout_bnd' ⊢)]; simp only [List.length_singleton]
  rw [show ProofLib.V4.Val.encodeLE .w8 (.int .w8 8#8) = [8#8] from rfl]
  sep_rw [Entails.of_eq hjoin1569]; refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ inBufPtr)); sep_cancel
  all_goals (try repeat' apply And.intro)
  all_goals (first | assumption | rfl | omega | decide)
theorem kem_ciphertext_serialize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (dq : Dfrac) (ct : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr kemCiphertextSerializeSym) ctx (kemCiphertextSerializeSpec m selfPtr dq ct physAvail slotsAvail) := by rw [show pl.symAddr kemCiphertextSerializeSym = _ from hpl.sym_48]; exact kem_ciphertext_serialize_atom_ok m selfPtr dq ct physAvail slotsAvail hpl rt hcore hrt hm
end LibsignalBinary.Proofs.Protocol.CoreKeysAddr
