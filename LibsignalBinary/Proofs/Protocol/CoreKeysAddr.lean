/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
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
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches CalleeSavedPreserved StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit CodeAtomLoaded sepExists sepExists_intro sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left sepConj_comm sepConj_assoc ptsTo_append ptsToUninit_add ptsTo_uninit_of_full )
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 )
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (rustAllocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30 )
open CryptoGames.LibsignalSession (PublicKey IdentityKey SignalProtocolError)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse pniPrefix pniPrefix_word hyphenatedLength tryParseHyphenated serviceIdParse kindByte )
open CryptoVerification.RecordCodecs (decodeIdentityKey)
open LibsignalBinary.Generated.Protocol (rNvMs7_NtCsam87zzszM7h_14libsignal_core7addressNtB5_9ServiceId28parse_from_service_id_stringAtom rNvXs_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB4_11IdentityKeyINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey6decodeAtom rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_accountAtom rNvXs4_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_6PublicNtB5_7KeyKind10key_lengthAtom rNvMsi_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_7KeyPair23from_public_and_privateAtom rNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtB9_3kem7KeyPairNtB5_12KeyPairSerde23from_public_and_privateAtom rNvMsj_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_10Ciphertext9serializeAtom )
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx maxLogLevelFilterSym subtleBlackBoxDalekSym uuidTryParseSym )
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord resultOkNeg2Word RustBoxSliceOwn RustVecU8Own PublicKeyAt IdentityKeyAt KemKeyPairOwn ServiceIdAt ProtocolAddressOwn SpeRuntimeVal SpeMatchesModel SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn SignalProtocolErrorOwn ResultNeg2AnyErrOwn ResultNeg2Own )
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx ProtocolExtWire UuidTryParseOutOwn uuidTryParseCallSpec_frameX16 uuidTryParseCallSpec_frameX30 )
open LibsignalBinary.Proofs.Protocol.CoreCurve (subtleBlackBoxU8Spec BoxSliceRegsOwn CurvePubKeyResultOwn publicKeyEqSym publicKeyTryFromSym publicKeyEqSpec_frameX16 publicKeyEqSpec_frameX30 public_key_eq_sym_ok publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30 public_key_try_from_sym_ok )
@[expose] def serviceIdParseSym : String := "_RNvMs7_NtCsam87zzszM7h_14libsignal_core7addressNtB5_9ServiceId28parse_from_service_id_string"
@[expose] def identityKeyTryFromSym : String := "_RNvXs_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB4_11IdentityKeyINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from"
@[expose] def identityKeyDecodeSym : String := "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey6decode"
@[expose] def identityKeyIsSameAccountSym : String := "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_account"
@[expose] def kemPublicKeyLengthSym : String := "_RNvXs4_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_6PublicNtB5_7KeyKind10key_length"
@[expose] def kemKeyPairFromPubPrivSym : String := "_RNvMsi_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_7KeyPair23from_public_and_private"
@[expose] def kemKeyPairSerdeFromPubPrivSym : String := "_RNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtB9_3kem7KeyPairNtB5_12KeyPairSerde23from_public_and_private"
@[expose] def kemCiphertextSerializeSym : String := "_RNvMsj_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_10Ciphertext9serialize"
private theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp} (hperm : P ⊢ ptsToUninit addr len ∗ R) (hk : ∀ pad : List (BitVec 8), pad.length = len → Reaches onExit pc (ptsTo addr .full pad ∗ R) post) : Reaches onExit pc P post := Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)
private theorem reaches_demote_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {bs : List (BitVec 8)} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp} (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = len) (hk : Reaches onExit pc (ptsToUninit addr len ∗ R) post) : Reaches onExit pc P post := by
  subst hlen
  exact Reaches.mono_pre hperm (Reaches.bupd_left (Entails.trans (Carbon.sepConj_mono (ptsTo_uninit_of_full addr bs) Entails.rfl) (Carbon.bupd_frame_r _ R)) hk)
private theorem reaches_merge_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} (addr1 addr2 : BitVec 64) (m n : Nat) {post : BitVec 64 → SepProp} (haddr : addr2 = addr1 + BitVec.ofNat 64 m) (hmn : m + n ≤ 2 ^ 64) (hperm : P ⊢ ptsToUninit addr1 m ∗ ptsToUninit addr2 n ∗ R) (hk : Reaches onExit pc (ptsToUninit addr1 (m + n) ∗ R) post) : Reaches onExit pc P post := by
  subst haddr; exact Reaches.mono_pre (Entails.trans hperm (by
    rw [← sepConj_assoc, ← ptsToUninit_add (addr := addr1) (m := m) (n := n) hmn]; exact Entails.rfl)) hk
attribute [local simp] rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30 freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30 memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 uuidTryParseCallSpec_frameX16 uuidTryParseCallSpec_frameX30 publicKeyEqSpec_frameX16 publicKeyEqSpec_frameX30 publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30
private abbrev wit_of_ne {x : BitVec 64} (_ : x ≠ 0#64) : BitVec 64 := x
private theorem trunc8_zero : BitVec.truncate 8 0#64 = 0#8 := rfl
private theorem zext64_trunc8 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by revert b; decide
private theorem trunc32_zext64 (w : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by bv_omega
private theorem trunc16_zext64 (w : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 64 w) = w := by bv_omega
private theorem le16_w16 (b0 b1 : BitVec 8) (rest : List (BitVec 8)) : Arm64.leBytes16 (Arm64.word16OfBytesLE (b0 :: b1 :: rest) 0) = [b0, b1] := Carbon.Pure.leBytes16_word16OfBytesLE (xs := b0 :: b1 :: rest) (off := 0) (by simp)
private theorem le32_w32 (b0 b1 b2 b3 : BitVec 8) (rest : List (BitVec 8)) : Arm64.leBytes32 (Arm64.word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest) 0) = [b0, b1, b2, b3] := Carbon.Pure.leBytes32_word32OfBytesLE (xs := b0 :: b1 :: b2 :: b3 :: rest) (off := 0) (by simp)
private theorem le64_w64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) : Arm64.leBytes64 (Arm64.word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0) = [b0, b1, b2, b3, b4, b5, b6, b7] := Carbon.Pure.leBytes64_word64OfBytesLE (xs := b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) (off := 0) (by simp)
private theorem le128_w128 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) (rest : List (BitVec 8)) : Arm64.leBytes128 (Arm64.word128OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest) 0) = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] := Carbon.Pure.leBytes128_word128OfBytesLE (xs := b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest) (off := 0) (by simp)
private theorem w64_off8 (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 8) (rest : List (BitVec 8)) : Arm64.word64OfBytesLE (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest) 8 = Arm64.word64OfBytesLE rest 0 := rfl
private theorem w64_pair_0 (a b : BitVec 64) : Arm64.word64OfBytesLE (Carbon.Pure.readSlice (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 16) 0 = a := Carbon.Pure.word64OfBytesLE_leBytes64 a
private theorem w64_pair_8 (a b : BitVec 64) : Arm64.word64OfBytesLE (Carbon.Pure.readSlice (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 16) 8 = b := Carbon.Pure.word64OfBytesLE_leBytes64 b
private theorem w64_app_0 (a b : BitVec 64) : Arm64.word64OfBytesLE (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 0 = a := Carbon.Pure.word64OfBytesLE_leBytes64 a
private theorem w64_app_8 (a b : BitVec 64) : Arm64.word64OfBytesLE (Arm64.leBytes64 a ++ Arm64.leBytes64 b) 8 = b := Carbon.Pure.word64OfBytesLE_leBytes64 b
private theorem getD_singleton (b d : BitVec 8) : [b].getD 0 d = b := rfl
private theorem len_leBytes64 (w : BitVec 64) : (Arm64.leBytes64 w).length = 8 := rfl
private theorem mask_recombine64 (x : BitVec 64) : ((x &&& 0xffffffffffffff00#64) ||| (x &&& 0xff#64)) = x := by
  ext i hi
  have hfin : ∀ (k : Fin 64) (b : Bool), ((b && (0xffffffffffffff00#64 : BitVec 64).getLsbD k.1) || (b && (0xff#64 : BitVec 64).getLsbD k.1)) = b := by decide
  simpa [hi] using hfin ⟨i, hi⟩ (x.getLsbD i)
private theorem zext64_mask_ff (t : BitVec 8) : (0#64 ||| (BitVec.zeroExtend 64 t &&& 255#64)) = BitVec.zeroExtend 64 t := by revert t; decide
private theorem zext64_and_ff (t : BitVec 8) : (BitVec.zeroExtend 64 t &&& 255#64) = BitVec.zeroExtend 64 t := by revert t; decide
local macro "norm_slice" : tactic => `(tactic|
  (try conv in (ptsTo _ .full (Carbon.Pure.writeSlice _ _ _)) =>
    arg 3
    (conv =>
      arg 3
      dsimp only [Carbon.Pure.readSlice, List.drop, List.take]; (try simp only [trunc8_zero, trunc32_zext64, trunc16_zext64, getD_singleton, zext64_trunc8, w64_off8, le16_w16, le32_w32, le64_w64, le128_w128, List.cons_append, List.nil_append]))
    dsimp only [Carbon.Pure.writeSlice, List.length_cons, List.length_nil, List.drop, List.take, List.cons_append, List.nil_append]))
@[expose] def ServiceIdOptOwn (sretPtr : BitVec 64) (dq : Dfrac) (opt : Option (Bool × List.Vector (BitVec 8) 16)) : SepProp :=
  match opt with
  | some sid => ServiceIdAt sretPtr dq sid
  | none => ∃ₛ tail16 : List (BitVec 8), ⌜sretPtr.toNat + 17 ≤ 2 ^ 64 ∧ tail16.length = 16⌝ ∗ ptsTo sretPtr dq (2#8 :: tail16)
@[expose] def serviceIdParseSpec (sretPtr strPtr : BitVec 64) (dqStr : Dfrac) (str : List (BitVec 8)) : AbiSpec := { stackNeed := (1104), pre := (fun rb => ⌜rb.x8 = sretPtr ∧ rb.x0 = strPtr ∧ rb.x1 = BitVec.ofNat 64 str.length ∧ str.length < 2 ^ 63 ∧ sretPtr.toNat + 17 ≤ 2 ^ 64 ∧ strPtr.toNat + str.length ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 17 ∗ ptsTo strPtr dqStr str), post := (fun _ _ => ServiceIdOptOwn sretPtr .full (serviceIdParse uuidTryParse str) ∗ ptsTo strPtr dqStr str) }
theorem serviceIdParseSpec_frameX16 (sretPtr strPtr : BitVec 64) (dq : Dfrac) (str : List (BitVec 8)) : (serviceIdParseSpec sretPtr strPtr dq str).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem serviceIdParseSpec_frameX30 (sretPtr strPtr : BitVec 64) (dq : Dfrac) (str : List (BitVec 8)) : (serviceIdParseSpec sretPtr strPtr dq str).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private theorem serviceIdParse_lt4 {str : List (BitVec 8)} (h : str.length < 4) : serviceIdParse uuidTryParse str = none := by unfold serviceIdParse tryParseHyphenated hyphenatedLength; rw [pniPrefix_word]; rcases str with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> (simp at h ⊢; try omega)
private theorem word32_eq_pni_iff (b0 b1 b2 b3 : BitVec 8) : Arm64.word32OfBytesLE [b0, b1, b2, b3] 0 = 0x3a494e50#32 ↔ [b0, b1, b2, b3] = [0x50#8, 0x4e#8, 0x49#8, 0x3a#8] := by
  constructor
  · intro hw; have hle := congrArg Arm64.leBytes32 hw; rw [Carbon.Pure.leBytes32_word32OfBytesLE (by simp)] at hle; exact hle
  · intro hl; injection hl with h0 hl; injection hl with h1 hl; injection hl with h2 hl
    injection hl with h3 _; subst h0 h1 h2 h3; decide
private theorem leBytes128_readSlice16 {u : List (BitVec 8)} (hu : u.length = 16) : Arm64.leBytes128 (Arm64.word128OfBytesLE (Carbon.Pure.readSlice u 0 16) 0) = u := by
  have hrs : Carbon.Pure.readSlice u 0 16 = u := by simp [Carbon.Pure.readSlice, List.take_of_length_le (Nat.le_of_eq hu)]
  rw [hrs, Carbon.Pure.leBytes128_word128OfBytesLE (by simp [hu])]; simp [List.take_of_length_le (Nat.le_of_eq hu)]
private theorem cmn_neg1_ne {tag : BitVec 32} (hne : tag ≠ 0xffffffff#32) : tag + 1#32 ≠ 0#32 := by intro heq; apply hne; bv_omega
private theorem pack_sid_none {p : BitVec 64} {tail16 : List (BitVec 8)} (hp : p.toNat + 17 ≤ 2 ^ 64) (ht : tail16.length = 16) : ptsTo p .full (2#8 :: tail16) ⊢ ServiceIdOptOwn p .full none := by dsimp only [ServiceIdOptOwn]; refine Entails.trans ?_ (sepExists_intro _ tail16); sep_cancel
theorem service_id_parse_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (sretPtr strPtr : BitVec 64) (dqStr : Dfrac) (str : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (wire : ProtocolExtWire onExit pl ctx m) (hcore : ctx ⊢ ProtocolCoreCtx pl) : AbiCallOk onExit (pl.atomAddr rNvMs7_NtCsam87zzszM7h_14libsignal_core7addressNtB5_9ServiceId28parse_from_service_id_stringAtom.id) ctx (serviceIdParseSpec sretPtr strPtr dqStr str) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs7_NtCsam87zzszM7h_14libsignal_core7addressNtB5_9ServiceId28parse_from_service_id_stringAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel); have v3c := hpl.no_veneers rNvMs7_NtCsam87zzszM7h_14libsignal_core7addressNtB5_9ServiceId28parse_from_service_id_stringAtom.id 0x3c; have v84 := hpl.no_veneers rNvMs7_NtCsam87zzszM7h_14libsignal_core7addressNtB5_9ServiceId28parse_from_service_id_stringAtom.id 0x84; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [serviceIdParseSpec]; sym_open_inv as ⟨hx8, hx0, hx1, hlen63, hsret17, hstr_bnd⟩; subst hx8 hx0; sym_stack_alloc 80; stack_frame split (rb.sp - 80#64) [16, 20, 12, 16, 8, 8]; rw [ptsToUninit_add (addr := rb.x8) (m := 1) (n := 16) (by decide)]; have h2b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)) = 2#8 := rfl; have h1b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl; by_cases h4 : str.length < 4
  · rw [serviceIdParse_lt4 h4]; refine reaches_mat_uninit (rb.x8 + 1#64) 16 (by sep_cancel; exact Entails.rfl) fun tail16 htail16 => ?_; have hjoin2 : (ptsTo rb.x8 .full [2#8] ∗ ptsTo (rb.x8 + 1#64) .full tail16) = ptsTo rb.x8 .full (2#8 :: tail16) := (by change _ = ptsTo rb.x8 .full ([2#8] ++ tail16); rw [ptsTo_append (by simp [htail16] at hsret17 ⊢)]; simp only [List.length_singleton]); sym_steps; sym_branch hlo
    · sym_steps; rw [h2b]; sep_rw [Entails.of_eq hjoin2]; sep_rw [pack_sid_none hsret17 htail16]; stack_frame join (rb.sp - 80#64); sym_stack_free; sym_ret
    · exfalso; rw [hx1] at hlo; simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat] at hlo; omega
  · rcases str with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest4⟩⟩⟩⟩ <;> try (exfalso; simp at h4; done)
    have hstr4 : ptsTo rb.x0 dqStr (b0 :: b1 :: b2 :: b3 :: rest4) = (ptsTo rb.x0 dqStr [b0, b1, b2, b3] ∗ ptsTo (rb.x0 + 4#64) dqStr rest4) := (by change ptsTo rb.x0 dqStr ([b0, b1, b2, b3] ++ rest4) = _; rw [ptsTo_append (by simp at hstr_bnd ⊢; omega)]; rfl); sep_rw [Entails.of_eq hstr4]; sym_steps; sym_branch hlo
    · exfalso; rw [hx1] at hlo
      simp only [List.length_cons, decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat] at hlo hlen63; omega
    · sym_steps; sym_branch hpni
      · -- PNI prefix `[b0, b1, b2, b3] = "PNI:"`
        have hpni_eq : [b0, b1, b2, b3] = [0x50#8, 0x4e#8, 0x49#8, 0x3a#8] := by
          apply (word32_eq_pni_iff b0 b1 b2 b3).mp
          simp only [beq_iff_eq] at hpni
          ext i hi; simpa [hi] using congrArg (fun x => x.getLsbD i) hpni
        rcases hpni_eq with ⟨rfl, rfl, rfl, rfl⟩; rw [hstr4]; have hpfx : pniPrefix.isPrefixOf (0x50#8 :: 0x4e#8 :: 0x49#8 :: 0x3a#8 :: rest4) = true := (by rw [pniPrefix_word]; rfl)
        have hpfx_len : pniPrefix.length = 4 := by rw [pniPrefix_word]; rfl
        by_cases h36 : rest4.length = 36
        · have hparse_eq : serviceIdParse uuidTryParse (0x50#8 :: 0x4e#8 :: 0x49#8 :: 0x3a#8 :: rest4) = (uuidTryParse rest4).map (fun u => (true, u)) := by
            simp [serviceIdParse, hpfx, hpfx_len, tryParseHyphenated, hyphenatedLength, h36]
          rw [hparse_eq]; sym_steps; sym_branch hne40
          · exfalso; rw [hx1] at hne40; simp [h36] at hne40
          · sym_steps; have huuid := wire.uuid_try_parse_ok (rb.x0 + 4#64) (rb.sp - 80#64 + 16#64) dqStr rest4
            have hu_l1 : BitVec.zeroExtend 64 (BitVec.truncate 32 36#64) = BitVec.ofNat 64 rest4.length := by simp [h36]
            have hu_l2 : (rb.x0 + 4#64).toNat + rest4.length ≤ 2 ^ 64 := by simp at hstr_bnd; bv_omega
            have hu_l3 : (rb.sp - 80#64 + 16#64).toNat % 4 = 0 := by bv_omega
            have hu_l4 : (rb.sp - 80#64 + 16#64).toNat + 20 ≤ 2 ^ 64 := by bv_omega
            sym_call huuid; cases hu : uuidTryParse rest4 with
            | some u =>
              dsimp only [UuidTryParseOutOwn, Option.map, ServiceIdOptOwn, ServiceIdAt, kindByte]; sym_steps; rw [leBytes128_readSlice16 u.toList_length, h1b]; have hjoin1 : (ptsTo rb.x8 .full [1#8] ∗ ptsTo (rb.x8 + 1#64) .full u.toList) = ptsTo rb.x8 .full (1#8 :: u.toList) := (by change _ = ptsTo rb.x8 .full ([1#8] ++ u.toList); rw [ptsTo_append (by simp [u.toList_length] at hsret17 ⊢)]; simp only [List.length_singleton]); sep_rw [Entails.of_eq hjoin1]; (try dsimp only [ptsToU8, ptsToU32, ptsToU64]); refine reaches_demote_at (rb.sp - 80#64 + 16#64) 20 (by sep_cancel; exact Entails.rfl)
                (by simp [Arm64.leBytes32, u.toList_length]) ?_
              refine reaches_demote_at (rb.sp - 80#64) 16 (by sep_cancel; exact Entails.rfl) u.toList_length ?_; stack_frame join (rb.sp - 80#64); sym_stack_free; sym_ret
            | none =>
              dsimp only [UuidTryParseOutOwn, Option.map]; sym_open_inv as ⟨_tag, htag_ne⟩; refine reaches_mat_uninit (rb.x8 + 1#64) 16 (by sep_cancel; exact Entails.rfl) fun tail16 htail16 => ?_; sym_steps; sym_branch hcmn
              · exfalso
                simp only [beq_iff_eq] at hcmn; exact cmn_neg1_ne htag_ne (by bv_omega)
              · sym_steps; rw [h2b]; have hjoin2 : (ptsTo rb.x8 .full [2#8] ∗ ptsTo (rb.x8 + 1#64) .full tail16) = ptsTo rb.x8 .full (2#8 :: tail16) := (by change _ = ptsTo rb.x8 .full ([2#8] ++ tail16); rw [ptsTo_append (by simp [htail16] at hsret17 ⊢)]; simp only [List.length_singleton]); sep_rw [Entails.of_eq hjoin2]; refine reaches_demote_at (rb.sp - 80#64 + 16#64) 4 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_merge_uninit (rb.sp - 80#64 + 16#64) (rb.sp - 80#64 + 16#64 + 4#64) 4 16 rfl (by decide) (by sep_cancel; exact Entails.rfl) ?_
                sep_rw [pack_sid_none hsret17 htail16]; stack_frame join (rb.sp - 80#64); sym_stack_free; sym_ret
        · have hparse_none : serviceIdParse uuidTryParse (0x50#8 :: 0x4e#8 :: 0x49#8 :: 0x3a#8 :: rest4) = none := by
            simp [serviceIdParse, hpfx, hpfx_len, tryParseHyphenated, hyphenatedLength, h36]
          rw [hparse_none]; refine reaches_mat_uninit (rb.x8 + 1#64) 16 (by sep_cancel; exact Entails.rfl) fun tail16 htail16 => ?_; sym_steps; sym_branch hne40
          · sym_steps; rw [h2b]; have hjoin2 : (ptsTo rb.x8 .full [2#8] ∗ ptsTo (rb.x8 + 1#64) .full tail16) = ptsTo rb.x8 .full (2#8 :: tail16) := (by change _ = ptsTo rb.x8 .full ([2#8] ++ tail16); rw [ptsTo_append (by simp [htail16] at hsret17 ⊢)]; simp only [List.length_singleton]); sep_rw [Entails.of_eq hjoin2]; sep_rw [pack_sid_none hsret17 htail16]; stack_frame join (rb.sp - 80#64); sym_stack_free; sym_ret
          · exfalso; rw [hx1] at hne40; simp only [bne_eq_false_iff_eq] at hne40
            have ht := congrArg BitVec.toNat hne40; simp only [BitVec.toNat_ofNat, List.length_cons] at hlen63 ht; omega
      · -- ACI (not `"PNI:"`)
        have hpni_ne : [b0, b1, b2, b3] ≠ [0x50#8, 0x4e#8, 0x49#8, 0x3a#8] := (by intro heq; rcases heq with ⟨rfl, rfl, rfl, rfl⟩; revert hpni; decide)
        have hpfx_f : pniPrefix.isPrefixOf (b0 :: b1 :: b2 :: b3 :: rest4) = false := by
          rw [pniPrefix_word]; cases h : List.isPrefixOf [0x50#8, 0x4e#8, 0x49#8, 0x3a#8] (b0 :: b1 :: b2 :: b3 :: rest4)
          · rfl
          · exfalso; simp [List.isPrefixOf] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact hpni_ne rfl
        sep_rw [Entails.of_eq hstr4.symm]; set fullStr := b0 :: b1 :: b2 :: b3 :: rest4; by_cases h36 : fullStr.length = 36
        · have hparse_eq : serviceIdParse uuidTryParse fullStr = (uuidTryParse fullStr).map (fun u => (false, u)) := by
            simp [serviceIdParse, hpfx_f, tryParseHyphenated, hyphenatedLength, h36]
          rw [hparse_eq]; sym_steps; sym_branch hne36
          · exfalso; rw [hx1, h36] at hne36; simp at hne36
          · sym_steps; have huuid := wire.uuid_try_parse_ok rb.x0 (rb.sp - 80#64 + 16#64) dqStr fullStr
            have hu_l3 : (rb.sp - 80#64 + 16#64).toNat % 4 = 0 := by bv_omega
            have hu_l4 : (rb.sp - 80#64 + 16#64).toNat + 20 ≤ 2 ^ 64 := by bv_omega
            sym_call huuid; cases hu : uuidTryParse fullStr with
            | some u =>
              dsimp only [UuidTryParseOutOwn, Option.map, ServiceIdOptOwn, ServiceIdAt, kindByte]; sym_steps; rw [leBytes128_readSlice16 u.toList_length]; (try rw [trunc8_zero])
              have hjoin0 : (ptsTo rb.x8 .full [0#8] ∗ ptsTo (rb.x8 + 1#64) .full u.toList) = ptsTo rb.x8 .full (0#8 :: u.toList) := by
                change _ = ptsTo rb.x8 .full ([0#8] ++ u.toList); rw [ptsTo_append (by simp [u.toList_length] at hsret17 ⊢)]; simp only [List.length_singleton]
              sep_rw [Entails.of_eq hjoin0]; (try dsimp only [ptsToU8, ptsToU32, ptsToU64]); refine reaches_demote_at (rb.sp - 80#64 + 16#64) 20 (by sep_cancel; exact Entails.rfl)
                (by simp [Arm64.leBytes32, u.toList_length]) ?_
              refine reaches_demote_at (rb.sp - 80#64) 16 (by sep_cancel; exact Entails.rfl) u.toList_length ?_; stack_frame join (rb.sp - 80#64); sym_stack_free; sym_ret
            | none =>
              dsimp only [UuidTryParseOutOwn, Option.map]; sym_open_inv as ⟨_tag, htag_ne⟩; refine reaches_mat_uninit (rb.x8 + 1#64) 16 (by sep_cancel; exact Entails.rfl) fun tail16 htail16 => ?_; sym_steps; sym_branch hcmn
              · sym_steps; rw [h2b]; have hjoin2 : (ptsTo rb.x8 .full [2#8] ∗ ptsTo (rb.x8 + 1#64) .full tail16) = ptsTo rb.x8 .full (2#8 :: tail16) := (by change _ = ptsTo rb.x8 .full ([2#8] ++ tail16); rw [ptsTo_append (by simp [htail16] at hsret17 ⊢)]; simp only [List.length_singleton]); sep_rw [Entails.of_eq hjoin2]; refine reaches_demote_at (rb.sp - 80#64 + 16#64) 4 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_merge_uninit (rb.sp - 80#64 + 16#64) (rb.sp - 80#64 + 16#64 + 4#64) 4 16 rfl (by decide) (by sep_cancel; exact Entails.rfl) ?_
                sep_rw [pack_sid_none hsret17 htail16]; stack_frame join (rb.sp - 80#64); sym_stack_free; sym_ret
              · exfalso
                simp only [bne_eq_false_iff_eq] at hcmn; exact cmn_neg1_ne htag_ne (by bv_omega)
        · have hparse_none : serviceIdParse uuidTryParse fullStr = none := by
            simp [serviceIdParse, hpfx_f, tryParseHyphenated, hyphenatedLength, h36]
          rw [hparse_none]; refine reaches_mat_uninit (rb.x8 + 1#64) 16 (by sep_cancel; exact Entails.rfl) fun tail16 htail16 => ?_; sym_steps; sym_branch hne36
          · sym_steps; rw [h2b]; have hjoin2 : (ptsTo rb.x8 .full [2#8] ∗ ptsTo (rb.x8 + 1#64) .full tail16) = ptsTo rb.x8 .full (2#8 :: tail16) := (by change _ = ptsTo rb.x8 .full ([2#8] ++ tail16); rw [ptsTo_append (by simp [htail16] at hsret17 ⊢)]; simp only [List.length_singleton]); sep_rw [Entails.of_eq hjoin2]; sep_rw [pack_sid_none hsret17 htail16]; stack_frame join (rb.sp - 80#64); sym_stack_free; sym_ret
          · exfalso; rw [hx1] at hne36; simp only [bne_eq_false_iff_eq] at hne36
            have ht := congrArg BitVec.toNat hne36; simp only [BitVec.toNat_ofNat] at ht; omega
theorem service_id_parse_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (sretPtr strPtr : BitVec 64) (dqStr : Dfrac) (str : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (wire : ProtocolExtWire onExit pl ctx m) (hcore : ctx ⊢ ProtocolCoreCtx pl) : AbiCallOk onExit (pl.symAddr serviceIdParseSym) ctx (serviceIdParseSpec sretPtr strPtr dqStr str) := by rw [show pl.symAddr serviceIdParseSym = _ from hpl.sym_35]; exact service_id_parse_atom_ok sretPtr strPtr dqStr str hpl wire hcore
attribute [local simp] serviceIdParseSpec_frameX16 serviceIdParseSpec_frameX30
@[expose] def identityKeyDecodeSpec (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) : AbiSpec := { stackNeed := (96), pre := (fun rb => ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 63 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsToUninit sretPtr 48 ∗ ptsTo slicePtr dqSlice bs), post := (fun _ _ => ptsTo slicePtr dqSlice bs ∗ ResultNeg2Own block 32 IdentityKeyAt sretPtr .full (decodeIdentityKey bs)) }
theorem identityKeyDecodeSpec_frameX16 (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : (identityKeyDecodeSpec block sretPtr slicePtr dq bs).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem identityKeyDecodeSpec_frameX30 (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : (identityKeyDecodeSpec block sretPtr slicePtr dq bs).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private theorem pk_deserialize_cases (bs : List (BitVec 8)) : (∃ pk, PublicKey.deserialize bs = .ok pk) ∨ PublicKey.deserialize bs = .error .noKeyTypeIdentifier ∨ (∃ t, PublicKey.deserialize bs = .error (.badKeyType t)) ∨ (∃ n, PublicKey.deserialize bs = .error (.badKeyLength n)) := by
  unfold PublicKey.deserialize; cases bs with
  | nil => exact Or.inr (Or.inl rfl)
  | cons b0 rest =>
    by_cases hb0 : b0 = CryptoGames.LibsignalSession.djbType
    · subst hb0; simp only [ne_eq, not_true_eq_false, ↓reduceIte]; by_cases h32 : 32 ≤ rest.length
      · simp only [h32, ↓reduceDIte]; exact Or.inl ⟨_, rfl⟩
      · simp only [h32, ↓reduceDIte]; exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
    · simp only [ne_eq, hb0, not_false_eq_true, ↓reduceIte]; exact Or.inr (Or.inr (Or.inl ⟨b0, rfl⟩))
private theorem pack_ik_err {block : BitVec 64 → Nat → SepProp} {P : SepProp} {p ptr16 : BitVec 64} (tag : Nat) {w1 w2 : BitVec 64} {mid32 : List (BitVec 8)} {err : SignalProtocolError} (hp : P ⊢ ptsTo p .full (leBytes64 w1 ++ leBytes64 w2) ∗ ptsTo ptr16 .full mid32) (hp16 : ptr16 = p + 16#64) (hp48 : p.toNat + 48 ≤ 2 ^ 64) (htag : w1 = speTagBaseWord + BitVec.ofNat 64 tag) (hcopy : DefsLayout.isSpeCopyTag tag = true) (hm : ∀ rv, (∀ pl40, rv ≠ .copy 23 pl40) → SpeMatchesModel rv err) (hne : tag ≠ 23) (hmid : mid32.length = 32) : P ⊢ SignalProtocolErrorOwn block p .full err := by
  refine Entails.trans hp ?_
  subst hp16 htag; dsimp only [SignalProtocolErrorOwn]; refine Entails.trans ?_ (sepExists_intro _ (.copy tag (leBytes64 w2 ++ mid32))); refine pure_sepConj_intro_left (hm _ (fun _ h => by injection h with h'; exact hne h')) ?_
  dsimp only [SignalProtocolErrorValOwn, ptsToU64]; refine pure_sepConj_intro_left ⟨hp48, hcopy, by simp [Arm64.leBytes64, hmid]⟩ ?_
  rw [ptsTo_append (by simp at hp48 ⊢; try bv_omega)]; simp only [len_leBytes64]; rw [ptsTo_append (bs1 := leBytes64 w2) (by simp [hmid] at hp48 ⊢; try bv_omega)]; simp only [len_leBytes64, BitVec.add_assoc]; sep_cancel
private theorem list_len8_ex : ∀ {bs : List (BitVec 8)}, bs.length = 8 → ∃ b0 b1 b2 b3 b4 b5 b6 b7, bs = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  intro bs h; rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩
private theorem list_len16_ex : ∀ {bs : List (BitVec 8)}, bs.length = 16 → ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15, bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] := by
  intro bs h; rcases list_len8_ex (bs := bs.take 8) (by simp [h]) with ⟨b0, b1, b2, b3, b4, b5, b6, b7, h1⟩; rcases list_len8_ex (bs := bs.drop 8) (by simp [h]) with ⟨b8, b9, b10, b11, b12, b13, b14, b15, h2⟩; refine ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, ?_⟩
  rw [← List.take_append_drop 8 bs, h1, h2]; rfl
private theorem list_len32_ex : ∀ {bs : List (BitVec 8)}, bs.length = 32 → ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31, bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  intro bs h; rcases list_len16_ex (bs := bs.take 16) (by simp [h]) with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, h1⟩; rcases list_len16_ex (bs := bs.drop 16) (by simp [h]) with ⟨b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, h2⟩; refine ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, ?_⟩
  rw [← List.take_append_drop 16 bs, h1, h2]; rfl
private theorem list_len40_ex : ∀ {bs : List (BitVec 8)}, bs.length = 40 → ∃ a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31, bs = [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  intro bs h; rcases list_len8_ex (bs := bs.take 8) (by simp [h]) with ⟨a0, a1, a2, a3, a4, a5, a6, a7, h1⟩; rcases list_len32_ex (bs := bs.drop 8) (by simp [h]) with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, h2⟩; refine ⟨a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, ?_⟩
  rw [← List.take_append_drop 8 bs, h1, h2]; rfl
private theorem uninit_40_join4 (p : BitVec 64) (m1 m2 m3 m4 : Nat) (h1 : m1 + (m2 + m3 + m4) = 40) (_h1a : m1 + (m2 + m3 + m4) ≤ 2 ^ 64) (h2a : m2 + (m3 + m4) ≤ 2 ^ 64) (h3a : m3 + m4 ≤ 2 ^ 64) : ptsToUninit p 40 = (ptsToUninit p m1 ∗ ptsToUninit (p + BitVec.ofNat 64 m1) m2 ∗ ptsToUninit (p + BitVec.ofNat 64 (m1 + m2)) m3 ∗ ptsToUninit (p + BitVec.ofNat 64 (m1 + m2 + m3)) m4) := by
  rw [show 40 = m1 + (m2 + (m3 + m4)) by omega]
  rw [ptsToUninit_add (addr := p) (m := m1) (n := m2 + (m3 + m4)) (by omega), ptsToUninit_add (addr := p + BitVec.ofNat 64 m1) (m := m2) (n := m3 + m4) h2a, ptsToUninit_add (addr := p + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2) (m := m3) (n := m4) h3a]; simp only [BitVec.ofNat_add, BitVec.add_assoc]
private theorem leBytes64_neg2 :
    Arm64.leBytes64 18446744073709551614#64 = [0xfe#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8] := by
  decide
set_option maxHeartbeats 400000 in
theorem identity_key_try_from_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB4_11IdentityKeyINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom.id)
      ctx (identityKeyDecodeSpec block sretPtr slicePtr dqSlice bs) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvXs_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB4_11IdentityKeyINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel); have v18 := hpl.no_veneers rNvXs_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB4_11IdentityKeyINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom.id 0x18; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [identityKeyDecodeSpec, decodeIdentityKey]; sym_open_inv as ⟨hx8, hx0, hx1, hlen63, hsret48, hslice_bnd⟩; subst hx8 hx0; have hcallee := public_key_try_from_sym_ok (onExit := onExit) (rb.sp - 96#64 + 8#64) rb.x0 dqSlice bs hpl hcore hlog hlog_align hlog_bnd; sym_stack_alloc 96; stack_frame split (rb.sp - 96#64) [8, 40, 16, 16, 8, 8]; sym_steps
  have hb_cal : (rb.sp - 96#64 + 8#64).toNat + 40 ≤ 2 ^ 64 := by bv_omega
  sym_call hcallee; rcases pk_deserialize_cases bs with ⟨pk, hdes⟩ | hdes | ⟨t, hdes⟩ | ⟨n, hdes⟩
  · rw [hdes]; dsimp only [Except.map, CurvePubKeyResultOwn, ResultNeg2Own, IdentityKeyAt, PublicKeyAt]; sym_open_inv as ⟨pad7_in, _, hpad_in, _⟩; rcases list_len32_ex pk.bytes.toList_length with
      ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, hpk_eq⟩
    rw [hpk_eq, ptsToUninit_add (addr := rb.x8) (m := 40) (n := 8) (by decide)]; have hin33 : (ptsToU8 (rb.sp - 96#64 + 8#64) .full 0#8 ∗ ptsTo (rb.sp - 96#64 + 8#64 + 1#64) .full [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]) = ptsTo (rb.sp - 96#64 + 8#64) .full [0#8, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] := (by change _ = ptsTo (rb.sp - 96#64 + 8#64) .full ([0#8] ++ [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]); rw [ptsTo_append (by simp)]; simp only [List.length_singleton, BitVec.add_assoc]; (try rfl)); sep_rw [Entails.of_eq hin33]; refine reaches_mat_uninit (rb.sp - 96#64 + 48#64) 16 (by sep_cancel; exact Entails.rfl) fun sc0 hsc0 => ?_; rcases list_len16_ex hsc0 with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, rfl⟩; refine reaches_mat_uninit (rb.sp - 96#64 + 88#64) 8 (by sep_cancel; exact Entails.rfl) fun sc1 hsc1 => ?_; rcases list_len8_ex hsc1 with ⟨d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩; refine reaches_mat_uninit (rb.x8 + 40#64) 8 (by sep_cancel; exact Entails.rfl) fun pad8 hpad8 => ?_; refine reaches_mat_uninit rb.x8 40 (by sep_cancel; exact Entails.rfl) fun out40 hout40 => ?_; rcases list_len40_ex hout40 with
      ⟨oa0, oa1, oa2, oa3, oa4, oa5, oa6, oa7, ob0, ob1, ob2, ob3, ob4, ob5, ob6, ob7, ob8, ob9, ob10, ob11, ob12, ob13, ob14, ob15, ob16, ob17, ob18, ob19, ob20, ob21, ob22, ob23, ob24, ob25, ob26, ob27, ob28, ob29, ob30, ob31, rfl⟩
    sym_steps to 0x6c; sym_chunk_steps (latch := false) to 0x70; norm_slice; sym_chunk_steps (latch := false) to 0x78; norm_slice; sym_chunk_steps (latch := false) to 0x7c; norm_slice; sym_chunk_steps (latch := false) to 0x84; norm_slice; sym_chunk_steps (latch := false) to 0x88; norm_slice; sym_chunk_steps (latch := false) to 0x90; norm_slice; sym_chunk_steps (latch := false) to 0x94; norm_slice; sym_chunk_steps (latch := false) to 0x98; norm_slice; sym_chunk_steps (latch := false) to 0x9c; norm_slice; sym_chunk_steps (latch := false) to 0xa0; norm_slice; sym_chunk_steps (latch := false) to 0xa4; norm_slice; sym_chunk_steps (latch := false) to 0xa8; norm_slice; sym_chunk_steps (latch := false) to 0xac; norm_slice; sym_steps; dsimp only [Carbon.Pure.writeSlice, Carbon.Pure.readSlice, List.drop, List.take]; (try repeat rw [trunc8_zero]); (try repeat rw [getD_singleton]); (try repeat rw [zext64_trunc8]); (try repeat rw [trunc32_zext64]); (try repeat rw [trunc16_zext64]); (try repeat rw [w64_off8]); (try repeat rw [le16_w16]); (try repeat rw [le32_w32]); (try repeat rw [le64_w64]); (try repeat rw [le128_w128]); (try repeat rw [leBytes64_neg2]); dsimp only [List.length_cons, List.length_nil, List.drop, List.take, List.cons_append, List.nil_append]
    have hout_split : ptsTo rb.x8 .full ([0xfe#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]) = (ptsToU64 rb.x8 .full resultOkNeg2Word ∗ ptsTo (rb.x8 + 8#64) .full [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]) := by
      have hneg2 : leBytes64 resultOkNeg2Word = [0xfe#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8] := by decide
      change ptsTo rb.x8 .full ([0xfe#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8] ++ [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]) = _; rw [← hneg2, ptsTo_append (by simp at hsret48 ⊢; try bv_omega)]; simp only [len_leBytes64]; rfl
    dsimp only at hout_split; sep_rw [Entails.of_eq hout_split]; dsimp only [ptsToU8, ptsToU32, ptsToU64]; refine reaches_demote_at (rb.sp - 96#64 + 88#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_demote_at (rb.sp - 96#64 + 48#64) 16 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 33#64) 7 (by sep_cancel; exact Entails.rfl) hpad_in ?_; refine reaches_demote_at (rb.sp - 96#64 + 8#64) 33 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 8#64 + 33#64) 33 7 rfl (by decide) (by sep_cancel; exact Entails.rfl) ?_; rw [← hpk_eq]
    stack_frame join (rb.sp - 96#64); sym_stack_free; sym_ret
    refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad8); sep_cancel; all_goals (try repeat' apply And.intro); all_goals ((try assumption); (try rfl); (try omega); (try bv_omega); (try decide))
  · rw [hdes]; dsimp only [Except.map, CurvePubKeyResultOwn, ResultNeg2Own]; sym_open_inv as ⟨pad7_in, tail_in, _, hpad_in, htail_in⟩; rw [ptsToUninit_add (addr := rb.x8) (m := 16) (n := 32) (by decide)]; refine reaches_mat_uninit (rb.x8 + 16#64) 32 (by sep_cancel; exact Entails.rfl) fun mid32 hmid32 => ?_
    have hle0 : ptsToU64 (rb.sp - 96#64 + 8#64 + 8#64) .full 0#64 = ptsTo (rb.sp - 96#64 + 16#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by
      have h0 : leBytes64 0#64 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by decide
      simp only [ptsToU64, h0, BitVec.add_assoc]; (try rfl)
    sep_rw [Entails.of_eq hle0]; sym_steps; dsimp only [ptsToU8, ptsToU32, ptsToU64]; refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 16#64) 24 (by sep_cancel; exact Entails.rfl) htail_in ?_; refine reaches_demote_at (rb.sp - 96#64 + 16#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 1#64) 7 (by sep_cancel; exact Entails.rfl) hpad_in ?_; refine reaches_demote_at (rb.sp - 96#64 + 8#64) 1 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 8#64 + 1#64) 1 7 rfl (by decide) (by sep_cancel; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 16#64) 8 8 (by simp only [BitVec.add_assoc]; rfl) (by decide) (by sep_cancel; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 8#64 + 16#64) 16 24 rfl (by decide) (by sep_cancel; exact Entails.rfl) ?_
    stack_frame join (rb.sp - 96#64); sym_stack_free; sym_ret
    refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine pack_ik_err 7 (p := rb.x8) (ptr16 := rb.x8 + 16#64) (by sep_cancel) rfl (by omega) ?_ (by decide) (fun _ h => h) (by decide) hmid32; decide
  · rw [hdes]; dsimp only [Except.map, CurvePubKeyResultOwn, ResultNeg2Own]; sym_open_inv as ⟨pad7_in, tail_in, _, hpad_in, htail_in⟩; rw [ptsToUninit_add (addr := rb.x8) (m := 16) (n := 32) (by decide)]; refine reaches_mat_uninit (rb.x8 + 16#64) 32 (by sep_cancel; exact Entails.rfl) fun mid32 hmid32 => ?_
    have hsp16 : ptsTo (rb.sp - 96#64 + 8#64 + 8#64) .full [1#8, t] = ptsTo (rb.sp - 96#64 + 16#64) .full [1#8, t] := by simp only [BitVec.add_assoc]; (try rfl)
    sep_rw [Entails.of_eq hsp16]; sym_steps; dsimp only [ptsToU8, ptsToU32, ptsToU64]; refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 10#64) 30 (by sep_cancel; exact Entails.rfl) htail_in ?_; refine reaches_demote_at (rb.sp - 96#64 + 16#64) 2 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 1#64) 7 (by sep_cancel; exact Entails.rfl) hpad_in ?_; refine reaches_demote_at (rb.sp - 96#64 + 8#64) 1 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 8#64 + 1#64) 1 7 rfl (by decide) (by sep_cancel; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 16#64) 8 2 (by simp only [BitVec.add_assoc]; rfl) (by decide) (by sep_cancel; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 8#64 + 10#64) 10 30 rfl (by decide) (by sep_cancel; exact Entails.rfl) ?_
    stack_frame join (rb.sp - 96#64); sym_stack_free; sym_ret
    refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine pack_ik_err 8 (p := rb.x8) (ptr16 := rb.x8 + 16#64) (by sep_cancel) rfl (by omega) ?_ (by decide) (fun _ h => h) (by decide) hmid32; decide
  · rw [hdes]; dsimp only [Except.map, CurvePubKeyResultOwn, ResultNeg2Own]; sym_open_inv as ⟨pad7_in, tail_in, _, hpad_in, htail_in⟩; rw [ptsToUninit_add (addr := rb.x8) (m := 16) (n := 32) (by decide)]; refine reaches_mat_uninit (rb.x8 + 16#64) 32 (by sep_cancel; exact Entails.rfl) fun mid32 hmid32 => ?_
    have hle2 : ptsToU64 (rb.sp - 96#64 + 8#64 + 8#64) .full 2#64 = ptsTo (rb.sp - 96#64 + 16#64) .full [2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by
      have h2 : leBytes64 2#64 = [2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by decide
      simp only [ptsToU64, h2, BitVec.add_assoc]; (try rfl)
    have hsp24 : ptsToU64 (rb.sp - 96#64 + 8#64 + 16#64) .full (BitVec.ofNat 64 n) = ptsTo (rb.sp - 96#64 + 24#64) .full (leBytes64 (BitVec.ofNat 64 n)) := (by simp only [ptsToU64, BitVec.add_assoc]; (try rfl)); sep_rw [Entails.of_eq hle2]; sep_rw [Entails.of_eq hsp24]; sym_steps; dsimp only [ptsToU8, ptsToU32, ptsToU64]; refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 24#64) 16 (by sep_cancel; exact Entails.rfl) htail_in ?_; refine reaches_demote_at (rb.sp - 96#64 + 24#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_demote_at (rb.sp - 96#64 + 16#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 1#64) 7 (by sep_cancel; exact Entails.rfl) hpad_in ?_; refine reaches_demote_at (rb.sp - 96#64 + 8#64) 1 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 8#64 + 1#64) 1 7 rfl (by decide) (by sep_cancel; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 16#64) 8 8 (by simp only [BitVec.add_assoc]; rfl) (by decide) (by sep_cancel; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 24#64) 16 8 (by simp only [BitVec.add_assoc]; rfl) (by decide) (by sep_cancel; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 8#64 + 24#64) 24 16 rfl (by decide) (by sep_cancel; exact Entails.rfl) ?_
    stack_frame join (rb.sp - 96#64); sym_stack_free; sym_ret
    refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine pack_ik_err 9 (p := rb.x8) (ptr16 := rb.x8 + 16#64) (by sep_cancel) rfl (by omega) ?_ (by decide) (fun _ h => h) (by decide) hmid32; decide
theorem identity_key_try_from_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr identityKeyTryFromSym) ctx
      (identityKeyDecodeSpec block sretPtr slicePtr dqSlice bs) := by
  rw [show pl.symAddr identityKeyTryFromSym = _ from hpl.sym_60]; exact identity_key_try_from_atom_ok block sretPtr slicePtr dqSlice bs hpl hcore hlog hlog_align hlog_bnd
set_option maxHeartbeats 400000 in
theorem identity_key_decode_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit
      (pl.atomAddr rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey6decodeAtom.id)
      ctx (identityKeyDecodeSpec block sretPtr slicePtr dqSlice bs) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey6decodeAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel); have v18 := hpl.no_veneers rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey6decodeAtom.id 0x18; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [identityKeyDecodeSpec, decodeIdentityKey]; sym_open_inv as ⟨hx8, hx0, hx1, hlen63, hsret48, hslice_bnd⟩; subst hx8 hx0; have hcallee := public_key_try_from_sym_ok (onExit := onExit) (rb.sp - 96#64 + 8#64) rb.x0 dqSlice bs hpl hcore hlog hlog_align hlog_bnd; sym_stack_alloc 96; stack_frame split (rb.sp - 96#64) [8, 40, 16, 16, 8, 8]; sym_steps
  have hb_cal : (rb.sp - 96#64 + 8#64).toNat + 40 ≤ 2 ^ 64 := by bv_omega
  sym_call hcallee; rcases pk_deserialize_cases bs with ⟨pk, hdes⟩ | hdes | ⟨t, hdes⟩ | ⟨n, hdes⟩
  · rw [hdes]; dsimp only [Except.map, CurvePubKeyResultOwn, ResultNeg2Own, IdentityKeyAt, PublicKeyAt]; sym_open_inv as ⟨pad7_in, _, hpad_in, _⟩; rcases list_len32_ex pk.bytes.toList_length with
      ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, hpk_eq⟩
    rw [hpk_eq, ptsToUninit_add (addr := rb.x8) (m := 40) (n := 8) (by decide)]; have hin33 : (ptsToU8 (rb.sp - 96#64 + 8#64) .full 0#8 ∗ ptsTo (rb.sp - 96#64 + 8#64 + 1#64) .full [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]) = ptsTo (rb.sp - 96#64 + 8#64) .full [0#8, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] := (by change _ = ptsTo (rb.sp - 96#64 + 8#64) .full ([0#8] ++ [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]); rw [ptsTo_append (by simp)]; simp only [List.length_singleton, BitVec.add_assoc]; (try rfl)); sep_rw [Entails.of_eq hin33]; refine reaches_mat_uninit (rb.sp - 96#64 + 48#64) 16 (by sep_cancel; exact Entails.rfl) fun sc0 hsc0 => ?_; rcases list_len16_ex hsc0 with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, rfl⟩; refine reaches_mat_uninit (rb.sp - 96#64 + 88#64) 8 (by sep_cancel; exact Entails.rfl) fun sc1 hsc1 => ?_; rcases list_len8_ex hsc1 with ⟨d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩; refine reaches_mat_uninit (rb.x8 + 40#64) 8 (by sep_cancel; exact Entails.rfl) fun pad8 hpad8 => ?_; refine reaches_mat_uninit rb.x8 40 (by sep_cancel; exact Entails.rfl) fun out40 hout40 => ?_; rcases list_len40_ex hout40 with
      ⟨oa0, oa1, oa2, oa3, oa4, oa5, oa6, oa7, ob0, ob1, ob2, ob3, ob4, ob5, ob6, ob7, ob8, ob9, ob10, ob11, ob12, ob13, ob14, ob15, ob16, ob17, ob18, ob19, ob20, ob21, ob22, ob23, ob24, ob25, ob26, ob27, ob28, ob29, ob30, ob31, rfl⟩
    sym_steps to 0x54; sym_chunk_steps (latch := false) to 0x58; norm_slice; sym_chunk_steps (latch := false) to 0x60; norm_slice; sym_chunk_steps (latch := false) to 0x64; norm_slice; sym_chunk_steps (latch := false) to 0x6c; norm_slice; sym_chunk_steps (latch := false) to 0x70; norm_slice; sym_chunk_steps (latch := false) to 0x74; norm_slice; sym_chunk_steps (latch := false) to 0x7c; norm_slice; sym_chunk_steps (latch := false) to 0x80; norm_slice; sym_chunk_steps (latch := false) to 0x84; norm_slice; sym_chunk_steps (latch := false) to 0x88; norm_slice; sym_chunk_steps (latch := false) to 0x8c; norm_slice; sym_chunk_steps (latch := false) to 0x90; norm_slice; sym_chunk_steps (latch := false) to 0x94; norm_slice; sym_chunk_steps (latch := false) to 0x98; norm_slice; sym_chunk_steps (latch := false) to 0x9c; norm_slice; sym_steps; dsimp only [Carbon.Pure.writeSlice, Carbon.Pure.readSlice, List.drop, List.take]; (try repeat rw [getD_singleton]); (try repeat rw [zext64_trunc8]); (try repeat rw [trunc32_zext64]); (try repeat rw [trunc16_zext64]); (try repeat rw [w64_off8]); (try repeat rw [le16_w16]); (try repeat rw [le32_w32]); (try repeat rw [le64_w64]); (try repeat rw [le128_w128]); (try repeat rw [leBytes64_neg2]); dsimp only [List.length_cons, List.length_nil, List.drop, List.take, List.cons_append, List.nil_append]
    have hout_split : ptsTo rb.x8 .full ([0xfe#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]) = (ptsToU64 rb.x8 .full resultOkNeg2Word ∗ ptsTo (rb.x8 + 8#64) .full [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]) := by
      have hneg2 : leBytes64 resultOkNeg2Word = [0xfe#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8] := by decide
      change ptsTo rb.x8 .full ([0xfe#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8] ++ [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]) = _; rw [← hneg2, ptsTo_append (by simp at hsret48 ⊢; try bv_omega)]; simp only [len_leBytes64]; rfl
    dsimp only at hout_split; sep_rw [Entails.of_eq hout_split]; dsimp only [ptsToU8, ptsToU32, ptsToU64]; refine reaches_demote_at (rb.sp - 96#64 + 88#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_demote_at (rb.sp - 96#64 + 48#64) 16 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 33#64) 7 (by sep_cancel; exact Entails.rfl) hpad_in ?_; refine reaches_demote_at (rb.sp - 96#64 + 8#64) 33 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 8#64 + 33#64) 33 7 rfl (by decide) (by sep_cancel; exact Entails.rfl) ?_; rw [← hpk_eq]
    stack_frame join (rb.sp - 96#64); sym_stack_free; sym_ret
    refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad8); sep_cancel; all_goals (try repeat' apply And.intro); all_goals ((try assumption); (try rfl); (try omega); (try bv_omega); (try decide))
  · rw [hdes]; dsimp only [Except.map, CurvePubKeyResultOwn, ResultNeg2Own]; sym_open_inv as ⟨pad7_in, tail_in, _, hpad_in, htail_in⟩; rw [ptsToUninit_add (addr := rb.x8) (m := 16) (n := 32) (by decide)]; refine reaches_mat_uninit (rb.x8 + 16#64) 32 (by sep_cancel; exact Entails.rfl) fun mid32 hmid32 => ?_
    have hle0 : ptsToU64 (rb.sp - 96#64 + 8#64 + 8#64) .full 0#64 = ptsTo (rb.sp - 96#64 + 16#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by
      have h0 : leBytes64 0#64 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by decide
      simp only [ptsToU64, h0, BitVec.add_assoc]; (try rfl)
    sep_rw [Entails.of_eq hle0]; sym_steps; dsimp only [ptsToU8, ptsToU32, ptsToU64]; refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 16#64) 24 (by sep_cancel; exact Entails.rfl) htail_in ?_; refine reaches_demote_at (rb.sp - 96#64 + 16#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 1#64) 7 (by sep_cancel; exact Entails.rfl) hpad_in ?_; refine reaches_demote_at (rb.sp - 96#64 + 8#64) 1 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 8#64 + 1#64) 1 7 rfl (by decide) (by sep_cancel; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 16#64) 8 8 (by simp only [BitVec.add_assoc]; rfl) (by decide) (by sep_cancel; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 8#64 + 16#64) 16 24 rfl (by decide) (by sep_cancel; exact Entails.rfl) ?_
    stack_frame join (rb.sp - 96#64); sym_stack_free; sym_ret
    refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine pack_ik_err 7 (p := rb.x8) (ptr16 := rb.x8 + 16#64) (by sep_cancel) rfl (by omega) ?_ (by decide) (fun _ h => h) (by decide) hmid32; decide
  · rw [hdes]; dsimp only [Except.map, CurvePubKeyResultOwn, ResultNeg2Own]; sym_open_inv as ⟨pad7_in, tail_in, _, hpad_in, htail_in⟩; rw [ptsToUninit_add (addr := rb.x8) (m := 16) (n := 32) (by decide)]; refine reaches_mat_uninit (rb.x8 + 16#64) 32 (by sep_cancel; exact Entails.rfl) fun mid32 hmid32 => ?_
    have hsp16 : ptsTo (rb.sp - 96#64 + 8#64 + 8#64) .full [1#8, t] = ptsTo (rb.sp - 96#64 + 16#64) .full [1#8, t] := by simp only [BitVec.add_assoc]; (try rfl)
    sep_rw [Entails.of_eq hsp16]; sym_steps; dsimp only [ptsToU8, ptsToU32, ptsToU64]; refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 10#64) 30 (by sep_cancel; exact Entails.rfl) htail_in ?_; refine reaches_demote_at (rb.sp - 96#64 + 16#64) 2 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 1#64) 7 (by sep_cancel; exact Entails.rfl) hpad_in ?_; refine reaches_demote_at (rb.sp - 96#64 + 8#64) 1 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 8#64 + 1#64) 1 7 rfl (by decide) (by sep_cancel; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 16#64) 8 2 (by simp only [BitVec.add_assoc]; rfl) (by decide) (by sep_cancel; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 8#64 + 10#64) 10 30 rfl (by decide) (by sep_cancel; exact Entails.rfl) ?_
    stack_frame join (rb.sp - 96#64); sym_stack_free; sym_ret
    refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine pack_ik_err 8 (p := rb.x8) (ptr16 := rb.x8 + 16#64) (by sep_cancel) rfl (by omega) ?_ (by decide) (fun _ h => h) (by decide) hmid32; decide
  · rw [hdes]; dsimp only [Except.map, CurvePubKeyResultOwn, ResultNeg2Own]; sym_open_inv as ⟨pad7_in, tail_in, _, hpad_in, htail_in⟩; rw [ptsToUninit_add (addr := rb.x8) (m := 16) (n := 32) (by decide)]; refine reaches_mat_uninit (rb.x8 + 16#64) 32 (by sep_cancel; exact Entails.rfl) fun mid32 hmid32 => ?_
    have hle2 : ptsToU64 (rb.sp - 96#64 + 8#64 + 8#64) .full 2#64 = ptsTo (rb.sp - 96#64 + 16#64) .full [2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by
      have h2 : leBytes64 2#64 = [2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by decide
      simp only [ptsToU64, h2, BitVec.add_assoc]; (try rfl)
    have hsp24 : ptsToU64 (rb.sp - 96#64 + 8#64 + 16#64) .full (BitVec.ofNat 64 n) = ptsTo (rb.sp - 96#64 + 24#64) .full (leBytes64 (BitVec.ofNat 64 n)) := (by simp only [ptsToU64, BitVec.add_assoc]; (try rfl)); sep_rw [Entails.of_eq hle2]; sep_rw [Entails.of_eq hsp24]; sym_steps; dsimp only [ptsToU8, ptsToU32, ptsToU64]; refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 24#64) 16 (by sep_cancel; exact Entails.rfl) htail_in ?_; refine reaches_demote_at (rb.sp - 96#64 + 24#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_demote_at (rb.sp - 96#64 + 16#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 1#64) 7 (by sep_cancel; exact Entails.rfl) hpad_in ?_; refine reaches_demote_at (rb.sp - 96#64 + 8#64) 1 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 8#64 + 1#64) 1 7 rfl (by decide) (by sep_cancel; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 16#64) 8 8 (by simp only [BitVec.add_assoc]; rfl) (by decide) (by sep_cancel; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 24#64) 16 8 (by simp only [BitVec.add_assoc]; rfl) (by decide) (by sep_cancel; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb.sp - 96#64 + 8#64) (rb.sp - 96#64 + 8#64 + 24#64) 24 16 rfl (by decide) (by sep_cancel; exact Entails.rfl) ?_
    stack_frame join (rb.sp - 96#64); sym_stack_free; sym_ret
    refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine pack_ik_err 9 (p := rb.x8) (ptr16 := rb.x8 + 16#64) (by sep_cancel) rfl (by omega) ?_ (by decide) (fun _ h => h) (by decide) hmid32; decide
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
theorem identityKeyIsSameAccountSpec_frameX16 (block : BitVec 64 → Nat → SepProp) (ikAPtr addrAPtr ikBPtr addrBPtr : BitVec 64) (dqIkA dqAddrA dqIkB dqAddrB : Dfrac) (ikA : IdentityKey) (nameA : List (BitVec 8)) (devA : BitVec 32) (ikB : IdentityKey) (nameB : List (BitVec 8)) (devB : BitVec 32) : (identityKeyIsSameAccountSpec block ikAPtr addrAPtr ikBPtr addrBPtr dqIkA dqAddrA dqIkB dqAddrB ikA nameA devA ikB nameB devB).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem identityKeyIsSameAccountSpec_frameX30 (block : BitVec 64 → Nat → SepProp) (ikAPtr addrAPtr ikBPtr addrBPtr : BitVec 64) (dqIkA dqAddrA dqIkB dqAddrB : Dfrac) (ikA : IdentityKey) (nameA : List (BitVec 8)) (devA : BitVec 32) (ikB : IdentityKey) (nameB : List (BitVec 8)) (devB : BitVec 32) : (identityKeyIsSameAccountSpec block ikAPtr addrAPtr ikBPtr addrBPtr dqIkA dqAddrA dqIkB dqAddrB ikA nameA devA ikB nameB devB).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private theorem uuid16_words_eq_iff (uA uB : List.Vector (BitVec 8) 16) : (Arm64.word64OfBytesLE (kindByte true :: uA.toList) 1 == Arm64.word64OfBytesLE (kindByte true :: uB.toList) 1 && Arm64.word64OfBytesLE (kindByte true :: uA.toList) 9 == Arm64.word64OfBytesLE (kindByte true :: uB.toList) 9) = (uA == uB) := by
  have h1 : ∀ k (u : List.Vector (BitVec 8) 16), Arm64.word64OfBytesLE (k :: u.toList) 1 = Arm64.word64OfBytesLE u.toList 0 ∧ Arm64.word64OfBytesLE (k :: u.toList) 9 = Arm64.word64OfBytesLE u.toList 8 := fun k u => by
    rcases list_len16_ex u.toList_length with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hu⟩; rw [hu]; exact ⟨rfl, rfl⟩
  rw [(h1 _ uA).1, (h1 _ uB).1, (h1 _ uA).2, (h1 _ uB).2]; by_cases heq : uA = uB
  · subst heq; simp
  · rw [beq_eq_false_iff_ne.mpr heq, Bool.eq_false_iff]; intro hand; simp only [Bool.and_eq_true, beq_iff_eq] at hand; apply heq; apply List.Vector.eq
    have ht1 := congrArg Arm64.leBytes64 hand.1; have ht2 := congrArg Arm64.leBytes64 hand.2; rw [Carbon.Pure.leBytes64_word64OfBytesLE (by simp [uA.toList_length]), Carbon.Pure.leBytes64_word64OfBytesLE (by simp [uB.toList_length])] at ht1; rw [Carbon.Pure.leBytes64_word64OfBytesLE (by simp [uA.toList_length]), Carbon.Pure.leBytes64_word64OfBytesLE (by simp [uB.toList_length])] at ht2; simp only [List.drop_zero] at ht1; rw [← List.take_append_drop 8 uA.toList, ← List.take_append_drop 8 uB.toList, ht1]; have hdA : (uA.toList.drop 8).take 8 = uA.toList.drop 8 := List.take_of_length_le (by simp [uA.toList_length]); have hdB : (uB.toList.drop 8).take 8 = uB.toList.drop 8 := List.take_of_length_le (by simp [uB.toList_length]); rw [hdA, hdB] at ht2; rw [ht2]
private theorem vec_buf_ptsTo (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) (hle : bs.length ≤ cap) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) : (if cap = 0 then emp else ptsTo bufPtr dq bs ∗ (if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)) = (ptsTo bufPtr dq bs ∗ (if cap = 0 then emp else if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)) ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64 := by
  refine ⟨?_, by omega⟩
  by_cases hc : cap = 0
  · subst hc; have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs; simp [Carbon.ptsTo_nil]
  · simp [hc]
private theorem eval_ccmp_x20_x8 (pc : BitVec 64) (rb : MachineRegs) :
    Carbon.evalPureInstr? pc (.condCompareReg .W64 true (.gpr 20#5) (.gpr 8#5) 0#4 .EQ) rb =
      some (pc + 4#64, { rb with pstate := if ConditionHolds .EQ rb.pstate then Carbon.subPState rb.x20 rb.x8 else PState.ofBits4 0#4 }) := by
  dsimp only [Carbon.evalPureInstr?, Carbon.evalCondComparePure]
  cases ConditionHolds .EQ rb.pstate <;> simp [Carbon.evalAddSubNoCarry, Carbon.applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.setPState]
set_option maxRecDepth 20000 in
private theorem step_is_same_ccmp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P R : SepProp} [SepPersistent ctx] {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_accountAtom pl)
    (hperm : P ⊢ ctx ∗ regsOwn rb ∗ R)
    (hcont : Reaches onExit (pl.atomAddr rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_accountAtom.id + 144#64)
      (ctx ∗ regsOwn { rb with pstate := if ConditionHolds .EQ rb.pstate then Carbon.subPState rb.x20 rb.x8 else PState.ofBits4 0#4 } ∗ R) post) :
    Reaches onExit (pl.atomAddr rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_accountAtom.id + 140#64) P post := by
  have hw : Arm64.word32OfBytesLE rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_accountAtom.bytes 140 = 0xfa480280#32 := rfl
  refine Reaches.mono_pre hperm (Carbon.step_atom_pure_noReloc (off := 140) (inst := .condCompareReg .W64 true (.gpr 20#5) (.gpr 8#5) 0#4 .EQ) hcode rfl (Nat.le_of_ble_eq_true rfl) rfl rfl (hw ▸ (by decide)) (eval_ccmp_x20_x8 _ _) ?_)
  have hpc : (pl.atomAddr rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_accountAtom.id + BitVec.ofNat 64 140) + 4#64 = pl.atomAddr rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_accountAtom.id + 144#64 := by rw [BitVec.add_assoc]; rfl
  rwa [hpc]
private theorem ccmp_uuid_x0_eq (uA uB : List.Vector (BitVec 8) 16) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (if ConditionHolds .NE
          (if (Arm64.word64OfBytesLE (Carbon.Pure.readSlice uA.toList 0 8) 0 ==
              Arm64.word64OfBytesLE (Carbon.Pure.readSlice uB.toList 0 8) 0) = true then
            Carbon.subPState (Arm64.word64OfBytesLE (Carbon.Pure.readSlice uA.toList 8 8) 0)
              (Arm64.word64OfBytesLE (Carbon.Pure.readSlice uB.toList 8 8) 0)
          else PState.ofBits4 0#4) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
      else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) =
    if (uA == uB) = true then 1#64 else 0#64 := by
  have h0 : ∀ u : List.Vector (BitVec 8) 16,
      Arm64.word64OfBytesLE (Carbon.Pure.readSlice u.toList 0 8) 0 = Arm64.word64OfBytesLE (kindByte true :: u.toList) 1 ∧
      Arm64.word64OfBytesLE (Carbon.Pure.readSlice u.toList 8 8) 0 = Arm64.word64OfBytesLE (kindByte true :: u.toList) 9 := fun u => by
    rcases list_len16_ex u.toList_length with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hu⟩; rw [hu]; exact ⟨rfl, rfl⟩
  rw [(h0 uA).1, (h0 uB).1, (h0 uA).2, (h0 uB).2]
  by_cases hu : uA = uB
  · subst hu; simp
  · have hub : (uA == uB) = false := beq_eq_false_iff_ne.mpr hu
    have hiff := uuid16_words_eq_iff uA uB
    rw [hub] at hiff
    by_cases hw1 : Arm64.word64OfBytesLE (kindByte true :: uA.toList) 1 = Arm64.word64OfBytesLE (kindByte true :: uB.toList) 1
    · have hw9 : Arm64.word64OfBytesLE (kindByte true :: uA.toList) 9 ≠ Arm64.word64OfBytesLE (kindByte true :: uB.toList) 9 := by
        intro h9; simp [hw1, h9] at hiff
      simp [hw1, hw9, hub]
    · simp [hw1, hub, ConditionHolds, PState.ofBits4]
set_option maxHeartbeats 400000 in
theorem identity_key_is_same_account_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (ikAPtr addrAPtr ikBPtr addrBPtr : BitVec 64) (dqIkA dqAddrA dqIkB dqAddrB : Dfrac) (ikA : IdentityKey) (nameA : List (BitVec 8)) (devA : BitVec 32) (ikB : IdentityKey) (nameB : List (BitVec 8)) (devB : BitVec 32) (hpl : ProtocolPlacementCore pl) (wire : ProtocolExtWire onExit pl ctx m) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) : AbiCallOk onExit (pl.atomAddr rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_accountAtom.id) ctx (identityKeyIsSameAccountSpec m.Block ikAPtr addrAPtr ikBPtr addrBPtr dqIkA dqAddrA dqIkB dqAddrB ikA nameA devA ikB nameB devB) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_accountAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel); have v20 := hpl.no_veneers rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_accountAtom.id 0x20; have v30 := hpl.no_veneers rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_accountAtom.id 0x30; have v68 := hpl.no_veneers rNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey15is_same_accountAtom.id 0x68; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [identityKeyIsSameAccountSpec, IdentityKeyAt, ProtocolAddressOwn, RustVecU8Own]; sym_open_inv as ⟨padA, capA, bufA, padB, capB, bufB, hx0, hx1, hx2, hx3, hadA_bnd, hpadA_len, hadA24, hleA, hcapA63, hbufA_ne, hbufA_cap, hadB_bnd, hpadB_len, hadB24, hleB, hcapB63, hbufB_ne, hbufB_cap⟩; subst hx0 hx1 hx2 hx3; have hpkeq := public_key_eq_sym_ok (onExit := onExit) rb.x0 rb.x2 dqIkA dqIkB ikA.publicKey ikB.publicKey hpl hcore hbb; sym_stack_alloc 80; stack_frame split (rb.sp - 80#64) [12, 17, 3, 16, 16, 16]; sym_steps; have hpure_eq : rb.x0 = rb.x0 ∧ rb.x2 = rb.x2 := ⟨rfl, rfl⟩; sym_call hpkeq; sym_open_inv as ⟨heq_ret⟩; have hik_beq : (ikA.publicKey == ikB.publicKey) = (ikA == ikB) := (by cases ikA; cases ikB; simp); rw [hik_beq] at heq_ret; sym_branch hpk_cbz
  · -- `ikA != ikB` (`w0 == 0`)
    have hik_ne : (ikA == ikB) = false := (by cases h : (ikA == ikB) <;> simp_all); have hx0_z : rb_ret.x0 = 0#64 := (by simp [hik_ne] at heq_ret; exact heq_ret); rw [hx0_z]; simp only [isSameAccountBool, hik_ne, Bool.false_and]; sym_steps; stack_frame join (rb.sp - 80#64); sym_stack_free; sym_ret
    refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ padA)); refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ capA)))); refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ bufA)))); refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ padB)); refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ capB)))); refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ bufB)))); (try dsimp only); sep_cancel; all_goals (try repeat' apply And.intro); all_goals ((try assumption); (try rfl); (try omega); (try bv_omega); (try decide))
  · -- `ikA == ikB`
    have hik_eq : (ikA == ikB) = true := (by cases h : (ikA == ikB) <;> simp_all); simp only [isSameAccountBool, hik_eq, Bool.true_and]; obtain ⟨hvecA, hbufA_bnd⟩ := vec_buf_ptsTo m.Block dqAddrA capA bufA nameA hleA hbufA_cap; obtain ⟨hvecB, hbufB_bnd⟩ := vec_buf_ptsTo m.Block dqAddrB capB bufB nameB hleB hbufB_cap; sep_rw [Entails.of_eq hvecA]; sep_rw [Entails.of_eq hvecB]; have hdrA_pair : (ptsToU64 (rb.x1 + 8#64) dqAddrA bufA ∗ ptsToU64 (rb.x1 + 16#64) dqAddrA (BitVec.ofNat 64 nameA.length)) = ptsTo (rb.x1 + 8#64) dqAddrA (leBytes64 bufA ++ leBytes64 (BitVec.ofNat 64 nameA.length)) := (by rw [ptsTo_append (by simp at hadA24 ⊢; try bv_omega)]; simp only [len_leBytes64, BitVec.add_assoc]; rfl); sep_rw [Entails.of_eq hdrA_pair]; sym_steps; (try rw [w64_pair_0, w64_pair_8]); (try rw [w64_app_0, w64_app_8]); sep_rw [Entails.of_eq hdrA_pair.symm]; have hparseA := service_id_parse_sym_ok (onExit := onExit) (rb.sp - 80#64 + 12#64) bufA dqAddrA nameA hpl wire hcore
    have hb_pA : (rb.sp - 80#64 + 12#64).toNat + 17 ≤ 2 ^ 64 := by bv_omega
    sym_call hparseA; cases hsA : serviceIdParse uuidTryParse nameA with
    | none =>
      dsimp only [ServiceIdOptOwn]; sym_open_inv as ⟨tailA, _, htailA⟩
      have hsp12_split : ∀ t : List (BitVec 8), t.length = 16 → ptsTo (rb.sp - 80#64 + 12#64) .full (2#8 :: t) = (ptsTo (rb.sp - 80#64 + 12#64) .full [2#8] ∗ ptsTo (rb.sp - 80#64 + 13#64) .full t) := fun t ht => by
        change ptsTo _ .full ([2#8] ++ t) = _; rw [ptsTo_append (by simp [ht])]; simp only [List.length_singleton, BitVec.add_assoc]; (try rfl)
      sep_rw [Entails.of_eq (hsp12_split tailA htailA)]; sym_steps; sep_rw [Entails.of_eq hvecA.symm]; sep_rw [Entails.of_eq hvecB.symm]; (try dsimp only [ptsToU8, ptsToU32, ptsToU64]); refine reaches_demote_at (rb.sp - 80#64 + 13#64) 16 (by sep_cancel; exact Entails.rfl) htailA ?_; refine reaches_demote_at (rb.sp - 80#64 + 12#64) 1 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_merge_uninit (rb.sp - 80#64 + 12#64) (rb.sp - 80#64 + 13#64) 1 16
        (by simp only [BitVec.add_assoc]; rfl) (by decide) (by sep_cancel; exact Entails.rfl) ?_
      stack_frame join (rb.sp - 80#64); sym_stack_free; sym_ret
      refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ padA)); refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ capA)))); refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ bufA)))); refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ padB)); refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ capB)))); refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ bufB)))); (try dsimp only); sep_cancel; all_goals (try repeat' apply And.intro); all_goals ((try assumption); (try rfl); (try omega); (try bv_omega); (try decide))
    | some sidA =>
      rcases sidA with ⟨kA, uA⟩; dsimp only [ServiceIdOptOwn, ServiceIdAt]; sym_open_inv as ⟨_⟩; have hdrB_pair : (ptsToU64 (rb.x3 + 8#64) dqAddrB bufB ∗ ptsToU64 (rb.x3 + 16#64) dqAddrB (BitVec.ofNat 64 nameB.length)) = ptsTo (rb.x3 + 8#64) dqAddrB (leBytes64 bufB ++ leBytes64 (BitVec.ofNat 64 nameB.length)) := (by rw [ptsTo_append (by simp at hadB24 ⊢; try bv_omega)]; simp only [len_leBytes64, BitVec.add_assoc]; rfl); sep_rw [Entails.of_eq hdrB_pair]; cases kA <;> {
        dsimp only [kindByte]; sym_steps; (try rw [w64_pair_0, w64_pair_8]); (try rw [w64_app_0, w64_app_8]); sep_rw [Entails.of_eq hdrB_pair.symm]; (try dsimp only [ptsToU8, ptsToU32, ptsToU64]); refine reaches_demote_at (rb.sp - 80#64 + 12#64) 17 (by sep_cancel; exact Entails.rfl)
          (by simp [uA.toList_length]) ?_
        have hparseB := service_id_parse_sym_ok (onExit := onExit) (rb.sp - 80#64 + 12#64) bufB dqAddrB nameB hpl wire hcore
        have hb_pB : (rb.sp - 80#64 + 12#64).toNat + 17 ≤ 2 ^ 64 := by bv_omega
        sym_call hparseB; cases hsB : serviceIdParse uuidTryParse nameB with
        | none =>
          dsimp only [ServiceIdOptOwn]; sym_open_inv as ⟨tailB, _, htailB⟩
          have hsp12_split : ∀ t : List (BitVec 8), t.length = 16 → ptsTo (rb.sp - 80#64 + 12#64) .full (2#8 :: t) = (ptsTo (rb.sp - 80#64 + 12#64) .full [2#8] ∗ ptsTo (rb.sp - 80#64 + 13#64) .full t) := fun t ht => by
            change ptsTo _ .full ([2#8] ++ t) = _; rw [ptsTo_append (by simp [ht])]; simp only [List.length_singleton, BitVec.add_assoc]; (try rfl)
          sep_rw [Entails.of_eq (hsp12_split tailB htailB)]; sym_steps; sep_rw [Entails.of_eq hvecA.symm]; sep_rw [Entails.of_eq hvecB.symm]; (try dsimp only [ptsToU8, ptsToU32, ptsToU64]); refine reaches_demote_at (rb.sp - 80#64 + 13#64) 16 (by sep_cancel; exact Entails.rfl) htailB ?_; refine reaches_demote_at (rb.sp - 80#64 + 12#64) 1 (by sep_cancel; exact Entails.rfl) rfl ?_; refine reaches_merge_uninit (rb.sp - 80#64 + 12#64) (rb.sp - 80#64 + 13#64) 1 16
            (by simp only [BitVec.add_assoc]; rfl) (by decide) (by sep_cancel; exact Entails.rfl) ?_
          stack_frame join (rb.sp - 80#64); sym_stack_free; sym_ret
          refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ padA)); refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ capA)))); refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ bufA)))); refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ padB)); refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ capB)))); refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ bufB)))); (try dsimp only); sep_cancel; all_goals (try repeat' apply And.intro); all_goals ((try assumption); (try rfl); (try omega); (try bv_omega); (try decide))
        | some sidB =>
          rcases sidB with ⟨kB, uB⟩; have hsid_eq : ∀ (b : Bool), ((b, uA) == (b, uB)) = (uA == uB) := fun b => by cases b <;> simp
          dsimp only [ServiceIdOptOwn, ServiceIdAt]; sym_open_inv as ⟨_⟩; cases kB <;> {
            dsimp only [kindByte]; sym_steps; (try (refine step_is_same_ccmp hcode (by sep_cancel; exact Entails.rfl) ?_; rw [Carbon.conditionHolds_EQ_subPState]; sym_steps)); sep_rw [Entails.of_eq hvecA.symm]; sep_rw [Entails.of_eq hvecB.symm]; (try dsimp only [ptsToU8, ptsToU32, ptsToU64]); refine reaches_demote_at (rb.sp - 80#64 + 12#64) 17 (by sep_cancel; exact Entails.rfl)
              (by simp [uB.toList_length]) ?_
            stack_frame join (rb.sp - 80#64); sym_stack_free; (try rw [ccmp_uuid_x0_eq uA uB]); (try simp only [hsid_eq]); sym_ret
            refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ padA)); refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ capA)))); refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ bufA)))); refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ padB)); refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ capB)))); refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ bufB)))); (try dsimp only); sep_cancel; all_goals (try repeat' apply And.intro); all_goals ((try assumption); (try rfl); (try omega); (try bv_omega); (try decide))
          }
      }
theorem identity_key_is_same_account_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (ikAPtr addrAPtr ikBPtr addrBPtr : BitVec 64) (dqIkA dqAddrA dqIkB dqAddrB : Dfrac) (ikA : IdentityKey) (nameA : List (BitVec 8)) (devA : BitVec 32) (ikB : IdentityKey) (nameB : List (BitVec 8)) (devB : BitVec 32) (hpl : ProtocolPlacementCore pl) (wire : ProtocolExtWire onExit pl ctx m) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) : AbiCallOk onExit (pl.symAddr identityKeyIsSameAccountSym) ctx (identityKeyIsSameAccountSpec m.Block ikAPtr addrAPtr ikBPtr addrBPtr dqIkA dqAddrA dqIkB dqAddrB ikA nameA devA ikB nameB devB) := by
  rw [show pl.symAddr identityKeyIsSameAccountSym = _ from hpl.sym_00]; exact identity_key_is_same_account_atom_ok ikAPtr addrAPtr ikBPtr addrBPtr
    dqIkA dqAddrA dqIkB dqAddrB ikA nameA devA ikB nameB devB hpl wire hcore hbb
@[expose] def kemPublicKeyLengthSpec : AbiSpec := { stackNeed := (0), pre := (fun _ => emp), post := (fun _ rb' => ⌜rb'.x0 = 1568#64⌝) }
theorem kemPublicKeyLengthSpec_frameX16 : kemPublicKeyLengthSpec.FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem kemPublicKeyLengthSpec_frameX30 : kemPublicKeyLengthSpec.FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem kem_public_key_length_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hcore : ctx ⊢ ProtocolCoreCtx pl) : AbiCallOk onExit (pl.atomAddr rNvXs4_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_6PublicNtB5_7KeyKind10key_lengthAtom.id) ctx kemPublicKeyLengthSpec := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvXs4_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_6PublicNtB5_7KeyKind10key_lengthAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel); apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [kemPublicKeyLengthSpec]; sym_steps; sym_ret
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
theorem kemKeyPairFromPubPrivSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (physAvail slotsAvail : Nat) : (kemKeyPairFromPubPrivSpec m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs physAvail slotsAvail).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem kemKeyPairFromPubPrivSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (physAvail slotsAvail : Nat) : (kemKeyPairFromPubPrivSpec m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs physAvail slotsAvail).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
attribute [local simp] serviceIdParseSpec_frameX16 serviceIdParseSpec_frameX30 kemKeyPairFromPubPrivSpec_frameX16 kemKeyPairFromPubPrivSpec_frameX30
private theorem uninit_48_err24 {p : BitVec 64} : ptsToUninit p 48 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 24) := by rw [ptsToUninit_add (addr := p) (m := 16) (n := 32) (by decide), ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 24) (by decide)]; simp only [BitVec.add_assoc]; rfl
private theorem err_stp_str_spe (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (tag : Nat) (w1 w2 w3 : BitVec 64) (tail24 : List (BitVec 8)) (hp48 : p.toNat + 48 ≤ 2 ^ 64) (htail : tail24.length = 24) (htag : w1 = speTagBaseWord + BitVec.ofNat 64 tag) (hcopy : DefsLayout.isSpeCopyTag tag = true) : (ptsTo p .full (leBytes64 w1 ++ leBytes64 w2) ∗ ptsTo (p + 16#64) .full (leBytes64 w3) ∗ ptsTo (p + 24#64) .full tail24) ⊢ SignalProtocolErrorAnyOwn block p .full := by
  subst htag; dsimp only [SignalProtocolErrorAnyOwn]; refine Entails.trans ?_ (sepExists_intro _ (.copy tag (leBytes64 w2 ++ (leBytes64 w3 ++ tail24)))); dsimp only [SignalProtocolErrorValOwn, ptsToU64]; refine pure_sepConj_intro_left ⟨hp48, hcopy, by simp [Arm64.leBytes64, htail]⟩ ?_
  rw [ptsTo_append (by simp at hp48 ⊢; try bv_omega)]; simp only [len_leBytes64]; rw [ptsTo_append (bs1 := leBytes64 w2) (by simp [Arm64.leBytes64, htail] at hp48 ⊢; try bv_omega)]; simp only [len_leBytes64, BitVec.add_assoc]; rw [ptsTo_append (bs1 := leBytes64 w3) (by simp [Arm64.leBytes64, htail] at hp48 ⊢; try bv_omega)]; simp only [len_leBytes64, BitVec.add_assoc]; sep_cancel
private theorem reaches_pack_err_spe {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp} (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (tag : Nat) (w1 w2 w3 : BitVec 64) (tail24 : List (BitVec 8)) (hp48 : p.toNat + 48 ≤ 2 ^ 64) (htail : tail24.length = 24) (htag : w1 = speTagBaseWord + BitVec.ofNat 64 tag) (hcopy : DefsLayout.isSpeCopyTag tag = true) (hsplit : P ⊢ ptsTo p .full (leBytes64 w1 ++ leBytes64 w2) ∗ ptsTo (p + 16#64) .full (leBytes64 w3) ∗ ptsTo (p + 24#64) .full tail24 ∗ R) (hk : Reaches onExit pc (SignalProtocolErrorAnyOwn block p .full ∗ R) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hsplit (by
    sep_cancel; exact err_stp_str_spe block p tag w1 w2 w3 tail24 hp48 htail htag hcopy)) hk
set_option maxHeartbeats 400000 in
theorem kem_key_pair_from_public_and_private_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr rNvMsi_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_7KeyPair23from_public_and_privateAtom.id) ctx (kemKeyPairFromPubPrivSpec m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMsi_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_7KeyPair23from_public_and_privateAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel); have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel); have v3c := hpl.no_veneers rNvMsi_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_7KeyPair23from_public_and_privateAtom.id 0x3c; have v48 := hpl.no_veneers rNvMsi_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_7KeyPair23from_public_and_privateAtom.id 0x48; have v5c := hpl.no_veneers rNvMsi_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_7KeyPair23from_public_and_privateAtom.id 0x5c; have v7c := hpl.no_veneers rNvMsi_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_7KeyPair23from_public_and_privateAtom.id 0x7c; have v88 := hpl.no_veneers rNvMsi_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_7KeyPair23from_public_and_privateAtom.id 0x88; have va0 := hpl.no_veneers rNvMsi_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_7KeyPair23from_public_and_privateAtom.id 0xa0; have v150 := hpl.no_veneers rNvMsi_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_7KeyPair23from_public_and_privateAtom.id 0x150; have hshim := rt.rust_no_alloc_shim_ok (onExit := onExit) hrt; have halloc1 := rt.rust_alloc_ok m physAvail slotsAvail hrt hm; have halloc2 := rt.rust_alloc_ok m (physAvail - mallocPhysCost 1568) (slotsAvail - mallocSlotsCost 1568) hrt hm; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [kemKeyPairFromPubPrivSpec]; sym_open_inv as ⟨hx8, hx0, hx1, hx2, hx3, hpub63, hpriv63, hsret48, hpub_bnd, hpriv_bnd, hphys, hslots⟩; subst hx8 hx0 hx2; sym_stack_alloc 64; stack_frame split (rb.sp - 64#64) [16, 8, 8, 16, 16]; cases pubBs with
  | nil =>
    dsimp only [kemKeyPairDecode, kemKeyPairHeapAfter, List.head?_nil, Bool.false_and, ↓reduceIte, ResultNeg2AnyErrOwn]; rw [uninit_48_err24]; refine reaches_mat_uninit (rb.x8 + 24#64) 24 (by sep_cancel; exact Entails.rfl) fun tail24 htail24 => ?_; sym_steps; sym_branch hcbz
    · sym_steps; refine reaches_pack_err_spe m.Block rb.x8 7 0x8000000000000007#64 rb.x1 (BitVec.zeroExtend 64 (BitVec.truncate 32 1568#64)) tail24 (by omega) htail24 (by decide) (by decide) (by sep_cancel; exact Entails.rfl) ?_
      stack_frame join (rb.sp - 64#64); sym_stack_free; sym_ret
    · exfalso; simp [hx1] at hcbz
  | cons b0 ek =>
    have hx1_ne0 : BitVec.ofNat 64 (b0 :: ek).length ≠ 0#64 := (by intro heq; have ht := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; simp at ht); have hpub_cons : ptsTo rb.x0 dqPub (b0 :: ek) = (ptsTo rb.x0 dqPub [b0] ∗ ptsTo (rb.x0 + 1#64) dqPub ek) := (by change ptsTo rb.x0 dqPub ([b0] ++ ek) = _; rw [ptsTo_append (by simp at hpub_bnd ⊢; omega)]; rfl); rw [hpub_cons]; by_cases hb0 : b0 = 8#8
    · subst hb0; by_cases hek : ek.length = 1568
      · -- `pubBs` valid (`8#8 :: ek`, `ek.length = 1568`)
        have hpub_ok : ((8#8 :: ek).head? == some 8#8 && (8#8 :: ek).length == 1569) = true := by simp [hek]
        dsimp only [kemKeyPairHeapAfter]; rw [hpub_ok]; simp only [↓reduceIte]; sym_steps; sym_branch hcbz
        · exfalso; simp [hx1] at hcbz; exact hx1_ne0 hcbz
        · sym_steps; sym_branch hne1569
          · exfalso; rw [hx1] at hne1569; simp [hek] at hne1569
          · sym_steps; sym_call hshim; sym_steps
            have hpure_a1 : 1 ≤ (1568#64 : BitVec 64).toNat ∧ (1568#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧ (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (1568#64 : BitVec 64).toNat ∧ mallocPhysCost (1568#64 : BitVec 64).toNat ≤ physAvail ∧ mallocSlotsCost (1568#64 : BitVec 64).toNat ≤ slotsAvail :=
              ⟨by decide, by decide, by decide, by decide, by change mallocPhysCost 1568 ≤ physAvail; omega, by change mallocSlotsCost 1568 ≤ slotsAvail; omega⟩
            sym_call halloc1; sym_open_inv as ⟨hek_ne, _, _, hek_bnd⟩
            let ekPtr := wit_of_ne hek_ne
            sym_branch hoom1
            · exfalso; simp [hek_ne] at hoom1
            · have h1568n : (BitVec.zeroExtend 64 (BitVec.truncate 32 1568#64)).toNat = 1568 := rfl; (try rw [h1568n] at hek_bnd); (try rw [h1568n])
              have hek_bnd' : ekPtr.toNat + 1568 ≤ 2 ^ 64 := by dsimp [ekPtr, wit_of_ne]; omega
              sym_steps; have hmc1 : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqPub ek) := AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqPub ek rt.placement.sym_memcpy)
              have hmc1_l1 : ek.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 1568#64)).toNat := by rw [h1568n]; exact hek
              have hmc1_l2 : ekPtr.toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 1568#64)).toNat ≤ 2 ^ 64 := by rw [h1568n]; exact hek_bnd'
              have hmc1_l3 : (rb.x0 + 1#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 1568#64)).toNat ≤ 2 ^ 64 := by rw [h1568n]; simp [hek] at hpub_bnd; bv_omega
              sym_call hmc1; sym_open_inv as ⟨hmc1_ret⟩; cases privBs with
              | nil =>
                have hdec : kemKeyPairDecode (8#8 :: ek) [] = none := by simp [kemKeyPairDecode]
                have hpriv_nil : (([] : List (BitVec 8)).head? == some 8#8 && ([] : List (BitVec 8)).length == 3169) = false := rfl
                rw [hdec, hpriv_nil]; dsimp only [Bool.false_eq_true, ↓reduceIte, ResultNeg2AnyErrOwn]; rw [uninit_48_err24]; refine reaches_mat_uninit (rb.x8 + 24#64) 24 (by sep_cancel; exact Entails.rfl) fun tail24 htail24 => ?_; sym_branch hcbz2
                · sym_steps; refine reaches_pack_err_spe m.Block rb.x8 7 0x8000000000000007#64 rb.x3 (BitVec.zeroExtend 64 (BitVec.truncate 32 3168#64)) tail24 (by omega) htail24 (by decide) (by decide) (by sep_cancel; exact Entails.rfl) ?_
                  refine reaches_demote_at ekPtr 1568 (by sep_cancel; exact Entails.rfl) hek ?_; stack_frame join (rb.sp - 64#64); sym_stack_free; have hdealloc := rt.rust_dealloc_block_ok (onExit := onExit) m ekPtr 1568
                    (physAvail - mallocPhysCost 1568) (slotsAvail - mallocSlotsCost 1568) hrt hm
                  have hpure_d : ekPtr = ekPtr ∧ ekPtr ≠ 0#64 := ⟨rfl, hek_ne⟩; sym_call hdealloc
                · exfalso; simp [hx3] at hcbz2
              | cons c0 dk =>
                have hx3_ne0 : BitVec.ofNat 64 (c0 :: dk).length ≠ 0#64 := (by intro heq; have ht := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; simp at ht); have hpriv_cons : ptsTo rb.x2 dqPriv (c0 :: dk) = (ptsTo rb.x2 dqPriv [c0] ∗ ptsTo (rb.x2 + 1#64) dqPriv dk) := (by change ptsTo rb.x2 dqPriv ([c0] ++ dk) = _; rw [ptsTo_append (by simp at hpriv_bnd ⊢; omega)]; rfl); rw [hpriv_cons]; by_cases hc0 : c0 = 8#8
                · subst hc0; by_cases hdk : dk.length = 3168
                  · -- Both valid -> `some (ek, dk)`
                    have hdec : kemKeyPairDecode (8#8 :: ek) (8#8 :: dk) = some (ek, dk) := (by simp [kemKeyPairDecode, hek, hdk])
                    have hpriv_ok : ((8#8 :: dk).head? == some 8#8 && (8#8 :: dk).length == 3169) = true := by simp [hdk]
                    rw [hdec, hpriv_ok]; dsimp only [↓reduceIte, ResultNeg2AnyErrOwn, KemKeyPairOwn]; rw [ptsToUninit_add (addr := rb.x8) (m := 40) (n := 8) (by decide), ptsToUninit_add (addr := rb.x8) (m := 16) (n := 24) (by decide), ptsToUninit_add (addr := rb.x8 + 16#64) (m := 16) (n := 8) (by decide)]; simp only [BitVec.add_assoc]; refine reaches_mat_uninit (rb.x8 + 40#64) 8 (by sep_cancel; exact Entails.rfl) fun pad8 hpad8 => ?_; sym_branch hcbz2
                    · exfalso; simp [hx3] at hcbz2; exact hx3_ne0 hcbz2
                    · sym_steps; sym_branch hne3169
                      · exfalso; rw [hx3] at hne3169; simp [hdk] at hne3169
                      · sym_call hshim; sym_steps
                        have hpure_a2 : 1 ≤ (3168#64 : BitVec 64).toNat ∧ (3168#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧ (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (3168#64 : BitVec 64).toNat ∧ mallocPhysCost (3168#64 : BitVec 64).toNat ≤ physAvail - mallocPhysCost 1568 ∧ mallocSlotsCost (3168#64 : BitVec 64).toNat ≤ slotsAvail - mallocSlotsCost 1568 :=
                          ⟨by decide, by decide, by decide, by decide, by change mallocPhysCost 3168 ≤ _; omega, by change mallocSlotsCost 3168 ≤ _; omega⟩
                        sym_call halloc2; sym_open_inv as ⟨hdk_ne, _, _, hdk_bnd⟩
                        let dkPtr := wit_of_ne hdk_ne
                        sym_branch hoom2
                        · exfalso; simp [hdk_ne] at hoom2
                        · have h3168n : (BitVec.zeroExtend 64 (BitVec.truncate 32 3168#64)).toNat = 3168 := rfl; (try rw [h3168n] at hdk_bnd); (try rw [h3168n])
                          have hdk_bnd' : dkPtr.toNat + 3168 ≤ 2 ^ 64 := by dsimp [dkPtr, wit_of_ne]; omega
                          sym_steps; have hmc2 : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqPriv dk) := AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqPriv dk rt.placement.sym_memcpy)
                          have hmc2_l1 : dk.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 3168#64)).toNat := by rw [h3168n]; exact hdk
                          have hmc2_l2 : dkPtr.toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 3168#64)).toNat ≤ 2 ^ 64 := by rw [h3168n]; exact hdk_bnd'
                          have hmc2_l3 : (rb.x2 + 1#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 3168#64)).toNat ≤ 2 ^ 64 := by rw [h3168n]; simp [hdk] at hpriv_bnd; bv_omega
                          sym_call hmc2; sym_open_inv as ⟨hmc2_ret⟩; sym_steps; have h1568w : BitVec.zeroExtend 64 (BitVec.truncate 32 1568#64) = 1568#64 := rfl; have h3168w : BitVec.zeroExtend 64 (BitVec.truncate 32 3168#64) = 3168#64 := rfl; rw [h1568w, h3168w]; have hstp0 : ptsTo rb.x8 .full (leBytes64 resultOkNeg2Word ++ leBytes64 ekPtr) = (ptsToU64 rb.x8 .full resultOkNeg2Word ∗ ptsToU64 (rb.x8 + 8#64) .full ekPtr) := (by rw [ptsTo_append (by simp at hsret48 ⊢; try bv_omega)]; simp only [len_leBytes64]; rfl); have hstp16 : ptsTo (rb.x8 + 16#64) .full (leBytes64 1568#64 ++ leBytes64 dkPtr) = (ptsToU64 (rb.x8 + 16#64) .full 1568#64 ∗ ptsToU64 (rb.x8 + 24#64) .full dkPtr) := (by rw [ptsTo_append (by simp at hsret48 ⊢; try bv_omega)]; simp only [len_leBytes64, BitVec.add_assoc]; rfl); sep_rw [Entails.of_eq hstp0]; sep_rw [Entails.of_eq hstp16]; sep_rw [Entails.of_eq hpub_cons.symm]; sep_rw [Entails.of_eq hpriv_cons.symm]; stack_frame join (rb.sp - 64#64); sym_stack_free; dsimp only [RustBoxSliceOwn, ptsToU64]; simp only [hek, hdk, show ¬(1568 = 0) by decide, show ¬(3168 = 0) by decide, ↓reduceIte]
                          sym_ret
                          refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine Entails.trans ?_ (sepExists_intro _ pad8); sep_cancel
                          · exact ⟨by omega, trivial, hpad8⟩
                          · exact ⟨by bv_omega, trivial, trivial⟩
                          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ ekPtr)); refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ dkPtr)); (try dsimp only); (try simp only [BitVec.add_assoc]); sep_cancel; all_goals (try repeat' apply And.intro); all_goals ((try assumption); (try exact hek_ne); (try exact hdk_ne); (try exact hek_bnd'); (try exact hdk_bnd'); (try rfl); (try omega); (try bv_omega); (try decide))
                  · -- `privBs` bad length -> dealloc `ek`
                    have hdec : kemKeyPairDecode (8#8 :: ek) (8#8 :: dk) = none := by simp [kemKeyPairDecode, hdk]
                    have hpriv_f : ((8#8 :: dk).head? == some 8#8 && (8#8 :: dk).length == 3169) = false := by simp [hdk]
                    rw [hdec, hpriv_f]; dsimp only [Bool.false_eq_true, ↓reduceIte, ResultNeg2AnyErrOwn]; rw [uninit_48_err24]; refine reaches_mat_uninit (rb.x8 + 24#64) 24 (by sep_cancel; exact Entails.rfl) fun tail24 htail24 => ?_; sym_branch hcbz2
                    · exfalso; simp [hx3] at hcbz2; exact hx3_ne0 hcbz2
                    · sym_steps; sym_branch hne3169
                      · sym_steps; refine reaches_pack_err_spe m.Block rb.x8 33 0x8000000000000021#64 rb.x3 (BitVec.zeroExtend 64 (BitVec.truncate 32 3168#64)) tail24 (by omega) htail24 (by decide) (by decide) (by sep_cancel; exact Entails.rfl) ?_
                        refine reaches_demote_at ekPtr 1568 (by sep_cancel; exact Entails.rfl) hek ?_; stack_frame join (rb.sp - 64#64); sym_stack_free; have hdealloc := rt.rust_dealloc_block_ok (onExit := onExit) m ekPtr 1568
                          (physAvail - mallocPhysCost 1568) (slotsAvail - mallocSlotsCost 1568) hrt hm
                        have hpure_d : ekPtr = ekPtr ∧ ekPtr ≠ 0#64 := ⟨rfl, hek_ne⟩; sym_call hdealloc
                      · exfalso; rw [hx3] at hne3169; simp only [bne_eq_false_iff_eq] at hne3169
                        have ht := congrArg BitVec.toNat hne3169; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; apply hdk; simp at ht; omega
                · -- `privBs` bad key type -> dealloc `ek`
                  have hdec : kemKeyPairDecode (8#8 :: ek) (c0 :: dk) = none := by simp [kemKeyPairDecode, hc0]
                  have hpriv_f : ((c0 :: dk).head? == some 8#8 && (c0 :: dk).length == 3169) = false := by simp [hc0]
                  rw [hdec, hpriv_f]; dsimp only [Bool.false_eq_true, ↓reduceIte, ResultNeg2AnyErrOwn]; rw [uninit_48_err24]; refine reaches_mat_uninit (rb.x8 + 24#64) 24 (by sep_cancel; exact Entails.rfl) fun tail24 htail24 => ?_; sym_branch hcbz2
                  · exfalso; simp [hx3] at hcbz2; exact hx3_ne0 hcbz2
                  · sym_steps; sym_branch hnec8
                    · sym_steps; refine reaches_pack_err_spe m.Block rb.x8 31 0x800000000000001f#64 (BitVec.zeroExtend 64 c0) (BitVec.zeroExtend 64 (BitVec.truncate 32 3168#64)) tail24 (by omega) htail24 (by decide) (by decide) (by sep_cancel; exact Entails.rfl) ?_
                      refine reaches_demote_at ekPtr 1568 (by sep_cancel; exact Entails.rfl) hek ?_; stack_frame join (rb.sp - 64#64); sym_stack_free; have hdealloc := rt.rust_dealloc_block_ok (onExit := onExit) m ekPtr 1568
                        (physAvail - mallocPhysCost 1568) (slotsAvail - mallocSlotsCost 1568) hrt hm
                      have hpure_d : ekPtr = ekPtr ∧ ekPtr ≠ 0#64 := ⟨rfl, hek_ne⟩; sym_call hdealloc
                    · exfalso; simp only [bne_eq_false_iff_eq] at hnec8
                      apply hc0; have htr := congrArg (BitVec.truncate 8) hnec8; rw [zext64_trunc8] at htr; exact htr
      · -- `pubBs` bad length
        have hdec : kemKeyPairDecode (8#8 :: ek) privBs = none := by simp [kemKeyPairDecode, hek]
        have hpub_f : ((8#8 :: ek).head? == some 8#8 && (8#8 :: ek).length == 1569) = false := by simp [hek]
        rw [hdec]; dsimp only [kemKeyPairHeapAfter]; rw [hpub_f]; dsimp only [Bool.false_eq_true, ↓reduceIte, ResultNeg2AnyErrOwn]; rw [uninit_48_err24]; refine reaches_mat_uninit (rb.x8 + 24#64) 24 (by sep_cancel; exact Entails.rfl) fun tail24 htail24 => ?_; sym_steps; sym_branch hcbz
        · exfalso; simp [hx1] at hcbz; exact hx1_ne0 hcbz
        · sym_steps; sym_branch hne1569
          · sym_steps; refine reaches_pack_err_spe m.Block rb.x8 33 0x8000000000000021#64 rb.x1 (BitVec.zeroExtend 64 (BitVec.truncate 32 1568#64)) tail24 (by omega) htail24 (by decide) (by decide) (by sep_cancel; exact Entails.rfl) ?_
            sep_rw [Entails.of_eq hpub_cons.symm]; stack_frame join (rb.sp - 64#64); sym_stack_free; sym_ret
          · exfalso; rw [hx1] at hne1569; simp only [bne_eq_false_iff_eq] at hne1569
            have ht := congrArg BitVec.toNat hne1569; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; apply hek; simp at ht; omega
    · -- `pubBs` bad key type
      have hdec : kemKeyPairDecode (b0 :: ek) privBs = none := by simp [kemKeyPairDecode, hb0]
      have hpub_f : ((b0 :: ek).head? == some 8#8 && (b0 :: ek).length == 1569) = false := by simp [hb0]
      rw [hdec]; dsimp only [kemKeyPairHeapAfter]; rw [hpub_f]; dsimp only [Bool.false_eq_true, ↓reduceIte, ResultNeg2AnyErrOwn]; rw [uninit_48_err24]; refine reaches_mat_uninit (rb.x8 + 24#64) 24 (by sep_cancel; exact Entails.rfl) fun tail24 htail24 => ?_; sym_steps; sym_branch hcbz
      · exfalso; simp [hx1] at hcbz; exact hx1_ne0 hcbz
      · sym_steps; sym_branch hneb8
        · sym_steps; refine reaches_pack_err_spe m.Block rb.x8 31 0x800000000000001f#64 (BitVec.zeroExtend 64 b0) (BitVec.zeroExtend 64 (BitVec.truncate 32 1568#64)) tail24 (by omega) htail24 (by decide) (by decide) (by sep_cancel; exact Entails.rfl) ?_
          sep_rw [Entails.of_eq hpub_cons.symm]; stack_frame join (rb.sp - 64#64); sym_stack_free; sym_ret
        · exfalso; simp only [bne_eq_false_iff_eq] at hneb8
          apply hb0; have htr := congrArg (BitVec.truncate 8) hneb8; rw [zext64_trunc8] at htr; exact htr
theorem kem_key_pair_from_public_and_private_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr kemKeyPairFromPubPrivSym) ctx (kemKeyPairFromPubPrivSpec m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs physAvail slotsAvail) := by
  rw [show pl.symAddr kemKeyPairFromPubPrivSym = _ from hpl.sym_47]; exact kem_key_pair_from_public_and_private_atom_ok m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs
    physAvail slotsAvail hpl rt hcore hrt hm
theorem kem_key_pair_serde_from_public_and_private_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr rNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtB9_3kem7KeyPairNtB5_12KeyPairSerde23from_public_and_privateAtom.id) ctx (kemKeyPairFromPubPrivSpec m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtB9_3kem7KeyPairNtB5_12KeyPairSerde23from_public_and_privateAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel); have v0 := hpl.no_veneers rNvXs6_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtB9_3kem7KeyPairNtB5_12KeyPairSerde23from_public_and_privateAtom.id 0x0; have hcallee := kem_key_pair_from_public_and_private_sym_ok m sretPtr pubPtr privPtr
    dqPub dqPriv pubBs privBs physAvail slotsAvail hpl rt hcore hrt hm
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [kemKeyPairFromPubPrivSpec]; sym_open_inv as ⟨hx8, hx0, hx1, hx2, hx3, hpub63, hpriv63, hsret48, hpub_bnd, hpriv_bnd, hphys, hslots⟩; sym_call hcallee
theorem kem_key_pair_serde_from_public_and_private_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr pubPtr privPtr : BitVec 64) (dqPub dqPriv : Dfrac) (pubBs privBs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr kemKeyPairSerdeFromPubPrivSym) ctx (kemKeyPairFromPubPrivSpec m sretPtr pubPtr privPtr dqPub dqPriv pubBs privBs physAvail slotsAvail) := by
  rw [show pl.symAddr kemKeyPairSerdeFromPubPrivSym = _ from hpl.sym_59]; exact kem_key_pair_serde_from_public_and_private_atom_ok m sretPtr pubPtr privPtr dqPub dqPriv
    pubBs privBs physAvail slotsAvail hpl rt hcore hrt hm
@[expose] def kemCiphertextSerializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (dq : Dfrac) (ct : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec := { stackNeed := (48 + m.mallocStackNeed), pre := (fun rb => ⌜rb.x0 = selfPtr ∧ ct.length = 1568 ∧ mallocPhysCost 1569 ≤ physAvail ∧ mallocSlotsCost 1569 ≤ slotsAvail⌝ ∗ RustBoxSliceOwn m.Block selfPtr dq ct ∗ m.Heap physAvail slotsAvail), post := (fun _ rb' => RustBoxSliceOwn m.Block selfPtr dq ct ∗ BoxSliceRegsOwn m.Block rb'.x0 rb'.x1 (8#8 :: ct) ∗ m.Heap (physAvail - mallocPhysCost 1569) (slotsAvail - mallocSlotsCost 1569)) }
theorem kemCiphertextSerializeSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (dq : Dfrac) (ct : List (BitVec 8)) (physAvail slotsAvail : Nat) : (kemCiphertextSerializeSpec m selfPtr dq ct physAvail slotsAvail).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem kemCiphertextSerializeSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (dq : Dfrac) (ct : List (BitVec 8)) (physAvail slotsAvail : Nat) : (kemCiphertextSerializeSpec m selfPtr dq ct physAvail slotsAvail).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem kem_ciphertext_serialize_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (dq : Dfrac) (ct : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr rNvMsj_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_10Ciphertext9serializeAtom.id) ctx (kemCiphertextSerializeSpec m selfPtr dq ct physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvMsj_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_10Ciphertext9serializeAtom pl := Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel); have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel); have v34 := hpl.no_veneers rNvMsj_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_10Ciphertext9serializeAtom.id 0x34; have v44 := hpl.no_veneers rNvMsj_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_10Ciphertext9serializeAtom.id 0x44; have v68 := hpl.no_veneers rNvMsj_NtCsaH01afIOROt_18libsignal_protocol3kemNtB5_10Ciphertext9serializeAtom.id 0x68; have hshim := rt.rust_no_alloc_shim_ok (onExit := onExit) hrt; have halloc := rt.rust_alloc_ok m physAvail slotsAvail hrt hm; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [kemCiphertextSerializeSpec, RustBoxSliceOwn]; sym_open_inv as ⟨inBufPtr, hx0, hct_len, hphys, hslots, hself16, _, hbuf_ne, hbuf_bnd⟩; subst hx0; simp only [hct_len, show ¬(1568 = 0) by decide, ↓reduceIte] at hbuf_bnd ⊢
  sym_stack_alloc 48; stack_frame split (rb.sp - 48#64) [16, 16, 16]; sym_steps; sym_call hshim; sym_steps
  have hpure_a : 1 ≤ (1569#64 : BitVec 64).toNat ∧ (1569#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧ (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (1569#64 : BitVec 64).toNat ∧ mallocPhysCost (1569#64 : BitVec 64).toNat ≤ physAvail ∧ mallocSlotsCost (1569#64 : BitVec 64).toNat ≤ slotsAvail :=
    ⟨by decide, by decide, by decide, by decide, hphys, hslots⟩
  sym_call halloc; sym_open_inv as ⟨hout_ne, _, _, hout_bnd⟩
  let outPtr := wit_of_ne hout_ne
  sym_branch hoom
  · exfalso; simp [hout_ne] at hoom
  · have h1569n : (1569#64 : BitVec 64).toNat = 1569 := rfl; (try rw [h1569n] at hout_bnd); (try rw [h1569n])
    have hout_bnd' : outPtr.toNat + 1569 ≤ 2 ^ 64 := by dsimp [outPtr, wit_of_ne]; omega
    rw [ptsToUninit_add (m := 1) (n := 1568) (by decide)]; sym_steps; have hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq ct) := AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq ct rt.placement.sym_memcpy); have hmc_l1 : ct.length = (1568#64 : BitVec 64).toNat := hct_len
    have hmc_l2 : (outPtr + 1#64).toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 := by change (outPtr + 1#64).toNat + 1568 ≤ 2 ^ 64; bv_omega
    have hmc_l3 : inBufPtr.toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 := by change inBufPtr.toNat + 1568 ≤ 2 ^ 64; omega
    sym_call hmc; sym_open_inv as ⟨_⟩; sym_steps; have h8b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) = 8#8 := rfl; rw [h8b]
    have hjoin1569 : ∀ p : BitVec 64, p.toNat + 1569 ≤ 2 ^ 64 → (ptsTo p .full [8#8] ∗ ptsTo (p + 1#64) .full ct) = ptsTo p .full (8#8 :: ct) := fun p hp => by
      change _ = ptsTo p .full ([8#8] ++ ct); rw [ptsTo_append (by simp [hct_len] at hp ⊢)]; simp only [List.length_singleton]
    sep_rw [Entails.of_eq (hjoin1569 outPtr hout_bnd')]; stack_frame join (rb.sp - 48#64); sym_stack_free; dsimp only [BoxSliceRegsOwn]; simp only [List.length_cons, hct_len, show ¬(1568 + 1 = 0) by decide, ↓reduceIte]
    sym_ret
    refine Entails.trans ?_ (Carbon.bupd_intro _); sep_cancel; refine Entails.trans ?_ (sepExists_intro _ inBufPtr); (try dsimp only); sep_cancel; all_goals (try repeat' apply And.intro); all_goals ((try assumption); (try exact hek_ne); (try exact hdk_ne); (try exact hout_ne); (try exact hout_bnd'); (try rfl); (try omega); (try bv_omega); (try decide))
theorem kem_ciphertext_serialize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (dq : Dfrac) (ct : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr kemCiphertextSerializeSym) ctx (kemCiphertextSerializeSpec m selfPtr dq ct physAvail slotsAvail) := by rw [show pl.symAddr kemCiphertextSerializeSym = _ from hpl.sym_48]; exact kem_ciphertext_serialize_atom_ok m selfPtr dq ct physAvail slotsAvail hpl rt hcore hrt hm
end LibsignalBinary.Proofs.Protocol.CoreKeysAddr
