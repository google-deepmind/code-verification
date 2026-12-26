/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys3a -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.RatchetKeys2
import GeneratedLean.VDec.ProtoV5MsgKeyGenDecomp

/-! # `MessageKeyGenerator::generate_keys` ProofLib V5 Proof (`Protocol.RatchetKeys3`) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.RatchetKeys3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent Entails Reaches emp ptsTo
  ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add pers_dup sepExists_intro
  pure_sepConj_elim_left sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs)
open AtomSep.ABI.V2 (CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noVeneers fnSpecAt_of_abiCallOk)
open ProofLib.V4 (AllocaId CallConv CallConvId SymId Val V4CallSpec)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx arm64V4Arch callConvToCallSig? readCallConvArgs
  readCallConvRets FrameChunksAbLayout frameChunksAb aapcs64CallConv arm64AtomBridge_abiLowerSoundTermNoTpidrWith)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg MidBlockCtx midAllocaRes midAllocaRes_singleton)
open ProofLib.Arm64.V5 (Arm64ExtSound arm64ExtSound_empty arm64ExtSound_withCall
  Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_ctx)
open CryptoGames.HKDF (Salt hkdf hkdfExtract hkdfExpand whisperMessageKeys deriveMessageKeys)
open CryptoGames.LibsignalSession (ShaCompress MessageKeyGenerator)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memsetUninitSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCryptoCtx ProtocolRatchetPqxdhCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolMkgGenCtx protocolRatchetPqxdhCtx_to_mkgGen)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own OptVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (hkdfExpandMultiInfoSpec)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (hmacSha256Bytes hmacSha256Bytes_length HmacSha256At)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (hkdfExtractRawBytes hkdfExtractRawBytes_eq_hkdfExtract
  HkdfSaltRegs HkdfSaltMem hkdfExtractSpec hkdf_extract_atom_ok)
open LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand (hkdf_expand_multi_info_atom_ok)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (mkgGenerateKeysAtom mkgGenerateKeysSym
  messageKeyGenGenerateKeysSym MessageKeyGeneratorOwn MessageKeysAt
  keyToBytes32_bytesToKey32_of_len32 blockToBytesLE_bytesToBlock_of_len16)
open LibsignalBinary.Proofs.Protocol.RatchetKeys2 (dealloc_no_refund_ok ptsTo_bytes32_split16 ptsTo_split144_u128)
open LibsignalBinary.Proofs.Protocol.RatchetKeys3a (messageKeyGenGenerateKeysCallSpec
  messageKeyGenGenerateKeysCallSpec_frameX16 messageKeyGenGenerateKeysCallSpec_frameX30)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_175AtomId
  rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId
  rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId
  rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtomId)
open GeneratedLean.VDec.ProtoV5MsgKeyGenDecomp (protoMsgKeyGen_cc protoMsgKeyGen_ccTable
  protoMsgKeyGen_hints protoMsgKeyGen_l1 protoMsgKeyGen_atom_ok protoMsgKeyGen_no_tpidr)

export LibsignalBinary.Proofs.Protocol.RatchetKeys3a (messageKeyGenGenerateKeysCallSpec
  messageKeyGenGenerateKeysCallSpec_frameX16 messageKeyGenGenerateKeysCallSpec_frameX30)

private theorem intro_ro_whisperMessageKeys {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hmkg : ctx ⊢ ProtocolMkgGenCtx pl) :
    ctx ⊢ ctx ∗ (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom.id).toNat + 18 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom.id) .discarded whisperMessageKeys) := by
  let a := lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom
  have hro : ctx ⊢ RODataAtomLoaded a pl := Entails.trans hmkg (by unfold ProtocolMkgGenCtx; sep_cancel)
  have hpure : RODataAtomLoaded a pl ⊢ ⌜(pl.atomAddr a.id).toNat + 18 ≤ 2 ^ 64⌝ :=
    Entails.trans (roDataAtomLoaded_bounds a pl) (by rw [← AtomSep.sepConj_emp ⌜_⌝]; exact pure_sepConj_elim_left fun ⟨_, hb⟩ => by rw [pure_eq_emp (by have : a.size = 18 := rfl; omega)]; exact Entails.rfl)
  have hpts : RODataAtomLoaded a pl ⊢ ptsTo (pl.atomAddr a.id) .discarded whisperMessageKeys := by
    rw [show whisperMessageKeys = a.bytes by decide]; exact roDataAtomLoaded_noRelocs (atom := a) (pl := pl) rfl rfl
  exact Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro (Entails.trans (AtomSep.assert_pure_left hpure) (sepConj_mono_right _ hpts))))

private theorem hkdfExpand_length_80 (F : ShaCompress) (prk info : List (BitVec 8)) :
    (hkdfExpand F prk info 80).length = 80 := by
  unfold hkdfExpand
  have hfl : (CryptoGames.HKDF.hkdfBlocks F prk info 3).flatten.length = 96 := by simp [CryptoGames.HKDF.hkdfBlocks]
  rw [show (80 + 31) / 32 = 3 by decide, List.length_take, hfl]; omega

private theorem cap_add1_ne_zero {cap : Nat} (h63 : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 1#64 == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro heq; rw [beq_iff_eq] at heq
  have := congrArg BitVec.toNat heq; bv_omega

private def pts128Row (a : BitVec 64) : List (BitVec 128) → SepProp
  | [] => emp
  | w :: ws => ptsToU128 a .full w ∗ pts128Row (a + 16#64) ws

private theorem pts128Row_bupd (a : BitVec 64) (ws : List (BitVec 128)) (h : 16 * ws.length ≤ 2 ^ 64 := by simp) :
    pts128Row a ws ⊢ |==> ptsToUninit a (16 * ws.length) := by
  induction ws generalizing a with
  | nil => simp only [pts128Row, List.length_nil, Nat.mul_zero, AtomSep.ptsToUninit_zero]; exact AtomSep.bupd_intro _
  | cons w ws ih =>
    dsimp only [pts128Row, ptsToU128]; simp only [List.length_cons, Nat.mul_succ] at h ⊢
    sep_rw [AtomSep.ptsTo_uninit_of_full a (leBytes128 w), ih (a + 16#64) (by omega)]
    rw [AtomSep.Pure.leBytes128_length, Nat.add_comm, ptsToUninit_add (addr := a) (m := 16) (n := 16 * ws.length) (by omega)]
    exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)

private theorem pts128Row_append (a : BitVec 64) : ∀ xs ys : List (BitVec 128),
    pts128Row a (xs ++ ys) = (pts128Row a xs ∗ pts128Row (a + BitVec.ofNat 64 (16 * xs.length)) ys)
  | [], ys => by simp [pts128Row]
  | x :: xs, ys => by
    simp only [List.cons_append, pts128Row, List.length_cons, Nat.mul_succ, pts128Row_append (a + 16#64) xs ys]
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) + BitVec.ofNat 64 (16 * xs.length) = BitVec.ofNat 64 (16 * xs.length + 16) by bv_omega]
    exact (AtomSep.sepConj_assoc _ _ _).symm

private theorem ptsTo_split144_row (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 144) :
    ptsTo p .full bs = pts128Row p
      [word128OfBytesLE bs 0, word128OfBytesLE bs 16, word128OfBytesLE bs 32,
       word128OfBytesLE bs 48, word128OfBytesLE bs 64, word128OfBytesLE bs 80,
       word128OfBytesLE bs 96, word128OfBytesLE bs 112, word128OfBytesLE bs 128] := by
  rw [ptsTo_split144_u128 p bs h]; dsimp only [pts128Row]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp]

private theorem ptsTo_okm80_split (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 80) :
    ptsTo p .full bs = pts128Row p
      [word128OfBytesLE (bs.take 32) 0, word128OfBytesLE (bs.take 32) 16,
       word128OfBytesLE ((bs.drop 32).take 32) 0, word128OfBytesLE ((bs.drop 32).take 32) 16,
       word128OfBytesLE ((bs.drop 64).take 16) 0] := by
  have hc32 : (bs.take 32).length = 32 := by simp [h]
  have hm32 : ((bs.drop 32).take 32).length = 32 := by simp [h]
  have hiv16 : ((bs.drop 64).take 16).length = 16 := by simp [h]
  have hspl : bs = bs.take 32 ++ ((bs.drop 32).take 32 ++ (bs.drop 64).take 16) := by
    rw [List.take_of_length_le (by simp [h] : (bs.drop 64).length ≤ 16),
      show (bs.drop 32).take 32 ++ bs.drop 64 = bs.drop 32 by conv_rhs => rw [← List.take_append_drop 32 (bs.drop 32), List.drop_drop]]
    exact (List.take_append_drop 32 bs).symm
  have hiv : (bs.drop 64).take 16 = leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by omega : ((bs.drop 64).take 16).length ≤ 16)]
  conv_lhs => rw [hspl, ptsTo_append (by simp [hc32, hm32, hiv16]), hc32, ptsTo_append (by simp [hm32, hiv16]), hm32]
  rw [ptsTo_bytes32_split16 p _ hc32, ptsTo_bytes32_split16 (p + 32#64) _ hm32]
  conv_lhs => rw [hiv]
  dsimp only [pts128Row]; simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU128, AtomSep.sepConj_emp]; sep_perm

private theorem ptsTo_bytes32_split8_8_16 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo p .full bs = (ptsTo p .full (leBytes64 (word64OfBytesLE bs 0)) ∗
      ptsTo (p + 8#64) .full (leBytes64 (word64OfBytesLE bs 8)) ∗ ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) := by
  have h0 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  have h8 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 8) (by omega)
  have h16 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)
  simp only [List.drop_zero] at h0
  have hspl : bs = leBytes64 (word64OfBytesLE bs 0) ++ (leBytes64 (word64OfBytesLE bs 8) ++ leBytes128 (word128OfBytesLE bs 16)) := by
    rw [h0, h8, h16, List.take_of_length_le (by simp [h] : (bs.drop 16).length ≤ 16),
      show (bs.drop 8).take 8 ++ bs.drop 16 = bs.drop 8 by conv_rhs => rw [← List.take_append_drop 8 (bs.drop 8), List.drop_drop]]
    exact (List.take_append_drop 8 bs).symm
  conv_lhs => rw [hspl, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_u64_pair_to_u128 (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) ⊢
    ptsToU128 p .full (word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0) := by
  dsimp only [ptsToU64, ptsToU128]
  have hlen : (leBytes64 a ++ leBytes64 b).length = 16 := by simp
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega), ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]
  exact Entails.rfl

/-- `AbiSpec` for `MessageKeyGenerator::generate_keys` when `pqKeyOpt` is `Some(vec![])`
(`some []`, which HKDF-Extracts identically to `salt = none`, DEV-SPQR2). -/
@[expose] def messageKeyGenGenerateKeysSomeNilCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = mkgPtr ∧ rb.x1 = optKeyPtr ∧ rb.x8 = sretPtr ∧
      optKeyPtr.toNat % 8 = 0 ∧ optKeyPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 0x54 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 0x54 ∗ MessageKeyGeneratorOwn block mkgPtr .full mkg ∗
    OptVecU8Own block optKeyPtr .full (some []) ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat, ⌜physAvail ≤ physAfter ∧ slotsAvail ≤ slotsAfter⌝ ∗
      MessageKeysAt sretPtr .full (mkg.generateKeys F none) ∗
      ptsToUninit mkgPtr 0x58 ∗ ptsToUninit optKeyPtr 24 ∗ heap physAfter slotsAfter

private def mkgGenCoreSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator)
    (saltOpt : Option (List (BitVec 8))) (saltOut : Salt) (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = mkgPtr ∧ rb.x1 = optKeyPtr ∧ rb.x8 = sretPtr ∧
      optKeyPtr.toNat % 8 = 0 ∧ optKeyPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 0x54 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 0x54 ∗ MessageKeyGeneratorOwn block mkgPtr .full mkg ∗
    OptVecU8Own block optKeyPtr .full saltOpt ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat, ⌜physAvail ≤ physAfter ∧ slotsAvail ≤ slotsAfter⌝ ∗
      MessageKeysAt sretPtr .full (mkg.generateKeys F saltOut) ∗
      ptsToUninit mkgPtr 0x58 ∗ ptsToUninit optKeyPtr 24 ∗ heap physAfter slotsAfter

attribute [local irreducible] hmacSha256Bytes hkdfExtractRawBytes hkdfExpand

private def SaltSpec (saltOpt : Option (List (BitVec 8))) (saltOut : Salt) : Prop :=
  (saltOpt = none ∧ saltOut = none) ∨ (saltOpt = some [] ∧ saltOut = none) ∨
  (∃ s32 : List.Vector (BitVec 8) 32, saltOpt = some s32.toList ∧ saltOut = some s32)

private def SaltDropOk (block : BitVec 64 → Nat → SepProp) (optW0 optW1 : BitVec 64) (saltMem : SepProp) : Prop :=
  ((optW0 = vecNoneNicheWord ∨ optW0 = 0#64) ∧ saltMem = emp) ∨
  (∃ saltBs : List (BitVec 8), ∃ saltCap : Nat, 1 ≤ saltCap ∧ saltBs.length ≤ saltCap ∧ saltCap < 2 ^ 63 ∧
    optW1 ≠ 0#64 ∧ optW0 = BitVec.ofNat 64 saltCap ∧
    saltMem = (ptsTo optW1 .full saltBs ∗ ptsToUninit (optW1 + BitVec.ofNat 64 saltBs.length) (saltCap - saltBs.length) ∗ block optW1 saltCap))

private structure OptSaltData where
  w0 : BitVec 64
  w1 : BitVec 64
  w2 : BitVec 64
  ptr : BitVec 64
  dropRest : SepProp

private theorem hkdfExtractRawBytes_eq_of_saltSpec (F : ShaCompress)
    (saltOpt : Option (List (BitVec 8))) (saltOut : Salt) (seed : List (BitVec 8))
    (hsalt_spec : SaltSpec saltOpt saltOut) :
    hkdfExtractRawBytes F saltOpt seed = hkdfExtract F saltOut seed := by
  rcases hsalt_spec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨s32, rfl, rfl⟩
  · exact hkdfExtractRawBytes_eq_hkdfExtract F none (by intro s hs; cases hs) seed
  · rw [hkdfExtractRawBytes_eq_hkdfExtract F (some []) (by intro s hs; cases hs; decide) seed]; rfl
  · have hfit : CryptoGames.fit32 s32.toList = s32 := by
      apply Subtype.ext; dsimp only [CryptoGames.fit32]; have h32 : s32.toList.length = 32 := s32.2
      rw [List.take_of_length_le (by omega), show 32 - s32.toList.length = 0 by omega, List.replicate_zero, List.append_nil]; rfl
    have := hkdfExtractRawBytes_eq_hkdfExtract F (some s32.toList) (by intro s hs; cases hs; have := s32.toList_length; omega) seed
    simpa [CryptoGames.HKDF.hkdfExtract, CryptoGames.effectiveHkdfSalt, hfit] using this

private theorem fnSpecAt_of_abiCallOk_family {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig}
    {v4Spec : V4CallSpec SepProp} (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (abiOf : MachineRegs → AbiSpec) (hStack : ∀ rb, (abiOf rb).stackNeed ≤ stackNeed)
    (hPre : ∀ rb, v4Spec.pre (readCallConvArgs cc rb) ⊢ (abiOf rb).pre rb)
    (hPost : ∀ rb rb', (abiOf rb).post rb rb' ⊢ v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
    (hOk : ∀ rb, AbiCallOk onExit entry ctx (abiOf rb) .sysv) :
    ctx ⊢ FnSpecAt onExit entry (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig v4Spec) := by
  refine fnSpecAt_of_abiCallOk ?_
  have hflav : sig.flavor = .sysv := by
    unfold callConvToCallSig? ProofLib.Arm64.V4.callConvToCallSigAux at hSig; split at hSig <;> cases hSig; rfl
  rw [ProofLib.Arm64.V4.V4CallSpec.toCallSpec_toAbiSpec_eq hSig,
    show (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig v4Spec).sig.flavor = .sysv from hflav, AbiCallOk.def_iff]
  intro rb cap hsp hcap
  exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPre rb))))
    (Reaches.mono_post (fun _ => sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPost rb rb')))))
      ((AbiCallOk.def_iff.mp (hOk rb)) rb cap hsp (Nat.le_trans (hStack rb) hcap)))

private def mkgSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId
  | 1 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_175AtomId
  | 2 => pl.atomAddr rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId
  | 3 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | _ => pl.atomAddr rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtomId

private def mkgStackOf (freeStackNeed : Nat) : SymId → Nat
  | 0 => 5072 | 2 => 5120 | 3 => freeStackNeed | _ => 496 + max 5120 freeStackNeed

private def mkgProg : MidProg :=
  MidProg.empty.add 4 { fn := protoMsgKeyGen_l1, cc := 0, abPred := FrameChunksAbLayout protoMsgKeyGen_hints.frameSize protoMsgKeyGen_hints.chunks }

private def hkdfExtractV4Spec (F : ShaCompress) (shaInv : SepProp)
    (saltOpt : Option (List (BitVec 8))) (ikm : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 1 5 1
    (fun | [outPtr, saltPtr, saltLen, ikmPtr, ikmLen] =>
            ⌜HkdfSaltRegs saltPtr saltLen saltPtr saltOpt ∧ ikmLen = BitVec.ofNat 64 ikm.length ∧
              outPtr.toNat % 4 = 0 ∧ outPtr.toNat + 176 ≤ 2 ^ 64 ∧ ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧ ikm.length < 2 ^ 59⌝ ∗
            ptsToUninit outPtr 176 ∗ HkdfSaltMem saltPtr .full saltOpt ∗ ptsTo ikmPtr .full ikm ∗ shaInv
         | _ => ⌜False⌝)
    (fun | [outPtr, saltPtr, _, ikmPtr, _], _ =>
            let prk := hkdfExtractRawBytes F saltOpt ikm
            ptsTo outPtr .full prk ∗ CryptoHmac.HmacSha256Own F (outPtr + 32#64) prk [] ∗
            HkdfSaltMem saltPtr .full saltOpt ∗ ptsTo ikmPtr .full ikm ∗ shaInv
         | _, _ => ⌜False⌝)

private def hkdfExpandV4Spec (F : ShaCompress) (shaInv : SepProp) (roAddr : BitVec 64)
    (prk : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 4 1
    (fun | [hkdfPtr, infoCellPtr, okmPtr, okmLenBv] =>
            ⌜okmLenBv = 80#64 ∧ hkdfPtr.toNat % 4 = 0 ∧ hkdfPtr.toNat + 144 ≤ 2 ^ 64 ∧
              infoCellPtr.toNat + 16 ≤ 2 ^ 64 ∧ roAddr.toNat + 18 ≤ 2 ^ 64 ∧ okmPtr.toNat + 80 ≤ 2 ^ 64⌝ ∗
            HmacSha256At F hkdfPtr .full prk [] ∗ ptsToU64 infoCellPtr .full roAddr ∗
            ptsToU64 (infoCellPtr + 8#64) .full 18#64 ∗ ptsTo roAddr .discarded whisperMessageKeys ∗
            ptsToUninit okmPtr 80 ∗ shaInv
         | _ => ⌜False⌝)
    (fun | [hkdfPtr, infoCellPtr, okmPtr, _], _ =>
            HmacSha256At F hkdfPtr .full prk [] ∗ ptsToU64 infoCellPtr .full roAddr ∗
            ptsToU64 (infoCellPtr + 8#64) .full 18#64 ∗ ptsTo roAddr .discarded whisperMessageKeys ∗
            ptsTo okmPtr .full (hkdfExpand F prk whisperMessageKeys 80) ∗ shaInv
         | _, _ => ⌜False⌝)

private def deallocV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 3 0
    (fun | [ptr, sz, _] => ⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr sz.toNat ∗ block ptr sz.toNat ∗ heap physAvail slotsAvail
         | _ => ⌜False⌝)
    (fun _ _ => heap physAvail slotsAvail)

private def mkgExt (pl : LinkPlacement) (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (saltOpt : Option (List (BitVec 8))) (seed : List (BitVec 8))
    (physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  ProofLib.Arm64.V5.Arm64EnvCtx.withCall
    (ProofLib.Arm64.V5.Arm64EnvCtx.withCall
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall
        (Arm64EnvCtx.empty (mkgSymAddr pl) protoMsgKeyGen_ccTable)
        0 1 (hkdfExtractV4Spec F (heap physAvail slotsAvail) saltOpt seed))
      2 2 (hkdfExpandV4Spec F (heap physAvail slotsAvail) (mkgSymAddr pl 1) (hkdfExtractRawBytes F saltOpt seed)))
    3 3 (deallocV4Spec heap block physAvail slotsAvail)

private def mkgV4Spec (F : ShaCompress) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (saltOpt : Option (List (BitVec 8)))
    (saltOut : Salt) (physAvail slotsAvail : Nat) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜args = [.int .w64 sretPtr, .int .w64 mkgPtr, .int .w64 optKeyPtr] ∧
      optKeyPtr.toNat % 8 = 0 ∧ optKeyPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 0x54 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 0x54 ∗ MessageKeyGeneratorOwn block mkgPtr .full mkg ∗
    OptVecU8Own block optKeyPtr .full saltOpt ∗ heap physAvail slotsAvail
  post := fun _ rets =>
    ⌜rets = []⌝ ∗ ∃ₛ physAfter slotsAfter : Nat, ⌜physAvail ≤ physAfter ∧ slotsAvail ≤ slotsAfter⌝ ∗
      MessageKeysAt sretPtr .full (mkg.generateKeys F saltOut) ∗
      ptsToUninit mkgPtr 0x58 ∗ ptsToUninit optKeyPtr 24 ∗ heap physAfter slotsAfter

local macro "dsimp_v4_gpr" : tactic =>
  `(tactic| dsimp [hkdfExtractV4Spec, hkdfExpandV4Spec, deallocV4Spec, mkV4GprSpec,
    ProofLib.Arm64.V4.Bridges.matchGprList, readCallConvArgs, readCallConvRets, aapcs64CallConv,
    ProofLib.Arm64.V4.aapcs64GprLocs, ProofLib.Arm64.V4.aapcs64VecLocs,
    ProofLib.Arm64.V4.mkArm64CallConv, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs,
    hkdfExtractSpec, hkdfExpandMultiInfoSpec, freeBlockNoRefundSpec])

private theorem mkgExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress) (saltOpt : Option (List (BitVec 8))) (seed : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    Arm64ExtSound onExit ctx (mkgExt pl F m.Heap m.Block saltOpt seed physAvail slotsAvail)
      (mkgStackOf m.freeStackNeed) .sysv := by
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  refine arm64ExtSound_withCall
    (arm64ExtSound_withCall
      (arm64ExtSound_withCall (arm64ExtSound_empty _ _ _) (cc := aapcs64CallConv 5 1 0 0 false) rfl rfl
        (fnSpecAt_of_abiCallOk_family (cc := aapcs64CallConv 5 1 0 0 false) rfl
          (fun rb => hkdfExtractSpec F (m.Heap physAvail slotsAvail) rb.x0 rb.x1 rb.x3 .full .full saltOpt seed)
          (fun _ => Nat.le_refl _)
          (fun rb => by dsimp_v4_gpr; exact pure_sepConj_elim_left fun ⟨a, b, c, d, e, f⟩ => by rw [pure_eq_emp ⟨rfl, a, rfl, b, c, d, e, f⟩]; sep_perm)
          (fun _ _ => by dsimp_v4_gpr; exact Entails.rfl)
          (fun rb => hkdf_extract_atom_ok F (m.Heap physAvail slotsAvail) rb.x0 rb.x1 rb.x3 .full .full
            saltOpt seed hcrypto hpl.no_veneers (hextCrypto.sha256_compress_ok physAvail slotsAvail) hmemcpy hmemset)))
      (cc := aapcs64CallConv 4 1 0 0 false) rfl rfl
      (fnSpecAt_of_abiCallOk_family (cc := aapcs64CallConv 4 1 0 0 false) rfl
        (fun rb => hkdfExpandMultiInfoSpec F (m.Heap physAvail slotsAvail) rb.x0 rb.x1 (mkgSymAddr pl 1) rb.x2
          .full .full .discarded (hkdfExtractRawBytes F saltOpt seed) whisperMessageKeys 80)
        (fun _ => Nat.le_refl _)
        (fun rb => by dsimp_v4_gpr; exact pure_sepConj_elim_left fun ⟨a, b, c, d, e, f⟩ => by rw [pure_eq_emp ⟨rfl, rfl, rfl, a, by decide, by decide, b, c, d, e, by decide, f⟩]; sep_perm)
        (fun _ _ => by dsimp_v4_gpr; exact Entails.rfl)
        (fun rb => hkdf_expand_multi_info_atom_ok F (m.Heap physAvail slotsAvail) rb.x0 rb.x1 (mkgSymAddr pl 1) rb.x2
          .full .full .discarded (hkdfExtractRawBytes F saltOpt seed) whisperMessageKeys 80
          hcrypto hpl.no_veneers (hextCrypto.sha256_compress_ok physAvail slotsAvail) hmemcpy hmemset)))
    (cc := aapcs64CallConv 3 0 0 0 false) rfl rfl
    (fnSpecAt_of_abiCallOk_family (cc := aapcs64CallConv 3 0 0 0 false) rfl
      (fun rb => freeBlockNoRefundSpec m.Heap m.Block rb.x0 rb.x1.toNat physAvail slotsAvail m.freeStackNeed)
      (fun _ => Nat.le_refl _)
      (fun rb => by dsimp_v4_gpr; exact pure_sepConj_elim_left fun hne => by rw [pure_eq_emp ⟨rfl, hne⟩]; sep_perm)
      (fun _ _ => by dsimp_v4_gpr; exact Entails.rfl)
      (fun rb => dealloc_no_refund_ok m rb.x0 rb.x1.toNat physAvail slotsAvail hpl hrt hm))

private theorem mkgLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress) (saltOpt : Option (List (BitVec 8))) (seed : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hmkg : ctx ⊢ ProtocolMkgGenCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    Arm64ProgLinked onExit ctx mkgProg (mkgExt pl F m.Heap m.Block saltOpt seed physAvail slotsAvail)
      (mkgStackOf m.freeStackNeed) .sysv := by
  have hExt := mkgExtSound m F saltOpt seed physAvail slotsAvail hpl hcrypto hrt hm hextCrypto hmemset
  have hCode : ctx ⊢ CodeAtomLoaded mkgGenerateKeysAtom pl := Entails.trans hmkg (by unfold ProtocolMkgGenCtx; sep_cancel)
  have hVen : ctx ⊢ AtomVeneersLoaded mkgGenerateKeysAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (cc := protoMsgKeyGen_cc) rfl ?_
  intro envCtx hSym _ _ hFnSpec
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit mkgGenerateKeysAtom pl ctx
    protoMsgKeyGen_ccTable protoMsgKeyGen_cc protoMsgKeyGen_hints protoMsgKeyGen_l1 envCtx
    (max 5120 m.freeStackNeed) (fun d => mkgStackOf m.freeStackNeed d.sym)
    rfl (fun _ h => h) hCode hVen protoMsgKeyGen_atom_ok protoMsgKeyGen_no_tpidr ?_ ?_ (hSyms := ?_)
  · intro d hd
    simp only [protoMsgKeyGen_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp only [mkgStackOf] <;> omega
  · intro desc calleeCc sig spec hmem hlu hsig hcall
    simp only [protoMsgKeyGen_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩ <;>
      simpa [mkgExt, mkgSymAddr, Arm64EnvCtx.empty, ProofLib.Arm64.V5.Arm64EnvCtx.withCall,
        AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using
        hFnSpec _ _ calleeCc sig spec hlu hsig hcall
  · intro desc hmem
    simp only [protoMsgKeyGen_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    rw [hSym]; simp [mkgExt, mkgSymAddr, Arm64EnvCtx.empty, ProofLib.Arm64.V5.Arm64EnvCtx.withCall,
      AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]

private theorem ab0_mod16_of_layout {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayout protoMsgKeyGen_hints.frameSize protoMsgKeyGen_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases h with ⟨sp0, hsp, rfl⟩
  have hEq : frameChunksAb sp0 protoMsgKeyGen_hints.frameSize protoMsgKeyGen_hints.chunks 0 =
      sp0 + 0xfffffffffffffe10#64 := rfl
  rw [hEq]; bv_omega

private theorem hmac144_pack (F : ShaCompress) (p : BitVec 64) (prk bufPad : List (BitVec 8))
    (hbp : bufPad.length = 63 - ([] : List (BitVec 8)).length % 64) (hal : p.toNat % 4 = 0) (hbnd : p.toNat + 144 ≤ 2 ^ 64) :
    pts128Row p (let h := fun k => word128OfBytesLE (hmacSha256Bytes F prk [] bufPad) k
      [h 0, h 16, h 32, h 48, h 64, h 80, h 96, h 112, h 128]) ⊢ HmacSha256At F p .full prk [] := by
  dsimp only [HmacSha256At]; refine Entails.trans ?_ (sepExists_intro _ bufPad)
  rw [pure_eq_emp ⟨hal, hbnd, hbp⟩, AtomSep.emp_sepConj, ptsTo_split144_row p _ (hmacSha256Bytes_length F prk [] bufPad hbp)]
  exact Entails.rfl

private theorem sret_pack_msgKeys (F : ShaCompress) (sret : BitVec 64) (mkg : MessageKeyGenerator)
    (saltOut : Salt) (prk okm : List (BitVec 8)) (hprk : prk = hkdfExtract F saltOut mkg.seed)
    (hokm : okm = hkdfExpand F prk whisperMessageKeys 80) (hsret84 : sret.toNat + 0x54 ≤ 2 ^ 64) :
    (ptsTo (sret + 80#64) .full (leBytes32 mkg.counter) ∗ pts128Row sret
      [word128OfBytesLE (okm.take 32) 0, word128OfBytesLE (okm.take 32) 16,
       word128OfBytesLE ((okm.drop 32).take 32) 0, word128OfBytesLE ((okm.drop 32).take 32) 16,
       word128OfBytesLE ((okm.drop 64).take 16) 0]) ⊢
    MessageKeysAt sret .full (mkg.generateKeys F saltOut) := by
  subst hokm
  have hokm80 := hkdfExpand_length_80 F prk whisperMessageKeys
  have hc32 : ((hkdfExpand F prk whisperMessageKeys 80).take 32).length = 32 := by simp [hokm80]
  have hm32 : (((hkdfExpand F prk whisperMessageKeys 80).drop 32).take 32).length = 32 := by simp [hokm80]
  have hiv16 : (((hkdfExpand F prk whisperMessageKeys 80).drop 64).take 16).length = 16 := by simp [hokm80]
  dsimp only [MessageKeysAt, MessageKeyGenerator.generateKeys, deriveMessageKeys, hkdf, pts128Row]
  rw [← hprk, keyToBytes32_bytesToKey32_of_len32 hc32, keyToBytes32_bytesToKey32_of_len32 hm32,
    blockToBytesLE_bytesToBlock_of_len16 hiv16, ptsTo_bytes32_split16 sret _ hc32, ptsTo_bytes32_split16 (sret + 0x20#64) _ hm32,
    show ((hkdfExpand F prk whisperMessageKeys 80).drop 64).take 16 =
      leBytes128 (word128OfBytesLE (((hkdfExpand F prk whisperMessageKeys 80).drop 64).take 16) 0) by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
        List.take_of_length_le (by omega : (((hkdfExpand F prk whisperMessageKeys 80).drop 64).take 16).length ≤ 16)],
    pure_eq_emp hsret84]
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, BitVec.add_assoc, BitVec.reduceAdd, ptsToU32, ptsToU128, AtomSep.sepConj_emp]; sep_perm

private theorem reclaim_a1_mkg (a1 seedPtr : BitVec 64) (seedCap seedLen : Nat)
    (counter : BitVec 32) (pad4 tail52 : List (BitVec 8)) (hp4 : pad4.length = 4) (ht52 : tail52.length = 52) :
    (ptsToU32 a1 .full 1#32 ∗ ptsTo (a1 + 4#64) .full pad4 ∗ ptsToU64 (a1 + 8#64) .full (BitVec.ofNat 64 seedCap) ∗
     ptsToU64 (a1 + 16#64) .full seedPtr ∗ ptsToU64 (a1 + 24#64) .full (BitVec.ofNat 64 seedLen) ∗
     ptsToU32 (a1 + 0x20#64) .full counter ∗ ptsTo (a1 + 0x24#64) .full tail52) ⊢ |==> ptsToUninit a1 0x58 := by
  dsimp only [ptsToU32, ptsToU64]
  sep_rw [AtomSep.ptsTo_uninit_of_full a1 (leBytes32 1#32), AtomSep.ptsTo_uninit_of_full (a1 + 4#64) pad4,
    AtomSep.ptsTo_uninit_of_full (a1 + 8#64) (leBytes64 (BitVec.ofNat 64 seedCap)),
    AtomSep.ptsTo_uninit_of_full (a1 + 16#64) (leBytes64 seedPtr),
    AtomSep.ptsTo_uninit_of_full (a1 + 24#64) (leBytes64 (BitVec.ofNat 64 seedLen)),
    AtomSep.ptsTo_uninit_of_full (a1 + 0x20#64) (leBytes32 counter), AtomSep.ptsTo_uninit_of_full (a1 + 0x24#64) tail52]
  simp only [AtomSep.Pure.leBytes32_length, AtomSep.Pure.leBytes64_length, hp4, ht52]
  rw [ptsToUninit_add (addr := a1) (m := 4) (n := 84) (by decide), ptsToUninit_add (addr := a1 + 4#64) (m := 4) (n := 80) (by decide),
    ptsToUninit_add (addr := a1 + 4#64 + 4#64) (m := 8) (n := 72) (by decide), ptsToUninit_add (addr := a1 + 4#64 + 4#64 + 8#64) (m := 8) (n := 64) (by decide),
    ptsToUninit_add (addr := a1 + 4#64 + 4#64 + 8#64 + 8#64) (m := 8) (n := 56) (by decide),
    ptsToUninit_add (addr := a1 + 4#64 + 4#64 + 8#64 + 8#64 + 8#64) (m := 4) (n := 52) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)

private theorem reclaim_a2_opt (a2 optW0 optW1 optW2 : BitVec 64) :
    (ptsToU64 a2 .full optW0 ∗ ptsToU64 (a2 + 8#64) .full optW1 ∗ ptsToU64 (a2 + 16#64) .full optW2) ⊢ |==> ptsToUninit a2 24 := by
  dsimp only [ptsToU64]
  sep_rw [AtomSep.ptsTo_uninit_of_full a2 (leBytes64 optW0), AtomSep.ptsTo_uninit_of_full (a2 + 8#64) (leBytes64 optW1),
    AtomSep.ptsTo_uninit_of_full (a2 + 16#64) (leBytes64 optW2)]
  simp only [AtomSep.Pure.leBytes64_length]
  rw [ptsToUninit_add (addr := a2) (m := 8) (n := 16) (by decide), ptsToUninit_add (addr := a2 + 8#64) (m := 8) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)

private theorem reclaim_ab0_400_full (b : BitVec 64) (o0 o1 o2 o3 o4 : BitVec 128) (t1 t2 : List (BitVec 128))
    (ht1 : t1.length = 5) (ht2 : t2.length = 6) :
    (pts128Row b [o0, o1, o2, o3, o4] ∗ pts128Row (b + 80#64) [0#128, 0#128, 0#128, 0#128] ∗
     pts128Row (b + 144#64) t1 ∗ pts128Row (b + 224#64) [o0, o1, o2, o3, o4] ∗ pts128Row (b + 304#64) t2) ⊢
    |==> ptsToUninit b 400 := by
  sep_rw [pts128Row_bupd b [o0, o1, o2, o3, o4], pts128Row_bupd (b + 80#64) [0#128, 0#128, 0#128, 0#128],
    pts128Row_bupd (b + 144#64) t1 (by omega), pts128Row_bupd (b + 224#64) [o0, o1, o2, o3, o4], pts128Row_bupd (b + 304#64) t2 (by omega)]
  simp only [List.length_cons, List.length_nil, ht1, ht2]
  rw [ptsToUninit_add (addr := b) (m := 80) (n := 320) (by decide), ptsToUninit_add (addr := b + 80#64) (m := 64) (n := 256) (by decide),
    ptsToUninit_add (addr := b + 80#64 + 64#64) (m := 80) (n := 176) (by decide),
    ptsToUninit_add (addr := b + 80#64 + 64#64 + 80#64) (m := 80) (n := 96) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)

private theorem dealloc_vec_bupd (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hlen : bs.length ≤ cap) (hcap : cap < 2 ^ 63) :
    (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit ptr (BitVec.ofNat 64 cap).toNat := by
  rw [show (BitVec.ofNat 64 cap).toNat = cap by simp; omega]
  sep_rw [AtomSep.ptsTo_uninit_of_full ptr bs]
  rw [show ptsToUninit ptr cap = ptsToUninit ptr bs.length ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) by
    rw [← ptsToUninit_add (by omega), Nat.add_sub_cancel' hlen]]
  exact AtomSep.bupd_intro _

private abbrev mkgWpOps (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64) :=
  ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased mkgProg ext {} (fun o _ => onExit o))
    .erased ext {} ab (fun o _ => onExit o)

private theorem mkg_call1_bupd {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {sym cc nArgs : Nat} {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {preP : List (BitVec 64) → SepProp} {postP : List (BitVec 64) → List (BitVec 64) → SepProp}
    {Pre F : SepProp} (args : List (BitVec 64)) (hNone : mkgProg.fns sym = none) (hLen : args.length = nArgs)
    (hArgs : ProofLib.V4.envGetList env argVars = args.map (.int .w64))
    (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 1 preP postP)) (hPre : Pre ⊢ |==> (preP args ∗ F))
    (hCont : ∀ r : BitVec 64, (postP args [r] ∗ F) ⊢ mkgWpOps onExit ext ab rest (.int .w64 r :: env) k) :
    Pre ⊢ mkgWpOps onExit ext ab (.call sym cc argVars :: rest) env k := by
  refine ProofLib.Core.V5.wpProgOps_call_ext_bupd (A := arm64V4Arch) (lm := .erased) (P := mkgProg) hNone hExt
    (by dsimp only [mkV4GprSpec]; rw [hArgs, ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 hLen]; exact hPre) fun _ => by
      dsimp only [mkV4GprSpec]; rw [hArgs, ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 hLen]
      exact ProofLib.Arm64.V4.Bridges.matchGprList_sep_elim1 (Q := fun rs => mkgWpOps onExit ext ab rest (rs.reverse ++ env) k) hCont

private theorem mkg_call0_bupd {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {sym cc nArgs : Nat} {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {preP : List (BitVec 64) → SepProp} {postP : List (BitVec 64) → List (BitVec 64) → SepProp}
    {Pre F : SepProp} (args : List (BitVec 64)) (hNone : mkgProg.fns sym = none) (hLen : args.length = nArgs)
    (hArgs : ProofLib.V4.envGetList env argVars = args.map (.int .w64))
    (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 0 preP postP)) (hPre : Pre ⊢ |==> (preP args ∗ F))
    (hCont : (postP args [] ∗ F) ⊢ mkgWpOps onExit ext ab rest env k) :
    Pre ⊢ mkgWpOps onExit ext ab (.call sym cc argVars :: rest) env k := by
  refine ProofLib.Core.V5.wpProgOps_call_ext_bupd (A := arm64V4Arch) (lm := .erased) (P := mkgProg) hNone hExt
    (by dsimp only [mkV4GprSpec]; rw [hArgs, ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 hLen]; exact hPre) fun _ => by
      dsimp only [mkV4GprSpec]; rw [hArgs, ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 hLen]
      exact ProofLib.Arm64.V4.Bridges.matchGprList_sep_elim0 (Q := fun rs => mkgWpOps onExit ext ab rest (rs.reverse ++ env) k) hCont

private abbrev mkgBlkCtx (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) : MidBlockCtx arm64V4Arch .erased :=
  { prog := mkgProg, ext := ext, cfg := { tlsBase := 0#64 }, onExit := fun o _ => onExit o, fn := protoMsgKeyGen_l1, ab := ab, post := post }

private theorem mkg_post_ok (F : ShaCompress) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (a1 a2 sret roAddr : BitVec 64) (mkg : MessageKeyGenerator) (saltOpt : Option (List (BitVec 8))) (saltOut : Salt)
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) (hab0_400 : (ab 0).toNat + 400 ≤ 2 ^ 64)
    (RA1 RA2 RAb0 : SepProp) (hA1 : RA1 ⊢ |==> ptsToUninit a1 0x58) (hA2 : RA2 ⊢ |==> ptsToUninit a2 24)
    (hAb0 : RAb0 ⊢ |==> ptsToUninit (ab 0) 400) :
    ((MessageKeysAt sret .full (mkg.generateKeys F saltOut) ∗ RA1 ∗ RA2 ∗ RAb0 ∗
      ptsTo roAddr .discarded whisperMessageKeys) ∗ heap physAvail slotsAvail) ⊢
      |==> (midAllocaRes arm64V4Arch.logic protoMsgKeyGen_l1.allocas ab ∗
        (mkgV4Spec F heap block a1 a2 sret mkg saltOpt saltOut physAvail slotsAvail).post
          [.int .w64 sret, .int .w64 a1, .int .w64 a2] []) := by
  dsimp only [mkgV4Spec]
  rw [show protoMsgKeyGen_l1.allocas = [{ size := 400, align := 16 }] from rfl, midAllocaRes_singleton]
  sep_rw [hA1, hA2, hAb0]
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ physAvail)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ slotsAvail)))
  change _ ⊢ (⌜(ab 0).toNat + 400 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 400 ∗ emp) ∗ _
  rw [pure_eq_emp hab0_400, pure_eq_emp rfl, pure_eq_emp ⟨Nat.le_refl _, Nat.le_refl _⟩]; sep_cancel

private theorem blk3_ok {onExit : ProcessOutcome → Prop} (ext : Arm64EnvCtx) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) (R saltMem : SepProp) (optW0 optW1 : BitVec 64)
    (hCall3 : ext.calls 3 3 (deallocV4Spec heap block physAvail slotsAvail))
    (hdrop : SaltDropOk block optW0 optW1 saltMem)
    (hpost : (R ∗ heap physAvail slotsAvail) ⊢ post []) :
    (R ∗ saltMem ∗ heap physAvail slotsAvail) ⊢ (mkgBlkCtx onExit ext ab post).wpBlk 3 [.int .w64 optW0, .int .w64 optW1] := by
  rcases hdrop with ⟨hw0, rfl⟩ | ⟨saltBs, saltCap, hsc1, hscLen, hsc63, hw1Ne, rfl, rfl⟩
  · rcases hw0 with rfl | rfl
    · prog_steps_block
      rw [show ((vecNoneNicheWord - 1#64).slt 0#64 != ProofLib.V4.evalOvfPred .subS .w64 vecNoneNicheWord 1#64) = true by decide]
      simp only [↓reduceIte]; prog_steps_block; exact Entails.trans (by sep_perm) hpost
    · prog_steps_block
      rw [show ((0#64 - 1#64).slt 0#64 != false) = true by decide]
      simp only [↓reduceIte]; prog_steps_block; exact Entails.trans (by sep_perm) hpost
  · prog_steps_block
    have hbr : ((BitVec.ofNat 64 saltCap - 1#64).slt 0#64 != ProofLib.V4.evalOvfPred .subS .w64 (BitVec.ofNat 64 saltCap) 1#64) = false := by
      have hcmp := ProofLib.Core.V5.cmp_lt_signed_iff .w64 (BitVec.ofNat 64 saltCap) 1#64
      have h1 : (BitVec.ofNat 64 saltCap).toInt = saltCap := by rw [BitVec.toInt_eq_toNat_cond]; simp; omega
      have h2 : (1#64 : BitVec 64).toInt = 1 := rfl
      cases h : ((BitVec.ofNat 64 saltCap - 1#64).slt 0#64 != ProofLib.V4.evalOvfPred .subS .w64 (BitVec.ofNat 64 saltCap) 1#64)
      · rfl
      · exfalso; have hlt := hcmp.mp h; rw [h1, h2] at hlt; omega
    rw [hbr]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block
    refine mkg_call0_bupd [optW1, BitVec.ofNat 64 saltCap, 1#64] rfl rfl rfl hCall3 (F := R) ?_ ?_
    · dsimp only; rw [pure_eq_emp hw1Ne, AtomSep.emp_sepConj]
      sep_rw [dealloc_vec_bupd optW1 saltBs saltCap hscLen hsc63]
      rw [show (BitVec.ofNat 64 saltCap).toNat = saltCap by simp; omega]
      exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
    · prog_steps_block; exact Entails.trans (by sep_perm) hpost

private def mkgBlk1Ops : List ProofLib.V4.Op :=
  (protoMsgKeyGen_l1.blocks.getD 1 { params := [], ops := [], term := .unreachable }).ops

private def mkgEnv0Pre (ab0 seedPtr saltPtr optW0 optW1 optW2 a1 a2 sret : BitVec 64)
    (seedCap seedLen : Nat) (counter : BitVec 32) : List Val :=
  [.int .w64 ab0, .int .w64 (ab0 + 64#64), .int .w64 16#64, .int .w64 (ab0 + 48#64), .int .w64 (ab0 + 32#64),
   .int .w64 16#64, .int .w64 (ab0 + 16#64), .int .w64 seedPtr, .int .w64 0#64, .int .w64 saltPtr, .int .w64 0#64,
   .bool (ProofLib.V4.evalOvfPred .addS .w64 optW0 1#64), .bool (ProofLib.V4.evalOvfPred .addU .w64 optW0 1#64),
   .bool (optW0 + 1#64 == 0#64), .bool ((optW0 + 1#64).slt 0#64), .int .w64 0#64, .int .w64 (optW0 + 1#64),
   .int .w64 1#64, .int .w64 (ab0 + 224#64), .int .w64 176#64, .int .w64 (BitVec.zeroExtend 64 counter),
   .int .w32 counter, .int .w64 (a1 + 32#64), .int .w64 32#64, .int .w64 optW2, .int .w64 (a2 + 16#64),
   .int .w64 16#64, .int .w64 (BitVec.ofNat 64 seedLen), .int .w64 (a1 + 24#64), .int .w64 24#64,
   .int .w64 seedPtr, .int .w64 (a1 + 16#64), .int .w64 8#64, .int .w64 (BitVec.ofNat 64 seedCap),
   .int .w64 (a1 + 8#64), .int .w64 8#64, .v128 0#128, .int .w64 optW1, .int .w64 (a2 + 8#64),
   .int .w64 8#64, .int .w64 optW0, .int .w64 (ab0 + 400#64), .int .w64 sret, .int .w64 a2, .int .w64 a1]

private def mkgSegBEnv (ab0 roAddr : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 128) : List Val :=
  [.int .w64 (ab0 + 144#64), .int .w64 16#64, .int .w64 (ab0 + 128#64), .int .w64 (ab0 + 232#64), .int .w64 8#64,
   .int .w64 (ab0 + 224#64), .int .w64 (BitVec.ofInt 64 (-176)), .int .w64 (ab0 + 144#64), .int .w64 64#64,
   .int .w64 (ab0 + 80#64), .v128 w4, .int .w64 (ab0 + 320#64), .int .w64 16#64, .v128 w3, .int .w64 (ab0 + 304#64),
   .int .w64 (BitVec.ofInt 64 (-96)), .int .w64 (ab0 + 112#64), .int .w64 16#64, .int .w64 (ab0 + 96#64),
   .int .w64 (ab0 + 160#64), .int .w64 80#64, .int .w32 80#32, .int .w64 ab0, .int .w64 (ab0 + 224#64),
   .int .w64 176#64, .v128 w0, .int .w64 (ab0 + 256#64), .int .w64 (BitVec.ofInt 64 (-144)), .int .w64 (ab0 + 208#64),
   .v128 w2, .int .w64 (ab0 + 288#64), .int .w64 16#64, .v128 w1, .int .w64 (ab0 + 272#64),
   .int .w64 (BitVec.ofInt 64 (-128)), .int .w64 (ab0 + 192#64), .int .w64 16#64, .int .w64 (ab0 + 176#64),
   .int .w64 (ab0 + 80#64), .int .w64 18#64, .int .w32 18#32, .int .w64 (ab0 + 80#64), .v128 w5,
   .int .w64 (ab0 + 336#64), .int .w64 (BitVec.ofInt 64 (-64)), .v128 w8, .int .w64 (ab0 + 384#64),
   .int .w64 (BitVec.ofInt 64 (-16)), .int .w64 roAddr, .v128 w7, .int .w64 (ab0 + 368#64), .int .w64 16#64,
   .v128 w6, .int .w64 (ab0 + 352#64), .int .w64 (BitVec.ofInt 64 (-48))]

private theorem mkg_segA_ok {onExit : ProcessOutcome → Prop} (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) (sret a1 a2 seedPtr saltPtr optW0 optW1 optW2 : BitVec 64)
    (seedCap seedLen : Nat) (counter : BitVec 32) (R : SepProp)
    (harg0 : (if (optW0 + 1#64 == 0#64) = true then 0#64 else optW1) = saltPtr)
    (hCont : (ptsToU32 a1 .full 1#32 ∗ ptsToU64 (a1 + 8#64) .full (BitVec.ofNat 64 seedCap) ∗
       ptsToU64 (a1 + 16#64) .full seedPtr ∗ ptsToU64 (a1 + 24#64) .full (BitVec.ofNat 64 seedLen) ∗
       ptsToU32 (a1 + 0x20#64) .full counter ∗ ptsToU64 a2 .full optW0 ∗ ptsToU64 (a2 + 8#64) .full optW1 ∗
       ptsToU64 (a2 + 16#64) .full optW2 ∗ pts128Row (ab 0) [0#128, 0#128, 0#128, 0#128, 0#128] ∗ R) ⊢
      mkgWpOps onExit ext ab
        (ProofLib.V4.Op.call 0 1 [18, 9, 24, 7, 27] ::
          ((mkgBlk1Ops.drop 47).take 66 ++ (ProofLib.V4.Op.call 2 2 [38, 23, 22, 20] :: mkgBlk1Ops.drop 114)))
        (mkgEnv0Pre (ab 0) seedPtr saltPtr optW0 optW1 optW2 a1 a2 sret seedCap seedLen counter)
        (fun env' => ProofLib.V4.wpTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased mkgProg ext {} (fun o _ => onExit o))
          .erased ext 1 (ProofLib.V4.wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased mkgProg ext {} (fun o _ => onExit o))
            .erased ext {} protoMsgKeyGen_l1 ab post post (fun o _ => onExit o))
          post post (ProofLib.V4.Term.condBr 0 3 [166, 163] 2 [166, 163, 159, 156]) env')) :
    (ptsToU32 a1 .full 1#32 ∗ ptsToU64 (a1 + 8#64) .full (BitVec.ofNat 64 seedCap) ∗
     ptsToU64 (a1 + 16#64) .full seedPtr ∗ ptsToU64 (a1 + 24#64) .full (BitVec.ofNat 64 seedLen) ∗
     ptsToU32 (a1 + 0x20#64) .full counter ∗ ptsToU64 a2 .full optW0 ∗ ptsToU64 (a2 + 8#64) .full optW1 ∗
     ptsToU64 (a2 + 16#64) .full optW2 ∗ ptsToUninit (ab 0) 80 ∗ R) ⊢
      (mkgBlkCtx onExit ext ab post).wpFn [.int .w64 sret, .int .w64 a1, .int .w64 a2] := by
  prog_alloca_split (ab 0) into [16, 16, 16, 16, 16]
  prog_steps_block; prog_steps_block; rw [harg0]; dsimp only [ProofLib.V4.Val.encodeLE]
  conv_rhs => arg 7; change ProofLib.V4.Op.call 0 1 [18, 9, 24, 7, 27] ::
    ((mkgBlk1Ops.drop 47).take 66 ++ (ProofLib.V4.Op.call 2 2 [38, 23, 22, 20] :: mkgBlk1Ops.drop 114))
  refine Entails.trans ?_ hCont
  dsimp only [pts128Row, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp]; sep_perm

private theorem mkg_segB_ok {onExit : ProcessOutcome → Prop} (ext : Arm64EnvCtx)
    (roAddr : BitVec 64) (ab : AllocaId → BitVec 64) (r0 seedPtr saltPtr optW0 optW1 optW2 a1 a2 sret : BitVec 64)
    (seedCap seedLen : Nat) (counter : BitVec 32) (R : SepProp) (p0 p1 : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 128)
    (rest : List ProofLib.V4.Op) (k : List Val → SepProp) (hSym1 : ext.symAddr 1 = roAddr)
    (hCont : (pts128Row (ab 0 + 80#64) [w0, w1, w2, w3, w4, w5, w6, w7, w8] ∗
       ptsToU64 (ab 0 + 224#64) .full roAddr ∗ ptsToU64 (ab 0 + 232#64) .full 18#64 ∗
       pts128Row (ab 0 + 256#64) [w0, w1, w2, w3, w4, w5, w6, w7, w8] ∗ R) ⊢
       mkgWpOps onExit ext ab rest
         (mkgSegBEnv (ab 0) roAddr w0 w1 w2 w3 w4 w5 w6 w7 w8 ++
          (.int .w64 r0 :: mkgEnv0Pre (ab 0) seedPtr saltPtr optW0 optW1 optW2 a1 a2 sret seedCap seedLen counter)) k) :
    (pts128Row (ab 0 + 256#64) [w0, w1, w2, w3, w4, w5, w6, w7, w8] ∗
     ptsTo (ab 0 + 224#64) .full (leBytes64 p0) ∗ ptsTo (ab 0 + 232#64) .full (leBytes64 p1) ∗
     ptsToUninit (ab 0 + 80#64) 144 ∗ R) ⊢
      mkgWpOps onExit ext ab ((mkgBlk1Ops.drop 47).take 66 ++ rest)
        (.int .w64 r0 :: mkgEnv0Pre (ab 0) seedPtr saltPtr optW0 optW1 optW2 a1 a2 sret seedCap seedLen counter) k := by
  dsimp only [pts128Row]; simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp]
  prog_alloca_split (ab 0 + 80#64) into [16, 16, 16, 16, 16, 16, 16, 16, 16]
  dsimp only [mkgWpOps]; erw [ProofLib.V4.wpOps_append]; dsimp only [mkgBlk1Ops, mkgEnv0Pre]
  conv_rhs => arg 7; simp only [protoMsgKeyGen_l1, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
  let W1 := ptsToU128 (ab 0 + 352#64) .full w6 ∗ ptsToU128 (ab 0 + 368#64) .full w7 ∗ ptsToU128 (ab 0 + 384#64) .full w8 ∗
    ptsToU128 (ab 0 + 336#64) .full w5 ∗ ptsToU128 (ab 0 + 272#64) .full w1 ∗ ptsToU128 (ab 0 + 288#64) .full w2
  let W2 := ptsToU128 (ab 0 + 256#64) .full w0 ∗ ptsToU128 (ab 0 + 304#64) .full w3 ∗ ptsToU128 (ab 0 + 320#64) .full w4 ∗
    ptsTo (ab 0 + 224#64) .full (leBytes64 p0) ∗ ptsTo (ab 0 + 232#64) .full (leBytes64 p1) ∗
    ptsToUninit (ab 0 + 160#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗ ptsToUninit (ab 0 + 112#64) 16 ∗
    ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 16 ∗ ptsToUninit (ab 0 + 144#64) 16
  let R1a_v := W2 ∗ R
  refine Entails.trans (show _ ⊢ (ptsToU128 (ab 0 + 352#64) .full w6 ∗ ptsToU128 (ab 0 + 368#64) .full w7 ∗
    ptsToU128 (ab 0 + 384#64) .full w8 ∗ ptsToU128 (ab 0 + 336#64) .full w5 ∗ ptsToU128 (ab 0 + 272#64) .full w1 ∗
    ptsToU128 (ab 0 + 288#64) .full w2 ∗ ptsToUninit (ab 0 + 176#64) 16 ∗ ptsToUninit (ab 0 + 192#64) 16 ∗
    ptsToUninit (ab 0 + 208#64) 16 ∗ R1a_v) by dsimp only [R1a_v, W2]; sep_perm) ?_
  generalize hR1a : R1a_v = R1a; prog_steps_block 4; prog_pure
  rw [show (ProofLib.Core.V5.progArch arm64V4Arch .erased mkgProg ext {} (fun o _ => onExit o)).symAddr ext 1 = roAddr from hSym1]
  prog_steps_block 14; subst R1a
  let R1b_v := ptsTo (ab 0 + 208#64) .full (ProofLib.V4.Val.encodeLE .w128 (.v128 w8)) ∗
    ptsTo (ab 0 + 192#64) .full (leBytes128 w7) ∗ ptsTo (ab 0 + 176#64) .full (leBytes128 w6) ∗ W1 ∗ R
  refine Entails.trans (show _ ⊢ (ptsToU128 (ab 0 + 256#64) .full w0 ∗ ptsToU128 (ab 0 + 304#64) .full w3 ∗
    ptsToU128 (ab 0 + 320#64) .full w4 ∗ ptsTo (ab 0 + 224#64) .full (leBytes64 p0) ∗ ptsTo (ab 0 + 232#64) .full (leBytes64 p1) ∗
    ptsToUninit (ab 0 + 160#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗ ptsToUninit (ab 0 + 112#64) 16 ∗
    ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 16 ∗ ptsToUninit (ab 0 + 144#64) 16 ∗ R1b_v)
      by dsimp only [R1a_v, R1b_v, W1, W2]; sep_perm) ?_
  generalize hR1b : R1b_v = R1b; prog_steps_block; subst R1b
  dsimp only [R1b_v, W1, ProofLib.V4.Val.encodeLE, ptsToU64]
  refine Entails.trans ?_ hCont
  dsimp only [pts128Row, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp]; sep_perm

private theorem mkg_segC_ok {onExit : ProcessOutcome → Prop} (ext : Arm64EnvCtx)
    (roAddr : BitVec 64) (ab : AllocaId → BitVec 64) (r0 r1 seedPtr saltPtr optW0 optW1 optW2 a1 a2 sret : BitVec 64)
    (seedCap seedLen : Nat) (counter : BitVec 32) (R : SepProp) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 128)
    (o0 o1 o2 o3 o4 h0 h1 h2 h3 w224 prk16 : BitVec 128) (k : List Val → SepProp)
    (hCont : ∀ env', ProofLib.V4.envGet env' 0 = .bool (BitVec.ofNat 64 seedCap == 0#64) →
      ProofLib.V4.envGet env' 166 = .int .w64 optW0 → ProofLib.V4.envGet env' 163 = .int .w64 optW1 →
      ProofLib.V4.envGet env' 159 = .int .w64 (BitVec.ofNat 64 seedCap) → ProofLib.V4.envGet env' 156 = .int .w64 seedPtr →
      (pts128Row (ab 0) [o0, o1, o2, o3, o4] ∗ pts128Row (ab 0 + 80#64) [0#128, 0#128, 0#128, 0#128] ∗
       pts128Row (ab 0 + 224#64) [o0, o1, o2, o3, o4] ∗ ptsTo (sret + 80#64) .full (leBytes32 counter) ∗
       pts128Row sret [o0, o1, o2, o3, o4] ∗ R) ⊢ k env') :
    (pts128Row (ab 0) [o0, o1, o2, o3, o4] ∗ pts128Row (ab 0 + 80#64) [h0, h1, h2, h3] ∗
     ptsToU128 (ab 0 + 224#64) .full w224 ∗ ptsTo (ab 0 + 240#64) .full (leBytes128 prk16) ∗
     pts128Row (ab 0 + 256#64) [w0, w1, w2] ∗ ptsToUninit sret 0x54 ∗ R) ⊢
      mkgWpOps onExit ext ab (mkgBlk1Ops.drop 114)
        (.int .w64 r1 :: mkgSegBEnv (ab 0) roAddr w0 w1 w2 w3 w4 w5 w6 w7 w8 ++
         (.int .w64 r0 :: mkgEnv0Pre (ab 0) seedPtr saltPtr optW0 optW1 optW2 a1 a2 sret seedCap seedLen counter)) k := by
  dsimp only [pts128Row]; simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp]
  prog_alloca_split sret into [16, 16, 16, 16, 16, 4]
  dsimp only [mkgWpOps, mkgBlk1Ops, mkgSegBEnv, mkgEnv0Pre, List.cons_append, List.nil_append]
  conv_rhs => arg 7; simp only [protoMsgKeyGen_l1, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, List.drop_succ_cons, List.drop_zero]
  let Okm := ptsToU128 (ab 0) .full o0 ∗ ptsToU128 (ab 0 + 16#64) .full o1 ∗ ptsToU128 (ab 0 + 32#64) .full o2 ∗
    ptsToU128 (ab 0 + 48#64) .full o3 ∗ ptsToU128 (ab 0 + 64#64) .full o4
  let Z4 := ptsTo (ab 0 + 80#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 96#64) .full (leBytes128 0#128) ∗
    ptsTo (ab 0 + 112#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 128#64) .full (leBytes128 0#128)
  let S5 := ptsToUninit sret 16 ∗ ptsToUninit (sret + 16#64) 16 ∗ ptsToUninit (sret + 32#64) 16 ∗
    ptsToUninit (sret + 48#64) 16 ∗ ptsToUninit (sret + 64#64) 16
  let R2a_v := Okm ∗ ptsToU128 (ab 0 + 288#64) .full w2 ∗ S5 ∗ R
  refine Entails.trans (show _ ⊢ (ptsToU128 (ab 0 + 224#64) .full w224 ∗ ptsTo (ab 0 + 240#64) .full (leBytes128 prk16) ∗
    ptsToU128 (ab 0 + 256#64) .full w0 ∗ ptsToU128 (ab 0 + 272#64) .full w1 ∗ ptsToU128 (ab 0 + 80#64) .full h0 ∗
    ptsToU128 (ab 0 + 96#64) .full h1 ∗ ptsToU128 (ab 0 + 112#64) .full h2 ∗ ptsToU128 (ab 0 + 128#64) .full h3 ∗
    ptsToUninit (sret + 80#64) 4 ∗ R2a_v) by dsimp only [R2a_v, Okm, S5]; sep_perm) ?_
  generalize hR2a : R2a_v = R2a; prog_steps_block 26; subst R2a
  let R2b_v := Z4 ∗ ptsTo (sret + 80#64) .full (leBytes32 counter) ∗
    ptsTo (ab 0 + 224#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 240#64) .full (leBytes128 0#128) ∗
    ptsTo (ab 0 + 256#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 272#64) .full (leBytes128 0#128) ∗
    ptsToU128 (ab 0 + 288#64) .full w2 ∗ S5 ∗ R
  refine Entails.trans (show _ ⊢ (ptsToU128 (ab 0) .full o0 ∗ ptsToU128 (ab 0 + 16#64) .full o1 ∗
    ptsToU128 (ab 0 + 32#64) .full o2 ∗ ptsToU128 (ab 0 + 48#64) .full o3 ∗ ptsToU128 (ab 0 + 64#64) .full o4 ∗ R2b_v)
      by dsimp only [R2a_v, R2b_v, Okm, Z4, S5, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.asInt]
         rw [show ProofLib.V4.Val.decodeLE .w128 (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 (leBytes128 0#128))) = .v128 0#128 by decide]
         dsimp only [ProofLib.V4.Val.as128]; sep_perm) ?_
  generalize hR2b : R2b_v = R2b; prog_steps_block 10; subst R2b
  let R2c_v := Okm ∗ Z4 ∗ ptsTo (sret + 80#64) .full (leBytes32 counter) ∗ S5 ∗ R
  refine Entails.trans (show _ ⊢ (ptsTo (ab 0 + 224#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 240#64) .full (leBytes128 0#128) ∗
    ptsTo (ab 0 + 256#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 272#64) .full (leBytes128 0#128) ∗
    ptsToU128 (ab 0 + 288#64) .full w2 ∗ R2c_v) by dsimp only [R2b_v, R2c_v, Okm]; sep_perm) ?_
  generalize hR2c : R2c_v = R2c; prog_steps_block 10; subst R2c
  let R2d_v := Okm ∗ Z4 ∗ ptsTo (ab 0 + 224#64) .full (leBytes128 o0) ∗ ptsTo (ab 0 + 240#64) .full (leBytes128 o1) ∗
    ptsTo (sret + 80#64) .full (leBytes32 counter) ∗ R
  refine Entails.trans (show _ ⊢ (ptsTo (ab 0 + 256#64) .full (leBytes128 o2) ∗ ptsTo (ab 0 + 272#64) .full (leBytes128 o3) ∗
    ptsTo (ab 0 + 288#64) .full (leBytes128 o4) ∗ ptsToUninit sret 16 ∗ ptsToUninit (sret + 16#64) 16 ∗
    ptsToUninit (sret + 32#64) 16 ∗ ptsToUninit (sret + 48#64) 16 ∗ ptsToUninit (sret + 64#64) 16 ∗ R2d_v)
      by dsimp only [R2c_v, R2d_v, S5, ProofLib.V4.Val.encodeLE]; sep_perm) ?_
  generalize hR2d : R2d_v = R2d; prog_steps_block; subst R2d
  dsimp only [R2d_v, Okm, Z4, ProofLib.V4.Val.encodeLE]
  refine Entails.trans ?_ (hCont _ rfl rfl rfl rfl rfl)
  dsimp only [pts128Row, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp]; sep_perm

private theorem mkg_wp_unpacked {onExit : ProcessOutcome → Prop} (ext : Arm64EnvCtx) (roAddr : BitVec 64)
    (F : ShaCompress) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (mkg : MessageKeyGenerator) (saltOpt : Option (List (BitVec 8))) (saltOut : Salt)
    (hsalt_spec : SaltSpec saltOpt saltOut)
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) (sret a1 a2 seedPtr : BitVec 64)
    (d : OptSaltData) (seedCap : Nat) (pad4 tail52 : List (BitVec 8)) (hSym1 : ext.symAddr 1 = roAddr)
    (hCall0 : ext.calls 0 1 (hkdfExtractV4Spec F (heap physAvail slotsAvail) saltOpt mkg.seed))
    (hCall2 : ext.calls 2 2 (hkdfExpandV4Spec F (heap physAvail slotsAvail) roAddr (hkdfExtractRawBytes F saltOpt mkg.seed)))
    (hCall3 : ext.calls 3 3 (deallocV4Spec heap block physAvail slotsAvail))
    (hab0_m16 : (ab 0).toNat % 16 = 0) (hab0_400 : (ab 0).toNat + 400 ≤ 2 ^ 64)
    (hroBnd : roAddr.toNat + 18 ≤ 2 ^ 64) (hsret84 : sret.toNat + 0x54 ≤ 2 ^ 64)
    (hp4 : pad4.length = 4) (ht52 : tail52.length = 52) (hsLe : mkg.seed.length ≤ seedCap)
    (hs63 : seedCap < 2 ^ 63) (hsNe : seedPtr ≠ 0#64) (hsBnd : seedPtr.toNat + seedCap ≤ 2 ^ 64)
    (hseed59 : mkg.seed.length < 2 ^ 59)
    (harg0 : (if (d.w0 + 1#64 == 0#64) = true then 0#64 else d.w1) = d.ptr)
    (hsaltRegs : HkdfSaltRegs d.ptr d.w2 d.ptr saltOpt)
    (hsaltDrop : SaltDropOk block d.w0 d.w1 (HkdfSaltMem d.ptr .full saltOpt ∗ d.dropRest)) :
    let post := fun rets => |==> (midAllocaRes arm64V4Arch.logic protoMsgKeyGen_l1.allocas ab ∗
      (mkgV4Spec F heap block a1 a2 sret mkg saltOpt saltOut physAvail slotsAvail).post [.int .w64 sret, .int .w64 a1, .int .w64 a2] rets)
    (ptsToUninit sret 0x54 ∗ ptsToU32 a1 .full 1#32 ∗ ptsTo (a1 + 4#64) .full pad4 ∗
     ptsToU64 (a1 + 8#64) .full (BitVec.ofNat 64 seedCap) ∗ ptsToU64 (a1 + 16#64) .full seedPtr ∗
     ptsToU64 (a1 + 24#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗ ptsTo seedPtr .full mkg.seed ∗
     (if seedCap = 0 then emp else ptsToUninit (seedPtr + BitVec.ofNat 64 mkg.seed.length) (seedCap - mkg.seed.length) ∗ block seedPtr seedCap) ∗
     ptsToU32 (a1 + 0x20#64) .full mkg.counter ∗ ptsTo (a1 + 0x24#64) .full tail52 ∗
     ptsToU64 a2 .full d.w0 ∗ ptsToU64 (a2 + 8#64) .full d.w1 ∗ ptsToU64 (a2 + 16#64) .full d.w2 ∗
     HkdfSaltMem d.ptr .full saltOpt ∗ d.dropRest ∗ heap physAvail slotsAvail ∗
     ptsTo roAddr .discarded whisperMessageKeys ∗ ptsToUninit (ab 0) 400) ⊢
      (mkgBlkCtx onExit ext ab post).wpFn [.int .w64 sret, .int .w64 a1, .int .w64 a2] := by
  intro post
  have habBnd : (ab 0 + 224#64).toNat % 4 = 0 ∧ (ab 0 + 224#64).toNat + 176 ≤ 2 ^ 64 ∧
      (ab 0 + 80#64).toNat % 4 = 0 ∧ (ab 0 + 80#64).toNat + 144 ≤ 2 ^ 64 ∧
      (ab 0 + 224#64).toNat + 16 ≤ 2 ^ 64 ∧ (ab 0).toNat + 80 ≤ 2 ^ 64 := by
    have b := ab 0; clear * - hab0_m16 hab0_400; exact ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by omega⟩
  obtain ⟨h224_al, h224_176, h80_al, h80_144, h224_16, h0_80⟩ := habBnd
  prog_alloca_split (ab 0) into [80, 144, 176]
  let A1Mem := ptsToU32 a1 .full 1#32 ∗ ptsTo (a1 + 4#64) .full pad4 ∗ ptsToU64 (a1 + 8#64) .full (BitVec.ofNat 64 seedCap) ∗
    ptsToU64 (a1 + 16#64) .full seedPtr ∗ ptsToU64 (a1 + 24#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
    ptsToU32 (a1 + 0x20#64) .full mkg.counter ∗ ptsTo (a1 + 0x24#64) .full tail52
  let A2Mem := ptsToU64 a2 .full d.w0 ∗ ptsToU64 (a2 + 8#64) .full d.w1 ∗ ptsToU64 (a2 + 16#64) .full d.w2
  let SeedTail := if seedCap = 0 then emp else ptsToUninit (seedPtr + BitVec.ofNat 64 mkg.seed.length) (seedCap - mkg.seed.length) ∗ block seedPtr seedCap
  let StaticMem := A1Mem ∗ A2Mem ∗ HkdfSaltMem d.ptr .full saltOpt ∗ ptsTo seedPtr .full mkg.seed ∗
    SeedTail ∗ d.dropRest ∗ ptsTo roAddr .discarded whisperMessageKeys
  let R0_val := ptsToUninit sret 0x54 ∗ ptsTo (a1 + 4#64) .full pad4 ∗ ptsTo seedPtr .full mkg.seed ∗ SeedTail ∗
    ptsTo (a1 + 0x24#64) .full tail52 ∗ HkdfSaltMem d.ptr .full saltOpt ∗ d.dropRest ∗ heap physAvail slotsAvail ∗
    ptsTo roAddr .discarded whisperMessageKeys ∗ ptsToUninit (ab 0 + 80#64) 144 ∗ ptsToUninit (ab 0 + 224#64) 176
  refine Entails.trans (by dsimp only [R0_val, SeedTail]; sep_perm)
    (mkg_segA_ok ext ab post sret a1 a2 seedPtr d.ptr d.w0 d.w1 d.w2 seedCap mkg.seed.length mkg.counter R0_val harg0 ?_)
  refine mkg_call1_bupd [ab 0 + 224#64, d.ptr, d.w2, seedPtr, BitVec.ofNat 64 mkg.seed.length] rfl rfl rfl hCall0
    (F := A1Mem ∗ A2Mem ∗ SeedTail ∗ d.dropRest ∗ ptsToUninit sret 0x54 ∗ ptsTo roAddr .discarded whisperMessageKeys ∗
      pts128Row (ab 0) [0#128, 0#128, 0#128, 0#128, 0#128] ∗ ptsToUninit (ab 0 + 80#64) 144) ?_ fun _r0 => ?_
  · dsimp only [R0_val, A1Mem, A2Mem]
    rw [pure_eq_emp ⟨hsaltRegs, rfl, h224_al, h224_176, by omega, hseed59⟩, AtomSep.emp_sepConj]
    exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
  dsimp only
  set prk := hkdfExtractRawBytes F saltOpt mkg.seed
  have hprk32 : prk.length = 32 := CryptoHkdf1.hkdfExtractRawBytes_length F saltOpt mkg.seed
  dsimp only [CryptoHmac.HmacSha256Own, HmacSha256At]
  ipm enter as [[hPrk, [exists bufPad1, [pure hbp1_rest, hHmac1]], hRest], hTail]; ipm exit
  rcases hbp1_rest with ⟨_, _, hbp1⟩
  rw [ptsTo_bytes32_split8_8_16 (ab 0 + 224#64) prk hprk32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsTo_split144_row (ab 0 + 256#64) _ (hmacSha256Bytes_length F prk [] bufPad1 hbp1)]
  let R1_val := ptsTo (ab 0 + 240#64) .full (leBytes128 (word128OfBytesLE prk 16)) ∗
    pts128Row (ab 0) [0#128, 0#128, 0#128, 0#128, 0#128] ∗ ptsToUninit sret 0x54 ∗ heap physAvail slotsAvail ∗ StaticMem
  let h1 := fun k => word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) k
  refine Entails.trans (by dsimp only [R1_val, StaticMem, h1]; sep_perm)
    (mkg_segB_ok ext roAddr ab _r0 seedPtr d.ptr d.w0 d.w1 d.w2 a1 a2 sret seedCap mkg.seed.length mkg.counter R1_val
      (word64OfBytesLE prk 0) (word64OfBytesLE prk 8) (h1 0) (h1 16) (h1 32) (h1 48) (h1 64) (h1 80) (h1 96) (h1 112) (h1 128) _ _ hSym1 ?_)
  refine mkg_call1_bupd [ab 0 + 80#64, ab 0 + 224#64, ab 0, 80#64] rfl rfl rfl hCall2
    (F := pts128Row (ab 0 + 256#64) [h1 0, h1 16, h1 32, h1 48, h1 64, h1 80, h1 96, h1 112, h1 128] ∗
      ptsTo (ab 0 + 240#64) .full (leBytes128 (word128OfBytesLE prk 16)) ∗ ptsToUninit sret 0x54 ∗
      A1Mem ∗ A2Mem ∗ HkdfSaltMem d.ptr .full saltOpt ∗ ptsTo seedPtr .full mkg.seed ∗ SeedTail ∗ d.dropRest) ?_ fun _r1 => ?_
  · dsimp only [R1_val, StaticMem, h1]
    rw [pure_eq_emp ⟨rfl, h80_al, h80_144, h224_16, hroBnd, h0_80⟩, AtomSep.emp_sepConj,
      show (ab 0 + 224#64) + 8#64 = ab 0 + 232#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
    sep_rw [hmac144_pack F (ab 0 + 80#64) prk bufPad1 hbp1 h80_al h80_144,
      pts128Row_bupd (ab 0) [0#128, 0#128, 0#128, 0#128, 0#128]]
    exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
  dsimp only [HmacSha256At]
  ipm enter as [[[exists bufPad2, [pure hbp2_rest, hHmac2]], hRest2], hTail2]; ipm exit
  rcases hbp2_rest with ⟨_, _, hbp2⟩
  rw [ptsTo_split144_row (ab 0 + 80#64) _ (hmacSha256Bytes_length F prk [] bufPad2 hbp2)]
  refine Entails.trans (by sep_rw [ptsTo_u64_pair_to_u128 (ab 0 + 224#64) roAddr 18#64]; exact Entails.rfl) ?_
  set okm := hkdfExpand F prk whisperMessageKeys 80
  rw [ptsTo_okm80_split (ab 0) okm (hkdfExpand_length_80 F prk whisperMessageKeys)]
  let h2 := fun k => word128OfBytesLE (hmacSha256Bytes F prk [] bufPad2) k
  let o0 := word128OfBytesLE (okm.take 32) 0; let o1 := word128OfBytesLE (okm.take 32) 16
  let o2 := word128OfBytesLE ((okm.drop 32).take 32) 0; let o3 := word128OfBytesLE ((okm.drop 32).take 32) 16
  let o4 := word128OfBytesLE ((okm.drop 64).take 16) 0
  let h2Tail := [h2 64, h2 80, h2 96, h2 112, h2 128]
  let h1Tail := [h1 48, h1 64, h1 80, h1 96, h1 112, h1 128]
  rw [show [h2 0, h2 16, h2 32, h2 48, h2 64, h2 80, h2 96, h2 112, h2 128] = [h2 0, h2 16, h2 32, h2 48] ++ h2Tail from rfl,
    pts128Row_append,
    show [h1 0, h1 16, h1 32, h1 48, h1 64, h1 80, h1 96, h1 112, h1 128] = [h1 0, h1 16, h1 32] ++ h1Tail from rfl,
    pts128Row_append]
  simp only [List.length_cons, List.length_nil, Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  let R2_val := pts128Row (ab 0 + 144#64) h2Tail ∗ pts128Row (ab 0 + 304#64) h1Tail ∗ StaticMem ∗ heap physAvail slotsAvail
  refine Entails.trans (by dsimp only [R2_val, StaticMem, h1, h2, h1Tail, h2Tail, o0, o1, o2, o3, o4]; sep_perm)
    (mkg_segC_ok ext roAddr ab _r0 _r1 seedPtr d.ptr d.w0 d.w1 d.w2 a1 a2 sret seedCap mkg.seed.length mkg.counter R2_val
      (h1 0) (h1 16) (h1 32) (h1 48) (h1 64) (h1 80) (h1 96) (h1 112) (h1 128) o0 o1 o2 o3 o4
      (h2 0) (h2 16) (h2 32) (h2 48) (word128OfBytesLE (leBytes64 roAddr ++ leBytes64 18#64) 0) (word128OfBytesLE prk 16) _ ?_)
  intro env' he0 he166 he163 he159 he156
  refine Entails.trans (by sep_rw [sret_pack_msgKeys F sret mkg saltOut prk okm (hkdfExtractRawBytes_eq_of_saltSpec F saltOpt saltOut mkg.seed hsalt_spec) rfl hsret84]; exact Entails.rfl) ?_
  dsimp only [R2_val, StaticMem]
  let Ab0Full := pts128Row (ab 0) [o0, o1, o2, o3, o4] ∗ pts128Row (ab 0 + 80#64) [0#128, 0#128, 0#128, 0#128] ∗
    pts128Row (ab 0 + 144#64) h2Tail ∗ pts128Row (ab 0 + 224#64) [o0, o1, o2, o3, o4] ∗ pts128Row (ab 0 + 304#64) h1Tail
  let DoneMem := MessageKeysAt sret .full (mkg.generateKeys F saltOut) ∗ A1Mem ∗ A2Mem ∗ Ab0Full ∗ ptsTo roAddr .discarded whisperMessageKeys
  refine Entails.trans (show _ ⊢ (DoneMem ∗ ptsTo seedPtr .full mkg.seed ∗ SeedTail ∗ (HkdfSaltMem d.ptr .full saltOpt ∗ d.dropRest) ∗ heap physAvail slotsAvail)
    by dsimp only [DoneMem, Ab0Full]; sep_perm) ?_
  have hpost : (DoneMem ∗ heap physAvail slotsAvail) ⊢ post [] :=
    mkg_post_ok F heap block a1 a2 sret roAddr mkg saltOpt saltOut physAvail slotsAvail ab hab0_400 A1Mem A2Mem Ab0Full
      (reclaim_a1_mkg a1 seedPtr seedCap mkg.seed.length mkg.counter pad4 tail52 hp4 ht52)
      (reclaim_a2_opt a2 d.w0 d.w1 d.w2) (reclaim_ab0_400_full (ab 0) o0 o1 o2 o3 o4 h2Tail h1Tail rfl rfl)
  have hblk3 := blk3_ok (onExit := onExit) ext heap block physAvail slotsAvail ab post DoneMem
    (HkdfSaltMem d.ptr .full saltOpt ∗ d.dropRest) d.w0 d.w1 hCall3 hsaltDrop hpost
  dsimp only [ProofLib.V4.wpTerm, ProofLib.V4.envGetList]
  simp only [List.map, he0, he166, he163, he159, he156, ProofLib.V4.Val.asBool]
  change _ ⊢ emp ∗ _; rw [AtomSep.emp_sepConj]
  by_cases hsc0_br : (BitVec.ofNat 64 seedCap == 0#64) = true
  · simp only [hsc0_br, ↓reduceIte]
    have hsc0 : seedCap = 0 := by simp only [beq_iff_eq] at hsc0_br; have := congrArg BitVec.toNat hsc0_br; bv_omega
    subst hsc0; have hnil : mkg.seed = [] := List.eq_nil_of_length_eq_zero (by omega)
    dsimp only [SeedTail]; simp only [↓reduceIte, hnil, AtomSep.ptsTo_nil]; refine Entails.trans ?_ hblk3; sep_perm
  · simp only [hsc0_br, Bool.false_eq_true, ↓reduceIte]
    have hscNe : seedCap ≠ 0 := by intro h; subst h; simp at hsc0_br
    dsimp only [SeedTail]; simp only [hscNe, ↓reduceIte]; prog_steps_block
    refine mkg_call0_bupd [seedPtr, BitVec.ofNat 64 seedCap, 1#64] rfl rfl rfl hCall3
      (F := DoneMem ∗ (HkdfSaltMem d.ptr .full saltOpt ∗ d.dropRest)) ?_ ?_
    · dsimp only; rw [pure_eq_emp hsNe, AtomSep.emp_sepConj]
      sep_rw [dealloc_vec_bupd seedPtr mkg.seed seedCap hsLe hs63]
      rw [show (BitVec.ofNat 64 seedCap).toNat = seedCap by simp; omega]
      exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
    · prog_steps_block 1; refine Entails.trans ?_ hblk3; sep_perm

private theorem unpack_optVecU8 (block : BitVec 64 → Nat → SepProp) (optKeyPtr : BitVec 64)
    (saltOpt : Option (List (BitVec 8))) (saltOut : Salt) (hsalt_spec : SaltSpec saltOpt saltOut) :
    OptVecU8Own block optKeyPtr .full saltOpt ⊢
      ∃ₛ d : OptSaltData,
        ⌜(if (d.w0 + 1#64 == 0#64) = true then 0#64 else d.w1) = d.ptr ∧
          HkdfSaltRegs d.ptr d.w2 d.ptr saltOpt ∧
          SaltDropOk block d.w0 d.w1 (HkdfSaltMem d.ptr .full saltOpt ∗ d.dropRest)⌝ ∗
        ptsToU64 optKeyPtr .full d.w0 ∗ ptsToU64 (optKeyPtr + 8#64) .full d.w1 ∗ ptsToU64 (optKeyPtr + 16#64) .full d.w2 ∗
        HkdfSaltMem d.ptr .full saltOpt ∗ d.dropRest := by
  rcases hsalt_spec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨s32, rfl, rfl⟩
  · dsimp only [OptVecU8Own]
    ipm enter as [exists optTail16, [pure hoptP, hOpt0, hOptTail]]; ipm exit
    rcases hoptP with ⟨_, ht16⟩
    have hsplit16 : optTail16 = leBytes64 (word64OfBytesLE optTail16 0) ++ leBytes64 (word64OfBytesLE optTail16 8) := by
      have h0 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := optTail16) (off := 0) (by omega)
      have h8 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := optTail16) (off := 8) (by omega)
      simp only [List.drop_zero] at h0; rw [h0, h8, List.take_of_length_le (by simp [ht16] : (optTail16.drop 8).length ≤ 8), List.take_append_drop]
    conv in ptsTo (optKeyPtr + 8#64) .full optTail16 =>
      rw [hsplit16, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length, show (optKeyPtr + 8#64) + 8#64 = optKeyPtr + 16#64 by bv_omega]
    refine Entails.trans ?_ (sepExists_intro _ ⟨vecNoneNicheWord, word64OfBytesLE optTail16 0, word64OfBytesLE optTail16 8, 0#64, emp⟩)
    rw [pure_eq_emp ⟨by rw [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide]; rfl, rfl, Or.inl ⟨Or.inl rfl, by simp [HkdfSaltMem]⟩⟩]
    dsimp only [HkdfSaltMem, ptsToU64]; sep_cancel
  · dsimp only [OptVecU8Own, RustVecU8Own]
    ipm enter as [exists saltCap, exists saltPtr, [pure hsp, hSCap, hSPtr, hSLen, hSBody]]; ipm exit
    rcases hsp with ⟨_, hsaltLe, hsalt63, hsaltNe, hsaltBnd⟩
    simp only [↓reduceIte, List.length_nil, Nat.sub_zero, AtomSep.ptsTo_nil, BitVec.add_zero] at hsaltLe ⊢
    have harg0 : (if (BitVec.ofNat 64 saltCap + 1#64 == 0#64) = true then 0#64 else saltPtr) = saltPtr := by rw [cap_add1_ne_zero hsalt63]; rfl
    have hregs : HkdfSaltRegs saltPtr 0#64 saltPtr (some []) := ⟨rfl, hsaltNe, rfl, by simp; omega, by decide⟩
    by_cases hsc0 : saltCap = 0
    · subst hsc0; simp only [↓reduceIte]
      refine Entails.trans ?_ (sepExists_intro _ ⟨0#64, saltPtr, 0#64, saltPtr, emp⟩)
      rw [pure_eq_emp ⟨harg0, hregs, Or.inl ⟨Or.inr rfl, by simp [HkdfSaltMem, AtomSep.ptsTo_nil]⟩⟩]
      dsimp only [HkdfSaltMem]; rw [AtomSep.ptsTo_nil]; sep_cancel
    · simp only [hsc0, ↓reduceIte]
      refine Entails.trans ?_ (sepExists_intro _ ⟨BitVec.ofNat 64 saltCap, saltPtr, 0#64, saltPtr, ptsToUninit saltPtr saltCap ∗ block saltPtr saltCap⟩)
      rw [pure_eq_emp ⟨harg0, hregs, Or.inr ⟨[], saltCap, by omega, Nat.zero_le _, hsalt63, hsaltNe, rfl, by simp [HkdfSaltMem, AtomSep.ptsTo_nil]⟩⟩]
      dsimp only [HkdfSaltMem]; rw [AtomSep.ptsTo_nil]; sep_cancel
  · have hs32_len : s32.toList.length = 32 := s32.2
    dsimp only [OptVecU8Own, RustVecU8Own]
    ipm enter as [exists saltCap, exists saltPtr, [pure hsp, hSCap, hSPtr, hSLen, hSBody]]; ipm exit
    rcases hsp with ⟨_, hsalt32, hsalt63, hsaltNe, hsaltBnd⟩; rw [hs32_len] at hsalt32 ⊢
    have hne0 : saltCap ≠ 0 := by omega
    have harg0 : (if (BitVec.ofNat 64 saltCap + 1#64 == 0#64) = true then 0#64 else saltPtr) = saltPtr := by rw [cap_add1_ne_zero hsalt63]; rfl
    have hregs : HkdfSaltRegs saltPtr 32#64 saltPtr (some s32.toList) := ⟨rfl, hsaltNe, by simp [hs32_len], by rw [hs32_len]; omega, by rw [hs32_len]; decide⟩
    refine Entails.trans ?_ (sepExists_intro _ ⟨BitVec.ofNat 64 saltCap, saltPtr, 32#64, saltPtr, ptsToUninit (saltPtr + 32#64) (saltCap - 32) ∗ block saltPtr saltCap⟩)
    rw [pure_eq_emp ⟨harg0, hregs, Or.inr ⟨s32.toList, saltCap, by omega, by rw [hs32_len]; exact hsalt32, hsalt63, hsaltNe, rfl, by dsimp only [HkdfSaltMem]; rw [hs32_len]⟩⟩]
    simp only [hne0, ↓reduceIte, HkdfSaltMem]; sep_cancel

private theorem mkg_generate_keys_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress) (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator)
    (saltOpt : Option (List (BitVec 8))) (saltOut : Salt) (hsalt_spec : SaltSpec saltOpt saltOut)
    (physAvail slotsAvail stackNeed : Nat) (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hmkg : ctx ⊢ ProtocolMkgGenCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr mkgGenerateKeysAtom.id) ctx
      (mkgGenCoreSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg saltOpt saltOut physAvail slotsAvail stackNeed) := by
  have hLinked := mkgLinked m F saltOpt mkg.seed physAvail slotsAvail hpl hmkg hcrypto hrt hm hextCrypto hmemset
  have hAbi := abiCallOk_of_wpProgCall_ctx (sym := 4) (ccId := 0) (cc := protoMsgKeyGen_cc) (tp := 0#64)
    (spec := mkgV4Spec F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg saltOpt saltOut physAvail slotsAvail) hLinked rfl rfl ?_
  · refine AbiCallOk.conseq hstack ?_ ?_ hAbi
    · intro rb; dsimp only [mkgGenCoreSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, mkgV4Spec, readCallConvArgs, protoMsgKeyGen_cc]
      exact pure_sepConj_elim_left fun ⟨h0, h1, h8, hoptAl, hopt24, hsret84⟩ => by
        rw [pure_eq_emp ⟨by rw [show List.map (ProofLib.Arm64.V4.Arm64Loc.readMachineRegs rb) [Arm64Loc.x8, Arm64Loc.x0, Arm64Loc.x1] =
          [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1] from rfl, h0, h1, h8], hoptAl, hopt24, hsret84⟩, AtomSep.emp_sepConj]
        exact Entails.rfl
    · intro rb rb'; dsimp only [mkgGenCoreSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, mkgV4Spec, readCallConvRets, protoMsgKeyGen_cc, List.map]
      exact pure_sepConj_elim_left fun _ => Entails.rfl
  · intro args
    refine Entails.trans (AtomSep.sepConj_mono_left _ (intro_ro_whisperMessageKeys hmkg)) ?_
    prog_inline; intro ab habLayout
    have hab0_m16 := ab0_mod16_of_layout habLayout
    conv_lhs => rw [show protoMsgKeyGen_l1.allocas = [{ size := 400, align := 16 }] from rfl, midAllocaRes_singleton]
    dsimp only [mkgV4Spec, MessageKeyGeneratorOwn, RustVecU8Own]
    ipm enter as [[[drop, pure hroBnd, hRo],
      [pure hpre, hSret, [exists pad4, exists tail52, [pure hmkgP, hTag, hPad4,
        [exists seedCap, exists seedPtr, [pure hseedP, hCap, hPtr, hLen, hSeedBody]], hCtr, hTail52]], hOpt, hHeap]],
      [pure hab0_400, hAb0, drop]]
    rcases hpre with ⟨rfl, _, _, hsret84⟩; rcases hmkgP with ⟨_, _, hp4, ht52⟩; rcases hseedP with ⟨_, hsLe, hs63, hsNe, hsBnd⟩
    have hseed_pts :
        (if seedCap = 0 then emp else ptsTo seedPtr .full mkg.seed ∗
           (if Dfrac.full = Dfrac.full then ptsToUninit (seedPtr + BitVec.ofNat 64 mkg.seed.length) (seedCap - mkg.seed.length) ∗ m.Block seedPtr seedCap else emp)) ⊢
        (⌜mkg.seed.length < 2 ^ 59⌝ ∗ ptsTo seedPtr .full mkg.seed ∗
          if seedCap = 0 then emp else ptsToUninit (seedPtr + BitVec.ofNat 64 mkg.seed.length) (seedCap - mkg.seed.length) ∗ m.Block seedPtr seedCap) := by
      simp only [↓reduceIte]
      by_cases h0 : seedCap = 0
      · subst h0; have hnil : mkg.seed = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [↓reduceIte, hnil, List.length_nil, AtomSep.ptsTo_nil, pure_eq_emp (by decide : 0 < 2 ^ 59), AtomSep.emp_sepConj]; exact Entails.rfl
      · simp only [h0, ↓reduceIte]
        by_cases hnil : mkg.seed = []
        · rw [hnil, List.length_nil, pure_eq_emp (by decide : 0 < 2 ^ 59), AtomSep.emp_sepConj]; exact Entails.rfl
        · refine Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.assert_pure_left (AtomSep.ptsTo_va_bound hnil))) ?_
          rw [AtomSep.sepConj_assoc]; exact pure_sepConj_elim_left fun hva => by
            have : USER_VA_LIMIT = 2 ^ 48 := rfl; rw [pure_eq_emp (by omega : mkg.seed.length < 2 ^ 59), AtomSep.emp_sepConj]; exact Entails.rfl
    ipm have [pure hseed59, hSeed, hSeedRest] consuming hSeedBody by hseed_pts
    ipm have [exists d, [pure hoptData, hOpt0, hOpt1, hOpt2, hSaltMem, hSaltRest]]
      consuming hOpt by unpack_optVecU8 m.Block optKeyPtr saltOpt saltOut hsalt_spec
    ipm exit; rcases hoptData with ⟨harg0, hsaltRegs, hsaltDrop⟩
    refine Entails.trans ?_
      (mkg_wp_unpacked (mkgExt pl F m.Heap m.Block saltOpt mkg.seed physAvail slotsAvail)
        (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_175AtomId) F m.Heap m.Block mkg saltOpt saltOut hsalt_spec
        physAvail slotsAvail ab sretPtr mkgPtr optKeyPtr seedPtr d seedCap pad4 tail52 rfl
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self ..)))
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self ..))
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self ..)
        hab0_m16 hab0_400 hroBnd hsret84 hp4 ht52 hsLe hs63 hsNe hsBnd hseed59 harg0 hsaltRegs hsaltDrop)
    simp only [show (mkgPtr + 8#64) + 8#64 = mkgPtr + 16#64 by bv_omega, show (mkgPtr + 8#64) + 16#64 = mkgPtr + 24#64 by bv_omega]
    sep_cancel

/-- Core `.seed g` proof for `MessageKeyGenerator::generate_keys` from `ProtocolMkgGenCtx` (`0-sorry`). -/
theorem message_key_gen_generate_keys_atom_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress) (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat) (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hmkg : ctx ⊢ ProtocolMkgGenCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr mkgGenerateKeysAtom.id) ctx
      (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg salt physAvail slotsAvail stackNeed) :=
  mkg_generate_keys_core m F mkgPtr optKeyPtr sretPtr mkg (salt.map List.Vector.toList) salt
    (match salt with | none => Or.inl ⟨rfl, rfl⟩ | some s32 => Or.inr (Or.inr ⟨s32, rfl, rfl⟩))
    physAvail slotsAvail stackNeed hstack hpl hmkg hcrypto hrt hm hextCrypto hmemset

/-- Core `.seed g` proof for `MessageKeyGenerator::generate_keys` (`0-sorry`). -/
theorem message_key_gen_generate_keys_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress) (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat) (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr mkgGenerateKeysAtom.id) ctx
      (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg salt physAvail slotsAvail stackNeed) :=
  message_key_gen_generate_keys_atom_of_ctx_ok m F mkgPtr optKeyPtr sretPtr mkg salt physAvail slotsAvail stackNeed
    hstack hpl (Entails.trans hrat protocolRatchetPqxdhCtx_to_mkgGen) hcrypto hrt hm hextCrypto hmemset

/-- `MessageKeyGenerator::generate_keys` when `pqKeyOpt = some []` from `ProtocolMkgGenCtx` (`0-sorry`). -/
theorem message_key_gen_generate_keys_some_nil_sym_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress) (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator)
    (physAvail slotsAvail stackNeed : Nat) (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hmkg : ctx ⊢ ProtocolMkgGenCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) ctx
      (messageKeyGenGenerateKeysSomeNilCallSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg physAvail slotsAvail stackNeed) := by
  unfold mkgGenerateKeysSym; rw [hpl.sym_45]
  exact mkg_generate_keys_core m F mkgPtr optKeyPtr sretPtr mkg (some []) none (Or.inr (Or.inl ⟨rfl, rfl⟩))
    physAvail slotsAvail stackNeed hstack hpl hmkg hcrypto hrt hm hextCrypto hmemset

/-- `MessageKeyGenerator::generate_keys` when `pqKeyOpt = some []` (`0-sorry`). -/
theorem message_key_gen_generate_keys_some_nil_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress) (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator)
    (physAvail slotsAvail stackNeed : Nat) (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) ctx
      (messageKeyGenGenerateKeysSomeNilCallSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg physAvail slotsAvail stackNeed) :=
  message_key_gen_generate_keys_some_nil_sym_of_ctx_ok m F mkgPtr optKeyPtr sretPtr mkg physAvail slotsAvail stackNeed
    hstack hpl (Entails.trans hrat protocolRatchetPqxdhCtx_to_mkgGen) hcrypto hrt hm hextCrypto hmemset

theorem message_key_gen_generate_keys_sym_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress) (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat) (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hmkg : ctx ⊢ ProtocolMkgGenCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr messageKeyGenGenerateKeysSym) ctx
      (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg salt physAvail slotsAvail stackNeed) := by
  unfold messageKeyGenGenerateKeysSym mkgGenerateKeysSym; rw [hpl.sym_45]
  exact message_key_gen_generate_keys_atom_of_ctx_ok m F mkgPtr optKeyPtr sretPtr mkg salt physAvail slotsAvail stackNeed
    hstack hpl hmkg hcrypto hrt hm hextCrypto hmemset

theorem message_key_gen_generate_keys_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress) (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat) (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr messageKeyGenGenerateKeysSym) ctx
      (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg salt physAvail slotsAvail stackNeed) :=
  message_key_gen_generate_keys_sym_of_ctx_ok m F mkgPtr optKeyPtr sretPtr mkg salt physAvail slotsAvail stackNeed
    hstack hpl (Entails.trans hrat protocolRatchetPqxdhCtx_to_mkgGen) hcrypto hrt hm hextCrypto hmemset

end LibsignalBinary.Proofs.Protocol.RatchetKeys3
