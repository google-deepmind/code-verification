/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys3 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
import ProofLib.Arm64.V5
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.Defs
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5MsgKeyGenFullDecomp

/-!
# Ratchet Key Derivation Top-Level (`Protocol.RatchetKeys`)

Re-exports `Protocol.RatchetKeys1` (`P114`, `P115`), `Protocol.RatchetKeys2` (`P110`), and
`Protocol.RatchetKeys3` (`P111` `.seed`), and proves the general `MessageKeyGenVal` contract
`mkgGenerateKeysSpec` (`P111`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.RatchetKeys

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent
  Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc bupd_pair
)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 (SymId Val)
open ProofLib.Arm64.V5 (
  Arm64ExtCallee arm64ProgLinked_midFn_ext abiCallOk_of_wpProgCall_sret_first
  aapcs64GprVals matchGprList
)
open LibsignalBinary.Generated.Protocol (
  rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId
  rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_175AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_373AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_374AtomId
)
open GeneratedLean.VDec.ProtoV5MsgKeyGenFullDecomp (
  protoMsgKeyGenFull_cc protoMsgKeyGenFull_ccTable protoMsgKeyGenFull_hints
  protoMsgKeyGenFull_l2 protoMsgKeyGenFull_lowerSoundWith
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.CBC (blockToBytesLE)
open CryptoGames.HKDF (Salt)
open CryptoGames.LibsignalSession (ShaCompress MessageKeys)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memsetUninitSpec)
open VerifiedLibraries.RustStd (divergeSpec)
open LibsignalBinary.Proofs.Runtime.Defs (panicSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCryptoCtx ProtocolRatchetPqxdhCtx
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolMkgGenCtx protocolRatchetPqxdhCtx_to_mkgGen
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own OptVecU8Own
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  EdPointRep ProtocolExtCrypto
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  chainKeyMessageKeysAtom chainKeyNextChainKeyAtom rootKeyCreateChainAtom mkgGenerateKeysAtom
  chainKeyMessageKeysSym chainKeyNextChainKeySym rootKeyCreateChainSym
  mkgGenerateKeysSym messageKeyGenGenerateKeysSym
  MessageKeyGeneratorOwn MessageKeysAt MessageKeyGenVal MessageKeyGenValOwn CreateChainResultOwn
  createChainEval createChainEval_eq_rootCreateChain
  chainKeyMessageKeysCallSpec chainKeyMessageKeysCallSpec_frameX16 chainKeyMessageKeysCallSpec_frameX30
  chain_key_message_keys_atom_ok chain_key_message_keys_sym_ok
  chainKeyNextChainKeyCallSpec chainKeyNextChainKeyCallSpec_frameX16 chainKeyNextChainKeyCallSpec_frameX30
  chain_key_next_chain_key_atom_ok chain_key_next_chain_key_sym_ok
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys2 (
  rootKeyCreateChainSpec rootKeyCreateChainSpec_frameX16 rootKeyCreateChainSpec_frameX30
  root_key_create_chain_atom_ok root_key_create_chain_sym_ok
  ptsTo_bytes32_split16
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys3 (
  messageKeyGenGenerateKeysCallSpec messageKeyGenGenerateKeysCallSpec_frameX16
  messageKeyGenGenerateKeysCallSpec_frameX30
  message_key_gen_generate_keys_atom_ok message_key_gen_generate_keys_sym_ok
)

export LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  chainKeyMessageKeysAtom chainKeyNextChainKeyAtom rootKeyCreateChainAtom mkgGenerateKeysAtom
)
export LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  chainKeyMessageKeysSym chainKeyNextChainKeySym rootKeyCreateChainSym
  mkgGenerateKeysSym messageKeyGenGenerateKeysSym
)
export LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  MessageKeyGeneratorOwn MessageKeysAt MessageKeyGenVal MessageKeyGenValOwn CreateChainResultOwn
)
export LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  createChainEval createChainEval_eq_rootCreateChain
  chainKeyMessageKeysCallSpec chainKeyMessageKeysCallSpec_frameX16 chainKeyMessageKeysCallSpec_frameX30
)
export LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  chain_key_message_keys_atom_ok chain_key_message_keys_sym_ok
  chainKeyNextChainKeyCallSpec chainKeyNextChainKeyCallSpec_frameX16 chainKeyNextChainKeyCallSpec_frameX30
)
export LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  chain_key_next_chain_key_atom_ok chain_key_next_chain_key_sym_ok
)
export LibsignalBinary.Proofs.Protocol.RatchetKeys2 (
  rootKeyCreateChainSpec rootKeyCreateChainSpec_frameX16 rootKeyCreateChainSpec_frameX30
  root_key_create_chain_atom_ok root_key_create_chain_sym_ok
)
export LibsignalBinary.Proofs.Protocol.RatchetKeys3 (
  messageKeyGenGenerateKeysCallSpec messageKeyGenGenerateKeysCallSpec_frameX16
  messageKeyGenGenerateKeysCallSpec_frameX30
  message_key_gen_generate_keys_atom_ok message_key_gen_generate_keys_sym_ok
)
export LibsignalBinary.Proofs.Protocol.RatchetKeys3 (
  messageKeyGenGenerateKeysSomeNilCallSpec message_key_gen_generate_keys_some_nil_sym_ok
)

/-- Pure `MessageKeyGenerator::generate_keys` across both `Keys` and `Seed` variants
(`rfl`-aligned with `Cli.ExtDepsProtocol3.evalMkgGenerateKeys`). -/
@[expose] def evalMkgGenerateKeys (F : ShaCompress) (v : MessageKeyGenVal)
    (salt : Salt) : MessageKeys :=
  match v with
  | .keys mk => mk
  | .seed g => g.generateKeys F salt

/-- `MessageKeyGenerator::generate_keys(self @ x0 : 88 B, pqKeyOpt @ x1 : 24 B, sret @ x8 : 84 B)`
(`rfl`-identical to `Cli.ExtDepsProtocol3.mkgGenerateKeysSpec`). -/
@[expose] def mkgGenerateKeysSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr pqOptPtr sretPtr : BitVec 64)
    (v : MessageKeyGenVal) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = pqOptPtr ∧ rb.x8 = sretPtr ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      pqOptPtr.toNat % 8 = 0 ∧ pqOptPtr.toNat + 24 ≤ 2 ^ 64 ∧
      sretPtr.toNat + 0x54 ≤ 2 ^ 64 ∧
      (∀ g, v = .seed g → g.seed.length < 2 ^ 61)⌝ ∗
    ptsToUninit sretPtr 0x54 ∗
    MessageKeyGenValOwn block selfPtr .full v ∗
    OptVecU8Own block pqOptPtr .full (salt.map List.Vector.toList) ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail ≤ pa ∧ slotsAvail ≤ sa⌝ ∗
      MessageKeysAt sretPtr .full (evalMkgGenerateKeys F v salt) ∗
      ptsToUninit selfPtr 0x58 ∗
      ptsToUninit pqOptPtr 24 ∗
      heap pa sa

#derive_abi_frames mkgGenerateKeysSpec

private def mkgFullExtraSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId
  | 1 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_175AtomId
  | 2 => pl.atomAddr rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId
  | 3 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | 4 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_373AtomId
  | 5 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_374AtomId
  | 6 => pl.symAddr panicSym
  | _ => 0#64

private theorem ptsToUninit_84_split (p : BitVec 64) :
    ptsToUninit p 0x54 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗
       ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 16 ∗
       ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 4) := by
  rw [AtomSep.ptsToUninit_remerge_eq (m := 16) (n := 4) (outCap := 20) (by omega) (by bv_omega) rfl,
      AtomSep.ptsToUninit_remerge_eq (m := 16) (n := 20) (outCap := 36) (by omega) (by bv_omega) rfl,
      AtomSep.ptsToUninit_remerge_eq (m := 16) (n := 36) (outCap := 52) (by omega) (by bv_omega) rfl,
      AtomSep.ptsToUninit_remerge_eq (m := 16) (n := 52) (outCap := 68) (by omega) (by bv_omega) rfl,
      AtomSep.ptsToUninit_remerge_eq (m := 16) (n := 68) (outCap := 0x54) (by omega) (by bv_omega) rfl]

private def keysSelf16 (p : BitVec 64) (mk : MessageKeys) : SepProp :=
  ptsToU32 p .full 0#32 ∗
  ptsTo (p + 4#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 mk.cipherKey) 0)) ∗
  ptsTo (p + 20#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 mk.cipherKey) 16)) ∗
  ptsTo (p + 36#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 mk.macKey) 0)) ∗
  ptsTo (p + 52#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 mk.macKey) 16)) ∗
  ptsTo (p + 68#64) .full (leBytes128 (word128OfBytesLE (blockToBytesLE mk.iv) 0)) ∗
  ptsToU32 (p + 84#64) .full mk.counter

private def sretMk16 (p : BitVec 64) (mk : MessageKeys) : SepProp :=
  ptsTo p .full (leBytes128 (word128OfBytesLE (keyToBytes32 mk.cipherKey) 0)) ∗
  ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 mk.cipherKey) 16)) ∗
  ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 mk.macKey) 0)) ∗
  ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE (keyToBytes32 mk.macKey) 16)) ∗
  ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE (blockToBytesLE mk.iv) 0)) ∗
  ptsTo (p + 80#64) .full (leBytes32 mk.counter)

private theorem keysSelf16_to_uninit (p : BitVec 64) (mk : MessageKeys) :
    keysSelf16 p mk ⊢ |==> ptsToUninit p 0x58 := by
  dsimp only [keysSelf16]
  refine Entails.trans (bupd_pair (AtomSep.ptsToU32_to_uninit p 0#32)
    (bupd_pair (AtomSep.stackFrame_ptsTo_to_uninit_len (AtomSep.Pure.leBytes128_length _))
    (bupd_pair (AtomSep.stackFrame_ptsTo_to_uninit_len (AtomSep.Pure.leBytes128_length _))
    (bupd_pair (AtomSep.stackFrame_ptsTo_to_uninit_len (AtomSep.Pure.leBytes128_length _))
    (bupd_pair (AtomSep.stackFrame_ptsTo_to_uninit_len (AtomSep.Pure.leBytes128_length _))
    (bupd_pair (AtomSep.stackFrame_ptsTo_to_uninit_len (AtomSep.Pure.leBytes128_length _))
      (AtomSep.ptsToU32_to_uninit (p + 84#64) mk.counter))))))) ?_
  refine AtomSep.bupd_mono ?_
  rw [AtomSep.ptsToUninit_remerge_eq (m := 16) (n := 4) (outCap := 20) (by omega) (by bv_omega) rfl,
      AtomSep.ptsToUninit_remerge_eq (m := 16) (n := 20) (outCap := 36) (by omega) (by bv_omega) rfl,
      AtomSep.ptsToUninit_remerge_eq (m := 16) (n := 36) (outCap := 52) (by omega) (by bv_omega) rfl,
      AtomSep.ptsToUninit_remerge_eq (m := 16) (n := 52) (outCap := 68) (by omega) (by bv_omega) rfl,
      AtomSep.ptsToUninit_remerge_eq (m := 16) (n := 68) (outCap := 84) (by omega) (by bv_omega) rfl,
      AtomSep.ptsToUninit_remerge_eq (m := 4) (n := 84) (outCap := 0x58) (by omega) (by bv_omega) rfl]
  exact Entails.rfl

private theorem ptsTo_optNone_to_uninit (p : BitVec 64) (tail16 : List (BitVec 8))
    (ht16 : tail16.length = 16) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail16) ⊢
    |==> ptsToUninit p 24 := by
  refine Entails.trans (bupd_pair (AtomSep.ptsToU64_to_uninit p vecNoneNicheWord)
    (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := p + 8#64) ht16)) ?_
  refine AtomSep.bupd_mono ?_
  rw [AtomSep.ptsToUninit_remerge_eq (m := 8) (n := 16) (outCap := 24) (by omega) (by bv_omega) rfl]
  exact Entails.rfl

private theorem iv_eq_leBytes128 (iv : BitVec 128) :
    blockToBytesLE iv = leBytes128 (word128OfBytesLE (blockToBytesLE iv) 0) := by
  have hiv16 : (blockToBytesLE iv).length = 16 := by simp [blockToBytesLE]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := blockToBytesLE iv) (off := 0) (by rw [hiv16]),
      List.drop_zero, List.take_of_length_le (Nat.le_of_eq hiv16)]

private theorem msgKeyGenValOwn_keys_split16 (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (mk : MessageKeys) :
    MessageKeyGenValOwn block p .full (.keys mk) ⊢ keysSelf16 p mk := by
  have hc32 : (keyToBytes32 mk.cipherKey).length = 32 := by simp [keyToBytes32]
  have hm32 : (keyToBytes32 mk.macKey).length = 32 := by simp [keyToBytes32]
  dsimp only [MessageKeyGenValOwn, MessageKeysAt, keysSelf16]
  refine pure_sepConj_elim_left fun _ => ?_
  refine AtomSep.sepConj_mono_right _ (pure_sepConj_elim_left fun _ => ?_)
  rw [show (p + 4#64) + 0x20#64 = p + 36#64 by bv_omega,
      show (p + 4#64) + 0x40#64 = p + 68#64 by bv_omega,
      show (p + 4#64) + 0x50#64 = p + 84#64 by bv_omega,
      ptsTo_bytes32_split16 (p + 4#64) (keyToBytes32 mk.cipherKey) hc32,
      ptsTo_bytes32_split16 (p + 36#64) (keyToBytes32 mk.macKey) hm32,
      show (p + 4#64) + 16#64 = p + 20#64 by bv_omega,
      show (p + 36#64) + 16#64 = p + 52#64 by bv_omega]
  conv in ptsTo (p + 68#64) .full _ => rw [iv_eq_leBytes128 mk.iv]
  sep_perm

private theorem sretMk16_pack (p : BitVec 64) (mk : MessageKeys)
    (hp84 : p.toNat + 0x54 ≤ 2 ^ 64) :
    sretMk16 p mk ⊢ MessageKeysAt p .full mk := by
  have hc32 : (keyToBytes32 mk.cipherKey).length = 32 := by simp [keyToBytes32]
  have hm32 : (keyToBytes32 mk.macKey).length = 32 := by simp [keyToBytes32]
  dsimp only [sretMk16, MessageKeysAt]
  rw [ptsTo_bytes32_split16 p (keyToBytes32 mk.cipherKey) hc32,
      ptsTo_bytes32_split16 (p + 32#64) (keyToBytes32 mk.macKey) hm32,
      show (p + 32#64) + 16#64 = p + 48#64 by bv_omega,
      ← iv_eq_leBytes128 mk.iv]
  dsimp only [ptsToU32]
  exact pure_sepConj_intro_left hp84 (by sep_perm)

private theorem optVecU8Own_some_cap_elim (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (bs : List (BitVec 8)) :
    OptVecU8Own block p .full (some bs) ⊢
      ∃ₛ cap : Nat, ∃ₛ R : SepProp, ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ R := by
  dsimp only [OptVecU8Own, RustVecU8Own]
  refine sepExists_elim fun cap => sepExists_elim fun bp => pure_sepConj_elim_left fun h => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans (pure_sepConj_intro_left h.2.2.1 Entails.rfl) ?_
  exact sepExists_intro (fun R => ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ R) _

private theorem mkgFull_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded mkgGenerateKeysAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded mkgGenerateKeysAtom pl)
    (maxCalleeStack : Nat)
    (callees : List (Arm64ExtCallee onExit ctx protoMsgKeyGenFull_ccTable .sysv))
    (hNodup : (callees.map (·.sym)).Nodup)
    (hSelfNotIn : (7 : SymId) ∉ callees.map (·.sym))
    (hStackLe : ∀ d ∈ protoMsgKeyGenFull_hints.callees,
      Arm64ExtCallee.stackOf 7 (496 + maxCalleeStack) callees d.sym ≤ maxCalleeStack)
    (hCalleeAddr : ∀ d ∈ protoMsgKeyGenFull_hints.callees,
      Arm64ExtCallee.symAddrOf 7 (pl.atomAddr mkgGenerateKeysAtom.id) callees
        (mkgFullExtraSymAddr pl) d.sym = mkgFullExtraSymAddr pl d.sym)
    (hSymAddr : ∀ d ∈ protoMsgKeyGenFull_hints.syms,
      Arm64ExtCallee.symAddrOf 7 (pl.atomAddr mkgGenerateKeysAtom.id) callees
        (mkgFullExtraSymAddr pl) d.sym = mkgFullExtraSymAddr pl d.sym) :
    ProofLib.Arm64.V5.Arm64ProgLinked onExit ctx
      (Arm64ExtCallee.progOf 7 0 protoMsgKeyGenFull_l2
        (ProofLib.Arm64.V4.FrameChunksAbLayout protoMsgKeyGenFull_hints.frameSize
          protoMsgKeyGenFull_hints.chunks))
      (Arm64ExtCallee.envCtxOf 7 (pl.atomAddr mkgGenerateKeysAtom.id) callees
        (mkgFullExtraSymAddr pl))
      (Arm64ExtCallee.stackOf 7 (496 + maxCalleeStack) callees) .sysv :=
  arm64ProgLinked_midFn_ext
    (entrySym := 7) (entryCcId := 0) (entryAddr := pl.atomAddr mkgGenerateKeysAtom.id)
    (entryStack := 496 + maxCalleeStack) (cc := protoMsgKeyGenFull_cc) (fn := protoMsgKeyGenFull_l2)
    (callees := callees) (extraSymAddr := mkgFullExtraSymAddr pl)
    (by decide +kernel) hNodup hSelfNotIn
    (fun envCtx hSym _ _ hEnvCalls => by
      refine protoMsgKeyGenFull_lowerSoundWith onExit pl ctx envCtx maxCalleeStack
        (fun d => Arm64ExtCallee.stackOf 7 (496 + maxCalleeStack) callees d.sym)
        hCode hVen hStackLe ?_ ?_
      · exact Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro desc hMem
          rw [hCalleeAddr desc hMem]
          simp only [protoMsgKeyGenFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl | rfl <;>
            refine ⟨rfl, rfl, ?_⟩ <;> simp [mkgFullExtraSymAddr, panicSym])
      · intro desc hMem
        rw [hSym, hSymAddr desc hMem]
        simp only [protoMsgKeyGenFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl <;> simp [mkgFullExtraSymAddr])

/-- General `MessageKeyGenVal` proof for `mkgGenerateKeysSpec` (`P111`; note that `hpanic` is
vacuous whenever `v = .seed g` or `salt = none`). -/
theorem mkg_generate_keys_atom_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (selfPtr pqOptPtr sretPtr : BitVec 64)
    (v : MessageKeyGenVal) (salt : Salt)
    (physAvail slotsAvail panicStack stackNeed : Nat)
    (hstack : 496 + max 5120 (max m.freeStackNeed panicStack) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hmkg : ctx ⊢ ProtocolMkgGenCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hpanic : ∀ mk s, v = .keys mk → salt = some s →
      AbiCallOk onExit (pl.symAddr panicSym) ctx (divergeSpec panicStack emp)) :
    AbiCallOk onExit (pl.atomAddr mkgGenerateKeysAtom.id) ctx
      (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v salt
        physAvail slotsAvail stackNeed) := by
  cases v with
  | seed g =>
    refine AbiCallOk.conseq
      (spec := messageKeyGenGenerateKeysCallSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr
        g salt physAvail slotsAvail stackNeed)
      (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
      (RatchetKeys3.message_key_gen_generate_keys_atom_of_ctx_ok m F selfPtr pqOptPtr sretPtr g salt
        physAvail slotsAvail stackNeed (by omega) hpl hmkg hcrypto hrt hm hextCrypto hmemset)
    dsimp only [mkgGenerateKeysSpec, messageKeyGenGenerateKeysCallSpec,
      MessageKeyGenValOwn, MessageKeyGeneratorOwn]
    refine pure_sepConj_elim_left fun ⟨h0, h1, h8, _, _, hoAl, ho24, hs84, _⟩ => ?_
    exact pure_sepConj_intro_left ⟨h0, h1, h8, hoAl, ho24, hs84⟩ Entails.rfl
  | keys mk =>
    have hCode : ctx ⊢ CodeAtomLoaded mkgGenerateKeysAtom pl :=
      Entails.trans hmkg (by unfold ProtocolMkgGenCtx; sep_cancel)
    have hVen : ctx ⊢ AtomVeneersLoaded mkgGenerateKeysAtom pl :=
      Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers mkgGenerateKeysAtom.id))
    let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun sretP xs =>
      ⌜xs = [selfPtr, pqOptPtr] ∧ sretP = sretPtr ∧
        selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
        pqOptPtr.toNat % 8 = 0 ∧ pqOptPtr.toNat + 24 ≤ 2 ^ 64 ∧
        sretPtr.toNat + 0x54 ≤ 2 ^ 64⌝ ∗
      ptsToUninit sretPtr 0x54 ∗
      MessageKeyGenValOwn m.Block selfPtr .full (.keys mk) ∗
      OptVecU8Own m.Block pqOptPtr .full (salt.map List.Vector.toList) ∗
      m.Heap physAvail slotsAvail
    let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
      ∃ₛ pa sa : Nat,
        ⌜physAvail ≤ pa ∧ slotsAvail ≤ sa⌝ ∗
        MessageKeysAt sretPtr .full mk ∗
        ptsToUninit selfPtr 0x58 ∗
        ptsToUninit pqOptPtr 24 ∗
        m.Heap pa sa
    have hPre : ∀ rb : MachineRegs,
        (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr (.keys mk) salt
          physAvail slotsAvail stackNeed).pre rb ⊢ preFn rb.x8 (aapcs64GprVals 2 rb) := by
      intro rb
      dsimp only [mkgGenerateKeysSpec, preFn, aapcs64GprVals]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h8, hsAl, hs88, hoAl, ho24, hsr84, _⟩ => ?_
      exact pure_sepConj_intro_left ⟨by simp [h0, h1], h8, hsAl, hs88, hoAl, ho24, hsr84⟩ Entails.rfl
    have hPost : ∀ rb rb' : MachineRegs,
        postFn rb.x8 (aapcs64GprVals 2 rb) ⊢
        (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr (.keys mk) salt
          physAvail slotsAvail stackNeed).post rb rb' := by
      intro _ _
      dsimp only [mkgGenerateKeysSpec, postFn, evalMkgGenerateKeys]
      exact Entails.rfl
    cases salt with
    | none =>
      let callees : List (Arm64ExtCallee onExit ctx protoMsgKeyGenFull_ccTable .sysv) := []
      have hLinked := mkgFull_linked hCode hVen 0 callees
        (by dsimp only [callees, List.map]; decide +kernel)
        (by dsimp only [callees, List.map]; decide +kernel)
        (by intro d hM; simp only [protoMsgKeyGenFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hM
            rcases hM with rfl | rfl | rfl | rfl <;> simp [callees, Arm64ExtCallee.stackOf])
        (by intro d hM; simp only [protoMsgKeyGenFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hM
            rcases hM with rfl | rfl | rfl | rfl <;> simp [callees, Arm64ExtCallee.symAddrOf])
        (by intro d hM; simp only [protoMsgKeyGenFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hM
            rcases hM with rfl | rfl | rfl <;> simp [callees, Arm64ExtCallee.symAddrOf])
      have hRes := abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 7) (ccId := 0) (nArgs := 2)
        (cc := protoMsgKeyGenFull_cc)
        (abiSpec := mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr (.keys mk) none
          physAvail slotsAvail stackNeed)
        hLinked (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide +kernel)
        (by simp [mkgGenerateKeysSpec, callees, Arm64ExtCallee.stackOf]; omega)
        preFn postFn hPre hPost (fun sretP xs hLen => by
          match xs with
          | [x0, x1] =>
            refine Entails.trans (by sep_cancel : ctx ∗ preFn sretP [x0, x1] ⊢ preFn sretP [x0, x1]) ?_
            dsimp only [preFn, postFn, Option.map]
            refine pure_sepConj_elim_left fun ⟨hxs, hsret, _, _, _, _, hsret84⟩ => ?_
            simp only [List.cons.injEq, and_true] at hxs
            rcases hxs with ⟨h0, h1⟩
            rw [h0, h1, hsret]
            refine Entails.trans (AtomSep.sepConj_mono_right _
              (AtomSep.sepConj_mono_left _ (msgKeyGenValOwn_keys_split16 m.Block selfPtr mk))) ?_
            dsimp only [OptVecU8Own]
            refine Entails.trans (by sep_perm :
              _ ⊢ (∃ₛ tail16 : List (BitVec 8),
                ⌜pqOptPtr.toNat + 24 ≤ 2 ^ 64 ∧ tail16.length = 16⌝ ∗
                ptsToU64 pqOptPtr .full vecNoneNicheWord ∗ ptsTo (pqOptPtr + 8#64) .full tail16) ∗
              (ptsToUninit sretPtr 0x54 ∗ keysSelf16 selfPtr mk ∗ m.Heap physAvail slotsAvail)) ?_
            rw [sepExists_sepConj_left]
            refine sepExists_elim fun tail16 => ?_
            rw [sepConj_assoc]
            refine pure_sepConj_elim_left fun ⟨_, ht16⟩ => ?_
            dsimp only [keysSelf16]
            rw [ptsToUninit_84_split sretPtr]
            prog_inline
            intro ab _
            prog_steps
            have hne_none : ¬ ((vecNoneNicheWord + 1#64 != 0#64) = true) := by decide +kernel
            rw [ite_eq_right hne_none]
            prog_steps
            have hAlloc : protoMsgKeyGenFull_l2.allocas = [{ size := 400, align := 16 }] := by
              decide +kernel
            rw [hAlloc]
            dsimp only [matchGprList, ProofLib.Core.V5.midAllocaRes,
              ProofLib.Core.V5.midAllocaResAux, AtomSep.IPM.instIpmLogicAtomSep,
              Val.encodeLE, Val.as128, Val.asInt]
            refine Entails.trans (by dsimp only [sretMk16, keysSelf16]; sep_perm :
              _ ⊢ ((⌜(ab 0).toNat + 400 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 400 ∗ emp) ∗
                   sretMk16 sretPtr mk ∗ m.Heap physAvail slotsAvail) ∗
                  (keysSelf16 selfPtr mk ∗
                   (ptsToU64 pqOptPtr .full vecNoneNicheWord ∗ ptsTo (pqOptPtr + 8#64) .full tail16))) ?_
            refine Entails.trans (bupd_pair (AtomSep.bupd_intro _)
              (bupd_pair (keysSelf16_to_uninit selfPtr mk)
                (ptsTo_optNone_to_uninit pqOptPtr tail16 ht16))) ?_
            refine AtomSep.bupd_mono ?_
            refine Entails.trans (AtomSep.sepConj_mono_left _
              (AtomSep.sepConj_mono_right _
                (AtomSep.sepConj_mono_left _ (sretMk16_pack sretPtr mk hsret84)))) ?_
            refine Entails.trans (by sep_perm :
              _ ⊢ (⌜(ab 0).toNat + 400 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 400 ∗ emp) ∗
                  (MessageKeysAt sretPtr .full mk ∗ ptsToUninit selfPtr 0x58 ∗
                   ptsToUninit pqOptPtr 24 ∗ m.Heap physAvail slotsAvail)) ?_
            refine AtomSep.sepConj_mono_right _ ?_
            refine Entails.trans ?_ (sepExists_intro _ physAvail)
            refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
            exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl)
        (hSig := by simp [callees, Arm64ExtCallee.stackOf]; rfl) (hA := by omega)
      simpa [Arm64ExtCallee.envCtxOf_symAddr, callees, Arm64ExtCallee.symAddrOf] using hRes
    | some s32 =>
      let panicCallee : Arm64ExtCallee onExit ctx protoMsgKeyGenFull_ccTable .sysv :=
        Arm64ExtCallee.ofAbiCallOk 6 4 2 1 (pl.symAddr panicSym)
          (fun _ => emp) (fun _ _ => ⌜False⌝)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (hpanic mk s32 rfl rfl) (by decide +kernel)
      let callees : List (Arm64ExtCallee onExit ctx protoMsgKeyGenFull_ccTable .sysv) := [panicCallee]
      have hLinked := mkgFull_linked hCode hVen panicStack callees
        (by dsimp only [callees, panicCallee, Arm64ExtCallee.ofAbiCallOk, List.map]; decide +kernel)
        (by dsimp only [callees, panicCallee, Arm64ExtCallee.ofAbiCallOk, List.map]; decide +kernel)
        (by intro d hM; simp only [protoMsgKeyGenFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hM
            rcases hM with rfl | rfl | rfl | rfl <;>
              simp [callees, panicCallee, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.stackOf, divergeSpec])
        (by intro d hM; simp only [protoMsgKeyGenFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hM
            rcases hM with rfl | rfl | rfl | rfl <;>
              simp [callees, panicCallee, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.symAddrOf,
                mkgFullExtraSymAddr])
        (by intro d hM; simp only [protoMsgKeyGenFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hM
            rcases hM with rfl | rfl | rfl <;>
              simp [callees, panicCallee, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.symAddrOf])
      have hRes := abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 7) (ccId := 0) (nArgs := 2)
        (cc := protoMsgKeyGenFull_cc)
        (abiSpec := mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr (.keys mk) (some s32)
          physAvail slotsAvail stackNeed)
        hLinked (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide +kernel)
        (by simp [mkgGenerateKeysSpec, callees, panicCallee, Arm64ExtCallee.ofAbiCallOk,
              Arm64ExtCallee.stackOf]; omega)
        preFn postFn hPre hPost (fun sretP xs hLen => by
          match xs with
          | [x0, x1] =>
            refine Entails.trans (by sep_cancel : ctx ∗ preFn sretP [x0, x1] ⊢ preFn sretP [x0, x1]) ?_
            dsimp only [preFn, postFn, Option.map]
            refine pure_sepConj_elim_left fun ⟨hxs, hsret, _, _, _, _, _⟩ => ?_
            simp only [List.cons.injEq, and_true] at hxs
            rcases hxs with ⟨h0, h1⟩
            rw [h0, h1, hsret]
            refine Entails.trans (AtomSep.sepConj_mono_right _
              (AtomSep.sepConj_mono (msgKeyGenValOwn_keys_split16 m.Block selfPtr mk)
                (AtomSep.sepConj_mono_left _ (optVecU8Own_some_cap_elim m.Block pqOptPtr s32.toList)))) ?_
            refine Entails.trans (by sep_perm :
              _ ⊢ (∃ₛ cap : Nat, ∃ₛ R : SepProp, ⌜cap < 2 ^ 63⌝ ∗
                ptsToU64 pqOptPtr .full (BitVec.ofNat 64 cap) ∗ R) ∗
              (ptsToUninit sretPtr 0x54 ∗ keysSelf16 selfPtr mk ∗ m.Heap physAvail slotsAvail)) ?_
            rw [sepExists_sepConj_left]
            refine sepExists_elim fun cap => ?_
            rw [sepExists_sepConj_left]
            refine sepExists_elim fun R => ?_
            rw [sepConj_assoc]
            refine pure_sepConj_elim_left fun hc63 => ?_
            dsimp only [keysSelf16]
            rw [ptsToUninit_84_split sretPtr]
            prog_inline
            intro ab _
            prog_steps
            prog_branch_true by
              have hne : BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by bv_omega
              simp [hne]
            prog_steps
            prog_ext_call! => r0
            exact pure_sepConj_elim_left False.elim)
        (hSig := by simp [callees, panicCallee, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.stackOf]; rfl)
        (hA := by omega)
      simpa [Arm64ExtCallee.envCtxOf_symAddr, callees, panicCallee, Arm64ExtCallee.ofAbiCallOk,
        Arm64ExtCallee.symAddrOf] using hRes

theorem mkg_generate_keys_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (selfPtr pqOptPtr sretPtr : BitVec 64)
    (v : MessageKeyGenVal) (salt : Salt)
    (physAvail slotsAvail panicStack stackNeed : Nat)
    (hstack : 496 + max 5120 (max m.freeStackNeed panicStack) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hpanic : ∀ mk s, v = .keys mk → salt = some s →
      AbiCallOk onExit (pl.symAddr panicSym) ctx (divergeSpec panicStack emp)) :
    AbiCallOk onExit (pl.atomAddr mkgGenerateKeysAtom.id) ctx
      (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v salt
        physAvail slotsAvail stackNeed) :=
  mkg_generate_keys_atom_of_ctx_ok m F selfPtr pqOptPtr sretPtr v salt
    physAvail slotsAvail panicStack stackNeed hstack hpl
    (Entails.trans hrat protocolRatchetPqxdhCtx_to_mkgGen)
    hcrypto hrt hm hextCrypto hmemset hpanic

theorem mkg_generate_keys_sym_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (selfPtr pqOptPtr sretPtr : BitVec 64)
    (v : MessageKeyGenVal) (salt : Salt)
    (physAvail slotsAvail panicStack stackNeed : Nat)
    (hstack : 496 + max 5120 (max m.freeStackNeed panicStack) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hmkg : ctx ⊢ ProtocolMkgGenCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hpanic : ∀ mk s, v = .keys mk → salt = some s →
      AbiCallOk onExit (pl.symAddr panicSym) ctx (divergeSpec panicStack emp)) :
    AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) ctx
      (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v salt
        physAvail slotsAvail stackNeed) := by
  unfold mkgGenerateKeysSym
  rw [hpl.sym_45]
  exact mkg_generate_keys_atom_of_ctx_ok m F selfPtr pqOptPtr sretPtr v salt
    physAvail slotsAvail panicStack stackNeed hstack hpl hmkg hcrypto hrt hm
    hextCrypto hmemset hpanic

theorem mkg_generate_keys_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (selfPtr pqOptPtr sretPtr : BitVec 64)
    (v : MessageKeyGenVal) (salt : Salt)
    (physAvail slotsAvail panicStack stackNeed : Nat)
    (hstack : 496 + max 5120 (max m.freeStackNeed panicStack) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hpanic : ∀ mk s, v = .keys mk → salt = some s →
      AbiCallOk onExit (pl.symAddr panicSym) ctx (divergeSpec panicStack emp)) :
    AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) ctx
      (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v salt
        physAvail slotsAvail stackNeed) :=
  mkg_generate_keys_sym_of_ctx_ok m F selfPtr pqOptPtr sretPtr v salt
    physAvail slotsAvail panicStack stackNeed hstack hpl
    (Entails.trans hrat protocolRatchetPqxdhCtx_to_mkgGen)
    hcrypto hrt hm hextCrypto hmemset hpanic

/-- Zero-panic-hypothesis corollary from `ProtocolMkgGenCtx` whenever `v = .keys mk → salt = none`. -/
theorem mkg_generate_keys_valid_sym_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (selfPtr pqOptPtr sretPtr : BitVec 64)
    (v : MessageKeyGenVal) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat)
    (hvalid : ∀ mk, v = .keys mk → salt = none)
    (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hmkg : ctx ⊢ ProtocolMkgGenCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) ctx
      (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v salt
        physAvail slotsAvail stackNeed) :=
  mkg_generate_keys_sym_of_ctx_ok m F selfPtr pqOptPtr sretPtr v salt physAvail slotsAvail 0
    stackNeed (by simpa using hstack) hpl hmkg hcrypto hrt hm hextCrypto hmemset
    (fun mk s hv hs => absurd hs (by rw [hvalid mk hv]; simp))

/-- Zero-panic-hypothesis corollary for `mkgGenerateKeysSpec` whenever `v = .keys mk → salt = none`
(in particular for all `.seed g` values and all `salt = none` calls). -/
theorem mkg_generate_keys_valid_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (selfPtr pqOptPtr sretPtr : BitVec 64)
    (v : MessageKeyGenVal) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat)
    (hvalid : ∀ mk, v = .keys mk → salt = none)
    (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) ctx
      (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v salt
        physAvail slotsAvail stackNeed) :=
  mkg_generate_keys_valid_sym_of_ctx_ok m F selfPtr pqOptPtr sretPtr v salt physAvail slotsAvail
    stackNeed hvalid hstack hpl (Entails.trans hrat protocolRatchetPqxdhCtx_to_mkgGen)
    hcrypto hrt hm hextCrypto hmemset

end LibsignalBinary.Proofs.Protocol.RatchetKeys
