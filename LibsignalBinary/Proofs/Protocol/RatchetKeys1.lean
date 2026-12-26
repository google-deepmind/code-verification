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
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1a -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
import GeneratedLean.ProtocolAtoms
import VerifiedLibraries.MuslRust
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5ChainKeyMsgKeysDecomp
import GeneratedLean.VDec.ProtoV5ChainKeyNextDecomp
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv

/-!
# Ratchet Key Derivation Leaves (`Protocol.RatchetKeys1`)

Shared `MessageKeyGenerator` / `MessageKeys` / `CreateChainResult` layouts, pure `RootKey::create_chain`
model bridge, and `0-sorry` `AbiCallOk` proofs for `ChainKey::message_keys` (`P114`) and
`ChainKey::next_chain_key` (`P115`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.RatchetKeys1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs StackBelow SepProp SepPersistent
  Entails Reaches regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_zero sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc emp_sepConj sepConj_mono_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames (effectiveHkdfSalt fit32_toList_of_length_le)
open CryptoGames.HMAC (ShaState hmacWith keyToBytes32)
open CryptoGames.HKDF (hkdf hkdfExtract hkdfExpand bytesToKey32)
open CryptoGames.Ratchet (
  chainHmac messageKeySeed chainKeySeed whisperRatchetInfo rootSalt rootKdf
)
open CryptoGames.RFC7748 (x25519 x25519Ref)
open CryptoGames.LibsignalSession (
  ShaCompress Crypto PublicKey PrivateKey ChainKey
  MessageKeyGenerator MessageKeys SignalProtocolError rootCreateChain
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCryptoCtx ProtocolRatchetPqxdhCtx
  sha256CompressSym
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolChainKeyMsgKeysCtx ProtocolChainKeyNextCtx
  protocolRatchetPqxdhCtx_to_ckMsgKeys protocolRatchetPqxdhCtx_to_ckNext
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ChainKeyAt
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  EdPointRep ProtocolExtCrypto sha256CompressBlocksCallSpec
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacWith_length)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (hmacSha256Atom hmacSha256Spec hmac_sha256_atom_ok)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  hkdfExtractRawBytes hkdfExtractRawBytes_eq_hkdfExtract
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (memcpy_in_rt)
open ProofLib.V4 (AllocaId Val)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx FrameChunksAbLayout frameChunksAb
)
open ProofLib.Arm64.V5 (
  Arm64ExtCallee arm64ProgLinked_midFn_ext abiCallOk_of_wpProgCall_sret_first
  matchGprList
)
open GeneratedLean.VDec.ProtoV5ChainKeyMsgKeysDecomp (
  protoChainKeyMsgKeys_cc protoChainKeyMsgKeys_ccTable protoChainKeyMsgKeys_hints
  protoChainKeyMsgKeys_l2 protoChainKeyMsgKeys_lowerSoundWith
)
open GeneratedLean.VDec.ProtoV5ChainKeyNextDecomp (
  protoChainKeyNext_cc protoChainKeyNext_ccTable protoChainKeyNext_hints
  protoChainKeyNext_l2 protoChainKeyNext_lowerSoundWith
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32 bytesToKey32_keyToBytes32
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  chainKeyMessageKeysAtom chainKeyNextChainKeyAtom rootKeyCreateChainAtom mkgGenerateKeysAtom
  chainKeyMessageKeysSym chainKeyNextChainKeySym rootKeyCreateChainSym
  mkgGenerateKeysSym messageKeyGenGenerateKeysSym
  MessageKeyGeneratorOwn MessageKeysAt MessageKeyGenVal MessageKeyGenValOwn CreateChainResultOwn
  keyToBytes32_bytesToKey32_of_len32 blockToBytesLE_bytesToBlock_of_len16
  slt_one_eq_true_iff leBytes128_pair_of_len32 hkdfExpand_length_64
)

export LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  chainKeyMessageKeysAtom chainKeyNextChainKeyAtom rootKeyCreateChainAtom mkgGenerateKeysAtom
)
export LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  chainKeyMessageKeysSym chainKeyNextChainKeySym rootKeyCreateChainSym
  mkgGenerateKeysSym messageKeyGenGenerateKeysSym
)
export LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  MessageKeyGeneratorOwn MessageKeysAt MessageKeyGenVal MessageKeyGenValOwn CreateChainResultOwn
)
export LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  keyToBytes32_bytesToKey32_of_len32 blockToBytesLE_bytesToBlock_of_len16
  slt_one_eq_true_iff leBytes128_pair_of_len32 hkdfExpand_length_64
)
export LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  hkdfExtractRawBytes hkdfExtractRawBytes_length hkdfExtractRawBytes_eq_hkdfExtract
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30

/-- Pure byte-level `RootKey::create_chain` evaluator over `ShaCompress` and `x25519Ref`. -/
@[expose] def createChainEval (F : ShaCompress) (rk : List (BitVec 8))
    (theirRk : PublicKey) (ourPriv : PrivateKey) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey) :=
  let dhBytes := (x25519Ref ourPriv.bytes theirRk.bytes).toList
  if dhBytes == List.replicate 32 0#8 then
    .error .invalidKeyAgreement
  else
    let okm := hkdfExpand F (hkdfExtractRawBytes F (some rk) dhBytes) whisperRatchetInfo 64
    .ok (okm.take 32, ⟨bytesToKey32 ((okm.drop 32).take 32), 0#32⟩)

private theorem clamp_low_idemp : ∀ b : BitVec 8, (b &&& 248#8) &&& 248#8 = b &&& 248#8 := by
  decide +kernel

private theorem clamp_high_idemp :
    ∀ b : BitVec 8, (((b &&& 127#8) ||| 64#8) &&& 127#8) ||| 64#8 = (b &&& 127#8) ||| 64#8 := by
  decide +kernel

private theorem clampScalarBytes_clampScalar_vec (v : List.Vector (BitVec 8) 32) :
    VerifiedLibraries.Common.clampScalarBytes (CryptoGames.Ratchet.clampScalar v).toList =
      VerifiedLibraries.Common.clampScalarBytes v.toList := by
  rcases v with ⟨l, hl⟩
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hl
  simp [CryptoGames.Ratchet.clampScalar, List.Vector.toList, List.Vector.get, List.Vector.set,
    VerifiedLibraries.Common.clampScalarBytes, clamp_low_idemp, clamp_high_idemp]

private theorem x25519Ref_clampScalar (priv pub : List.Vector (BitVec 8) 32) :
    x25519Ref (CryptoGames.Ratchet.clampScalar priv) pub = x25519Ref priv pub := by
  apply Subtype.ext
  have h1 : ((CryptoGames.Ratchet.clampScalar priv).toList).take 32 =
      (CryptoGames.Ratchet.clampScalar priv).toList :=
    List.take_of_length_le (by simp)
  have h2 : priv.toList.take 32 = priv.toList :=
    List.take_of_length_le (by simp)
  simp only [x25519Ref, x25519, VerifiedLibraries.Common.clampScalar,
    h1, h2, clampScalarBytes_clampScalar_vec]

/-- Connects `createChainEval` directly to `CryptoGames.LibsignalSession.rootCreateChain`. -/
theorem createChainEval_eq_rootCreateChain (C : Crypto) (hX : C.X = x25519Ref)
    (rk : BitVec 256) (theirRk : PublicKey) (ourPriv : PrivateKey) :
    createChainEval C.F (keyToBytes32 rk) theirRk ourPriv =
      (rootCreateChain C rk theirRk ourPriv).map (fun p => (keyToBytes32 p.1, p.2)) := by
  unfold createChainEval rootCreateChain CryptoGames.Ratchet.createChain
  rw [hX, x25519Ref_clampScalar]
  dsimp only
  by_cases hdh : (x25519Ref ourPriv.bytes theirRk.bytes).toList = List.replicate 32 0#8
  · simp [hdh, Except.map]
  · have hbeq : ((x25519Ref ourPriv.bytes theirRk.bytes).toList == List.replicate 32 0#8) = false :=
      beq_false_of_ne hdh
    simp only [hdh, hbeq, Bool.false_eq_true, ↓reduceIte, Except.map]
    unfold rootKdf hkdf rootSalt
    have hfit : CryptoGames.fit32 (keyToBytes32 rk) = ⟨keyToBytes32 rk, by simp [keyToBytes32]⟩ :=
      Subtype.ext (fit32_toList_of_length_le (by simp [keyToBytes32]))
    have hext : hkdfExtractRawBytes C.F (some (keyToBytes32 rk))
        (x25519Ref ourPriv.bytes theirRk.bytes).toList =
        hkdfExtract C.F (some ⟨keyToBytes32 rk, by simp [keyToBytes32]⟩)
          (x25519Ref ourPriv.bytes theirRk.bytes).toList := by
      have hle : ∀ s ∈ (some (keyToBytes32 rk) : Option (List (BitVec 8))), s.length ≤ 32 := by
        intro s hs; simp at hs; subst hs; simp [keyToBytes32]
      rw [← hfit]
      exact hkdfExtractRawBytes_eq_hkdfExtract C.F (some (keyToBytes32 rk)) hle
        (x25519Ref ourPriv.bytes theirRk.bytes).toList
    rw [hext]
    have hlen64 := hkdfExpand_length_64 C.F
      (hkdfExtract C.F (some ⟨keyToBytes32 rk, by simp [keyToBytes32]⟩)
        (x25519Ref ourPriv.bytes theirRk.bytes).toList) whisperRatchetInfo
    have htake32 : ((hkdfExpand C.F
        (hkdfExtract C.F (some ⟨keyToBytes32 rk, by simp [keyToBytes32]⟩)
          (x25519Ref ourPriv.bytes theirRk.bytes).toList) whisperRatchetInfo 64).take 32).length = 32 := by
      rw [List.length_take, hlen64]; omega
    rw [keyToBytes32_bytesToKey32 htake32]
    rfl

/-! ## 2. `ChainKey::message_keys` (`P114`, `0x2665a4`, `36i`) -/

/-- `ChainKey::message_keys(&self @ x0, sret @ x8)` (`rfl`-aligned with
`Cli.SpqrSendExtDeps.chainKeyMessageKeysCallSpec`). -/
@[expose] def chainKeyMessageKeysCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ckPtr ∧ rb.x8 = sretPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x58 ∗
    ChainKeyAt ckPtr dqCk ck ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - mallocPhysCost 32 ≤ physAfter ∧
        slotsAvail - mallocSlotsCost 32 ≤ slotsAfter⌝ ∗
      MessageKeyGeneratorOwn block sretPtr .full (ck.messageKeys F) ∗
      ChainKeyAt ckPtr dqCk ck ∗
      heap physAfter slotsAfter

#derive_abi_frames chainKeyMessageKeysCallSpec

private theorem ctx_entails_atomVeneersLoaded {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    {ctx : SepProp} (hno : ∀ off, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl :=
  Entails.trans (by rw [← emp_sepConj ctx]; exact AtomSep.sepConj_elim_left emp ctx)
    (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers hno)

private abbrev hmacSha256V5Pre (shaInv : SepProp) (keyPtr : BitVec 64) (dqKey dqData : Dfrac)
    (key data : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, kp, klen, dptr, dlen] =>
      ⌜kp = keyPtr ∧ klen = BitVec.ofNat 64 key.length ∧ dlen = BitVec.ofNat 64 data.length ∧
        dst.toNat + 32 ≤ 2 ^ 64 ∧ keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ key.length < 2 ^ 60 ∧
        dptr.toNat + data.length ≤ 2 ^ 64 ∧ data.length < 2 ^ 59⌝ ∗
      ptsToUninit dst 32 ∗ ptsTo keyPtr dqKey key ∗ ptsTo dptr dqData data ∗ shaInv
  | _ => ⌜False⌝

private abbrev hmacSha256V5Post (F : ShaCompress) (shaInv : SepProp) (keyPtr : BitVec 64)
    (dqKey dqData : Dfrac) (key data : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, _, _, dptr, _], _ =>
      ptsTo dst .full (hmacWith F key data) ∗ ptsTo keyPtr dqKey key ∗ ptsTo dptr dqData data ∗ shaInv
  | _, _ => ⌜False⌝

private theorem hmac_sha256_atom_ok_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (shaInv : SepProp) (keyPtr : BitVec 64) (dqKey dqData : Dfrac)
    (key data : List (BitVec 8))
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr hmacSha256Atom.id) ctx {
      stackNeed := 5120
      pre := fun rb => hmacSha256V5Pre shaInv keyPtr dqKey dqData key data [rb.x0, rb.x1, rb.x2, rb.x3, rb.x4]
      post := fun rb rb' => hmacSha256V5Post F shaInv keyPtr dqKey dqData key data [rb.x0, rb.x1, rb.x2, rb.x3, rb.x4] [rb'.x0]
    } := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  have h := (AbiCallOk.def_iff.mp
    (hmac_sha256_atom_ok F shaInv rb.x0 keyPtr rb.x3 dqKey dqData key data
      hcrypto hven hsha256 hmemcpy hmemset)) rb cap hsp hcap
  refine AtomSep.Reaches.conseq ?_ (fun _ => Entails.rfl) h
  dsimp only [hmacSha256V5Pre, hmacSha256Spec]
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_))
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
    pure_sepConj_intro_left ⟨rfl, h1, h2, rfl, h3, h4, h5, h6, h7, h8⟩ Entails.rfl

private abbrev rdlAllocV5Pre (heap : Nat → Nat → SepProp) (physAvail slotsAvail : Nat) :
    List (BitVec 64) → SepProp
  | [reqBv, alignBv] =>
      let req := reqBv.toNat
      let align := alignBv.toNat
      ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
        mallocPhysCost req ≤ physAvail ∧ mallocSlotsCost req ≤ slotsAvail⌝ ∗
      heap physAvail slotsAvail
  | _ => ⌜False⌝

private abbrev rdlAllocV5Post (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [reqBv, _], [ptr] =>
      let req := reqBv.toNat
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ Arm64.USER_VA_LIMIT ∧
        ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req ∗ block ptr req ∗
      heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)
  | _, _ => ⌜False⌝

private theorem ptsTo_split_v128_pair {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hlen : bs.length = 32) :
    ptsTo addr dq bs =
      (ptsTo addr dq (Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0)) ∗
       ptsTo (addr + 16#64) dq (Arm64.leBytes128 (Arm64.word128OfBytesLE bs 16))) := by
  conv_lhs => rw [← leBytes128_pair_of_len32 hlen]
  rw [AtomSep.ptsTo_append]
  · simp [Arm64.leBytes128]
  · simp [Arm64.leBytes128]

private theorem msgKeys_ab_rel {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout 80 protoChainKeyMsgKeys_hints.chunks ab) :
    (ab 0 + 32#64) + 28#64 = ab 1 + 4#64 ∧ ab 0 + 60#64 = ab 1 + 4#64 := by
  obtain ⟨sp0, _, rfl⟩ := hab
  have h0 : frameChunksAb sp0 80 protoChainKeyMsgKeys_hints.chunks 0 = sp0 + (-80#64) := by
    dsimp only [frameChunksAb]; congr 1
  have h1 : frameChunksAb sp0 80 protoChainKeyMsgKeys_hints.chunks 1 = sp0 + (-24#64) := by
    dsimp only [frameChunksAb]; congr 1
  rw [h0, h1]
  constructor <;> bv_omega

theorem chain_key_message_keys_atom_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (physAvail slotsAvail stackNeed : Nat)
    (hstack : 80 + max 5120 m.mallocStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hck : ctx ⊢ ProtocolChainKeyMsgKeysCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr chainKeyMessageKeysAtom.id) ctx
      (chainKeyMessageKeysCallSpec F m.Heap m.Block ckPtr sretPtr dqCk ck
        physAvail slotsAvail stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded chainKeyMessageKeysAtom pl := hck
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded chainKeyMessageKeysAtom pl :=
    ctx_entails_atomVeneersLoaded (hpl.no_veneers chainKeyMessageKeysAtom.id)
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hhmac := hmac_sha256_atom_ok_gen F (m.Heap physAvail slotsAvail) ckPtr dqCk .full
    (keyToBytes32 ck.key) [0x01#8] hcrypto hpl.no_veneers
    (hextCrypto.sha256_compress_ok physAvail slotsAvail) hmemcpy hmemset
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hseed32 : (hmacWith F (keyToBytes32 ck.key) [0x01#8]).length = 32 :=
    hmacWith_length F (keyToBytes32 ck.key) [0x01#8]
  let callees : List (Arm64ExtCallee onExit ctx protoChainKeyMsgKeys_ccTable .sysv) := [
    Arm64ExtCallee.ofAbiCallOk 0 1 5 1 (pl.atomAddr hmacSha256Atom.id)
      (hmacSha256V5Pre (m.Heap physAvail slotsAvail) ckPtr dqCk .full (keyToBytes32 ck.key) [0x01#8])
      (hmacSha256V5Post F (m.Heap physAvail slotsAvail) ckPtr dqCk .full (keyToBytes32 ck.key) [0x01#8])
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hhmac (hCc := by decide +kernel),
    Arm64ExtCallee.ofAbiCallOk 1 2 0 0 (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      (fun _ => emp) (fun _ _ => emp)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim (hCc := by decide +kernel),
    Arm64ExtCallee.ofAbiCallOk 2 3 2 1 (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      (rdlAllocV5Pre m.Heap physAvail slotsAvail)
      (rdlAllocV5Post m.Heap m.Block physAvail slotsAvail)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc (hCc := by decide +kernel)
  ]
  let extraSym : ProofLib.V4.SymId → BitVec 64 := fun s =>
    if s == 3 then pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" else 0#64
  let entryStack := 80 + max 5120 m.mallocStackNeed
  have hLinked := arm64ProgLinked_midFn_ext
    (entrySym := 10) (entryCcId := 0) (entryAddr := pl.atomAddr chainKeyMessageKeysAtom.id)
    (entryStack := entryStack) (cc := protoChainKeyMsgKeys_cc) (fn := protoChainKeyMsgKeys_l2)
    (abPred := FrameChunksAbLayout 80 protoChainKeyMsgKeys_hints.chunks)
    (callees := callees) (extraSymAddr := extraSym)
    (hEntryCc := by decide +kernel)
    (hNodup := by dsimp only [List.map, callees, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
    (hSelfNotIn := by dsimp only [List.map, callees, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
    (fun envCtx _ _ _ hEnvCalls =>
      protoChainKeyMsgKeys_lowerSoundWith onExit pl ctx envCtx (max 5120 m.mallocStackNeed)
        (fun d => Arm64ExtCallee.stackOf 10 entryStack callees d.sym)
        hcode hven
        (by
          intro d hd
          simp only [protoChainKeyMsgKeys_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl <;>
            simp [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk,
              VerifiedLibraries.RustStd.rustNoAllocShimSpec, VerifiedLibraries.RustStd.rdlAllocSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [protoChainKeyMsgKeys_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl
          · simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk, extraSym,
              hmacSha256Atom, LinkPlacement.isUndefWeakTarget]; rfl
          · simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk, extraSym,
              LinkPlacement.isUndefWeakTarget]
          · simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk, extraSym,
              LinkPlacement.isUndefWeakTarget]
          · simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk, extraSym,
              LinkPlacement.isUndefWeakTarget])))
  have hRes := abiCallOk_of_wpProgCall_sret_first hLinked
    (sym := 10) (ccId := 0) (cc := protoChainKeyMsgKeys_cc) (nArgs := 1) (tp := 0#64)
    (abiSpec := chainKeyMessageKeysCallSpec F m.Heap m.Block ckPtr sretPtr dqCk ck
      physAvail slotsAvail stackNeed)
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide +kernel)
    (by simpa [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk, entryStack,
      chainKeyMessageKeysCallSpec] using hstack)
    (fun sret xs => match xs with
      | [a0] => (chainKeyMessageKeysCallSpec F m.Heap m.Block ckPtr sretPtr dqCk ck
          physAvail slotsAvail stackNeed).pre { x8 := sret, x0 := a0 }
      | _ => ⌜False⌝)
    (fun sret xs => match xs with
      | [a0] => (chainKeyMessageKeysCallSpec F m.Heap m.Block ckPtr sretPtr dqCk ck
          physAvail slotsAvail stackNeed).post { x8 := sret, x0 := a0 } default
      | _ => ⌜False⌝)
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun sret xs hLen => by
      match xs with
      | [a0] =>
        dsimp only [chainKeyMessageKeysCallSpec, ChainKeyAt]
        prog_inline
        intro ab hab
        obtain ⟨habRel1, habRel2⟩ := msgKeys_ab_rel hab
        prog_alloca_split (ab 1) into [4, 1, 3]
        ipm enter as [[hctx, pure hpre, hsret, [pure hckBnd, hckKey, hckIdx], hheap],
                      [pure hab0, hab0u, pure hab1, [hab1a, hab1b, hab1c], _]]
        rcases hpre with ⟨hx0, hx8, hsretAl, hsretBnd, hpa, hsa⟩
        subst hx0 hx8
        ipm exit
        prog_enter
        prog_steps_block
        rw [show ab (0 + 1) + 4#64 = ab 0 + 60#64 from habRel2.symm]
        prog_ext_call! => _ret
        · refine ⟨rfl, by simp [hkey32], rfl, by omega, by omega, by simp [hkey32], ?_, by decide +kernel⟩
          rw [habRel2]; simp only [List.length_cons, List.length_nil]; bv_omega
        prog_steps_block
        prog_ext_call! => _
        prog_steps_block
        prog_ext_call! => newBuf
        ipm enter as [[pure hnew, hnewBuf, hblk, hheap], hrest]
        rcases hnew with ⟨hnewNe, hnewAl, hnewVa, hnewBnd⟩
        rw [show (32#64).toNat = 32 from rfl] at hnewVa hnewBnd
        ipm exit
        rw [show (32#64).toNat = 32 from rfl]
        prog_steps_block
        prog_branch
        have hsr88 : ptsToUninit sret 88 =
            (ptsToUninit sret 4 ∗ ptsToUninit (sret + 4#64) 4 ∗
             ptsToUninit (sret + 8#64) 8 ∗ ptsToUninit (sret + 16#64) 8 ∗
             ptsToUninit (sret + 24#64) 8 ∗ ptsToUninit (sret + 32#64) 4 ∗
             ptsToUninit (sret + 36#64) 52) := by
          rw [AtomSep.ptsToUninit_add (addr := sret) (m := 4) (n := 84) (by omega),
              AtomSep.ptsToUninit_add (addr := sret + 4#64) (m := 4) (n := 80) (by bv_omega),
              AtomSep.ptsToUninit_add (addr := sret + 4#64 + 4#64) (m := 8) (n := 72) (by bv_omega),
              AtomSep.ptsToUninit_add (addr := sret + 4#64 + 4#64 + 8#64) (m := 8) (n := 64) (by bv_omega),
              AtomSep.ptsToUninit_add (addr := sret + 4#64 + 4#64 + 8#64 + 8#64) (m := 8) (n := 56) (by bv_omega),
              AtomSep.ptsToUninit_add (addr := sret + 4#64 + 4#64 + 8#64 + 8#64 + 8#64) (m := 4) (n := 52) (by bv_omega),
              show sret + 4#64 + 4#64 = sret + 8#64 by bv_omega,
              show sret + 8#64 + 8#64 = sret + 16#64 by bv_omega,
              show sret + 16#64 + 8#64 = sret + 24#64 by bv_omega,
              show sret + 24#64 + 8#64 = sret + 32#64 by bv_omega,
              show sret + 32#64 + 4#64 = sret + 36#64 by bv_omega]
        have hnb32 : ptsToUninit newBuf 32 =
            (ptsToUninit newBuf 16 ∗ ptsToUninit (newBuf + 16#64) 16) :=
          AtomSep.ptsToUninit_add (addr := newBuf) (m := 16) (n := 16) (by omega)
        rw [hsr88, hnb32, ptsTo_split_v128_pair hseed32]
        prog_enter
        prog_pure
        prog_materialize (sret + 4#64)
        intro pad4 hp4
        prog_materialize (sret + 36#64)
        intro tail52 ht52
        prog_steps_block
        dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128, matchGprList]
        rw [show ab 0 + 60#64 = ab (0 + 1) + 4#64 from habRel2]
        prog_reclaim
        dsimp only [MessageKeyGeneratorOwn, ChainKey.messageKeys,
          chainHmac, messageKeySeed, RustVecU8Own, ChainKeyAt]
        refine Entails.trans ?_ (sepExists_intro _ (physAvail - mallocPhysCost 32))
        refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - mallocSlotsCost 32))
        refine Entails.trans ?_ (pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl)
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad4))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ tail52))
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hsretAl, hsretBnd, hp4, ht52⟩ Entails.rfl))
        have hvec : (ptsTo (sret + 8#64) .full (Arm64.leBytes64 32#64) ∗
            ptsTo (sret + 16#64) .full (Arm64.leBytes64 newBuf) ∗
            ptsTo (sret + 24#64) .full (Arm64.leBytes64 32#64) ∗
            ptsTo newBuf .full (Arm64.leBytes128 (Arm64.word128OfBytesLE (hmacWith F (keyToBytes32 ck.key) [1#8]) 0)) ∗
            ptsTo (newBuf + 16#64) .full (Arm64.leBytes128 (Arm64.word128OfBytesLE (hmacWith F (keyToBytes32 ck.key) [1#8]) 16)) ∗
            m.Block newBuf 32) ⊢
            RustVecU8Own m.Block (sret + 8#64) .full (hmacWith F (keyToBytes32 ck.key) [1#8]) := by
          unfold RustVecU8Own
          refine Entails.trans ?_ (sepExists_intro _ 32)
          refine Entails.trans ?_ (sepExists_intro _ newBuf)
          refine pure_sepConj_intro_left ⟨by bv_omega, by omega, by decide +kernel, hnewNe, by omega⟩ ?_
          rw [hseed32, show sret + 24#64 = (sret + 8#64) + 16#64 by bv_omega,
              show sret + 16#64 = (sret + 8#64) + 8#64 by bv_omega,
              ptsTo_split_v128_pair hseed32]
          simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.sub_self, AtomSep.ptsToUninit_zero, emp_sepConj,
            ptsToU64]
          sep_perm
        have hck' : (ptsTo a0 dqCk (keyToBytes32 ck.key) ∗ ptsToU32 (a0 + 32#64) dqCk ck.index) ⊢
            (⌜a0.toNat + 36 ≤ 2 ^ 64⌝ ∗ ptsTo a0 dqCk (keyToBytes32 ck.key) ∗ ptsToU32 (a0 + 32#64) dqCk ck.index) :=
          pure_sepConj_intro_left hckBnd Entails.rfl
        change _ ⊢ ((ptsToU32 sret .full 1#32 ∗ ptsTo (sret + 4#64) .full pad4 ∗
          RustVecU8Own m.Block (sret + 8#64) .full (hmacWith F (keyToBytes32 ck.key) [1#8]) ∗
          ptsToU32 (sret + 32#64) .full ck.index ∗ ptsTo (sret + 36#64) .full tail52) ∗
          (⌜a0.toNat + 36 ≤ 2 ^ 64⌝ ∗ ptsTo a0 dqCk (keyToBytes32 ck.key) ∗ ptsToU32 (a0 + 32#64) dqCk ck.index) ∗
          m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32))
        dsimp only [ptsToU32]
        sep_rw [hvec, hck']
        sep_perm)
    (hSig := by
      change ProofLib.Arm64.V4.callConvToCallSig? protoChainKeyMsgKeys_cc entryStack .sysv = _
      rfl)
  simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees,
    Arm64ExtCallee.ofAbiCallOk] using hRes

theorem chain_key_message_keys_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (physAvail slotsAvail stackNeed : Nat)
    (hstack : 80 + max 5120 m.mallocStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr chainKeyMessageKeysAtom.id) ctx
      (chainKeyMessageKeysCallSpec F m.Heap m.Block ckPtr sretPtr dqCk ck
        physAvail slotsAvail stackNeed) :=
  chain_key_message_keys_atom_of_ctx_ok m F ckPtr sretPtr dqCk ck physAvail slotsAvail stackNeed
    hstack hpl (Entails.trans hrat protocolRatchetPqxdhCtx_to_ckMsgKeys)
    hcrypto hrt hm hextCrypto hmemset

theorem chain_key_message_keys_sym_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (physAvail slotsAvail stackNeed : Nat)
    (hstack : 80 + max 5120 m.mallocStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hck : ctx ⊢ ProtocolChainKeyMsgKeysCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr chainKeyMessageKeysSym) ctx
      (chainKeyMessageKeysCallSpec F m.Heap m.Block ckPtr sretPtr dqCk ck
        physAvail slotsAvail stackNeed) := by
  unfold chainKeyMessageKeysSym
  rw [hpl.sym_17]
  exact chain_key_message_keys_atom_of_ctx_ok m F ckPtr sretPtr dqCk ck physAvail slotsAvail
    stackNeed hstack hpl hck hcrypto hrt hm hextCrypto hmemset

theorem chain_key_message_keys_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (physAvail slotsAvail stackNeed : Nat)
    (hstack : 80 + max 5120 m.mallocStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr chainKeyMessageKeysSym) ctx
      (chainKeyMessageKeysCallSpec F m.Heap m.Block ckPtr sretPtr dqCk ck
        physAvail slotsAvail stackNeed) :=
  chain_key_message_keys_sym_of_ctx_ok m F ckPtr sretPtr dqCk ck physAvail slotsAvail stackNeed
    hstack hpl (Entails.trans hrat protocolRatchetPqxdhCtx_to_ckMsgKeys)
    hcrypto hrt hm hextCrypto hmemset

/-! ## 3. `ChainKey::next_chain_key` (`P115`, `0x266634`, `29i`) -/

/-- `ChainKey::next_chain_key(&self @ x0, sret @ x8)` (`rfl`-aligned with
`Cli.SpqrSendExtDeps.chainKeyNextChainKeyCallSpec`). -/
@[expose] def chainKeyNextChainKeyCallSpec (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ckPtr ∧ rb.x8 = sretPtr ∧
      ck.index ≠ BitVec.allOnes 32 ∧
      sretPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 36 ∗
    ChainKeyAt ckPtr dqCk ck ∗
    heap pa sa
  post := fun _ _ =>
    ChainKeyAt sretPtr .full
      ⟨bytesToKey32 (chainHmac F ck.key chainKeySeed), ck.index + 1⟩ ∗
    ChainKeyAt ckPtr dqCk ck ∗
    heap pa sa

#derive_abi_frames chainKeyNextChainKeyCallSpec

theorem chain_key_next_chain_key_atom_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (pa sa stackNeed : Nat) (hstack : 5200 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hck : ctx ⊢ ProtocolChainKeyNextCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr chainKeyNextChainKeyAtom.id) ctx
      (chainKeyNextChainKeyCallSpec F heap ckPtr sretPtr dqCk ck pa sa stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded chainKeyNextChainKeyAtom pl := hck
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded chainKeyNextChainKeyAtom pl :=
    ctx_entails_atomVeneersLoaded (hpl.no_veneers chainKeyNextChainKeyAtom.id)
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  have hhmac := hmac_sha256_atom_ok_gen F (heap pa sa) ckPtr dqCk .full
    (keyToBytes32 ck.key) [chainKeySeed] hcrypto hpl.no_veneers
    (hextCrypto.sha256_compress_ok pa sa) hmemcpy hmemset
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hnext32 : (hmacWith F (keyToBytes32 ck.key) [chainKeySeed]).length = 32 :=
    hmacWith_length F (keyToBytes32 ck.key) [chainKeySeed]
  let callees : List (Arm64ExtCallee onExit ctx protoChainKeyNext_ccTable .sysv) := [
    Arm64ExtCallee.ofAbiCallOk 0 1 5 1 (pl.atomAddr hmacSha256Atom.id)
      (hmacSha256V5Pre (heap pa sa) ckPtr dqCk .full (keyToBytes32 ck.key) [chainKeySeed])
      (hmacSha256V5Post F (heap pa sa) ckPtr dqCk .full (keyToBytes32 ck.key) [chainKeySeed])
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hhmac (hCc := by decide +kernel)
  ]
  let extraSym : ProofLib.V4.SymId → BitVec 64 := fun s =>
    if s == 1 then pl.atomAddr LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_321AtomId
    else if s == 2 then pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
    else 0#64
  have hLinked := arm64ProgLinked_midFn_ext
    (entrySym := 10) (entryCcId := 0) (entryAddr := pl.atomAddr chainKeyNextChainKeyAtom.id)
    (entryStack := 5200) (cc := protoChainKeyNext_cc) (fn := protoChainKeyNext_l2)
    (abPred := FrameChunksAbLayout 80 protoChainKeyNext_hints.chunks)
    (callees := callees) (extraSymAddr := extraSym)
    (hEntryCc := by decide +kernel)
    (hNodup := by dsimp only [List.map, callees, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
    (hSelfNotIn := by dsimp only [List.map, callees, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
    (fun envCtx hSym _ _ hEnvCalls =>
      protoChainKeyNext_lowerSoundWith onExit pl ctx envCtx 5120
        (fun d => Arm64ExtCallee.stackOf 10 5200 callees d.sym)
        hcode hven
        (by
          intro d hd
          simp only [protoChainKeyNext_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;>
            simp [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [protoChainKeyNext_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk, extraSym,
              hmacSha256Atom, LinkPlacement.isUndefWeakTarget]; rfl
          · simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk, extraSym,
              LinkPlacement.isUndefWeakTarget]))
        (by
          intro d hd
          simp only [protoChainKeyNext_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl
          simp [hSym, Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk, extraSym]))
  have hRes := abiCallOk_of_wpProgCall_sret_first hLinked
    (sym := 10) (ccId := 0) (cc := protoChainKeyNext_cc) (nArgs := 1) (tp := 0#64)
    (abiSpec := chainKeyNextChainKeyCallSpec F heap ckPtr sretPtr dqCk ck pa sa stackNeed)
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide +kernel)
    (by simpa [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk,
      chainKeyNextChainKeyCallSpec] using hstack)
    (fun sret xs => match xs with
      | [a0] => (chainKeyNextChainKeyCallSpec F heap ckPtr sretPtr dqCk ck pa sa stackNeed).pre
          { x8 := sret, x0 := a0 }
      | _ => ⌜False⌝)
    (fun sret xs => match xs with
      | [a0] => (chainKeyNextChainKeyCallSpec F heap ckPtr sretPtr dqCk ck pa sa stackNeed).post
          { x8 := sret, x0 := a0 } default
      | _ => ⌜False⌝)
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun sret xs hLen => by
      match xs with
      | [a0] =>
        dsimp only [chainKeyNextChainKeyCallSpec, ChainKeyAt]
        prog_inline
        intro ab hab
        prog_alloca_split (ab 0) into [12, 32, 1, 3]
        ipm enter as [[hctx, pure hpre, hsret, [pure hckBnd, hckKey, hckIdx], hheap],
                      [pure hab0, [hab0a, hab0b, hab0c, hab0d], _]]
        rcases hpre with ⟨hx0, hx8, hidxNe, hsret36⟩
        subst hx0 hx8
        ipm exit
        prog_enter
        prog_steps_block
        rw [show Val.encodeLE ProofLib.V4.MemW.w8 (Val.int ProofLib.V4.W.w8 2#8) = [chainKeySeed] from rfl]
        prog_ext_call! => _ret
        · refine ⟨rfl, by simp [hkey32], rfl, by bv_omega, by omega, by simp [hkey32], ?_, by decide +kernel⟩
          simp only [List.length_cons, List.length_nil]; bv_omega
        prog_steps_block
        prog_branch
        have hsr36 : ptsToUninit sret 36 =
            (ptsToUninit sret 16 ∗ ptsToUninit (sret + 16#64) 16 ∗ ptsToUninit (sret + 32#64) 4) := by
          rw [AtomSep.ptsToUninit_add (addr := sret) (m := 16) (n := 20) (by omega),
              AtomSep.ptsToUninit_add (addr := sret + 16#64) (m := 16) (n := 4) (by bv_omega),
              show sret + 16#64 + 16#64 = sret + 32#64 by bv_omega]
        rw [hsr36, ptsTo_split_v128_pair hnext32,
            show (ab 0 + 12#64) + 16#64 = ab 0 + 28#64 by bv_omega]
        prog_enter
        prog_steps_block
        dsimp only [Val.encodeLE, matchGprList, chainHmac]
        prog_reclaim
        rw [keyToBytes32_bytesToKey32 hnext32, ptsTo_split_v128_pair hnext32]
        have hsr : (ptsTo sret .full (Arm64.leBytes128 (Arm64.word128OfBytesLE (hmacWith F (keyToBytes32 ck.key) [chainKeySeed]) 0)) ∗
            ptsTo (sret + 16#64) .full (Arm64.leBytes128 (Arm64.word128OfBytesLE (hmacWith F (keyToBytes32 ck.key) [chainKeySeed]) 16)) ∗
            ptsTo (sret + 32#64) .full (Arm64.leBytes32 (ck.index + 1#32))) ⊢
            (⌜sret.toNat + 36 ≤ 2 ^ 64⌝ ∗
              (ptsTo sret .full (Arm64.leBytes128 (Arm64.word128OfBytesLE (hmacWith F (keyToBytes32 ck.key) [chainKeySeed]) 0)) ∗
                ptsTo (sret + 16#64) .full (Arm64.leBytes128 (Arm64.word128OfBytesLE (hmacWith F (keyToBytes32 ck.key) [chainKeySeed]) 16))) ∗
              ptsToU32 (sret + 32#64) .full (ck.index + 1)) := by
          refine pure_sepConj_intro_left hsret36 ?_
          dsimp only [ptsToU32]
          sep_perm
        have hck' : (ptsTo a0 dqCk (keyToBytes32 ck.key) ∗ ptsToU32 (a0 + 32#64) dqCk ck.index) ⊢
            (⌜a0.toNat + 36 ≤ 2 ^ 64⌝ ∗ ptsTo a0 dqCk (keyToBytes32 ck.key) ∗
              ptsToU32 (a0 + 32#64) dqCk ck.index) := pure_sepConj_intro_left hckBnd Entails.rfl
        sep_rw [hsr, hck']
        sep_perm)
    (hSig := by
      change ProofLib.Arm64.V4.callConvToCallSig? protoChainKeyNext_cc 5200 .sysv = _
      rfl)
  simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees,
    Arm64ExtCallee.ofAbiCallOk] using hRes

theorem chain_key_next_chain_key_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (pa sa stackNeed : Nat) (hstack : 5200 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr chainKeyNextChainKeyAtom.id) ctx
      (chainKeyNextChainKeyCallSpec F heap ckPtr sretPtr dqCk ck pa sa stackNeed) :=
  chain_key_next_chain_key_atom_of_ctx_ok F heap ckPtr sretPtr dqCk ck pa sa stackNeed hstack
    hpl (Entails.trans hrat protocolRatchetPqxdhCtx_to_ckNext) hcrypto hrt hextCrypto hmemset

theorem chain_key_next_chain_key_sym_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (pa sa stackNeed : Nat) (hstack : 5200 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hck : ctx ⊢ ProtocolChainKeyNextCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
      (chainKeyNextChainKeyCallSpec F heap ckPtr sretPtr dqCk ck pa sa stackNeed) := by
  unfold chainKeyNextChainKeySym
  rw [hpl.sym_18]
  exact chain_key_next_chain_key_atom_of_ctx_ok F heap ckPtr sretPtr dqCk ck pa sa stackNeed
    hstack hpl hck hcrypto hrt hextCrypto hmemset

theorem chain_key_next_chain_key_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (pa sa stackNeed : Nat) (hstack : 5200 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
      (chainKeyNextChainKeyCallSpec F heap ckPtr sretPtr dqCk ck pa sa stackNeed) :=
  chain_key_next_chain_key_sym_of_ctx_ok F heap ckPtr sretPtr dqCk ck pa sa stackNeed hstack
    hpl (Entails.trans hrat protocolRatchetPqxdhCtx_to_ckNext) hcrypto hrt hextCrypto hmemset

end LibsignalBinary.Proofs.Protocol.RatchetKeys1
