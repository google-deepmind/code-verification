/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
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
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import ProofLib.VDec
import GeneratedLean.VDec.ProtoChainKeyMsgKeysDecomp
import GeneratedLean.VDec.ProtoChainKeyNextDecomp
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
open VDec.IR (IRReaches)
open VDec.Lift (
  abiCallSpec abiCallSpecSret calleeEnvOfList calleeAbiEnv_ofList
  calleeEntryOk_abi calleeEntryOk_abi_atom liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds
)
open GeneratedLean.VDec.ProtoChainKeyMsgKeysDecomp (
  protoChainKeyMsgKeysMachCFG protoChainKeyMsgKeysHints protoChainKeyMsgKeysIR
  protoChainKeyMsgKeys_decompiled protoChainKeyMsgKeys_all64
)
open GeneratedLean.VDec.ProtoChainKeyNextDecomp (
  protoChainKeyNextMachCFG protoChainKeyNextHints protoChainKeyNextIR
  protoChainKeyNext_decompiled protoChainKeyNext_all64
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
  decide

private theorem clamp_high_idemp :
    ∀ b : BitVec 8, (((b &&& 127#8) ||| 64#8) &&& 127#8) ||| 64#8 = (b &&& 127#8) ||| 64#8 := by
  decide

private theorem clampScalarBytes_clampScalar_vec (v : List.Vector (BitVec 8) 32) :
    VerifiedLibraries.Common.clampScalarBytes (CryptoGames.Ratchet.clampScalar v).toList =
      VerifiedLibraries.Common.clampScalarBytes v.toList := by
  rcases v with ⟨l, hl⟩
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> (try simp at hl)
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
  let spec0 := chainKeyMessageKeysCallSpec F m.Heap m.Block ckPtr sretPtr dqCk ck
    physAvail slotsAvail (80 + max 5120 m.mallocStackNeed)
  refine AbiCallOk.conseq (spec := spec0) hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hcode : ctx ⊢ CodeAtomLoaded chainKeyMessageKeysAtom pl := hck
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hseed32 : (hmacWith F (keyToBytes32 ck.key) [0x01#8]).length = 32 :=
    hmacWith_length F (keyToBytes32 ck.key) [0x01#8]
  let callees := calleeEnvOfList pl protoChainKeyMsgKeysMachCFG.symSigs
    [ fun spec => spec = abiCallSpec 2 1 (VerifiedLibraries.RustStd.rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed),
      fun spec => spec = abiCallSpec 0 0 VerifiedLibraries.RustStd.rustNoAllocShimSpec,
      fun spec => ∃ dst dptr, spec = abiCallSpec 5 1 (hmacSha256Spec F (m.Heap physAvail slotsAvail) dst ckPtr dptr dqCk .full (keyToBytes32 ck.key) [0x01#8]) ]
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds
    chainKeyMessageKeysAtom protoChainKeyMsgKeysMachCFG protoChainKeyMsgKeysHints protoChainKeyMsgKeysIR
    callees spec0 1 0 (max 5120 m.mallocStackNeed) hcode
    protoChainKeyMsgKeys_decompiled protoChainKeyMsgKeys_all64 rfl rfl rfl (hstack := rfl)
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (calleeAbiEnv_ofList fun i _ h => match i with
      | 0 => by
        cases h
        exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers chainKeyMessageKeysAtom.id r.offset)
          fun _ hs => ⟨_, hs, {}, by dsimp [VerifiedLibraries.RustStd.rdlAllocSpec]; omega, halloc⟩
      | 1 => by
        cases h
        exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers chainKeyMessageKeysAtom.id r.offset)
          fun _ hs => ⟨_, hs, {}, by dsimp [VerifiedLibraries.RustStd.rustNoAllocShimSpec]; omega, hshim⟩
      | 2 => by
        cases h
        exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers chainKeyMessageKeysAtom.id r.offset)
          fun _ ⟨dst, dptr, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [hmacSha256Spec]; omega,
            hmac_sha256_atom_ok F (m.Heap physAvail slotsAvail) dst ckPtr dptr dqCk .full
              (keyToBytes32 ck.key) [0x01#8] hcrypto hpl.no_veneers
              (hextCrypto.sha256_compress_ok physAvail slotsAvail) hmemcpy hmemset⟩
      | _ + 3 => by cases h)
    ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  intro ab args hab
  have hmain : ∀ sret a0 : BitVec 64,
      IRReaches protoChainKeyMsgKeysIR callees ab
        (fun rv => VDec.Lift.abiCallPostSret spec0 [.i64 sret, .i64 a0] 0 rv ∗ VDec.IR.allocasUninit ab protoChainKeyMsgKeysIR.allocas 0)
        0 [.i64 sret, .i64 a0]
        (spec0.pre { x8 := sret, x0 := a0 } ∗ VDec.IR.allocasUninit ab protoChainKeyMsgKeysIR.allocas 0)
        (tailPost := VDec.Lift.abiCallPostSret spec0 [.i64 sret, .i64 a0] 0) := by
    intro sret a0
    rw [show protoChainKeyMsgKeysIR.allocas = [32, 4] from rfl]
    dsimp only [spec0, chainKeyMessageKeysCallSpec, ChainKeyAt, VDec.IR.allocasUninit]
    ir_pure_left ⟨hx0, hx8, hsretAl, hsretBnd, hpa, hsa⟩; subst hx0 hx8
    ir_pure_left hckBnd
    have hab0 := (hab 0 32 rfl).2
    have hab1 := (hab 1 4 rfl).2
    dsimp only [Arm64.USER_VA_LIMIT] at hab0 hab1
    have hsp1 : ptsToUninit (ab 1) 4 = (ptsToUninit (ab 1) 1 ∗ ptsToUninit (ab 1 + 1#64) 3) :=
      AtomSep.ptsToUninit_add (addr := ab 1) (m := 1) (n := 3) (by omega)
    rw [hsp1]
    ir_enter; ir_steps
    ir_call (abiCallSpec 5 1 (hmacSha256Spec F (m.Heap physAvail slotsAvail) (ab 0) a0 (ab 1) dqCk .full
        (keyToBytes32 ck.key) [0x01#8])) with _hret
    · ir_steps
      ir_call (abiCallSpec 0 0 VerifiedLibraries.RustStd.rustNoAllocShimSpec)
      swap; · rfl
      ir_steps
      ir_call (abiCallSpec 2 1 (VerifiedLibraries.RustStd.rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed)) with newBuf
      · ir_steps; ir_branch hoom
        · ir_pure_left ⟨hne, _, _⟩
          exfalso; exact hne (by simpa [beq_iff_eq] using hoom)
        · ir_pure_left ⟨hnewNe, _, hnewBnd⟩
          rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl] at hnewBnd ⊢
          have hsr88 : ptsToUninit sret 88 =
              (ptsToUninit sret 4 ∗ ptsToUninit (sret + 4#64) 4 ∗ ptsToUninit (sret + 8#64) 28 ∗ ptsToUninit (sret + 36#64) 52) := by
            rw [AtomSep.ptsToUninit_add (addr := sret) (m := 4) (n := 84) (by omega),
              AtomSep.ptsToUninit_add (addr := sret + 4#64) (m := 4) (n := 80) (by bv_omega),
              AtomSep.ptsToUninit_add (addr := sret + 4#64 + 4#64) (m := 28) (n := 52) (by bv_omega),
              show sret + 4#64 + 4#64 = sret + 8#64 by bv_omega,
              show sret + 8#64 + 28#64 = sret + 36#64 by bv_omega]
          rw [hsr88]
          refine IRReaches.bupd_post ?_
          ir_enter
          ir_materialize_uninit (sret + 4#64) pad4 hp4
          ir_materialize_uninit (sret + 36#64) tail52 ht52
          ir_steps
          simp only [VDec.Lift.abiCallPostSret]
          dsimp only [MessageKeyGeneratorOwn, ChainKey.messageKeys,
            chainHmac, messageKeySeed, RustVecU8Own, ChainKeyAt]
          sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0) (hmacWith F (keyToBytes32 ck.key) [0x01#8]),
            AtomSep.ptsTo_uninit_of_full (ab 1) [0x01#8]]
          refine Entails.trans ?_ (AtomSep.bupd_intro _)
          rw [hseed32, show ([0x01#8] : List (BitVec 8)).length = 1 from rfl,
            show BitVec.zeroExtend 64 32#32 = 32#64 from rfl,
            show BitVec.truncate 32 (BitVec.zeroExtend 64 1#32) = 1#32 from rfl,
            show BitVec.truncate 32 (BitVec.zeroExtend 64 ck.index) = ck.index by bv_omega]
          refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ (physAvail - mallocPhysCost 32)))
          refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ (slotsAvail - mallocSlotsCost 32)))
          refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl))
          refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _ (sepExists_intro _ pad4)))
          refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _ (sepExists_intro _ tail52)))
          refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _ (pure_sepConj_intro_left ⟨hsretAl, hsretBnd, hp4, ht52⟩ Entails.rfl)))
          have hvec : (ptsToU64 (sret + 8#64) .full 32#64 ∗ ptsToU64 (sret + 8#64 + 8#64) .full newBuf ∗
              ptsToU64 (sret + 24#64) .full 32#64 ∗ ptsTo newBuf .full (hmacWith F (keyToBytes32 ck.key) [0x01#8]) ∗ m.Block newBuf 32) ⊢
              RustVecU8Own m.Block (sret + 8#64) .full (hmacWith F (keyToBytes32 ck.key) [0x01#8]) := by
            unfold RustVecU8Own
            refine Entails.trans ?_ (sepExists_intro _ 32)
            refine Entails.trans ?_ (sepExists_intro _ newBuf)
            refine pure_sepConj_intro_left ⟨by bv_omega, by omega, by decide, hnewNe, by omega⟩ ?_
            rw [hseed32, show sret + 24#64 = (sret + 8#64) + 16#64 by bv_omega]
            simp only [↓reduceIte, Nat.sub_self, AtomSep.ptsToUninit_zero, emp_sepConj]; exact Entails.rfl
          have hck : (ptsTo a0 dqCk (keyToBytes32 ck.key) ∗ ptsToU32 (a0 + 32#64) dqCk ck.index) ⊢
              (⌜a0.toNat + 36 ≤ 2 ^ 64⌝ ∗ ptsTo a0 dqCk (keyToBytes32 ck.key) ∗ ptsToU32 (a0 + 32#64) dqCk ck.index) :=
            pure_sepConj_intro_left hckBnd Entails.rfl
          change _ ⊢ ((ptsToU32 sret .full 1#32 ∗ ptsTo (sret + 4#64) .full pad4 ∗
            RustVecU8Own m.Block (sret + 8#64) .full (hmacWith F (keyToBytes32 ck.key) [0x01#8]) ∗
            ptsToU32 (sret + 32#64) .full ck.index ∗ ptsTo (sret + 36#64) .full tail52) ∗
            (⌜a0.toNat + 36 ≤ 2 ^ 64⌝ ∗ ptsTo a0 dqCk (keyToBytes32 ck.key) ∗ ptsToU32 (a0 + 32#64) dqCk ck.index) ∗
            m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32)) ∗ _
          sep_rw [hvec, hck]; sep_perm
      · rfl
      · exact ⟨by decide, by decide, by decide, by decide, by simpa using hpa, by simpa using hsa⟩
    · exact ⟨ab 0, ab 1, rfl⟩
    · exact ⟨rfl, rfl, by simp [hkey32], rfl, rfl, by omega, by omega, by omega, by simp; omega, by decide⟩
  cases hpack : VDec.Lift.packArgsSret 1 args with
  | none =>
    change IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsSret 1 args) ⌜False⌝ _ ∗ _) _
    rw [hpack]; dsimp only [Option.elim]; ir_pure_left h; exact h.elim
  | some _ =>
    rcases args with _ | ⟨v8, r0⟩; · simp [VDec.Lift.packArgsSret] at hpack
    cases v8 <;> try simp [VDec.Lift.packArgsSret] at hpack
    rcases r0 with _ | ⟨v0, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v0 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r1 with _ | _ <;> try simp [VDec.Lift.packArgsAux] at hpack
    exact hmain _ _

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
  let spec0 := chainKeyNextChainKeyCallSpec F heap ckPtr sretPtr dqCk ck pa sa 5200
  refine AbiCallOk.conseq (spec := spec0) hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hcode : ctx ⊢ CodeAtomLoaded chainKeyNextChainKeyAtom pl := hck
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hnext32 : (hmacWith F (keyToBytes32 ck.key) [chainKeySeed]).length = 32 :=
    hmacWith_length F (keyToBytes32 ck.key) [chainKeySeed]
  let callees := calleeEnvOfList pl protoChainKeyNextMachCFG.symSigs
    [ fun spec => ∃ dst dptr, spec = abiCallSpec 5 1 (hmacSha256Spec F (heap pa sa) dst ckPtr dptr dqCk .full (keyToBytes32 ck.key) [chainKeySeed]) ]
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds
    chainKeyNextChainKeyAtom protoChainKeyNextMachCFG protoChainKeyNextHints protoChainKeyNextIR
    callees spec0 1 0 5120 hcode
    protoChainKeyNext_decompiled protoChainKeyNext_all64 rfl rfl rfl (hstack := rfl)
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (calleeAbiEnv_ofList fun i _ h => match i with
      | 0 => by
        cases h
        exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hpl.no_veneers chainKeyNextChainKeyAtom.id r.offset)
          fun _ ⟨dst, dptr, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [hmacSha256Spec]; omega,
            hmac_sha256_atom_ok F (heap pa sa) dst ckPtr dptr dqCk .full
              (keyToBytes32 ck.key) [chainKeySeed] hcrypto hpl.no_veneers
              (hextCrypto.sha256_compress_ok pa sa) hmemcpy hmemset⟩
      | _ + 1 => by cases h)
    ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  intro ab args hab
  have hmain : ∀ sret a0 : BitVec 64,
      IRReaches protoChainKeyNextIR callees ab
        (fun rv => VDec.Lift.abiCallPostSret spec0 [.i64 sret, .i64 a0] 0 rv ∗ VDec.IR.allocasUninit ab protoChainKeyNextIR.allocas 0)
        0 [.i64 sret, .i64 a0]
        (spec0.pre { x8 := sret, x0 := a0 } ∗ VDec.IR.allocasUninit ab protoChainKeyNextIR.allocas 0)
        (tailPost := VDec.Lift.abiCallPostSret spec0 [.i64 sret, .i64 a0] 0) := by
    intro sret a0
    rw [show protoChainKeyNextIR.allocas = [36] from rfl]
    dsimp only [spec0, chainKeyNextChainKeyCallSpec, ChainKeyAt, VDec.IR.allocasUninit]
    ir_pure_left ⟨hx0, hx8, hidxNe, hsret36⟩; subst hx0 hx8
    ir_pure_left hckBnd
    have hab0 := (hab 0 36 rfl).2
    dsimp only [Arm64.USER_VA_LIMIT] at hab0
    have hsp0 : ptsToUninit (ab 0) 36 =
        (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 1 ∗ ptsToUninit (ab 0 + 33#64) 3) := by
      rw [AtomSep.ptsToUninit_add (addr := ab 0) (m := 32) (n := 4) (by omega),
          AtomSep.ptsToUninit_add (addr := ab 0 + 32#64) (m := 1) (n := 3) (by bv_omega),
          show (ab 0 + 32#64) + 1#64 = ab 0 + 33#64 by bv_omega]
    rw [hsp0]
    ir_enter; ir_steps
    ir_call (abiCallSpec 5 1 (hmacSha256Spec F (heap pa sa) (ab 0) a0 (ab 0 + 32#64) dqCk .full
        (keyToBytes32 ck.key) [chainKeySeed])) with _hret
    · ir_steps; ir_branch hovf
      · exfalso; apply hidxNe
        have h0 : ck.index + 1#32 = 0#32 := by
          simpa [VDec.High.fuse_add_EQ, beq_iff_eq] using hovf
        have : BitVec.allOnes 32 = 0xffffffff#32 := rfl
        rw [this]; bv_omega
      · refine IRReaches.bupd_post ?_
        ir_enter; ir_steps
        simp only [VDec.Lift.abiCallPostSret]
        dsimp only [ChainKeyAt, chainHmac]
        sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0) (hmacWith F (keyToBytes32 ck.key) [chainKeySeed]),
          AtomSep.ptsTo_uninit_of_full (ab 0 + 32#64) [chainKeySeed]]
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        rw [hnext32, show ([chainKeySeed] : List (BitVec 8)).length = 1 from rfl,
          keyToBytes32_bytesToKey32 hnext32,
          show BitVec.truncate 32 (BitVec.zeroExtend 64 ck.index) + 1#32 = ck.index + 1 by bv_omega]
        have hsr : (ptsTo sret .full (hmacWith F (keyToBytes32 ck.key) [chainKeySeed]) ∗
            ptsToU32 (sret + 32#64) .full (ck.index + 1)) ⊢
            (⌜sret.toNat + 36 ≤ 2 ^ 64⌝ ∗ ptsTo sret .full (hmacWith F (keyToBytes32 ck.key) [chainKeySeed]) ∗
              ptsToU32 (sret + 32#64) .full (ck.index + 1)) := pure_sepConj_intro_left hsret36 Entails.rfl
        have hck : (ptsTo a0 dqCk (keyToBytes32 ck.key) ∗ ptsToU32 (a0 + 32#64) dqCk ck.index) ⊢
            (⌜a0.toNat + 36 ≤ 2 ^ 64⌝ ∗ ptsTo a0 dqCk (keyToBytes32 ck.key) ∗
              ptsToU32 (a0 + 32#64) dqCk ck.index) := pure_sepConj_intro_left hckBnd Entails.rfl
        sep_rw [hsr, hck]; sep_perm
    · exact ⟨ab 0, ab 0 + 32#64, rfl⟩
    · exact ⟨rfl, rfl, by simp [hkey32], rfl, rfl, by omega, by omega, by omega, by simp; bv_omega, by decide⟩
  cases hpack : VDec.Lift.packArgsSret 1 args with
  | none =>
    change IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsSret 1 args) ⌜False⌝ _ ∗ _) _
    rw [hpack]; dsimp only [Option.elim]; ir_pure_left h; exact h.elim
  | some _ =>
    rcases args with _ | ⟨v8, r0⟩; · simp [VDec.Lift.packArgsSret] at hpack
    cases v8 <;> try simp [VDec.Lift.packArgsSret] at hpack
    rcases r0 with _ | ⟨v0, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
    cases v0 <;> try simp [VDec.Lift.packArgsAux] at hpack
    rcases r1 with _ | _ <;> try simp [VDec.Lift.packArgsAux] at hpack
    exact hmain _ _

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
