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
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1a -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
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
open Carbon (
  AbiSpec AbiCallOk Dfrac MachineRegs StackBelow SepProp SepPersistent
  Entails Reaches regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_zero sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc emp_sepConj sepConj_mono_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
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
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ChainKeyAt
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  EdPointRep ProtocolExtCrypto sha256CompressBlocksCallSpec
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacWith_length)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (hmac_sha256_atom_ok)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  hkdfExtractRawBytes hkdfExtractRawBytes_eq_hkdfExtract
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_contradict_false reaches_pure_4th reaches_mat_uninit
  reaches_strip_alloc_pure ptsToU64_pair_eq simdCsEq_refl simdCsEq_step memcpy_in_rt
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

@[simp] theorem chainKeyMessageKeysCallSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa sn : Nat) :
    (chainKeyMessageKeysCallSpec F heap block ckPtr sretPtr dqCk ck pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem chainKeyMessageKeysCallSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa sn : Nat) :
    (chainKeyMessageKeysCallSpec F heap block ckPtr sretPtr dqCk ck pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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
        physAvail slotsAvail stackNeed) := by
  refine AbiCallOk.conseq
    (spec := chainKeyMessageKeysCallSpec F m.Heap m.Block ckPtr sretPtr dqCk ck
      physAvail slotsAvail (80 + max 5120 m.mallocStackNeed))
    hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hcode : ctx ⊢ CodeAtomLoaded chainKeyMessageKeysAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hven38 := hpl.no_veneers chainKeyMessageKeysAtom.id 0x38
  have hven40 := hpl.no_veneers chainKeyMessageKeysAtom.id 0x40
  have hven4c := hpl.no_veneers chainKeyMessageKeysAtom.id 0x4c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [chainKeyMessageKeysCallSpec]
  refine reaches_pure_4th fun ⟨hx0, hx8, hsretAl, hsretBnd, hpa, hsa⟩ => ?_
  subst hx0 hx8
  conv => enter [3]; conv in ChainKeyAt _ _ _ => unfold ChainKeyAt
  have hperm_ck :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + max 5120 m.mallocStackNeed) ∗
        ptsToUninit rb0.x8 0x58 ∗
        (⌜rb0.x0.toNat + 36 ≤ 2 ^ 64⌝ ∗ ptsTo rb0.x0 dqCk (keyToBytes32 ck.key) ∗
          ptsToU32 (rb0.x0 + 0x20#64) dqCk ck.index) ∗
        m.Heap physAvail slotsAvail) =
      (⌜rb0.x0.toNat + 36 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + max 5120 m.mallocStackNeed) ∗
          ptsToUninit rb0.x8 0x58 ∗ ptsTo rb0.x0 dqCk (keyToBytes32 ck.key) ∗
          ptsToU32 (rb0.x0 + 0x20#64) dqCk ck.index ∗ m.Heap physAvail slotsAvail)) := by
    sep_perm
  rw [hperm_ck]
  refine Reaches.pure_left fun hckBnd => ?_
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  sym_stack_alloc 80
  sym_steps
  have hhmac := hmac_sha256_atom_ok F (m.Heap physAvail slotsAvail)
    (rb0.sp - 80#64) rb0.x0 ((rb0.sp - 80#64) + 60#64)
    dqCk .full (keyToBytes32 ck.key) [0x01#8] hcrypto hpl.no_veneers
    (hextCrypto.sha256_compress_ok physAvail slotsAvail) hmemcpy hmemset
  sym_call hhmac
  have hs1 := simdCsEq_step (simdCsEq_refl rb0) ‹_›
  sym_steps
  sym_call hshim
  have hs2 := simdCsEq_step hs1 ‹_›
  sym_steps
  have ha1 : 1 ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat := by decide
  have ha2 : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat ≤ MAX_MALLOC_REQ := by decide
  have ha3 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 := by decide
  have ha4 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤
      (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat := by decide
  sym_call halloc
  have hs3 := simdCsEq_step hs2 ‹_›
  sym_branch hbr_oom
  · simp only [beq_iff_eq] at hbr_oom
    simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
    exact reaches_contradict_false (by sep_cancel)
  · let newBuf := rb_ret.x0
    rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 from rfl]
    refine reaches_strip_alloc_pure (o := newBuf) (n := 32) (by sep_frame; exact Entails.rfl)
      fun hnewNe _ hnewBnd => ?_
    have hseed32 : (hmacWith F (keyToBytes32 ck.key) [0x01#8]).length = 32 :=
      hmacWith_length F (keyToBytes32 ck.key) [0x01#8]
    sym_steps
    sym_stack_free
    rw [leBytes128_pair_of_len32 hseed32, ← ptsToU64_pair_eq]
    refine reaches_mat_uninit (rb0.x8 + 4#64) 4 (by sep_frame; exact Entails.rfl)
      fun pad4 hpad4 => ?_
    refine reaches_mat_uninit (rb0.x8 + 0x24#64) 52 (by sep_frame; exact Entails.rfl)
      fun tail52 htail52 => ?_
    obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hs3
    sym_ret
    refine Entails.trans ?_ (Carbon.bupd_intro _)
    dsimp only [MessageKeyGeneratorOwn, ChainKey.messageKeys, chainHmac, messageKeySeed]
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl,
        show BitVec.truncate 32 (1#64 : BitVec 64) = 1#32 from rfl,
        show (rb0.x8 + 24#64) + 8#64 = rb0.x8 + 0x20#64 by bv_omega]
    refine Entails.trans ?_ (sepExists_intro _ (physAvail - mallocPhysCost 32))
    refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - mallocSlotsCost 32))
    refine pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_
    have hpack_vec :
        (ptsToU64 (rb0.x8 + 8#64) .full 32#64 ∗
          ptsToU64 ((rb0.x8 + 8#64) + 8#64) .full newBuf ∗
          ptsToU64 ((rb0.x8 + 8#64) + 16#64) .full 32#64 ∗
          ptsTo newBuf .full (hmacWith F (keyToBytes32 ck.key) [0x01#8]) ∗
          m.Block newBuf 32) ⊢
        RustVecU8Own m.Block (rb0.x8 + 8#64) .full (hmacWith F (keyToBytes32 ck.key) [0x01#8]) := by
      unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro (fun cap =>
        ∃ₛ bp : BitVec 64,
          ⌜(rb0.x8 + 8#64).toNat + 24 ≤ 2 ^ 64 ∧
            (hmacWith F (keyToBytes32 ck.key) [0x01#8]).length ≤ cap ∧ cap < 2 ^ 63 ∧
            bp ≠ 0#64 ∧ bp.toNat + cap ≤ 2 ^ 64⌝ ∗
          ptsToU64 (rb0.x8 + 8#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 ((rb0.x8 + 8#64) + 8#64) .full bp ∗
          ptsToU64 ((rb0.x8 + 8#64) + 16#64) .full
            (BitVec.ofNat 64 (hmacWith F (keyToBytes32 ck.key) [0x01#8]).length) ∗
          if cap = 0 then emp
          else ptsTo bp .full (hmacWith F (keyToBytes32 ck.key) [0x01#8]) ∗
            if (.full : Dfrac) = .full then
              ptsToUninit (bp + BitVec.ofNat 64 (hmacWith F (keyToBytes32 ck.key) [0x01#8]).length)
                (cap - (hmacWith F (keyToBytes32 ck.key) [0x01#8]).length) ∗
              m.Block bp cap
            else emp) 32)
      refine Entails.trans ?_ (sepExists_intro _ newBuf)
      refine pure_sepConj_intro_left ⟨by bv_omega, by omega, by decide, hnewNe, by omega⟩ ?_
      rw [hseed32]
      simp only [↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]
      exact Entails.rfl
    have hpack_mkg :
        (ptsTo rb0.x8 .full (leBytes32 1#32) ∗
          ptsTo (rb0.x8 + 4#64) .full pad4 ∗
          ptsToU64 (rb0.x8 + 8#64) .full 32#64 ∗
          ptsToU64 ((rb0.x8 + 8#64) + 8#64) .full newBuf ∗
          ptsTo (rb0.x8 + 24#64) .full (leBytes64 32#64) ∗
          ptsTo newBuf .full (hmacWith F (keyToBytes32 ck.key) [0x01#8]) ∗
          m.Block newBuf 32 ∗
          ptsTo (rb0.x8 + 0x20#64) .full (leBytes32 ck.index) ∗
          ptsTo (rb0.x8 + 0x24#64) .full tail52) ⊢
        ∃ₛ p4 t52 : List (BitVec 8),
          ⌜rb0.x8.toNat % 8 = 0 ∧ rb0.x8.toNat + 0x58 ≤ 2 ^ 64 ∧
            p4.length = 4 ∧ t52.length = 52⌝ ∗
          ptsToU32 rb0.x8 .full 1#32 ∗
          ptsTo (rb0.x8 + 4#64) .full p4 ∗
          RustVecU8Own m.Block (rb0.x8 + 8#64) .full (hmacWith F (keyToBytes32 ck.key) [0x01#8]) ∗
          ptsToU32 (rb0.x8 + 0x20#64) .full ck.index ∗
          ptsTo (rb0.x8 + 0x24#64) .full t52 := by
      refine Entails.trans ?_ (sepExists_intro _ pad4)
      refine Entails.trans ?_ (sepExists_intro _ tail52)
      refine pure_sepConj_intro_left ⟨hsretAl, hsretBnd, hpad4, htail52⟩ ?_
      rw [show rb0.x8 + 24#64 = (rb0.x8 + 8#64) + 16#64 by bv_omega,
          show ptsTo ((rb0.x8 + 8#64) + 16#64) .full (leBytes64 32#64) =
            ptsToU64 ((rb0.x8 + 8#64) + 16#64) .full 32#64 from rfl]
      sep_rw [hpack_vec]
      dsimp only [ptsToU32]
      sep_frame
    have hpack_ck :
        (ptsTo rb0.x0 dqCk (keyToBytes32 ck.key) ∗ ptsToU32 (rb0.x0 + 0x20#64) dqCk ck.index) ⊢
        ChainKeyAt rb0.x0 dqCk ck := by
      unfold ChainKeyAt
      exact pure_sepConj_intro_left (by omega) Entails.rfl
    sep_rw [hpack_mkg, hpack_ck]
    sep_frame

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
        physAvail slotsAvail stackNeed) := by
  unfold chainKeyMessageKeysSym
  rw [hpl.sym_17]
  exact chain_key_message_keys_atom_ok m F ckPtr sretPtr dqCk ck physAvail slotsAvail stackNeed
    hstack hpl hrat hcrypto hrt hm hextCrypto hmemset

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

@[simp] theorem chainKeyNextChainKeyCallSpec_frameX16 (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa sn : Nat) :
    (chainKeyNextChainKeyCallSpec F heap ckPtr sretPtr dqCk ck pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem chainKeyNextChainKeyCallSpec_frameX30 (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa sn : Nat) :
    (chainKeyNextChainKeyCallSpec F heap ckPtr sretPtr dqCk ck pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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
      (chainKeyNextChainKeyCallSpec F heap ckPtr sretPtr dqCk ck pa sa stackNeed) := by
  refine AbiCallOk.conseq
    (spec := chainKeyNextChainKeyCallSpec F heap ckPtr sretPtr dqCk ck pa sa 5200)
    hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hcode : ctx ⊢ CodeAtomLoaded chainKeyNextChainKeyAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hven34 := hpl.no_veneers chainKeyNextChainKeyAtom.id 0x34
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [chainKeyNextChainKeyCallSpec]
  refine reaches_pure_4th fun ⟨hx0, hx8, hidxNe, hsret36⟩ => ?_
  subst hx0 hx8
  conv => enter [3]; conv in ChainKeyAt _ _ _ => unfold ChainKeyAt
  have hperm_ck :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 5200 ∗ ptsToUninit rb0.x8 36 ∗
        (⌜rb0.x0.toNat + 36 ≤ 2 ^ 64⌝ ∗ ptsTo rb0.x0 dqCk (keyToBytes32 ck.key) ∗
          ptsToU32 (rb0.x0 + 0x20#64) dqCk ck.index) ∗
        heap pa sa) =
      (⌜rb0.x0.toNat + 36 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 5200 ∗ ptsToUninit rb0.x8 36 ∗
          ptsTo rb0.x0 dqCk (keyToBytes32 ck.key) ∗
          ptsToU32 (rb0.x0 + 0x20#64) dqCk ck.index ∗ heap pa sa)) := by
    sep_perm
  rw [hperm_ck]
  refine Reaches.pure_left fun hckBnd => ?_
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  sym_stack_alloc 80
  sym_steps
  have hhmac := hmac_sha256_atom_ok F (heap pa sa) ((rb0.sp - 80#64) + 12#64) rb0.x0
    ((rb0.sp - 80#64) + 44#64) dqCk .full (keyToBytes32 ck.key) [chainKeySeed]
    hcrypto hpl.no_veneers (hextCrypto.sha256_compress_ok pa sa) hmemcpy hmemset
  rw [show (rb0.sp - 80#64) + 48#64 - 4#64 = (rb0.sp - 80#64) + 44#64 by bv_omega]
  sym_call hhmac
  have hs1 := simdCsEq_step (simdCsEq_refl rb0) ‹_›
  sym_steps
  sym_branch hbr_ovf
  · exfalso
    apply hidxNe
    revert hbr_ovf
    simp only [beq_iff_eq]
    intro h
    have : BitVec.allOnes 32 = 0xffffffff#32 := rfl
    rw [this]
    bv_omega
  · have hnext32 : (hmacWith F (keyToBytes32 ck.key) [chainKeySeed]).length = 32 :=
      hmacWith_length F (keyToBytes32 ck.key) [chainKeySeed]
    have hread32 :
        leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice (hmacWith F (keyToBytes32 ck.key) [chainKeySeed]) 0 16) 0) ++
          leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice (hmacWith F (keyToBytes32 ck.key) [chainKeySeed]) 16 16) 0) =
          hmacWith F (keyToBytes32 ck.key) [chainKeySeed] := by
      dsimp only [Carbon.Pure.readSlice]
      rw [Carbon.Pure.leBytes128_word128OfBytesLE (xs := ((hmacWith F (keyToBytes32 ck.key) [chainKeySeed]).drop 0).take 16) (off := 0) (by simp [hnext32]),
          Carbon.Pure.leBytes128_word128OfBytesLE (xs := ((hmacWith F (keyToBytes32 ck.key) [chainKeySeed]).drop 16).take 16) (off := 0) (by simp [hnext32])]
      have ht : ((hmacWith F (keyToBytes32 ck.key) [chainKeySeed]).drop 16).take 16 =
          (hmacWith F (keyToBytes32 ck.key) [chainKeySeed]).drop 16 :=
        List.take_of_length_le (by simp [hnext32])
      simp only [List.drop_zero, List.take_take, Nat.min_self, ht, List.take_append_drop]
    sym_steps
    sym_stack_free
    rw [hread32, show BitVec.truncate 32 (1#64 : BitVec 64) = (1 : BitVec 32) from rfl]
    obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hs1
    sym_ret
    refine Entails.trans ?_ (Carbon.bupd_intro _)
    have hpack_sret :
        (ptsTo rb0.x8 .full (hmacWith F (keyToBytes32 ck.key) [chainKeySeed]) ∗
          ptsTo (rb0.x8 + 0x20#64) .full (leBytes32 (ck.index + 1))) ⊢
        ChainKeyAt rb0.x8 .full ⟨bytesToKey32 (chainHmac F ck.key chainKeySeed), ck.index + 1⟩ := by
      unfold ChainKeyAt
      dsimp only [chainHmac]
      rw [keyToBytes32_bytesToKey32 hnext32]
      exact pure_sepConj_intro_left (by omega) Entails.rfl
    have hpack_ck :
        (ptsTo rb0.x0 dqCk (keyToBytes32 ck.key) ∗ ptsToU32 (rb0.x0 + 0x20#64) dqCk ck.index) ⊢
        ChainKeyAt rb0.x0 dqCk ck := by
      unfold ChainKeyAt
      exact pure_sepConj_intro_left (by omega) Entails.rfl
    sep_rw [hpack_sret, hpack_ck]
    sep_frame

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
      (chainKeyNextChainKeyCallSpec F heap ckPtr sretPtr dqCk ck pa sa stackNeed) := by
  unfold chainKeyNextChainKeySym
  rw [hpl.sym_18]
  exact chain_key_next_chain_key_atom_ok F heap ckPtr sretPtr dqCk ck pa sa stackNeed hstack
    hpl hrat hcrypto hrt hextCrypto hmemset

end LibsignalBinary.Proofs.Protocol.RatchetKeys1
