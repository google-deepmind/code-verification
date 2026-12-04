/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.PlacementExtra
import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.MainRunDefs
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunInit1
import LibsignalBinary.Proofs.Cli.MainRunInit5
import LibsignalBinary.Proofs.Cli.KeygenPlacement
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli::run` `Call::Keygen` Prelude Stages 1b–4 (`Cli.MainRunKeygenPreludeSpk`)

Proves Stages 1b–4 of the `Call::Keygen` prelude (`cliRunAtom + 0x0354..+0x14c8`):
public `identity-key` and `registration-id` writes, X25519 signed pre-key generation and XEdDSA
signing, `SignedPreKeyRecordStructure` assembly and `signed/1` write, `PublicKey::deserialize` +
3-slice `concat`, and `public/signed-pre-keys/1` write over full-range `.gib2` `DeserHeap0` (`C12a`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSpk

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Qp Entails GName MachineRegs AbiSpec AbiCallOk Reaches ReachesAt
  CalleeSavedPreserved CodeAtomLoaded RODataAtomLoaded regsOwn StackBelow emp
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero bupd_intro
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_intro sepExists_elim sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtom AtomId)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memcpy_uninit_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519Pubkey x25519PubFromSecretRef)
open CryptoGames.MLKEM (toByteVec)
open CryptoGames.XEdDSA (realXeddsaSignVec)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open CryptoVerification.SignalSession (le32 realPEParams realCrypto)
open CryptoVerification.E2E (keyPairOf)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Sha512HwStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own RustBoxSliceOwn IdentityKeyPairAt IdentityKeyAt PublicKeyAt PrivateKeyAt
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  x25519PublicFromStaticCallSpec_frameX16 x25519PublicFromStaticCallSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn CurvePubKeyResultOwn
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  publicKeySerializeDeserSpec_frameX16 publicKeySerializeDeserSpec_frameX30
  privateKeySerializeDeserSpec_frameX16 privateKeySerializeDeserSpec_frameX30
  curvePubKeySerdeDeserSpec_frameX16 curvePubKeySerdeDeserSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsDraw coinsDraw_fst_length
  ratchetCoinsFillBytesUninitSpec_frameX16 ratchetCoinsFillBytesUninitSpec_frameX30
  ratchet_coins_fill_bytes_uninit_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx CliMainDataCtxPart1)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes pathBytes DirOwn StoresState StoresOwn SignedPreKeyRecordStructureOwn
)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirUpsert regIdFileBytes)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (cliDoReserveAtom rawVecGrowOneCap)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (cliSliceConcatAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  checkSubCodeAtom shiftAtomPl shiftAtomPl_no_veneers shiftAtomPl_atomAddr_ne
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_hrm cliAllLoadedCtx_to_parse cliRunAtom
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  VecU8Tail rustVecU8Own_open_slice rustVecU8Own_close_slice
)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (
  leBytes128_append64 ptsTo_half_split ptsTo_half_merge_agree ptsToU64_half_merge_agree
  VecHalfWitness rustVecU8_borrow_half
)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (ptsToU64_pair_eq reaches_drop_ro)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RunSimdSaved runSimdSaved_step)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (
  hrm_to_memcpy hrm_to_main_data1 extract_ro_pts_bnd hrm_ro_13 hrm_ro_50
  reaches_forget_u64 reaches_forget_u32
  liftRunSymOk liftRunAtomOk reaches_enter_cliRunSub reaches_exit_cliRunSub
)
open LibsignalBinary.Proofs.Cli.MainRunInit5 (reaches_exit_cliRunSub_bv)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (cliSpkEncodeToVecAtom)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  cliDirPutStringAtom cliDirPutStrAtom cliDecimalAtom cliPathAtom
  DECIMAL_POOL_PHYS DECIMAL_POOL_SLOTS6400
  dirPutStrPoolPhys dirPutStrPoolSlots6400
  dirPutStringPoolPhys dirPutStringPoolSlots6400
  pathPoolPhys pathPoolSlots6400
  dirPutStrDeserSpec_frameX16 dirPutStrDeserSpec_frameX30
  dirPutStringDeserSpec_frameX16 dirPutStringDeserSpec_frameX30
  decimalDeserSpec_frameX16 decimalDeserSpec_frameX30
  pathDeserSpec_frameX16 pathDeserSpec_frameX30
  cliDoReserveFreshU8DeserSpec_frameX16 cliDoReserveFreshU8DeserSpec_frameX30
  rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  tapeSliceVec keygenCurveKeyPair keygenRegId
  keygenPubIdentityKeyFileBytes keygenSignedPreKeysSubdirBytes
  spkEncodeToVecPoolPhys spkEncodeToVecPoolSlots6400
  cliSpkEncodeToVecDeserSpec_frameX16 cliSpkEncodeToVecDeserSpec_frameX30
  xeddsaSignDeserSpec_frameX16 xeddsaSignDeserSpec_frameX30
  KeygenRunDeps
)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_13Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_50Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
  rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  ratchetCoinsFillBytesUninitSpec_frameX16 ratchetCoinsFillBytesUninitSpec_frameX30
  x25519PublicFromStaticCallSpec_frameX16 x25519PublicFromStaticCallSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  publicKeySerializeDeserSpec_frameX16 publicKeySerializeDeserSpec_frameX30
  privateKeySerializeDeserSpec_frameX16 privateKeySerializeDeserSpec_frameX30
  curvePubKeySerdeDeserSpec_frameX16 curvePubKeySerdeDeserSpec_frameX30
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30
  dirPutStrDeserSpec_frameX16 dirPutStrDeserSpec_frameX30
  dirPutStringDeserSpec_frameX16 dirPutStringDeserSpec_frameX30
  decimalDeserSpec_frameX16 decimalDeserSpec_frameX30
  pathDeserSpec_frameX16 pathDeserSpec_frameX30
  cliDoReserveFreshU8DeserSpec_frameX16 cliDoReserveFreshU8DeserSpec_frameX30
  cliSpkEncodeToVecDeserSpec_frameX16 cliSpkEncodeToVecDeserSpec_frameX30
  xeddsaSignDeserSpec_frameX16 xeddsaSignDeserSpec_frameX30

/-! ## 1. Public `DeserHeap0` Budget Constants (`spkStagePhys`, `spkStageSlots`) -/

/-- Exact amortized physical-byte charge of `Call::Keygen` prelude Stages 1b–4
(`cliRunAtom + 0x0354..+0x14c8`). -/
@[expose] def spkStagePhys : Nat :=
  (poolAllocPhys 33 + dirPutStrPoolPhys 12 0 + poolAllocPhys 4 + dirPutStrPoolPhys 15 1 +
    poolAllocPhys 33 + poolAllocPhys 64) +
  (2 * poolAllocPhys 33 + poolAllocPhys 32) +
  (poolAllocPhys 64 + poolAllocPhys 8 + (poolAllocPhys 137 + 1024) + dirPutStringPoolPhys 0) +
  (poolAllocPhys 33 + poolAllocPhys 64) +
  (poolAllocPhys 101 + DECIMAL_POOL_PHYS + pathPoolPhys 15 1 + dirPutStringPoolPhys 2)

/-- Exact amortized `1/6400`-slot charge of `Call::Keygen` prelude Stages 1b–4
(`cliRunAtom + 0x0354..+0x14c8`). -/
@[expose] def spkStageSlots : Nat :=
  (poolAllocSlots6400 33 + dirPutStrPoolSlots6400 12 0 + poolAllocSlots6400 4 +
    dirPutStrPoolSlots6400 15 1 + poolAllocSlots6400 33 + poolAllocSlots6400 64) +
  (2 * poolAllocSlots6400 33 + poolAllocSlots6400 32) +
  (poolAllocSlots6400 64 + poolAllocSlots6400 8 + (poolAllocSlots6400 137 + 1024) +
    dirPutStringPoolSlots6400 0) +
  (poolAllocSlots6400 33 + poolAllocSlots6400 64) +
  (poolAllocSlots6400 101 + DECIMAL_POOL_SLOTS6400 + pathPoolSlots6400 15 1 +
    dirPutStringPoolSlots6400 2)

/-- Stages 1b–4 physical-byte charge fits comfortably within the `250,000` budget. -/
theorem spkStagePhys_le : spkStagePhys ≤ 250000 := by decide

/-- Stages 1b–4 `1/6400`-slot charge fits comfortably within the `200,000` budget. -/
theorem spkStageSlots_le : spkStageSlots ≤ 200000 := by decide

/-! ## 2. Private Stage Costs & Pure / Separation-Logic Helpers -/

private def stage1bPhys : Nat :=
  poolAllocPhys 33 + dirPutStrPoolPhys 12 0 + poolAllocPhys 4 + dirPutStrPoolPhys 15 1 +
    poolAllocPhys 33 + poolAllocPhys 64

private def stage1bSlots : Nat :=
  poolAllocSlots6400 33 + dirPutStrPoolSlots6400 12 0 + poolAllocSlots6400 4 +
    dirPutStrPoolSlots6400 15 1 + poolAllocSlots6400 33 + poolAllocSlots6400 64

private def stage2Phys : Nat :=
  2 * poolAllocPhys 33 + poolAllocPhys 32

private def stage2Slots : Nat :=
  2 * poolAllocSlots6400 33 + poolAllocSlots6400 32

private def stage3Phys : Nat :=
  poolAllocPhys 64 + poolAllocPhys 8 + (poolAllocPhys 137 + 1024) + dirPutStringPoolPhys 0

private def stage3Slots : Nat :=
  poolAllocSlots6400 64 + poolAllocSlots6400 8 + (poolAllocSlots6400 137 + 1024) +
    dirPutStringPoolSlots6400 0

private def stage4aPhys : Nat :=
  poolAllocPhys 33 + poolAllocPhys 64

private def stage4aSlots : Nat :=
  poolAllocSlots6400 33 + poolAllocSlots6400 64

private def stage4bPhys : Nat :=
  poolAllocPhys 101 + DECIMAL_POOL_PHYS + pathPoolPhys 15 1 + dirPutStringPoolPhys 2

private def stage4bSlots : Nat :=
  poolAllocSlots6400 101 + DECIMAL_POOL_SLOTS6400 + pathPoolSlots6400 15 1 +
    dirPutStringPoolSlots6400 2

private theorem hrm_to_coins {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ CliAllLoadedCtx pl) : ctx ⊢ CoinsCodeCtx pl :=
  Entails.trans (cliAllLoadedCtx_to_hrm h) (by unfold CliHrmLoadedCtx; sep_cancel)

private theorem hrm_ro_46 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_46Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)

private theorem ro50_bytes_eq :
    lanon_003f00a79e91920624d59726495b7b90_50Atom.bytes = keygenPubIdentityKeyFileBytes := by decide

private theorem ro13_bytes_eq :
    lanon_003f00a79e91920624d59726495b7b90_13Atom.bytes = regIdFileBytes := by decide

private theorem ro46_bytes_eq :
    lanon_003f00a79e91920624d59726495b7b90_46Atom.bytes = keygenSignedPreKeysSubdirBytes := by decide

private theorem ptsTo_32_split_u128 (ptr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hlen : bs.length = 32) :
    ptsTo ptr dq bs =
      (ptsToU128 ptr dq (Arm64.word128OfBytesLE bs 0) ∗
       ptsToU128 (ptr + 16#64) dq (Arm64.word128OfBytesLE bs 16)) := by
  have hdrop_len : (bs.drop 16).length ≤ 16 := by simp [hlen]
  have hbs : bs = (bs.drop 0).take 16 ++ (bs.drop 16).take 16 := by
    simp only [List.drop_zero]
    rw [List.take_of_length_le hdrop_len, List.take_append_drop]
  have h0 := Carbon.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  have h16 := Carbon.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)
  have hlen0 : ((bs.drop 0).take 16).length = 16 := by simp [hlen]
  have happ := ptsTo_append (addr := ptr) (dq := dq)
    (bs1 := (bs.drop 0).take 16) (bs2 := (bs.drop 16).take 16) (by simp [hlen])
  rw [← hbs, hlen0, ← h0, ← h16] at happ
  exact happ

private theorem leBytes128_pair_of_len32 {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0) ++
      Arm64.leBytes128 (Arm64.word128OfBytesLE bs 16) = bs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      Carbon.Pure.leBytes128_word128OfBytesLE (by omega)]
  simp only [List.drop_zero]
  have hd : (bs.drop 16).length ≤ 16 := by simp [hlen]
  rw [List.take_of_length_le hd, List.take_append_drop]

private theorem clamp_split32 {raw : List (BitVec 8)} (h32 : raw.length = 32) :
    ∃ b0 mid30 b31, mid30.length = 30 ∧
      raw = [b0] ++ mid30 ++ [b31] ∧
      (clampScalar ⟨raw, h32⟩).toList =
        [b0 &&& 0xf8#8] ++ mid30 ++ [(b31 &&& 0x7f#8) ||| 0x40#8] := by
  rcases raw with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; simp at h32; done)
  exact ⟨b0, [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30], b31, rfl, rfl, rfl⟩

private theorem ptsTo_split_1_30_1 (p : BitVec 64) (b0 : BitVec 8) (mid30 : List (BitVec 8))
    (b31 : BitVec 8) (h30 : mid30.length = 30) :
    ptsTo p .full ([b0] ++ mid30 ++ [b31]) =
      (ptsToU8 p .full b0 ∗ ptsTo (p + 1#64) .full mid30 ∗ ptsToU8 (p + 31#64) .full b31) := by
  have s1 := ptsTo_append (addr := p) (dq := .full) (bs1 := [b0]) (bs2 := mid30 ++ [b31]) (by simp [h30])
  have s2 := ptsTo_append (addr := p + 1#64) (dq := .full) (bs1 := mid30) (bs2 := [b31]) (by simp [h30])
  rw [show ([b0] : List (BitVec 8)).length = 1 from rfl] at s1
  rw [h30, show (p + 1#64) + 30#64 = p + 31#64 by bv_omega] at s2
  rw [List.append_assoc, s1, s2]
  rfl

private theorem clamp_bfxil_u8 (b : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) |||
            BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1)))) =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  ext i hi
  simp only [BitVec.truncate_eq_setWidth,
    BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_and]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

private theorem clamp_and_f8_u8 (b : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b &&& 1065151889656#64))) =
      b &&& 0xf8#8 := by
  ext i hi
  simp only [BitVec.truncate_eq_setWidth,
    BitVec.getElem_setWidth, BitVec.getElem_and]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

private theorem clampScalar_idem (v : List.Vector (BitVec 8) 32) :
    clampScalar (clampScalar v) = clampScalar v := by
  rcases v with ⟨raw, h32⟩
  rcases clamp_split32 h32 with ⟨b0, mid30, b31, hmid30, _, hcl_eq⟩
  apply Subtype.ext
  have hcl32 : (clampScalar ⟨raw, h32⟩).toList.length = 32 := (clampScalar ⟨raw, h32⟩).2
  rcases clamp_split32 hcl32 with ⟨c0, cmid, c31, hcmid, hceq, hc2⟩
  have hcl_eta : (⟨(clampScalar ⟨raw, h32⟩).toList, hcl32⟩ : List.Vector (BitVec 8) 32) =
      clampScalar ⟨raw, h32⟩ := rfl
  rw [hcl_eta] at hc2
  change (clampScalar (clampScalar ⟨raw, h32⟩)).toList = (clampScalar ⟨raw, h32⟩).toList
  rw [hc2]
  have hjoin : [b0 &&& 0xf8#8] ++ mid30 ++ [(b31 &&& 0x7f#8) ||| 0x40#8] =
      [c0] ++ cmid ++ [c31] := hcl_eq.symm.trans hceq
  have hc0 : c0 = b0 &&& 0xf8#8 := by
    have := congrArg (fun l => l.getD 0 0#8) hjoin
    simpa [List.getD] using this.symm
  have hc31 : c31 = (b31 &&& 0x7f#8) ||| 0x40#8 := by
    have := congrArg (fun l => l.getD 31 0#8) hjoin
    simp [List.getD, hmid30, hcmid] at this
    exact this.symm
  have hcm : cmid = mid30 := by
    have := congrArg (fun l => (l.drop 1).take 30) hjoin
    simp [hmid30, hcmid] at this
    exact this.symm
  rw [hc0, hc31, hcm, hcl_eq]
  have hb0 : ∀ b : BitVec 8, (b &&& 0xf8#8) &&& 0xf8#8 = b &&& 0xf8#8 := by decide
  have hb31 : ∀ b : BitVec 8, (((b &&& 0x7f#8) ||| 0x40#8) &&& 0x7f#8) ||| 0x40#8 =
      (b &&& 0x7f#8) ||| 0x40#8 := by decide
  rw [hb0 b0, hb31 b31]

private theorem coinsDraw_eq_tapeSliceVec (tape : List (BitVec 8)) (off len : Nat) :
    (coinsDraw (tape.drop off) len).1 = (tapeSliceVec tape off len).toList := by
  dsimp only [coinsDraw, tapeSliceVec, toByteVec, List.Vector.toList]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hlen2 : i < len := by simpa using h2
    simp only [List.getElem_append, List.length_take, List.getElem_take,
      List.getElem_replicate, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    by_cases hi : i < (tape.drop off).length
    · have hmin2 : i < min (min (tape.drop off).length len) (tape.drop off).length := by omega
      have hlen_tk : i < ((tape.drop off).take len).length := by
        simp only [List.length_take]; omega
      simp only [hmin2, ↓reduceDIte, List.getElem_drop,
        List.getElem?_eq_getElem hlen_tk, List.getElem_take, Option.getD_some]
    · have hmin2 : ¬ (i < min (min (tape.drop off).length len) (tape.drop off).length) := by omega
      have hge : ((tape.drop off).take len).length ≤ i := by
        simp only [List.length_take]; omega
      simp only [hmin2, ↓reduceDIte, List.getElem?_eq_none hge, Option.getD_none]

private theorem tapeSliceVec_drop (tape : List (BitVec 8)) (off len : Nat) :
    tapeSliceVec (tape.drop off) 0 len = tapeSliceVec tape off len := by
  unfold tapeSliceVec; simp

private theorem keygenCurveKeyPair_pub_eq (tape : List (BitVec 8)) (off : Nat) :
    x25519Pubkey (clampScalar (tapeSliceVec tape off 32)).toList =
      (keygenCurveKeyPair tape off).publicKey.bytes.toList := by
  unfold keygenCurveKeyPair keyPairOf realPEParams realCrypto x25519PubFromSecretRef
  dsimp only
  rw [clampScalar_idem]; rfl

private theorem keygenCurveKeyPair_priv_eq (tape : List (BitVec 8)) (off : Nat) :
    (clampScalar (tapeSliceVec tape off 32)).toList =
      (keygenCurveKeyPair tape off).privateKey.bytes.toList := by
  unfold keygenCurveKeyPair keyPairOf
  dsimp only
  rw [clampScalar_idem]

private theorem leBytes32_eq_le32 (w : BitVec 32) : Arm64.leBytes32 w = le32 w := rfl

private theorem coins_advance_merge (pl : LinkPlacement) (nextPtr : BitVec 64)
    (dqTape : Dfrac) (tape : List (BitVec 8)) (m step : Nat) (hstep : m + step ≤ 2 ^ 64) :
    (ptsTo nextPtr dqTape (tape.take (Nat.min m tape.length)) ∗
      ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) dqTape
        ((tape.drop m).take (Nat.min (tape.drop m).length step)) ∗
      CoinsState pl dqTape
        (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length) +
          BitVec.ofNat 64 (Nat.min (tape.drop m).length step))
        ((tape.drop m).drop (Nat.min (tape.drop m).length step))) =
    (ptsTo nextPtr dqTape (tape.take (Nat.min (m + step) tape.length)) ∗
      CoinsState pl dqTape
        (nextPtr + BitVec.ofNat 64 (Nat.min (m + step) tape.length))
        (tape.drop (m + step))) := by
  have hmin_add : min m tape.length + min (tape.drop m).length step =
      min (m + step) tape.length := by
    simp only [List.length_drop]; omega
  have htake : tape.take (min m tape.length) ++
      (tape.drop m).take (min (tape.drop m).length step) =
      tape.take (min (m + step) tape.length) := by
    apply List.ext_getElem
    · simp only [List.length_append, List.length_take, List.length_drop]; omega
    · intro i h1 h2
      have hi_lt : i < min (m + step) tape.length := by
        simp only [List.length_take] at h2; omega
      simp only [List.getElem_append, List.length_take, List.getElem_take, List.getElem_drop]
      by_cases hi : i < min m tape.length
      · have hi' : i < min (min m tape.length) tape.length := by omega
        simp only [hi', ↓reduceDIte]
      · have hi' : ¬ (i < min (min m tape.length) tape.length) := by omega
        have hsub : m + (i - min (min m tape.length) tape.length) = i := by omega
        simp only [hi', ↓reduceDIte, hsub]
  have hdrop : (tape.drop m).drop (min (tape.drop m).length step) = tape.drop (m + step) := by
    rw [List.drop_drop]
    by_cases h : (tape.drop m).length ≤ step
    · rw [Nat.min_eq_left h]
      simp only [List.length_drop] at h ⊢
      rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
    · rw [Nat.min_eq_right (by omega)]
  have hlen1 : (tape.take (min m tape.length)).length = min m tape.length := by
    simp only [List.length_take]; omega
  have hsum_lt : (tape.take (min m tape.length)).length +
      ((tape.drop m).take (min (tape.drop m).length step)).length ≤ 2 ^ 64 := by
    simp only [List.length_take, List.length_drop]; omega
  have hpts := ptsTo_append (addr := nextPtr) (dq := dqTape)
    (bs1 := tape.take (min m tape.length))
    (bs2 := (tape.drop m).take (min (tape.drop m).length step)) hsum_lt
  rw [hlen1, htake] at hpts
  change (ptsTo nextPtr dqTape (tape.take (min m tape.length)) ∗
      ptsTo (nextPtr + BitVec.ofNat 64 (min m tape.length)) dqTape
        ((tape.drop m).take (min (tape.drop m).length step)) ∗
      CoinsState pl dqTape
        (nextPtr + BitVec.ofNat 64 (min m tape.length) +
          BitVec.ofNat 64 (min (tape.drop m).length step))
        ((tape.drop m).drop (min (tape.drop m).length step))) =
    (ptsTo nextPtr dqTape (tape.take (min (m + step) tape.length)) ∗
      CoinsState pl dqTape
        (nextPtr + BitVec.ofNat 64 (min (m + step) tape.length))
        (tape.drop (m + step)))
  rw [← sepConj_assoc, ← hpts, hdrop, BitVec.add_assoc, ← BitVec.ofNat_add, hmin_add]

private theorem reaches_coins_merge {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (pl : LinkPlacement) (nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (m step m' : Nat) (hm' : m + step = m') (hstep : m' ≤ 2 ^ 64)
    (hperm : P ⊢
      (ptsTo nextPtr dqTape (tape.take (Nat.min m tape.length)) ∗
       ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) dqTape
         ((tape.drop m).take (min (tape.drop m).length step)) ∗
       CoinsState pl dqTape
         (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length + min (tape.drop m).length step))
         ((tape.drop m).drop (min (tape.drop m).length step))) ∗ R)
    (hk : Reaches onExit pc
      (ptsTo nextPtr dqTape (tape.take (Nat.min m' tape.length)) ∗
       CoinsState pl dqTape
         (nextPtr + BitVec.ofNat 64 (Nat.min m' tape.length))
         (tape.drop m') ∗ R) post) :
    Reaches onExit pc P post := by
  subst hm'
  refine Reaches.mono_pre hperm ?_
  have hm := coins_advance_merge pl nextPtr dqTape tape m step hstep
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hm
  change Reaches onExit pc
    ((ptsTo nextPtr dqTape (tape.take (Nat.min m tape.length)) ∗
      ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) dqTape
        ((tape.drop m).take (Nat.min (tape.drop m).length step)) ∗
      CoinsState pl dqTape
        (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length + Nat.min (tape.drop m).length step))
        ((tape.drop m).drop (Nat.min (tape.drop m).length step))) ∗ R) post
  rw [hm, sepConj_assoc]
  exact hk

private theorem pack_rustVecU8_exact {γ : GName} (hdrPtr bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlen_pos : bs.length ≠ 0) (hlen63 : bs.length < 2 ^ 63)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗
     ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsTo bufPtr .full bs ∗ MallocngBlock γ bufPtr bs.length) ⊢
      RustVecU8Own (MallocngBlock γ) hdrPtr .full bs := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ bs.length)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr, Nat.le_refl _, hlen63, hbuf_ne, hbuf_bnd⟩ ?_
  simp only [hlen_pos, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
  sep_cancel

private theorem publicKey_deserialize_serialize (pk : PublicKey) :
    PublicKey.deserialize pk.serialize = .ok pk := by
  rcases pk with ⟨⟨bs, h32⟩⟩
  unfold PublicKey.deserialize PublicKey.serialize
  simp only [List.Vector.toList, ne_eq, not_true_eq_false, ↓reduceIte, h32, Nat.le_refl]
  apply congrArg Except.ok
  apply congrArg PublicKey.mk
  apply List.Vector.eq
  exact List.take_of_length_le (Nat.le_of_eq h32)

private theorem spkRec_encode_len {pub priv sig : List (BitVec 8)}
    (hpub : pub.length = 33) (hpriv : priv.length = 32) (hsig : sig.length = 64) :
    (SignedPreKeyRecordStructure.encode ⟨1#32, pub, priv, sig, 0#64⟩).length = 137 := by
  have hp_ne : pub ≠ [] := by intro h; simp [h] at hpub
  have hk_ne : priv ≠ [] := by intro h; simp [h] at hpriv
  have hs_ne : sig ≠ [] := by intro h; simp [h] at hsig
  have h1 : (CryptoVerification.RecordCodecs.encodeProto3Uint32Field 1 1#32).length = 2 := by decide
  have h5 : (CryptoVerification.RecordCodecs.encodeProto3Fixed64Field 5 0#64).length = 0 := by decide
  have h2 : (CryptoVerification.RecordCodecs.encodeProto3BytesField 2 pub).length = 35 := by
    unfold CryptoVerification.RecordCodecs.encodeProto3BytesField
      CryptoVerification.LibsignalProtoCodec.encodeBytesField
    simp only [hp_ne, ↓reduceIte, List.length_append, hpub]
    decide
  have h3 : (CryptoVerification.RecordCodecs.encodeProto3BytesField 3 priv).length = 34 := by
    unfold CryptoVerification.RecordCodecs.encodeProto3BytesField
      CryptoVerification.LibsignalProtoCodec.encodeBytesField
    simp only [hk_ne, ↓reduceIte, List.length_append, hpriv]
    decide
  have h4 : (CryptoVerification.RecordCodecs.encodeProto3BytesField 4 sig).length = 66 := by
    unfold CryptoVerification.RecordCodecs.encodeProto3BytesField
      CryptoVerification.LibsignalProtoCodec.encodeBytesField
    simp only [hs_ne, ↓reduceIte, List.length_append, hsig]
    decide
  unfold SignedPreKeyRecordStructure.encode
  simp only [List.length_append, h1, h2, h3, h4, h5]

/-! ## 3. Private 3-Slice `slice::concat` (`4 + 33 + 64 = 101` B) on `DeserHeap0` -/

private def cliSliceConcat3FixedDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8))
    (gid0 ma0 m0 paF saF rp rs : Nat) : AbiSpec where
  stackNeed := 96 + 4880
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = slicesPtr ∧ rb.x2 = 3#64 ∧
      s0.length = 4 ∧ s1.length = 33 ∧ s2.length = 64 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 48 ≤ 2 ^ 64 ∧
      p0.toNat + 4 ≤ 2 ^ 64 ∧ p1.toNat + 33 ≤ 2 ^ 64 ∧ p2.toNat + 64 ≤ 2 ^ 64 ∧
      poolAllocPhys 101 ≤ rp ∧ poolAllocSlots6400 101 ≤ rs⌝ ∗
    ptsToUninit sretPtr 24 ∗
    ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr 4#64 ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr 33#64 ∗
    ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗ ptsToU64 (slicesPtr + 40#64) dqArr 64#64 ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs
  post := fun _ _ =>
    RustVecU8Own (MallocngBlock γ) sretPtr .full (s0 ++ s1 ++ s2) ∗
    ptsToU64 slicesPtr dqArr p0 ∗ ptsToU64 (slicesPtr + 8#64) dqArr 4#64 ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗ ptsToU64 (slicesPtr + 24#64) dqArr 33#64 ∗
    ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗ ptsToU64 (slicesPtr + 40#64) dqArr 64#64 ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paF saF (rp - poolAllocPhys 101) (rs - poolAllocSlots6400 101)

@[local simp] private theorem cliSliceConcat3FixedDeserSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (sretPtr slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8)) (gid0 ma0 m0 paF saF rp rs : Nat) :
    (cliSliceConcat3FixedDeserSpec γ pl sretPtr slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
      gid0 ma0 m0 paF saF rp rs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[local simp] private theorem cliSliceConcat3FixedDeserSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (sretPtr slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8)) (gid0 ma0 m0 paF saF rp rs : Nat) :
    (cliSliceConcat3FixedDeserSpec γ pl sretPtr slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
      gid0 ma0 m0 paF saF rp rs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem cli_slice_concat3_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (sretPtr slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8))
    (gid0 ma0 m0 paF saF rp rs : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (cliSliceConcat3FixedDeserSpec γ pl sretPtr slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2
        gid0 ma0 m0 paF saF rp rs) := by
  have hparse := cliAllLoadedCtx_to_parse hctx
  have hcode : ctx ⊢ CodeAtomLoaded cliSliceConcatAtom pl :=
    Entails.trans hparse (by unfold Cli.ParseDefs.CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hparse (by unfold Cli.ParseDefs.CliParseLoadedCtx; sep_cancel)
  have hven5c := hpl.hrm.no_veneers cliSliceConcatAtom.id 0x5c
  have hven68 := hpl.hrm.no_veneers cliSliceConcatAtom.id 0x68
  have hvena8 := hpl.hrm.no_veneers cliSliceConcatAtom.id 0xa8
  have hvene0 := hpl.hrm.no_veneers cliSliceConcatAtom.id 0xe0
  have hven11c := hpl.hrm.no_veneers cliSliceConcatAtom.id 0x11c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.hrm.runtime hrt
  have halloc := deps.pool.rust_alloc_ok gid0 ma0 m0 paF saF 101 rp rs
  have hmc0 : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq0 s0) :=
    AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq0 s0 hpl.hrm.sym_memcpy)
  have hmc1 : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq1 s1) :=
    AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq1 s1 hpl.hrm.sym_memcpy)
  have hmc2 : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq2 s2) :=
    AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq2 s2 hpl.hrm.sym_memcpy)
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [cliSliceConcat3FixedDeserSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hs0, hs1, hs2, hsret24, hsl48, hp0, hp1, hp2, hphys, hslots⟩
  subst hx0 hx1
  sym_stack_alloc 96
  sym_steps; rw [hx2]; sym_steps
  sym_call hshim
  sym_steps
  have h101 : 1 ≤ (101 : Nat) ∧ (101 : Nat) ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      (1 : Nat) ≤ 16 ∧ (1 : Nat) ≤ (101 : Nat) := by decide
  sym_call halloc
  sym_open_inv as ⟨hnew_ne, _, _, hnew_bnd⟩
  have hname : ∀ {x : BitVec 64}, x ≠ 0#64 → ∃ b : BitVec 64, x = b := fun _ => ⟨_, rfl⟩
  obtain ⟨buf, hbuf_eq⟩ := hname hnew_ne
  rw [hbuf_eq] at hnew_ne hnew_bnd ⊢
  have hbuf_ne : buf ≠ 0#64 := hnew_ne
  have hbuf_bnd : buf.toNat + 101 ≤ 2 ^ 64 := by omega
  sym_steps; sym_branch hoom
  · exfalso; exact hbuf_ne (by simpa using hoom)
  have hsplit101 : ptsToUninit buf 101 ⊢
      (ptsToUninit buf 4 ∗ ptsToUninit (buf + 4#64) 33 ∗ ptsToUninit (buf + 37#64) 64) := by
    have h1 := ptsToUninit_add (addr := buf) (m := 4) (n := 97) (by omega)
    have h2 := ptsToUninit_add (addr := buf + 4#64) (m := 33) (n := 64) (by bv_omega)
    have haddr : (buf + 4#64) + 33#64 = buf + 37#64 := by bv_omega
    rw [show (101 : Nat) = 4 + 97 from rfl, h1, show (97 : Nat) = 33 + 64 from rfl, h2, haddr]
    exact Entails.rfl
  sep_rw [hsplit101]
  sym_steps
  have hmc0_p : s0.length = (4#64 : BitVec 64).toNat ∧ buf.toNat + (4#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      p0.toNat + (4#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    ⟨by simpa using hs0, by change buf.toNat + 4 ≤ 2 ^ 64; omega, by simpa using hp0⟩
  sym_call hmc0
  sym_steps
  have hbuf4_bnd : (buf + 4#64).toNat + 33 ≤ 2 ^ 64 := by bv_omega
  have hmc1_p : s1.length = (33#64 : BitVec 64).toNat ∧
      (buf + 4#64).toNat + (33#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      p1.toNat + (33#64 : BitVec 64).toNat ≤ 2 ^ 64 := ⟨by simpa using hs1, by simpa using hbuf4_bnd, by simpa using hp1⟩
  sym_call hmc1
  sym_steps
  have hbuf37_bnd : (buf + 37#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
  have hmc2_p : s2.length = (64#64 : BitVec 64).toNat ∧
      (buf + 37#64).toNat + (64#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      p2.toNat + (64#64 : BitVec 64).toNat ≤ 2 ^ 64 := ⟨by simpa using hs2, by simpa using hbuf37_bnd, by simpa using hp2⟩
  sym_call hmc2
  sym_steps
  sym_stack_free
  sym_ret
  refine Entails.trans ?_ (bupd_intro _)
  have hmerge : (ptsTo buf .full s0 ∗ ptsTo (buf + 4#64) .full s1 ∗ ptsTo (buf + 37#64) .full s2) ⊢
      ptsTo buf .full (s0 ++ s1 ++ s2) := by
    rw [ptsTo_append (by simp [hs0, hs1, hs2]), ptsTo_append (by simp [hs0, hs1])]
    simp only [hs0, hs1, List.length_append,
      show (BitVec.ofNat 64 (4 + 33) : BitVec 64) = 37#64 from rfl]
    sep_cancel
  have h128 : Arm64.leBytes128 (buf ++ 101#64) = Arm64.leBytes64 101#64 ++ Arm64.leBytes64 buf := by
    unfold Arm64.leBytes128
    have hlo : (buf ++ 101#64).extractLsb' 0 64 = 101#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi]
    have hhi : (buf ++ 101#64).extractLsb' 64 64 = buf := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      have hge : ¬ (64 + i < 64) := by omega
      have hsub : 64 + i - 64 = i := by omega
      simp [hi, hge, hsub]
    rw [hlo, hhi]
  have hsplit16 : ptsTo rb.x0 .full (Arm64.leBytes128 (buf ++ 101#64)) ⊢
      (ptsToU64 rb.x0 .full 101#64 ∗ ptsToU64 (rb.x0 + 8#64) .full buf) := by
    rw [h128, ptsTo_append (by simp [Arm64.leBytes64])]; exact Entails.rfl
  have hpack : (ptsToU64 rb.x0 .full 101#64 ∗ ptsToU64 (rb.x0 + 8#64) .full buf ∗
      ptsTo (rb.x0 + 16#64) .full (Arm64.leBytes64 101#64) ∗ ptsTo buf .full (s0 ++ s1 ++ s2) ∗
      MallocngBlock γ buf 101) ⊢
      RustVecU8Own (MallocngBlock γ) rb.x0 .full (s0 ++ s1 ++ s2) := by
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ 101)
    refine Entails.trans ?_ (sepExists_intro _ buf)
    have hlen : (s0 ++ s1 ++ s2).length = 101 := by simp [hs0, hs1, hs2]
    refine pure_sepConj_intro_left ⟨hsret24, by omega, by decide, hbuf_ne, hbuf_bnd⟩ ?_
    simp only [hlen, show (101 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
    dsimp only [ptsToU64]
    sep_cancel
  sep_rw [hsplit16]
  sep_rw [hmerge]
  sep_rw [hpack]
  sep_cancel

/-! ## 4. Carved Sub-Atoms for Stages 1b–4 (`0354`, `0e54`, `1018`, `10dc`, `140c`) -/

private def cliRunSub0354Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x354 }, align := 4,
  bytes := [
    0xe0#8, 0x83#8, 0x08#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x6b#8, 0x02#8, 0xf9#8, 0xe3#8, 0x43#8, 0x13#8, 0x91#8,
    0x82#8, 0x01#8, 0x80#8, 0x52#8, 0xe0#8, 0x6f#8, 0x02#8, 0xf9#8, 0x60#8, 0x62#8, 0x04#8, 0x91#8, 0xe1#8, 0x73#8, 0x02#8, 0xf9#8,
    0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x80#8, 0x00#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x40#8, 0x4d#8, 0x01#8, 0xb4#8,
    0x88#8, 0x00#8, 0x80#8, 0x52#8, 0xe0#8, 0x6f#8, 0x02#8, 0xf9#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8,
    0x1a#8, 0x00#8, 0x00#8, 0xb9#8, 0x60#8, 0x62#8, 0x04#8, 0x91#8, 0xe3#8, 0x43#8, 0x13#8, 0x91#8, 0xe2#8, 0x01#8, 0x80#8, 0x52#8,
    0xe8#8, 0x6b#8, 0x02#8, 0xf9#8, 0xe8#8, 0x73#8, 0x02#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0xe4#8, 0x00#8, 0x6f#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0xe1#8, 0x43#8, 0x13#8, 0x91#8, 0x02#8, 0x04#8, 0x80#8, 0x52#8, 0xe0#8, 0x3b#8, 0x81#8, 0x3d#8,
    0xe0#8, 0x37#8, 0x81#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe9#8, 0xbf#8, 0x53#8, 0x39#8, 0xe8#8, 0x43#8, 0x53#8, 0x39#8,
    0x0a#8, 0x08#8, 0x80#8, 0x52#8, 0xe0#8, 0x07#8, 0x40#8, 0x91#8, 0xfa#8, 0x83#8, 0x09#8, 0x91#8, 0x2a#8, 0x15#8, 0x00#8, 0x33#8,
    0x08#8, 0x11#8, 0x1d#8, 0x12#8, 0x00#8, 0x40#8, 0x1d#8, 0x91#8, 0xe8#8, 0x43#8, 0x13#8, 0x39#8, 0xe8#8, 0x83#8, 0x09#8, 0x91#8,
    0xea#8, 0xbf#8, 0x13#8, 0x39#8, 0xe0#8, 0x37#8, 0xc1#8, 0x3d#8, 0xe1#8, 0x3b#8, 0xc1#8, 0x3d#8, 0xe0#8, 0xd7#8, 0x85#8, 0x3d#8,
    0xe1#8, 0xdb#8, 0x85#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xd7#8, 0xc5#8, 0x3d#8, 0xe1#8, 0xdb#8, 0xc5#8, 0x3d#8,
    0xe0#8, 0x07#8, 0x40#8, 0x91#8, 0x00#8, 0x40#8, 0x1d#8, 0x91#8, 0xe0#8, 0x07#8, 0x14#8, 0xad#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x83#8, 0x09#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf9#8, 0x03#8, 0x00#8, 0xaa#8, 0xf6#8, 0x03#8, 0x01#8, 0xaa#8,
    0xe8#8, 0x83#8, 0x08#8, 0x91#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0x01#8, 0x81#8, 0x00#8, 0x91#8, 0xa4#8, 0x47#8, 0x00#8, 0xd1#8,
    0xe2#8, 0x03#8, 0x19#8, 0xaa#8, 0xe3#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x6b#8, 0x42#8, 0xf9#8,
    0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0x61#8, 0x4f#8, 0x00#8, 0x54#8
  ],
  relocs := [
    { offset := 0x4, kind := .call26, target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false, addend := 0 },
    { offset := 0x20, kind := .adrpHi21, target := .atom lanon_003f00a79e91920624d59726495b7b90_50Atom.id 0, addend := 0 },
    { offset := 0x24, kind := .addLo12, target := .atom lanon_003f00a79e91920624d59726495b7b90_50Atom.id 0, addend := 0 },
    { offset := 0x28, kind := .call26, target := .atom cliDirPutStrAtom.id 0, addend := 0 },
    { offset := 0x2c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0x38, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0x48, kind := .adrpHi21, target := .atom lanon_003f00a79e91920624d59726495b7b90_13Atom.id 0, addend := 0 },
    { offset := 0x4c, kind := .addLo12, target := .atom lanon_003f00a79e91920624d59726495b7b90_13Atom.id 0, addend := 0 },
    { offset := 0x68, kind := .call26, target := .atom cliDirPutStrAtom.id 0, addend := 0 },
    { offset := 0x84, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore10fill_bytes" false, addend := 0 },
    { offset := 0xc4, kind := .call26, target := .sym "_RNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytes" false, addend := 0 },
    { offset := 0xdc, kind := .call26, target := .sym "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop" false, addend := 0 },
    { offset := 0xe4, kind := .call26, target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false, addend := 0 },
    { offset := 0x108, kind := .call26, target := .atom rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom.id 0, addend := 0 }
  ] }

set_option maxRecDepth 100000 in
private theorem cliRunSub0354Atom_ok :
    checkSubCodeAtom cliRunAtom cliRunSub0354Atom 0x0354 = true := by decide

private def cliRunSub0e54Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0xe54 }, align := 4,
  bytes := [
    0xe9#8, 0x6f#8, 0x42#8, 0xf9#8, 0xe8#8, 0x73#8, 0x42#8, 0xf9#8, 0xe9#8, 0xa3#8, 0x1b#8, 0xa9#8, 0xb6#8, 0x00#8, 0x00#8, 0xb4#8,
    0xe0#8, 0x03#8, 0x19#8, 0xaa#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe8#8, 0x0b#8, 0x40#8, 0x91#8, 0xe0#8, 0x83#8, 0x09#8, 0x91#8, 0x08#8, 0xc1#8, 0x0e#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe8#8, 0x07#8, 0x40#8, 0x91#8, 0x40#8, 0x83#8, 0x00#8, 0x91#8, 0x08#8, 0x41#8, 0x1d#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xfa#8, 0xe3#8, 0x40#8, 0xf9#8, 0x36#8, 0x00#8, 0x80#8, 0x52#8, 0xf8#8, 0xdb#8, 0x00#8, 0xf9#8, 0xda#8, 0x0b#8, 0x00#8, 0xb5#8
  ],
  relocs := [
    { offset := 0x1c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x2c, kind := .call26, target := .sym "_RNvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve9PublicKeyNtB5_8KeySerde9serialize" false, addend := 0 },
    { offset := 0x3c, kind := .call26, target := .sym "_RNvXs2_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve10PrivateKeyNtB5_8KeySerde9serialize" false, addend := 0 }
  ] }

set_option maxRecDepth 100000 in
private theorem cliRunSub0e54Atom_ok :
    checkSubCodeAtom cliRunAtom cliRunSub0e54Atom 0x0e54 = true := by decide

private def cliRunSub1018Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x1018 }, align := 4,
  bytes := [
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x1a#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x40#8, 0xe9#8, 0x00#8, 0xb4#8, 0xe1#8, 0xdf#8, 0x40#8, 0xf9#8, 0xe2#8, 0x03#8, 0x1a#8, 0xaa#8, 0xf9#8, 0x03#8, 0x00#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xd7#8, 0xc5#8, 0x3d#8, 0xe8#8, 0xe3#8, 0x51#8, 0xf9#8, 0xf8#8, 0x43#8, 0x13#8, 0x91#8,
    0xe9#8, 0xb3#8, 0x4b#8, 0xf9#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0xe1#8, 0x03#8, 0x1f#8, 0xaa#8, 0x00#8, 0x83#8, 0x81#8, 0x3c#8,
    0xe0#8, 0xef#8, 0xc8#8, 0x3d#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xe8#8, 0x73#8, 0x02#8, 0xf9#8, 0x23#8, 0x00#8, 0x80#8, 0x52#8,
    0x24#8, 0x00#8, 0x80#8, 0x52#8, 0xe9#8, 0x7f#8, 0x02#8, 0xf9#8, 0xe1#8, 0x3b#8, 0xc1#8, 0x3d#8, 0xe2#8, 0x3f#8, 0xc1#8, 0x3d#8,
    0xfa#8, 0x6b#8, 0x01#8, 0xf9#8, 0xe0#8, 0x07#8, 0x15#8, 0xad#8, 0xe2#8, 0xb3#8, 0x80#8, 0x3d#8, 0xf9#8, 0x6f#8, 0x01#8, 0xf9#8,
    0xfa#8, 0x73#8, 0x01#8, 0xf9#8, 0xff#8, 0x77#8, 0x01#8, 0xf9#8, 0xf6#8, 0xf3#8, 0x02#8, 0xb9#8, 0xff#8, 0x6b#8, 0x02#8, 0xf9#8,
    0xf6#8, 0x6f#8, 0x02#8, 0xf9#8, 0xff#8, 0x73#8, 0x02#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x6f#8, 0x42#8, 0xf9#8,
    0x29#8, 0x06#8, 0x80#8, 0x52#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0xe1#8, 0x83#8, 0x0a#8, 0x91#8, 0x09#8, 0x01#8, 0x00#8, 0x39#8,
    0xe0#8, 0x37#8, 0xc1#8, 0x3d#8, 0xf6#8, 0xb3#8, 0x0b#8, 0xf9#8, 0xe0#8, 0xd7#8, 0x85#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe1#8, 0x07#8, 0x40#8, 0x91#8, 0x60#8, 0x42#8, 0x01#8, 0x91#8, 0xe2#8, 0x43#8, 0x13#8, 0x91#8, 0x21#8, 0x40#8, 0x1d#8, 0x91#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0xc, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0x20, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0x88, kind := .call26, target := .atom cliDoReserveAtom.id 0, addend := 0 },
    { offset := 0xac, kind := .call26, target := .atom cliSpkEncodeToVecAtom.id 0, addend := 0 },
    { offset := 0xc0, kind := .call26, target := .atom cliDirPutStringAtom.id 0, addend := 0 }
  ] }

set_option maxRecDepth 100000 in
private theorem cliRunSub1018Atom_ok :
    checkSubCodeAtom cliRunAtom cliRunSub1018Atom 0x1018 = true := by decide

private def cliRunSub10dcAtom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x10dc }, align := 4,
  bytes := [
    0xf6#8, 0x57#8, 0x41#8, 0xf9#8, 0xe1#8, 0x5b#8, 0x41#8, 0xf9#8, 0xe8#8, 0x43#8, 0x13#8, 0x91#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe9#8, 0x43#8, 0x53#8, 0x39#8, 0xe8#8, 0x67#8, 0x53#8, 0x39#8, 0x3f#8, 0x05#8, 0x00#8, 0x71#8,
    0x01#8, 0x01#8, 0x00#8, 0x54#8, 0xe9#8, 0x63#8, 0x53#8, 0x39#8, 0x3f#8, 0x05#8, 0x00#8, 0x71#8, 0xcc#8, 0x16#8, 0x00#8, 0x54#8,
    0xf8#8, 0xdb#8, 0x40#8, 0xf9#8, 0x89#8, 0x4e#8, 0x00#8, 0x35#8, 0xea#8, 0x0f#8, 0x41#8, 0xb2#8, 0x7a#8, 0x02#8, 0x00#8, 0x14#8,
    0x09#8, 0xa3#8, 0x40#8, 0xb8#8, 0xea#8, 0xbf#8, 0x49#8, 0x79#8, 0xe0#8, 0x07#8, 0x40#8, 0x91#8, 0xeb#8, 0x77#8, 0x42#8, 0xf9#8,
    0xec#8, 0xc3#8, 0x53#8, 0x39#8, 0x00#8, 0x40#8, 0x1d#8, 0x91#8, 0x0d#8, 0x13#8, 0x40#8, 0xf8#8, 0x68#8, 0x23#8, 0x00#8, 0x39#8,
    0xe8#8, 0x73#8, 0x42#8, 0xf9#8, 0xf6#8, 0x2b#8, 0x00#8, 0xf9#8, 0xf9#8, 0xd3#8, 0x00#8, 0xf9#8, 0xe9#8, 0x83#8, 0x03#8, 0xb9#8,
    0xea#8, 0x0b#8, 0x07#8, 0x79#8, 0xeb#8, 0x93#8, 0x01#8, 0xf9#8, 0xec#8, 0xa3#8, 0x0c#8, 0x39#8, 0xed#8, 0xab#8, 0x0b#8, 0xf9#8,
    0x6a#8, 0xd3#8, 0x00#8, 0x78#8, 0x69#8, 0x93#8, 0x00#8, 0xb8#8, 0x68#8, 0xf3#8, 0x00#8, 0xf8#8, 0x6c#8, 0x7f#8, 0x00#8, 0x39#8,
    0x6b#8, 0x73#8, 0x01#8, 0xf8#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf9#8, 0x03#8, 0x00#8, 0xaa#8, 0xfb#8, 0x03#8, 0x01#8, 0xaa#8,
    0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x3a#8, 0x14#8, 0x00#8, 0xb4#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x1a#8, 0xaa#8,
    0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf8#8, 0xdb#8, 0x40#8, 0xf9#8, 0xc0#8, 0xdd#8, 0x00#8, 0xb4#8,
    0xe1#8, 0xd3#8, 0x40#8, 0xf9#8, 0xe2#8, 0x03#8, 0x1a#8, 0xaa#8, 0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x97#8, 0x00#8, 0x00#8, 0x14#8
  ],
  relocs := [
    { offset := 0x10, kind := .call26, target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey11deserialize" false, addend := 0 },
    { offset := 0x94, kind := .call26, target := .sym "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize" false, addend := 0 },
    { offset := 0xa8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0xb4, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0xcc, kind := .call26, target := .sym "memcpy" false, addend := 0 }
  ] }

set_option maxRecDepth 100000 in
private theorem cliRunSub10dcAtom_ok :
    checkSubCodeAtom cliRunAtom cliRunSub10dcAtom 0x10dc = true := by decide

private def cliRunSub140cAtom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x140c }, align := 4,
  bytes := [
    0xe0#8, 0x0b#8, 0x40#8, 0x91#8, 0xe8#8, 0x23#8, 0x03#8, 0xb9#8, 0xe8#8, 0x83#8, 0x0c#8, 0x91#8, 0x89#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0xc0#8, 0x0e#8, 0x91#8, 0xe1#8, 0x43#8, 0x13#8, 0x91#8, 0x62#8, 0x00#8, 0x80#8, 0x52#8, 0xe8#8, 0x6b#8, 0x02#8, 0xf9#8,
    0xe9#8, 0x6f#8, 0x02#8, 0xf9#8, 0xf9#8, 0x73#8, 0x02#8, 0xf9#8, 0xfb#8, 0x77#8, 0x02#8, 0xf9#8, 0xf6#8, 0x7b#8, 0x02#8, 0xf9#8,
    0xfa#8, 0x7f#8, 0x02#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xba#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x1a#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xbb#8, 0x00#8, 0x00#8, 0xb4#8,
    0xe0#8, 0x03#8, 0x19#8, 0xaa#8, 0xe1#8, 0x03#8, 0x1b#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf6#8, 0x6f#8, 0x42#8, 0xf9#8,
    0xe4#8, 0x73#8, 0x42#8, 0xf9#8, 0xe0#8, 0x07#8, 0x40#8, 0x91#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8,
    0x00#8, 0x40#8, 0x1d#8, 0x91#8, 0xe2#8, 0x01#8, 0x80#8, 0x52#8, 0xe3#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe1#8, 0x07#8, 0x40#8, 0x91#8, 0xe2#8, 0x0b#8, 0x40#8, 0x91#8, 0x60#8, 0x62#8, 0x04#8, 0x91#8, 0x21#8, 0x40#8, 0x1d#8, 0x91#8,
    0x42#8, 0xc0#8, 0x0e#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x6b#8, 0x42#8, 0xf9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8,
    0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x34, kind := .call26, target := .atom cliSliceConcatAtom.id 0, addend := 0 },
    { offset := 0x48, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x5c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x68, kind := .call26, target := .atom cliDecimalAtom.id 0, addend := 0 },
    { offset := 0x78, kind := .adrpHi21, target := .atom lanon_003f00a79e91920624d59726495b7b90_46Atom.id 0, addend := 0 },
    { offset := 0x7c, kind := .addLo12, target := .atom lanon_003f00a79e91920624d59726495b7b90_46Atom.id 0, addend := 0 },
    { offset := 0x8c, kind := .call26, target := .atom cliPathAtom.id 0, addend := 0 },
    { offset := 0xa4, kind := .call26, target := .atom cliDirPutStringAtom.id 0, addend := 0 },
    { offset := 0xb8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
  ] }

set_option maxRecDepth 100000 in
private theorem cliRunSub140cAtom_ok :
    checkSubCodeAtom cliRunAtom cliRunSub140cAtom 0x140c = true := by decide

/-! ## 5. Stage 1b (`+0x0354 → +0x0e54`): Public Identity/RegId, `spkKp`, & `spkSig` -/

set_option maxHeartbeats 400000 in
private theorem run_prelude_0354_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb : MachineRegs) (spF fp sretPtr storesPtr nextPtr : BitVec 64)
    (dqTape : Dfrac) (tape : List (BitVec 8))
    (cap23 : Nat) (ptr23 x28Val : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hphys : stage1bPhys ≤ remPhys) (hslots : stage1bSlots ≤ remSlots)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hstack : 16384 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64)
    (hx23 : rb.x23 = BitVec.ofNat 64 cap23) (hx24 : rb.x24 = ptr23)
    (hx26 : rb.x26.truncate 32 = keygenRegId tape)
    (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = x28Val)
    (hsimd : RunSimdSaved rb0 rb) :
    let idKp := keygenCurveKeyPair tape 0
    let regId := keygenRegId tape
    let spkKp := keygenCurveKeyPair tape 36
    let spkPub := spkKp.publicKey.serialize
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x0354#64)
      (pl.atomAddr cliRunAtom.id + 0x0e54#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        DirOwn (MallocngBlock γ) (storesPtr + 280#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full [] ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x260#64) 64 ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗
        ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 36 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 36 tape.length)) (tape.drop 36) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ (rb1 : MachineRegs) (spkPubPtr : BitVec 64),
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧
          rb1.x20 = sretPtr ∧ rb1.x21 = 0xffffffffffffffff#64 ∧
          rb1.x22 = 33#64 ∧ rb1.x23 = BitVec.ofNat 64 cap23 ∧ rb1.x24 = ptr23 ∧
          rb1.x25 = spkPubPtr ∧ rb1.x26 = spF + 0x260#64 ∧
          rb1.x27 = spF + 0x1750#64 ∧ rb1.x28 = x28Val ∧
          spkPubPtr ≠ 0#64 ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        DirOwn (MallocngBlock γ) (storesPtr + 280#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full
          [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize),
           (regIdFileBytes, le32 regId)] ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        PublicKeyAt (spF + 0x260#64) .full spkKp.publicKey ∗
        PrivateKeyAt (spF + 0x280#64) .full spkKp.privateKey ∗
        ptsTo spkPubPtr .full spkPub ∗ MallocngBlock γ spkPubPtr 33 ∗
        ptsToU64 (spF + 0x4d0#64) .full 0#64 ∗
        RustBoxSliceOwn (MallocngBlock γ) (spF + 0x4d8#64) .full spkSig ∗
        ptsToUninit (spF + 0x4e8#64) 40 ∗
        ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 132 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 132 tape.length)) (tape.drop 132) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - stage1bPhys) (remSlots - stage1bSlots)) := by
  dsimp only; unfold ReachesAt
  have hcoins := hrm_to_coins hctx
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub0354Atom.id) (startOff := 0x0354) hpl.hrm.no_veneers
  have v04 := hnv cliRunSub0354Atom.id 0x04; have v28 := hnv cliRunSub0354Atom.id 0x28
  have v2c := hnv cliRunSub0354Atom.id 0x2c; have v38 := hnv cliRunSub0354Atom.id 0x38
  have v68 := hnv cliRunSub0354Atom.id 0x68; have v84 := hnv cliRunSub0354Atom.id 0x84
  have vc4 := hnv cliRunSub0354Atom.id 0xc4; have vdc := hnv cliRunSub0354Atom.id 0xdc
  have ve4 := hnv cliRunSub0354Atom.id 0xe4; have v108 := hnv cliRunSub0354Atom.id 0x108
  have hro50_ne : (shiftAtomPl pl cliRunAtom.id cliRunSub0354Atom.id 0x0354).atomAddr
      lanon_003f00a79e91920624d59726495b7b90_50Atom.id =
      pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub0354Atom.id
      lanon_003f00a79e91920624d59726495b7b90_50Atom.id 0x0354 (by decide)
  have hro13_ne : (shiftAtomPl pl cliRunAtom.id cliRunSub0354Atom.id 0x0354).atomAddr
      lanon_003f00a79e91920624d59726495b7b90_13Atom.id =
      pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub0354Atom.id
      lanon_003f00a79e91920624d59726495b7b90_13Atom.id 0x0354 (by decide)
  have hro50 : ctx ⊢ ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id).toNat + 12 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id) .discarded keygenPubIdentityKeyFileBytes := by
    have h := extract_ro_pts_bnd (hrm_ro_50 hctx); rw [ro50_bytes_eq] at h; exact h
  have hro13 : ctx ⊢ ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id).toNat + 15 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .discarded regIdFileBytes := by
    have h := extract_ro_pts_bnd (hrm_ro_13 hctx); rw [ro13_bytes_eq] at h; exact h
  have hctx_ro : ctx ⊢ ctx ∗
      (⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id).toNat + 12 ≤ 2 ^ 64⌝ ∗
       ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id) .discarded keygenPubIdentityKeyFileBytes) ∗
      (⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id).toNat + 15 ≤ 2 ^ 64⌝ ∗
       ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .discarded regIdFileBytes) := by
    refine Entails.trans (Entails.of_eq (Carbon.pers_dup ctx)) (sepConj_mono_right _ ?_)
    exact Entails.trans (Entails.of_eq (Carbon.pers_dup ctx)) (sepConj_mono hro50 hro13)
  sep_rw [hctx_ro]
  sym_open_inv as ⟨hro50_bnd, hro13_bnd⟩
  have hrb : rb = { rb with sp := spF, x29 := fp, x19 := storesPtr, x20 := sretPtr, x21 := 0xffffffffffffffff#64, x23 := BitVec.ofNat 64 cap23, x24 := ptr23, x27 := spF + 0x1750#64, x28 := x28Val } := by
    cases rb; dsimp only at hsp hfp hx19 hx20 hx21 hx23 hx24 hx27 hx28
    rw [hsp, hfp, hx19, hx20, hx21, hx23, hx24, hx27, hx28]
  rw [hrb]
  -- Unpack `IdentityKeyPairAt` into `PublicKeyAt` + `PrivateKeyAt`
  have hunf_id : IdentityKeyPairAt (spF + 0x220#64) .full
        ⟨(keygenCurveKeyPair tape 0).publicKey⟩ (keygenCurveKeyPair tape 0).privateKey ⊢
      ⌜(spF + 0x220#64).toNat + 64 ≤ 2 ^ 64⌝ ∗
      PublicKeyAt (spF + 0x220#64) .full (keygenCurveKeyPair tape 0).publicKey ∗
      PrivateKeyAt (spF + 0x240#64) .full (keygenCurveKeyPair tape 0).privateKey := by
    unfold IdentityKeyPairAt IdentityKeyAt
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [hunf_id]
  sym_open_inv as ⟨hidkp64⟩
  have h4d0_24 : (spF + 0x4d0#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have h4d0_32 : (spF + 0x4d0#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have h1750_32 : (spF + 0x1750#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have h4d0_888 : ptsToUninit (spF + 0x4d0#64) 24 ⊢
      (ptsToUninit (spF + 0x4d0#64) 8 ∗ ptsToUninit (spF + 0x4d8#64) 8 ∗ ptsToUninit (spF + 0x4e0#64) 8) := by
    rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 8) (n := 16) (by decide),
        ptsToUninit_add (addr := (spF + 0x4d0#64) + 8#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have h4d0_24_40 : ptsToUninit (spF + 0x4d0#64) 64 ⊢
      (ptsToUninit (spF + 0x4d0#64) 24 ∗ ptsToUninit (spF + 0x4e8#64) 40) := by
    rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 24) (n := 40) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [h4d0_24_40]
  refine reaches_enter_cliRunSub cliRunSub0354Atom 0x0354 0x00 cliRunSub0354Atom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  -- 1. `PublicKey::serialize(sp + 0x220)` -> `Dir::put(pubDir, "identity-key")`
  sym_steps to 0x04
  have hp1_le : poolAllocPhys 33 ≤ remPhys := by unfold stage1bPhys at hphys; omega
  have hs1_le : poolAllocSlots6400 33 ≤ remSlots := by unfold stage1bSlots at hslots; omega
  sym_call (liftRunSymOk cliRunSub0354Atom 0x0354
    (deps.proto.public_key_serialize_ok (spF + 0x220#64) .full (keygenCurveKeyPair tape 0).publicKey
      gid0 ma0 m0 paFloor saFloor remPhys remSlots))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  dsimp only [BoxSliceRegsOwn]
  sym_open_inv as ⟨hidpk_63, hidpk_ne, hidpk_bnd, hidpk_len⟩
  have hname4 : ∀ {x : BitVec 64}, x ≠ 0#64 → ∃ b : BitVec 64, x = b := fun _ => ⟨_, rfl⟩
  obtain ⟨idPkPtr, hidPkPtr_eq⟩ := hname4 hidpk_ne
  rw [hidPkPtr_eq] at hidpk_ne hidpk_bnd ⊢
  have hidpk_len33 : (keygenCurveKeyPair tape 0).publicKey.serialize.length = 33 := by
    simp [PublicKey.serialize]
  simp only [hidpk_len33, show (33 : Nat) ≠ 0 by decide, ↓reduceIte] at hidpk_63 hidpk_bnd hidpk_len ⊢
  sep_rw [h4d0_888]
  sym_steps to 0x28
  rw [hro50_ne, hidpk_len]
  have hpack_idpk : (ptsToU64 (spF + 0x4d0#64) .full 33#64 ∗
      ptsToU64 (spF + 0x4d8#64) .full idPkPtr ∗
      ptsToU64 (spF + 0x4e0#64) .full 33#64 ∗
      ptsTo idPkPtr .full (keygenCurveKeyPair tape 0).publicKey.serialize ∗
      MallocngBlock γ idPkPtr 33) ⊢
      RustVecU8Own (MallocngBlock γ) (spF + 0x4d0#64) .full (keygenCurveKeyPair tape 0).publicKey.serialize := by
    have h := pack_rustVecU8_exact (γ := γ) (spF + 0x4d0#64) idPkPtr
      (keygenCurveKeyPair tape 0).publicKey.serialize h4d0_24
      (by rw [hidpk_len33]; decide) (by omega) hidpk_ne (by rw [hidpk_len33]; exact hidpk_bnd)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, hidpk_len33] at h; exact h
  sep_rw [hpack_idpk]
  let rp1 := remPhys - poolAllocPhys 33
  let rs1 := remSlots - poolAllocSlots6400 33
  have hp2_le : dirPutStrPoolPhys 12 0 ≤ rp1 := by dsimp only [rp1]; unfold stage1bPhys at hphys; omega
  have hs2_le : dirPutStrPoolSlots6400 12 0 ≤ rs1 := by dsimp only [rs1]; unfold stage1bSlots at hslots; omega
  sym_call (liftRunAtomOk cliRunSub0354Atom 0x0354
    (deps.pool.dir_put_str_ok (storesPtr + 280#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id)
      (spF + 0x4d0#64) 6 .discarded [] keygenPubIdentityKeyFileBytes
      (keygenCurveKeyPair tape 0).publicKey.serialize gid0 ma0 m0 paFloor saFloor rp1 rs1))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  -- 2. `shim`, `alloc(4)`, `str w26`, `Dir::put(pubDir, "registration-id")`
  sym_call (liftRunSymOk cliRunSub0354Atom 0x0354
    (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.hrm.runtime hrt))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  sym_steps to 0x38
  let rp2 := rp1 - dirPutStrPoolPhys 12 0
  let rs2 := rs1 - dirPutStrPoolSlots6400 12 0
  have h4_le : 1 ≤ (4 : Nat) ∧ (4 : Nat) ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      (1 : Nat) ≤ 16 ∧ (1 : Nat) ≤ (4 : Nat) := by decide
  have hp3_le : poolAllocPhys 4 ≤ rp2 := by dsimp only [rp2, rp1]; unfold stage1bPhys at hphys; omega
  have hs3_le : poolAllocSlots6400 4 ≤ rs2 := by dsimp only [rs2, rs1]; unfold stage1bSlots at hslots; omega
  sym_call (liftRunSymOk cliRunSub0354Atom 0x0354
    (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 4 rp2 rs2))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  sym_open_inv as ⟨hbuf4_ne, _, _, hbuf4_bnd⟩
  obtain ⟨buf4, hbuf4_eq⟩ := hname4 hbuf4_ne
  rw [hbuf4_eq] at hbuf4_ne hbuf4_bnd ⊢
  sep_rw [h4d0_888]
  sym_branch hoom4
  · exfalso; exact hbuf4_ne (by simpa using hoom4)
  sym_steps to 0x68
  rw [hro13_ne]
  have hpack_reg : (ptsToU64 (spF + 0x4d0#64) .full 4#64 ∗
      ptsToU64 (spF + 0x4d8#64) .full buf4 ∗
      ptsToU64 (spF + 0x4e0#64) .full 4#64 ∗
      ptsTo buf4 .full (Arm64.leBytes32 (BitVec.truncate 32 rb.x26)) ∗
      MallocngBlock γ buf4 4) ⊢
      RustVecU8Own (MallocngBlock γ) (spF + 0x4d0#64) .full (le32 (keygenRegId tape)) := by
    rw [hx26, leBytes32_eq_le32]
    have h4 := pack_rustVecU8_exact (γ := γ) (spF + 0x4d0#64) buf4 (le32 (keygenRegId tape))
      h4d0_24 (by simp [le32]) (by simp [le32]) hbuf4_ne (by simpa [le32] using hbuf4_bnd)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, show (le32 (keygenRegId tape)).length = 4 from rfl] at h4
    exact h4
  sep_rw [hpack_reg]
  let rp3 := rp2 - poolAllocPhys 4
  let rs3 := rs2 - poolAllocSlots6400 4
  have hp4_le : dirPutStrPoolPhys 15 1 ≤ rp3 := by dsimp only [rp3, rp2, rp1]; unfold stage1bPhys at hphys; omega
  have hs4_le : dirPutStrPoolSlots6400 15 1 ≤ rs3 := by dsimp only [rs3, rs2, rs1]; unfold stage1bSlots at hslots; omega
  have hup1 : dirUpsert [] keygenPubIdentityKeyFileBytes (keygenCurveKeyPair tape 0).publicKey.serialize =
      [(keygenPubIdentityKeyFileBytes, (keygenCurveKeyPair tape 0).publicKey.serialize)] := rfl
  rw [hup1]
  sym_call (liftRunAtomOk cliRunSub0354Atom 0x0354
    (deps.pool.dir_put_str_ok (storesPtr + 280#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id)
      (spF + 0x4d0#64) 6 .discarded
      [(keygenPubIdentityKeyFileBytes, (keygenCurveKeyPair tape 0).publicKey.serialize)]
      regIdFileBytes (le32 (keygenRegId tape)) gid0 ma0 m0 paFloor saFloor rp3 rs3))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  -- 3. `spkKp`: zero `[sp+0x4d0..0x4f0)`, `Coins::fill_bytes(32)`, clamp, `derive_public_key_bytes`, `drop`
  refine reaches_merge_uninit (spF + 0x4d0#64) 24 40 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have h4d0_16_16_32 : ptsToUninit (spF + 0x4d0#64) 64 ⊢
      (ptsToUninit (spF + 0x4d0#64) 16 ∗ ptsToUninit (spF + 0x4e0#64) 16 ∗ ptsToUninit (spF + 0x4f0#64) 32) := by
    rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 16) (n := 48) (by decide),
        ptsToUninit_add (addr := (spF + 0x4d0#64) + 16#64) (m := 16) (n := 32) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [h4d0_16_16_32]
  sym_steps to 0x84
  refine reaches_forget_ptsTo (spF + 0x4d0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (spF + 0x4e0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 16 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_call (liftRunSymOk cliRunSub0354Atom 0x0354
    (ratchet_coins_fill_bytes_uninit_sym_ok (onExit := onExit) dqTape (spF + 0x4d0#64)
      (nextPtr + BitVec.ofNat 64 (Nat.min 36 tape.length)) 32 (tape.drop 36) hpl.coins hcoins))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  refine reaches_coins_merge pl nextPtr dqTape tape 36 32 68 (by decide) (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  let raw1 : List (BitVec 8) := (coinsDraw (tape.drop 36) 32).1
  have hraw1_32 : raw1.length = 32 := coinsDraw_fst_length (tape.drop 36) 32
  have hraw1_eq : raw1 = (tapeSliceVec tape 36 32).toList := coinsDraw_eq_tapeSliceVec tape 36 32
  let cl1Vec : List.Vector (BitVec 8) 32 := clampScalar (tapeSliceVec tape 36 32)
  let cl1 : List (BitVec 8) := cl1Vec.toList
  have hcl1_32 : cl1.length = 32 := cl1Vec.2
  have hraw1_sub : (⟨raw1, hraw1_32⟩ : List.Vector (BitVec 8) 32) = tapeSliceVec tape 36 32 :=
    Subtype.ext hraw1_eq
  rcases clamp_split32 hraw1_32 with ⟨b0, mid30, b31, hmid30, hraw_sp, hcl_sp⟩
  rw [hraw1_sub] at hcl_sp
  have hraw_pts : ptsTo (spF + 0x4d0#64) .full raw1 ⊢
      (ptsToU8 (spF + 0x4d0#64) .full b0 ∗ ptsTo (spF + 0x4d1#64) .full mid30 ∗
       ptsToU8 (spF + 0x4ef#64) .full b31) := by
    rw [hraw_sp, ptsTo_split_1_30_1 _ b0 mid30 b31 hmid30]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [hraw_pts]
  sym_steps to 0xb4
  rw [clamp_bfxil_u8 b31, clamp_and_f8_u8 b0]
  have hcl_pts : (ptsToU8 (spF + 0x4d0#64) .full (b0 &&& 0xf8#8) ∗
      ptsTo (spF + 0x4d1#64) .full mid30 ∗
      ptsToU8 (spF + 0x4ef#64) .full ((b31 &&& 0x7f#8) ||| 0x40#8)) ⊢
      ptsTo (spF + 0x4d0#64) .full cl1 := by
    dsimp only [cl1, cl1Vec]
    rw [hcl_sp, ptsTo_split_1_30_1 _ (b0 &&& 0xf8#8) mid30 ((b31 &&& 0x7f#8) ||| 0x40#8) hmid30]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [hcl_pts]
  have hcl_split : ptsTo (spF + 0x4d0#64) .full cl1 ⊢
      (ptsToU128 (spF + 0x4d0#64) .full (Arm64.word128OfBytesLE cl1 0) ∗
       ptsToU128 (spF + 0x4e0#64) .full (Arm64.word128OfBytesLE cl1 16)) := by
    rw [ptsTo_32_split_u128 (spF + 0x4d0#64) .full hcl1_32]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have h1750_sp : ptsToUninit (spF + 0x1750#64) 32 ⊢
      (ptsToUninit (spF + 0x1750#64) 16 ∗ ptsToUninit (spF + 0x1760#64) 16) := by
    rw [ptsToUninit_add (addr := spF + 0x1750#64) (m := 16) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have h260_sp : ptsToUninit (spF + 0x260#64) 64 ⊢
      (ptsToUninit (spF + 0x260#64) 32 ∗ ptsToUninit (spF + 0x280#64) 32) := by
    rw [ptsToUninit_add (addr := spF + 0x260#64) (m := 32) (n := 32) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [hcl_split]; sep_rw [h1750_sp]; sep_rw [h260_sp]
  sym_steps to 0xc4
  have h1750_join : (ptsToU128 (spF + 0x1750#64) .full (Arm64.word128OfBytesLE cl1 0) ∗
      ptsToU128 (spF + 0x1760#64) .full (Arm64.word128OfBytesLE cl1 16)) ⊢
      ptsTo (spF + 0x1750#64) .full cl1 := by
    rw [ptsTo_32_split_u128 (spF + 0x1750#64) .full hcl1_32]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [h1750_join]
  refine reaches_forget_ptsTo (spF + 0x4d0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (spF + 0x4e0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 16 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 32 32 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have h260_32 : (spF + 0x260#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  sym_call (liftRunSymOk cliRunSub0354Atom 0x0354
    (deps.crypto.derive_public_key_bytes_ok (spF + 0x260#64) (spF + 0x1750#64) .full cl1))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  have h1750_sp2 : ptsTo (spF + 0x1750#64) .full cl1 ⊢
      (ptsToU128 (spF + 0x1750#64) .full (Arm64.word128OfBytesLE cl1 0) ∗
       ptsToU128 (spF + 0x1760#64) .full (Arm64.word128OfBytesLE cl1 16)) := by
    rw [ptsTo_32_split_u128 (spF + 0x1750#64) .full hcl1_32]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [h1750_sp2]
  sym_steps to 0xdc
  sep_rw [h1750_join]
  rw [leBytes128_pair_of_len32 hcl1_32]
  sym_call (liftRunSymOk cliRunSub0354Atom 0x0354
    (deps.crypto.static_secret_drop_ok (spF + 0x1750#64) cl1))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  have hspk_pub_pack : ptsTo (spF + 0x260#64) .full (x25519Pubkey cl1) ⊢
      PublicKeyAt (spF + 0x260#64) .full (keygenCurveKeyPair tape 36).publicKey := by
    dsimp only [cl1, cl1Vec]
    rw [keygenCurveKeyPair_pub_eq tape 36]
    unfold PublicKeyAt; exact pure_sepConj_intro_left h260_32 Entails.rfl
  have hspk_priv_pack : ptsTo (spF + 0x280#64) .full cl1 ⊢
      PrivateKeyAt (spF + 0x280#64) .full (keygenCurveKeyPair tape 36).privateKey := by
    dsimp only [cl1, cl1Vec]
    rw [keygenCurveKeyPair_priv_eq tape 36]
    unfold PrivateKeyAt; exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
  sep_rw [hspk_pub_pack]; sep_rw [hspk_priv_pack]
  -- 4. `PublicKey::serialize(sp + 0x260)` -> `xeddsa_sign(sp + 0x4d0, idPriv, spkPub, coins)` -> `b.ne +0x0e54`
  sym_steps to 0xe4
  let rp4 := rp3 - dirPutStrPoolPhys 15 1
  let rs4 := rs3 - dirPutStrPoolSlots6400 15 1
  have hp5_le : poolAllocPhys 33 ≤ rp4 := by dsimp only [rp4, rp3, rp2, rp1]; unfold stage1bPhys at hphys; omega
  have hs5_le : poolAllocSlots6400 33 ≤ rs4 := by dsimp only [rs4, rs3, rs2, rs1]; unfold stage1bSlots at hslots; omega
  sym_call (liftRunSymOk cliRunSub0354Atom 0x0354
    (deps.proto.public_key_serialize_ok (spF + 0x260#64) .full (keygenCurveKeyPair tape 36).publicKey
      gid0 ma0 m0 paFloor saFloor rp4 rs4))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  dsimp only [BoxSliceRegsOwn]
  sym_open_inv as ⟨hspk_63, hspk_ne, hspk_bnd, hspk_len⟩
  have hspk_len33 : (keygenCurveKeyPair tape 36).publicKey.serialize.length = 33 := by
    simp [PublicKey.serialize]
  simp only [hspk_len33, show (33 : Nat) ≠ 0 by decide, ↓reduceIte] at hspk_63 hspk_bnd hspk_len ⊢
  obtain ⟨spkPubPtr, hspkPtr_eq⟩ := hname4 hspk_ne
  rw [hspkPtr_eq] at hspk_ne hspk_bnd ⊢
  sep_rw [h4d0_24_40]
  sym_steps to 0x108
  rw [hspk_len]
  let rp5 := rp4 - poolAllocPhys 33
  let rs5 := rs4 - poolAllocSlots6400 33
  have hp6_le : poolAllocPhys 64 ≤ rp5 := by dsimp only [rp5, rp4, rp3, rp2, rp1]; unfold stage1bPhys at hphys; omega
  have hs6_le : poolAllocSlots6400 64 ≤ rs5 := by dsimp only [rs5, rs4, rs3, rs2, rs1]; unfold stage1bSlots at hslots; omega
  have hxed_atom := deps.crypto.xeddsa_sign_ok (spF + 0x4d0#64) (spF + 0x240#64) spkPubPtr
    (fp - 17#64) (nextPtr + BitVec.ofNat 64 (Nat.min 68 tape.length)) .full .full dqTape
    (keygenCurveKeyPair tape 0).privateKey (keygenCurveKeyPair tape 36).publicKey.serialize
    (tape.drop 68) gid0 ma0 m0 paFloor saFloor rp5 rs5
  rw [deps.crypto.sym_xeddsa_sign] at hxed_atom
  have h33_le : (keygenCurveKeyPair tape 36).publicKey.serialize.length ≤ 4096 := by
    rw [hspk_len33]; decide
  have hspk_bnd' : spkPubPtr.toNat + (keygenCurveKeyPair tape 36).publicKey.serialize.length ≤ 2 ^ 64 := by
    rw [hspk_len33]; exact hspk_bnd
  have hspk_len_bv : (33#64 : BitVec 64) =
      BitVec.ofNat 64 (keygenCurveKeyPair tape 36).publicKey.serialize.length := by
    rw [hspk_len33]
  sym_call (liftRunAtomOk cliRunSub0354Atom 0x0354 hxed_atom)
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  refine reaches_coins_merge pl nextPtr dqTape tape 68 64 132 (by decide) (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x114
  sym_branch hne1
  -- Branch taken (`0#64 ≠ 1#64`) -> `+0x0e54`
  refine reaches_exit_cliRunSub_bv cliRunSub0354Atom 0x0354 0xb00#64 0x0e54#64 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id)
    .discarded keygenPubIdentityKeyFileBytes) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id)
    .discarded regIdFileBytes) (by sep_frame; exact Entails.rfl) ?_
  have hpack_id : (PublicKeyAt (spF + 0x220#64) .full (keygenCurveKeyPair tape 0).publicKey ∗
      PrivateKeyAt (spF + 0x240#64) .full (keygenCurveKeyPair tape 0).privateKey) ⊢
      IdentityKeyPairAt (spF + 0x220#64) .full
        ⟨(keygenCurveKeyPair tape 0).publicKey⟩ (keygenCurveKeyPair tape 0).privateKey := by
    unfold IdentityKeyPairAt IdentityKeyAt
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left hidkp64 Entails.rfl
  sep_rw [hpack_id]
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine Entails.trans ?_ (sepExists_intro _ spkPubPtr)
  have hup2 : dirUpsert
      [(keygenPubIdentityKeyFileBytes, (keygenCurveKeyPair tape 0).publicKey.serialize)]
      regIdFileBytes (le32 (keygenRegId tape)) =
      [(keygenPubIdentityKeyFileBytes, (keygenCurveKeyPair tape 0).publicKey.serialize),
       (regIdFileBytes, le32 (keygenRegId tape))] := by
    simp [dirUpsert, keygenPubIdentityKeyFileBytes, regIdFileBytes]
  have hrp_eq : rp5 - poolAllocPhys 64 = remPhys - stage1bPhys := by
    dsimp only [rp5, rp4, rp3, rp2, rp1]; unfold stage1bPhys; omega
  have hrs_eq : rs5 - poolAllocSlots6400 64 = remSlots - stage1bSlots := by
    dsimp only [rs5, rs4, rs3, rs2, rs1]; unfold stage1bSlots; omega
  rw [hup2, hrp_eq, hrs_eq, tapeSliceVec_drop]
  refine pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hspk_ne, hsimd⟩ ?_
  sep_cancel

/-! ## 6. Stage 2 (`+0x0e54 → +0x1018`): Move `spkSig`, `dealloc`, `Xs1`, `Xs2`, Spill `ptr23` -/

private theorem ptsToU128_append64 (addr : BitVec 64) (dq : Dfrac) (hi lo : BitVec 64) :
    ptsToU128 addr dq (hi ++ lo) =
      (ptsToU64 addr dq lo ∗ ptsToU64 (addr + 8#64) dq hi) := by
  unfold ptsToU128 ptsToU64
  rw [leBytes128_append64, ptsTo_append (by simp [Arm64.leBytes64])]
  rfl

private theorem own_half_ne_full : Dfrac.own Qp.half ≠ Dfrac.full := by
  intro h
  have hq : Qp.half.val = Qp.full.val :=
    congrArg (fun d => match d with | .own q => q.val | .discarded => 0) h
  dsimp only [Qp.half, Qp.full] at hq
  grind

private theorem reaches_vec_unborrow_full {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (cap : Nat)
    (bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hperm : P ⊢ (RustVecU8Own block hdrPtr (.own Qp.half) bs ∗
      VecHalfWitness block hdrPtr cap bufPtr bs) ∗ R)
    (hk : Reaches onExit pc
      (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
       ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsTo bufPtr .full bs ∗
       VecU8Tail block cap bufPtr .full bs ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  sep_rw [rustVecU8Own_open_slice block hdrPtr (.own Qp.half) bs]
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro cap'
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro bufPtr'
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨_, _, _, _, _, _⟩
  unfold VecHalfWitness
  refine Reaches.assert_pure
    (φ := hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) (by sep_cancel) ?_
  rintro ⟨_, _, _, _, _⟩
  have hm0 := ptsToU64_half_merge_agree (addr := hdrPtr)
    (w1 := BitVec.ofNat 64 cap') (w2 := BitVec.ofNat 64 cap)
  have hm1 := ptsToU64_half_merge_agree (addr := hdrPtr + 8#64) (w1 := bufPtr') (w2 := bufPtr)
  have hm2 := ptsToU64_half_merge_agree (addr := hdrPtr + 16#64)
    (w1 := BitVec.ofNat 64 bs.length) (w2 := BitVec.ofNat 64 bs.length)
  sep_rw [hm0]; sep_rw [hm1]; sep_rw [hm2]
  refine Reaches.assert_pure (φ := bufPtr' = bufPtr) (by sep_cancel) fun hptr_eq => ?_
  subst hptr_eq
  have hm_bs := ptsTo_half_merge_agree (addr := bufPtr') (bs1 := bs) (bs2 := bs) rfl
  sep_rw [hm_bs]
  have htail_emp : VecU8Tail block cap' bufPtr' (.own Qp.half) bs = emp := by
    unfold VecU8Tail; split_ifs with hc hdq
    · rfl
    · exact absurd hdq own_half_ne_full
    · rfl
  rw [htail_emp]
  refine Reaches.mono_pre ?_ hk
  sep_cancel

private theorem nat_sub_4_le1 {a b c d r : Nat} (h : a + b + c + d ≤ r) : a ≤ r := by omega
private theorem nat_sub_4_le2 {a b c d r : Nat} (h : a + b + c + d ≤ r) : b ≤ r - a := by omega
private theorem nat_sub_4_le3 {a b c d r : Nat} (h : a + b + c + d ≤ r) : c ≤ r - a - b := by omega
private theorem nat_sub_4_le4 {a b c d r : Nat} (h : a + b + c + d ≤ r) : d ≤ r - a - b - c := by omega
private theorem nat_sub_4_eq {a b c d r : Nat} : r - a - b - c - d = r - (a + b + c + d) := by omega

set_option maxHeartbeats 400000 in
private theorem run_prelude_0e54_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb : MachineRegs)
    (spF fp sretPtr storesPtr : BitVec 64)
    (tape : List (BitVec 8))
    (cap23 : Nat) (ptr23 spkPubPtr x28Val : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap : Nat)
    (hpl : CliAllPlacement pl)
    (hphys : stage2Phys ≤ remPhys) (hslots : stage2Slots ≤ remSlots)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hstack : 16384 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64)
    (hx22 : rb.x22 = 33#64) (hx23 : rb.x23 = BitVec.ofNat 64 cap23)
    (hx24 : rb.x24 = ptr23) (hx25 : rb.x25 = spkPubPtr)
    (hx26 : rb.x26 = spF + 0x260#64) (hx27 : rb.x27 = spF + 0x1750#64)
    (hx28 : rb.x28 = x28Val) (hspk_ne : spkPubPtr ≠ 0#64)
    (hsimd : RunSimdSaved rb0 rb) :
    let idKp := keygenCurveKeyPair tape 0
    let spkKp := keygenCurveKeyPair tape 36
    let spkPub := spkKp.publicKey.serialize
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x0e54#64)
      (pl.atomAddr cliRunAtom.id + 0x1018#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x1b0#64) 8 ∗
        ptsToUninit (spF + 0x1b8#64) 16 ∗
        PublicKeyAt (spF + 0x260#64) .full spkKp.publicKey ∗
        PrivateKeyAt (spF + 0x280#64) .full spkKp.privateKey ∗
        ptsTo spkPubPtr .full spkPub ∗ MallocngBlock γ spkPubPtr 33 ∗
        ptsToU64 (spF + 0x4d0#64) .full 0#64 ∗
        RustBoxSliceOwn (MallocngBlock γ) (spF + 0x4d8#64) .full spkSig ∗
        ptsToUninit (spF + 0x4e8#64) 40 ∗
        ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsToUninit (spF + 0x23b0#64) 24 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ (rb1 : MachineRegs) (spkSigPtr : BitVec 64),
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧
          rb1.x20 = sretPtr ∧ rb1.x21 = 0xffffffffffffffff#64 ∧
          rb1.x22 = 1#64 ∧ rb1.x23 = BitVec.ofNat 64 cap23 ∧ rb1.x24 = ptr23 ∧
          rb1.x26 = 64#64 ∧ rb1.x27 = spF + 0x1750#64 ∧ rb1.x28 = x28Val ∧
          spkSigPtr ≠ 0#64 ∧ spkSigPtr.toNat + 64 ≤ 2 ^ 64 ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗
        ptsToU64 (spF + 0x1b8#64) .full spkSigPtr ∗
        ptsToU64 (spF + 0x1c0#64) .full 64#64 ∗
        ptsTo spkSigPtr .full spkSig ∗ MallocngBlock γ spkSigPtr 64 ∗
        ptsToUninit (spF + 0x260#64) 64 ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗
        RustVecU8Own (MallocngBlock γ) (spF + 0x1750#64) .full spkKp.privateKey.bytes.toList ∗
        ptsToUninit (spF + 0x1768#64) 8 ∗
        RustVecU8Own (MallocngBlock γ) (spF + 0x23b0#64) .full spkPub ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - stage2Phys) (remSlots - stage2Slots)) := by
  dsimp only; unfold ReachesAt
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub0e54Atom.id) (startOff := 0x0e54) hpl.hrm.no_veneers
  have v1c := hnv cliRunSub0e54Atom.id 0x1c
  have v2c := hnv cliRunSub0e54Atom.id 0x2c
  have v3c := hnv cliRunSub0e54Atom.id 0x3c
  let idKp := keygenCurveKeyPair tape 0
  let spkKp := keygenCurveKeyPair tape 36
  let spkPub := spkKp.publicKey.serialize
  let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
  have hsig_len : spkSig.length = 64 := List.Vector.toList_length _
  have hpub_len : spkPub.length = 33 := by simp [spkPub, PublicKey.serialize]
  have hunf_sig : RustBoxSliceOwn (MallocngBlock γ) (spF + 0x4d8#64) .full spkSig ⊢
      ∃ₛ spkSigPtr : BitVec 64,
        ⌜(spF + 0x4d8#64).toNat + 16 ≤ 2 ^ 64 ∧ 64 < 2 ^ 63 ∧
         spkSigPtr ≠ 0#64 ∧ spkSigPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (spF + 0x4d8#64) .full spkSigPtr ∗ ptsToU64 (spF + 0x4e0#64) .full 64#64 ∗
        ptsTo spkSigPtr .full spkSig ∗ MallocngBlock γ spkSigPtr 64 := by
    unfold RustBoxSliceOwn; rw [hsig_len]
    simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.rfl
  sep_rw [hunf_sig]
  sym_open_inv as ⟨spkSigPtr, _, _, hsig_ne, hsig_bnd⟩
  have hrb : rb = { rb with sp := spF, x29 := fp, x19 := storesPtr, x20 := sretPtr, x21 := 0xffffffffffffffff#64, x22 := 33#64, x23 := BitVec.ofNat 64 cap23, x24 := ptr23, x25 := spkPubPtr, x26 := spF + 0x260#64, x27 := spF + 0x1750#64, x28 := x28Val } := by
    cases rb; dsimp only at hsp hfp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28
    rw [hsp, hfp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28]
  rw [hrb]
  refine reaches_enter_cliRunSub cliRunSub0e54Atom 0x0e54 0x00 cliRunSub0e54Atom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  -- 1. Move `(spkSigPtr, 64)` to `[sp + 0x1b8..0x1c8)`, dealloc `spkPubPtr` (33 B)
  sym_steps to 0x1c
  have h1b8_split : ptsTo (spF + 0x1b8#64) .full (Arm64.leBytes64 spkSigPtr ++ Arm64.leBytes64 64#64) ⊢
      (ptsToU64 (spF + 0x1b8#64) .full spkSigPtr ∗ ptsToU64 (spF + 0x1c0#64) .full 64#64) := by
    rw [ptsTo_append (by simp [Arm64.leBytes64])]; simp only [BitVec.add_assoc]; exact Entails.rfl
  sep_rw [h1b8_split]
  refine reaches_forget_ptsTo spkPubPtr 33 (by sep_frame; exact Entails.rfl) hpub_len ?_
  sym_call (liftRunSymOk cliRunSub0e54Atom 0x0e54
    (deps.pool.rust_dealloc_ok spkPubPtr 33 gid0 ma0 m0 paFloor saFloor remPhys remSlots))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  -- 2. `Xs1`: `<curve::PublicKey as KeySerde>::serialize(sp + 0x23b0, sp + 0x260)`
  have h23b0_24 : (spF + 0x23b0#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hp1_le : 2 * poolAllocPhys 33 ≤ remPhys := by unfold stage2Phys at hphys; omega
  have hs1_le : 2 * poolAllocSlots6400 33 ≤ remSlots := by unfold stage2Slots at hslots; omega
  sym_steps to 0x2c
  sym_call (liftRunSymOk cliRunSub0e54Atom 0x0e54
    (deps.proto.curve_pub_key_serde_ok (spF + 0x23b0#64) (spF + 0x260#64) .full spkKp.publicKey
      gid0 ma0 m0 paFloor saFloor remPhys remSlots))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  -- 3. `Xs2`: `<curve::PrivateKey as KeySerde>::serialize(sp + 0x1750, sp + 0x280)`
  have h1750_sp : ptsToUninit (spF + 0x1750#64) 32 ⊢
      (ptsToUninit (spF + 0x1750#64) 24 ∗ ptsToUninit (spF + 0x1768#64) 8) := by
    rw [ptsToUninit_add (addr := spF + 0x1750#64) (m := 24) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [h1750_sp]
  have h1750_24 : (spF + 0x1750#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  let rp1 := remPhys - 2 * poolAllocPhys 33
  let rs1 := remSlots - 2 * poolAllocSlots6400 33
  have hp2_le : poolAllocPhys 32 ≤ rp1 := by dsimp only [rp1]; unfold stage2Phys at hphys; omega
  have hs2_le : poolAllocSlots6400 32 ≤ rs1 := by dsimp only [rs1]; unfold stage2Slots at hslots; omega
  sym_steps to 0x3c
  sym_call (liftRunSymOk cliRunSub0e54Atom 0x0e54
    (deps.proto.curve_priv_key_serde_ok (spF + 0x1750#64) (spF + 0x280#64) .full spkKp.privateKey
      gid0 ma0 m0 paFloor saFloor rp1 rs1))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  -- 4. Load `x26 = 64`, `w22 = 1`, store `ptr23` to `[sp + 0x1b0]`, `cbnz x26, +0x1018`
  sym_steps to 0x4c
  sym_branch hcbnz
  refine reaches_exit_cliRunSub_bv cliRunSub0e54Atom 0x0e54 0x1c4#64 0x1018#64 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  -- Forget dead `spkKp` (`spF + 0x260..0x2a0`) and `spF + 0x4d0..0x4e8` back to `ptsToUninit`
  have hunf_spk_pub : PublicKeyAt (spF + 0x260#64) .full spkKp.publicKey ⊢
      ptsTo (spF + 0x260#64) .full spkKp.publicKey.bytes.toList := by
    unfold PublicKeyAt; exact pure_sepConj_elim_left fun _ => Entails.rfl
  have hunf_spk_priv : PrivateKeyAt (spF + 0x280#64) .full spkKp.privateKey ⊢
      ptsTo (spF + 0x280#64) .full spkKp.privateKey.bytes.toList := by
    unfold PrivateKeyAt; exact pure_sepConj_elim_left fun _ => Entails.rfl
  sep_rw [hunf_spk_pub]; sep_rw [hunf_spk_priv]
  refine reaches_forget_ptsTo (spF + 0x260#64) 32 (by sep_frame; exact Entails.rfl)
    (List.Vector.toList_length _) ?_
  refine reaches_forget_ptsTo (spF + 0x280#64) 32 (by sep_frame; exact Entails.rfl)
    (List.Vector.toList_length _) ?_
  refine reaches_merge_uninit (spF + 0x260#64) 32 32 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x4d0#64) 0#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x4d8#64) spkSigPtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x4e0#64) 64#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 16 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 24 40 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine Entails.trans ?_ (sepExists_intro _ spkSigPtr)
  have hrp_eq : rp1 - poolAllocPhys 32 = remPhys - stage2Phys := by
    dsimp only [rp1]; unfold stage2Phys; omega
  have hrs_eq : rs1 - poolAllocSlots6400 32 = remSlots - stage2Slots := by
    dsimp only [rs1]; unfold stage2Slots; omega
  rw [hrp_eq, hrs_eq]
  refine pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsig_ne, hsig_bnd, hsimd⟩ ?_
  sep_cancel

/-! ## 7. Stage 3 (`+0x1018 → +0x10dc`): `spkRec` Assembly, `encode_to_vec`, & `signed/1` Write -/

set_option maxHeartbeats 600000 in
private theorem run_prelude_1018_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb : MachineRegs)
    (spF fp sretPtr storesPtr : BitVec 64)
    (tape : List (BitVec 8))
    (cap23 : Nat) (ptr23 spkSigPtr x28Val : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hphys : stage3Phys ≤ remPhys) (hslots : stage3Slots ≤ remSlots)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hstack : 16384 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64)
    (hx22 : rb.x22 = 1#64) (hx23 : rb.x23 = BitVec.ofNat 64 cap23)
    (hx24 : rb.x24 = ptr23) (hx26 : rb.x26 = 64#64)
    (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = x28Val)
    (hsig_ne : spkSigPtr ≠ 0#64) (hsig_bnd : spkSigPtr.toNat + 64 ≤ 2 ^ 64)
    (hsimd : RunSimdSaved rb0 rb) :
    let idKp := keygenCurveKeyPair tape 0
    let spkKp := keygenCurveKeyPair tape 36
    let spkPub := spkKp.publicKey.serialize
    let spkPriv := spkKp.privateKey.bytes.toList
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    let spkRec : SignedPreKeyRecordStructure :=
      { id := 1#32, publicKey := spkPub, privateKey := spkPriv, signature := spkSig, timestamp := 0#64 }
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x1018#64)
      (pl.atomAddr cliRunAtom.id + 0x10dc#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        DirOwn (MallocngBlock γ) (storesPtr + 80#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full [] ∗
        ptsToU64 (spF + 0x1b8#64) .full spkSigPtr ∗
        ptsToU64 (spF + 0x1c0#64) .full 64#64 ∗
        ptsTo spkSigPtr .full spkSig ∗ MallocngBlock γ spkSigPtr 64 ∗
        ptsToUninit (spF + 0x2a0#64) 88 ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗
        RustVecU8Own (MallocngBlock γ) (spF + 0x1750#64) .full spkPriv ∗
        ptsToUninit (spF + 0x1768#64) 8 ∗
        RustVecU8Own (MallocngBlock γ) (spF + 0x23b0#64) .full spkPub ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ (rb1 : MachineRegs) (pkCap : Nat) (pkPtr spkSigCopy1 : BitVec 64) (pad4 : List (BitVec 8)),
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧
          rb1.x20 = sretPtr ∧ rb1.x21 = 0xffffffffffffffff#64 ∧
          rb1.x22 = 1#64 ∧ rb1.x23 = BitVec.ofNat 64 cap23 ∧
          rb1.x24 = spF + 0x4d0#64 ∧ rb1.x25 = spkSigCopy1 ∧
          rb1.x26 = 64#64 ∧ rb1.x27 = spF + 0x1750#64 ∧ rb1.x28 = x28Val ∧
          33 ≤ pkCap ∧ pkCap < 2 ^ 63 ∧ pkPtr ≠ 0#64 ∧ pkPtr.toNat + pkCap ≤ 2 ^ 64 ∧
          spkSigCopy1 ≠ 0#64 ∧ spkSigCopy1.toNat + 64 ≤ 2 ^ 64 ∧ pad4.length = 4 ∧
          RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        DirOwn (MallocngBlock γ) (storesPtr + 80#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full
          [(decimalBytes 1, SignedPreKeyRecordStructure.encode spkRec)] ∗
        RustBoxSliceOwn (MallocngBlock γ) (spF + 0x1b8#64) .full spkSig ∗
        ptsToU64 (spF + 0x2a0#64) .full (BitVec.ofNat 64 pkCap) ∗
        ptsToU64 (spF + 0x2a8#64) .full pkPtr ∗
        ptsToU64 (spF + 0x2b0#64) .full 33#64 ∗
        ptsTo pkPtr .full spkPub ∗
        VecU8Tail (MallocngBlock γ) pkCap pkPtr .full spkPub ∗
        RustVecU8Own (MallocngBlock γ) (spF + 0x2b8#64) .full spkPriv ∗
        ptsToU64 (spF + 0x2d0#64) .full 64#64 ∗
        ptsToU64 (spF + 0x2d8#64) .full spkSigCopy1 ∗
        ptsToU64 (spF + 0x2e0#64) .full 64#64 ∗
        ptsTo spkSigCopy1 .full spkSig ∗ MallocngBlock γ spkSigCopy1 64 ∗
        ptsToU64 (spF + 0x2e8#64) .full 0#64 ∗
        ptsToU32 (spF + 0x2f0#64) .full 1#32 ∗
        ptsTo (spF + 0x2f4#64) .full pad4 ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗
        ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsToUninit (spF + 0x23b0#64) 24 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - stage3Phys) (remSlots - stage3Slots)) := by
  dsimp only; unfold ReachesAt
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub1018Atom.id) (startOff := 0x1018) hpl.hrm.no_veneers
  have v00 := hnv cliRunSub1018Atom.id 0x00; have v0c := hnv cliRunSub1018Atom.id 0x0c
  have v20 := hnv cliRunSub1018Atom.id 0x20; have v88 := hnv cliRunSub1018Atom.id 0x88
  have vac := hnv cliRunSub1018Atom.id 0xac; have vc0 := hnv cliRunSub1018Atom.id 0xc0
  let idKp := keygenCurveKeyPair tape 0
  let spkKp := keygenCurveKeyPair tape 36
  let spkPub := spkKp.publicKey.serialize
  let spkPriv := spkKp.privateKey.bytes.toList
  let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
  let spkRec : SignedPreKeyRecordStructure :=
    { id := 1#32, publicKey := spkPub, privateKey := spkPriv, signature := spkSig, timestamp := 0#64 }
  have hpub_len : spkPub.length = 33 := by simp [spkPub, PublicKey.serialize]
  have hpriv_len : spkPriv.length = 32 := List.Vector.toList_length _
  have hsig_len : spkSig.length = 64 := List.Vector.toList_length _
  have henc_len : (SignedPreKeyRecordStructure.encode spkRec).length = 137 :=
    spkRec_encode_len hpub_len hpriv_len hsig_len
  have hrb : rb = { rb with sp := spF, x29 := fp, x19 := storesPtr, x20 := sretPtr, x21 := 0xffffffffffffffff#64, x22 := 1#64, x23 := BitVec.ofNat 64 cap23, x24 := ptr23, x26 := 64#64, x27 := spF + 0x1750#64, x28 := x28Val } := by
    cases rb; dsimp only at hsp hfp hx19 hx20 hx21 hx22 hx23 hx24 hx26 hx27 hx28
    rw [hsp, hfp, hx19, hx20, hx21, hx22, hx23, hx24, hx26, hx27, hx28]
  rw [hrb]
  refine reaches_enter_cliRunSub cliRunSub1018Atom 0x1018 0x00 cliRunSub1018Atom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  -- 1. `shim`, `alloc(64)` -> `spkSigCopy1`, `memcpy(spkSigCopy1, spkSigPtr, 64)`
  sym_call (liftRunSymOk cliRunSub1018Atom 0x1018
    (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.hrm.runtime hrt))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  sym_steps to 0x0c
  have h64_le : 1 ≤ (64 : Nat) ∧ (64 : Nat) ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      (1 : Nat) ≤ 16 ∧ (1 : Nat) ≤ (64 : Nat) := by decide
  have hp1_le : poolAllocPhys 64 ≤ remPhys := nat_sub_4_le1 hphys
  have hs1_le : poolAllocSlots6400 64 ≤ remSlots := nat_sub_4_le1 hslots
  sym_call (liftRunSymOk cliRunSub1018Atom 0x1018
    (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 64 remPhys remSlots))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  sym_open_inv as ⟨hsig1_ne, _, _, hsig1_bnd⟩
  have hname : ∀ {x : BitVec 64}, x ≠ 0#64 → ∃ b : BitVec 64, x = b := fun _ => ⟨_, rfl⟩
  obtain ⟨spkSigCopy1, hsig1_eq⟩ := hname hsig1_ne
  rw [hsig1_eq] at hsig1_ne hsig1_bnd ⊢
  sym_branch hoom1
  · exfalso; exact hsig1_ne (by simpa using hoom1)
  sym_steps to 0x20
  have hmc_sig : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full spkSig) :=
    AbiCallOk.mono_ctx (hrm_to_memcpy hctx) (memcpy_uninit_sym_ok .full spkSig hpl.hrm.sym_memcpy)
  have hsig_len_bv : (64#64 : BitVec 64) = BitVec.ofNat 64 spkSig.length := by rw [hsig_len]
  have hsig_bnd' : spkSigPtr.toNat + spkSig.length ≤ 2 ^ 64 := by rw [hsig_len]; exact hsig_bnd
  have hsig1_bnd64 : spkSigCopy1.toNat + 64 ≤ 2 ^ 64 := by omega
  have hsig1_bnd' : spkSigCopy1.toNat + spkSig.length ≤ 2 ^ 64 := by rw [hsig_len]; exact hsig1_bnd64
  have hsig_uninit_eq : ptsToUninit spkSigCopy1 64 = ptsToUninit spkSigCopy1 spkSig.length := by
    rw [hsig_len]
  rw [hsig_uninit_eq]
  sym_call (liftRunSymOk cliRunSub1018Atom 0x1018 hmc_sig)
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  -- Pack `RustBoxSliceOwn` at `spF + 0x1b8`
  have hpack_box : (ptsToU64 (spF + 0x1b8#64) .full spkSigPtr ∗
      ptsToU64 (spF + 0x1c0#64) .full 64#64 ∗
      ptsTo spkSigPtr .full spkSig ∗ MallocngBlock γ spkSigPtr 64) ⊢
      RustBoxSliceOwn (MallocngBlock γ) (spF + 0x1b8#64) .full spkSig := by
    unfold RustBoxSliceOwn
    refine Entails.trans ?_ (sepExists_intro _ spkSigPtr)
    rw [hsig_len]
    refine pure_sepConj_intro_left ⟨by bv_omega, by decide, hsig_ne, hsig_bnd⟩ ?_
    simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    sep_cancel
  sep_rw [hpack_box]
  -- 2. Open `spkPub` (`spF + 0x23b0`) and `spkPriv` (`spF + 0x1750`) headers and move into `spF + 0x2a0`
  sep_rw [rustVecU8Own_open_slice (MallocngBlock γ) (spF + 0x23b0#64) .full spkPub]
  sym_open_inv as ⟨pkCap, pkPtr, _, hpk_le, hpk_63, hpk_ne, hpk_bnd⟩
  rw [hpub_len] at hpk_le ⊢
  sep_rw [rustVecU8Own_open_slice (MallocngBlock γ) (spF + 0x1750#64) .full spkPriv]
  sym_open_inv as ⟨skCap, skPtr, _, hsk_le, hsk_63, hsk_ne, hsk_bnd⟩
  rw [hpriv_len] at hsk_le ⊢
  have h23b0_128 : (ptsToU64 (spF + 0x23b0#64) .full (BitVec.ofNat 64 pkCap) ∗
      ptsToU64 (spF + 0x23b8#64) .full pkPtr) ⊢
      ptsToU128 (spF + 0x23b0#64) .full (pkPtr ++ BitVec.ofNat 64 pkCap) := by
    rw [ptsToU128_append64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have h1750_128 : (ptsToU64 (spF + 0x1750#64) .full (BitVec.ofNat 64 skCap) ∗
      ptsToU64 (spF + 0x1758#64) .full skPtr) ⊢
      ptsToU128 (spF + 0x1750#64) .full (skPtr ++ BitVec.ofNat 64 skCap) := by
    rw [ptsToU128_append64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have h4d0_sp : ptsToUninit (spF + 0x4d0#64) 64 ⊢
      (ptsToUninit (spF + 0x4d0#64) 8 ∗ ptsToUninit (spF + 0x4d8#64) 8 ∗
       ptsToUninit (spF + 0x4e0#64) 8 ∗ ptsToUninit (spF + 0x4e8#64) 16 ∗
       ptsToUninit (spF + 0x4f8#64) 8 ∗ ptsToUninit (spF + 0x500#64) 16) := by
    rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 8) (n := 56) (by decide),
        ptsToUninit_add (addr := spF + 0x4d0#64 + 8#64) (m := 8) (n := 48) (by decide),
        ptsToUninit_add (addr := spF + 0x4d0#64 + 8#64 + 8#64) (m := 8) (n := 40) (by decide),
        ptsToUninit_add (addr := spF + 0x4d0#64 + 8#64 + 8#64 + 8#64) (m := 16) (n := 24) (by decide),
        ptsToUninit_add (addr := spF + 0x4d0#64 + 8#64 + 8#64 + 8#64 + 16#64) (m := 8) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have h2a0_sp : ptsToUninit (spF + 0x2a0#64) 88 ⊢
      (ptsToUninit (spF + 0x2a0#64) 32 ∗ ptsToUninit (spF + 0x2c0#64) 16 ∗
       ptsToUninit (spF + 0x2d0#64) 8 ∗ ptsToUninit (spF + 0x2d8#64) 8 ∗
       ptsToUninit (spF + 0x2e0#64) 8 ∗ ptsToUninit (spF + 0x2e8#64) 8 ∗
       ptsToUninit (spF + 0x2f0#64) 4 ∗ ptsToUninit (spF + 0x2f4#64) 4) := by
    rw [ptsToUninit_add (addr := spF + 0x2a0#64) (m := 32) (n := 56) (by decide),
        ptsToUninit_add (addr := spF + 0x2a0#64 + 32#64) (m := 16) (n := 40) (by decide),
        ptsToUninit_add (addr := spF + 0x2a0#64 + 32#64 + 16#64) (m := 8) (n := 32) (by decide),
        ptsToUninit_add (addr := spF + 0x2a0#64 + 32#64 + 16#64 + 8#64) (m := 8) (n := 24) (by decide),
        ptsToUninit_add (addr := spF + 0x2a0#64 + 32#64 + 16#64 + 8#64 + 8#64) (m := 8) (n := 16) (by decide),
        ptsToUninit_add (addr := spF + 0x2a0#64 + 32#64 + 16#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 8) (by decide),
        ptsToUninit_add (addr := spF + 0x2a0#64 + 32#64 + 16#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 4) (n := 4) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [h23b0_128]; sep_rw [h1750_128]; sep_rw [h4d0_sp]; sep_rw [h2a0_sp]
  sym_steps to 0x58
  -- Re-group `[sp+0x4e0..0x500)` from `8 + 16 + 8` into `16 + 16` for `ldr q1, [sp, #0x4e0]` & `ldr q2, [sp, #0x4f0]`
  have h4e0_regroup : (ptsToU64 (spF + 0x4e0#64) .full 33#64 ∗
      ptsToU128 (spF + 0x4e8#64) .full (skPtr ++ BitVec.ofNat 64 skCap) ∗
      ptsToU64 (spF + 0x4f8#64) .full 32#64) ⊢
      (ptsToU128 (spF + 0x4e0#64) .full (BitVec.ofNat 64 skCap ++ 33#64) ∗
       ptsToU128 (spF + 0x4f0#64) .full (32#64 ++ skPtr)) := by
    rw [ptsToU128_append64 (spF + 0x4e8#64), ptsToU128_append64 (spF + 0x4e0#64),
        ptsToU128_append64 (spF + 0x4f0#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  sep_rw [h4e0_regroup]
  sym_steps to 0x80
  -- Forget temporary staging `[sp+0x4e0..0x500)` -> `ptsToUninit (spF + 0x4e0) 8 ∗ ptsToUninit (spF + 0x4e8) 24`
  refine reaches_forget_ptsTo (spF + 0x4e0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (spF + 0x4f0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  have h4e0_sp : ptsToUninit (spF + 0x4e0#64) 16 ⊢
      (ptsToUninit (spF + 0x4e0#64) 8 ∗ ptsToUninit (spF + 0x4e8#64) 8) := by
    rw [ptsToUninit_add (addr := spF + 0x4e0#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [h4e0_sp]
  refine reaches_merge_uninit (spF + 0x4e8#64) 8 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4e8#64) 24 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x88
  -- 3. `do_reserve_fresh_u8(sp + 0x4d0, 0, 1, 1, 1)` -> `"1"` String
  let rp1 := remPhys - poolAllocPhys 64
  let rs1 := remSlots - poolAllocSlots6400 64
  have hp2_le : poolAllocPhys (Nat.max 8 (0 + 1)) ≤ rp1 := nat_sub_4_le2 hphys
  have hs2_le : poolAllocSlots6400 (Nat.max 8 (0 + 1)) ≤ rs1 := nat_sub_4_le2 hslots
  have h4d0_16 : (spF + 0x4d0#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
  sym_call (liftRunAtomOk cliRunSub1018Atom 0x1018
    (deps.pool.do_reserve_fresh_u8_ok (spF + 0x4d0#64) 1#64 gid0 ma0 m0 paFloor saFloor
      0 1 rp1 rs1))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  sym_open_inv as ⟨oneBuf, hone_ne, _, _, hone_bnd⟩
  simp only [show Nat.max 8 1 = 8 from rfl] at hone_bnd ⊢
  -- Prepare `oneBuf` (1 + 7), step `ldr x8, [sp,#0x4d8]` + `strb w9, [x8]` BEFORE merging `spF + 0x4d0` to `ptsToU128`!
  have hone_sp : ptsToUninit oneBuf 8 ⊢ (ptsToUninit oneBuf 1 ∗ ptsToUninit (oneBuf + 1#64) 7) := by
    rw [ptsToUninit_add (addr := oneBuf) (m := 1) (n := 7) (by decide)]; exact Entails.rfl
  have h4d0_128 : (ptsToU64 (spF + 0x4d0#64) .full 8#64 ∗ ptsToU64 (spF + 0x4d8#64) .full oneBuf) ⊢
      ptsToU128 (spF + 0x4d0#64) .full (oneBuf ++ 8#64) := by
    rw [ptsToU128_append64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [hone_sp]
  refine reaches_forget_ptsTo (spF + 0x1750#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_u64 (spF + 0x1760#64) 32#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x23b0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_u64 (spF + 0x23c0#64) 33#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x23b0#64) 16 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0xa0
  sep_rw [h4d0_128]
  sym_steps to 0xac
  -- Pack `"1"` = `decimalBytes 1` into `RustVecU8Own` at `spF + 0x1750`, and forget `spF + 0x4d0..0x4e8`
  have h1750_pack : (ptsToU128 (spF + 0x1750#64) .full (oneBuf ++ 8#64) ∗
      ptsToU64 (spF + 0x1760#64) .full 1#64 ∗
      ptsToU8 oneBuf .full 0x31#8 ∗ ptsToUninit (oneBuf + 1#64) 7 ∗
      MallocngBlock γ oneBuf 8) ⊢
      RustVecU8Own (MallocngBlock γ) (spF + 0x1750#64) .full (decimalBytes 1) := by
    rw [ptsToU128_append64]
    have hdec1 : decimalBytes 1 = [0x31#8] := by unfold decimalBytes; decide
    rw [hdec1]
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ 8)
    refine Entails.trans ?_ (sepExists_intro _ oneBuf)
    refine pure_sepConj_intro_left ⟨by bv_omega, by decide, by decide, hone_ne, hone_bnd⟩ ?_
    simp only [List.length_singleton, show (8 : Nat) ≠ 0 by decide, ↓reduceIte,
      show 8 - 1 = 7 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
    dsimp only [ptsToU8]
    sep_cancel
  sep_rw [h1750_pack]
  refine reaches_forget_ptsTo (spF + 0x4d0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_u64 (spF + 0x4e0#64) 0#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 16 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- 4. Split `spF + 0x2a0` (`88` B `spkRec`), borrow `.own Qp.half` across `cliSpkEncodeToVecAtom`!
  have h2a0_unpack : (ptsTo (spF + 0x2a0#64) .full
        (Arm64.leBytes128 (pkPtr ++ BitVec.ofNat 64 pkCap) ++
         Arm64.leBytes128 (BitVec.ofNat 64 skCap ++ 33#64)) ∗
      ptsToU128 (spF + 0x2c0#64) .full (32#64 ++ skPtr)) ⊢
      (ptsToU64 (spF + 0x2a0#64) .full (BitVec.ofNat 64 pkCap) ∗
       ptsToU64 (spF + 0x2a8#64) .full pkPtr ∗
       ptsToU64 (spF + 0x2b0#64) .full 33#64 ∗
       ptsToU64 (spF + 0x2b8#64) .full (BitVec.ofNat 64 skCap) ∗
       ptsToU64 (spF + 0x2c0#64) .full skPtr ∗
       ptsToU64 (spF + 0x2c8#64) .full 32#64) := by
    rw [ptsTo_append (by simp [Arm64.leBytes128])]
    simp only [Carbon.length_leBytes128, sepConj_assoc]
    change (ptsToU128 (spF + 0x2a0#64) .full (pkPtr ++ BitVec.ofNat 64 pkCap) ∗
      ptsToU128 ((spF + 0x2a0#64) + 16#64) .full (BitVec.ofNat 64 skCap ++ 33#64) ∗
      ptsToU128 (spF + 0x2c0#64) .full (32#64 ++ skPtr)) ⊢ _
    rw [ptsToU128_append64 (spF + 0x2a0#64),
        ptsToU128_append64 ((spF + 0x2a0#64) + 16#64),
        ptsToU128_append64 (spF + 0x2c0#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  sep_rw [h2a0_unpack]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (Reaches.materialize_uninit (spF + 0x2f4#64) 4 fun pad4 hpad4 => ?_)
  have hpk_borrow : (ptsToU64 (spF + 0x2a0#64) .full (BitVec.ofNat 64 pkCap) ∗
      ptsToU64 (spF + 0x2a8#64) .full pkPtr ∗
      ptsToU64 (spF + 0x2b0#64) .full 33#64 ∗
      ptsTo pkPtr .full spkPub ∗
      VecU8Tail (MallocngBlock γ) pkCap pkPtr .full spkPub) ⊢
      (RustVecU8Own (MallocngBlock γ) (spF + 0x2a0#64) (.own Qp.half) spkPub ∗
       VecHalfWitness (MallocngBlock γ) (spF + 0x2a0#64) pkCap pkPtr spkPub) := by
    have h := rustVecU8_borrow_half (MallocngBlock γ) (hdrPtr := spF + 0x2a0#64) (bufPtr := pkPtr)
      (cap := pkCap) (bs := spkPub) (by bv_omega) (by rw [hpub_len]; exact hpk_le) hpk_63 hpk_ne hpk_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd, hpub_len] at h; exact h
  have hsk_borrow : (ptsToU64 (spF + 0x2b8#64) .full (BitVec.ofNat 64 skCap) ∗
      ptsToU64 (spF + 0x2c0#64) .full skPtr ∗
      ptsToU64 (spF + 0x2c8#64) .full 32#64 ∗
      ptsTo skPtr .full spkPriv ∗
      VecU8Tail (MallocngBlock γ) skCap skPtr .full spkPriv) ⊢
      (RustVecU8Own (MallocngBlock γ) (spF + 0x2b8#64) (.own Qp.half) spkPriv ∗
       VecHalfWitness (MallocngBlock γ) (spF + 0x2b8#64) skCap skPtr spkPriv) := by
    have h := rustVecU8_borrow_half (MallocngBlock γ) (hdrPtr := spF + 0x2b8#64) (bufPtr := skPtr)
      (cap := skCap) (bs := spkPriv) (by bv_omega) (by rw [hpriv_len]; exact hsk_le) hsk_63 hsk_ne hsk_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd, hpriv_len] at h; exact h
  have hsig_tail : MallocngBlock γ spkSigCopy1 64 ⊢
      VecU8Tail (MallocngBlock γ) 64 spkSigCopy1 .full spkSig := by
    unfold VecU8Tail; rw [hsig_len]
    simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
    sep_cancel
  have hsig_borrow : (ptsToU64 (spF + 0x2d0#64) .full 64#64 ∗
      ptsToU64 (spF + 0x2d8#64) .full spkSigCopy1 ∗
      ptsToU64 (spF + 0x2e0#64) .full 64#64 ∗
      ptsTo spkSigCopy1 .full spkSig ∗
      MallocngBlock γ spkSigCopy1 64) ⊢
      (RustVecU8Own (MallocngBlock γ) (spF + 0x2d0#64) (.own Qp.half) spkSig ∗
       VecHalfWitness (MallocngBlock γ) (spF + 0x2d0#64) 64 spkSigCopy1 spkSig) := by
    have h := rustVecU8_borrow_half (MallocngBlock γ) (hdrPtr := spF + 0x2d0#64) (bufPtr := spkSigCopy1)
      (cap := 64) (bs := spkSig) (by bv_omega) (by rw [hsig_len]) (by decide) hsig1_ne hsig1_bnd64
    simp only [BitVec.add_assoc, BitVec.reduceAdd, hsig_len] at h
    refine Entails.trans ?_ h; sep_rw [hsig_tail]; sep_cancel
  have hts_sp : ptsToU64 (spF + 0x2e8#64) .full 0#64 ⊢
      (ptsToU64 (spF + 0x2e8#64) (.own Qp.half) 0#64 ∗ ptsToU64 (spF + 0x2e8#64) (.own Qp.half) 0#64) :=
    Entails.of_eq (ptsTo_half_split _ _)
  have hid_sp : ptsToU32 (spF + 0x2f0#64) .full 1#32 ⊢
      (ptsToU32 (spF + 0x2f0#64) (.own Qp.half) 1#32 ∗ ptsToU32 (spF + 0x2f0#64) (.own Qp.half) 1#32) :=
    Entails.of_eq (ptsTo_half_split _ _)
  have hpad_sp : ptsTo (spF + 0x2f4#64) .full pad4 ⊢
      (ptsTo (spF + 0x2f4#64) (.own Qp.half) pad4 ∗ ptsTo (spF + 0x2f4#64) (.own Qp.half) pad4) :=
    Entails.of_eq (ptsTo_half_split _ _)
  sep_rw [hpk_borrow]; sep_rw [hsk_borrow]; sep_rw [hsig_borrow]
  sep_rw [hts_sp]; sep_rw [hid_sp]; sep_rw [hpad_sp]
  have hpack_rec_half : (RustVecU8Own (MallocngBlock γ) (spF + 0x2a0#64) (.own Qp.half) spkPub ∗
      RustVecU8Own (MallocngBlock γ) (spF + 0x2b8#64) (.own Qp.half) spkPriv ∗
      RustVecU8Own (MallocngBlock γ) (spF + 0x2d0#64) (.own Qp.half) spkSig ∗
      ptsToU64 (spF + 0x2e8#64) (.own Qp.half) 0#64 ∗
      ptsToU32 (spF + 0x2f0#64) (.own Qp.half) 1#32 ∗
      ptsTo (spF + 0x2f4#64) (.own Qp.half) pad4) ⊢
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) (.own Qp.half) spkRec := by
    unfold SignedPreKeyRecordStructureOwn
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    refine pure_sepConj_intro_left ⟨by bv_omega, hpad4⟩ ?_
    simp only [spkRec, BitVec.add_assoc, BitVec.reduceAdd]
    sep_cancel
  sep_rw [hpack_rec_half]
  let rp2 := rp1 - poolAllocPhys 8
  let rs2 := rs1 - poolAllocSlots6400 8
  have hspk_phys_eq : spkEncodeToVecPoolPhys spkRec = poolAllocPhys 137 + 1024 := by
    unfold spkEncodeToVecPoolPhys; rw [henc_len]
  have hspk_slots_eq : spkEncodeToVecPoolSlots6400 spkRec = poolAllocSlots6400 137 + 1024 := by
    unfold spkEncodeToVecPoolSlots6400; rw [henc_len]
  have hp3_le : spkEncodeToVecPoolPhys spkRec ≤ rp2 := by
    rw [hspk_phys_eq]; exact nat_sub_4_le3 hphys
  have hs3_le : spkEncodeToVecPoolSlots6400 spkRec ≤ rs2 := by
    rw [hspk_slots_eq]; exact nat_sub_4_le3 hslots
  have henc_le30 : (SignedPreKeyRecordStructure.encode spkRec).length ≤ 2 ^ 30 := by
    rw [henc_len]; decide
  have h4d0_24 : (spF + 0x4d0#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  sym_call (liftRunAtomOk cliRunSub1018Atom 0x1018
    (deps.cli.spk_encode_to_vec_ok (spF + 0x4d0#64) (spF + 0x2a0#64) (.own Qp.half) spkRec
      gid0 ma0 m0 paFloor saFloor rp2 rs2))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  -- Unborrow `spkRec` back to exact `.full` components (`pkPtr`, `sk`, `spkSigCopy1`, `0`, `1`, `pad4`)
  have hunf_rec_half : SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) (.own Qp.half) spkRec ⊢
      ∃ₛ pad4' : List (BitVec 8),
        ⌜pad4'.length = 4⌝ ∗
        RustVecU8Own (MallocngBlock γ) (spF + 0x2a0#64) (.own Qp.half) spkPub ∗
        RustVecU8Own (MallocngBlock γ) (spF + 0x2b8#64) (.own Qp.half) spkPriv ∗
        RustVecU8Own (MallocngBlock γ) (spF + 0x2d0#64) (.own Qp.half) spkSig ∗
        ptsToU64 (spF + 0x2e8#64) (.own Qp.half) 0#64 ∗
        ptsToU32 (spF + 0x2f0#64) (.own Qp.half) 1#32 ∗
        ptsTo (spF + 0x2f4#64) (.own Qp.half) pad4' := by
    unfold SignedPreKeyRecordStructureOwn
    refine sepExists_mono fun p4 => pure_sepConj_elim_left fun ⟨_, hp4⟩ => ?_
    refine pure_sepConj_intro_left hp4 ?_
    simp only [spkRec, BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  sep_rw [hunf_rec_half]
  sym_open_inv as ⟨pad4', hpad4'⟩
  refine reaches_vec_unborrow_full (MallocngBlock γ) (spF + 0x2a0#64) pkCap pkPtr spkPub
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_vec_unborrow_full (MallocngBlock γ) (spF + 0x2b8#64) skCap skPtr spkPriv
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_vec_unborrow_full (MallocngBlock γ) (spF + 0x2d0#64) 64 spkSigCopy1 spkSig
    (by sep_frame; exact Entails.rfl) ?_
  have hts_m : (ptsToU64 (spF + 0x2e8#64) (.own Qp.half) 0#64 ∗
      ptsToU64 (spF + 0x2e8#64) (.own Qp.half) 0#64) ⊢ ptsToU64 (spF + 0x2e8#64) .full 0#64 :=
    Entails.of_eq (ptsTo_half_split _ _).symm
  have hid_m : (ptsToU32 (spF + 0x2f0#64) (.own Qp.half) 1#32 ∗
      ptsToU32 (spF + 0x2f0#64) (.own Qp.half) 1#32) ⊢ ptsToU32 (spF + 0x2f0#64) .full 1#32 :=
    Entails.of_eq (ptsTo_half_split _ _).symm
  have hpad_m : (ptsTo (spF + 0x2f4#64) (.own Qp.half) pad4' ∗
      ptsTo (spF + 0x2f4#64) (.own Qp.half) pad4) ⊢ ptsTo (spF + 0x2f4#64) .full pad4 :=
    Entails.trans (ptsTo_half_merge_agree (by omega)) (pure_sepConj_elim_left fun _ => Entails.rfl)
  sep_rw [hts_m]; sep_rw [hid_m]; sep_rw [hpad_m]
  have hsk_close : (ptsToU64 (spF + 0x2b8#64) .full (BitVec.ofNat 64 skCap) ∗
      ptsToU64 (spF + 0x2c0#64) .full skPtr ∗
      ptsToU64 (spF + 0x2c8#64) .full (BitVec.ofNat 64 spkPriv.length) ∗
      ptsTo skPtr .full spkPriv ∗
      VecU8Tail (MallocngBlock γ) skCap skPtr .full spkPriv) ⊢
      RustVecU8Own (MallocngBlock γ) (spF + 0x2b8#64) .full spkPriv := by
    have h := rustVecU8Own_close_slice (MallocngBlock γ) (hdrPtr := spF + 0x2b8#64) (bufPtr := skPtr)
      (cap := skCap) (dq := .full) (bs := spkPriv) (by bv_omega) (by rw [hpriv_len]; exact hsk_le)
      hsk_63 hsk_ne hsk_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
  have hsig_untail : VecU8Tail (MallocngBlock γ) 64 spkSigCopy1 .full spkSig ⊢
      MallocngBlock γ spkSigCopy1 64 := by
    unfold VecU8Tail; rw [hsig_len]
    simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
    sep_cancel
  sep_rw [hsk_close]; sep_rw [hsig_untail]
  -- 5. `Dir::put::<String>(storesPtr + 80, "1", spkRec.encode)`
  sym_steps to 0xc0
  let rp3 := rp2 - spkEncodeToVecPoolPhys spkRec
  let rs3 := rs2 - spkEncodeToVecPoolSlots6400 spkRec
  have hp4_le : dirPutStringPoolPhys 0 ≤ rp3 := by
    dsimp only [rp3, rp2, rp1]; rw [hspk_phys_eq]; exact nat_sub_4_le4 hphys
  have hs4_le : dirPutStringPoolSlots6400 0 ≤ rs3 := by
    dsimp only [rs3, rs2, rs1]; rw [hspk_slots_eq]; exact nat_sub_4_le4 hslots
  sym_call (liftRunAtomOk cliRunSub1018Atom 0x1018
    (deps.pool.dir_put_string_ok (storesPtr + 80#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id)
      (spF + 0x1750#64) (spF + 0x4d0#64) 15 [] (decimalBytes 1)
      (SignedPreKeyRecordStructure.encode spkRec) gid0 ma0 m0 paFloor saFloor rp3 rs3))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  refine reaches_exit_cliRunSub cliRunSub1018Atom 0x1018 0xc4 0x10dc (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x1750#64) 24 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 24 40 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine Entails.trans ?_ (sepExists_intro _ pkCap)
  refine Entails.trans ?_ (sepExists_intro _ pkPtr)
  refine Entails.trans ?_ (sepExists_intro _ spkSigCopy1)
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  have hup_s : dirUpsert [] (decimalBytes 1) (SignedPreKeyRecordStructure.encode spkRec) =
      [(decimalBytes 1, SignedPreKeyRecordStructure.encode spkRec)] := rfl
  have hrp_eq : rp3 - dirPutStringPoolPhys 0 = remPhys - stage3Phys := by
    dsimp only [rp3, rp2, rp1]; rw [hspk_phys_eq]; exact nat_sub_4_eq
  have hrs_eq : rs3 - dirPutStringPoolSlots6400 0 = remSlots - stage3Slots := by
    dsimp only [rs3, rs2, rs1]; rw [hspk_slots_eq]; exact nat_sub_4_eq
  rw [hup_s, hrp_eq, hrs_eq, hpub_len, hsig_len]
  refine pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     hpk_le, hpk_63, hpk_ne, hpk_bnd, hsig1_ne, hsig1_bnd64, hpad4, hsimd⟩ ?_
  sep_cancel

/-! ## 8. Stage 4a (`+0x10dc → +0x140c`): `PublicKey::deserialize`, 7-Chunk Copy, `serialize`, & `spkSigCopy2` -/

private theorem trunc8_zext64 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by revert b; decide

private theorem trunc16_zext64 (h : BitVec 16) :
    BitVec.truncate 16 (BitVec.zeroExtend 64 h) = h := by bv_omega

private theorem drop_eq_take_append_drop (k n : Nat) (l : List (BitVec 8)) :
    l.drop k = (l.drop k).take n ++ l.drop (k + n) := by
  rw [← List.drop_drop, List.take_append_drop]

private theorem drop_eq_getD_cons {l : List (BitVec 8)} {k : Nat} (hk : k < l.length) :
    l.drop k = [l.getD k 0#8] ++ l.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl

private theorem bs_eq_7chunks {bs : List (BitVec 8)} (hbs : bs.length = 32) :
    bs =
      Arm64.leBytes64 (Arm64.word64OfBytesLE bs 0) ++
      [bs.getD 8 0#8] ++
      Arm64.leBytes32 (Arm64.word32OfBytesLE bs 9) ++
      Arm64.leBytes16 (Arm64.word16OfBytesLE bs 13) ++
      Arm64.leBytes64 (Arm64.word64OfBytesLE bs 15) ++
      Arm64.leBytes64 (Arm64.word64OfBytesLE bs 23) ++
      [bs.getD 31 0#8] := by
  rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega),
      Carbon.Pure.leBytes32_word32OfBytesLE (by omega),
      Carbon.Pure.leBytes16_word16OfBytesLE (by omega),
      Carbon.Pure.leBytes64_word64OfBytesLE (by omega),
      Carbon.Pure.leBytes64_word64OfBytesLE (by omega)]
  have h0 : bs = bs.take 8 ++ bs.drop 8 := (List.take_append_drop 8 bs).symm
  have h1 : bs.drop 8 = [bs.getD 8 0#8] ++ bs.drop 9 := drop_eq_getD_cons (by omega)
  have h2 : bs.drop 9 = (bs.drop 9).take 4 ++ bs.drop 13 := drop_eq_take_append_drop 9 4 bs
  have h3 : bs.drop 13 = (bs.drop 13).take 2 ++ bs.drop 15 := drop_eq_take_append_drop 13 2 bs
  have h4 : bs.drop 15 = (bs.drop 15).take 8 ++ bs.drop 23 := drop_eq_take_append_drop 15 8 bs
  have h5 : bs.drop 23 = (bs.drop 23).take 8 ++ bs.drop 31 := drop_eq_take_append_drop 23 8 bs
  have h6 : bs.drop 31 = [bs.getD 31 0#8] := by
    rw [drop_eq_getD_cons (by omega), List.drop_of_length_le (by omega), List.append_nil]
  conv => lhs; rw [h0, h1, h2, h3, h4, h5, h6]
  simp only [List.drop_zero, List.append_assoc]

private theorem ptsTo_32_split_7chunks (addr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hbs : bs.length = 32) :
    ptsTo addr dq bs =
      (ptsToU64 addr dq (Arm64.word64OfBytesLE bs 0) ∗
       ptsToU8 (addr + 8#64) dq (bs.getD 8 0#8) ∗
       ptsToU32 (addr + 9#64) dq (Arm64.word32OfBytesLE bs 9) ∗
       ptsToU16 (addr + 13#64) dq (Arm64.word16OfBytesLE bs 13) ∗
       ptsToU64 (addr + 15#64) dq (Arm64.word64OfBytesLE bs 15) ∗
       ptsToU64 (addr + 23#64) dq (Arm64.word64OfBytesLE bs 23) ∗
       ptsToU8 (addr + 31#64) dq (bs.getD 31 0#8)) := by
  have heq := bs_eq_7chunks hbs
  conv => lhs; rw [heq]
  simp only [List.append_assoc]
  rw [ptsTo_append (by simp [Arm64.leBytes64, Arm64.leBytes32, Arm64.leBytes16]),
      ptsTo_append (by simp [Arm64.leBytes64, Arm64.leBytes32, Arm64.leBytes16]),
      ptsTo_append (by simp [Arm64.leBytes64, Arm64.leBytes32, Arm64.leBytes16]),
      ptsTo_append (by simp [Arm64.leBytes64, Arm64.leBytes16]),
      ptsTo_append (by simp [Arm64.leBytes64]),
      ptsTo_append (by simp [Arm64.leBytes64])]
  simp only [Arm64.leBytes64, Arm64.leBytes32, Arm64.leBytes16, List.length_cons, List.length_nil,
    BitVec.add_assoc]
  rfl

set_option maxHeartbeats 600000 in
private theorem run_prelude_10dc_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb : MachineRegs)
    (spF fp sretPtr storesPtr : BitVec 64)
    (tape : List (BitVec 8))
    (cap23 pkCap : Nat) (ptr23 pkPtr spkSigCopy1 x28Val : BitVec 64) (pad4 : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hphys : stage4aPhys ≤ remPhys) (hslots : stage4aSlots ≤ remSlots)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hstack : 16384 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64)
    (hx22 : rb.x22 = 1#64) (hx23 : rb.x23 = BitVec.ofNat 64 cap23)
    (hx24 : rb.x24 = spF + 0x4d0#64) (hx25 : rb.x25 = spkSigCopy1)
    (hx26 : rb.x26 = 64#64) (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = x28Val)
    (hpk_le : 33 ≤ pkCap) (hpk_63 : pkCap < 2 ^ 63) (hpk_ne : pkPtr ≠ 0#64)
    (hpk_bnd : pkPtr.toNat + pkCap ≤ 2 ^ 64)
    (hsig1_ne : spkSigCopy1 ≠ 0#64) (hsig1_bnd : spkSigCopy1.toNat + 64 ≤ 2 ^ 64)
    (hpad4 : pad4.length = 4)
    (hsimd : RunSimdSaved rb0 rb) :
    let idKp := keygenCurveKeyPair tape 0
    let spkKp := keygenCurveKeyPair tape 36
    let spkPub := spkKp.publicKey.serialize
    let spkPriv := spkKp.privateKey.bytes.toList
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    let spkRec : SignedPreKeyRecordStructure :=
      { id := 1#32, publicKey := spkPub, privateKey := spkPriv, signature := spkSig, timestamp := 0#64 }
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x10dc#64)
      (pl.atomAddr cliRunAtom.id + 0x140c#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x050#64) 8 ∗
        ptsToUninit (spF + 0x1a0#64) 8 ∗
        ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗
        ptsToU64 (spF + 0x2a0#64) .full (BitVec.ofNat 64 pkCap) ∗
        ptsToU64 (spF + 0x2a8#64) .full pkPtr ∗
        ptsToU64 (spF + 0x2b0#64) .full 33#64 ∗
        ptsTo pkPtr .full spkPub ∗
        VecU8Tail (MallocngBlock γ) pkCap pkPtr .full spkPub ∗
        RustVecU8Own (MallocngBlock γ) (spF + 0x2b8#64) .full spkPriv ∗
        ptsToU64 (spF + 0x2d0#64) .full 64#64 ∗
        ptsToU64 (spF + 0x2d8#64) .full spkSigCopy1 ∗
        ptsToU64 (spF + 0x2e0#64) .full 64#64 ∗
        ptsTo spkSigCopy1 .full spkSig ∗ MallocngBlock γ spkSigCopy1 64 ∗
        ptsToU64 (spF + 0x2e8#64) .full 0#64 ∗
        ptsToU32 (spF + 0x2f0#64) .full 1#32 ∗
        ptsTo (spF + 0x2f4#64) .full pad4 ∗
        ptsToUninit (spF + 0x320#64) 16 ∗
        ptsToUninit (spF + 0x380#64) 8 ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗
        ptsToUninit (spF + 0x1750#64) 32 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ (rb1 : MachineRegs) (pkBoxPtr2 spkSigCopy2 : BitVec 64),
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x8 = 1#64 ∧ rb1.x19 = storesPtr ∧
          rb1.x20 = sretPtr ∧ rb1.x21 = 0xffffffffffffffff#64 ∧
          rb1.x22 = spkSigCopy2 ∧ rb1.x23 = BitVec.ofNat 64 cap23 ∧ rb1.x24 = ptr23 ∧
          rb1.x25 = pkBoxPtr2 ∧ rb1.x26 = 64#64 ∧ rb1.x27 = 33#64 ∧ rb1.x28 = x28Val ∧
          pkBoxPtr2 ≠ 0#64 ∧ pkBoxPtr2.toNat + 33 ≤ 2 ^ 64 ∧
          spkSigCopy2 ≠ 0#64 ∧ spkSigCopy2.toNat + 64 ≤ 2 ^ 64 ∧
          RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x050#64) 8 ∗
        ptsToU64 (spF + 0x1a0#64) .full spkSigCopy1 ∗
        ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) .full spkRec ∗
        ptsToUninit (spF + 0x320#64) 16 ∗
        ptsToUninit (spF + 0x380#64) 8 ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗
        ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsTo pkBoxPtr2 .full spkPub ∗ MallocngBlock γ pkBoxPtr2 33 ∗
        ptsTo spkSigCopy2 .full spkSig ∗ MallocngBlock γ spkSigCopy2 64 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - stage4aPhys) (remSlots - stage4aSlots)) := by
  dsimp only; unfold ReachesAt
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub10dcAtom.id) (startOff := 0x10dc) hpl.hrm.no_veneers
  have v10 := hnv cliRunSub10dcAtom.id 0x10; have v94 := hnv cliRunSub10dcAtom.id 0x94
  have va8 := hnv cliRunSub10dcAtom.id 0xa8; have vb4 := hnv cliRunSub10dcAtom.id 0xb4
  have vcc := hnv cliRunSub10dcAtom.id 0xcc
  let idKp := keygenCurveKeyPair tape 0
  let spkKp := keygenCurveKeyPair tape 36
  let spkPub := spkKp.publicKey.serialize
  let spkPriv := spkKp.privateKey.bytes.toList
  let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
  let spkRec : SignedPreKeyRecordStructure :=
    { id := 1#32, publicKey := spkPub, privateKey := spkPriv, signature := spkSig, timestamp := 0#64 }
  have hpub_len : spkPub.length = 33 := by simp [spkPub, PublicKey.serialize]
  have hsig_len : spkSig.length = 64 := List.Vector.toList_length _
  have hpk_bytes_len : spkKp.publicKey.bytes.toList.length = 32 := List.Vector.toList_length _
  have hrb : rb = { rb with sp := spF, x29 := fp, x19 := storesPtr, x20 := sretPtr, x21 := 0xffffffffffffffff#64, x22 := 1#64, x23 := BitVec.ofNat 64 cap23, x24 := spF + 0x4d0#64, x25 := spkSigCopy1, x26 := 64#64, x27 := spF + 0x1750#64, x28 := x28Val } := by
    cases rb; dsimp only at hsp hfp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28
    rw [hsp, hfp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28]
  rw [hrb]
  refine reaches_enter_cliRunSub cliRunSub10dcAtom 0x10dc 0x00 cliRunSub10dcAtom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  -- 1. `PublicKey::deserialize(sp + 0x4d0, pkPtr, 33)`
  have h4d0_40_24 : ptsToUninit (spF + 0x4d0#64) 64 ⊢
      (ptsToUninit (spF + 0x4d0#64) 40 ∗ ptsToUninit (spF + 0x4f8#64) 24) := by
    rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 40) (n := 24) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [h4d0_40_24]
  sym_steps to 0x10
  have hpub_len_bv : (33#64 : BitVec 64) = BitVec.ofNat 64 spkPub.length := by rw [hpub_len]
  have hpub_len63 : spkPub.length < 2 ^ 63 := by rw [hpub_len]; decide
  have h4d0_40 : (spF + 0x4d0#64).toNat + 40 ≤ 2 ^ 64 := by bv_omega
  have hpk_bnd33 : pkPtr.toNat + spkPub.length ≤ 2 ^ 64 := by rw [hpub_len]; omega
  sym_call (liftRunSymOk cliRunSub10dcAtom 0x10dc
    (deps.crypto.public_key_deserialize_ok (spF + 0x4d0#64) pkPtr .full spkPub))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  rw [show PublicKey.deserialize spkPub = .ok spkKp.publicKey from
    publicKey_deserialize_serialize spkKp.publicKey]
  have hunf_des : CurvePubKeyResultOwn (spF + 0x4d0#64) .full (.ok spkKp.publicKey) ⊢
      ∃ₛ pad7 : List (BitVec 8),
        ⌜pad7.length = 7⌝ ∗
        ptsToU8 (spF + 0x4d0#64) .full 0#8 ∗
        ptsTo (spF + 0x4d1#64) .full spkKp.publicKey.bytes.toList ∗
        ptsTo (spF + 0x4f1#64) .full pad7 := by
    unfold CurvePubKeyResultOwn PublicKeyAt
    refine sepExists_mono fun p7 => pure_sepConj_elim_left fun ⟨_, hp7⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜((spF + 0x4d0#64) + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun _ => ?_)
    refine pure_sepConj_intro_left hp7 ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  sep_rw [hunf_des]
  sym_open_inv as ⟨pad7, hpad7⟩
  -- 2. Split 32 B `spkKp.publicKey.bytes` at `spF + 0x4d1` into 7 unaligned chunks (`8+1+4+2+8+8+1`)
  have h4d1_split : ptsTo (spF + 0x4d1#64) .full spkKp.publicKey.bytes.toList ⊢
      (ptsToU64 (spF + 0x4d1#64) .full (Arm64.word64OfBytesLE spkKp.publicKey.bytes.toList 0) ∗
       ptsToU8 (spF + 0x4d9#64) .full (spkKp.publicKey.bytes.toList.getD 8 0#8) ∗
       ptsToU32 (spF + 0x4da#64) .full (Arm64.word32OfBytesLE spkKp.publicKey.bytes.toList 9) ∗
       ptsToU16 (spF + 0x4de#64) .full (Arm64.word16OfBytesLE spkKp.publicKey.bytes.toList 13) ∗
       ptsToU64 (spF + 0x4e0#64) .full (Arm64.word64OfBytesLE spkKp.publicKey.bytes.toList 15) ∗
       ptsToU64 (spF + 0x4e8#64) .full (Arm64.word64OfBytesLE spkKp.publicKey.bytes.toList 23) ∗
       ptsToU8 (spF + 0x4f0#64) .full (spkKp.publicKey.bytes.toList.getD 31 0#8)) := by
    rw [ptsTo_32_split_7chunks (spF + 0x4d1#64) .full hpk_bytes_len]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [h4d1_split]
  sym_steps to 0x20
  sym_branch hne_err
  -- Branch taken (`0#8 ≠ 1#8`) -> `0x40` (`+0x111c`)
  have h1750_sp : ptsToUninit (spF + 0x1750#64) 32 ⊢
      (ptsToUninit (spF + 0x1750#64) 8 ∗ ptsToUninit (spF + 0x1758#64) 1 ∗
       ptsToUninit (spF + 0x1759#64) 4 ∗ ptsToUninit (spF + 0x175d#64) 2 ∗
       ptsToUninit (spF + 0x175f#64) 8 ∗ ptsToUninit (spF + 0x1767#64) 8 ∗
       ptsToUninit (spF + 0x176f#64) 1) := by
    rw [ptsToUninit_add (addr := spF + 0x1750#64) (m := 8) (n := 24) (by decide),
        ptsToUninit_add (addr := spF + 0x1750#64 + 8#64) (m := 1) (n := 23) (by decide),
        ptsToUninit_add (addr := spF + 0x1750#64 + 8#64 + 1#64) (m := 4) (n := 19) (by decide),
        ptsToUninit_add (addr := spF + 0x1750#64 + 8#64 + 1#64 + 4#64) (m := 2) (n := 17) (by decide),
        ptsToUninit_add (addr := spF + 0x1750#64 + 8#64 + 1#64 + 4#64 + 2#64) (m := 8) (n := 9) (by decide),
        ptsToUninit_add (addr := spF + 0x1750#64 + 8#64 + 1#64 + 4#64 + 2#64 + 8#64) (m := 8) (n := 1) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have h380_sp : ptsToUninit (spF + 0x380#64) 8 ⊢
      (ptsToUninit (spF + 0x380#64) 4 ∗ ptsToUninit (spF + 0x384#64) 2 ∗ ptsToUninit (spF + 0x386#64) 2) := by
    rw [ptsToUninit_add (addr := spF + 0x380#64) (m := 4) (n := 4) (by decide),
        ptsToUninit_add (addr := spF + 0x380#64 + 4#64) (m := 2) (n := 2) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have h320_sp : ptsToUninit (spF + 0x320#64) 16 ⊢
      (ptsToUninit (spF + 0x320#64) 8 ∗ ptsToUninit (spF + 0x328#64) 1 ∗ ptsToUninit (spF + 0x329#64) 7) := by
    rw [ptsToUninit_add (addr := spF + 0x320#64) (m := 8) (n := 8) (by decide),
        ptsToUninit_add (addr := spF + 0x320#64 + 8#64) (m := 1) (n := 7) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [h1750_sp]; sep_rw [h380_sp]; sep_rw [h320_sp]
  sym_steps to 0x94
  rw [trunc8_zext64, trunc8_zext64, trunc16_zext64]
  -- Reassemble `PublicKeyAt (spF + 0x1750#64)` and forget all dead spills (`0x50`, `0x320`, `0x380`, `0x4d0`)
  have h1750_join : (ptsToU64 (spF + 0x1750#64) .full (Arm64.word64OfBytesLE spkKp.publicKey.bytes.toList 0) ∗
      ptsToU8 (spF + 0x1758#64) .full (spkKp.publicKey.bytes.toList.getD 8 0#8) ∗
      ptsToU32 (spF + 0x1759#64) .full (Arm64.word32OfBytesLE spkKp.publicKey.bytes.toList 9) ∗
      ptsToU16 (spF + 0x175d#64) .full (Arm64.word16OfBytesLE spkKp.publicKey.bytes.toList 13) ∗
      ptsToU64 (spF + 0x175f#64) .full (Arm64.word64OfBytesLE spkKp.publicKey.bytes.toList 15) ∗
      ptsToU64 (spF + 0x1767#64) .full (Arm64.word64OfBytesLE spkKp.publicKey.bytes.toList 23) ∗
      ptsToU8 (spF + 0x176f#64) .full (spkKp.publicKey.bytes.toList.getD 31 0#8)) ⊢
      PublicKeyAt (spF + 0x1750#64) .full spkKp.publicKey := by
    unfold PublicKeyAt
    refine pure_sepConj_intro_left (by bv_omega) ?_
    rw [ptsTo_32_split_7chunks (spF + 0x1750#64) .full hpk_bytes_len]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have h4d1_join : (ptsToU64 (spF + 0x4d1#64) .full (Arm64.word64OfBytesLE spkKp.publicKey.bytes.toList 0) ∗
      ptsToU8 (spF + 0x4d9#64) .full (spkKp.publicKey.bytes.toList.getD 8 0#8) ∗
      ptsToU32 (spF + 0x4da#64) .full (Arm64.word32OfBytesLE spkKp.publicKey.bytes.toList 9) ∗
      ptsToU16 (spF + 0x4de#64) .full (Arm64.word16OfBytesLE spkKp.publicKey.bytes.toList 13) ∗
      ptsToU64 (spF + 0x4e0#64) .full (Arm64.word64OfBytesLE spkKp.publicKey.bytes.toList 15) ∗
      ptsToU64 (spF + 0x4e8#64) .full (Arm64.word64OfBytesLE spkKp.publicKey.bytes.toList 23) ∗
      ptsToU8 (spF + 0x4f0#64) .full (spkKp.publicKey.bytes.toList.getD 31 0#8)) ⊢
      ptsTo (spF + 0x4d1#64) .full spkKp.publicKey.bytes.toList := by
    rw [ptsTo_32_split_7chunks (spF + 0x4d1#64) .full hpk_bytes_len]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [h1750_join]; sep_rw [h4d1_join]
  refine reaches_forget_u64 (spF + 0x050#64) pkPtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x380#64) 4 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (spF + 0x384#64) 2 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit (spF + 0x380#64) 4 2 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x380#64) 6 2 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x320#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (spF + 0x328#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit (spF + 0x320#64) 8 1 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x320#64) 9 7 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (spF + 0x4d0#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (spF + 0x4d1#64) 32 (by sep_frame; exact Entails.rfl) hpk_bytes_len ?_
  refine reaches_forget_ptsTo (spF + 0x4f1#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 1 32 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 33 7 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 40 24 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- 3. `PublicKey::serialize(sp + 0x1750)` -> `pkBoxPtr2`, forget `spF + 0x1750`
  have hp1_le : poolAllocPhys 33 ≤ remPhys := by unfold stage4aPhys at hphys; omega
  have hs1_le : poolAllocSlots6400 33 ≤ remSlots := by unfold stage4aSlots at hslots; omega
  sym_call (liftRunSymOk cliRunSub10dcAtom 0x10dc
    (deps.proto.public_key_serialize_ok (spF + 0x1750#64) .full spkKp.publicKey
      gid0 ma0 m0 paFloor saFloor remPhys remSlots))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  dsimp only [BoxSliceRegsOwn]
  sym_open_inv as ⟨hpk2_63, hpk2_ne, hpk2_bnd, hpk2_len⟩
  have hpub_len' : spkKp.publicKey.serialize.length = 33 := hpub_len
  simp only [hpub_len', show (33 : Nat) ≠ 0 by decide, ↓reduceIte] at hpk2_63 hpk2_bnd hpk2_len ⊢
  have hname : ∀ {x : BitVec 64}, x ≠ 0#64 → ∃ b : BitVec 64, x = b := fun _ => ⟨_, rfl⟩
  obtain ⟨pkBoxPtr2, hpk2_eq⟩ := hname hpk2_ne
  rw [hpk2_eq] at hpk2_ne hpk2_bnd ⊢
  have hunf_1750 : PublicKeyAt (spF + 0x1750#64) .full spkKp.publicKey ⊢
      ptsTo (spF + 0x1750#64) .full spkKp.publicKey.bytes.toList := by
    unfold PublicKeyAt; exact pure_sepConj_elim_left fun _ => Entails.rfl
  sep_rw [hunf_1750]
  refine reaches_forget_ptsTo (spF + 0x1750#64) 32 (by sep_frame; exact Entails.rfl) hpk_bytes_len ?_
  -- 4. `shim`, `alloc(64)` -> `spkSigCopy2`, reload `x24 = ptr23` from `[sp + 0x1b0]`, `memcpy(spkSigCopy2, spkSigCopy1, 64)`
  sym_steps to 0xa8
  rw [hpk2_len]
  sym_call (liftRunSymOk cliRunSub10dcAtom 0x10dc
    (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.hrm.runtime hrt))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  sym_steps to 0xb4
  let rp1 := remPhys - poolAllocPhys 33
  let rs1 := remSlots - poolAllocSlots6400 33
  have h64_le : 1 ≤ (64 : Nat) ∧ (64 : Nat) ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      (1 : Nat) ≤ 16 ∧ (1 : Nat) ≤ (64 : Nat) := by decide
  have hp2_le : poolAllocPhys 64 ≤ rp1 := by dsimp only [rp1]; unfold stage4aPhys at hphys; omega
  have hs2_le : poolAllocSlots6400 64 ≤ rs1 := by dsimp only [rs1]; unfold stage4aSlots at hslots; omega
  sym_call (liftRunSymOk cliRunSub10dcAtom 0x10dc
    (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 64 rp1 rs1))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  sym_open_inv as ⟨hsig2_ne, _, _, hsig2_bnd⟩
  obtain ⟨spkSigCopy2, hsig2_eq⟩ := hname hsig2_ne
  rw [hsig2_eq] at hsig2_ne hsig2_bnd ⊢
  sym_steps to 0xbc
  sym_branch hoom2
  · exfalso; exact hsig2_ne (by simpa using hoom2)
  sym_steps to 0xcc
  have hmc_sig : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full spkSig) :=
    AbiCallOk.mono_ctx (hrm_to_memcpy hctx) (memcpy_uninit_sym_ok .full spkSig hpl.hrm.sym_memcpy)
  have hsig_len_bv : (64#64 : BitVec 64) = BitVec.ofNat 64 spkSig.length := by rw [hsig_len]
  have hsig1_bnd' : spkSigCopy1.toNat + spkSig.length ≤ 2 ^ 64 := by rw [hsig_len]; exact hsig1_bnd
  have hsig2_bnd64 : spkSigCopy2.toNat + 64 ≤ 2 ^ 64 := by omega
  have hsig2_bnd' : spkSigCopy2.toNat + spkSig.length ≤ 2 ^ 64 := by rw [hsig_len]; exact hsig2_bnd64
  have hsig2_uninit : ptsToUninit spkSigCopy2 64 = ptsToUninit spkSigCopy2 spkSig.length := by
    rw [hsig_len]
  rw [hsig2_uninit]
  sym_call (liftRunSymOk cliRunSub10dcAtom 0x10dc hmc_sig)
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  -- Pack `SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) .full spkRec`
  have hpack_rec : (ptsToU64 (spF + 0x2a0#64) .full (BitVec.ofNat 64 pkCap) ∗
      ptsToU64 (spF + 0x2a8#64) .full pkPtr ∗
      ptsToU64 (spF + 0x2b0#64) .full 33#64 ∗
      ptsTo pkPtr .full spkPub ∗
      VecU8Tail (MallocngBlock γ) pkCap pkPtr .full spkPub ∗
      RustVecU8Own (MallocngBlock γ) (spF + 0x2b8#64) .full spkPriv ∗
      ptsToU64 (spF + 0x2d0#64) .full 64#64 ∗
      ptsToU64 (spF + 0x2d8#64) .full spkSigCopy1 ∗
      ptsToU64 (spF + 0x2e0#64) .full 64#64 ∗
      ptsTo spkSigCopy1 .full spkSig ∗ MallocngBlock γ spkSigCopy1 64 ∗
      ptsToU64 (spF + 0x2e8#64) .full 0#64 ∗
      ptsToU32 (spF + 0x2f0#64) .full 1#32 ∗
      ptsTo (spF + 0x2f4#64) .full pad4) ⊢
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) .full spkRec := by
    have hpk_close := rustVecU8Own_close_slice (MallocngBlock γ) (hdrPtr := spF + 0x2a0#64)
      (bufPtr := pkPtr) (cap := pkCap) (dq := .full) (bs := spkPub)
      (by bv_omega) (by rw [hpub_len]; exact hpk_le) hpk_63 hpk_ne hpk_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd, hpub_len] at hpk_close
    have hsig_close := pack_rustVecU8_exact (γ := γ) (spF + 0x2d0#64) spkSigCopy1 spkSig
      (by bv_omega) (by rw [hsig_len]; decide) (by rw [hsig_len]; decide) hsig1_ne hsig1_bnd'
    simp only [BitVec.add_assoc, BitVec.reduceAdd, hsig_len] at hsig_close
    unfold SignedPreKeyRecordStructureOwn
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    refine pure_sepConj_intro_left ⟨by bv_omega, hpad4⟩ ?_
    simp only [spkRec, BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [hpk_close]; sep_rw [hsig_close]; sep_cancel
  sep_rw [hpack_rec]
  -- 5. `mov w8, #1; b +0x330` -> `+0x140c`
  sym_steps to 0xd4
  sym_step
  refine reaches_exit_cliRunSub_bv cliRunSub10dcAtom 0x10dc 0x330#64 0x140c#64 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine Entails.trans ?_ (sepExists_intro _ pkBoxPtr2)
  refine Entails.trans ?_ (sepExists_intro _ spkSigCopy2)
  have hrp_eq : rp1 - poolAllocPhys 64 = remPhys - stage4aPhys := by
    dsimp only [rp1]; unfold stage4aPhys; omega
  have hrs_eq : rs1 - poolAllocSlots6400 64 = remSlots - stage4aSlots := by
    dsimp only [rs1]; unfold stage4aSlots; omega
  rw [hrp_eq, hrs_eq]
  refine pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     hpk2_ne, hpk2_bnd, hsig2_ne, hsig2_bnd64, hsimd⟩ ?_
  sep_cancel

/-! ## 9. Stage 4b (`+0x140c → +0x14c8`): 3-Slice `concat`, `decimal`, `path`, & `public/signed-pre-keys/1` -/

set_option maxHeartbeats 600000 in
private theorem run_prelude_140c_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb : MachineRegs)
    (spF fp sretPtr storesPtr : BitVec 64)
    (tape : List (BitVec 8))
    (cap23 : Nat) (ptr23 pkBoxPtr2 spkSigCopy2 x28Val : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hphys : stage4bPhys ≤ remPhys) (hslots : stage4bSlots ≤ remSlots)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hstack : 16384 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx8 : rb.x8 = 1#64) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64)
    (hx22 : rb.x22 = spkSigCopy2) (hx23 : rb.x23 = BitVec.ofNat 64 cap23)
    (hx24 : rb.x24 = ptr23) (hx25 : rb.x25 = pkBoxPtr2)
    (hx26 : rb.x26 = 64#64) (hx27 : rb.x27 = 33#64) (hx28 : rb.x28 = x28Val)
    (hpk2_ne : pkBoxPtr2 ≠ 0#64) (hpk2_bnd : pkBoxPtr2.toNat + 33 ≤ 2 ^ 64)
    (hsig2_ne : spkSigCopy2 ≠ 0#64) (hsig2_bnd : spkSigCopy2.toNat + 64 ≤ 2 ^ 64)
    (hsimd : RunSimdSaved rb0 rb) :
    let idKp := keygenCurveKeyPair tape 0
    let regId := keygenRegId tape
    let spkKp := keygenCurveKeyPair tape 36
    let spkPub := spkKp.publicKey.serialize
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x140c#64)
      (pl.atomAddr cliRunAtom.id + 0x14c8#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        DirOwn (MallocngBlock γ) (storesPtr + 280#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full
          [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize),
           (regIdFileBytes, le32 regId)] ∗
        ptsToUninit (spF + 0x320#64) 16 ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗
        ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsToUninit (spF + 0x23b0#64) 24 ∗
        ptsTo pkBoxPtr2 .full spkPub ∗ MallocngBlock γ pkBoxPtr2 33 ∗
        ptsTo spkSigCopy2 .full spkSig ∗ MallocngBlock γ spkSigCopy2 64 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧
          rb1.x20 = sretPtr ∧ rb1.x21 = 0xffffffffffffffff#64 ∧
          rb1.x23 = BitVec.ofNat 64 cap23 ∧ rb1.x24 = ptr23 ∧ rb1.x28 = x28Val ∧
          RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        DirOwn (MallocngBlock γ) (storesPtr + 280#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full
          [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize),
           (regIdFileBytes, le32 regId),
           (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1),
             le32 1#32 ++ spkPub ++ spkSig)] ∗
        ptsToUninit (spF + 0x320#64) 16 ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗
        ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsToUninit (spF + 0x23b0#64) 24 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - stage4bPhys) (remSlots - stage4bSlots)) := by
  dsimp only; unfold ReachesAt
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub140cAtom.id) (startOff := 0x140c) hpl.hrm.no_veneers
  have v34 := hnv cliRunSub140cAtom.id 0x34; have v48 := hnv cliRunSub140cAtom.id 0x48
  have v5c := hnv cliRunSub140cAtom.id 0x5c; have v68 := hnv cliRunSub140cAtom.id 0x68
  have v8c := hnv cliRunSub140cAtom.id 0x8c; have va4 := hnv cliRunSub140cAtom.id 0xa4
  have vb8 := hnv cliRunSub140cAtom.id 0xb8
  have hro46_ne : (shiftAtomPl pl cliRunAtom.id cliRunSub140cAtom.id 0x140c).atomAddr
      lanon_003f00a79e91920624d59726495b7b90_46Atom.id =
      pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub140cAtom.id
      lanon_003f00a79e91920624d59726495b7b90_46Atom.id 0x140c (by decide)
  have hro46 : ctx ⊢ ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id).toNat + 15 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) .discarded keygenSignedPreKeysSubdirBytes := by
    have h := extract_ro_pts_bnd (hrm_ro_46 hctx); rw [ro46_bytes_eq] at h; exact h
  have hctx_ro : ctx ⊢ ctx ∗
      (⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id).toNat + 15 ≤ 2 ^ 64⌝ ∗
       ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) .discarded keygenSignedPreKeysSubdirBytes) :=
    Entails.trans (Entails.of_eq (Carbon.pers_dup ctx)) (sepConj_mono_right _ hro46)
  sep_rw [hctx_ro]
  sym_open_inv as ⟨hro46_bnd⟩
  let idKp := keygenCurveKeyPair tape 0
  let regId := keygenRegId tape
  let spkKp := keygenCurveKeyPair tape 36
  let spkPub := spkKp.publicKey.serialize
  let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
  have hpub_len : spkPub.length = 33 := by simp [spkPub, PublicKey.serialize]
  have hsig_len : spkSig.length = 64 := List.Vector.toList_length _
  have hrb : rb = { rb with sp := spF, x29 := fp, x8 := 1#64, x19 := storesPtr, x20 := sretPtr, x21 := 0xffffffffffffffff#64, x22 := spkSigCopy2, x23 := BitVec.ofNat 64 cap23, x24 := ptr23, x25 := pkBoxPtr2, x26 := 64#64, x27 := 33#64, x28 := x28Val } := by
    cases rb; dsimp only at hsp hfp hx8 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28
    rw [hsp, hfp, hx8, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28]
  rw [hrb]
  refine reaches_enter_cliRunSub cliRunSub140cAtom 0x140c 0x00 cliRunSub140cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  -- 1. Build 3-slice array at `spF + 0x4d0` and call `cli_slice_concat3_deser_atom_ok`
  have h320_sp : ptsToUninit (spF + 0x320#64) 16 ⊢
      (ptsToUninit (spF + 0x320#64) 4 ∗ ptsToUninit (spF + 0x324#64) 12) := by
    rw [ptsToUninit_add (addr := spF + 0x320#64) (m := 4) (n := 12) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have h4d0_sp : ptsToUninit (spF + 0x4d0#64) 64 ⊢
      (ptsToUninit (spF + 0x4d0#64) 8 ∗ ptsToUninit (spF + 0x4d8#64) 8 ∗
       ptsToUninit (spF + 0x4e0#64) 8 ∗ ptsToUninit (spF + 0x4e8#64) 8 ∗
       ptsToUninit (spF + 0x4f0#64) 8 ∗ ptsToUninit (spF + 0x4f8#64) 8 ∗
       ptsToUninit (spF + 0x500#64) 16) := by
    rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 8) (n := 56) (by decide),
        ptsToUninit_add (addr := spF + 0x4d0#64 + 8#64) (m := 8) (n := 48) (by decide),
        ptsToUninit_add (addr := spF + 0x4d0#64 + 8#64 + 8#64) (m := 8) (n := 40) (by decide),
        ptsToUninit_add (addr := spF + 0x4d0#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 32) (by decide),
        ptsToUninit_add (addr := spF + 0x4d0#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 24) (by decide),
        ptsToUninit_add (addr := spF + 0x4d0#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [h320_sp]; sep_rw [h4d0_sp]
  sym_steps to 0x34
  have hle32_1 : ptsToU32 (spF + 0x320#64) .full 1#32 ⊢ ptsTo (spF + 0x320#64) .full (le32 1#32) :=
    Entails.rfl
  sep_rw [hle32_1]
  have hp1_le : poolAllocPhys 101 ≤ remPhys := nat_sub_4_le1 hphys
  have hs1_le : poolAllocSlots6400 101 ≤ remSlots := nat_sub_4_le1 hslots
  have h23b0_24 : (spF + 0x23b0#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have h4d0_48 : (spF + 0x4d0#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have h320_4 : (spF + 0x320#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  sym_call (liftRunAtomOk cliRunSub140cAtom 0x140c
    (cli_slice_concat3_deser_atom_ok deps (spF + 0x23b0#64) (spF + 0x4d0#64) (spF + 0x320#64)
      pkBoxPtr2 spkSigCopy2 .full .full .full .full (le32 1#32) spkPub spkSig
      gid0 ma0 m0 paFloor saFloor remPhys remSlots hpl hctx hrt))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  -- 2. Dealloc `spkSigCopy2` (64 B) and `pkBoxPtr2` (33 B)
  let rp1 := remPhys - poolAllocPhys 101
  let rs1 := remSlots - poolAllocSlots6400 101
  sym_steps to 0x48
  refine reaches_forget_ptsTo spkSigCopy2 64 (by sep_frame; exact Entails.rfl) hsig_len ?_
  sym_call (liftRunSymOk cliRunSub140cAtom 0x140c
    (deps.pool.rust_dealloc_ok spkSigCopy2 64 gid0 ma0 m0 paFloor saFloor rp1 rs1))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  sym_steps to 0x5c
  refine reaches_forget_ptsTo pkBoxPtr2 33 (by sep_frame; exact Entails.rfl) hpub_len ?_
  sym_call (liftRunSymOk cliRunSub140cAtom 0x140c
    (deps.pool.rust_dealloc_ok pkBoxPtr2 33 gid0 ma0 m0 paFloor saFloor rp1 rs1))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  -- Reclaim `spF + 0x320` (4 + 12 -> 16) and `spF + 0x4d0..0x500` (6*8 + 16 -> 24 + 40)
  refine reaches_forget_ptsTo (spF + 0x320#64) 4 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit (spF + 0x320#64) 4 12 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x4d0#64) (spF + 0x320#64) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x4d8#64) 4#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x4e0#64) pkBoxPtr2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x4e8#64) 33#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x4f0#64) spkSigCopy2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x4f8#64) 64#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 16 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4e8#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4e8#64) 16 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4e8#64) 24 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- 3. `decimal(sp + 0x4d0, 1)` -> `path(sp + 0x1750, "signed-pre-keys", "1")` -> `Dir::put(pubDir)`
  sym_steps to 0x68
  have hp2_le : DECIMAL_POOL_PHYS ≤ rp1 := nat_sub_4_le2 hphys
  have hs2_le : DECIMAL_POOL_SLOTS6400 ≤ rs1 := nat_sub_4_le2 hslots
  have h4d0_24 : (spF + 0x4d0#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  sym_call (liftRunAtomOk cliRunSub140cAtom 0x140c
    (deps.pool.decimal_ok (spF + 0x4d0#64) 1#32 gid0 ma0 m0 paFloor saFloor rp1 rs1))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  have hdec1_len : (decimalBytes 1).length = 1 := by unfold decimalBytes; decide
  sep_rw [rustVecU8Own_open_slice (MallocngBlock γ) (spF + 0x4d0#64) .full (decimalBytes 1)]
  sym_open_inv as ⟨decCap, decPtr, _, hdec_le, hdec_63, hdec_ne, hdec_bnd⟩
  rw [hdec1_len] at hdec_le ⊢
  have hdecCap_ne0 : decCap ≠ 0 := by omega
  have hdecCap_bv_ne : BitVec.ofNat 64 decCap ≠ 0#64 := by
    intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : decCap < 2 ^ 64)] at ht
    omega
  have h1750_sp : ptsToUninit (spF + 0x1750#64) 32 ⊢
      (ptsToUninit (spF + 0x1750#64) 24 ∗ ptsToUninit (spF + 0x1768#64) 8) := by
    rw [ptsToUninit_add (addr := spF + 0x1750#64) (m := 24) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [h1750_sp]
  sym_steps to 0x8c
  rw [hro46_ne]
  let rp2 := rp1 - DECIMAL_POOL_PHYS
  let rs2 := rs1 - DECIMAL_POOL_SLOTS6400
  have hro46_len : keygenSignedPreKeysSubdirBytes.length = 15 := rfl
  have hp3_le : pathPoolPhys keygenSignedPreKeysSubdirBytes.length (decimalBytes 1).length ≤ rp2 := by
    rw [hro46_len, hdec1_len]; exact nat_sub_4_le3 hphys
  have hs3_le : pathPoolSlots6400 keygenSignedPreKeysSubdirBytes.length (decimalBytes 1).length ≤ rs2 := by
    rw [hro46_len, hdec1_len]; exact nat_sub_4_le3 hslots
  have h1750_24 : (spF + 0x1750#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hdec_bnd1 : decPtr.toNat + (decimalBytes 1).length ≤ 2 ^ 64 := by rw [hdec1_len]; omega
  sym_call (liftRunAtomOk cliRunSub140cAtom 0x140c
    (deps.pool.path_ok (spF + 0x1750#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) decPtr
      .discarded .full keygenSignedPreKeysSubdirBytes (decimalBytes 1)
      gid0 ma0 m0 paFloor saFloor rp2 rs2))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  sym_steps to 0xa4
  let rp3 := rp2 - pathPoolPhys keygenSignedPreKeysSubdirBytes.length (decimalBytes 1).length
  let rs3 := rs2 - pathPoolSlots6400 keygenSignedPreKeysSubdirBytes.length (decimalBytes 1).length
  have hp4_le : dirPutStringPoolPhys 2 ≤ rp3 := by
    dsimp only [rp3, rp2, rp1]; rw [hro46_len, hdec1_len]; exact nat_sub_4_le4 hphys
  have hs4_le : dirPutStringPoolSlots6400 2 ≤ rs3 := by
    dsimp only [rs3, rs2, rs1]; rw [hro46_len, hdec1_len]; exact nat_sub_4_le4 hslots
  sym_call (liftRunAtomOk cliRunSub140cAtom 0x140c
    (deps.pool.dir_put_string_ok (storesPtr + 280#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (spF + 0x1750#64) (spF + 0x23b0#64) 6
      [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize), (regIdFileBytes, le32 regId)]
      (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1))
      (le32 1#32 ++ spkPub ++ spkSig) gid0 ma0 m0 paFloor saFloor rp3 rs3))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  -- 4. Dealloc `decPtr` (`decCap` B), reclaim `spF + 0x4d0` and `spF + 0x1750`, exit to `+0x14c8`
  sym_steps to 0xac
  sym_branch hdec_cbz
  · exfalso; exact hdecCap_bv_ne (by simpa using hdec_cbz)
  sym_steps to 0xb8
  have hdec_tail : VecU8Tail (MallocngBlock γ) decCap decPtr .full (decimalBytes 1) ⊢
      (ptsToUninit (decPtr + 1#64) (decCap - 1) ∗ MallocngBlock γ decPtr decCap) := by
    unfold VecU8Tail; simp only [hdecCap_ne0, ↓reduceIte, hdec1_len]; exact Entails.rfl
  sep_rw [hdec_tail]
  refine reaches_forget_ptsTo decPtr 1 (by sep_frame; exact Entails.rfl) hdec1_len ?_
  refine reaches_merge_uninit decPtr 1 (decCap - 1) (by omega) (by sep_frame; exact Entails.rfl) ?_
  rw [show 1 + (decCap - 1) = decCap by omega]
  let rp4 := rp3 - dirPutStringPoolPhys 2
  let rs4 := rs3 - dirPutStringPoolSlots6400 2
  sym_call (liftRunSymOk cliRunSub140cAtom 0x140c
    (deps.pool.rust_dealloc_ok decPtr decCap gid0 ma0 m0 paFloor saFloor rp4 rs4))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  refine reaches_exit_cliRunSub cliRunSub140cAtom 0x140c 0xbc 0x14c8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id)
    .discarded keygenSignedPreKeysSubdirBytes) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x4d0#64) (BitVec.ofNat 64 decCap) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x4d8#64) decPtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x4e0#64) 1#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 16 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 24 40 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x1750#64) 24 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  have hup3 : dirUpsert
      [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize), (regIdFileBytes, le32 regId)]
      (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1))
      (le32 1#32 ++ spkPub ++ spkSig) =
      [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize),
       (regIdFileBytes, le32 regId),
       (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1),
         le32 1#32 ++ spkPub ++ spkSig)] := by
    simp [dirUpsert, keygenPubIdentityKeyFileBytes, regIdFileBytes,
      pathBytes, keygenSignedPreKeysSubdirBytes, decimalBytes]
  have hrp_eq : rp4 = remPhys - stage4bPhys := by
    dsimp only [rp4, rp3, rp2, rp1]; rw [hro46_len, hdec1_len]; exact nat_sub_4_eq
  have hrs_eq : rs4 = remSlots - stage4bSlots := by
    dsimp only [rs4, rs3, rs2, rs1]; rw [hro46_len, hdec1_len]; exact nat_sub_4_eq
  rw [hup3, hrp_eq, hrs_eq]
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  sep_cancel

/-! ## 10. Public Assembly: Stages 1b–4 (`+0x0354 → +0x14c8`) -/

private theorem nat_sub_5_le1 {a b c d e r : Nat} (h : a + b + c + d + e ≤ r) : a ≤ r := by omega
private theorem nat_sub_5_le2 {a b c d e r : Nat} (h : a + b + c + d + e ≤ r) : b ≤ r - a := by omega
private theorem nat_sub_5_le3 {a b c d e r : Nat} (h : a + b + c + d + e ≤ r) : c ≤ r - a - b := by omega
private theorem nat_sub_5_le4 {a b c d e r : Nat} (h : a + b + c + d + e ≤ r) : d ≤ r - a - b - c := by omega
private theorem nat_sub_5_le5 {a b c d e r : Nat} (h : a + b + c + d + e ≤ r) : e ≤ r - a - b - c - d := by omega
private theorem nat_sub_5_eq {a b c d e r : Nat} : r - a - b - c - d - e = r - (a + b + c + d + e) := by omega

private theorem reaches_bind_framed {onExit : ProcessOutcome → Prop}
    {pc0 pc1 : BitVec 64} {P0 P1 Q1 R : SepProp} {post : BitVec 64 → SepProp}
    (hpre : P0 ⊢ P1 ∗ R)
    (hstep : ReachesAt onExit pc0 pc1 P1 Q1)
    (hk : Reaches onExit pc1 (Q1 ∗ R) post) :
    Reaches onExit pc0 P0 post := by
  refine Reaches.mono_pre hpre ?_
  refine Reaches.bind (Reaches.frame R hstep) fun pc' => ?_
  rw [sepConj_assoc]
  exact Reaches.pure_left fun hpc => by subst hpc; exact hk

/-- Composed Stages 1b–4 (`cliRunAtom + 0x0354 → +0x14c8`) of the `Call::Keygen` prelude
(minimal `signed` + `pubDir` `DirOwn` footprint): writes public `identity-key` and
`registration-id`, generates and XEdDSA-signs X25519 SPK `1`, assembles `spkRec` at
`spF + 0x2a0`, writes `signed/1` and `public/signed-pre-keys/1`, and advances `CoinsState`
from tape offset `36` to `132` over `DeserHeap0`. -/
theorem run_prelude_spk_0354_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb : MachineRegs)
    (spF fp sretPtr storesPtr nextPtr : BitVec 64)
    (dqTape : Dfrac) (tape : List (BitVec 8))
    (cap23 : Nat) (ptr23 x28Val : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hphys : spkStagePhys ≤ remPhys) (hslots : spkStageSlots ≤ remSlots)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hstack : 16384 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64)
    (hx23 : rb.x23 = BitVec.ofNat 64 cap23) (hx24 : rb.x24 = ptr23)
    (hx26 : rb.x26.truncate 32 = keygenRegId tape)
    (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = x28Val)
    (hsimd : RunSimdSaved rb0 rb) :
    let idKp := keygenCurveKeyPair tape 0
    let regId := keygenRegId tape
    let spkKp := keygenCurveKeyPair tape 36
    let spkPub := spkKp.publicKey.serialize
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    let spkRec : SignedPreKeyRecordStructure :=
      { id := 1#32, publicKey := spkPub, privateKey := spkKp.privateKey.bytes.toList,
        signature := spkSig, timestamp := 0#64 }
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x0354#64)
      (pl.atomAddr cliRunAtom.id + 0x14c8#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        DirOwn (MallocngBlock γ) (storesPtr + 80#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full [] ∗
        DirOwn (MallocngBlock γ) (storesPtr + 280#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full [] ∗
        ptsToUninit (spF + 0x050#64) 8 ∗
        ptsToUninit (spF + 0x1a0#64) 8 ∗
        ptsToUninit (spF + 0x1b0#64) 8 ∗
        ptsToUninit (spF + 0x1b8#64) 16 ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x260#64) 64 ∗
        ptsToUninit (spF + 0x2a0#64) 88 ∗
        ptsToUninit (spF + 0x320#64) 16 ∗
        ptsToUninit (spF + 0x380#64) 8 ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗
        ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsToUninit (spF + 0x23b0#64) 24 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 36 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 36 tape.length)) (tape.drop 36) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ (rb1 : MachineRegs) (spkSigCopy1 : BitVec 64),
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧
          rb1.x20 = sretPtr ∧ rb1.x21 = 0xffffffffffffffff#64 ∧
          rb1.x23 = BitVec.ofNat 64 cap23 ∧ rb1.x24 = ptr23 ∧ rb1.x28 = x28Val ∧
          RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        DirOwn (MallocngBlock γ) (storesPtr + 80#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full
          [(decimalBytes 1, SignedPreKeyRecordStructure.encode spkRec)] ∗
        DirOwn (MallocngBlock γ) (storesPtr + 280#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full
          [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize),
           (regIdFileBytes, le32 regId),
           (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1),
             le32 1#32 ++ spkPub ++ spkSig)] ∗
        ptsToUninit (spF + 0x050#64) 8 ∗
        ptsToU64 (spF + 0x1a0#64) .full spkSigCopy1 ∗
        ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗
        RustBoxSliceOwn (MallocngBlock γ) (spF + 0x1b8#64) .full spkSig ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x260#64) 64 ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) .full spkRec ∗
        ptsToUninit (spF + 0x320#64) 16 ∗
        ptsToUninit (spF + 0x380#64) 8 ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗
        ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsToUninit (spF + 0x23b0#64) 24 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 132 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 132 tape.length)) (tape.drop 132) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - spkStagePhys) (remSlots - spkStageSlots)) := by
  dsimp only; unfold ReachesAt
  have hst_p : spkStagePhys = stage1bPhys + stage2Phys + stage3Phys + stage4aPhys + stage4bPhys := rfl
  have hst_s : spkStageSlots = stage1bSlots + stage2Slots + stage3Slots + stage4aSlots + stage4bSlots := rfl
  rw [hst_p] at hphys; rw [hst_s] at hslots
  have hp1 := nat_sub_5_le1 hphys; have hs1 := nat_sub_5_le1 hslots
  have hp2 := nat_sub_5_le2 hphys; have hs2 := nat_sub_5_le2 hslots
  have hp3 := nat_sub_5_le3 hphys; have hs3 := nat_sub_5_le3 hslots
  have hp4 := nat_sub_5_le4 hphys; have hs4 := nat_sub_5_le4 hslots
  have hp5 := nat_sub_5_le5 hphys; have hs5 := nat_sub_5_le5 hslots
  have hdup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (Carbon.pers_dup ctx)
  -- Stage 1b (`+0x0354 → +0x0e54`)
  sep_rw [hdup]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_prelude_0354_at deps rb0 rb spF fp sretPtr storesPtr nextPtr dqTape tape
      cap23 ptr23 x28Val gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap
      hpl hctx hrt hp1 hs1 hsp_al hsp_bnd hstack hsp hfp hx19 hx20 hx21 hx23 hx24 hx26 hx27 hx28 hsimd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb1
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro spkPubPtr
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h1sp, h1fp, h1x19, h1x20, h1x21, h1x22, h1x23, h1x24, h1x25, h1x26, h1x27, h1x28, hspk_ne, h1simd⟩
  -- Stage 2 (`+0x0e54 → +0x1018`)
  sep_rw [hdup]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_prelude_0e54_at deps rb0 rb1 spF fp sretPtr storesPtr tape
      cap23 ptr23 spkPubPtr x28Val gid0 ma0 m0 paFloor saFloor (remPhys - stage1bPhys)
      (remSlots - stage1bSlots) remCap hpl hp2 hs2 hsp_al hsp_bnd hstack
      h1sp h1fp h1x19 h1x20 h1x21 h1x22 h1x23 h1x24 h1x25 h1x26 h1x27 h1x28 hspk_ne h1simd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb2
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro spkSigPtr
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h2sp, h2fp, h2x19, h2x20, h2x21, h2x22, h2x23, h2x24, h2x26, h2x27, h2x28, hsig_ne, hsig_bnd, h2simd⟩
  -- Stage 3 (`+0x1018 → +0x10dc`)
  sep_rw [hdup]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_prelude_1018_at deps rb0 rb2 spF fp sretPtr storesPtr tape
      cap23 ptr23 spkSigPtr x28Val gid0 ma0 m0 paFloor saFloor
      (remPhys - stage1bPhys - stage2Phys) (remSlots - stage1bSlots - stage2Slots) remCap
      hpl hctx hrt hp3 hs3 hsp_al hsp_bnd hstack
      h2sp h2fp h2x19 h2x20 h2x21 h2x22 h2x23 h2x24 h2x26 h2x27 h2x28 hsig_ne hsig_bnd h2simd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb3
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro pkCap
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro pkPtr
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro spkSigCopy1
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro pad4
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h3sp, h3fp, h3x19, h3x20, h3x21, h3x22, h3x23, h3x24, h3x25, h3x26, h3x27, h3x28,
    hpk_le, hpk_63, hpk_ne, hpk_bnd, hsig1_ne, hsig1_bnd, hpad4, h3simd⟩
  -- Stage 4a (`+0x10dc → +0x140c`)
  sep_rw [hdup]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_prelude_10dc_at deps rb0 rb3 spF fp sretPtr storesPtr tape
      cap23 pkCap ptr23 pkPtr spkSigCopy1 x28Val pad4 gid0 ma0 m0 paFloor saFloor
      (remPhys - stage1bPhys - stage2Phys - stage3Phys)
      (remSlots - stage1bSlots - stage2Slots - stage3Slots) remCap
      hpl hctx hrt hp4 hs4 hsp_al hsp_bnd hstack
      h3sp h3fp h3x19 h3x20 h3x21 h3x22 h3x23 h3x24 h3x25 h3x26 h3x27 h3x28
      hpk_le hpk_63 hpk_ne hpk_bnd hsig1_ne hsig1_bnd hpad4 h3simd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb4
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro pkBoxPtr2
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro spkSigCopy2
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h4sp, h4fp, h4x8, h4x19, h4x20, h4x21, h4x22, h4x23, h4x24, h4x25, h4x26, h4x27, h4x28,
    hpk2_ne, hpk2_bnd, hsig2_ne, hsig2_bnd, h4simd⟩
  -- Stage 4b (`+0x140c → +0x14c8`)
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_prelude_140c_at deps rb0 rb4 spF fp sretPtr storesPtr tape
      cap23 ptr23 pkBoxPtr2 spkSigCopy2 x28Val gid0 ma0 m0 paFloor saFloor
      (remPhys - stage1bPhys - stage2Phys - stage3Phys - stage4aPhys)
      (remSlots - stage1bSlots - stage2Slots - stage3Slots - stage4aSlots) remCap
      hpl hctx hrt hp5 hs5 hsp_al hsp_bnd hstack
      h4sp h4fp h4x8 h4x19 h4x20 h4x21 h4x22 h4x23 h4x24 h4x25 h4x26 h4x27 h4x28
      hpk2_ne hpk2_bnd hsig2_ne hsig2_bnd h4simd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb5
  rw [sepConj_assoc]; apply Reaches.pure_left; intro hregs
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb5)
  refine Entails.trans ?_ (sepExists_intro _ spkSigCopy1)
  rw [hst_p, hst_s, nat_sub_5_eq, nat_sub_5_eq]
  refine pure_sepConj_intro_left hregs ?_
  sep_cancel

/-- `StoresOwn` wrapper around `run_prelude_spk_0354_at` for callers that hold the full
`320`-byte `StoresOwn` predicate at `storesPtr` (with `st.signed = []` and `st.pubDir = []`). -/
theorem run_prelude_spk_stores_0354_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb : MachineRegs)
    (spF fp sretPtr storesPtr nextPtr : BitVec 64)
    (dqTape : Dfrac) (tape : List (BitVec 8))
    (st : StoresState) (hst_s : st.signed = []) (hst_p : st.pubDir = [])
    (cap23 : Nat) (ptr23 x28Val : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hphys : spkStagePhys ≤ remPhys) (hslots : spkStageSlots ≤ remSlots)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hstack : 16384 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64)
    (hx23 : rb.x23 = BitVec.ofNat 64 cap23) (hx24 : rb.x24 = ptr23)
    (hx26 : rb.x26.truncate 32 = keygenRegId tape)
    (hx27 : rb.x27 = spF + 0x1750#64) (hx28 : rb.x28 = x28Val)
    (hsimd : RunSimdSaved rb0 rb) :
    let idKp := keygenCurveKeyPair tape 0
    let regId := keygenRegId tape
    let spkKp := keygenCurveKeyPair tape 36
    let spkPub := spkKp.publicKey.serialize
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    let spkRec : SignedPreKeyRecordStructure :=
      { id := 1#32, publicKey := spkPub, privateKey := spkKp.privateKey.bytes.toList,
        signature := spkSig, timestamp := 0#64 }
    let st' : StoresState :=
      { st with
        signed := [(decimalBytes 1, SignedPreKeyRecordStructure.encode spkRec)]
        pubDir :=
          [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize),
           (regIdFileBytes, le32 regId),
           (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1),
             le32 1#32 ++ spkPub ++ spkSig)] }
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x0354#64)
      (pl.atomAddr cliRunAtom.id + 0x14c8#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full st ∗
        ptsToUninit (spF + 0x050#64) 8 ∗
        ptsToUninit (spF + 0x1a0#64) 8 ∗
        ptsToUninit (spF + 0x1b0#64) 8 ∗
        ptsToUninit (spF + 0x1b8#64) 16 ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x260#64) 64 ∗
        ptsToUninit (spF + 0x2a0#64) 88 ∗
        ptsToUninit (spF + 0x320#64) 16 ∗
        ptsToUninit (spF + 0x380#64) 8 ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗
        ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsToUninit (spF + 0x23b0#64) 24 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 36 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 36 tape.length)) (tape.drop 36) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ (rb1 : MachineRegs) (spkSigCopy1 : BitVec 64),
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧
          rb1.x20 = sretPtr ∧ rb1.x21 = 0xffffffffffffffff#64 ∧
          rb1.x23 = BitVec.ofNat 64 cap23 ∧ rb1.x24 = ptr23 ∧ rb1.x28 = x28Val ∧
          RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full st' ∗
        ptsToUninit (spF + 0x050#64) 8 ∗
        ptsToU64 (spF + 0x1a0#64) .full spkSigCopy1 ∗
        ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗
        RustBoxSliceOwn (MallocngBlock γ) (spF + 0x1b8#64) .full spkSig ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x260#64) 64 ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) .full spkRec ∗
        ptsToUninit (spF + 0x320#64) 16 ∗
        ptsToUninit (spF + 0x380#64) 8 ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗
        ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsToUninit (spF + 0x23b0#64) 24 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 132 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 132 tape.length)) (tape.drop 132) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - spkStagePhys) (remSlots - spkStageSlots)) := by
  dsimp only; unfold ReachesAt
  unfold StoresOwn
  sym_open_inv as ⟨hstores⟩
  rw [hst_s, hst_p]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_prelude_spk_0354_at deps rb0 rb spF fp sretPtr storesPtr nextPtr dqTape tape
      cap23 ptr23 x28Val gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap
      hpl hctx hrt hphys hslots hsp_al hsp_bnd hstack
      hsp hfp hx19 hx20 hx21 hx23 hx24 hx26 hx27 hx28 hsimd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb1
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro spkSigCopy1
  rw [sepConj_assoc]; apply Reaches.pure_left; intro hregs
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine Entails.trans ?_ (sepExists_intro _ spkSigCopy1)
  refine pure_sepConj_intro_left hregs ?_
  refine Entails.trans (pure_sepConj_intro_left hstores Entails.rfl) ?_
  sep_cancel

end LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSpk
