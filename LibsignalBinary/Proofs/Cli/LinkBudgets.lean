/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild4b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet10a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase
public import LibsignalBinary.Proofs.Spqr.KdfAuthUpdate -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyEncodeBytes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainNewCore -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.MsgSerialize -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpqrV1.InitFacts
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.PoolAlloc2a
import LibsignalBinary.Proofs.Spqr.RawVec
import LibsignalBinary.Proofs.Spqr.KdfConcat
import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow

/-!
# Concrete `Cli` Subsystem Model Operations & `.gib2` Heap/Stack Budgets (`Cli.LinkBudgets`)

Instantiates concrete pure operation tables (`cliProtocolOps`, `cliSpqrSendBudgets`,
`cliStoresSpqrOps`) and discharges all `.gib2` physical-page, VMA-slot, stack, and session-archive
budget inequalities consumed by `Cli.Main.cli_extended_elf_correct_of_deps` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkBudgets

open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost
)
open CryptoGames.HKDF (bytesToKey32)
open CryptoVerification.LibsignalSpqrV1 (
  initialState libsignalSpqrParams spqrDeps spqrV1Init spqrV1Init_eq
)
open CryptoVerification.E2E (pqxdhSpqrSession)
open CryptoVerification.SignalSession (realCrypto realPEParams realPqxdhPrims)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers (hmacPhysCost hmacSlotsCost)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (sessionStructureEncodedLen)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (publicKeyVerifySigPure)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (pksmBuild)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (bytesMergeStepPhys)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (signalMessageNewPhysNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d (smNewSlotsNeed)
open LibsignalBinary.Proofs.Protocol.SessionBuild4b (unackEval)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  clearPending promotePrev promoteOldPrev promoteMatch sessDec
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (
  ArchiveCurrBounded archiveCurrPhys archiveCurrSlots
)
open LibsignalBinary.Proofs.Protocol.SessionRecord5a (
  PromoteMatchingBounded promoteMatchLoopPhys promoteMatchLoopSlots
)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhDeriveKeys pqxdhBobPreDecapsOk pqxdhBobEval
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (createChainEval)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (otrExtract otrSessionAfter)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (trExtract trSessionAfter)
open LibsignalBinary.Proofs.Protocol.PoolAlloc2a (proc_pageAlignUp_eq)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (
  CODEC_POOL_PHYS CODEC_POOL_SLOTS PoolSerializeBounded
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4a (
  KEY_CODEC_POOL_PHYS KEY_CODEC_POOL_SLOTS TRY_FROM_POOL_PHYS TRY_FROM_POOL_SLOTS
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (PoolDeserializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet (
  CONSUME_MK_POOL_PHYS CONSUME_MK_POOL_SLOTS
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Spqr.KdfAuthUpdate (authUpdatePhysNeed authUpdateSlotsNeed)
open LibsignalBinary.Proofs.Spqr.PolyEncodeBytes (encodeBytesPhysCost encodeBytesSlotsCost)
open LibsignalBinary.Proofs.Spqr.ChainNewCore (chainNewPhysCost chainNewSlotsCost)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (chainAddEpochPhysCost chainAddEpochSlotsCost)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (vecDequeGrowPhysCost vecDequeGrowSlotsCost)
open LibsignalBinary.Proofs.Spqr.MsgSerialize (msgSerializePhysNeed msgSerializeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1a (
  SPQR_DECODE_POOL_PHYS SPQR_DECODE_POOL_SLOTS SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS
)
open LibsignalBinary.Proofs.Cli.IoDefs (
  STDIN_CAP IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS
)
open LibsignalBinary.Proofs.Cli.StoresDefs (PATH_PHYS PATH_SLOTS DIR_GET_PHYS DIR_GET_SLOTS)
open LibsignalBinary.Proofs.Cli.Stores1 (
  STORES_POLL_FIXED_PHYS STORES_POLL_FIXED_SLOTS STORES_SPK_POLL_PHYS STORES_SPK_POLL_SLOTS
  STORES_KPK_POLL_PHYS STORES_KPK_POLL_SLOTS storesSessPollPhys storesSessPollSlots
  storesKeyPollPhys storesKeyPollSlots
)
open LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 (keysUnsampledArmPhys keysUnsampledArmSlots)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (headerReceivedArmPhys headerReceivedArmSlots)
open LibsignalBinary.Proofs.Cli.SpqrSendPanic (spqrChainIntoPbMaxPhys)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncode5 (spqrEncodeMaxPhysNeed spqrEncodeMaxSlotsNeed)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure (
  maxOverSpqrMsgLen otrEncryptPhysNeed otrEncryptSlotsNeed
)
open LibsignalBinary.Proofs.Cli.SpqrSend (
  spqrSendChainMaxPhys spqrSendChainMaxSlots spqrSendArmMaxPhys spqrSendArmMaxSlots
  spqrSendPhysNeed spqrSendSlotsNeed
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (handshakeInitPhys handshakeInitSlots)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  handshakeDecPrekeyPhys handshakeDecPrekeySlots
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (CLI_RUN_FIXED_PHYS CLI_RUN_FIXED_SLOTS)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  COMMIT_ENTRY_PHYS COMMIT_ENTRY_SLOTS COMMIT_PHYS COMMIT_SLOTS
)
open LibsignalBinary.Proofs.Cli.MainDeps (
  spqrSendStackMax otrEncryptStackMax hrmStackMax concreteStoresSpqrOps
)

/-! ## 1. Pure Session-Archive Predicates, `cliSpqrInitB2A`, & Budget Parameters -/

/-- Boundedness guard on `curr` for `archive_current_state_inner` (`≤ 4.3 MB` encoded length). -/
@[expose] def cliArchiveCurrBounded : Option ProtoSessionData → Prop
  | none => True
  | some sd => sessionStructureEncodedLen (clearPending sd) ≤ 4300000

/-- Boundedness guard for `promote_matching_session` (`prev = []` on all `Cli` sessions). -/
@[expose] def cliPromoteMatchingBounded (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) : Prop :=
  prev = [] ∧ cliArchiveCurrBounded curr

/-- Pure Bob V1 SPQR initial-state constructor on `realCrypto.F` and `realPqxdhPrims.K`. -/
@[expose] noncomputable def cliSpqrInitB2A (unauth : Bool) (authKey : List (BitVec 8)) :
    List (BitVec 8) :=
  match initialState (spqrDeps realCrypto.F realPqxdhPrims.K)
      (libsignalSpqrParams unauth .b2a (bytesToKey32 authKey)) with
  | .ok st => st
  | .error _ => []

theorem cliSpqrInitB2A_initialState_ok (unauth : Bool) (authKey : List (BitVec 8)) :
    initialState (spqrDeps realCrypto.F realPqxdhPrims.K)
      (libsignalSpqrParams unauth .b2a (bytesToKey32 authKey)) =
      .ok (cliSpqrInitB2A unauth authKey) := by
  have hinit : ∃ v1pb, (spqrDeps realCrypto.F realPqxdhPrims.K).initV1Inner .b2a
      (CryptoGames.HMAC.keyToBytes32 (bytesToKey32 authKey)) = .ok v1pb := by
    unfold spqrDeps CryptoVerification.LibsignalSpqrV1.States.init_b
      CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.new
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.new
      CryptoVerification.LibsignalSpqrV1.spqrAuthApi
      CryptoVerification.LibsignalSpqrV1.spqrPolyApi
      CryptoVerification.LibsignalSpqrV1.PolyDecoder.new
      CryptoVerification.LibsignalSpqrV1.PolyDecoder.newWithPolyCount
    exact ⟨_, rfl⟩
  obtain ⟨v1pb, hv1⟩ := hinit
  have hok : ∃ st, initialState (spqrDeps realCrypto.F realPqxdhPrims.K)
      (libsignalSpqrParams unauth .b2a (bytesToKey32 authKey)) = .ok st := by
    unfold initialState libsignalSpqrParams
      CryptoVerification.LibsignalSpqrV1.Direction.ofSpqrDirection
      CryptoVerification.LibsignalSpqrV1.initInner
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic
    dsimp only
    rw [hv1]
    exact ⟨_, rfl⟩
  obtain ⟨st, hok⟩ := hok
  unfold cliSpqrInitB2A
  rw [hok]

theorem cliSpqrInitB2A_false_eq (pqrKey : List (BitVec 8)) :
    cliSpqrInitB2A false pqrKey =
      (pqxdhSpqrSession realPEParams).init .b2a (bytesToKey32 pqrKey) := by
  obtain ⟨st, hok, heq, _⟩ :=
    spqrV1Init_eq realCrypto.F realPqxdhPrims.K .b2a (bytesToKey32 pqrKey)
  unfold cliSpqrInitB2A
  rw [hok]
  exact heq.symm

@[expose] def cliSessCodecPhys : Nat := CODEC_POOL_PHYS
@[expose] def cliSessCodecSlots : Nat := CODEC_POOL_SLOTS
@[expose] def cliKeyCodecPhys : Nat := KEY_CODEC_POOL_PHYS
@[expose] def cliKeyCodecSlots : Nat := KEY_CODEC_POOL_SLOTS
@[expose] def cliDecodeMaxPhys : Nat := SPQR_DECODE_POOL_PHYS
@[expose] def cliDecodeMaxSlots : Nat := SPQR_DECODE_POOL_SLOTS
@[expose] def cliAddEpochMaxPhys : Nat := 67886336
@[expose] def cliAddEpochMaxSlots : Nat := 196
@[expose] def cliCallocStack : Nat := 32768
@[expose] def cliHookStack : Nat := 32768
@[expose] def cliOtrMaxPhys : Nat := 423650208
@[expose] def cliOtrMaxSlots : Nat := 68088

/-! ## 2. Concrete `cliSpqrSendBudgets`, `cliProtocolOps`, & `cliStoresSpqrOps` -/

/-- Concrete `CliSpqrSendBudgets` covering both pooled `decode_state` (`32 MiB` / `4,096` slots)
and all `Spqr` / `Crypto` / `Protocol` / `Runtime` callees of `spqr::send::<Coins>` and
`<OutgoingTripleRatchet>::encrypt::<Coins>`. -/
@[expose] def cliSpqrSendBudgets : CliSpqrSendBudgets where
  decodeStatePhys := fun n => if n ≤ 300000 then 33554432 else 2147483648
  decodeStateSlots := fun n => if n ≤ 300000 then 4096 else 262144
  encodeBytesPhys := encodeBytesPhysCost
  encodeBytesSlots := encodeBytesSlotsCost
  chainAddEpochPhys := chainAddEpochPhysCost
  chainAddEpochSlots := chainAddEpochSlotsCost
  signalMsgNewPhys := signalMessageNewPhysNeed
  signalMsgNewSlots := fun _ _ => smNewSlotsNeed
  decodeStateStack := 131072
  statesFromPbPhys := 24000000
  statesFromPbSlots := 1800
  statesFromPbStack := 131072
  statesIntoPbPhys := 22000000
  statesIntoPbSlots := 1200
  statesIntoPbStack := 131072
  nextChunkPhys := 251658240
  nextChunkSlots := 59000
  nextChunkStack := 131072
  authUpdatePhys := authUpdatePhysNeed 64
  authUpdateSlots := authUpdateSlotsNeed 64
  authUpdateStack := 131072
  authMacHdrPhys := mallocPhysCost 105 + hmacPhysCost
  authMacHdrSlots := mallocSlotsCost 105 + hmacSlotsCost
  authMacHdrStack := 131072
  encodeBytesStack := 131072
  hkdfToVecPhys := optAllocPhysCost 64
  hkdfToVecSlots := optAllocSlotsCost 64
  hkdfToVecStack := 131072
  chainFromVnPhys := chainNewPhysCost
  chainFromVnSlots := chainNewSlotsCost
  chainFromVnStack := 131072
  chainAddEpochStack := 131072
  chainSendKeyPhys := 2 * mallocPhysCost 72 + 4 * mallocPhysCost 32 + mallocPhysCost 48
  chainSendKeySlots := 256
  chainSendKeyStack := 131072
  msgSerializePhys := msgSerializePhysNeed
  msgSerializeSlots := msgSerializeSlotsNeed
  msgSerializeStack := 131072
  mlkemFromSeedStack := 131072
  mlkemEncaps1Stack := 131072
  ckMessageKeysStack := 131072
  mkgGenerateKeysStack := 131072
  ckNextChainKeyStack := 131072
  aesInitStack := 131072
  signalMsgNewStack := 131072
  fmtInnerPhys := 4500000
  fmtInnerSlots := 256
  fmtInnerStack := 131072

/-- Concrete `CliProtocolModelOps` wiring `Protocol`, `Crypto`, and `Spqr` pure operations and
pooled `.gib2` budgets. -/
@[expose] noncomputable def cliProtocolOps : CliProtocolModelOps where
  sigVerify := publicKeyVerifySigPure
  pksmBuild := pksmBuild
  unackEval := unackEval
  promotePrev := promotePrev
  promoteOld := promoteOldPrev
  promoteMatch := promoteMatch
  archiveCurrBounded := cliArchiveCurrBounded
  promoteMatchingBounded := cliPromoteMatchingBounded
  deriveKeys := pqxdhDeriveKeys realCrypto.F
  bobPreDecapsOk := pqxdhBobPreDecapsOk
  bobEval := pqxdhBobEval realCrypto.F CryptoGames.MLKEM.kyber1024Decaps cliSpqrInitB2A
  createChainEval := createChainEval realCrypto.F
  otrExtract := otrExtract
  trExtract := trExtract
  otrSessionAfter := otrSessionAfter
  trSessionAfter := trSessionAfter
  kyberEncaps := CryptoGames.MLKEM.kyber1024Encaps
  trPqrValid := TopStateTight realCrypto.F realPqxdhPrims.K
  spqrRecvTerminates := fun _ _ => True
  tryFromPhys := TRY_FROM_POOL_PHYS
  tryFromSlots := TRY_FROM_POOL_SLOTS
  consumeMkPhys := CONSUME_MK_POOL_PHYS
  consumeMkSlots := CONSUME_MK_POOL_SLOTS
  spqrRecvPhys := SPQR_RECV_POOL_PHYS
  spqrRecvSlots := SPQR_RECV_POOL_SLOTS
  callPhys := 5500000
  callSlots := 896
  callStack := 262144

/-- Concrete `CliStoresSpqrOps` assembled via `MainDeps.concreteStoresSpqrOps`. -/
@[expose] noncomputable def cliStoresSpqrOps : CliStoresSpqrOps :=
  concreteStoresSpqrOps sessDec sessEnc PoolDeserializeBounded PoolSerializeBounded
    cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots
    cliDecodeMaxPhys cliDecodeMaxSlots cliAddEpochMaxPhys cliAddEpochMaxSlots
    cliCallocStack cliHookStack

/-! ## 3. Arithmetic Monotonicity Helpers -/

private theorem pageAlignUp_le_add_4095 (n : Nat) :
    Arm64.Process.pageAlignUp n ≤ n + 4095 := by
  rw [proc_pageAlignUp_eq]; omega

private theorem pageAlignUp_mono {a b : Nat} (h : a ≤ b) :
    Arm64.Process.pageAlignUp a ≤ Arm64.Process.pageAlignUp b := by
  rw [proc_pageAlignUp_eq, proc_pageAlignUp_eq]
  exact Nat.mul_le_mul_right 4096 (Nat.div_le_div_right (by omega))

private theorem bytesMergeStepPhys_mono {a b : Nat} (h : a ≤ b) :
    bytesMergeStepPhys a ≤ bytesMergeStepPhys b := by
  unfold bytesMergeStepPhys
  exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
    Nat.le_trans (Nat.add_le_add_right (pageAlignUp_mono (by omega)) 16384) (Nat.le_max_right _ _)⟩

private theorem nat_max_eq (a b : Nat) : Nat.max a b = max a b := rfl
private theorem nat_min_eq (a b : Nat) : Nat.min a b = min a b := rfl

private theorem mallocPhysCost_le_of_le_1048592 {req : Nat} (h : req ≤ 1048592) :
    mallocPhysCost req ≤ 1081344 := by
  unfold mallocPhysCost MMAP_THRESHOLD
  split
  · rw [nat_min_eq]; omega
  · rw [proc_pageAlignUp_eq]; omega

private theorem mallocSlotsCost_le_32 (req : Nat) : mallocSlotsCost req ≤ 32 := by
  unfold mallocSlotsCost; split <;> omega

private theorem foldr_max_le {l : List Nat} {f : Nat → Nat} {c : Nat}
    (h : ∀ x ∈ l, f x ≤ c) :
    l.foldr (fun x acc => Nat.max (f x) acc) 0 ≤ c := by
  induction l with
  | nil => exact Nat.zero_le c
  | cons x xs ih =>
    simp only [List.foldr_cons]
    exact Nat.max_le.mpr ⟨h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

private theorem mallocPhysCost_tiny {req : Nat} (h : req ≤ 19797) :
    mallocPhysCost req = 131072 + 48 * req := by
  unfold mallocPhysCost MMAP_THRESHOLD
  split
  · rw [nat_min_eq]; omega
  · omega

private theorem mallocSlotsCost_small {req : Nat} (hlt : req < 131052) :
    mallocSlotsCost req = 32 := by
  unfold mallocSlotsCost MMAP_THRESHOLD
  split <;> omega

private theorem optAllocPhysCost_64 : optAllocPhysCost 64 = mallocPhysCost 64 := rfl
private theorem optAllocSlotsCost_64 : optAllocSlotsCost 64 = mallocSlotsCost 64 := rfl
private theorem kdfOptAllocPhysCost_64 :
    LibsignalBinary.Proofs.Spqr.KdfConcat.optAllocPhysCost 64 = mallocPhysCost 64 := rfl
private theorem kdfOptAllocSlotsCost_64 :
    LibsignalBinary.Proofs.Spqr.KdfConcat.optAllocSlotsCost 64 = mallocSlotsCost 64 := rfl

private theorem encodeBytesPhysCost_96 : encodeBytesPhysCost 96 = 16 * mallocPhysCost 96 := by
  unfold encodeBytesPhysCost; split <;> omega

private theorem encodeBytesPhysCost_960 : encodeBytesPhysCost 960 = 16 * mallocPhysCost 960 := by
  unfold encodeBytesPhysCost; split <;> omega

private theorem encodeBytesSlotsCost_96 : encodeBytesSlotsCost 96 = 16 * mallocSlotsCost 96 := by
  unfold encodeBytesSlotsCost; split <;> omega

private theorem encodeBytesSlotsCost_960 : encodeBytesSlotsCost 960 = 16 * mallocSlotsCost 960 := by
  unfold encodeBytesSlotsCost; split <;> omega

/-! ## 4. The 12 `Cli.Main` Budget & Archive-Bound Theorems -/

theorem cli_dec_phys_le (n : Nat) (hn : n ≤ 300000) :
    cliSpqrSendBudgets.decodeStatePhys n ≤ cliDecodeMaxPhys := by
  dsimp only [cliSpqrSendBudgets, cliDecodeMaxPhys, SPQR_DECODE_POOL_PHYS]
  split <;> omega

theorem cli_dec_slots_le (n : Nat) (hn : n ≤ 300000) :
    cliSpqrSendBudgets.decodeStateSlots n ≤ cliDecodeMaxSlots := by
  dsimp only [cliSpqrSendBudgets, cliDecodeMaxSlots, SPQR_DECODE_POOL_SLOTS]
  split <;> omega

theorem cli_add_phys_le (n : Nat) (hn : n ≤ 300000) :
    cliSpqrSendBudgets.chainAddEpochPhys n ≤ cliAddEpochMaxPhys := by
  dsimp only [cliSpqrSendBudgets, chainAddEpochPhysCost, vecDequeGrowPhysCost,
    reallocPhysCost, cliAddEpochMaxPhys]
  rw [mallocPhysCost_tiny (by omega : 32 ≤ 19797),
      mallocPhysCost_tiny (by omega : 72 ≤ 19797)]
  have hreq : 112 * rawVecGrowOneCap n ≤ 67200000 := by
    unfold rawVecGrowOneCap; rw [nat_max_eq]; omega
  by_cases h0 : n = 0
  · subst h0
    have hc0 : rawVecGrowOneCap 0 = 4 := rfl
    rw [hc0]; simp only [↓reduceIte, Nat.reduceMul]
    rw [mallocPhysCost_tiny (by omega : 448 ≤ 19797)]; omega
  · simp only [h0, ↓reduceIte]
    unfold mallocPhysCost MMAP_THRESHOLD
    split
    · rw [nat_min_eq]; omega
    · rw [proc_pageAlignUp_eq]; omega

theorem cli_add_slots_le (n : Nat) (_hn : n ≤ 300000) :
    cliSpqrSendBudgets.chainAddEpochSlots n ≤ cliAddEpochMaxSlots := by
  dsimp only [cliSpqrSendBudgets, chainAddEpochSlotsCost, vecDequeGrowSlotsCost,
    reallocSlotsCost, cliAddEpochMaxSlots]
  rw [mallocSlotsCost_small (by omega : 32 < 131052),
      mallocSlotsCost_small (by omega : 72 < 131052)]
  have hm := mallocSlotsCost_le_32 (112 * rawVecGrowOneCap n)
  split <;> omega

private theorem spqrSendPhysNeed_val :
    spqrSendPhysNeed cliSpqrSendBudgets cliDecodeMaxPhys cliAddEpochMaxPhys = 412704160 := by
  dsimp only [spqrSendPhysNeed, spqrSendArmMaxPhys, spqrSendChainMaxPhys,
    keysUnsampledArmPhys, headerReceivedArmPhys, cliSpqrSendBudgets,
    cliDecodeMaxPhys, cliAddEpochMaxPhys, SPQR_DECODE_POOL_PHYS,
    spqrChainIntoPbMaxPhys, spqrEncodeMaxPhysNeed,
    authUpdatePhysNeed, hmacPhysCost,
    chainNewPhysCost, msgSerializePhysNeed, reallocPhysCost]
  rw [optAllocPhysCost_64, kdfOptAllocPhysCost_64, encodeBytesPhysCost_96, encodeBytesPhysCost_960]
  repeat rw [mallocPhysCost_tiny (by omega)]
  simp only [nat_max_eq]
  omega

private theorem spqrSendSlotsNeed_val :
    spqrSendSlotsNeed cliSpqrSendBudgets cliDecodeMaxSlots cliAddEpochMaxSlots = 67736 := by
  dsimp only [spqrSendSlotsNeed, spqrSendArmMaxSlots, spqrSendChainMaxSlots,
    keysUnsampledArmSlots, headerReceivedArmSlots, cliSpqrSendBudgets,
    cliDecodeMaxSlots, cliAddEpochMaxSlots, SPQR_DECODE_POOL_SLOTS,
    spqrEncodeMaxSlotsNeed, authUpdateSlotsNeed, hmacSlotsCost,
    chainNewSlotsCost, msgSerializeSlotsNeed, reallocSlotsCost]
  rw [optAllocSlotsCost_64, kdfOptAllocSlotsCost_64, encodeBytesSlotsCost_96, encodeBytesSlotsCost_960]
  repeat rw [mallocSlotsCost_small (by omega)]
  simp only [nat_max_eq]
  omega

theorem cli_otr_phys_le (n : Nat) (hn : n ≤ STDIN_CAP) :
    otrEncryptPhysNeed cliSpqrSendBudgets
      (spqrSendPhysNeed cliSpqrSendBudgets cliDecodeMaxPhys cliAddEpochMaxPhys) n ≤
      cliOtrMaxPhys := by
  have hout : (n / 16 + 1) * 16 ≤ 1048592 := by unfold STDIN_CAP at hn; omega
  have hm_out := mallocPhysCost_le_of_le_1048592 hout
  have hmax_le : maxOverSpqrMsgLen (signalMessageNewPhysNeed ((n / 16 + 1) * 16)) ≤ 9732096 := by
    unfold maxOverSpqrMsgLen
    refine foldr_max_le fun k hk => ?_
    have hk64 : k ≤ 64 := by have := List.mem_range.mp hk; omega
    have h1 := bytesMergeStepPhys_mono hout
    have h2 := bytesMergeStepPhys_mono hk64
    have h3 := bytesMergeStepPhys_mono (a := (n / 16 + 1) * 16 + k + 256) (b := 1048912) (by omega)
    have hb1 : bytesMergeStepPhys 1048592 = 1081344 := by
      unfold bytesMergeStepPhys; rw [nat_max_eq, proc_pageAlignUp_eq]; omega
    have hb2 : bytesMergeStepPhys 64 = 1081344 := by
      unfold bytesMergeStepPhys; rw [nat_max_eq, proc_pageAlignUp_eq]; omega
    have hb3 : bytesMergeStepPhys 1048912 = 1081344 := by
      unfold bytesMergeStepPhys; rw [nat_max_eq, proc_pageAlignUp_eq]; omega
    unfold signalMessageNewPhysNeed; omega
  have hm32 : mallocPhysCost 32 = 132608 := by
    rw [mallocPhysCost_tiny (by omega : 32 ≤ 19797)]
  rw [spqrSendPhysNeed_val]
  dsimp only [otrEncryptPhysNeed, cliSpqrSendBudgets, cliOtrMaxPhys]
  rw [hm32, nat_max_eq]
  omega

theorem cli_otr_slots_le (n : Nat) (_hn : n ≤ STDIN_CAP) :
    otrEncryptSlotsNeed cliSpqrSendBudgets
      (spqrSendSlotsNeed cliSpqrSendBudgets cliDecodeMaxSlots cliAddEpochMaxSlots) n ≤
      cliOtrMaxSlots := by
  have hm_out := mallocSlotsCost_le_32 ((n / 16 + 1) * 16)
  have hmax_s : maxOverSpqrMsgLen (fun _ => smNewSlotsNeed) ≤ 288 :=
    foldr_max_le fun _ _ => by unfold smNewSlotsNeed; omega
  have hm32 : mallocSlotsCost 32 = 32 := mallocSlotsCost_small (by omega : 32 < 131052)
  rw [spqrSendSlotsNeed_val]
  dsimp only [otrEncryptSlotsNeed, cliSpqrSendBudgets, cliOtrMaxSlots]
  rw [hm32, nat_max_eq]
  omega

theorem cli_phys_gib2_le :
    4 * IO_STEP_PHYS + 2 * IO_CALL_PHYS + COMMIT_PHYS +
      Nat.max
        (CLI_RUN_FIXED_PHYS + handshakeInitPhys cliProtocolOps cliStoresSpqrOps)
        (DIR_GET_PHYS + 6 * 1200000 +
          Nat.max (STDIN_CAP + 65537) cliProtocolOps.tryFromPhys +
          Nat.max (handshakeDecPrekeyPhys cliProtocolOps cliStoresSpqrOps STDIN_CAP)
            (48000000 + 6 * cliProtocolOps.callPhys +
              Nat.max cliOtrMaxPhys
                (cliProtocolOps.consumeMkPhys + cliProtocolOps.spqrRecvPhys +
                  7 * cliProtocolOps.callPhys + 5500000 + STDIN_CAP) +
              2 * cliStoresSpqrOps.sessPollPhys + 2 * cliStoresSpqrOps.pollPhys)) ≤ 2 ^ 30 := by
  dsimp only [cliProtocolOps, cliStoresSpqrOps, concreteStoresSpqrOps,
    IO_STEP_PHYS, IO_CALL_PHYS, COMMIT_PHYS, COMMIT_ENTRY_PHYS, CLI_RUN_FIXED_PHYS,
    DIR_GET_PHYS, PATH_PHYS, STDIN_CAP, handshakeInitPhys, handshakeDecPrekeyPhys,
    storesSessPollPhys, storesKeyPollPhys, STORES_POLL_FIXED_PHYS,
    STORES_SPK_POLL_PHYS, STORES_KPK_POLL_PHYS,
    cliSessCodecPhys, cliKeyCodecPhys, cliOtrMaxPhys,
    CODEC_POOL_PHYS, KEY_CODEC_POOL_PHYS, TRY_FROM_POOL_PHYS,
    CONSUME_MK_POOL_PHYS, SPQR_RECV_POOL_PHYS]
  simp only [nat_max_eq]
  omega

theorem cli_slots_gib2_le :
    4 * IO_STEP_SLOTS + 2 * IO_CALL_SLOTS + COMMIT_SLOTS +
      Nat.max
        (CLI_RUN_FIXED_SLOTS + handshakeInitSlots cliProtocolOps cliStoresSpqrOps)
        (DIR_GET_SLOTS + 6 * 32 + cliProtocolOps.tryFromSlots +
          Nat.max (handshakeDecPrekeySlots cliProtocolOps cliStoresSpqrOps 0)
            (18000 + 6 * cliProtocolOps.callSlots +
              Nat.max cliOtrMaxSlots
                (cliProtocolOps.consumeMkSlots + cliProtocolOps.spqrRecvSlots +
                  7 * cliProtocolOps.callSlots + 320) +
              2 * cliStoresSpqrOps.sessPollSlots + 2 * cliStoresSpqrOps.pollSlots)) ≤ 130800 := by
  dsimp only [cliProtocolOps, cliStoresSpqrOps, concreteStoresSpqrOps,
    IO_STEP_SLOTS, IO_CALL_SLOTS, COMMIT_SLOTS, COMMIT_ENTRY_SLOTS, CLI_RUN_FIXED_SLOTS,
    DIR_GET_SLOTS, PATH_SLOTS, handshakeInitSlots, handshakeDecPrekeySlots,
    storesSessPollSlots, storesKeyPollSlots, STORES_POLL_FIXED_SLOTS,
    STORES_SPK_POLL_SLOTS, STORES_KPK_POLL_SLOTS,
    cliSessCodecSlots, cliKeyCodecSlots, cliOtrMaxSlots,
    CODEC_POOL_SLOTS, KEY_CODEC_POOL_SLOTS, TRY_FROM_POOL_SLOTS,
    CONSUME_MK_POOL_SLOTS, SPQR_RECV_POOL_SLOTS]
  simp only [nat_max_eq]
  omega

theorem cli_stack_mal_le :
    76368 + cliProtocolOps.callStack + hrmStackMax cliProtocolOps cliStoresSpqrOps ≤ 5242880 := by
  dsimp only [cliProtocolOps, cliStoresSpqrOps, concreteStoresSpqrOps,
    hrmStackMax, otrEncryptStackMax, spqrSendStackMax,
    cliSpqrSendBudgets, cliCallocStack, cliHookStack]
  simp only [nat_max_eq]
  omega

theorem cli_stack_main_le :
    143152 + cliProtocolOps.callStack + hrmStackMax cliProtocolOps cliStoresSpqrOps ≤ 6283264 := by
  dsimp only [cliProtocolOps, cliStoresSpqrOps, concreteStoresSpqrOps,
    hrmStackMax, otrEncryptStackMax, spqrSendStackMax,
    cliSpqrSendBudgets, cliCallocStack, cliHookStack]
  simp only [nat_max_eq]
  omega

theorem cliArchiveCurrBounded_implies {curr : Option ProtoSessionData}
    (h : cliArchiveCurrBounded curr) :
    ArchiveCurrBounded curr ∧
    archiveCurrPhys curr ≤ cliProtocolOps.callPhys ∧
    archiveCurrSlots curr ≤ cliProtocolOps.callSlots := by
  dsimp only [cliProtocolOps]
  cases curr with
  | none =>
    exact ⟨trivial, by simp [archiveCurrPhys], by simp [archiveCurrSlots]⟩
  | some sd =>
    dsimp only [cliArchiveCurrBounded] at h
    have hmax_req : sessionStructureEncodedLen (clearPending sd) ≤ MAX_MALLOC_REQ := by
      unfold MAX_MALLOC_REQ; omega
    have hm_le : Nat.max 1 (sessionStructureEncodedLen (clearPending sd)) ≤ 4300000 := by
      rw [nat_max_eq]; omega
    have hp_m : mallocPhysCost (Nat.max 1 (sessionStructureEncodedLen (clearPending sd))) ≤ 4320499 := by
      unfold mallocPhysCost MMAP_THRESHOLD
      split
      · rw [nat_min_eq]; omega
      · have hp := pageAlignUp_le_add_4095 (Nat.max 1 (sessionStructureEncodedLen (clearPending sd)) + 20)
        omega
    have hp_grow : Nat.max (mallocPhysCost 96) (reallocPhysCost 1872) = 220928 := by
      dsimp only [reallocPhysCost]
      rw [nat_max_eq, mallocPhysCost_tiny (by omega : 96 ≤ 19797),
          mallocPhysCost_tiny (by omega : 1872 ≤ 19797)]; omega
    have hs_m := mallocSlotsCost_le_32 (Nat.max 1 (sessionStructureEncodedLen (clearPending sd)))
    have hs_grow : Nat.max (mallocSlotsCost 96) (reallocSlotsCost 1872) = 36 := by
      dsimp only [reallocSlotsCost]
      rw [nat_max_eq, mallocSlotsCost_small (by omega : 96 < 131052),
          mallocSlotsCost_small (by omega : 1872 < 131052)]; omega
    refine ⟨hmax_req, ?_, ?_⟩
    · dsimp only [archiveCurrPhys]; omega
    · dsimp only [archiveCurrSlots]; omega

theorem cliPromoteMatchingBounded_implies {prev : List (List (BitVec 8))}
    {curr : Option ProtoSessionData} (h : cliPromoteMatchingBounded prev curr) :
    PromoteMatchingBounded prev curr ∧
    promoteMatchLoopPhys curr prev ≤ cliProtocolOps.callPhys ∧
    promoteMatchLoopSlots curr prev ≤ cliProtocolOps.callSlots := by
  obtain ⟨rfl, hcurr⟩ := h
  obtain ⟨harch, _, _⟩ := cliArchiveCurrBounded_implies hcurr
  exact ⟨⟨harch, fun _ hm => nomatch hm⟩,
    by simp [promoteMatchLoopPhys, cliProtocolOps],
    by simp [promoteMatchLoopSlots, cliProtocolOps]⟩

end LibsignalBinary.Proofs.Cli.LinkBudgets
