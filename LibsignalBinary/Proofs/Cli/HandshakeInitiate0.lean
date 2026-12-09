/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
import LibsignalBinary.Specifications.Curve25519
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_handshake::initiate` Model, Domain, Budgets, & Shared Epilogues (`Cli.HandshakeInitiate0`)

Defines the concrete domain (`handshakeInitDom`), pure evaluator (`handshakeInitEval`),
quantitative heap/stack budgets (`handshakeInitPhys`, `handshakeInitSlots`, `handshakeInitStack`),
and shared stack-frame / `SessionRecord` cleanup / return-epilogue lemmas for
`libsignal_cli_handshake::initiate` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate0

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded RODataAtomLoaded StackBelow Reaches ReachesAt
  emp regsOwn ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  emp_sepConj sepConj_emp sepConj_comm sepConj_assoc
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
  sepImp_mp pers_dup bupd_intro bupd_frame_r
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
)
open CryptoGames.MLKEM (Kyber1024EncapsTerminates)
open AtomSep.ObjLink (LinkPlacement roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost)
open CryptoGames.RFC7748 (x25519Ref x25519Pubkey)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey
)
open CryptoVerification.LibsignalSpqrV1 (MlKem Params)
open LibsignalBinary.Generated.Cli (
  cst8_off48Atom
  lanon_f338034f43cf1bed19add95adef97012_1Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref (x25519Pubkey_length)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word
  RustVecU8Own RustVecU8SliceOwn
  ProtoSessionData
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsState coinsDraw coinsDraw_fst_length coinsFillSym
  coinsFillUninitSpec coins_fill_uninit_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHandshakeInitCodeCtx CliHrmLoadedCtx
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes PreKeyBundleData
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (spqrInitialStateRes)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom
  DirValidRead dirGetOpt idKeyPairFileBytes regIdFileBytes identitiesDirBytes sessionsDirBytes
  dirUpsert evalLoadSession evalPeerIdentity evalGetIdentityKeyPair evalGetLocalRegId
  BoxedFuture16SelfOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeInitiateAtom hrm_ctx_coins hrm_ctx_hs_data1
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  reaches_merge_uninit ptsToU64_pair_eq ofNat64_eq_zero_iff
  SimdCsEq simdCsEq_upd simdCsEq_step
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  dealloc_no_refund_in_hrm_ctx reaches_bind_framed
  reaches_forget_vecHdr24 reaches_forget_vec_data ofNat64_sub_one
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-! ## 1. Pure Helpers, `handshakeInitDom`, `handshakeInitEval`, & Quantitative Budgets -/

theorem hsInitX25519Pubkey_len (s : List (BitVec 8)) : (x25519Pubkey s).length = 32 :=
  x25519Pubkey_length s

/-- Ephemeral X25519 `KeyPair` generated from a 32-byte `coinsDraw` buffer (`KeyPair::generate`). -/
@[expose] def initKeyPairFromRaw32 (raw32 : List (BitVec 8)) (h32 : raw32.length = 32) : KeyPair :=
  let clamped := clampScalar ⟨raw32, h32⟩
  let priv : PrivateKey := ⟨clamped⟩
  let pub : PublicKey := ⟨⟨x25519Pubkey clamped.toList, hsInitX25519Pubkey_len clamped.toList⟩⟩
  ⟨pub, priv⟩

/-- The 32 Kyber1024 encapsulation randomness bytes drawn by 32 consecutive `next_u32`
(`signal_session_coins_fill(_, 4)`) calls starting from `tape1`. -/
@[expose] def initKemCoins (tape1 : List (BitVec 8)) : List (BitVec 8) :=
  (List.range 32).map fun i => (coinsDraw (tape1.drop (4 * i)) 4).1.getD 0 0#8

@[simp] theorem initKemCoins_length (tape1 : List (BitVec 8)) :
    (initKemCoins tape1).length = 32 := by
  simp [initKemCoins]

/-- PQXDH `secrets` buffer (`32` `0xff` bytes ++ `dh1` ++ `dh2` ++ `dh3` ++ `dh4?` ++ `ss`). -/
@[expose] def initBuildSecrets (dh1 dh2 dh3 : List (BitVec 8))
    (dh4Opt : Option (List (BitVec 8))) (ss : List (BitVec 8)) : List (BitVec 8) :=
  List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Opt.getD [] ++ ss

/-- `spqr::Params` passed to `spqr::initial_state` by `initialize_alice_session` (`Direction::A2B`, `V1`). -/
@[expose] def initSpqrParams (pqrKey : List (BitVec 8)) (selfSession : Bool) : Params :=
  { direction := .a2b
    version := .v1
    minVersion := .v1
    authKey := pqrKey
    chainParams :=
      { maxJump := if selfSession then 0xffffffff#32 else 25000#32
        maxOooKeys := 2000#32 } }

/-- Final `ProtoSessionData` constructed by `process_prekey_bundle` on Alice's initiator path. -/
@[expose] def initBuildSessionState (ourIk : IdentityKey) (bundle : PreKeyBundleData)
    (basePub : PublicKey) (sendKp : KeyPair)
    (sendRk : List (BitVec 8)) (recvCk sendCk : ChainKey)
    (pqState kyberCtRaw : List (BitVec 8)) (localRegId : BitVec 32) : ProtoSessionData :=
  { localIdentityPublic := ourIk.serialize
    remoteIdentityPublic := bundle.identityKey.serialize
    rootKey := sendRk
    receiverChains :=
      [{ senderRatchetKey := bundle.signedPreKeyPublic.serialize
         senderRatchetKeyPrivate := []
         messageKeys := []
         chainKey := some (.ofChainKey recvCk) }]
    aliceBaseKey := basePub.serialize
    pqRatchetState := pqState
    senderChain := some
      { senderRatchetKey := sendKp.publicKey.serialize
        senderRatchetKeyPrivate := sendKp.privateKey.bytes.toList
        messageKeys := []
        chainKey := some (.ofChainKey sendCk) }
    pendingPreKey := some
      { baseKey := basePub.serialize
        preKeyId := bundle.preKeyId
        timestamp := 0#64
        signedPreKeyId := bundle.signedPreKeyId }
    pendingKyberPreKey := some
      { ciphertext := 8#8 :: kyberCtRaw
        preKeyId := bundle.kyberPreKeyId }
    sessionVersion := 4#32
    previousCounter := 0#32
    remoteRegistrationId := bundle.registrationId
    localRegistrationId := localRegId }

/-- Concrete domain predicate `handshakeInitDom` for `libsignal_cli_handshake::initiate`. -/
@[expose] def handshakeInitDom
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (_lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (bundle : PreKeyBundleData) (tape : List (BitVec 8)) : Prop :=
  rName.length ≤ 8180 ∧
  lName.length ≤ 8180 ∧
  bundle.signedPreKeySig.length < 2 ^ 61 ∧
  bundle.kyberPreKeySig.length < 2 ^ 61 ∧
  bundle.kyberPreKeyPublicRaw.length = 1568 ∧
  DirValidRead entries [] chIdOwn idKeyPairFileBytes ∧
  DirValidRead entries [] chIdOwn regIdFileBytes ∧
  DirValidRead entries identitiesDirBytes chIdPeers rName ∧
  DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev) ∧
  chIdPeers.length ≤ 64 ∧
  chSess.length ≤ 64 ∧
  (∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
    bs ≠ [] → sops.sessDeserBounded bs) ∧
  (∀ prev curr,
    evalLoadSession sops.sessDec entries chSess rName rDev = some (some (prev, curr)) →
    pops.archiveCurrBounded curr) ∧
  (∀ prev curr ourIk ourIdSk dh4Opt sendRk sendCk pqState localRegId,
    (evalLoadSession sops.sessDec entries chSess rName rDev = some (some (prev, curr)) ∨
     (evalLoadSession sops.sessDec entries chSess rName rDev = some none ∧ prev = [] ∧ curr = none)) →
    evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk) →
    evalGetLocalRegId entries chIdOwn = some localRegId →
    let baseKp := initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)
    let tape1 := tape.drop 32
    let (ctBs, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
    let (rk, ck, pqrKey) := pops.deriveKeys
      (initBuildSecrets (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
        (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
        (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList dh4Opt ssBs)
    let sendKp := initKeyPairFromRaw32 (coinsDraw (tape1.drop 128) 32).1
      (coinsDraw_fst_length (tape1.drop 128) 32)
    pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey = .ok (sendRk, sendCk) →
    spqrInitialStateRes F K (initSpqrParams pqrKey
      (isSameAccountBool ourIk lName bundle.identityKey rName)) = .ok pqState →
    sops.sessSerBounded (pops.promotePrev prev curr)
      (some (initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk
        pqState ctBs localRegId))) ∧
  (pops.allowSampleNttExcuse ∨ Kyber1024EncapsTerminates bundle.kyberPreKeyPublicRaw) ∧
  pops.allowAllocFormat ∧
  pops.allowSetUnack

/-- Concrete pure evaluator `handshakeInitEval` for `libsignal_cli_handshake::initiate`. -/
@[expose] def handshakeInitEval
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (_lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (bundle : PreKeyBundleData) (tape : List (BitVec 8)) :
    HrmEval (DirChanges × DirChanges × DirChanges) :=
  match evalPeerIdentity entries chIdPeers rName with
  | none => .err
  | some peerOpt =>
    let trusted := match peerOpt with | none => true | some known => known == bundle.identityKey
    if !trusted then .err
    else if !pops.sigVerify bundle.identityKey.publicKey
        bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig then .err
    else if !pops.sigVerify bundle.identityKey.publicKey
        (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig then .err
    else
      match evalLoadSession sops.sessDec entries chSess rName rDev with
      | none => .err
      | some sessOpt =>
        let (prev, curr) : List (List (BitVec 8)) × Option ProtoSessionData :=
          match sessOpt with
          | none => ([], none)
          | some (pr, cu) => (pr, cu)
        let baseDraw := coinsDraw tape 32
        let baseKp := initKeyPairFromRaw32 baseDraw.1 (coinsDraw_fst_length tape 32)
        let tape1 := tape.drop 32
        match evalGetIdentityKeyPair entries chIdOwn with
        | none => .err
        | some (ourIk, ourIdSk) =>
          let selfSession := isSameAccountBool ourIk lName bundle.identityKey rName
          let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
          if dh1 == List.replicate 32 0#8 then .err
          else
            let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
            if dh2 == List.replicate 32 0#8 then .err
            else
              let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
              if dh3 == List.replicate 32 0#8 then .err
              else
                let dh4Res : Option (Option (List (BitVec 8))) :=
                  match bundle.preKeyPublic with
                  | none => some none
                  | some opkPk =>
                    let dh4 := (x25519Ref baseKp.privateKey.bytes opkPk.bytes).toList
                    if dh4 == List.replicate 32 0#8 then none else some (some dh4)
                match dh4Res with
                | none => .err
                | some dh4Opt =>
                  if bundle.kyberPreKeyPublicRaw.length != 1568 then .err
                  else
                    let kemCoins := initKemCoins tape1
                    let (ctBs, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw kemCoins
                    let secretsBs := initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs
                    let (rk, ck, pqrKey) := pops.deriveKeys secretsBs
                    let tape2 := tape1.drop 128
                    let sendDraw := coinsDraw tape2 32
                    let sendKp := initKeyPairFromRaw32 sendDraw.1 (coinsDraw_fst_length tape2 32)
                    match pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey with
                    | .error _ => .err
                    | .ok (sendRk, sendCk) =>
                      match spqrInitialStateRes F K (initSpqrParams pqrKey selfSession) with
                      | .error _ => .err
                      | .ok pqState =>
                        match evalGetLocalRegId entries chIdOwn with
                        | none => .err
                        | some localRegId =>
                          let newSd := initBuildSessionState ourIk bundle
                            baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId
                          let chIdPeers' :=
                            dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize
                          match sops.sessEnc (pops.promotePrev prev curr) (some newSd) with
                          | none => .err
                          | some serBs =>
                            let chSess' := dirUpsert chSess (addressTextBytes rName rDev) serBs
                            .ok (chIdOwn, chIdPeers', chSess')

@[simp] theorem handshakeInitEval_isPanic_false
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (bundle : PreKeyBundleData) (tape : List (BitVec 8)) :
    (handshakeInitEval F K pops sops entries rName rDev lName lDev
      chIdOwn chIdPeers chSess bundle tape).isPanic = false := by
  dsimp only [handshakeInitEval]
  repeat' split
  all_goals rfl

/-- Physical-memory budget for `libsignal_cli_handshake::initiate` (`< 20 MB` base + external callees). -/
@[expose] def handshakeInitPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  3500000 + 7 * pops.callPhys + 2 * sops.sessPollPhys + sops.keyPollPhys + 3 * sops.pollPhys

/-- Allocator-slot budget for `libsignal_cli_handshake::initiate` (`< 1000` base + external callees). -/
@[expose] def handshakeInitSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  640 + 7 * pops.callSlots + 2 * sops.sessPollSlots + sops.keyPollSlots + 3 * sops.pollSlots

/-- Stack budget for `libsignal_cli_handshake::initiate` (`7408` B frame + `4352` B max callee + hooks). -/
@[expose] def handshakeInitStack (allocStack freeStack : Nat)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  12000 + allocStack + freeStack + pops.callStack + sops.pollStack

theorem mallocPhysCost_le_of_le_1600 {req : Nat} (hle : req ≤ 1600) :
    mallocPhysCost req ≤ 207872 := by
  unfold mallocPhysCost MMAP_THRESHOLD
  rw [ite_eq_left (by omega)]
  exact Nat.le_trans (Nat.min_le_right _ _) (by omega)

theorem mallocPhysCost_le_of_le_8180 {req : Nat} (hle : req ≤ 8180) :
    mallocPhysCost req ≤ 523712 := by
  unfold mallocPhysCost MMAP_THRESHOLD
  rw [ite_eq_left (by omega)]
  exact Nat.le_trans (Nat.min_le_right _ _) (by omega)

theorem mallocSlotsCost_le_32 (req : Nat) :
    mallocSlotsCost req ≤ 32 := by
  unfold mallocSlotsCost
  split <;> decide

/-! ## 2. Context Projections, `Coins` Drop Wrapper, & Scalar Clamping -/

/-- Internal combined persistent context (`CliHrmLoadedCtx ∗ CliHandshakeInitCodeCtx`) for
`HandshakeInitiate0..2b4`. -/
abbrev CliHandshakeInitLoadedCtx (pl : LinkPlacement) : SepProp :=
  CliHrmLoadedCtx pl ∗ CliHandshakeInitCodeCtx pl

theorem hsInit_ctx_hrm {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) : ctx ⊢ CliHrmLoadedCtx pl :=
  Entails.trans hctx (by unfold CliHandshakeInitLoadedCtx; sep_cancel)

theorem hsInit_ctx_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded handshakeInitiateAtom pl :=
  Entails.trans hctx (by unfold CliHandshakeInitLoadedCtx CliHandshakeInitCodeCtx; sep_cancel)

theorem hrm_ctx_cst8_off48_u64 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr cst8_off48Atom.id) .discarded 0x0000000100000000#64 := by
  have hro : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl :=
    Entails.trans (hrm_ctx_hs_data1 (hsInit_ctx_hrm hctx))
      (by unfold ExtDepsPlacement.CliHandshakeDataCtxPart1; sep_cancel)
  have hbytes : RODataAtomLoaded cst8_off48Atom pl ⊢
      ptsTo (pl.atomAddr cst8_off48Atom.id) .discarded cst8_off48Atom.bytes :=
    roDataAtomLoaded_noRelocs rfl (by decide)
  have heq : cst8_off48Atom.bytes = leBytes64 0x0000000100000000#64 := by decide
  dsimp only [ptsToU64]; rw [← heq]; exact Entails.trans hro hbytes

/-- `AbiSpec` for `signal_session_coins_fill(dst, len)` into `ptsToUninit dstPtr len`, dropping the
consumed prefix slice `ptsTo nextPtr dqTape (tape.take nowLen)`. -/
@[expose] def coinsFillUninitDropSpec (pl : LinkPlacement) (dqTape : Dfrac)
    (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0 = dstPtr ∧ rb.x1.toNat = len ∧ dstPtr.toNat + len ≤ 2 ^ 64⌝ ∗
    ptsToUninit dstPtr len ∗
    CoinsState pl dqTape nextPtr tape
  post := fun _ _ =>
    let nowLen := min tape.length len
    ptsTo dstPtr .full (coinsDraw tape len).1 ∗
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)

#derive_abi_frames coinsFillUninitDropSpec

theorem hrm_coins_fill_uninit_drop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dqTape : Dfrac) (dstPtr nextPtr : BitVec 64) (len : Nat) (tape : List (BitVec 8))
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr coinsFillSym) ctx
      (coinsFillUninitDropSpec pl dqTape dstPtr nextPtr len tape) := by
  have hraw := AbiCallOk.mono_ctx (hrm_ctx_coins (hsInit_ctx_hrm hctx))
    (coins_fill_uninit_sym_ok (onExit := onExit) dqTape dstPtr nextPtr len tape hpl.coins Entails.rfl)
  intro rb cap hsp hcap
  exact Reaches.mono_post
    (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
        dsimp only [coinsFillUninitSpec, coinsFillUninitDropSpec]; sep_cancel)))))
    (hraw rb cap hsp hcap)

theorem clampScalar_toList_eq {raw : List (BitVec 8)} (h32 : raw.length = 32) :
    (clampScalar ⟨raw, h32⟩).toList = clampScalarBytes raw := by
  rcases raw with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp only [List.length_cons, List.length_nil] at h32; try omega
  rfl

theorem reaches_forget_boxed16Self {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {P R : SepProp}
    (futPtr selfPtr : BitVec 64) (st : BitVec 8) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ BoxedFuture16SelfOwn block futPtr selfPtr st ∗ R)
    (hk : futPtr ≠ 0#64 → Reaches onExit pc (ptsToUninit futPtr 16 ∗ block futPtr 16 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [BoxedFuture16SelfOwn]; simp only [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hne, _, _⟩ => ?_
  refine reaches_forget_u64 futPtr selfPtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (futPtr + 8#64) st (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit futPtr 8 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit futPtr 9 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm) (hk hne)

/-! ## 3. `InitiateLocals`, `InitiateWakerSlots`, & Return / `SessionRecord` Epilogues -/

/-- Immutable `168 = 0xa8`-byte saved argument block at `spF + 0x80 .. spF + 0x128` written once in
`initiate`'s prologue (`+0x002c..+0x0094`) and read throughout `initiate`. -/
@[expose] def InitiateLocals (pl : LinkPlacement) (spF : BitVec 64)
    (remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64) : SepProp :=
  ptsToU64 (spF + 0x80#64) .full 0#64 ∗
  ptsToU32 (spF + 0x88#64) .full 0#32 ∗
  ptsToUninit (spF + 0x8c#64) 4 ∗
  ptsTo (spF + 0x90#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) ∗
  ptsTo (spF + 0xa0#64) .full (leBytes64 sessPtr ++ leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
  ptsTo (spF + 0xb0#64) .full (leBytes64 idPtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
  ptsTo (spF + 0xc0#64) .full (leBytes64 bundlePtr ++ leBytes64 (spF + 0x1c7f#64)) ∗
  ptsTo (spF + 0xd0#64) .full (leBytes64 remotePtr ++ leBytes64 localPtr) ∗
  ptsTo (spF + 0xe0#64) .full (leBytes64 sessPtr ++ leBytes64 (pl.atomAddr sessionStoreVtAtom.id)) ∗
  ptsTo (spF + 0xf0#64) .full (leBytes64 idPtr ++ leBytes64 (pl.atomAddr identityStoreVtAtom.id)) ∗
  ptsTo (spF + 0x100#64) .full (leBytes64 bundlePtr ++ leBytes64 0#64) ∗
  ptsToU32 (spF + 0x110#64) .full 0#32 ∗
  ptsToUninit (spF + 0x114#64) 4 ∗
  ptsTo (spF + 0x118#64) .full (leBytes64 (spF + 0x1c7f#64) ++ leBytes64 (bundlePtr + 0x78#64))

/-- Immutable `24`-byte `Waker` / `Context` block at `spF + 0x5d8 .. spF + 0x5f0`. -/
@[expose] def InitiateWakerSlots (pl : LinkPlacement) (spF : BitVec 64) : SepProp :=
  let wvt := pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id
  ptsToU64 (spF + 0x5d8#64) .full wvt ∗
  ptsToU64 (spF + 0x5e0#64) .full wvt ∗
  ptsToU64 (spF + 0x5e8#64) .full 0#64

theorem reaches_forget_initiateLocals {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc spF remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64} {P R : SepProp}
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x80#64) 0xa8 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [InitiateLocals]; simp only [sepConj_assoc]
  refine reaches_forget_u64 (spF + 0x80#64) 0#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x88#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x90#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xa0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xb0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xc0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xd0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xe0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xf0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x100#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x110#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x118#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 8 4 (by decide)
    (by rw [show (spF + 0x80#64) + 8#64 = spF + 0x88#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 12 4 (by decide)
    (by rw [show (spF + 0x80#64) + 12#64 = spF + 0x8c#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 16 16 (by decide)
    (by rw [show (spF + 0x80#64) + 16#64 = spF + 0x90#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 32 16 (by decide)
    (by rw [show (spF + 0x80#64) + 32#64 = spF + 0xa0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 48 16 (by decide)
    (by rw [show (spF + 0x80#64) + 48#64 = spF + 0xb0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 64 16 (by decide)
    (by rw [show (spF + 0x80#64) + 64#64 = spF + 0xc0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 80 16 (by decide)
    (by rw [show (spF + 0x80#64) + 80#64 = spF + 0xd0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 96 16 (by decide)
    (by rw [show (spF + 0x80#64) + 96#64 = spF + 0xe0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 112 16 (by decide)
    (by rw [show (spF + 0x80#64) + 112#64 = spF + 0xf0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 128 16 (by decide)
    (by rw [show (spF + 0x80#64) + 128#64 = spF + 0x100#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 144 4 (by decide)
    (by rw [show (spF + 0x80#64) + 144#64 = spF + 0x110#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 148 4 (by decide)
    (by rw [show (spF + 0x80#64) + 148#64 = spF + 0x114#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x80#64) 152 16 (by decide)
    (by rw [show (spF + 0x80#64) + 152#64 = spF + 0x118#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  exact hk

theorem reaches_forget_wakerSlots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc spF : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ InitiateWakerSlots pl spF ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5d8#64) 24 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [InitiateWakerSlots]; simp only [sepConj_assoc]
  refine reaches_forget_u64 (spF + 0x5d8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x5e0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x5e8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5d8#64) 8 8 (by decide)
    (by rw [show (spF + 0x5d8#64) + 8#64 = spF + 0x5e0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x5d8#64) 16 8 (by decide)
    (by rw [show (spF + 0x5d8#64) + 16#64 = spF + 0x5e8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  exact hk

@[local simp]
private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl

@[local simp]
private theorem word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp

@[local simp]
private theorem word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

set_option maxHeartbeats 400000 in
/-- Unified `+0x0350..+0x037c` epilogue of `initiate`: stores `(x26, x27, x25, x28, x24, x21)`
(`48` B) at `sretPtr`, deallocates the `7408`-byte stack frame, restores `x19..x30`, and applies
`hwand` to produce `Out`. -/
theorem initiate_epilogue_350 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {rb0 rb : MachineRegs} {rem : Nat}
    {sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64}
    {Frame Out : SepProp}
    (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hsimd : SimdCsEq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x26 ∗
      ptsTo (sretPtr + 8#64) .full
        (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++
         leBytes64 rb.x24 ++ leBytes64 rb.x21)) ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x350#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spF + 0x128#64) 0x4b0 ∗
        InitiateWakerSlots pl spF ∗
        ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode : ctx ⊢ CodeAtomLoaded handshakeInitiateAtom pl := hsInit_ctx_code hctx
  have _ := hsp0; have _ := hf_le; have _ := hsret_al; have _ := hsret_48
  intro spF
  refine reaches_forget_initiateLocals (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_wakerSlots (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x80 0xa8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x128 0x4b0 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x5d8 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x5f0 0x16a0 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hsret_split : ptsToUninit sretPtr 48 =
      (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16 ∗ ptsToUninit (sretPtr + 32#64) 16) := by
    rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 32) (by decide),
        ptsToUninit_add (addr := sretPtr + 16#64) (m := 16) (n := 16) (by decide),
        show (sretPtr + 16#64) + 16#64 = sretPtr + 32#64 by bv_omega]
  sep_rw [Entails.of_eq hsret_split]
  have hr : rb = { rb with sp := spF, x19 := sretPtr } := by
    cases rb; dsimp only at hsp hx19 ⊢; rw [hsp, hx19]
  rw [hr]; dsimp only [SavedRegs96, spF]
  sym_steps
  sym_stack_free
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hsimd
  sym_ret
  have hsret_pack :
      (ptsTo sretPtr .full (leBytes64 rb.x26 ++ leBytes64 rb.x27) ∗
        ptsTo (sretPtr + 16#64) .full (leBytes64 rb.x25 ++ leBytes64 rb.x28) ∗
        ptsTo (sretPtr + 32#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x21)) ⊢
      ptsToU64 sretPtr .full rb.x26 ∗
        ptsTo (sretPtr + 8#64) .full
          (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++
           leBytes64 rb.x24 ++ leBytes64 rb.x21) := by
    have p0 := (ptsToU64_pair_eq sretPtr rb.x26 rb.x27).symm
    have a2 := (ptsTo_append (addr := sretPtr + 16#64) (dq := .full)
      (bs1 := leBytes64 rb.x25 ++ leBytes64 rb.x28)
      (bs2 := leBytes64 rb.x24 ++ leBytes64 rb.x21) (by simp)).symm
    rw [show (leBytes64 rb.x25 ++ leBytes64 rb.x28).length = 16 from rfl,
        show (sretPtr + 16#64) + 16#64 = sretPtr + 32#64 by bv_omega] at a2
    have a1 := (ptsTo_append (addr := sretPtr + 8#64) (dq := .full)
      (bs1 := leBytes64 rb.x27)
      (bs2 := (leBytes64 rb.x25 ++ leBytes64 rb.x28) ++ (leBytes64 rb.x24 ++ leBytes64 rb.x21))
      (by simp)).symm
    rw [show (leBytes64 rb.x27).length = 8 from rfl,
        show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega] at a1
    dsimp only [ptsToU64] at p0 ⊢
    refine Entails.of_eq ?_
    rw [p0, sepConj_assoc, a2, a1]
    simp only [List.append_assoc]
  refine Entails.trans ?_ (bupd_intro Out)
  have hdrop_ctx : ∀ P : SepProp, ctx ∗ P ⊢ P := fun P => by sep_frame
  have hsub : ∀ {P A B : SepProp}, (A ⊢ B) → (P ⊢ A ∗ Frame) → (P ⊢ B ∗ Frame) :=
    fun hab hf => Entails.trans hf (sepConj_mono_left Frame hab)
  exact Entails.trans (hdrop_ctx _) (Entails.trans (hsub hsret_pack (by sep_frame)) hwand)

/-! ## 4. `RustVecU8SliceOwn` Deallocation Loop Helpers (`+0x1594..+0x15b8`) -/

theorem mul24_bv_eq (c : Nat) :
    ((BitVec.ofNat 64 c + (BitVec.ofNat 64 c <<< 1)) <<< 3) = BitVec.ofNat 64 (24 * c) := by
  have h : BitVec.ofNat 64 (24 * c) = 24#64 * BitVec.ofNat 64 c := by simp [BitVec.ofNat_mul]
  rw [h]; bv_omega

theorem ss_cap_ne_neg1 {c : Nat} (hc : c < 2 ^ 63) :
    BitVec.ofNat 64 c + 1#64 ≠ 0#64 := by
  intro heq
  have h : BitVec.ofNat 64 c = BitVec.ofNat 64 (2 ^ 64 - 1) := by bv_omega
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)] at ht
  omega

private theorem hs_drop_one_elem_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {spF elemPtr : BitVec 64} {v : List (BitVec 8)}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspF : spF.toNat % 16 = 0) (hrem : m.freeStackNeed ≤ rem)
    (helem : elemPtr.toNat + 24 ≤ 2 ^ 64)
    (hsp : rb.sp = spF) (hx23 : rb.x23 = elemPtr + 8#64) (hsimd : SimdCsEq rb0 rb) :
    ReachesAt onExit (pl.atomAddr handshakeInitiateAtom.id + 0x15a0#64)
      (pl.atomAddr handshakeInitiateAtom.id + 0x1594#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        RustVecU8Own m.Block elemPtr .full v ∗ m.Heap pa sa)
      (∃ₛ r : MachineRegs,
        ⌜r.sp = spF ∧ r.x19 = rb.x19 ∧ r.x20 = rb.x20 ∧ r.x21 = rb.x21 ∧
          r.x22 = rb.x22 ∧ r.x23 = elemPtr + 8#64 ∧ r.x24 = rb.x24 ∧
          r.x25 = rb.x25 ∧ r.x26 = rb.x26 ∧ r.x27 = rb.x27 ∧
          r.x28 = rb.x28 ∧ r.x29 = rb.x29 ∧ SimdCsEq rb0 r⌝ ∗
        regsOwn r ∗ StackBelow spF rem ∗ ptsToUninit elemPtr 24 ∗ m.Heap pa sa) := by
  have hcode : ctx ⊢ CodeAtomLoaded handshakeInitiateAtom pl := hsInit_ctx_code hctx
  have hven := hpl.no_veneers handshakeInitiateAtom.id 0x15b0
  have _ := hspF; have _ := hrem; have _ := helem; have _ := hven
  unfold ReachesAt
  have hr : rb = { rb with sp := spF, x23 := elemPtr + 8#64 } := by
    cases rb; dsimp only at hsp hx23 ⊢; rw [hsp, hx23]
  rw [hr]; dsimp only [RustVecU8Own]
  sym_open_inv as ⟨eCap, eBuf, _, heLe, he63, heNe, heBnd⟩
  have _ := heBnd
  sym_steps to 0x15a4; sym_branch he0
  · have hc0 : eCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp he0
    subst hc0; simp only [↓reduceIte]
    refine reaches_forget_vecHdr24 elemPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rOut; sym_pack_post [rOut]
  · have hc_ne : eCap ≠ 0 := fun h0 => by subst h0; simp at he0
    simp only [hc_ne, ↓reduceIte]; have _ := heNe
    refine reaches_forget_vec_data eBuf eCap v heLe (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x15b0
    sym_call (dealloc_no_refund_in_hrm_ctx m eBuf eCap pa sa hpl hrt hm)
    have hcs := ‹CalleeSavedPreserved _ _›
    sym_steps to 0x1594
    refine reaches_forget_vecHdr24 elemPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rOut; sym_pack_post [rOut]
    exact simdCsEq_upd (simdCsEq_step (simdCsEq_upd hsimd rfl) hcs) rfl

theorem hs_drop_prev_elems_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rb0 : MachineRegs} {rem pa sa : Nat} (spF : BitVec 64)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspF : spF.toNat % 16 = 0) (hrem : m.freeStackNeed ≤ rem) :
    ∀ (rest : List (List (BitVec 8))) (v : List (BitVec 8)) (elemPtr : BitVec 64) (rb : MachineRegs),
      elemPtr.toNat + 24 * (rest.length + 1) ≤ 2 ^ 64 →
      rest.length + 1 < 2 ^ 63 →
      rb.sp = spF → rb.x23 = elemPtr + 8#64 →
      rb.x22 = BitVec.ofNat 64 (rest.length + 1) →
      SimdCsEq rb0 rb →
      ReachesAt onExit (pl.atomAddr handshakeInitiateAtom.id + 0x15a0#64)
        (pl.atomAddr handshakeInitiateAtom.id + 0x15b8#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
          RustVecU8SliceOwn m.Block elemPtr .full (v :: rest) ∗ m.Heap pa sa)
        (∃ₛ r : MachineRegs,
          ⌜r.sp = spF ∧ r.x19 = rb.x19 ∧ r.x20 = rb.x20 ∧ r.x21 = rb.x21 ∧
            r.x24 = rb.x24 ∧ r.x25 = rb.x25 ∧ r.x26 = rb.x26 ∧ r.x27 = rb.x27 ∧
            r.x28 = rb.x28 ∧ r.x29 = rb.x29 ∧ SimdCsEq rb0 r⌝ ∗
          regsOwn r ∗ StackBelow spF rem ∗
          ptsToUninit elemPtr (24 * (rest.length + 1)) ∗ m.Heap pa sa)
  | [], v, elemPtr, rb, hbnd, _, hsp, hx23, hx22, hsimd => by
    have hcode : ctx ⊢ CodeAtomLoaded handshakeInitiateAtom pl := hsInit_ctx_code hctx
    unfold ReachesAt; dsimp only [RustVecU8SliceOwn]
    simp only [List.length_nil, Nat.zero_add, Nat.mul_one, sepConj_emp] at hbnd hx22 ⊢
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (hs_drop_one_elem_err hpl hctx hrt hm hspF hrem hbnd hsp hx23 hsimd) ?_
    sym_open_inv as ⟨r1, hsp1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hsimd1⟩
    have hr1 : r1 = { r1 with sp := spF, x22 := 1#64, x23 := elemPtr + 8#64 } := by
      cases r1; dsimp only at hsp1 h22 hx22 h23 ⊢; rw [hsp1, h22, hx22, h23]
    rw [hr1]
    sym_steps to 0x15b8
    sym_bind_regs rOut
    have hsimdOut : SimdCsEq rb0 rOut := simdCsEq_upd hsimd1 rfl
    sym_pack_post [rOut]
  | v2 :: rest2, v, elemPtr, rb, hbnd, hlt, hsp, hx23, hx22, hsimd => by
    have hcode : ctx ⊢ CodeAtomLoaded handshakeInitiateAtom pl := hsInit_ctx_code hctx
    unfold ReachesAt; dsimp only [RustVecU8SliceOwn]
    have hbnd1 : elemPtr.toNat + 24 ≤ 2 ^ 64 := by simp only [List.length_cons] at hbnd; omega
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (hs_drop_one_elem_err hpl hctx hrt hm hspF hrem hbnd1 hsp hx23 hsimd) ?_
    sym_open_inv as ⟨r1, hsp1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hsimd1⟩
    have hr1 : r1 = ({ r1 with sp := spF, x22 := BitVec.ofNat 64 ((v2 :: rest2).length + 1), x23 := elemPtr + 8#64 }) := by
      cases r1; dsimp only at hsp1 h22 hx22 h23 ⊢; rw [hsp1, h22, hx22, h23]
    rw [hr1]
    sym_steps to 0x159c; sym_branch hbeq
    · exfalso
      have heq := congrArg BitVec.toNat (beq_iff_eq.mp hbeq)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [List.length_cons] at hlt; omega : rest2.length + 1 + 1 < 2 ^ 64)] at heq
      change rest2.length + 1 + 1 = 1 at heq; omega
    · sym_bind_regs rMid
      have hbnd_rest : (elemPtr + 24#64).toNat + 24 * (rest2.length + 1) ≤ 2 ^ 64 := by
        simp only [List.length_cons] at hbnd
        have hadd : (elemPtr + 24#64).toNat = elemPtr.toNat + 24 := by
          rw [BitVec.toNat_add]; change (elemPtr.toNat + 24) % 2 ^ 64 = elemPtr.toNat + 24
          exact Nat.mod_eq_of_lt (by omega)
        omega
      have hlt_rest : rest2.length + 1 < 2 ^ 63 := by simp only [List.length_cons] at hlt; omega
      have hx23_mid : rMid.x23 = (elemPtr + 24#64) + 8#64 := by
        dsimp only [rMid]; bv_omega
      have hx22_mid : rMid.x22 = BitVec.ofNat 64 (rest2.length + 1) := by
        dsimp only [rMid]
        exact ofNat64_sub_one (n := rest2.length + 1 + 1) (by omega)
          (by simp only [List.length_cons] at hlt; omega)
      refine reaches_bind_framed (by dsimp only [RustVecU8SliceOwn]; sep_frame; exact Entails.rfl)
        (hs_drop_prev_elems_err spF hpl hctx hrt hm hspF hrem rest2 v2 (elemPtr + 24#64) rMid
          hbnd_rest hlt_rest rfl hx23_mid hx22_mid (simdCsEq_upd hsimd1 rfl)) ?_
      sym_open_inv as ⟨r2, hsp2, h19_2, h20_2, h21_2, h24_2, h25_2, h26_2, h27_2, h28_2, h29_2, hsimd2⟩
      refine reaches_merge_uninit elemPtr 24 (24 * (rest2.length + 1))
        (by simp only [List.length_cons] at hbnd; omega)
        (by sep_frame; exact Entails.rfl) ?_
      have hmul_eq : 24 + 24 * (rest2.length + 1) = 24 * ((v2 :: rest2).length + 1) := by
        simp only [List.length_cons]; omega
      rw [hmul_eq]
      have h19' : r2.x19 = rb.x19 := h19_2.trans h19
      have h20' : r2.x20 = rb.x20 := h20_2.trans h20
      have h21' : r2.x21 = rb.x21 := h21_2.trans h21
      have h24' : r2.x24 = rb.x24 := h24_2.trans h24
      have h25' : r2.x25 = rb.x25 := h25_2.trans h25
      have h26' : r2.x26 = rb.x26 := h26_2.trans h26
      have h27' : r2.x27 = rb.x27 := h27_2.trans h27
      have h28' : r2.x28 = rb.x28 := h28_2.trans h28
      have h29' : r2.x29 = rb.x29 := h29_2.trans h29
      sym_pack_post [r2]

end LibsignalBinary.Proofs.Cli.HandshakeInitiate0
