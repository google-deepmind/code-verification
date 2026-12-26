/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
import ProofLib.Arm64.IPM
import LibsignalBinary.Specifications.Curve25519
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref

/-!
# `libsignal_cli_handshake::initiate` Model, Domain, Budgets, & Stack Layouts (`Cli.HandshakeInitiate0`)

Defines the concrete domain (`handshakeInitDom`, over `FsTree`), pure evaluator
(`handshakeInitEval`), quantitative heap/stack budgets (`handshakeInitPhys`, `handshakeInitSlots`,
`handshakeInitStack`), and shared stack-frame layouts (`InitiateLocals`, `InitiateWakerSlots`) for
`libsignal_cli_handshake::initiate` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate0

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  CodeAtomLoaded RODataAtomLoaded Reaches
  ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepConj_mono_right sepExists_mono
)
open AtomSep.IPM (ptsToUninit_merge ptsTo_reclaim_len)
open CryptoGames.MLKEM (Kyber1024EncapsTerminates)
open AtomSep.ObjLink (LinkPlacement roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng.Pure (MMAP_THRESHOLD mallocPhysCost mallocSlotsCost)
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
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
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
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeInitiateAtom hrm_ctx_coins hrm_ctx_hs_data1
)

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
    (tree : FsTree)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (_lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (bundle : PreKeyBundleData) (tape : List (BitVec 8)) : Prop :=
  let entries := tree.entries
  rName.length ≤ 8180 ∧
  lName.length ≤ 8180 ∧
  bundle.signedPreKeySig.length < 2 ^ 61 ∧
  bundle.kyberPreKeySig.length < 2 ^ 61 ∧
  bundle.kyberPreKeyPublicRaw.length = 1568 ∧
  DirValidRead tree [] chIdOwn idKeyPairFileBytes ∧
  DirValidRead tree [] chIdOwn regIdFileBytes ∧
  DirValidRead tree identitiesDirBytes chIdPeers rName ∧
  DirValidRead tree sessionsDirBytes chSess (addressTextBytes rName rDev) ∧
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

/-! ## 3. `InitiateLocals`, `InitiateWakerSlots`, & Pure BitVec Helpers -/

/-- Immutable `168 = 0xa8`-byte saved argument block at `spF + 0x80 .. spF + 0x128` written once in
`initiate`'s prologue (`+0x002c..+0x0094`) and read throughout `initiate`. -/
@[expose] def InitiateLocals (pl : LinkPlacement) (spF : BitVec 64)
    (remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64) : SepProp :=
  ptsToU64 (spF + 0x80#64) .full 0#64 ∗
  ptsToU32 (spF + 0x88#64) .full 0#32 ∗
  ptsToUninit (spF + 0x8c#64) 4 ∗
  ptsToU64 (spF + 0x90#64) .full remotePtr ∗
  ptsToU64 (spF + 0x98#64) .full localPtr ∗
  ptsToU64 (spF + 0xa0#64) .full sessPtr ∗
  ptsToU64 (spF + 0xa8#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
  ptsToU64 (spF + 0xb0#64) .full idPtr ∗
  ptsToU64 (spF + 0xb8#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToU64 (spF + 0xc0#64) .full bundlePtr ∗
  ptsToU64 (spF + 0xc8#64) .full (spF + 0x1c7f#64) ∗
  ptsToU64 (spF + 0xd0#64) .full remotePtr ∗
  ptsToU64 (spF + 0xd8#64) .full localPtr ∗
  ptsToU64 (spF + 0xe0#64) .full sessPtr ∗
  ptsToU64 (spF + 0xe8#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
  ptsToU64 (spF + 0xf0#64) .full idPtr ∗
  ptsToU64 (spF + 0xf8#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
  ptsToU64 (spF + 0x100#64) .full bundlePtr ∗
  ptsToU64 (spF + 0x108#64) .full 0#64 ∗
  ptsToU32 (spF + 0x110#64) .full 0#32 ∗
  ptsToUninit (spF + 0x114#64) 4 ∗
  ptsToU64 (spF + 0x118#64) .full (spF + 0x1c7f#64) ∗
  ptsToU64 (spF + 0x120#64) .full (bundlePtr + 0x78#64)

/-- Immutable `24`-byte `Waker` / `Context` block at `spF + 0x5d8 .. spF + 0x5f0`. -/
@[expose] def InitiateWakerSlots (pl : LinkPlacement) (spF : BitVec 64) : SepProp :=
  let wvt := pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id
  ptsToU64 (spF + 0x5d8#64) .full wvt ∗
  ptsToU64 (spF + 0x5e0#64) .full wvt ∗
  ptsToU64 (spF + 0x5e8#64) .full 0#64

private theorem merge_u (base : BitVec 64) (a m n c : Nat) (hc : a + m = c := by rfl) :
    (ptsToUninit (base + BitVec.ofNat 64 a) m ∗ ptsToUninit (base + BitVec.ofNat 64 c) n) ⊢
      ptsToUninit (base + BitVec.ofNat 64 a) (m + n) := by
  have hq : base + BitVec.ofNat 64 c = (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 m := by
    subst hc; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hq]; exact ptsToUninit_merge

private theorem u_reclaim4 (p : BitVec 64) (w : BitVec 32) :
    ptsTo p .full (leBytes32 w) ⊢ |==> ptsToUninit p 4 :=
  AtomSep.IPM.ptsTo_reclaim (addr := p) (bs := leBytes32 w)

private theorem u_reclaim8 (p : BitVec 64) (w : BitVec 64) :
    ptsTo p .full (leBytes64 w) ⊢ |==> ptsToUninit p 8 :=
  AtomSep.IPM.ptsTo_reclaim (addr := p) (bs := leBytes64 w)

theorem reclaim_initiateLocals (pl : LinkPlacement) (spF remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64) :
    InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ⊢
      |==> ptsToUninit (spF + 0x80#64) 0xa8 := by
  dsimp only [InitiateLocals, ptsToU64, ptsToU32]
  ipm enter as [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22]
  ipm update u0 consuming [h0] by u_reclaim8 _ _
  ipm update u1 consuming [h1] by u_reclaim4 _ _
  ipm update u3 consuming [h3] by u_reclaim8 _ _
  ipm update u4 consuming [h4] by u_reclaim8 _ _
  ipm update u5 consuming [h5] by u_reclaim8 _ _
  ipm update u6 consuming [h6] by u_reclaim8 _ _
  ipm update u7 consuming [h7] by u_reclaim8 _ _
  ipm update u8 consuming [h8] by u_reclaim8 _ _
  ipm update u9 consuming [h9] by u_reclaim8 _ _
  ipm update u10 consuming [h10] by u_reclaim8 _ _
  ipm update u11 consuming [h11] by u_reclaim8 _ _
  ipm update u12 consuming [h12] by u_reclaim8 _ _
  ipm update u13 consuming [h13] by u_reclaim8 _ _
  ipm update u14 consuming [h14] by u_reclaim8 _ _
  ipm update u15 consuming [h15] by u_reclaim8 _ _
  ipm update u16 consuming [h16] by u_reclaim8 _ _
  ipm update u17 consuming [h17] by u_reclaim8 _ _
  ipm update u18 consuming [h18] by u_reclaim8 _ _
  ipm update u19 consuming [h19] by u_reclaim4 _ _
  ipm update u21 consuming [h21] by u_reclaim8 _ _
  ipm update u22 consuming [h22] by u_reclaim8 _ _
  ipm have u consuming [u0, u1] by merge_u spF 0x80 8 4 0x88
  ipm have u consuming [u, h2] by merge_u spF 0x80 12 4 0x8c
  ipm have u consuming [u, u3] by merge_u spF 0x80 16 8 0x90
  ipm have u consuming [u, u4] by merge_u spF 0x80 24 8 0x98
  ipm have u consuming [u, u5] by merge_u spF 0x80 32 8 0xa0
  ipm have u consuming [u, u6] by merge_u spF 0x80 40 8 0xa8
  ipm have u consuming [u, u7] by merge_u spF 0x80 48 8 0xb0
  ipm have u consuming [u, u8] by merge_u spF 0x80 56 8 0xb8
  ipm have u consuming [u, u9] by merge_u spF 0x80 64 8 0xc0
  ipm have u consuming [u, u10] by merge_u spF 0x80 72 8 0xc8
  ipm have u consuming [u, u11] by merge_u spF 0x80 80 8 0xd0
  ipm have u consuming [u, u12] by merge_u spF 0x80 88 8 0xd8
  ipm have u consuming [u, u13] by merge_u spF 0x80 96 8 0xe0
  ipm have u consuming [u, u14] by merge_u spF 0x80 104 8 0xe8
  ipm have u consuming [u, u15] by merge_u spF 0x80 112 8 0xf0
  ipm have u consuming [u, u16] by merge_u spF 0x80 120 8 0xf8
  ipm have u consuming [u, u17] by merge_u spF 0x80 128 8 0x100
  ipm have u consuming [u, u18] by merge_u spF 0x80 136 8 0x108
  ipm have u consuming [u, u19] by merge_u spF 0x80 144 4 0x110
  ipm have u consuming [u, h20] by merge_u spF 0x80 148 4 0x114
  ipm have u consuming [u, u21] by merge_u spF 0x80 152 8 0x118
  ipm have u consuming [u, u22] by merge_u spF 0x80 160 8 0x120
  ipm update intro; ipm goal exact u

theorem reclaim_wakerSlots (pl : LinkPlacement) (spF : BitVec 64) :
    InitiateWakerSlots pl spF ⊢ |==> ptsToUninit (spF + 0x5d8#64) 24 := by
  dsimp only [InitiateWakerSlots, ptsToU64]
  ipm enter as [h0, h1, h2]
  ipm update u0 consuming [h0] by u_reclaim8 _ _
  ipm update u1 consuming [h1] by u_reclaim8 _ _
  ipm update u2 consuming [h2] by u_reclaim8 _ _
  ipm have u consuming [u0, u1] by merge_u spF 0x5d8 8 8 0x5e0
  ipm have u consuming [u, u2] by merge_u spF 0x5d8 16 8 0x5e8
  ipm update intro; ipm goal exact u

theorem mul24_bv_eq (c : Nat) :
    ((BitVec.ofNat 64 c + (BitVec.ofNat 64 c <<< 1)) <<< 3) = BitVec.ofNat 64 (24 * c) := by
  have h1 : BitVec.ofNat 64 c + (BitVec.ofNat 64 c <<< 1) = BitVec.ofNat 64 (3 * c) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have : 3 * c = c + c * 2 := by omega
    rw [this, Nat.add_mod, Nat.mul_mod]
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have : 24 * c = 3 * c * 8 := by omega
  rw [this, Nat.mul_mod]

theorem ss_cap_ne_neg1 {c : Nat} (hc : c < 2 ^ 63) : BitVec.ofNat 64 c + 1#64 ≠ 0#64 := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  simp [BitVec.toNat_add] at h1
  omega

end LibsignalBinary.Proofs.Cli.HandshakeInitiate0
