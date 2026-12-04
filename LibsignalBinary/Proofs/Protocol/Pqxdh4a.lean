/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.Protocol.CodecsPksm2a

/-!
# `ratchet::initialize_bob_session` Specification, Pure Soundness, & Error Epilogue (`Protocol.Pqxdh4a`)

Defines `initializeBobSessionSpec` (`rfl`-identical to `Cli.ExtDepsProtocol3.initializeBobSessionSpec`),
proves pure soundness bridges connecting `pqxdhBobPreDecapsOk` and `pqxdhBobEval` to
`CryptoGames.LibsignalSession.initializeRecipientSession`, and verifies the shared stack epilogue
(`+0x238..+0x254`), `SampleNttStuckPost` `BL` forwarding helpers, and the `Pqxdh::accept` `Err`
branch (`+0x38..+0x70`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh4a

open Arm64
open Arm64.Obj (RelocKind)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec Reaches
  StackBelow regsOwn codeAt emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc sepConj_elim_left sepConj_elim_right sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro sepExists_mono sepExists_sepConj_left
  sepImp_mp extract_pers pers_dup
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
  evalPureInstr?_branch_bl decode_branchWord_bl
)
open Carbon.ObjLink (
  LinkPlacement CodeAtom ObjDataAtom RelocSite SingleRelocProp
  CodeAtomLoaded RODataAtomLoaded
  relocSiteAt isStandaloneRelocOffset singleRelocRealizesWord
  singleRelocRealizesWord_iff branchInRangeBV_iff
  isStandaloneRelocOffset_of_kind codeAtomLoaded_word_singleReloc
)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (
  ShaCompress Spqr PublicKey PrivateKey KeyPair IdentityKey ChainKey
  SessionState SignalProtocolError initializeRecipientSession
)
open CryptoGames.LibsignalSessionApi (Session)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolSessionCtx ProtocolRatchetPqxdhCtx ro_alias_cst16_off480
)
open LibsignalBinary.Proofs.Protocol.Placement2 (SampleNttStuckPost)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustBoxSliceOwn KeyPairAt
  ProtoChainData ProtoSessionData SignalProtocolErrorOwn SignalProtocolErrorValOwn
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (keyToBytes32_bytesToKey32)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (reloc_speVal_and_ne_neg2)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_mat_uninit reaches_forget_ptsTo reaches_merge_uninit SimdCsEq
)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  protoSessionNew sessionStateNewPhysNeed sessionStateNewSlotsNeed
)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (
  sessionStateWithSenderChainPhysNeed sessionStateWithSenderChainSlotsNeed
  sessionStateWithSenderChainStackNeed
)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  RecipientParamsOwn SessionStructureResultOwn
  pqxdhDeriveKeys_lengths pqxdhBobPreDecapsOk pqxdhAcceptEval pqxdhBobEval
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  initializeBobSessionAtom PqxdhAcceptResultOwn
)
open LibsignalBinary.Generated.Protocol (
  cst16_off200Atom cst16_off470Atom cst16_off480Atom cst16_off490Atom
)

/-! ## 1. Resource Budgets & `initializeBobSessionSpec` (`rfl`-Identical to `Cli.ExtDepsProtocol3`) -/

/-- Post-`accept` physical-memory budget of `initialize_bob_session`:
`1572864` (`spqr::initial_state`) + `sessionStateNewPhysNeed` + `sessionStateWithSenderChainPhysNeed`. -/
@[expose] def initBobPostAcceptPhysNeed : Nat :=
  1572864 + sessionStateNewPhysNeed + sessionStateWithSenderChainPhysNeed

/-- Post-`accept` VA-slot budget of `initialize_bob_session`:
`384` (`spqr::initial_state`) + `sessionStateNewSlotsNeed` + `sessionStateWithSenderChainSlotsNeed`. -/
@[expose] def initBobPostAcceptSlotsNeed : Nat :=
  384 + sessionStateNewSlotsNeed + sessionStateWithSenderChainSlotsNeed

/-- Post-`accept` callee stack headroom of `initialize_bob_session`. -/
@[expose] def initBobPostAcceptSubStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  Nat.max (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed)
    (sessionStateWithSenderChainStackNeed m)

/-- Terminating `AbiSpec` for
`ratchet::initialize_bob_session(params @ x0, ourRatchetKp @ x1, sret @ x8 : 344 B)`
(`rfl`-identical to `Cli.ExtDepsProtocol3.initializeBobSessionSpec`). -/
@[expose] def initializeBobSessionSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (bobPreDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (bobEval : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Option KeyPair → Bool → KeyPair →
      Except SignalProtocolError ProtoSessionData)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = paramsPtr ∧ rb.x1 = ourRatchetKpPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
      (bobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
        Kyber1024DecapsTerminates kpkSec) ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 344 ∗
    RecipientParamsOwn block paramsPtr ctBoxPtr dqP
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
    RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
    KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      SessionStructureResultOwn block sretPtr .full
        (bobEval ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess ourRatchetKp) ∗
      RecipientParamsOwn block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
      KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗
      heap pa sa

@[simp] theorem initializeBobSessionSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (bobPreDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (bobEval : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Option KeyPair → Bool → KeyPair →
      Except SignalProtocolError ProtoSessionData)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (pa sa pn sln sn : Nat) :
    (initializeBobSessionSpec heap block bobPreDecapsOk bobEval sretPtr paramsPtr ctBoxPtr
      ourRatchetKpPtr dqP dqCt dqRkp ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
      ourOpkKp selfSess ourRatchetKp pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem initializeBobSessionSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (bobPreDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (bobEval : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Option KeyPair → Bool → KeyPair →
      Except SignalProtocolError ProtoSessionData)
    (sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair)
    (pa sa pn sln sn : Nat) :
    (initializeBobSessionSpec heap block bobPreDecapsOk bobEval sretPtr paramsPtr ctBoxPtr
      ourRatchetKpPtr dqP dqCt dqRkp ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
      ourOpkKp selfSess ourRatchetKp pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Pure Soundness Lemmas (`pqxdhBobPreDecapsOk`, `pqxdhAcceptEval`, & `pqxdhBobEval`) -/

attribute [local irreducible] CryptoGames.RFC7748.x25519Ref

private theorem pqxdhCtCheck_eq {α : Type} (okVal : List (BitVec 8) → α)
    (ctBs : List (BitVec 8)) :
    (match ctBs with
     | [] => Except.error SignalProtocolError.noKeyTypeIdentifier
     | b0 :: ctRest =>
       if b0 != 8#8 then .error (.badKeyType b0)
       else if ctBs.length != 1569 then .error (.badKeyLength ctBs.length)
       else .ok (okVal ctRest)).isOk =
      ((ctBs.head? == some 8#8) && (ctBs.length == 1569)) := by
  cases ctBs with
  | nil => rfl
  | cons b0 ctRest =>
    dsimp only [List.head?_cons]
    have hopt : (some b0 == some 8#8) = (b0 == 8#8) := rfl
    rw [hopt]
    generalize (b0 :: ctRest).length = n
    by_cases hb : b0 = 8#8
    · subst hb
      have hb1 : (8#8 != 8#8) = false := rfl
      have hb2 : (8#8 == 8#8) = true := rfl
      rw [hb1, hb2]
      by_cases hn : n = 1569
      · subst hn; rfl
      · have hn1 : (n != 1569) = true := bne_iff_ne.mpr hn
        have hn2 : (n == 1569) = false := beq_false_of_ne hn
        rw [hn1, hn2]; rfl
    · have hb1 : (b0 != 8#8) = true := bne_iff_ne.mpr hb
      have hb2 : (b0 == 8#8) = false := beq_false_of_ne hb
      rw [hb1, hb2]; rfl

/-- `pqxdhAcceptEval` succeeds iff `pqxdhBobPreDecapsOk` is `true`. -/
theorem pqxdhAcceptEval_isOk_eq_preDecapsOk (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) :
    (pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp).isOk =
      pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp := by
  unfold pqxdhAcceptEval pqxdhBobPreDecapsOk
  dsimp only
  generalize List.replicate 32 0#8 = z32
  generalize (CryptoGames.RFC7748.x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList = dh1
  generalize (CryptoGames.RFC7748.x25519Ref ourIdSk.bytes theirEk.bytes).toList = dh2
  generalize (CryptoGames.RFC7748.x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList = dh3
  cases DefsSpecsHkdf.publicKeyIsCanonicalPure theirEk
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    cases h1 : (dh1 == z32)
    · simp only [bne, h1, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      cases h2 : (dh2 == z32)
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        cases h3 : (dh3 == z32)
        · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
          cases ourOpkKp with
          | none =>
            dsimp only [Bool.true_and]
            exact pqxdhCtCheck_eq _ ctBs
          | some opkKp =>
            dsimp only
            generalize (CryptoGames.RFC7748.x25519Ref opkKp.privateKey.bytes theirEk.bytes).toList = dh4
            cases h4 : (dh4 == z32)
            · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
              exact pqxdhCtCheck_eq _ ctBs
            · simp only []; rfl
        · simp only []; rfl
      · simp only []; rfl
    · simp only [bne, h1]; rfl

/-- `pqxdhBobEval` succeeds iff `pqxdhBobPreDecapsOk` is `true`. -/
theorem pqxdhBobEval_isOk_eq_preDecapsOk (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair) :
    (pqxdhBobEval F kyberDecaps spqrInitB2A ourIk ourIdSk ourSpkKp theirIk theirEk
      kpkPub kpkSec ctBs ourOpkKp selfSess ourRatchetKp).isOk =
      pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp := by
  unfold pqxdhBobEval
  rw [← pqxdhAcceptEval_isOk_eq_preDecapsOk F kyberDecaps ourIk ourIdSk ourSpkKp
    theirIk theirEk kpkSec ctBs ourOpkKp]
  cases pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp <;> rfl

/-- Output key-length and initial chain-index invariants of `pqxdhAcceptEval`. -/
theorem pqxdhAcceptEval_ok_lengths {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {theirIk : IdentityKey} {theirEk : PublicKey}
    {kpkSec ctBs : List (BitVec 8)} {ourOpkKp : Option KeyPair}
    {rk : List (BitVec 8)} {ck : ChainKey} {pqrKey : List (BitVec 8)}
    (hok : pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp =
      .ok (rk, ck, pqrKey)) :
    rk.length = 32 ∧ ck.index = 0#32 ∧ pqrKey.length = 32 := by
  unfold pqxdhAcceptEval at hok
  dsimp only at hok
  split at hok; · cases hok
  split at hok; · cases hok
  split at hok; · cases hok
  split at hok; · cases hok
  cases ourOpkKp with
  | none =>
    cases ctBs with
    | nil => cases hok
    | cons b0 ctRest =>
      dsimp only at hok
      split at hok; · cases hok
      split at hok; · cases hok
      cases hok
      exact pqxdhDeriveKeys_lengths F _
  | some opkKp =>
    dsimp only at hok
    split at hok
    · cases hok
    · cases ctBs with
      | nil => cases hok
      | cons b0 ctRest =>
        dsimp only at hok
        split at hok; · cases hok
        split at hok; · cases hok
        cases hok
        exact pqxdhDeriveKeys_lengths F _

/-- General functional equivalence of `pqxdhBobEval` (`selfSess = false`) and
`CryptoGames.LibsignalSession.initializeRecipientSession` wrapped in `ProtoSessionData.ofSession`. -/
theorem pqxdhBobEval_ok_eq_ofSession {PQC : Type}
    (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (spqr : Spqr (List (BitVec 8)) PQC)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (ourRatchetKp : KeyPair)
    {rk : List (BitVec 8)} {ck : ChainKey} {pqrKey : List (BitVec 8)}
    (hacc : pqxdhAcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp =
      .ok (rk, ck, pqrKey))
    (hspqr : spqrInitB2A false pqrKey = spqr.init .b2a (bytesToKey32 pqrKey)) :
    let st0 : SessionState (List (BitVec 8)) :=
      initializeRecipientSession spqr ourIk theirIk ourRatchetKp
        (bytesToKey32 rk) ck.key (bytesToKey32 pqrKey)
    let sess0 : Session (List (BitVec 8)) :=
      { state := st0
        pendingPreKey := none
        pendingKyberPreKey := none
        localRegistrationId := 0#32
        remoteRegistrationId := 0#32
        aliceBaseKey := theirEk.serialize }
    pqxdhBobEval F kyberDecaps spqrInitB2A ourIk ourIdSk ourSpkKp theirIk theirEk
      kpkPub kpkSec ctBs ourOpkKp false ourRatchetKp =
      .ok (ProtoSessionData.ofSession sess0) := by
  obtain ⟨hrk32, hckIdx, _⟩ := pqxdhAcceptEval_ok_lengths hacc
  have hrk_rt : CryptoGames.HMAC.keyToBytes32 (bytesToKey32 rk) = rk :=
    keyToBytes32_bytesToKey32 hrk32
  have hck_eq : ({ key := ck.key, index := 0 } : ChainKey) = ck := by
    cases ck; subst hckIdx; rfl
  dsimp only
  unfold pqxdhBobEval
  rw [hacc]
  dsimp only [ProtoSessionData.ofSession, initializeRecipientSession,
    SessionState.new, SessionState.setSenderChain, protoSessionNew,
    ProtoChainData.ofSenderChain, Option.map, Option.getD, List.map]
  rw [hspqr, hrk_rt, hck_eq]
  rfl

/-! ## 3. Stack Frame, `.rodata`, `SampleNttStuckPost` Forwarding, & `Err` Epilogue -/

/-- `96`-byte callee-saved register spill block at `[sp + 672 .. sp + 768]` (`sp = rb0.sp - 768`). -/
@[expose] def BobSavedRegs (sp : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (sp + 672#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp + 688#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (sp + 704#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (sp + 720#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (sp + 736#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (sp + 752#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

theorem reaches_merge_uninit' {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (m n mn : Nat) (hmn : m + n = mn)
    (hperm : P ⊢ (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ∗ Frame)
    (hk : Reaches onExit pc (ptsToUninit addr mn ∗ Frame) post)
    (hbnd : mn ≤ 2 ^ 64 := by decide) :
    Reaches onExit pc P post := by
  subst hmn
  exact reaches_merge_uninit addr m n hbnd hperm hk

private theorem extract_ro16 (a : ObjDataAtom) (pl : LinkPlacement)
    (hsz : a.size = 16 := by decide)
    (hblen : a.bytes.length = 16 := by decide)
    (hrel : a.relocs = [] := by rfl) :
    RODataAtomLoaded a pl ⊢
      ⌜(pl.atomAddr a.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr a.id) .discarded a.bytes := by
  have hpure : RODataAtomLoaded a pl ⊢ ⌜(pl.atomAddr a.id).toNat + 16 ≤ 2 ^ 64⌝ :=
    Entails.trans (roDataAtomLoaded_bounds a pl)
      (by rw [← Carbon.sepConj_emp ⌜_⌝]
          exact pure_sepConj_elim_left fun ⟨_, hb⟩ => by
            rw [pure_eq_emp (by omega)]; exact Entails.rfl)
  have hbnd := Carbon.assert_pure_left hpure
  have hpts : RODataAtomLoaded a pl ⊢ ptsTo (pl.atomAddr a.id) .discarded a.bytes :=
    roDataAtomLoaded_noRelocs (atom := a) (pl := pl) hrel (by omega)
  exact Entails.trans hbnd (sepConj_mono_right _ hpts)

theorem intro_ro_cst470 {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr cst16_off470Atom.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr cst16_off470Atom.id) .discarded cst16_off470Atom.bytes) := by
  have hro : ctx ⊢ RODataAtomLoaded cst16_off470Atom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  exact Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro (extract_ro16 cst16_off470Atom pl)))

theorem intro_ro_cst480_490 {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr cst16_off480Atom.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr cst16_off480Atom.id) .discarded cst16_off480Atom.bytes) ∗
      (⌜(pl.atomAddr cst16_off490Atom.id).toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr cst16_off490Atom.id) .discarded cst16_off490Atom.bytes) := by
  have hro200 : ctx ⊢ RODataAtomLoaded cst16_off200Atom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel)
  have hro480 : ctx ⊢ RODataAtomLoaded cst16_off480Atom pl :=
    Entails.trans hro200 (ro_alias_cst16_off480 hpl)
  have hro490 : ctx ⊢ RODataAtomLoaded cst16_off490Atom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hc1 := Entails.trans hro480 (extract_ro16 cst16_off480Atom pl)
  have hc2 := Entails.trans hro490 (extract_ro16 cst16_off490Atom pl)
  refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx ?_)
  exact Entails.trans (Entails.of_eq (pers_dup ctx))
    (Carbon.sepConj_mono hc1 hc2)

/-- Absorbs any separation-logic `Frame` into the trailing existential `R` of `SampleNttStuckPost`. -/
theorem sampleNttStuckPost_absorb_frame (pl : LinkPlacement) (Frame : SepProp) (pc' : BitVec 64) :
    (SampleNttStuckPost pl pc' ∗ Frame) ⊢ SampleNttStuckPost pl pc' := by
  unfold SampleNttStuckPost
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro rb
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro dq
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro R
  refine Entails.trans ?_ (sepExists_intro _ rb)
  refine Entails.trans ?_ (sepExists_intro _ dq)
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ (R ∗ Frame))
  sep_perm

/-- Single-instruction `BL` entry rule on a non-veneered `.call26` relocation (`r.addend = 0`),
stepping from `pc = pl.atomAddr atom.id + off` to `pl.targetBase r.target`. -/
theorem step_atom_call26_enter {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hkind : r.kind = RelocKind.call26 := by decide)
    (hadd : r.addend = 0 := by decide)
    (hndef : pl.isUndefWeakTarget r.target = false := by decide)
    (hven : pl.veneerAt atom.id off = none)
    (hw0 : (word32OfBytesLE atom.bytes off) &&& 0xfc000000#32 = 0x94000000#32 := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hcont : Reaches onExit (pl.targetBase r.target)
      (ctx ∗ regsOwn { rb with x30 := (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 } ∗ R)
      post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ R) post := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  let entry := pl.targetBase r.target
  have hstand : isStandaloneRelocOffset atom off = true :=
    isStandaloneRelocOffset_of_kind hrel
      (by rw [hkind]; decide) (by rw [hkind]; decide)
      (by rw [hkind]; decide) (by rw [hkind]; decide)
      (by rw [hkind]; decide) (by rw [hkind]; decide)
  have hword : ctx ⊢
      ∃ₛ wElf,
        ⌜SingleRelocProp atom.id pl pc off (word32OfBytesLE atom.bytes off) wElf r ∧
          pc.toNat % 4 = 0⌝ ∗ codeAt pc (leBytes32 wElf) :=
    Entails.trans hctx (codeAtomLoaded_word_singleReloc hrel hstand halign_atom)
  have hdup : (ctx ∗ regsOwn rb ∗ R) ⊢
      ∃ₛ wElf,
        ⌜SingleRelocProp atom.id pl pc off (word32OfBytesLE atom.bytes off) wElf r ∧
          pc.toNat % 4 = 0⌝ ∗
        ((codeAt pc (leBytes32 wElf) ∗ ctx) ∗ regsOwn rb ∗ R) := by
    have hc := extract_pers (Entails.trans (sepConj_elim_left ctx (regsOwn rb ∗ R)) hword)
    refine Entails.trans hc ?_
    rw [sepExists_sepConj_left]
    refine sepExists_mono fun wElf => ?_
    rw [sepConj_assoc, ← sepConj_assoc (codeAt pc (leBytes32 wElf)) ctx (regsOwn rb ∗ R)]
    exact Entails.rfl
  refine Reaches.mono_pre hdup
    (Reaches.exists_left fun wElf => Reaches.pure_left fun ⟨hprop, hal⟩ => ?_)
  have hsr :
      singleRelocRealizesWord atom.id pl pc off (word32OfBytesLE atom.bytes off) wElf r = true :=
    (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hprop
  have hres0 : pl.resolveTarget r.target r.addend = entry := by
    simp [LinkPlacement.resolveTarget, hadd, entry]
  simp only [singleRelocRealizesWord, hkind, hndef, hven, hres0, Bool.false_eq_true, ↓reduceIte,
    Option.getD_none, Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq] at hsr
  rcases hsr with ⟨hrange, rfl⟩
  refine Reaches.step_pure_in_ctx
    (ctx := codeAt pc (leBytes32 (Arm64.Obj.branchWord (word32OfBytesLE atom.bytes off) pc entry)) ∗
      ctx)
    (sepConj_elim_left _ ctx) hal (decode_branchWord_bl hw0 hrange)
    (evalPureInstr?_branch_bl pc entry rb) ?_
  exact Reaches.mono_pre (sepConj_mono_left _ (sepConj_elim_right _ ctx)) hcont

/-- Shared epilogue (`+0x238 .. +0x254`) of `initialize_bob_session`: restores `x19..x30`,
reclaims the `768`-byte stack frame, and returns to `rb0.x30`. -/
theorem init_bob_epilogue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {rEnd : MachineRegs}
    (rb0 : MachineRegs) (subStack : Nat)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 768 ≤ rb0.sp.toNat)
    (hpre : P ⊢ ctx ∗ regsOwn rEnd ∗ StackBelow (rb0.sp - 768#64) subStack ∗
      ptsToUninit (rb0.sp - 768#64) 672 ∗ BobSavedRegs (rb0.sp - 768#64) rb0 ∗ R)
    (hr_sp : rEnd.sp = rb0.sp - 768#64)
    (hsimd : SimdCsEq rb0 rEnd) :
    Reaches onExit (pl.atomAddr initializeBobSessionAtom.id + 0x238#64) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (768 + subStack) ∗ R) := by
  refine Reaches.mono_pre hpre ?_
  have hcode : ctx ⊢ CodeAtomLoaded initializeBobSessionAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hsp_lt := rb0.sp.isLt
  dsimp only [BobSavedRegs]
  have hr_eq : rEnd = { rEnd with sp := rb0.sp - 768#64 } := by
    cases rEnd; subst hr_sp; rfl
  rw [hr_eq]; clear hr_eq
  sym_steps to 0x254
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 672#64) 16
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 688#64) 16
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 704#64) 16
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 720#64) 16
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 736#64) 16
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 752#64) 16
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit' (rb0.sp - 768#64) 672 16 688 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 768#64) 688 16 704 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 768#64) 704 16 720 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 768#64) 720 16 736 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 768#64) 736 16 752 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 768#64) 752 16 768 rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_stack_free
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hsimd
  sym_ret

private theorem split_bytes48_3q (bs : List (BitVec 8)) (h : bs.length = 48) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++
         (leBytes128 (word128OfBytesLE bs 16) ++
          leBytes128 (word128OfBytesLE bs 32)) := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega),
      Carbon.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega),
      Carbon.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 32) (by omega)]
  have ht32 : (bs.drop 32).take 16 = bs.drop 32 := List.take_of_length_le (by simp [h])
  have h16 := (List.take_append_drop 16 bs).symm
  have h32 := (List.take_append_drop 16 (bs.drop 16)).symm
  rw [List.drop_drop, show 16 + 16 = 32 from rfl, ← ht32] at h32
  rw [List.drop_zero, ← h32, ← h16]

set_option maxHeartbeats 400000 in
/-- `Pqxdh::accept` `Err(err)` propagation (`+0x38 .. +0x70` -> `+0x238 .. +0x254`):
writes `vecNoneNicheWord` at `sretPtr`, relocates the `48`-byte `SignalProtocolErrorOwn` payload to
`sretPtr + 8`, materializes `288` trailing bytes, and exits via `init_bob_epilogue_ok`. -/
theorem init_bob_err_branch_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {r38 : MachineRegs}
    (block : BitVec 64 → Nat → SepProp)
    (rb0 : MachineRegs) (sretPtr : BitVec 64) (err : SignalProtocolError)
    (subStack : Nat)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 768 ≤ rb0.sp.toNat)
    (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hpre : P ⊢ ctx ∗ regsOwn r38 ∗ StackBelow (rb0.sp - 768#64) subStack ∗
      ptsToUninit (rb0.sp - 768#64) 280 ∗
      PqxdhAcceptResultOwn block ((rb0.sp - 768#64) + 0x118#64) .full (.error err) ∗
      ptsToUninit ((rb0.sp - 768#64) + 384#64) 288 ∗
      BobSavedRegs (rb0.sp - 768#64) rb0 ∗
      ptsToUninit sretPtr 344 ∗ R)
    (hr_sp : r38.sp = rb0.sp - 768#64)
    (hr19 : r38.x19 = sretPtr)
    (hr27 : r38.x27 = (rb0.sp - 768#64) + 0x118#64)
    (hsimd : SimdCsEq rb0 r38) :
    Reaches onExit (pl.atomAddr initializeBobSessionAtom.id + 0x38#64) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (768 + subStack) ∗
        (SessionStructureResultOwn block sretPtr .full (.error err) ∗ R)) := by
  refine Reaches.mono_pre hpre ?_
  have hcode : ctx ⊢ CodeAtomLoaded initializeBobSessionAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hsp_lt := rb0.sp.isLt
  dsimp only [PqxdhAcceptResultOwn, SignalProtocolErrorOwn]
  sym_open_inv as ⟨pad4, tail48, rv, hacc104, hpad4, htail48, hmatch⟩
  have hreloc := reloc_speVal_and_ne_neg2 block rv
    (((rb0.sp - 768#64) + 0x118#64) + 8#64) (sretPtr + 8#64) (by bv_omega)
  refine Reaches.mono_pre (by sep_rw [hreloc]; exact Entails.rfl) ?_
  sym_open_inv as ⟨speBs, hspe48, _⟩
  have hsplit_spe :
      ptsTo (((rb0.sp - 768#64) + 0x118#64) + 8#64) .full speBs =
        (ptsTo (((rb0.sp - 768#64) + 0x118#64) + 8#64) .full
            (leBytes128 (word128OfBytesLE speBs 0)) ∗
          ptsTo (((rb0.sp - 768#64) + 0x118#64) + 24#64) .full
            (leBytes128 (word128OfBytesLE speBs 16)) ∗
          ptsTo (((rb0.sp - 768#64) + 0x118#64) + 40#64) .full
            (leBytes128 (word128OfBytesLE speBs 32))) := by
    conv_lhs => rw [split_bytes48_3q speBs hspe48]
    rw [ptsTo_append (by simp [Carbon.Pure.leBytes128_length]),
        show (leBytes128 (word128OfBytesLE speBs 0)).length = 16 by
          simp [Carbon.Pure.leBytes128_length],
        ptsTo_append (by simp [Carbon.Pure.leBytes128_length]),
        show (leBytes128 (word128OfBytesLE speBs 16)).length = 16 by
          simp [Carbon.Pure.leBytes128_length],
        show (((rb0.sp - 768#64) + 0x118#64) + 8#64) + BitVec.ofNat 64 16 =
          ((rb0.sp - 768#64) + 0x118#64) + 24#64 by bv_omega,
        show (((rb0.sp - 768#64) + 0x118#64) + 24#64) + BitVec.ofNat 64 16 =
          ((rb0.sp - 768#64) + 0x118#64) + 40#64 by bv_omega]
  rw [hsplit_spe]
  refine Pqxdh2.reaches_split_uninit (rb0.sp - 768#64) 4 276 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine Pqxdh2.reaches_split_uninit ((rb0.sp - 768#64) + 4#64) 16 260 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine Pqxdh2.reaches_split_uninit ((rb0.sp - 768#64) + 20#64) 16 244 (by decide)
    (by rw [show ((rb0.sp - 768#64) + 4#64) + BitVec.ofNat 64 16 =
          (rb0.sp - 768#64) + 20#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine Pqxdh2.reaches_split_uninit ((rb0.sp - 768#64) + 36#64) 16 228 (by decide)
    (by rw [show ((rb0.sp - 768#64) + 20#64) + BitVec.ofNat 64 16 =
          (rb0.sp - 768#64) + 36#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine Pqxdh2.reaches_split_uninit sretPtr 8 336 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine Pqxdh2.reaches_split_uninit (sretPtr + 8#64) 16 320 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  refine Pqxdh2.reaches_split_uninit (sretPtr + 24#64) 16 304 (by decide)
    (by rw [show (sretPtr + 8#64) + BitVec.ofNat 64 16 = sretPtr + 24#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine Pqxdh2.reaches_split_uninit (sretPtr + 40#64) 16 288 (by decide)
    (by rw [show (sretPtr + 24#64) + BitVec.ofNat 64 16 = sretPtr + 40#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  have hr_eq : r38 =
      { r38 with sp := rb0.sp - 768#64, x19 := sretPtr,
                 x27 := (rb0.sp - 768#64) + 0x118#64 } := by
    cases r38; subst hr_sp hr19 hr27; rfl
  rw [hr_eq]; clear hr_eq
  dsimp only [ptsToU32]
  sym_steps to 0x238
  refine reaches_mat_uninit (sretPtr + 0x38#64) 288
    (by rw [show (sretPtr + 40#64) + BitVec.ofNat 64 16 = sretPtr + 0x38#64 by bv_omega]
        sep_frame; exact Entails.rfl) fun tail288 htail288 => ?_
  have hpack_sret :
      (ptsTo sretPtr .full (leBytes64 0xffffffffffffffff#64) ∗
        ptsTo (sretPtr + 8#64) .full (leBytes128 (word128OfBytesLE speBs 0)) ∗
        ptsTo (sretPtr + 24#64) .full (leBytes128 (word128OfBytesLE speBs 16)) ∗
        ptsTo (sretPtr + 40#64) .full (leBytes128 (word128OfBytesLE speBs 32)) ∗
        (ptsTo (sretPtr + 8#64) .full speBs -∗ SignalProtocolErrorValOwn block (sretPtr + 8#64) .full rv) ∗
        ptsTo (sretPtr + 0x38#64) .full tail288) ⊢
      SessionStructureResultOwn block sretPtr .full (.error err) := by
    have hmerge48 :
        (ptsTo (sretPtr + 8#64) .full (leBytes128 (word128OfBytesLE speBs 0)) ∗
          ptsTo (sretPtr + 24#64) .full (leBytes128 (word128OfBytesLE speBs 16)) ∗
          ptsTo (sretPtr + 40#64) .full (leBytes128 (word128OfBytesLE speBs 32))) =
        ptsTo (sretPtr + 8#64) .full speBs := by
      conv_rhs => rw [split_bytes48_3q speBs hspe48]
      rw [ptsTo_append (by simp [Carbon.Pure.leBytes128_length]),
          show (leBytes128 (word128OfBytesLE speBs 0)).length = 16 by
            simp [Carbon.Pure.leBytes128_length],
          ptsTo_append (by simp [Carbon.Pure.leBytes128_length]),
          show (leBytes128 (word128OfBytesLE speBs 16)).length = 16 by
            simp [Carbon.Pure.leBytes128_length],
          show (sretPtr + 8#64) + BitVec.ofNat 64 16 = sretPtr + 24#64 by bv_omega,
          show (sretPtr + 24#64) + BitVec.ofNat 64 16 = sretPtr + 40#64 by bv_omega]
    dsimp only [SessionStructureResultOwn, SignalProtocolErrorOwn, ptsToU64, vecNoneNicheWord]
    refine Entails.trans ?_ (sepExists_intro _ tail288)
    rw [pure_eq_emp ⟨hsret344, htail288⟩, Carbon.emp_sepConj]
    have hwand :
        (ptsTo (sretPtr + 8#64) .full speBs ∗
          (ptsTo (sretPtr + 8#64) .full speBs -∗
            SignalProtocolErrorValOwn block (sretPtr + 8#64) .full rv)) ⊢
        SignalProtocolErrorOwn block (sretPtr + 8#64) .full err := by
      refine Entails.trans (Entails.of_eq (Carbon.sepConj_comm _ _)) ?_
      refine Entails.trans (sepImp_mp _ _) ?_
      refine Entails.trans ?_ (sepExists_intro _ rv)
      rw [pure_eq_emp hmatch, Carbon.emp_sepConj]
      exact Entails.rfl
    have hstep1 :
        (ptsTo sretPtr .full (leBytes64 0xffffffffffffffff#64) ∗
          ptsTo (sretPtr + 8#64) .full (leBytes128 (word128OfBytesLE speBs 0)) ∗
          ptsTo (sretPtr + 24#64) .full (leBytes128 (word128OfBytesLE speBs 16)) ∗
          ptsTo (sretPtr + 40#64) .full (leBytes128 (word128OfBytesLE speBs 32)) ∗
          (ptsTo (sretPtr + 8#64) .full speBs -∗
            SignalProtocolErrorValOwn block (sretPtr + 8#64) .full rv) ∗
          ptsTo (sretPtr + 0x38#64) .full tail288) ⊢
        ptsTo sretPtr .full (leBytes64 0xffffffffffffffff#64) ∗
          (ptsTo (sretPtr + 8#64) .full speBs ∗
            (ptsTo (sretPtr + 8#64) .full speBs -∗
              SignalProtocolErrorValOwn block (sretPtr + 8#64) .full rv)) ∗
          ptsTo (sretPtr + 0x38#64) .full tail288 := by
      rw [← hmerge48]; sep_perm
    refine Entails.trans hstep1 ?_
    sep_rw [hwand]
    dsimp only [SignalProtocolErrorOwn]
    sep_perm
  refine Reaches.mono_pre (by sep_rw [hpack_sret]; exact Entails.rfl) ?_
  -- Reclaim stack `[sp .. sp + 672]` and enter `init_bob_epilogue_ok`
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 4#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 20#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 36#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 768#64) + 0x118#64) 4
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (((rb0.sp - 768#64) + 0x118#64) + 4#64) 4
    (by sep_frame; exact Entails.rfl) hpad4 ?_
  refine reaches_forget_ptsTo (((rb0.sp - 768#64) + 0x118#64) + 8#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo (((rb0.sp - 768#64) + 0x118#64) + 24#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo (((rb0.sp - 768#64) + 0x118#64) + 40#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [Carbon.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo (((rb0.sp - 768#64) + 0x118#64) + 0x38#64) 48
    (by sep_frame; exact Entails.rfl) htail48 ?_
  refine reaches_merge_uninit' (rb0.sp - 768#64) 4 16 20 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 768#64) 20 16 36 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 768#64) 36 16 52 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 768#64) 52 228 280 rfl
    (by rw [show (rb0.sp - 768#64) + BitVec.ofNat 64 52 =
          ((rb0.sp - 768#64) + 36#64) + BitVec.ofNat 64 16 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 768#64) 280 4 284 rfl
    (by rw [show (rb0.sp - 768#64) + BitVec.ofNat 64 280 =
          (rb0.sp - 768#64) + 0x118#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 768#64) 284 4 288 rfl
    (by rw [show (rb0.sp - 768#64) + BitVec.ofNat 64 284 =
          ((rb0.sp - 768#64) + 0x118#64) + 4#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 768#64) 288 16 304 rfl
    (by rw [show (rb0.sp - 768#64) + BitVec.ofNat 64 288 =
          ((rb0.sp - 768#64) + 0x118#64) + 8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 768#64) 304 16 320 rfl
    (by rw [show (rb0.sp - 768#64) + BitVec.ofNat 64 304 =
          ((rb0.sp - 768#64) + 0x118#64) + 24#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 768#64) 320 16 336 rfl
    (by rw [show (rb0.sp - 768#64) + BitVec.ofNat 64 320 =
          ((rb0.sp - 768#64) + 0x118#64) + 40#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 768#64) 336 48 384 rfl
    (by rw [show (rb0.sp - 768#64) + BitVec.ofNat 64 336 =
          ((rb0.sp - 768#64) + 0x118#64) + 0x38#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit' (rb0.sp - 768#64) 384 288 672 rfl
    (by rw [show (rb0.sp - 768#64) + BitVec.ofNat 64 384 =
          (rb0.sp - 768#64) + 384#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rEnd
  refine init_bob_epilogue_ok (rEnd := rEnd) rb0 subStack hrat hsp0 hsp_bound ?_ rfl
    (by obtain ⟨h8, h9, h10, h11, h12, h13, h14, h15⟩ := hsimd
        exact ⟨h8, h9, h10, h11, h12, h13, h14, h15⟩)
  sep_frame

end LibsignalBinary.Proofs.Protocol.Pqxdh4a
