/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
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

/-!
# `ratchet::initialize_bob_session` Specification, Pure Soundness, & Divergence Helpers (`Protocol.Pqxdh4a`)

Defines `initializeBobSessionSpec` (`rfl`-identical to `Cli.ExtDepsProtocol3.initializeBobSessionSpec`),
proves pure soundness bridges connecting `pqxdhBobPreDecapsOk` and `pqxdhBobEval` to
`CryptoGames.LibsignalSession.initializeRecipientSession`, and provides `SampleNttStuckPost` `BL`
forwarding helpers for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh4a

open Arm64
open Arm64.Obj (RelocKind)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec Reaches
  regsOwn codeAt ptsToUninit
  sepConj_assoc sepConj_elim_left sepConj_elim_right sepConj_mono_left
  sepExists_elim sepExists_intro sepExists_mono sepExists_sepConj_left
  extract_pers evalPureInstr?_branch_bl decode_branchWord_bl
)
open AtomSep.ObjLink (
  LinkPlacement CodeAtom RelocSite SingleRelocProp
  CodeAtomLoaded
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
open LibsignalBinary.Proofs.Protocol.Placement2 (SampleNttStuckPost)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn KeyPairAt ProtoChainData ProtoSessionData
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (keyToBytes32_bytesToKey32)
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
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (bobPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop := fun _ _ _ _ _ _ _ => True) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = paramsPtr ∧ rb.x1 = ourRatchetKpPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
      (bobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
        Kyber1024DecapsTerminates kpkSec) ∧
      bobPre ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp ∧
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

#derive_abi_frames initializeBobSessionSpec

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

/-! ## 3. `SampleNttStuckPost` Forwarding Helpers -/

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

end LibsignalBinary.Proofs.Protocol.Pqxdh4a
