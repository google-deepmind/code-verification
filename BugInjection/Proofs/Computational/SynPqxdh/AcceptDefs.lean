/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import

/-!
# Image-Free Pure `Pqxdh::accept` Specs for `Synthetic/Bug09` & `Synthetic/Bug10` (`SynPqxdh.AcceptDefs`)

Defines the happy-path precondition predicates (`bug09AcceptPre`, `bug10AcceptPre`), pure
mutated evaluators (`bug09AcceptEval`, `bug09BobEval`, `bug10AcceptEval`, `bug10BobEval`), and
the parameterized `pqxdhAcceptSpecWith` `AbiSpec` shared between the VDec proofs and witnesses.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.SynPqxdh.AcceptDefs

open AtomSep (AbiSpec Dfrac SepProp ptsToUninit pure_sepConj_elim_left pure_sepConj_intro_left)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey SignalProtocolError
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoSessionData RustBoxSliceOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (publicKeyIsCanonicalPure)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (protoSessionNew)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  RecipientParamsOwn pqxdhDeriveKeys pqxdhBobPreDecapsOk
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (PqxdhAcceptResultOwn)

/-! ## 1. `Synthetic/Bug10` (`synthetic-pqxdh-kem-ss-omitted`) Pure Specs -/

/-- Happy-path precondition for `Bug10` `Pqxdh::accept` (`is_canonical = true`, all 3 DHs
non-zero, `ourOpkKp = none`, `0x08`-tagged 1569-byte Kyber1024 ciphertext). -/
@[expose] def bug10AcceptPre
    (_ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) : Prop :=
  publicKeyIsCanonicalPure theirEk = true ∧
  ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ==
    List.replicate 32 0#8) = false ∧
  ((x25519Ref ourIdSk.bytes theirEk.bytes).toList == List.replicate 32 0#8) = false ∧
  ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList == List.replicate 32 0#8) = false ∧
  ourOpkKp = none ∧
  ∃ ctRest, ctBs = 8#8 :: ctRest ∧ ctRest.length = 1568

/-- Mutated `<Pqxdh as Handshake>::accept` evaluator for `Bug10`: omits the decapsulated KEM
shared secret `ss` from `secrets` before calling `HandshakeKeys::derive`. -/
@[expose] def bug10AcceptEval (F : ShaCompress)
    (_kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (_kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  if !publicKeyIsCanonicalPure theirEk then
    .error (.invalidMessage .preKey .decryptionFailed)
  else
    let dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
    if dh1 == List.replicate 32 0#8 then .error .invalidKeyAgreement
    else
      let dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
      if dh2 == List.replicate 32 0#8 then .error .invalidKeyAgreement
      else
        let dh3 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
        if dh3 == List.replicate 32 0#8 then .error .invalidKeyAgreement
        else
          let dh4Res : Except SignalProtocolError (List (BitVec 8)) :=
            match ourOpkKp with
            | none => .ok []
            | some opkKp =>
              let dh4 := (x25519Ref opkKp.privateKey.bytes theirEk.bytes).toList
              if dh4 == List.replicate 32 0#8 then .error .invalidKeyAgreement
              else .ok dh4
          match dh4Res with
          | .error err => .error err
          | .ok dh4Part =>
            match ctBs with
            | [] => .error .noKeyTypeIdentifier
            | b0 :: _ =>
              if b0 != 8#8 then .error (.badKeyType b0)
              else if ctBs.length != 1569 then .error (.badKeyLength ctBs.length)
              else
                let secrets := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Part
                .ok (pqxdhDeriveKeys F secrets)

/-- Mutated `ratchet::initialize_bob_session` evaluator for `Bug10`. -/
@[expose] def bug10BobEval (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (_kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair) :
    Except SignalProtocolError ProtoSessionData :=
  match bug10AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp with
  | .error err => .error err
  | .ok (rk, ck, pqrKey) =>
    let sd0 := protoSessionNew 4#8 ourIk theirIk rk theirEk (spqrInitB2A selfSess pqrKey)
    let newSc : ProtoChainData :=
      { senderRatchetKey := ourRatchetKp.publicKey.serialize
        senderRatchetKeyPrivate := ourRatchetKp.privateKey.bytes.toList
        messageKeys := []
        chainKey := some (.ofChainKey ck) }
    .ok { sd0 with senderChain := some newSc }

theorem bug10AcceptEval_of_pre {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {theirIk : IdentityKey} {theirEk : PublicKey}
    {kpkSec ctBs : List (BitVec 8)} {ourOpkKp : Option KeyPair}
    (hpre : bug10AcceptPre ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp) :
    bug10AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp =
      .ok (pqxdhDeriveKeys F (List.replicate 32 0xff#8 ++
        (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ++
        (x25519Ref ourIdSk.bytes theirEk.bytes).toList ++
        (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList)) := by
  obtain ⟨hcan, h1, h2, h3, hopk, ctRest, hct, hctLen⟩ := hpre
  subst hopk hct
  unfold bug10AcceptEval
  have hlen : (8#8 :: ctRest).length = 1569 := by simp [hctLen]
  simp only [hcan, h1, h2, h3, hlen, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bne_self_eq_false, List.append_nil]

theorem bug10PreDecapsOk_of_pre {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {theirIk : IdentityKey} {theirEk : PublicKey}
    {ctBs : List (BitVec 8)} {ourOpkKp : Option KeyPair}
    (hpre : bug10AcceptPre ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp) :
    pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true := by
  obtain ⟨hcan, h1, h2, h3, hopk, ctRest, hct, hctLen⟩ := hpre
  subst hopk hct
  unfold pqxdhBobPreDecapsOk
  have hlen : (8#8 :: ctRest).length = 1569 := by simp [hctLen]
  simp only [hcan, bne, h1, h2, h3, hlen, Bool.not_false, Bool.true_and,
    List.head?_cons, beq_self_eq_true]

/-! ## 2. `Synthetic/Bug09` (`synthetic-zero-base-key-pqxdh`) Pure Specs -/

/-- Happy-path precondition for `Bug09` `Pqxdh::accept` (no `is_canonical` check; all 3 DHs
non-zero, `ourOpkKp = none`, `0x08`-tagged 1569-byte Kyber1024 ciphertext). -/
@[expose] def bug09AcceptPre
    (_ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) : Prop :=
  ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ==
    List.replicate 32 0#8) = false ∧
  ((x25519Ref ourIdSk.bytes theirEk.bytes).toList == List.replicate 32 0#8) = false ∧
  ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList == List.replicate 32 0#8) = false ∧
  ourOpkKp = none ∧
  ∃ ctRest, ctBs = 8#8 :: ctRest ∧ ctRest.length = 1568

/-- Pre-decapsulation guard for `Bug09` (omits `publicKeyIsCanonicalPure theirEk`). -/
@[expose] def bug09BobPreDecapsOk
    (_ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) : Bool :=
  ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList !=
    List.replicate 32 0#8) &&
  ((x25519Ref ourIdSk.bytes theirEk.bytes).toList != List.replicate 32 0#8) &&
  ((x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList != List.replicate 32 0#8) &&
  (match ourOpkKp with
   | none => true
   | some opkKp =>
     (x25519Ref opkKp.privateKey.bytes theirEk.bytes).toList != List.replicate 32 0#8) &&
  (ctBs.head? == some 8#8) &&
  (ctBs.length == 1569)

/-- Mutated `<Pqxdh as Handshake>::accept` evaluator for `Bug09` on non-zero DH inputs: skips
`is_canonical` validation and derives keys with all 3 (or 4) DHs and the KEM shared secret. -/
@[expose] def bug09AcceptEval (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  let dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
  let dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
  let dh3 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
  let dh4Part :=
    match ourOpkKp with
    | none => []
    | some opkKp => (x25519Ref opkKp.privateKey.bytes theirEk.bytes).toList
  match ctBs with
  | [] => .error .noKeyTypeIdentifier
  | b0 :: ctRest =>
    if b0 != 8#8 then .error (.badKeyType b0)
    else if ctBs.length != 1569 then .error (.badKeyLength ctBs.length)
    else
      let ss := kyberDecaps kpkSec ctRest
      let secrets := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Part ++ ss
      .ok (pqxdhDeriveKeys F secrets)

/-- Mutated `ratchet::initialize_bob_session` evaluator for `Bug09`. -/
@[expose] def bug09BobEval (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (_kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair) :
    Except SignalProtocolError ProtoSessionData :=
  match bug09AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp with
  | .error err => .error err
  | .ok (rk, ck, pqrKey) =>
    let sd0 := protoSessionNew 4#8 ourIk theirIk rk theirEk (spqrInitB2A selfSess pqrKey)
    let newSc : ProtoChainData :=
      { senderRatchetKey := ourRatchetKp.publicKey.serialize
        senderRatchetKeyPrivate := ourRatchetKp.privateKey.bytes.toList
        messageKeys := []
        chainKey := some (.ofChainKey ck) }
    .ok { sd0 with senderChain := some newSc }

theorem bug09AcceptEval_of_pre {F : ShaCompress}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {theirIk : IdentityKey} {theirEk : PublicKey}
    {kpkSec ctBs : List (BitVec 8)} {ourOpkKp : Option KeyPair}
    {ctRest : List (BitVec 8)}
    (hpre : bug09AcceptPre ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp)
    (hct : ctBs = 8#8 :: ctRest) :
    bug09AcceptEval F kyberDecaps ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp =
      .ok (pqxdhDeriveKeys F (List.replicate 32 0xff#8 ++
        (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList ++
        (x25519Ref ourIdSk.bytes theirEk.bytes).toList ++
        (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList ++
        kyberDecaps kpkSec ctRest)) := by
  obtain ⟨_, _, _, hopk, ctRest', hct', hctLen⟩ := hpre
  have hEq : ctRest' = ctRest := by rw [hct] at hct'; exact (List.cons.inj hct').2.symm
  subst hopk hct hEq
  unfold bug09AcceptEval
  have hlen : (8#8 :: ctRest').length = 1569 := by simp [hctLen]
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]

theorem bug09PreDecapsOk_of_pre {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {theirIk : IdentityKey} {theirEk : PublicKey}
    {ctBs : List (BitVec 8)} {ourOpkKp : Option KeyPair}
    (hpre : bug09AcceptPre ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp) :
    bug09BobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true := by
  obtain ⟨h1, h2, h3, hopk, ctRest, hct, hctLen⟩ := hpre
  subst hopk hct
  unfold bug09BobPreDecapsOk
  have hlen : (8#8 :: ctRest).length = 1569 := by simp [hctLen]
  simp only [bne, h1, h2, h3, hlen, Bool.not_false, Bool.true_and,
    List.head?_cons, beq_self_eq_true]

/-! ## 3. Parameterized `<Pqxdh as Handshake>::accept` `AbiSpec` -/

/-- Parameterized `AbiSpec` for `<Pqxdh as Handshake>::accept` supporting a custom
precondition `acceptPre`, pre-decaps guard `acceptPreDecapsOk`, and pure evaluator `acceptEval`. -/
@[expose] def pqxdhAcceptSpecWith
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (acceptPre : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Prop)
    (acceptPreDecapsOk : IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → Option KeyPair → Bool)
    (acceptEval : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (sretPtr paramsPtr ctBoxPtr : BitVec 64) (dqP dqCt : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = paramsPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
      acceptPre ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp ∧
      (acceptPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
        Kyber1024DecapsTerminates kpkSec) ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 104 ∗
    RecipientParamsOwn block paramsPtr ctBoxPtr dqP
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
    RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PqxdhAcceptResultOwn block sretPtr .full
        (acceptEval ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp) ∗
      RecipientParamsOwn block paramsPtr ctBoxPtr dqP
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
      RustBoxSliceOwn block ctBoxPtr dqCt ctBs ∗
      heap pa sa

#derive_abi_frames pqxdhAcceptSpecWith

end BugInjection.Proofs.Computational.SynPqxdh.AcceptDefs
