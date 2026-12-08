/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPureLaws -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExec -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits -- proof-setup: allow-public-import
public import Computational.Specifications.LibsignalCli.RealUnreachedPrims
import BugInjection.Proofs.Computational.SynPqxdh.KyberRow0Dec
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberDefs
import LibsignalBinary.Proofs.SpqrV1.InitFacts
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Pow8
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims

/-!
# Shared Image-Free Concrete Witness Foundation (`SynPqxdh.CommonWitness`)

Provides the shared `Symbolic`-free concrete PQXDH witness building blocks for `Natural/Bug01`,
`Synthetic/Bug09`, and `Synthetic/Bug10`:
1. Forced-`Nat` RFC 7748 X25519 evaluator (`x25519Fast`, `x25519Fast_eq`) and algebraic non-zero
   DH lemma (`realCrypto_x25519_ne_zero`).
2. Pre-certified Kyber-1024 keypair (`compKyberPk`, `compKyberSk`) with 3-block `SampleNTT`
   termination certificates (`synKyberPk_encaps_terminates`, `synKyberSk_decaps_terminates`)
   and exact encaps/decaps equations (`synKyber_encaps_eq`, `synKyber_decaps_eq`).
3. Concrete parties (`synMeA`, `synMeB`, `synKB`, `synTInit`, `synBundleB`, `synStA0`, `synStB0`)
   with `PqxdhPartyInSpecDomain` proofs (`synStA0_in_domain`, `synStB0_in_domain`).
4. Certified concrete X25519 public keys and DH secrets (`synDh1Lit`, `synDh2Lit`, `synDh3Lit`),
   bit-255 non-canonical variant `synEkABug09Vec`, and `spqrV1Init_a2b_ak_slice`.
5. Shared pre-key receive & ratchet witness helpers (`acceptKeys_of`, `recvPrekeyState_of`,
   `pqRecvPrekeyModel_of`, `defaultHrmModelOps_decPrekeyDom`, `defaultHrmModelOps_decPrekeyEval`,
   `cliRunDom_recvPrekey_of`, `cliRunEval_recvPrekey_err`, `cliRunEval_recvPrekey_ok`,
   `exec_trFromSessionState`, `evalDhRatchetStep_of`, `evalDhRatchetStep_congr`,
   `consumeMessageKey_zero_eq`, `handshakeDecPrekeyEval_ok_of`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.SynPqxdh.CommonWitness

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (bytesOfString)
open VerifiedLibraries.Common (
  p25519 fpAdd fpSub fpMul fpSq fpInv modPowLoop natToLeBytes leBytesToNat
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.MLKEM (
  Kyber1024EncapsTerminates Kyber1024DecapsTerminates
  Shake128MatrixTerminates Shake128SeedTerminates
  parseRej12Candidates shake128FirstBlocks
)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (
  MontProjPoint a24 decodeU255 montDiffAddAndDouble montLadderLoop
  x25519 x25519Basepoint x25519Dh x25519EncPt x25519EncT x25519Ladder
  x25519PubFromSecretRef x25519Pubkey x25519Ref
)
open CryptoGames.LibsignalSession (IdentityKey PublicKey ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator MlKem PqRatchetState PqRatchetStatePB ProtoAuthenticator
  V1State VersionNegotiationPB initInner pbToPqRatchetState spqrDeps
  spqrV1Init spqrV1Init_eq
)
open CryptoVerification.E2E (
  LocalIdentity PreKeyBundleFields ResponderPreKeySecrets UnreachedPqxdhPrimitives
  djbKey honestBundle initiateKemCoins initiateTapeLen keyPairOf kyberKey
  modelPrims ofU8 pqxdhSpqrSession realUnreachedPrims toU8 u8Vec vecU8
)
open CryptoVerification.SignalSession (
  PqKyberKey PqParty PqSignedKey PqxdhPartyInSpecDomain
  fileCapBytes partyAddress realCrypto realPEParams realPqxdhPrims
)
open CryptoGames.LibsignalSM.Proofs.Correctness (
  KeyPair_generate_publicKey dh_base_ne_zero encT_injective
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (
  x25519Dh_inj x25519Dh_zero x25519RealizesDh_realCrypto
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (
  realScalarAdd_len realXeddsaSign_correct
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (publicKeyIsCanonicalPure)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  arrayGetDFast_eq keccakAbsorbFast keccakAbsorbFast_eq
  keccakSqueezeBlocksFast keccakSqueezeBlocksFast_eq
  leBytesFast leBytesFast_length withForcedNat withForcedNat_eq
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs (parseRej12CandidatesFast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (
  compKyberCt0 compKyberCt0_length compKyberE0 compKyberPk compKyberPk_length
  compKyberSk compKyberSs0 compKyberSs0_length
)
open BugInjection.Proofs.Computational.SynPqxdh.KyberRow0Dec (synKyber_row0_enc_dec)

/-! ## 1. Forced-`Nat` RFC 7748 X25519 Evaluator & Non-Zero DH Lemma -/

@[expose] def modPowLoopFast : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m, acc => acc % m
  | fuel + 1, base, exp, m, acc =>
    if exp == 0 then acc % m
    else
      withForcedNat (if exp % 2 == 1 then (acc * base) % m else acc) fun acc' =>
      withForcedNat ((base * base) % m) fun base' =>
      withForcedNat (exp / 2) fun exp' =>
      modPowLoopFast fuel base' exp' m acc'

private theorem modPowLoopFast_eq :
    ∀ (fuel base exp m acc : Nat),
      modPowLoopFast fuel base exp m acc = modPowLoop fuel base exp m acc
  | 0, _, _, _, _ => rfl
  | fuel + 1, base, exp, m, acc => by
    simp only [modPowLoopFast, modPowLoop]
    split
    · rfl
    · simp only [withForcedNat_eq, modPowLoopFast_eq fuel]

@[expose] def fpInvFast (a : Nat) : Nat :=
  modPowLoopFast 256 (a % p25519) (p25519 - 2) p25519 1

private theorem fpInvFast_eq (a : Nat) : fpInvFast a = fpInv a :=
  modPowLoopFast_eq 256 (a % p25519) (p25519 - 2) p25519 1

@[expose] def montDiffAddAndDoubleFast (u1 : Nat) (P Q : MontProjPoint) :
    MontProjPoint × MontProjPoint :=
  withForcedNat (fpAdd P.U P.W) fun A =>
  withForcedNat (fpSq A) fun AA =>
  withForcedNat (fpSub P.U P.W) fun B =>
  withForcedNat (fpSq B) fun BB =>
  withForcedNat (fpSub AA BB) fun E =>
  withForcedNat (fpAdd Q.U Q.W) fun C =>
  withForcedNat (fpSub Q.U Q.W) fun D =>
  withForcedNat (fpMul D A) fun DA =>
  withForcedNat (fpMul C B) fun CB =>
  withForcedNat (fpMul AA BB) fun U2 =>
  withForcedNat (fpMul E (fpAdd AA (fpMul a24 E))) fun W2 =>
  withForcedNat (fpSq (fpAdd DA CB)) fun U3 =>
  withForcedNat (fpMul u1 (fpSq (fpSub DA CB))) fun W3 =>
  (⟨U2, W2⟩, ⟨U3, W3⟩)

private theorem montDiffAddAndDoubleFast_eq (u1 : Nat) (P Q : MontProjPoint) :
    montDiffAddAndDoubleFast u1 P Q = montDiffAddAndDouble u1 P Q := by
  unfold montDiffAddAndDoubleFast montDiffAddAndDouble
  simp only [withForcedNat_eq]

@[expose] def montLadderLoopFast :
    Nat → Nat → Nat → MontProjPoint → MontProjPoint → MontProjPoint
  | 0, _, _, x0, _ => x0
  | fuel + 1, k, u1, x0, x1 =>
    withForcedNat ((k / (2 ^ fuel)) % 2) fun bit =>
    let (p0, p1) := if bit == 1 then (x1, x0) else (x0, x1)
    let (q0, q1) := montDiffAddAndDoubleFast u1 p0 p1
    let (x0', x1') := if bit == 1 then (q1, q0) else (q0, q1)
    montLadderLoopFast fuel k u1 x0' x1'

private theorem montLadderLoopFast_eq :
    ∀ (fuel k u1 : Nat) (x0 x1 : MontProjPoint),
      montLadderLoopFast fuel k u1 x0 x1 = montLadderLoop fuel k u1 x0 x1
  | 0, _, _, _, _ => rfl
  | fuel + 1, k, u1, x0, x1 => by
    simp only [montLadderLoopFast, montLadderLoop, withForcedNat_eq,
      montDiffAddAndDoubleFast_eq, montLadderLoopFast_eq fuel]

@[expose] def x25519LadderFast (k u : Nat) : Nat :=
  withForcedNat (u % p25519) fun u1 =>
  let res := montLadderLoopFast 255 k u1 ⟨1, 0⟩ ⟨u1, 1⟩
  withForcedNat (fpInvFast res.W) fun wInv =>
  fpMul res.U wInv

private theorem x25519LadderFast_eq (k u : Nat) :
    x25519LadderFast k u = x25519Ladder k u := by
  unfold x25519LadderFast x25519Ladder
  simp only [withForcedNat_eq, montLadderLoopFast_eq, fpInvFast_eq]

@[expose] def x25519Fast (scalar uBytes : List (BitVec 8)) : List (BitVec 8) :=
  natToLeBytes 32 (x25519LadderFast (VerifiedLibraries.Common.clampScalar scalar) (decodeU255 uBytes))

theorem x25519Fast_eq (scalar uBytes : List (BitVec 8)) :
    x25519Fast scalar uBytes = x25519 scalar uBytes := by
  unfold x25519Fast x25519
  rw [x25519LadderFast_eq]

theorem realCrypto_x25519_ne_zero (a b : List.Vector (BitVec 8) 32) :
    realPEParams.C.X (clampScalar a) (realPEParams.C.pubKey (clampScalar b)) ≠
      List.Vector.replicate 32 0#8 := by
  intro heq
  let kA := CryptoGames.HKDF.bytesToKey32 (clampScalar a).toList
  let kB := CryptoGames.HKDF.bytesToKey32 b.toList
  have hkb_rt : ∀ bs : List (BitVec 8), bs.length = 32 →
      keyToBytes32 (CryptoGames.HKDF.bytesToKey32 bs) = bs :=
    fun _ hbs => LibsignalBinary.Proofs.Cli.MainBridge5.keyToBytes32_bytesToKey32 hbs
  have hkv (v : List.Vector (BitVec 8) 32) :
      CryptoGames.Ratchet.keyToBytesVec32 (CryptoGames.HKDF.bytesToKey32 v.toList) = v :=
    List.Vector.eq _ _ (hkb_rt v.toList v.2)
  have hX := x25519RealizesDh_realCrypto
  have hpub : realPEParams.C.pubKey (clampScalar b) =
      (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := by
    have h1 := KeyPair_generate_publicKey hX kB
    change (⟨realPEParams.C.pubKey (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 kB))⟩ :
      PublicKey) = _ at h1
    rw [hkv b] at h1
    exact congrArg PublicKey.bytes h1
  have hdh : realPEParams.C.X (clampScalar a) (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes =
      (x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base))).bytes := by
    have h2 := hX.1.hook kA (x25519Dh.dh kB x25519Dh.base)
    have hvec32 (v : List.Vector (BitVec 8) 32) :
        CryptoGames.Ratchet.LibsignalInst.vec32 v.toList = v := by
      apply List.Vector.eq; apply List.ext_getElem
      · simp [CryptoGames.Ratchet.LibsignalInst.vec32]
      · intro i hi1 hi2; simp [CryptoGames.Ratchet.LibsignalInst.vec32]
    have hka : CryptoGames.Ratchet.LibsignalInst.vec32 (keyToBytes32 kA) = clampScalar a := by
      rw [hkb_rt (clampScalar a).toList (clampScalar a).2]; exact hvec32 (clampScalar a)
    have hkb_vec : CryptoGames.Ratchet.LibsignalInst.vec32
        (x25519EncPt (x25519Dh.dh kB x25519Dh.base)) =
        (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := hvec32 _
    apply List.Vector.eq
    rw [← hka, ← hkb_vec, h2]; rfl
  rw [hpub, hdh] at heq
  have hzero : x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base)) = x25519EncT 0 :=
    congrArg PublicKey.mk heq
  have h0 := encT_injective hX hzero
  rw [← x25519Dh_zero kA] at h0
  exact dh_base_ne_zero hX kB (x25519Dh_inj kA h0)

/-! ## 2. Pre-Certified Kyber-1024 Keypair & 3-Block `SampleNTT` Termination -/

theorem compKyberSk_length : compKyberSk.length = 3168 := by
  simp [compKyberSk, leBytesFast_length]

theorem compKyberE0_length : compKyberE0.length = 32 :=
  leBytesFast_length 32 _

@[expose] def synKyberPkVec : List.Vector (BitVec 8) 1568 :=
  ⟨compKyberPk, compKyberPk_length⟩

@[expose] def synKyberSkVec : List.Vector (BitVec 8) 3168 :=
  ⟨compKyberSk, compKyberSk_length⟩

@[expose] def synKyberE0Vec : List.Vector (BitVec 8) 32 :=
  ⟨compKyberE0, compKyberE0_length⟩

@[expose] def synKyberCt0Vec : List.Vector (BitVec 8) 1568 :=
  ⟨compKyberCt0, compKyberCt0_length⟩

@[expose] def synKyberSs0Vec : List.Vector (BitVec 8) 32 :=
  ⟨compKyberSs0, compKyberSs0_length⟩

private def synKyberRhoLit : List (BitVec 8) :=
  leBytesFast 32 0x089f6a44a4192619751ad2bfbd97786f69f870782bc1437a1c5432910070899f

private def check3BlocksTerm (seed34 : List (BitVec 8)) : Bool :=
  let s0 := keccakAbsorbFast 21 0x1f#8 seed34
  let bs := keccakSqueezeBlocksFast 21 3 s0
  decide (256 ≤ (parseRej12CandidatesFast bs).length)

private theorem synKyberPk_rho_eq :
    (compKyberPk.drop 1536).take 32 = synKyberRhoLit := by rfl_kernel

private theorem synKyberSk_rho_eq :
    (compKyberSk.drop 3072).take 32 = synKyberRhoLit := by rfl_kernel

private theorem synKyber_mat_3blk_ok :
    (List.range 4).all (fun i =>
      (List.range 4).all (fun j =>
        check3BlocksTerm (synKyberRhoLit ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j]))) = true := by
  rfl_kernel

private theorem parseRej12CandidatesFast_eq (bs : List (BitVec 8)) :
    parseRej12CandidatesFast bs = parseRej12Candidates bs := by
  unfold parseRej12Candidates
  have hsz : bs.toArray.size = bs.length := rfl
  have hg (i : Nat) : bs.toArray.getD i 0#8 = bs.getD i 0#8 :=
    (arrayGetDFast_eq bs.toArray i 0#8).symm
  simp only [hsz, hg]
  suffices ∀ n (xs : List (BitVec 8)), xs.length = n →
      parseRej12CandidatesFast xs =
        ((List.range (xs.length / 3)).map fun t =>
          let b0 := (xs.getD (3 * t) 0#8).toNat
          let b1 := (xs.getD (3 * t + 1) 0#8).toNat
          let b2 := (xs.getD (3 * t + 2) 0#8).toNat
          let d1 := b0 + 256 * (b1 % 16)
          let d2 := (b1 / 16) + 16 * b2
          (if d1 < CryptoGames.MLKEM.mlkemQ then [d1] else []) ++
            (if d2 < CryptoGames.MLKEM.mlkemQ then [d2] else [])).flatten from
    this bs.length bs rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs hlen
    rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩
    · simp [parseRej12CandidatesFast]
    · simp [parseRej12CandidatesFast]
    · simp [parseRej12CandidatesFast]
    · have hdiv : (b0 :: b1 :: b2 :: rest).length / 3 = rest.length / 3 + 1 := by
        simp; omega
      simp only [parseRej12CandidatesFast, hdiv, List.range_succ_eq_map, List.map_cons,
        List.flatten_cons, List.map_map, List.append_assoc]
      congr 2
      rw [ih rest.length (by simp at hlen; omega) rest rfl]
      congr 1

private theorem check3BlocksTerm_sound {seed34 : List (BitVec 8)}
    (h : check3BlocksTerm seed34 = true) :
    Shake128SeedTerminates seed34 := by
  unfold check3BlocksTerm at h
  rw [decide_eq_true_eq, parseRej12CandidatesFast_eq] at h
  have hsq : keccakSqueezeBlocksFast 21 3 (keccakAbsorbFast 21 0x1f#8 seed34) =
      shake128FirstBlocks seed34 3 := by
    unfold shake128FirstBlocks
    rw [← keccakAbsorbFast_eq, ← keccakSqueezeBlocksFast_eq 21 3]
  rw [hsq] at h
  exact ⟨0, h⟩

private theorem synKyberRho_matrix_terminates :
    Shake128MatrixTerminates synKyberRhoLit 4 := by
  intro i j hi hj
  have hrow := List.all_eq_true.mp synKyber_mat_3blk_ok i (List.mem_range.mpr hi)
  have hent := List.all_eq_true.mp hrow j (List.mem_range.mpr hj)
  have htake : synKyberRhoLit.take 32 = synKyberRhoLit := by rfl_kernel
  rw [htake]
  exact check3BlocksTerm_sound hent

theorem synKyberPk_encaps_terminates : Kyber1024EncapsTerminates compKyberPk := by
  unfold Kyber1024EncapsTerminates
  rw [synKyberPk_rho_eq]
  exact synKyberRho_matrix_terminates

theorem synKyberSk_decaps_terminates : Kyber1024DecapsTerminates compKyberSk := by
  unfold Kyber1024DecapsTerminates
  rw [synKyberSk_rho_eq]
  exact synKyberRho_matrix_terminates

theorem synKyber_encaps_eq :
    realPEParams.Q.encaps synKyberPkVec synKyberE0Vec = (synKyberCt0Vec, synKyberSs0Vec) := by
  change CryptoGames.MLKEM.kyber1024EncapsVec synKyberPkVec synKyberE0Vec = _
  have h := synKyber_row0_enc_dec.1
  apply Prod.ext <;> apply List.Vector.eq
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem synKyber_decaps_eq :
    realPEParams.Q.decaps synKyberSkVec synKyberCt0Vec = synKyberSs0Vec := by
  change CryptoGames.MLKEM.kyber1024DecapsVec synKyberSkVec synKyberCt0Vec = _
  apply List.Vector.eq
  exact synKyber_row0_enc_dec.2

/-! ## 3. Concrete Witness Parties, Tape, Bundle, & `PqxdhPartyInSpecDomain` -/

private theorem realXeddsaSign_len64 (sk m r : List UInt8) :
    (CryptoGames.XEdDSA.realXeddsaSign sk m r).length = 64 := by
  have hcomp : ∀ pt, (CryptoGames.XEdDSA.realXeddsaPrims.compress pt).length = 32 := fun pt => by
    change ((VerifiedLibraries.Common.encodeEd pt).map UInt8.ofBitVec).length = 32
    simp [VerifiedLibraries.Common.encodeEd, VerifiedLibraries.Common.natToLeBytes]
  have hadd : ∀ a b, (CryptoGames.XEdDSA.realXeddsaPrims.scalarAdd a b).length = 32 :=
    realScalarAdd_len
  unfold CryptoGames.XEdDSA.realXeddsaSign; dsimp only; simp [hcomp, hadd]

private theorem vecU8_u8Vec_of_len {n : Nat} {bs : List UInt8} (h : bs.length = n) :
    vecU8 (u8Vec n bs) = bs := by
  have hlen : (ofU8 bs).length = n := by simp [h]
  simp [vecU8, u8Vec, CryptoVerification.E2E.fitVec, List.Vector.toList, hlen]

theorem vecU8_realXeddsaSignVec (sk : List.Vector (BitVec 8) 32) (m : List (BitVec 8))
    (r : List.Vector (BitVec 8) 64) :
    vecU8 (CryptoGames.XEdDSA.realXeddsaSignVec sk m r) =
      CryptoGames.XEdDSA.realXeddsaSign (vecU8 sk) (toU8 m) (vecU8 r) :=
  vecU8_u8Vec_of_len (realXeddsaSign_len64 _ _ _)

@[expose] def synMeA : LocalIdentity :=
  { idPriv := clampScalar (List.Vector.replicate 32 1#8), regId := 1#32 }

@[expose] def synMeB : LocalIdentity :=
  { idPriv := clampScalar (List.Vector.replicate 32 2#8), regId := 2#32 }

@[expose] def synSpkPriv : List.Vector (BitVec 8) 32 :=
  clampScalar (List.Vector.replicate 32 3#8)

@[expose] def synEkAPriv : List.Vector (BitVec 8) 32 :=
  clampScalar (List.Vector.replicate 32 0#8)

@[expose] def synKB : ResponderPreKeySecrets :=
  { spkId := 1#32, spkPriv := synSpkPriv, kpkId := 1#32,
    kpkPub := synKyberPkVec, kpkSec := synKyberSkVec, opk := none }

@[expose] def synTInit : List.Vector (BitVec 8) initiateTapeLen :=
  List.Vector.ofFn fun i =>
    if 32 ≤ i.val ∧ i.val < 160 ∧ (i.val - 32) % 4 = 0 then
      compKyberE0.getD ((i.val - 32) / 4) 0#8
    else 0#8

theorem synTInit_kemCoins : initiateKemCoins synTInit = synKyberE0Vec := by
  apply List.Vector.eq
  have h : (initiateKemCoins synTInit).toList = compKyberE0 := by rfl_kernel
  exact h

theorem synTInit_ekASk : synTInit.toList.take 32 = List.replicate 32 0#8 := by rfl_kernel

theorem synTInit_coinsA : (synTInit.toList.drop 160).take 32 = List.replicate 32 0#8 := by
  rfl_kernel

@[expose] noncomputable def synX : UnreachedPqxdhPrimitives :=
  realUnreachedPrims (fun _ => (List.replicate 1568 0, List.replicate 3168 0))

@[expose] noncomputable def synSpkSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec synMeB.idPriv
    (djbKey (keyPairOf realPEParams.C synSpkPriv).publicKey.bytes)
    (List.Vector.replicate 64 0#8)

@[expose] noncomputable def synKlrSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec synMeB.idPriv
    (kyberKey synKyberPkVec) (List.Vector.replicate 64 0#8)

@[expose] noncomputable def synBundleB : PreKeyBundleFields :=
  honestBundle realPEParams.C synMeB synKB synSpkSig synKlrSig

theorem synBundleB_signaturesVerify :
    synBundleB.signaturesVerify synX realPEParams = true := by
  have hu8_vec : ∀ (v : List.Vector (BitVec 8) 32), u8Vec 32 (vecU8 v) = v := fun v => by
    apply List.Vector.eq
    change (CryptoVerification.E2E.fitVec 32 (ofU8 (vecU8 v))).toList = v.toList
    simp only [CryptoVerification.E2E.fitVec, List.Vector.toList]
    simp [ofU8, vecU8, toU8, List.map_map, Function.comp_def]; rfl
  have hik_pk : vecU8 (keyPairOf realPEParams.C synMeB.idPriv).publicKey.bytes =
      synX.sigPkGen (vecU8 synMeB.idPriv) := by
    change vecU8 (x25519PubFromSecretRef (clampScalar synMeB.idPriv)) =
      vecU8 (x25519PubFromSecretRef (clampScalar (u8Vec 32 (vecU8 synMeB.idPriv))))
    rw [hu8_vec]
  unfold PreKeyBundleFields.signaturesVerify
  rw [Bool.and_eq_true]
  dsimp only [synBundleB, honestBundle, CryptoVerification.E2E.initiateInput,
    synKB, synSpkSig, synKlrSig]
  rw [vecU8_realXeddsaSignVec, vecU8_realXeddsaSignVec, hik_pk]
  have hec : SignalPqxdh.encodeEC (vecU8 (keyPairOf realPEParams.C synSpkPriv).publicKey.bytes) =
      toU8 (djbKey (keyPairOf realPEParams.C synSpkPriv).publicKey.bytes) := rfl
  have hkem : SignalPqxdh.encodeKEM (vecU8 synKyberPkVec) =
      toU8 (kyberKey synKyberPkVec) := rfl
  rw [hec, hkem]
  exact ⟨realXeddsaSign_correct _ _ _ _, realXeddsaSign_correct _ _ _ _⟩

/-- Fresh initiator `PqParty` (`session = none`, `peerId = none`). -/
@[expose] def synStA0 : PqParty :=
  { party := .A
    me := synMeA
    peerId := none
    session := none
    signed := []
    oneTime := []
    kyberOneTime := []
    kyberLastResort := [] }

/-- Fresh responder `PqParty` (`session = none`, `peerId = none`, holding `synKB`). -/
@[expose] noncomputable def synStB0 : PqParty :=
  { party := .B
    me := synMeB
    peerId := none
    session := none
    signed := [(1#32, { priv := synSpkPriv, sig := synSpkSig, timestamp := 0#64 })]
    oneTime := []
    kyberOneTime := []
    kyberLastResort :=
      [(1#32, ({ pub := synKyberPkVec, sec := synKyberSkVec,
                 sig := synKlrSig, timestamp := 0#64 }, []))] }

private theorem address_file_bounds (P : CryptoGames.Party) :
    (CryptoVerification.SignalSession.textBytes (partyAddress P).text).length < 2 ^ 31 ∧
    ((CryptoVerification.SignalSession.textBytes (partyAddress P).text).length ≤ fileCapBytes) := by
  have hcap : fileCapBytes = 2097152 := rfl
  have htb : CryptoVerification.SignalSession.textBytes (partyAddress P).text =
      bytesOfString (partyAddress P).text :=
    LibsignalBinary.Proofs.Cli.AddressParamDefs.textBytes_validCliAddress
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress P)
  have hlen : (bytesOfString (partyAddress P).text).length ≤ 8184 := by
    rw [bytesOfString, List.length_map, String.length_toList]
    have := (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress P)).2
    omega
  rw [hcap, htb]; omega

private theorem identityKeyPair_encode_lt (priv : List.Vector (BitVec 8) 32) :
    (CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
      ⟨djbKey (keyPairOf realPEParams.C priv).publicKey.bytes, priv.toList⟩).length < 256 := by
  have hlen1 : (djbKey (keyPairOf realPEParams.C priv).publicKey.bytes).length = 33 := by
    simp [djbKey, List.Vector.toList_length]
  have hlen2 : priv.toList.length = 32 := List.Vector.toList_length _
  have hne1 : djbKey (keyPairOf realPEParams.C priv).publicKey.bytes ≠ [] := by
    intro h0; simp [h0] at hlen1
  have hne2 : priv.toList ≠ [] := by
    intro h0; simp [h0] at hlen2
  dsimp only [CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode,
    CryptoVerification.RecordCodecs.encodeProto3BytesField]
  simp only [hne1, hne2, ↓reduceIte, CryptoVerification.LibsignalProtoCodec.encodeBytesField,
    List.length_append, hlen1, hlen2]
  decide

private theorem encodeBytesField_len_le (tag : Nat) (bs : List (BitVec 8))
    (htag : tag ≤ 15) :
    (CryptoVerification.RecordCodecs.encodeProto3BytesField tag bs).length ≤ bs.length + 11 := by
  unfold CryptoVerification.RecordCodecs.encodeProto3BytesField
  split
  · simp
  · simp only [CryptoVerification.LibsignalProtoCodec.encodeBytesField, List.length_append]
    have hk : (CryptoVerification.LibsignalProtoCodec.encodeKey tag .lengthDelimited).length = 1 := by
      have : tag < 16 := by omega
      interval_cases tag <;> decide
    have hv := LibsignalBinary.Proofs.Cli.MainBridge5.varintAux_len_le 10 (BitVec.ofNat 64 bs.length)
    change (CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 bs.length)).length ≤ 10 at hv
    omega

private theorem signedPreKeyRecord_len_le (id : BitVec 32) (pub priv sig : List (BitVec 8)) :
    (CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure.encode
      ⟨id, pub, priv, sig, 0#64⟩).length ≤ pub.length + priv.length + sig.length + 45 := by
  dsimp only [CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure.encode,
    CryptoVerification.RecordCodecs.encodeProto3Uint32Field,
    CryptoVerification.RecordCodecs.encodeProto3Fixed64Field]
  have h0 : (0#64 : BitVec 64) = 0 := rfl
  simp only [h0, ↓reduceIte, List.append_nil, List.length_append]
  have h1 : (if id = 0 then []
      else CryptoVerification.LibsignalProtoCodec.encodeUint32Field 1 (some id)).length ≤ 11 := by
    split
    · simp
    · simp only [CryptoVerification.LibsignalProtoCodec.encodeUint32Field, List.length_append]
      have hk : (CryptoVerification.LibsignalProtoCodec.encodeKey 1 .varint).length = 1 := by decide
      have hv := LibsignalBinary.Proofs.Cli.MainBridge5.varintAux_len_le 10 (id.zeroExtend 64)
      change (CryptoVerification.LibsignalProtoCodec.encodeVarint (id.zeroExtend 64)).length ≤ 10 at hv
      omega
  have h2 := encodeBytesField_len_le 2 pub (by omega)
  have h3 := encodeBytesField_len_le 3 priv (by omega)
  have h4 := encodeBytesField_len_le 4 sig (by omega)
  omega

theorem synStA0_in_domain : PqxdhPartyInSpecDomain realPEParams synStA0 := by
  refine ⟨(fun _ _ h => nomatch h), ?_, List.nodup_nil, List.nodup_nil, List.nodup_nil, List.nodup_nil⟩
  intro f hf
  simp only [CryptoVerification.SignalSession.encodeDir, synStA0, List.map_nil,
    List.flatten_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
  have hcap : fileCapBytes = 2097152 := rfl
  rcases hf with rfl | rfl | rfl
  · obtain ⟨h1, h2⟩ := address_file_bounds .A
    exact ⟨h1, fun _ => h2⟩
  · have hl := identityKeyPair_encode_lt synMeA.idPriv
    dsimp only; exact ⟨by omega, fun _ => by rw [hcap]; omega⟩
  · exact ⟨by decide, fun _ => by rw [hcap]; decide⟩

theorem synStB0_in_domain : PqxdhPartyInSpecDomain realPEParams synStB0 := by
  refine ⟨(fun _ _ h => nomatch h), ?_, by decide, List.nodup_nil, List.nodup_nil, by decide⟩
  intro f hf
  simp only [CryptoVerification.SignalSession.encodeDir, synStB0, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hf
  have hcap : fileCapBytes = 2097152 := rfl
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h1, h2⟩ := address_file_bounds .B
    exact ⟨h1, fun _ => h2⟩
  · have hl := identityKeyPair_encode_lt synMeB.idPriv
    dsimp only; exact ⟨by omega, fun _ => by rw [hcap]; omega⟩
  · exact ⟨by decide, fun _ => by rw [hcap]; decide⟩
  · dsimp only [CryptoVerification.SignalSession.signedRecordBytes]
    have hl := signedPreKeyRecord_len_le 1#32
      (djbKey (keyPairOf realPEParams.C synSpkPriv).publicKey.bytes)
      synSpkPriv.toList synSpkSig.toList
    simp only [djbKey, List.length_cons, List.Vector.toList_length] at hl ⊢
    exact ⟨by omega, fun _ => by rw [hcap]; omega⟩
  · dsimp only [CryptoVerification.SignalSession.kyberRecordBytes]
    have hl := signedPreKeyRecord_len_le 1#32
      (kyberKey synKyberPkVec) (0x08#8 :: synKyberSkVec.toList) synKlrSig.toList
    simp only [kyberKey, List.length_cons, List.Vector.toList_length] at hl ⊢
    exact ⟨by omega, fun _ => by rw [hcap]; omega⟩
  · dsimp only [CryptoVerification.SignalSession.baseKeysBytes]
    exact ⟨by decide, fun _ => by rw [hcap]; decide⟩

/-! ## 4. Certified Concrete X25519 Keys, DH Values, & Non-Canonical Bit-255 Base Key -/

@[expose] def synIkAPubLit : List (BitVec 8) :=
  leBytesFast 32 0x09a2f809442bdcf99d8cb66ab406d913bba95f9f562c77b978c251b69292e0a4

@[expose] def synIkBPubLit : List (BitVec 8) :=
  leBytesFast 32 0x597d580e8705ba4547340d05859602cd6ec7a51478c1707bec33b6ccd13a8dce

@[expose] def synSpkBPubLit : List (BitVec 8) :=
  leBytesFast 32 0x22efb324016e1cdff9da8b484d7753eab05b9d965de18ea26f7fd46b3bddfe5d

@[expose] def synEkAPubLit : List (BitVec 8) :=
  leBytesFast 32 0x743bcb585f9990edc2cfc4af84f6ff300729bb5facda28154362cd47a37de52f

@[expose] def synDh1Lit : List (BitVec 8) :=
  leBytesFast 32 0x21c5474d16639580736f3244b4049017a07bae0fef6e3b16bcb8aba2410519b0

@[expose] def synDh2Lit : List (BitVec 8) :=
  leBytesFast 32 0x0033d10a5cf0fe911cbdb5edcc4af89ea2bf0e40882c5bccf7e8a43a7d4868a8

@[expose] def synDh3Lit : List (BitVec 8) :=
  leBytesFast 32 0x2967e96cc1de234e29288bdd65e1c4eda541e406ec4037cae9a0debefaaeed38

private theorem synIkAPub_fast : x25519Fast synMeA.idPriv.toList x25519Basepoint = synIkAPubLit := by
  rfl_kernel

private theorem synIkBPub_fast : x25519Fast synMeB.idPriv.toList x25519Basepoint = synIkBPubLit := by
  rfl_kernel

private theorem synSpkBPub_fast : x25519Fast synSpkPriv.toList x25519Basepoint = synSpkBPubLit := by
  rfl_kernel

private theorem synEkAPub_fast : x25519Fast synEkAPriv.toList x25519Basepoint = synEkAPubLit := by
  rfl_kernel

private theorem synDh1_fast : x25519Fast synMeA.idPriv.toList synSpkBPubLit = synDh1Lit := by
  rfl_kernel

private theorem synDh2_fast : x25519Fast synEkAPriv.toList synIkBPubLit = synDh2Lit := by
  rfl_kernel

private theorem synDh3_fast : x25519Fast synEkAPriv.toList synSpkBPubLit = synDh3Lit := by
  rfl_kernel

private theorem synDh1_rev_fast : x25519Fast synSpkPriv.toList synIkAPubLit = synDh1Lit := by
  rfl_kernel

private theorem synDh2_rev_fast : x25519Fast synMeB.idPriv.toList synEkAPubLit = synDh2Lit := by
  rfl_kernel

private theorem synDh3_rev_fast : x25519Fast synSpkPriv.toList synEkAPubLit = synDh3Lit := by
  rfl_kernel

theorem synIkAPub_eq : (x25519PubFromSecretRef synMeA.idPriv).toList = synIkAPubLit := by
  change x25519 synMeA.idPriv.toList x25519Basepoint = synIkAPubLit
  rw [← x25519Fast_eq]; exact synIkAPub_fast

theorem synIkBPub_eq : (x25519PubFromSecretRef synMeB.idPriv).toList = synIkBPubLit := by
  change x25519 synMeB.idPriv.toList x25519Basepoint = synIkBPubLit
  rw [← x25519Fast_eq]; exact synIkBPub_fast

theorem synSpkBPub_eq : (x25519PubFromSecretRef synSpkPriv).toList = synSpkBPubLit := by
  change x25519 synSpkPriv.toList x25519Basepoint = synSpkBPubLit
  rw [← x25519Fast_eq]; exact synSpkBPub_fast

theorem synEkAPub_eq : (x25519PubFromSecretRef synEkAPriv).toList = synEkAPubLit := by
  change x25519 synEkAPriv.toList x25519Basepoint = synEkAPubLit
  rw [← x25519Fast_eq]; exact synEkAPub_fast

theorem synDh1_eq :
    (x25519Ref synMeA.idPriv (x25519PubFromSecretRef synSpkPriv)).toList = synDh1Lit := by
  change x25519 synMeA.idPriv.toList (x25519PubFromSecretRef synSpkPriv).toList = synDh1Lit
  rw [synSpkBPub_eq, ← x25519Fast_eq]; exact synDh1_fast

theorem synDh2_eq :
    (x25519Ref synEkAPriv (x25519PubFromSecretRef synMeB.idPriv)).toList = synDh2Lit := by
  change x25519 synEkAPriv.toList (x25519PubFromSecretRef synMeB.idPriv).toList = synDh2Lit
  rw [synIkBPub_eq, ← x25519Fast_eq]; exact synDh2_fast

theorem synDh3_eq :
    (x25519Ref synEkAPriv (x25519PubFromSecretRef synSpkPriv)).toList = synDh3Lit := by
  change x25519 synEkAPriv.toList (x25519PubFromSecretRef synSpkPriv).toList = synDh3Lit
  rw [synSpkBPub_eq, ← x25519Fast_eq]; exact synDh3_fast

theorem synDh1_rev_eq :
    (x25519Ref synSpkPriv (x25519PubFromSecretRef synMeA.idPriv)).toList = synDh1Lit := by
  change x25519 synSpkPriv.toList (x25519PubFromSecretRef synMeA.idPriv).toList = synDh1Lit
  rw [synIkAPub_eq, ← x25519Fast_eq]; exact synDh1_rev_fast

theorem synDh2_rev_eq :
    (x25519Ref synMeB.idPriv (x25519PubFromSecretRef synEkAPriv)).toList = synDh2Lit := by
  change x25519 synMeB.idPriv.toList (x25519PubFromSecretRef synEkAPriv).toList = synDh2Lit
  rw [synEkAPub_eq, ← x25519Fast_eq]; exact synDh2_rev_fast

theorem synDh3_rev_eq :
    (x25519Ref synSpkPriv (x25519PubFromSecretRef synEkAPriv)).toList = synDh3Lit := by
  change x25519 synSpkPriv.toList (x25519PubFromSecretRef synEkAPriv).toList = synDh3Lit
  rw [synEkAPub_eq, ← x25519Fast_eq]; exact synDh3_rev_fast

/-- Clean 160-byte PQXDH IKM (`0xff^32 ‖ dh1 ‖ dh2 ‖ dh3 ‖ ss`). -/
@[expose] def synSecretsCleanLit : List (BitVec 8) :=
  List.replicate 32 0xff#8 ++ synDh1Lit ++ synDh2Lit ++ synDh3Lit ++ compKyberSs0

/-- `Bug10` 128-byte PQXDH IKM (`0xff^32 ‖ dh1 ‖ dh2 ‖ dh3`, KEM `ss` omitted). -/
@[expose] def synSecretsBug10Lit : List (BitVec 8) :=
  List.replicate 32 0xff#8 ++ synDh1Lit ++ synDh2Lit ++ synDh3Lit

/-- Bit-255-flipped variant of `synEkAPubLit` (non-canonical, identical under RFC 7748 X25519). -/
@[expose] def synEkABug09Lit : List (BitVec 8) :=
  leBytesFast 32 0xf43bcb585f9990edc2cfc4af84f6ff300729bb5facda28154362cd47a37de52f

@[expose] def synEkABug09Vec : List.Vector (BitVec 8) 32 :=
  ⟨synEkABug09Lit, leBytesFast_length 32 _⟩

theorem synEkABug09_decodeU255 :
    decodeU255 synEkABug09Lit = decodeU255 synEkAPubLit := by rfl_kernel

theorem synEkABug09_x25519Ref_eq (sk : List.Vector (BitVec 8) 32) :
    x25519Ref sk synEkABug09Vec = x25519Ref sk (x25519PubFromSecretRef synEkAPriv) := by
  apply List.Vector.eq
  change x25519 sk.toList synEkABug09Lit =
    x25519 sk.toList (x25519PubFromSecretRef synEkAPriv).toList
  rw [synEkAPub_eq]
  unfold x25519
  rw [synEkABug09_decodeU255]

theorem synEkABug09_publicKeyIsCanonicalPure_false :
    publicKeyIsCanonicalPure ⟨synEkABug09Vec⟩ = false := by
  unfold publicKeyIsCanonicalPure
  have hge : decide (leBytesToNat synEkABug09Lit < p25519) = false := by rfl_kernel
  cases LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.montLiftEd synEkABug09Vec 0#8 with
  | none => rfl
  | some P =>
    change (_ && decide (leBytesToNat synEkABug09Lit < p25519)) = false
    rw [hge, Bool.and_false]

theorem synEkABug09_isCanonicalRef_false (X : UnreachedPqxdhPrimitives) :
    (modelPrims X realPEParams).isCanonical (vecU8 synEkABug09Vec) = false := by
  dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, SignalPqxdh.isCanonicalRef]
  have hcond : ((vecU8 synEkABug09Vec).length == 32 &&
      (((vecU8 synEkABug09Vec).getD 31 0 &&& 0x80) == 0) &&
      SignalPqxdh.scalarIsInRange (vecU8 synEkABug09Vec)) = false := by
    rfl_kernel
  rw [hcond]; rfl

/-! ## 5. `spqrV1Init .a2b` Auth-Key Byte-Slice Projection (for `Natural/Bug01`) -/

private theorem isEmpty_false_32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    bs.isEmpty = false := by
  cases bs with | nil => contradiction | cons _ _ => rfl

private theorem encodeBytesField_32 {tag : BitVec 32} {bs : List (BitVec 8)} (h : bs.length = 32) :
    CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesField tag bs =
      CryptoVerification.LibsignalSpqrV1.Proto.encodeKey tag .lengthDelimited ++ [0x20#8] ++ bs := by
  simp only [CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesField, isEmpty_false_32 h,
    Bool.false_eq_true, ↓reduceIte,
    CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesUncond, h]
  rfl

/-- Bytes `[4..36]` of `spqrV1Init F K .a2b pqr0` equal `keyToBytes32 pqr0` verbatim. -/
theorem spqrV1Init_a2b_ak_slice (F : ShaCompress) (K : MlKem) (pqr0 : BitVec 256) :
    ((spqrV1Init F K .a2b pqr0).drop 4).take 32 = keyToBytes32 pqr0 := by
  let ak := keyToBytes32 pqr0
  have hak : ak.length = 32 := rfl
  let auth0 := Authenticator.new F ak 1#64
  let pb : PqRatchetStatePB V1State :=
    { inner := some { innerState := some (.keysUnsampled
        { uc := some { epoch := 1#64,
                       auth := some { rootKey := auth0.rootKey,
                                      macKey := auth0.macKey } } }) }
      versionNegotiation := some {
        authKey := ak, direction := 0#32, minVersion := 1#32,
        chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } }
      chain := none }
  have hInitA : spqrV1Init F K .a2b pqr0 = (spqrDeps F K).encodeState pb := by
    obtain ⟨st, hok, hinit, _⟩ := spqrV1Init_eq F K .a2b pqr0
    rw [hinit]
    dsimp only [CryptoVerification.LibsignalSpqrV1.initialState,
      CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams,
      CryptoVerification.LibsignalSpqrV1.libsignalChainParams,
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic,
      CryptoVerification.LibsignalSpqrV1.Direction.ofSpqrDirection, Bind.bind, Except.bind] at hok
    have hInnerA : initInner (spqrDeps F K) .v1 .a2b ak =
        .ok (some { innerState := some (.keysUnsampled
          { uc := some { epoch := 1#64,
                         auth := some { rootKey := auth0.rootKey,
                                        macKey := auth0.macKey } } }) }) := rfl
    rw [hInnerA] at hok
    exact (Except.ok.inj hok).symm
  rw [hInitA]
  have hVnEnc : VersionNegotiationPB.encodeRaw
      { authKey := ak, direction := 0#32, minVersion := 1#32,
        chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } } =
      0x0a#8 :: 0x20#8 :: (ak ++ [0x18#8, 0x01#8, 0x22#8, 0x00#8]) := by
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 1#32 .lengthDelimited =
        [0x0a#8] := rfl
    have hdir : CryptoVerification.LibsignalSpqrV1.Proto.encodeInt32Field 2#32 0#32 = [] := rfl
    have htail : CryptoVerification.LibsignalSpqrV1.Proto.encodeInt32Field 3#32 1#32 ++
        CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
          CryptoVerification.LibsignalSpqrV1.ChainParamsPB.encodeRaw 4#32
          (some { maxJump := 0#32, maxOooKeys := 0#32 }) =
        [0x18#8, 0x01#8, 0x22#8, 0x00#8] := rfl
    simp [VersionNegotiationPB.encodeRaw, encodeBytesField_32 hak, hk1, hdir, htail]
  have hVnLen : (0x0a#8 :: 0x20#8 :: (ak ++ [0x18#8, 0x01#8, 0x22#8, 0x00#8])).length = 38 := by
    simp [hak]
  have hEncPref : ∃ rest, (spqrDeps F K).encodeState pb =
      0x0a#8 :: 0x26#8 :: 0x0a#8 :: 0x20#8 :: (ak ++ rest) := by
    refine ⟨[0x18#8, 0x01#8, 0x22#8, 0x00#8] ++
      CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
        CryptoVerification.LibsignalSpqrV1.ChainPB.encodeRaw 2#32 none ++
      (((pbToPqRatchetState pb).inner.map PqRatchetState.Inner.encode).getD []), ?_⟩
    simp [spqrDeps, pbToPqRatchetState, pb,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeState, PqRatchetState.encode,
      PqRatchetState.encodeRaw, CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage, hVnEnc, hVnLen]
    rfl
  obtain ⟨rest, hPref⟩ := hEncPref
  rw [hPref]
  simp [List.take_left', hak, ak]

/-! ## 6. Shared Pre-Key Receive & Ratchet Witness Helpers -/

/-- Direct witness rule for `SignalPqxdh.Model.acceptKeys` in the no-OPK branch. -/
theorem acceptKeys_of (P : SignalPqxdh.Primitives) (inp : SignalPqxdh.AcceptKeysInput)
    (ss dh1 dh2 dh3 : List UInt8)
    (htr : inp.trustedPeer = true) (hrep : inp.replayOk = true)
    (hik : inp.hdr.ikAPk.length = 32) (hek : inp.hdr.ekAPk.length = 32)
    (hcan : P.isCanonical inp.hdr.ekAPk = true)
    (hct : inp.hdr.kemCt.length = SignalPqxdh.kyberCtLen)
    (hdec : P.kemDecaps inp.pqspkBSk inp.hdr.kemCt = some ss)
    (hdh1 : P.x25519 inp.spkBSk inp.hdr.ikAPk = dh1)
    (hdh2 : P.x25519 inp.ikBSk inp.hdr.ekAPk = dh2)
    (hdh3 : P.x25519 inp.spkBSk inp.hdr.ekAPk = dh3)
    (hopk1 : inp.hdr.opkId? = none) (hopk2 : inp.opkBSk? = none)
    (hne1 : dh1 ≠ List.replicate 32 0)
    (hne2 : dh2 ≠ List.replicate 32 0)
    (hne3 : dh3 ≠ List.replicate 32 0) :
    SignalPqxdh.Model.acceptKeys P inp =
      some (P.hkdfDerive96 (SignalPqxdh.buildSecrets dh1 dh2 dh3 none ss)) := by
  dsimp only [List.replicate] at hne1 hne2 hne3
  simp [SignalPqxdh.Model.acceptKeys, SignalPqxdh.dhOptNonZero, htr, hrep, hik, hek, hcan, hct,
    hdec, hdh1, hdh2, hdh3, hopk1, hopk2, hne1, hne2, hne3, guard, bind, pure]

/-- Direct witness rule for `recvPrekeyState` when `acceptKeys` and `tryDecryptFromRecord`
succeed. -/
theorem recvPrekeyState_of {X W P me k m rc inner dk pt st}
    (hTry : CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec m.inner = .ok inner)
    (hSpk : m.spkId = k.spkId) (hKpk : m.kpkId = k.kpkId)
    (hAcc : SignalPqxdh.Model.acceptKeys (modelPrims X W)
      (CryptoVerification.E2E.acceptInput W me k m) = some dk)
    (hDec : CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((CryptoVerification.E2E.pqxdhSessionParams W).expectedAddrs P) inner .preKey rc
      (CryptoGames.LibsignalSession.initializeRecipientSession (pqxdhSpqrSession W)
        ⟨(keyPairOf W.C me.idPriv).publicKey⟩ ⟨⟨m.idPub⟩⟩ (keyPairOf W.C k.spkPriv)
        (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.rootKey))
        (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey))
        (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey))) = (.ok pt, st)) :
    CryptoVerification.E2E.recvPrekeyState X W P me k m rc =
      some (some (CryptoVerification.E2E.responderRecordExtras me m, ⟨P, st, 1, [1]⟩, pt)) := by
  unfold CryptoVerification.E2E.recvPrekeyState
  rw [hTry]; dsimp only
  simp only [hSpk, hKpk, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
  rw [hAcc]; dsimp only
  rw [hDec]

/-- Direct witness rule for `pqRecvPrekeyModel` when no session exists yet. -/
theorem pqRecvPrekeyModel_of {X W st m rc inner k x g pt st1}
    (hTry : CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec m.inner = .ok inner)
    (hTr : st.trusts ⟨⟨m.idPub⟩⟩ = true)
    (hSess : st.session = none)
    (hPkn : CryptoVerification.SignalSession.preKeysNamedBy st m = some k)
    (hRecv : CryptoVerification.E2E.recvPrekeyState X W st.party st.me k m rc =
      some (some (x, g, pt)))
    (hMk : CryptoVerification.SignalSession.markKyberUsed st m = some st1) :
    CryptoVerification.SignalSession.pqRecvPrekeyModel X W st m rc =
      some (some ({ CryptoVerification.SignalSession.removeOpk st1 m with
        peerId := some ⟨⟨m.idPub⟩⟩, session := some (x, g) }, pt)) := by
  unfold CryptoVerification.SignalSession.pqRecvPrekeyModel
  rw [hTry]; dsimp only
  simp only [hTr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hSess]; dsimp only
  rw [hPkn]; dsimp only
  rw [hRecv]; dsimp only
  rw [hMk]

/-- Projection of `decPrekeyDom` from `defaultHrmModelOps`. -/
theorem defaultHrmModelOps_decPrekeyDom
    (pops : LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliProtocolModelOps)
    (sops : LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.CliStoresSpqrOps) (stk : Nat) :
    (LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps pops sops stk).decPrekeyDom =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyDom
        realCrypto.F realPqxdhPrims.K pops sops := rfl

/-- Projection of `decPrekeyEval` from `defaultHrmModelOps`. -/
theorem defaultHrmModelOps_decPrekeyEval
    (pops : LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliProtocolModelOps)
    (sops : LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.CliStoresSpqrOps) (stk : Nat) :
    (LibsignalBinary.Proofs.Cli.MainBridge8.defaultHrmModelOps pops sops stk).decPrekeyEval =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyEval
        realCrypto.F realPqxdhPrims.K pops sops := rfl

/-- Direct witness rule for `cliRunDom` on a `recv` command with a wire-tagged `PreKeySignalMessage`. -/
theorem cliRunDom_recvPrekey_of
    (hops : LibsignalBinary.Proofs.Cli.HrmSpecs.CliHrmModelOps)
    (entries : Arm64.FsPath → Option Arm64.FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (body tape : List (BitVec 8))
    (pm : CryptoGames.LibsignalSessionApi.PreKeySignalMessage)
    (hdvr : LibsignalBinary.Proofs.Cli.StoresDefs.DirValidRead entries [] []
      LibsignalBinary.Proofs.Cli.MainRunDefs.addressFileBytes)
    (hown : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? entries [] =
      some (lName, lDev))
    (hparse : CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse body = some pm)
    (hdom : hops.decPrekeyDom entries pm rName rDev lName lDev [] [] [] [] [] [] [] tape) :
    LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunDom hops entries (.recv rName rDev) {}
      (CryptoVerification.E2E.wirePrekey :: body) tape := by
  unfold LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunDom
  refine ⟨hdvr, ?_⟩
  dsimp only [CryptoVerification.E2E.wirePrekey]
  rw [hown]
  change ∀ pm', CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse body = some pm' →
    hops.decPrekeyDom entries pm' rName rDev lName lDev [] [] [] [] [] [] [] tape
  intro pm' hp'
  rw [hparse] at hp'; exact Option.some.inj hp' ▸ hdom

/-- Direct witness rule for `cliRunEval` returning `.err` on a wire-tagged `PreKeySignalMessage`. -/
theorem cliRunEval_recvPrekey_err
    (hops : LibsignalBinary.Proofs.Cli.HrmSpecs.CliHrmModelOps)
    (entries : Arm64.FsPath → Option Arm64.FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (body tape : List (BitVec 8))
    (pm : CryptoGames.LibsignalSessionApi.PreKeySignalMessage)
    (hown : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? entries [] =
      some (lName, lDev))
    (hparse : CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse body = some pm)
    (hev : hops.decPrekeyEval entries pm rName rDev lName lDev [] [] [] [] [] [] [] tape = .err) :
    LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunEval hops entries (.recv rName rDev) {}
      (CryptoVerification.E2E.wirePrekey :: body) tape = .err := by
  unfold LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunEval
  dsimp only [CryptoVerification.E2E.wirePrekey]
  rw [hown]; dsimp only
  split
  · rename_i h; simp at h
  · rename_i h; injection h with _ h'; subst h'; rw [hparse]; dsimp only; rw [hev]
  · rfl

/-- Direct witness rule for `cliRunEval` returning `.ok` on a wire-tagged `PreKeySignalMessage`. -/
theorem cliRunEval_recvPrekey_ok
    (hops : LibsignalBinary.Proofs.Cli.HrmSpecs.CliHrmModelOps)
    (entries : Arm64.FsPath → Option Arm64.FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (body tape : List (BitVec 8))
    (pm : CryptoGames.LibsignalSessionApi.PreKeySignalMessage)
    (outBytes : List (BitVec 8))
    (c1 c2 c3 c4 c5 c6 : LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges)
    (hown : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? entries [] =
      some (lName, lDev))
    (hparse : CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse body = some pm)
    (hev : hops.decPrekeyEval entries pm rName rDev lName lDev [] [] [] [] [] [] [] tape =
      .ok (outBytes, c1, c2, c3, c4, c5, c6)) :
    LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunEval hops entries (.recv rName rDev) {}
      (CryptoVerification.E2E.wirePrekey :: body) tape =
      .ok ({ identityOwn := c1, identityPeers := c2, kyberOneTime := c3,
             kyberLastResort := c4, oneTime := c5, sessions := c6 }, outBytes) := by
  unfold LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunEval
  dsimp only [CryptoVerification.E2E.wirePrekey]
  rw [hown]; dsimp only
  split
  · rename_i h; simp at h
  · rename_i h; injection h with _ h'; subst h'; rw [hparse]; dsimp only; rw [hev]
  · rename_i _ h; exact absurd rfl (h body)

/-- Closed-form unfolding of `Mut.exec TripleRatchet.fromSessionState`. -/
theorem exec_trFromSessionState
    (s : CryptoGames.LibsignalSession.SessionState (List (BitVec 8))) :
    CryptoGames.LibsignalSession.Mut.exec CryptoGames.LibsignalSession.TripleRatchet.fromSessionState s =
      match s.remoteIdentity with
      | none =>
        (.error (.invalidSessionStructure .missingRemoteIdentity),
         { s with receiverChains := [], pqRatchetState := [] })
      | some rem =>
        (.ok ⟨⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter, 25000⟩,
          s.pqRatchetState, s.localIdentity, rem⟩,
         { s with receiverChains := [], pqRatchetState := [] }) := by
  rcases s with ⟨_, _, _ | _, _, _, _, _, _, _⟩ <;> rfl

/-- Direct witness rule for `evalDhRatchetStep` from an empty receiver-chain list. -/
theorem evalDhRatchetStep_of
    (pops : LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliProtocolModelOps)
    (rs : CryptoGames.LibsignalSession.RatchetState)
    (theirEk : PublicKey) (tape : List (BitVec 8))
    (sc : CryptoGames.LibsignalSession.SenderChain)
    (rk1 rk2 : List (BitVec 8))
    (rCk sCk : CryptoGames.LibsignalSession.ChainKey)
    (priv32 : List.Vector (BitVec 8) 32)
    (hsc : rs.senderChain = some sc) (hrk : rs.receiverChains = [])
    (hcc1 : pops.createChainEval (keyToBytes32 rs.rootKey) theirEk sc.ratchetKey.privateKey =
      .ok (rk1, rCk))
    (h32 : (tape.take 32).length = 32)
    (hcl : clampScalar ⟨tape.take 32, h32⟩ = priv32)
    (hcc2 : pops.createChainEval rk1 theirEk ⟨priv32⟩ = .ok (rk2, sCk)) :
    ∃ rs1 : CryptoGames.LibsignalSession.RatchetState,
      LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalDhRatchetStep pops rs theirEk tape =
        some (rs1, rCk) ∧
      rs1.receiverChains =
        [{ senderRatchetKey := theirEk, chainKey := some rCk, messageKeys := [] }] ∧
      rs1.senderChain = some
        { ratchetKey :=
            ⟨⟨⟨x25519Pubkey priv32.toList,
                LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.hs_x25519Pubkey_len priv32.toList⟩⟩,
             ⟨priv32⟩⟩,
          chainKey := sCk } := by
  unfold LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalDhRatchetStep
  rw [hsc]; dsimp only
  rw [hcc1]; dsimp only
  subst hcl
  rw [dite_eq_left h32, hcc2]
  refine ⟨_, rfl, ?_, rfl⟩
  simp [hrk]

/-- Congruence for `RatchetDefs.evalDhRatchetStep` when `createChainEval` and `dhRatchetEvict`
agree. -/
theorem evalDhRatchetStep_congr
    {p1 p2 : LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliProtocolModelOps}
    (hcc : p1.createChainEval = p2.createChainEval)
    (he : p1.dhRatchetEvict = p2.dhRatchetEvict) :
    LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep p1 =
      LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep p2 := by
  funext rs pk tape
  unfold LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep
  rw [hcc, he]

/-- Closed-form evaluation of `RatchetState.consumeMessageKey` at counter `0` on a singleton
receiver-chain list. -/
theorem consumeMessageKey_zero_eq (F : ShaCompress) (theirEk : PublicKey)
    (ckKey : BitVec 256) (rs : CryptoGames.LibsignalSession.RatchetState)
    (hrc : rs.receiverChains =
      [{ senderRatchetKey := theirEk, chainKey := some ⟨ckKey, 0#32⟩, messageKeys := [] }]) :
    CryptoGames.LibsignalSession.RatchetState.consumeMessageKey F theirEk ⟨ckKey, 0#32⟩ 0#32
        .preKey rs =
      (.ok ((CryptoGames.LibsignalSession.ChainKey.mk ckKey 0#32).messageKeys F),
       { rs with receiverChains :=
         [{ senderRatchetKey := theirEk,
            chainKey := some ⟨CryptoGames.HKDF.bytesToKey32
              (CryptoGames.Ratchet.chainHmac F ckKey CryptoGames.Ratchet.chainKeySeed), 1#32⟩,
            messageKeys := [] }] }) := by
  have hnext : (CryptoGames.LibsignalSession.ChainKey.mk ckKey 0#32).nextChainKey F =
      .ok ⟨CryptoGames.HKDF.bytesToKey32
        (CryptoGames.Ratchet.chainHmac F ckKey CryptoGames.Ratchet.chainKeySeed), 1#32⟩ := rfl
  unfold CryptoGames.LibsignalSession.RatchetState.consumeMessageKey
  dsimp only [CryptoGames.LibsignalSession.Mut.exec, ExceptT.run, StateT.run, Id.run,
    bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
    StateT.bind, StateT.pure, get, getThe, MonadStateOf.get, StateT.get, set, StateT.set,
    liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift, ExceptT.lift,
    Functor.map, StateT.map, CryptoGames.LibsignalSession.liftE,
    CryptoGames.LibsignalSession.RatchetState.advanceChain,
    CryptoGames.LibsignalSession.RatchetState.setReceiverChainKey,
    CryptoGames.LibsignalSession.RatchetState.findReceiverChainIndex,
    List.findIdx?, List.findIdx?.go]
  simp only [show ¬ ((0#32 : BitVec 32) < 0#32) by decide,
    show ((0#32 : BitVec 32) - 0#32).toNat = 0 by decide,
    Nat.not_lt_zero, ↓reduceIte, CryptoGames.LibsignalSession.RatchetState.advanceChain]
  dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
    StateT.bind, StateT.pure, ExceptT.lift, Functor.map, StateT.map,
    CryptoGames.LibsignalSession.liftE, StateT.get, StateT.set]
  rw [hnext]
  dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
    StateT.bind, StateT.pure, ExceptT.lift, Functor.map, StateT.map,
    CryptoGames.LibsignalSession.liftE, StateT.get, StateT.set, List.findIdx?.go]
  simp only [hrc, List.findIdx?.go, beq_self_eq_true, ↓reduceIte, List.getElem?_cons_zero, List.set]
  dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
    StateT.bind, StateT.pure, StateT.map, StateT.set]

/-- Direct witness rule for `handshakeDecPrekeyEval` returning `.ok` on a fresh v4 pre-key
message with Kyber key `(1, 1)` and no one-time pre-key. -/
theorem handshakeDecPrekeyEval_ok_of
    (F : ShaCompress) (K : MlKem)
    (pops : LibsignalBinary.Proofs.Cli.ExtDepsProtocol.CliProtocolModelOps)
    (sops : LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.CliStoresSpqrOps)
    (entries : Arm64.FsPath → Option Arm64.FsEntry)
    (pm : CryptoGames.LibsignalSessionApi.PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8) (tape : List (BitVec 8))
    (sd sdAfter : LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoSessionData)
    (pt : List (BitVec 8))
    (ot' lr' : LibsignalBinary.Proofs.Cli.HrmSpecs.DirChanges) (serBs : List (BitVec 8))
    (hload : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession sops.sessDec
      entries [] rName rDev = some none)
    (hproc : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeProcessPrekeyEval
      pops entries pm rName lName [] [] [] [] [] [] none =
      some ([], sd, some (1#32, 1#32), none))
    (hsv : sd.sessionVersion = 4#32)
    (hmv : pm.message.messageVersion = 4#8)
    (htry : LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState F K pops
      sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape =
      .ok (pt, sdAfter))
    (hmark : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalMarkKyberUsed entries [] []
      1#32 1#32 pm.baseKey = (true, ot', lr'))
    (hser : sops.sessEnc [] (some sdAfter) = some serBs) :
    LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyEval F K pops sops
      entries pm rName rDev lName lDev [] [] [] [] [] [] [] tape =
      .ok (pt, [], [(rName, pm.identityKey.publicKey.serialize)], ot', lr', [],
        [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes rName rDev, serBs)]) := by
  unfold LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyEval
  rw [hload]; dsimp only
  rw [hproc]; dsimp only
  rw [hsv, hmv]
  simp only [show ((4#32 : BitVec 32) == 0#32) = false from rfl,
    show ((4#32 : BitVec 32) != (4#8 : BitVec 8).zeroExtend 32) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, htry, hmark, hser]
  rfl

end BugInjection.Proofs.Computational.SynPqxdh.CommonWitness
