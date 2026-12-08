/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberDefs
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberKey
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberMat01
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberMat23
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberRow0
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberSplit

/-!
# Pure `Symbolic`-Free Certified X25519 & Kyber-1024 Primitives (`Tier1b.RealCryptoCerts`)

Provides `rfl_kernel`-certified O(1) evaluations of `x25519PubFromSecretRef`, `x25519Ref`,
`kyber1024EncapsVec`, and `kyber1024DecapsVec` on the concrete Wave 2 witness keys, with
ZERO transitive `Symbolic.*` imports (reusing only the pure `CompHooks0RealKeccak` /
`CompHooks0RealKyber{Defs,Lits,Split,Key,Mat01,Mat23,Row0}` carriers).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.Tier1b.RealCryptoCerts

open scoped LibsignalBinary.Proofs.Common.RflKernel
open VerifiedLibraries.Common (
  p25519 fpAdd fpSub fpMul fpSq fpInv modPowLoop natToLeBytes clampScalar
)
open CryptoGames.RFC7748 (
  MontProjPoint a24 decodeU255 montDiffAddAndDouble montLadderLoop x25519
  x25519Basepoint x25519Ladder x25519PubFromSecretRef x25519Pubkey x25519Ref
)
open CryptoGames.MLKEM (
  Poly byteDecodeMod kyber1024Decaps kyber1024DecapsVec kyber1024Encaps kyber1024EncapsVec
  sampleMatrixWith sampleNtt
)
open CryptoGames.SHA3 (sha3_256List)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  arrayGetDFast arrayGetDFast_eq arrayOfFnFast_eq forceListBV8 forceListBV8_eq
  leBytesFast leBytesFast_length sha3_256Fast sha3_256Fast_eq sha3_512Fast sha3_512Fast_eq
  shake256Fast shake256Fast_eq withForcedNat withForcedNat_eq
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs (
  byteDecodeModFast_eq checkMatrixRowFast checkMatrixRowFast_sound
  indCpaEncryptPrecomp_eq toByteVec_toList_of_length
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberKey (kyber_key_lits_ok)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (
  compKyberATLit compKyberCt0 compKyberCt0_length compKyberE0 compKyberHPkLit
  compKyberPk compKyberPk_length compKyberSHatLit compKyberSk compKyberSs0
  compKyberSs0_length compKyberTHatLit
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberMat01 (kyber_mat_01_ok)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberMat23 (kyber_mat_23_ok)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberRow0 (kyber_row0_enc_ok)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberSplit (
  checkKyberKeyLits checkKyberRowEnc
)

/-! ## 1. Pure Forced-`Nat` RFC 7748 X25519 Ladder -/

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
    ∀ (fuel base exp m acc : Nat), modPowLoopFast fuel base exp m acc = modPowLoop fuel base exp m acc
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
  withForcedNat (fpMul a24 E) fun a24E =>
  withForcedNat (fpAdd AA a24E) fun AAa24E =>
  withForcedNat (fpMul E AAa24E) fun W2 =>
  withForcedNat (fpAdd DA CB) fun DACB =>
  withForcedNat (fpSq DACB) fun U3 =>
  withForcedNat (fpSub DA CB) fun DAsCB =>
  withForcedNat (fpSq DAsCB) fun DAsCB2 =>
  withForcedNat (fpMul u1 DAsCB2) fun W3 =>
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

private theorem x25519LadderFast_eq (k u : Nat) : x25519LadderFast k u = x25519Ladder k u := by
  unfold x25519LadderFast x25519Ladder
  simp only [withForcedNat_eq, montLadderLoopFast_eq, fpInvFast_eq]

@[expose] def x25519Fast (scalar uBytes : List (BitVec 8)) : List (BitVec 8) :=
  withForcedNat (clampScalar scalar) fun k =>
  withForcedNat (decodeU255 uBytes) fun u =>
  withForcedNat (x25519LadderFast k u) fun out =>
  natToLeBytes 32 out

theorem x25519Fast_eq (scalar uBytes : List (BitVec 8)) :
    x25519Fast scalar uBytes = x25519 scalar uBytes := by
  unfold x25519Fast x25519
  simp only [withForcedNat_eq, x25519LadderFast_eq]

/-! ## 2. Certified Concrete X25519 Keys (`1, 3, 4, 6`) & Bidirectional DH Table -/

@[expose] def certSk1Bytes : List (BitVec 8) :=
  leBytesFast 32 0x5ebeb27d522a4e8b1b9ec6ebbda97281992ffac69a7acd4c118e846ea93bc948

@[expose] def certSk3Bytes : List (BitVec 8) :=
  leBytesFast 32 0x6385622579df091d9039fcd19c5dd34f7a2af4f99132c5932ff0a06b4bd52080

@[expose] def certSk4Bytes : List (BitVec 8) :=
  leBytesFast 32 0x5e9c4282ed6763a8c28ebb7233e51d1950937b3041d5d4ac13ac2650f5f8df00

@[expose] def certSk6Bytes : List (BitVec 8) :=
  leBytesFast 32 0x549ffe504bfdab7f6ec624aa856858679cde98852e60034bba69ec90eb4fef88

@[expose] def certPk1Bytes : List (BitVec 8) :=
  leBytesFast 32 0x4dc349100e5b5e487b92852d337badcba1b1139305b83213f7868f2c4f90bbab

@[expose] def certPk3Bytes : List (BitVec 8) :=
  leBytesFast 32 0x1814e39f6c4912ea4cff03837272d451a1ac17771cbf3a0572c2e6bc9688b8b6

@[expose] def certPk4Bytes : List (BitVec 8) :=
  leBytesFast 32 0x627fac8bff0348b0c032b515e585e882aa28244c58ceadfb6f2c8876f3506df7

@[expose] def certPk6Bytes : List (BitVec 8) :=
  leBytesFast 32 0x3876d0f225aa2d85682498e61e2fe97bc189e4815c96aee21e8218cf997b078f

@[expose] def certDh14Bytes : List (BitVec 8) :=
  leBytesFast 32 0x54151271fa3dd6f78b354f259b6c06bad17e64fc6967b26f10367cff0436cdf3

@[expose] def certDh36Bytes : List (BitVec 8) :=
  leBytesFast 32 0x7707b1a8208d0492fce5307d23fe5b81e8943766928eb6d041f35cad4df47188

@[expose] def certDh46Bytes : List (BitVec 8) :=
  leBytesFast 32 0x0a2243eb8bcdb7e8ea5b789c1e176f460f7589421241238bef591bd268baa0d8

@[expose] def certSk1 : List.Vector (BitVec 8) 32 := ⟨certSk1Bytes, leBytesFast_length 32 _⟩
@[expose] def certSk3 : List.Vector (BitVec 8) 32 := ⟨certSk3Bytes, leBytesFast_length 32 _⟩
@[expose] def certSk4 : List.Vector (BitVec 8) 32 := ⟨certSk4Bytes, leBytesFast_length 32 _⟩
@[expose] def certSk6 : List.Vector (BitVec 8) 32 := ⟨certSk6Bytes, leBytesFast_length 32 _⟩

@[expose] def certPk1 : List.Vector (BitVec 8) 32 := ⟨certPk1Bytes, leBytesFast_length 32 _⟩
@[expose] def certPk3 : List.Vector (BitVec 8) 32 := ⟨certPk3Bytes, leBytesFast_length 32 _⟩
@[expose] def certPk4 : List.Vector (BitVec 8) 32 := ⟨certPk4Bytes, leBytesFast_length 32 _⟩
@[expose] def certPk6 : List.Vector (BitVec 8) 32 := ⟨certPk6Bytes, leBytesFast_length 32 _⟩

@[expose] def certDh14 : List.Vector (BitVec 8) 32 := ⟨certDh14Bytes, leBytesFast_length 32 _⟩
@[expose] def certDh36 : List.Vector (BitVec 8) 32 := ⟨certDh36Bytes, leBytesFast_length 32 _⟩
@[expose] def certDh46 : List.Vector (BitVec 8) 32 := ⟨certDh46Bytes, leBytesFast_length 32 _⟩

private theorem cert_x25519_clamped_ok :
    ((CryptoGames.Ratchet.clampScalar certSk1 == certSk1) &&
     (CryptoGames.Ratchet.clampScalar certSk3 == certSk3) &&
     (CryptoGames.Ratchet.clampScalar certSk4 == certSk4) &&
     (CryptoGames.Ratchet.clampScalar certSk6 == certSk6)) = true := by
  rfl_kernel

private theorem cert_x25519_pubs_ok :
    ((x25519Fast certSk1Bytes x25519Basepoint == certPk1Bytes) &&
     (x25519Fast certSk3Bytes x25519Basepoint == certPk3Bytes) &&
     (x25519Fast certSk4Bytes x25519Basepoint == certPk4Bytes) &&
     (x25519Fast certSk6Bytes x25519Basepoint == certPk6Bytes)) = true := by
  rfl_kernel

private theorem cert_x25519_dh_fwd_ok :
    ((x25519Fast certSk1Bytes certPk4Bytes == certDh14Bytes) &&
     (x25519Fast certSk6Bytes certPk3Bytes == certDh36Bytes) &&
     (x25519Fast certSk6Bytes certPk4Bytes == certDh46Bytes)) = true := by
  rfl_kernel

private theorem cert_x25519_dh_rev_ok :
    ((x25519Fast certSk4Bytes certPk1Bytes == certDh14Bytes) &&
     (x25519Fast certSk3Bytes certPk6Bytes == certDh36Bytes) &&
     (x25519Fast certSk4Bytes certPk6Bytes == certDh46Bytes)) = true := by
  rfl_kernel

theorem certSk1_clamped : CryptoGames.Ratchet.clampScalar certSk1 = certSk1 := by
  have h := cert_x25519_clamped_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

theorem certSk3_clamped : CryptoGames.Ratchet.clampScalar certSk3 = certSk3 := by
  have h := cert_x25519_clamped_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.2

theorem certSk4_clamped : CryptoGames.Ratchet.clampScalar certSk4 = certSk4 := by
  have h := cert_x25519_clamped_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

theorem certSk6_clamped : CryptoGames.Ratchet.clampScalar certSk6 = certSk6 := by
  have h := cert_x25519_clamped_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

private theorem x25519Pub_eq_of_fast {sk pk : List.Vector (BitVec 8) 32}
    (h : x25519Fast sk.toList x25519Basepoint = pk.toList) :
    x25519PubFromSecretRef sk = pk := by
  apply List.Vector.eq
  change x25519 sk.toList x25519Basepoint = pk.toList
  rw [← x25519Fast_eq]
  exact h

private theorem x25519Ref_eq_of_fast {sk pk dh : List.Vector (BitVec 8) 32}
    (h : x25519Fast sk.toList pk.toList = dh.toList) :
    x25519Ref sk pk = dh := by
  apply List.Vector.eq
  change x25519 sk.toList pk.toList = dh.toList
  rw [← x25519Fast_eq]
  exact h

theorem certPk1_eq_ref : x25519PubFromSecretRef certSk1 = certPk1 := by
  have h := cert_x25519_pubs_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact x25519Pub_eq_of_fast h.1.1.1

theorem certPk3_eq_ref : x25519PubFromSecretRef certSk3 = certPk3 := by
  have h := cert_x25519_pubs_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact x25519Pub_eq_of_fast h.1.1.2

theorem certPk4_eq_ref : x25519PubFromSecretRef certSk4 = certPk4 := by
  have h := cert_x25519_pubs_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact x25519Pub_eq_of_fast h.1.2

theorem certPk6_eq_ref : x25519PubFromSecretRef certSk6 = certPk6 := by
  have h := cert_x25519_pubs_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact x25519Pub_eq_of_fast h.2

theorem certDh14_eq_ref : x25519Ref certSk1 certPk4 = certDh14 := by
  have h := cert_x25519_dh_fwd_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact x25519Ref_eq_of_fast h.1.1

theorem certDh63_eq_ref : x25519Ref certSk6 certPk3 = certDh36 := by
  have h := cert_x25519_dh_fwd_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact x25519Ref_eq_of_fast h.1.2

theorem certDh64_eq_ref : x25519Ref certSk6 certPk4 = certDh46 := by
  have h := cert_x25519_dh_fwd_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact x25519Ref_eq_of_fast h.2

theorem certDh41_eq_ref : x25519Ref certSk4 certPk1 = certDh14 := by
  have h := cert_x25519_dh_rev_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact x25519Ref_eq_of_fast h.1.1

theorem certDh36_eq_ref : x25519Ref certSk3 certPk6 = certDh36 := by
  have h := cert_x25519_dh_rev_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact x25519Ref_eq_of_fast h.1.2

theorem certDh46_eq_ref : x25519Ref certSk4 certPk6 = certDh46 := by
  have h := cert_x25519_dh_rev_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact x25519Ref_eq_of_fast h.2

/-! ## 3. Certified Kyber-1024 Row 0 (`compKyberPk` / `compKyberSk` / `compKyberE0`) -/

private theorem list_eq_of_map {α β : Type} {f : α → β} (hinj : Function.Injective f) :
    ∀ {xs ys : List α}, xs.map f = ys.map f → xs = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    injection h with hxy htl
    rw [hinj hxy, list_eq_of_map hinj htl]

private theorem arrayPoly_eq_of_map_toList {v : Array Poly} {n : Nat} {f : Nat → Poly}
    (h : v.toList.map Array.toList = (List.range n).map (fun i => (f i).toList)) :
    v = Array.ofFn (n := n) fun ⟨i, _⟩ => f i := by
  have hinj : Function.Injective (Array.toList (α := Nat)) :=
    fun ⟨a⟩ ⟨b⟩ hab => congrArg Array.mk hab
  have hlist : v.toList = (List.range n).map f := by
    apply list_eq_of_map hinj
    rw [List.map_map]
    exact h
  rcases v with ⟨xs⟩
  dsimp only at hlist
  subst hlist
  exact arrayOfFnFast_eq n f

private theorem kyber_aMat_eq_of_rows {aMat : Array (Array Poly)} {rho : List (BitVec 8)}
    (hlen : aMat.size = 4)
    (hm01 : (checkMatrixRowFast 4 0 rho false (arrayGetDFast aMat 0 (Array.mk [])) &&
             checkMatrixRowFast 4 1 rho false (arrayGetDFast aMat 1 (Array.mk []))) = true)
    (hm23 : (checkMatrixRowFast 4 2 rho false (arrayGetDFast aMat 2 (Array.mk [])) &&
             checkMatrixRowFast 4 3 rho false (arrayGetDFast aMat 3 (Array.mk []))) = true) :
    aMat = sampleMatrixWith sampleNtt 4 rho false := by
  rcases (Bool.and_eq_true _ _).mp hm01 with ⟨hm0, hm1⟩
  rcases (Bool.and_eq_true _ _).mp hm23 with ⟨hm2, hm3⟩
  unfold sampleMatrixWith
  apply Array.ext
  · rw [hlen, Array.size_ofFn]
  · intro r hr1 hr2
    rw [Array.getElem_ofFn]
    have hget : aMat[r]'hr1 = arrayGetDFast aMat r (Array.mk []) := by
      rw [arrayGetDFast_eq]; simp [Array.getD, hr1]
    have hr : r < 4 := by simpa using hr2
    rcases r with _ | _ | _ | _ | r
    · rw [hget, checkMatrixRowFast_sound hm0]
    · rw [hget, checkMatrixRowFast_sound hm1]
    · rw [hget, checkMatrixRowFast_sound hm2]
    · rw [hget, checkMatrixRowFast_sound hm3]
    · omega

private def checkKyberRowSs (hPk e ctExp ssExp : List (BitVec 8)) : Bool :=
  forceListBV8 hPk fun hPk =>
  forceListBV8 e fun e =>
  forceListBV8 ctExp fun ctExp =>
  forceListBV8 ssExp fun ssExp =>
  forceListBV8 (sha3_256Fast (e.take 32)) fun m =>
  forceListBV8 (sha3_512Fast (m ++ hPk)) fun kr =>
  let kBar := kr.take 32
  shake256Fast 32 (kBar ++ sha3_256Fast ctExp) == ssExp

private theorem cert_kyber_row0_ss_ok :
    checkKyberRowSs compKyberHPkLit compKyberE0 compKyberCt0 compKyberSs0 = true := by
  rfl_kernel

private theorem cert_kyber_row0_enc_unpacked :
    kyber1024Encaps compKyberPk compKyberE0 = (compKyberCt0, compKyberSs0) := by
  have hkey := kyber_key_lits_ok
  unfold checkKyberKeyLits at hkey
  rw [forceListBV8_eq, forceListBV8_eq] at hkey
  rcases (Bool.and_eq_true _ _).mp hkey with ⟨hkey4, _⟩
  rcases (Bool.and_eq_true _ _).mp hkey4 with ⟨hkey3, _⟩
  rcases (Bool.and_eq_true _ _).mp hkey3 with ⟨hkey2, hhPk'⟩
  rcases (Bool.and_eq_true _ _).mp hkey2 with ⟨hkey1, _⟩
  rcases (Bool.and_eq_true _ _).mp hkey1 with ⟨hlen', htHat'⟩
  have haTrans : compKyberATLit =
      sampleMatrixWith sampleNtt 4 ((compKyberPk.drop 1536).take 32) false :=
    kyber_aMat_eq_of_rows (beq_iff_eq.mp hlen') kyber_mat_01_ok kyber_mat_23_ok
  have htHat : compKyberTHatLit =
      Array.ofFn (n := 4) fun ⟨i, _⟩ => byteDecodeMod 12 ((compKyberPk.drop (384 * i)).take 384) := by
    rw [arrayPoly_eq_of_map_toList (beq_iff_eq.mp htHat')]
    apply congrArg (Array.ofFn (n := 4)); funext ⟨i, _⟩; exact byteDecodeModFast_eq 12 _
  have hhPk : compKyberHPkLit = sha3_256List compKyberPk := by
    rw [beq_iff_eq.mp hhPk', sha3_256Fast_eq]
  have henc := kyber_row0_enc_ok
  unfold checkKyberRowEnc at henc
  simp only [forceListBV8_eq] at henc
  have hct := beq_iff_eq.mp henc
  have hss_chk := cert_kyber_row0_ss_ok
  unfold checkKyberRowSs at hss_chk
  simp only [forceListBV8_eq] at hss_chk
  have hss := beq_iff_eq.mp hss_chk
  have hpk_take : compKyberPk.take 1568 = compKyberPk :=
    List.take_of_length_le (by rw [compKyberPk_length])
  have henc_pre := indCpaEncryptPrecomp_eq 4 11 5 compKyberPk
    (CryptoGames.SHA3.sha3_256List (compKyberE0.take 32))
    ((CryptoGames.SHA3.sha3_512List
      (CryptoGames.SHA3.sha3_256List (compKyberE0.take 32) ++
        CryptoGames.SHA3.sha3_256List compKyberPk)).drop 32 |>.take 32)
    compKyberATLit compKyberTHatLit haTrans htHat
  rw [hhPk, sha3_256Fast_eq, sha3_512Fast_eq] at hct
  rw [hhPk, sha3_256Fast_eq, sha3_512Fast_eq, shake256Fast_eq] at hss
  rw [henc_pre] at hct
  dsimp only at hct
  have hencW : CryptoGames.MLKEM.kyber1024EncapsWith sampleNtt compKyberPk compKyberE0 =
      (compKyberCt0, compKyberSs0) := by
    unfold CryptoGames.MLKEM.kyber1024EncapsWith
    dsimp only
    rw [hpk_take, hct, hss]
  unfold kyber1024Encaps
  rw [hencW]
  dsimp only
  rw [toByteVec_toList_of_length compKyberCt0_length, toByteVec_toList_of_length compKyberSs0_length]

theorem compKyberSk_length : compKyberSk.length = 3168 := by
  unfold compKyberSk
  rw [List.length_drop, leBytesFast_length]

theorem compKyberE0_length : compKyberE0.length = 32 :=
  leBytesFast_length 32 _

theorem certKyberEncaps_e0 (rand : List.Vector (BitVec 8) 32) (hr : rand.toList = compKyberE0) :
    kyber1024EncapsVec ⟨compKyberPk, compKyberPk_length⟩ rand =
      (⟨compKyberCt0, compKyberCt0_length⟩, ⟨compKyberSs0, compKyberSs0_length⟩) := by
  apply Prod.ext <;> apply List.Vector.eq
  · change (kyber1024Encaps compKyberPk rand.toList).1 = compKyberCt0
    rw [hr, cert_kyber_row0_enc_unpacked]
  · change (kyber1024Encaps compKyberPk rand.toList).2 = compKyberSs0
    rw [hr, cert_kyber_row0_enc_unpacked]

end BugInjection.Proofs.Computational.Tier1b.RealCryptoCerts
