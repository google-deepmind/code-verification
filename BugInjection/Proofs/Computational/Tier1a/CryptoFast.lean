/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import LibsignalBinary.Specifications.CryptoGames.RealParams

/-!
# Forced-`Nat` Kernel Evaluators for RFC 7748 X25519 (`CryptoFast`)

Pure `LibsignalBinary`-only forced-`Nat` wrappers for `x25519` / `x25519Ref` /
`x25519PubFromSecretRef` that eliminate call-by-name thunk duplication during
Lean kernel reduction (`rfl_kernel` / `decide +kernel`).
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.CryptoFast

open VerifiedLibraries.Common (
  p25519 fpAdd fpSub fpMul fpSq fpInv modPowLoop natToLeBytes clampScalar
)
open CryptoGames.RFC7748 (
  MontProjPoint a24 decodeU255 montDiffAddAndDouble montLadderLoop x25519
  x25519Basepoint x25519Ladder x25519PubFromSecretRef x25519Pubkey x25519Ref
)

/-- Force `n : Nat` to WHNF before applying continuation `k`. -/
def withForcedNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  @Nat.casesOn (fun _ => α) n (k 0) (fun m => k (Nat.add m 1))

theorem withForcedNat_eq {α : Type} (n : Nat) (k : Nat → α) :
    withForcedNat n k = k n := by
  cases n <;> rfl

def modPowLoopFast : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m, acc => acc % m
  | fuel + 1, base, exp, m, acc =>
    if exp == 0 then acc % m
    else
      withForcedNat (if exp % 2 == 1 then (acc * base) % m else acc) fun a' =>
      withForcedNat ((base * base) % m) fun b' =>
      withForcedNat (exp / 2) fun e' =>
      modPowLoopFast fuel b' e' m a'

private theorem modPowLoopFast_eq :
    ∀ (fuel base exp m acc : Nat),
      modPowLoopFast fuel base exp m acc = modPowLoop fuel base exp m acc
  | 0, _, _, _, _ => rfl
  | fuel + 1, base, exp, m, acc => by
    simp only [modPowLoopFast, modPowLoop]
    split
    · rfl
    · simp only [withForcedNat_eq, modPowLoopFast_eq fuel]

def fpInvFast (a : Nat) : Nat :=
  modPowLoopFast 256 (a % p25519) (p25519 - 2) p25519 1

private theorem fpInvFast_eq (a : Nat) : fpInvFast a = fpInv a :=
  modPowLoopFast_eq 256 (a % p25519) (p25519 - 2) p25519 1

def montDiffAddAndDoubleFast (u1 : Nat) (P Q : MontProjPoint) :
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

def montLadderLoopFast :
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

def x25519LadderFast (k u : Nat) : Nat :=
  withForcedNat (u % p25519) fun u1 =>
  let res := montLadderLoopFast 255 k u1 ⟨1, 0⟩ ⟨u1, 1⟩
  withForcedNat (fpInvFast res.W) fun wInv =>
  fpMul res.U wInv

private theorem x25519LadderFast_eq (k u : Nat) :
    x25519LadderFast k u = x25519Ladder k u := by
  unfold x25519LadderFast x25519Ladder
  simp only [withForcedNat_eq, montLadderLoopFast_eq, fpInvFast_eq]

def x25519Fast (scalar uBytes : List (BitVec 8)) : List (BitVec 8) :=
  natToLeBytes 32 (x25519LadderFast (clampScalar scalar) (decodeU255 uBytes))

theorem x25519Fast_eq (scalar uBytes : List (BitVec 8)) :
    x25519Fast scalar uBytes = x25519 scalar uBytes := by
  unfold x25519Fast x25519
  rw [x25519LadderFast_eq]

def x25519RefFast : CryptoGames.Ratchet.X25519Fn :=
  fun sec pub => ⟨x25519Fast sec.toList pub.toList, by simp [x25519Fast, natToLeBytes]⟩

theorem x25519RefFast_eq : x25519RefFast = x25519Ref := by
  funext sec pub
  apply Subtype.ext
  exact x25519Fast_eq sec.toList pub.toList

def x25519PubFast : CryptoGames.LibsignalSession.PubKeyFn :=
  fun sec =>
    ⟨x25519Fast sec.toList x25519Basepoint, by simp [x25519Fast, natToLeBytes]⟩

theorem x25519PubFast_eq : x25519PubFast = x25519PubFromSecretRef := by
  funext sec
  apply Subtype.ext
  exact x25519Fast_eq sec.toList x25519Basepoint

/-- Fast `Crypto` bundle provably equal to `realCrypto`. -/
def fastCrypto : CryptoGames.LibsignalSession.Crypto where
  F := CryptoVerification.LibsignalSpqrV1.sha256Compress
  E := CryptoGames.AES256.aes256Enc
  D := CryptoGames.AES256.aes256Dec
  X := x25519RefFast
  pubKey := x25519PubFast

theorem fastCrypto_eq_realCrypto :
    fastCrypto = CryptoVerification.SignalSession.realCrypto := by
  unfold fastCrypto CryptoVerification.SignalSession.realCrypto
  rw [x25519RefFast_eq, x25519PubFast_eq]

end BugInjection.Proofs.Computational.Tier1a.CryptoFast
