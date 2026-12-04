/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeShCr -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoist -- proof-setup: allow-public-import

/-!
# Hoisted `pow8` Helpers for the `Auth` ShCr Reduction (E8 lane A2)

`koskBundleOkHC`, `preCheckHC` and `checkSigsHC` are the `AuthHs` helpers `koskBundleOkC`,
`preCheckC` and `checkSigsC` over the hoisted scans `findHonestHC`/`isGameSpkHC`/`isGameOpkHC`
(`AuthHandshakeHoist`), in which `pow8` of the wire-supplied key is computed once before the scan.
The pre-existing helpers and their proofs are unchanged.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security.ReductionDsl.AuthHs

open _root_.ReductionDsl hiding B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security SignalPqxdh.Security.ReductionDsl
open OracleSpec OracleComp

section HoistHelpers

variable (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}


/-- `koskBundleOkC` over the hoisted scans. -/
@[expose] def koskBundleOkHC (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    Comp pqxdhOps pqPrimIface Δ .bool :=
  bindV (findHonestHC S K st (buIkB (v bu))) fun f =>
  bindV (isAdvRegC K st (buIkB (v bu))) fun idA =>
  bindV (isGameSpkHC S K st (buSpkB (v bu))) fun spkG =>
  bindV (isAdvRegC K st (buSpkB (v bu))) fun spkA =>
  caseOptV (buOpkB (v bu))
    (.ret (.boolAnd (.boolAnd (.boolOr (isSomeE (v f)) (v idA)) (.boolOr (v spkG) (v spkA)))
      (.litBool true)))
    fun o =>
      bindV (isGameOpkHC S K st (.snd (v o))) fun opkG =>
      bindV (isAdvRegC K st (.snd (v o))) fun opkA =>
      .ret (.boolAnd (.boolAnd (.boolOr (isSomeE (v f)) (v idA)) (.boolOr (v spkG) (v spkA)))
        (.boolOr (v opkG) (v opkA)))

/-- `preCheckC` over `findHonestHC`/`koskBundleOkHC`. -/
@[expose] def preCheckHC (opk : Bool) (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : Comp pqxdhOps pqPrimIface Δ (.opt pauseTy) :=
  letV (.fst (.snd (.snd (v x)))) fun bu =>
  letV (.fst (.snd (.snd (.snd (v x))))) fun m0 =>
  letV (.snd (.snd (.snd (.snd (v x))))) fun m1 =>
  letV (if opk then .inl (.pair (.fst (v x)) (.fst (.snd (v x))))
    else .inr (.inl (.pair (.fst (v x)) (.fst (.snd (v x)))))) fun sid =>
  .iteC (.boolNot (natEq (.bytesLen (v m0)) (.bytesLen (v m1)))) (.ret .noneE) <|
  .iteC (eAny K (stUsedS (v st)) fun e => sidEq (v e) (v sid)) (.ret .noneE) <|
  caseOptV (eFind K (stPrin (v st)) fun e => natEq (.fst (v e)) (.fst (v x))) (.ret .noneE)
    fun uE =>
  bindV (findHonestHC S K st (buIkB (v bu))) fun pp =>
  letV (eCaseOpt (v pp) (.litBool false) fun p => .boolNot (peCorrupted (.snd (v p))))
    fun fresh =>
  .iteC (.boolAnd (.boolNot (v fresh)) (.boolNot (.bytesBeq (v m0) (v m1)))) (.ret .noneE) <|
  bindV (koskBundleOkHC S K st bu) fun ok =>
  .iteC (.boolNot (v ok)) (.ret .noneE) <|
  .ret (.someE (.pair (v sid) (.pair (v bu) (.pair (.pair (v m0) (v m1))
    (.pair (.snd (v uE)) (.pair (v pp)
      (.ite (v fresh) (.ite (stSecb (v st)) (v m1) (v m0)) (v m0))))))))

/-- `checkSigsC` over `resolveSigPkHC`. -/
@[expose] def checkSigsHC (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] : Comp pqxdhOps pqPrimIface Δ .bool :=
  bindV (resolveSigPkHC S K st (buIkB (v bu))) fun spk =>
  bindV (.queryPrim (.sigVerify 33)
      (.pair (v spk) (.pair (encEC (buSpkB (v bu))) (buSpkSig (v bu)))))
    fun v1 =>
  bindV (.queryPrim (.sigVerify 1569)
      (.pair (v spk) (.pair (encKEM (buPqspkB (v bu))) (buPqspkSig (v bu)))))
    fun v2 =>
  .ret (.boolAnd (v v1) (v v2))

end HoistHelpers

end SignalPqxdh.Security.ReductionDsl.AuthHs
