/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeGapDh -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeSig -- proof-setup: allow-public-import

/-!
# Hoisted `pow8` Helpers for the `AuthHandshake` State (E8 lane A2)

Copies of the `AuthHs` primitive-querying helpers in which the `pow8` of the wire-supplied key
argument is computed once, before the bounded scan, instead of once per scanned entry.

* `findHonestHC`, `isGameSpkHC`, `isGameOpkHC` compute `pow8 pk` first; each iteration then
  queries only `pow8` of the honest stored key (a constant-size argument) and compares.
* `resolveSigPkHC`, `honestPeerHC`, `koskBundleOkPowsHC` and `extractHC` are the corresponding
  callers with the hoisted scans substituted.

The pre-existing helpers and their proofs are unchanged.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security.ReductionDsl.AuthHs

open _root_.ReductionDsl (Ty Var Expr Comp)
open SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B)

section HoistHelpers

variable (S : Setup) (K : Nat) {Γ Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}

/-- `findHonestC` with `pow8 ik` computed once before the scan. -/
@[expose] def findHonestHC (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ (B 32)) :
    Comp pqxdhOps pqPrimIface Δ (.opt (.prod .nat principalEntryTy)) :=
  bindV (.queryPrim .pow8 ik) fun p1 =>
    findMV (min K S.N_dh) (stPrin (v st)) fun e =>
      bindV (.queryPrim .pow8 (peIkAPk (.snd (v e)))) fun p2 =>
        .ret (.bytesBeq (v p1) (v p2))

/-- `isGameSpkC` with `pow8 pk` computed once before the scan. -/
@[expose] def isGameSpkHC (st : Var Γ authStateTy) [Ext Γ Δ] (pk : Expr pqxdhOps Δ (B 32)) :
    Comp pqxdhOps pqPrimIface Δ .bool :=
  bindV (.queryPrim .pow8 pk) fun p2 =>
    anyMV (min K S.N_dh) (stSpks (v st)) fun e =>
      bindV (.queryPrim .pow8 (sbSpkPk (.snd (v e)))) fun p1 => .ret (.bytesBeq (v p1) (v p2))

/-- `isGameOpkC` with `pow8 pk` computed once before the scan. -/
@[expose] def isGameOpkHC (st : Var Γ authStateTy) [Ext Γ Δ] (pk : Expr pqxdhOps Δ (B 32)) :
    Comp pqxdhOps pqPrimIface Δ .bool :=
  bindV (.queryPrim .pow8 pk) fun p2 =>
    anyMV (min K S.N_dh) (stOpks (v st)) fun e =>
      bindV (.queryPrim .pow8 (oeOpkPk (.snd (v e)))) fun p1 => .ret (.bytesBeq (v p1) (v p2))

/-- `koskBundleOkPowsC` over the hoisted scans. -/
@[expose] def koskBundleOkPowsHC (st : Var Γ₁ authStateTy) (pows : Var Γ₂ (.list (.prod (B 32) (B 32))))
    (bu : Var Γ₃ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    Comp pqxdhOps pqPrimIface Δ .bool :=
  bindV (findHonestHC S K st (buIkB (v bu))) fun f =>
  bindV (isAdvPowsC K pows (buIkB (v bu))) fun idA =>
  bindV (isGameSpkHC S K st (buSpkB (v bu))) fun spkG =>
  bindV (isAdvPowsC K pows (buSpkB (v bu))) fun spkA =>
  caseOptV (buOpkB (v bu))
    (.ret (.boolAnd (.boolAnd (.boolOr (isSomeE (v f)) (v idA)) (.boolOr (v spkG) (v spkA)))
      (.litBool true)))
    fun o =>
      bindV (isGameOpkHC S K st (.snd (v o))) fun opkG =>
      bindV (isAdvPowsC K pows (.snd (v o))) fun opkA =>
      .ret (.boolAnd (.boolAnd (.boolOr (isSomeE (v f)) (v idA)) (.boolOr (v spkG) (v spkA)))
        (.boolOr (v opkG) (v opkA)))

/-- `resolveSigPkC` over `findHonestHC`. -/
@[expose] def resolveSigPkHC (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ (B 32)) :
    Comp pqxdhOps pqPrimIface Δ (B 32) :=
  letV ik fun ik =>
  bindV (findHonestHC S K st (v ik)) fun f =>
  .ret (eCaseOpt (v f) (v ik) fun e => peIkSignPk (.snd (v e)))

/-- `honestPeerC` over `findHonestHC`. -/
@[expose] def honestPeerHC (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ (B 32)) :
    Comp pqxdhOps pqPrimIface Δ (.opt .nat) :=
  bindV (findHonestHC S K st ik) fun f =>
  .ret (eCaseOpt (v f) .noneE fun e =>
    .ite (.boolNot (peCorrupted (.snd (v e)))) (.someE (.fst (v e))) .noneE)

/-- `extractB5C` over `honestPeerHC` with B5 wire-length guard and `bytesTakeK` clamps. -/
@[expose] def extractHC (tp : Var Γ₁ .nat) (tpk : Var Γ₂ (B 32)) (st : Var Γ₃ authStateTy)
    (bu : Var Γ₄ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    Comp pqxdhOps pqPrimIface Δ (.opt (.prod (B 1569) (B 64))) :=
  .iteC (bundleLenOkE (v bu))
    (bindV (honestPeerHC S K st (buIkB (v bu))) fun peer =>
     bindV (.queryPrim (.sigVerify 33)
         (.pair (v tpk) (.pair (encEC (.bytesTakeK 32 (buSpkB (v bu))))
           (.bytesTakeK 64 (buSpkSig (v bu))))))
       fun v1 =>
     bindV (.queryPrim (.sigVerify 1569)
         (.pair (v tpk) (.pair (encKEM (.bytesTakeK 1568 (buPqspkB (v bu))))
           (.bytesTakeK 64 (buPqspkSig (v bu))))))
       fun v2 =>
     .ret (eCaseOpt (v peer) .noneE fun k =>
       .ite (natEq (v k) (v tp))
         (.ite (.boolAnd (v v1) (.boolNot (eAny K (stSpks (v st)) fun b =>
             .boolAnd (natEq (.fst (.fst (v b))) (v k))
               (.bytesBeq (sbSpkPk (.snd (v b))) (buSpkB (v bu))))))
           (.someE (.pair (.bytesWiden 33 1536 (encEC (.bytesTakeK 32 (buSpkB (v bu)))))
             (.bytesTakeK 64 (buSpkSig (v bu)))))
           (.ite (.boolAnd (v v2) (.boolNot (eAny K (stSpks (v st)) fun b =>
               .boolAnd (natEq (.fst (.fst (v b))) (v k))
                 (.bytesBeq (sbPqspkPk (.snd (v b))) (buPqspkB (v bu))))))
             (.someE (.pair (encKEM (.bytesTakeK 1568 (buPqspkB (v bu))))
               (.bytesTakeK 64 (buPqspkSig (v bu)))))
             .noneE))
         .noneE))
    (.ret .noneE)

end HoistHelpers

end SignalPqxdh.Security.ReductionDsl.AuthHs
