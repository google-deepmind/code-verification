/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalBase
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalLegBase

/-!
# Shared Fast Query Hooks & Certificate Drivers (`PqFastEvalHooks`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Unifies the fast legacy query evaluators (`dom`, `short`, `hon`) and check drivers for
`pqAuthPrimIface`, `pqPrfMkIface`, and `pqPrfHmacIface` across `AuthM5WPrfShapeBase`,
`AuthM5WIntSim`, `AuthM5WCpaSim`, `AuthM5WPrfCoreStatic`, and `PqCanonAuthShcrSim`:

1. Shared 19-tag domain and short-answer guards (`fPTagDomChk`, `fPTagShortChk`);
2. Fast `AuthPrim`, `PrfMk`, and `PrfHmac` query hooks (`fAuthPrimQry*`, `fMkPrimQry*`,
   `fMkQry*`, `fHmPrimQry*`, `fHmQry*`, `fPrimQryHon`) and `*_eq` soundness theorems;
3. Single-step `check*_mapPrim_*`, `check*_mapMk_*`, `check*_mapMkPrim_*`, and `check*_mapHm_*`
   certificate drivers built directly on `evalLegCompFast_eq` and `check*_map_toR`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalHooks

open _root_.ReductionDsl (Comp)
open _root_.SignalPqxdh.Costed
  (AuthPTag hmacPrfOracle msgKeyPrfOracle pqAuthPrimIface pqPrfHmacIface pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (PTag pqPrimIface pqxdhOps)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim aiPrfHmac aiPrfMk embedTy mapComp
  tlAuthPrim tlPrfHmac tlPrfMk)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (BoolAbs OptTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
  (checkFin checkHon1 checkHon2 checkShort checkWp1 checkWp2 checkWpM embedPrim rawPrimLift1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain
  (BaseShp FuelTag LinB RShp WorkP)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim
  (authPTagArgChkDom authPTagArgChkOf authPTagBitCap authPTagHonestOut authPTagShortOut
   authPTagWorstOut pqHmHooksDom pqHmHooksHonest pqHmHooksShort pqMkHooksDom pqMkHooksHonest
   pqMkHooksShort pqPrimHooksDom pqPrimHooksHonest pqPrimHooksShort prfHmacBitCap prfMkBitCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalBase
  (LShp PT bAnd bAnd2_eq bAnd_eq bGuard beq0_iff checkFinL checkFin_map_toR checkHon1L
   checkHon1_map_toR checkHon2L checkHon2_map_toR checkShortL checkShort_map_toR checkWp1L
   checkWp1_map_toR checkWp2L checkWp2_map_toR checkWpML checkWpM_map_toR fLe_raw fLinAdd
   fLinFitsOk fLinFitsOk_eq fLinLeAtMaxM fLinLeAtMaxM_eq fSome_eq_ite_true lOfR lToR
   linFitsOk_const_true nat_add_eq optMap_guard optMap_id_apply workP_add_zero_r)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalLegBase
  (chalToPrimHooks evalCompR_mapHm evalCompR_mapMk evalCompR_mapMkPrim evalCompR_mapPrim
   evalLegCompFast evalLegCompFast_eq evalQryHm evalQryMk evalQryPrim legSmpEval legSmpEval_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG
  (auAuthPrimCapG auPrfHmacCapG auPrfMkCapG)

/-! ## §1. Shared `PTag` Domain, Short-Answer, & Honest Query Helpers -/

/-- Map a legacy `PTag` to its atomic `AuthPTag`. -/
@[expose] def ptagToAuth : PTag → AuthPTag
  | .x25519 => .inl .x25519
  | .x25519Base => .inl .x25519Base
  | .isCanonical => .inl .isCanonical
  | .pow8 => .inl .pow8
  | .sigPkGen => .inl .sigPkGen
  | .sigSign m => .inl (.sigSign m)
  | .sigVerify m => .inl (.sigVerify m)
  | .kemKeyGen => .inl .kemKeyGen
  | .kemEncaps => .inl .kemEncaps
  | .kemDecaps => .inl .kemDecaps
  | .hkdfDerive96 w => .inl (.hkdfDerive96 w)
  | .rootCreateChain => .inr .rootCreateChain
  | .chainKdfSeed => .inr .chainKdfSeed
  | .chainKdfNext => .inr .chainKdfNext
  | .spqrInitSend p c => .inr (.spqrInitSend p c)
  | .spqrInitRecv p c => .inr (.spqrInitRecv p c)
  | .deriveMsgKeys s => .inr (.deriveMsgKeys s)
  | .aeadEnc a m c => .inr (.aeadEnc a m c)
  | .aeadDec a c m => .inr (.aeadDec a c m)

/-- Fast domain argument + capacity check shared across `AuthPrim`, `PrfMk`, `PrfHmac`, and `Gdh`. -/
@[expose] noncomputable def fPTagDomChk : (t : PTag) → LShp (pqPrimIface.dom t) → Bool
  | .x25519, (a, b) | .kemEncaps, (a, b) | .kemDecaps, (a, b) | .rootCreateChain, (a, b) =>
      bAnd (fLinFitsOk a) (fLinFitsOk b)
  | .x25519Base, a | .pow8, a | .isCanonical, a | .sigPkGen, a | .kemKeyGen, a
  | .hkdfDerive96 _, a | .chainKdfSeed, a | .chainKdfNext, a => fLinFitsOk a
  | .sigSign _, (a, (b, c)) | .sigVerify _, (a, (b, c)) =>
      bAnd (fLinFitsOk a) (bAnd (fLinFitsOk b) (fLinFitsOk c))
  | .deriveMsgKeys _, (a, (_, b)) => bAnd (fLinFitsOk a) (fLinFitsOk b)
  | .spqrInitSend _ _, (bk, br) =>
      bAnd (bAnd (fLinLeAtMaxM 32 bk) (fLinLeAtMaxM 32 br)) (bAnd (fLinFitsOk bk) (fLinFitsOk br))
  | .spqrInitRecv _ _, (bk, bm) =>
      bAnd (bAnd (fLinLeAtMaxM 32 bk) (fLinLeAtMaxM 131072 bm)) (bAnd (fLinFitsOk bk) (fLinFitsOk bm))
  | .aeadEnc _ _ _, ((bk1, (bk2, bk3)), (bad, bpt))
  | .aeadDec _ _ _, ((bk1, (bk2, bk3)), (bad, bpt)) =>
      bAnd (fLinLeAtMaxM 131072 bpt)
        (bAnd (bAnd (fLinFitsOk bk1) (bAnd (fLinFitsOk bk2) (fLinFitsOk bk3)))
          (bAnd (fLinFitsOk bad) (fLinFitsOk bpt)))

/-- Parameterized fast short-answer check for `PTag` (`(14563, 260000)` for `AuthPrim`/`Gdh`,
    `(16384, 180000)` for `PrfMk`/`PrfHmac`). -/
@[expose] noncomputable def fPTagShortChk (kCap adCap : ℕ) :
    (t : PTag) → LShp (pqPrimIface.dom t) → Bool
  | .spqrInitSend _ _, (bk, br) => bAnd (fLinLeAtMaxM 32 bk) (fLinLeAtMaxM 32 br)
  | .spqrInitRecv _ _, (bk, bm) => bAnd (fLinLeAtMaxM 32 bk) (fLinLeAtMaxM 131072 bm)
  | .aeadEnc _ _ _, ((bk1, (bk2, bk3)), (bad, bpt))
  | .aeadDec _ _ _, ((bk1, (bk2, bk3)), (bad, bpt)) =>
      bAnd (bAnd (bAnd (bAnd (fLinLeAtMaxM kCap bk1) (fLinLeAtMaxM kCap bk2))
        (fLinLeAtMaxM kCap bk3)) (fLinLeAtMaxM adCap bad)) (fLinLeAtMaxM 131072 bpt)
  | _, _ => true

/-- Definitional identity mapping `RShp (embedTy (pqPrimIface.dom t))` to `RShp (ptagToAuth t).dom`. -/
@[expose] def ptagDomId : (t : PTag) → RShp (embedTy (pqPrimIface.dom t)) → RShp (ptagToAuth t).dom
  | .x25519, a => a
  | .x25519Base, a => a
  | .isCanonical, a => a
  | .pow8, a => a
  | .sigPkGen, a => a
  | .sigSign _, a => a
  | .sigVerify _, a => a
  | .kemKeyGen, a => a
  | .kemEncaps, a => a
  | .kemDecaps, a => a
  | .hkdfDerive96 _, a => a
  | .rootCreateChain, a => a
  | .chainKdfSeed, a => a
  | .chainKdfNext, a => a
  | .spqrInitSend _ _, a => a
  | .spqrInitRecv _ _, a => a
  | .deriveMsgKeys _, a => a
  | .aeadEnc _ _ _, a => a
  | .aeadDec _ _ _, a => a

theorem fPTagDomChk_eq (t : PTag) (a : LShp (pqPrimIface.dom t)) :
    fPTagDomChk t a =
      (authPTagArgChkDom (ptagToAuth t) (ptagDomId t (lToR _ a)) &&
        RShp.capsOk (embedTy (pqPrimIface.dom t)) (lToR _ a)) := by
  cases t with
  | x25519Base | pow8 | isCanonical | sigPkGen | kemKeyGen | hkdfDerive96 _ | chainKdfSeed | chainKdfNext =>
      exact (fLinFitsOk_eq a).trans (Bool.true_and _).symm
  | x25519 | kemEncaps | kemDecaps | rootCreateChain =>
      rcases a with ⟨a1, a2⟩
      exact (bAnd2_eq (fLinFitsOk_eq a1) (fLinFitsOk_eq a2)).trans (Bool.true_and _).symm
  | sigSign _ | sigVerify _ =>
      rcases a with ⟨a1, a2, a3⟩
      exact (bAnd2_eq (fLinFitsOk_eq a1) (bAnd2_eq (fLinFitsOk_eq a2) (fLinFitsOk_eq a3))).trans
        (Bool.true_and _).symm
  | deriveMsgKeys _ =>
      rcases a with ⟨a1, _, a3⟩
      exact (bAnd2_eq (fLinFitsOk_eq a1) ((fLinFitsOk_eq a3).trans (Bool.true_and _).symm)).trans
        (Bool.true_and _).symm
  | spqrInitSend _ _ =>
      rcases a with ⟨bk, br⟩
      exact bAnd2_eq (bAnd2_eq (fLinLeAtMaxM_eq 32 bk) (fLinLeAtMaxM_eq 32 br))
        (bAnd2_eq (fLinFitsOk_eq bk) (fLinFitsOk_eq br))
  | spqrInitRecv _ _ =>
      rcases a with ⟨bk, bm⟩
      exact bAnd2_eq (bAnd2_eq (fLinLeAtMaxM_eq 32 bk) (fLinLeAtMaxM_eq 131072 bm))
        (bAnd2_eq (fLinFitsOk_eq bk) (fLinFitsOk_eq bm))
  | aeadEnc _ _ _ | aeadDec _ _ _ =>
      rcases a with ⟨⟨bk1, bk2, bk3⟩, bad, bpt⟩
      exact bAnd2_eq (fLinLeAtMaxM_eq 131072 bpt)
        (bAnd2_eq (bAnd2_eq (fLinFitsOk_eq bk1) (bAnd2_eq (fLinFitsOk_eq bk2) (fLinFitsOk_eq bk3)))
          (bAnd2_eq (fLinFitsOk_eq bad) (fLinFitsOk_eq bpt)))

theorem fPTagShortChk_eq (kCap adCap : ℕ) (t : PTag) (a : LShp (pqPrimIface.dom t)) :
    fPTagShortChk kCap adCap t a = authPTagArgChkOf kCap adCap (ptagToAuth t) (ptagDomId t (lToR _ a)) := by
  cases t with
  | spqrInitSend _ _ =>
      rcases a with ⟨bk, br⟩
      exact bAnd2_eq (fLinLeAtMaxM_eq 32 bk) (fLinLeAtMaxM_eq 32 br)
  | spqrInitRecv _ _ =>
      rcases a with ⟨bk, bm⟩
      exact bAnd2_eq (fLinLeAtMaxM_eq 32 bk) (fLinLeAtMaxM_eq 131072 bm)
  | aeadEnc _ _ _ | aeadDec _ _ _ =>
      rcases a with ⟨⟨bk1, bk2, bk3⟩, bad, bpt⟩
      exact bAnd2_eq (bAnd2_eq (bAnd2_eq (bAnd2_eq (fLinLeAtMaxM_eq kCap bk1) (fLinLeAtMaxM_eq kCap bk2))
        (fLinLeAtMaxM_eq kCap bk3)) (fLinLeAtMaxM_eq adCap bad)) (fLinLeAtMaxM_eq 131072 bpt)
  | x25519 | x25519Base | pow8 | isCanonical | sigPkGen | sigSign _ | sigVerify _
  | kemKeyGen | kemEncaps | kemDecaps | hkdfDerive96 _ | rootCreateChain | chainKdfSeed
  | chainKdfNext | deriveMsgKeys _ => rfl

theorem kemDecaps_hon_eq {c1 c2 : Bool} (hc : c1 = c2)
    (h0 : LinB.fitsOk (LinB.const 0) = true) (h32 : LinB.fitsOk (LinB.const 32) = true) :
    some (match (generalizing := false) c1 with
      | true => (OptTag.none, LinB.const 0)
      | false => (OptTag.any, LinB.const 32), WorkP.zero) =
      if RShp.capsOk (embedTy (pqPrimIface.cod .kemDecaps))
          (if c2 = true then (OptTag.none, LinB.const 0) else (OptTag.any, LinB.const 32)) = true
      then some (if c2 = true then (OptTag.none, LinB.const 0) else (OptTag.any, LinB.const 32), WorkP.zero)
      else none := by
  subst hc
  cases c1
  · change some ((OptTag.any, LinB.const 32), WorkP.zero) =
      if LinB.fitsOk (LinB.const 32) = true then some ((OptTag.any, LinB.const 32), WorkP.zero) else none
    rw [h32]; rfl
  · change some ((OptTag.none, LinB.const 0), WorkP.zero) =
      if LinB.fitsOk (LinB.const 0) = true then some ((OptTag.none, LinB.const 0), WorkP.zero) else none
    rw [h0]; rfl

theorem spqrInitSend_hon_eq {a b : LinB} (hab : a = b) (h32 : LinB.fitsOk (LinB.const 32) = true) :
    bGuard (fLinFitsOk a) ((OptTag.any, (a, ((OptTag.any, LinB.const 32), a))), WorkP.zero) =
      if (LinB.fitsOk b && (LinB.fitsOk (LinB.const 32) && LinB.fitsOk b)) = true
      then some ((OptTag.any, (b, ((OptTag.any, LinB.const 32), b))), WorkP.zero) else none := by
  subst hab
  rw [fLinFitsOk_eq, h32, Bool.true_and, Bool.and_self]
  cases a.fitsOk <;> rfl

theorem spqrInitRecv_hon_eq {a b : LinB} (hab : a = b) (h32 : LinB.fitsOk (LinB.const 32) = true) :
    bGuard (fLinFitsOk a) ((OptTag.any, (a, (OptTag.any, LinB.const 32))), WorkP.zero) =
      if (LinB.fitsOk b && LinB.fitsOk (LinB.const 32)) = true
      then some ((OptTag.any, (b, (OptTag.any, LinB.const 32))), WorkP.zero) else none := by
  subst hab
  rw [fLinFitsOk_eq, h32, Bool.and_true]
  cases a.fitsOk <;> rfl

/-! ## §2. Unified Fast `AuthPrim`, `PrfMk`, & `PrfHmac` Query Hooks -/

/-- Shorthand for the legacy `pqPrfMkIface` interface. -/
abbrev mkI0 := _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface
/-- Shorthand for the legacy `pqPrfHmacIface` interface. -/
abbrev hmI0 := _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface

/-- Parameterized fast domain query evaluator for legacy `pqPrimIface` tags. -/
@[expose] noncomputable def fPrimQryDomOf
    (bitCap : (t : AuthPTag) → RShp t.dom → LinB) (capG : AuthPTag → ℕ) :
    (t : PTag) → LShp (pqPrimIface.dom t) → Option (LShp (pqPrimIface.cod t) × WorkP)
  | .x25519, a =>
      let b := bitCap (.inl .x25519) a
      bGuard (fPTagDomChk .x25519 a) (authPTagWorstOut (.inl .x25519),
        WorkP.lin (49 * b.c + 68 * capG (.inl .x25519) + 192 + 14326) (49 * b.aM))
  | .x25519Base, a =>
      let b := bitCap (.inl .x25519Base) a
      bGuard (fPTagDomChk .x25519Base a) (authPTagWorstOut (.inl .x25519Base),
        WorkP.lin (49 * b.c + 68 * capG (.inl .x25519Base) + 192 + 14326) (49 * b.aM))
  | .pow8, a =>
      let b := bitCap (.inl .pow8) a
      bGuard (fPTagDomChk .pow8 a) (authPTagWorstOut (.inl .pow8),
        WorkP.lin (49 * b.c + 68 * capG (.inl .pow8) + 192 + 14326) (49 * b.aM))
  | .isCanonical, a =>
      let b := bitCap (.inl .isCanonical) a
      bGuard (fPTagDomChk .isCanonical a) (authPTagWorstOut (.inl .isCanonical),
        WorkP.lin (49 * b.c + 68 * capG (.inl .isCanonical) + 192 + 14326) (49 * b.aM))
  | .sigPkGen, a =>
      let b := bitCap (.inl .sigPkGen) a
      bGuard (fPTagDomChk .sigPkGen a) (authPTagWorstOut (.inl .sigPkGen),
        WorkP.lin (49 * b.c + 68 * capG (.inl .sigPkGen) + 192 + 14326) (49 * b.aM))
  | .sigSign m, a =>
      let b := bitCap (.inl (.sigSign m)) a
      bGuard (fPTagDomChk (.sigSign m) a) (authPTagWorstOut (.inl (.sigSign m)),
        WorkP.lin (49 * b.c + 68 * capG (.inl (.sigSign m)) + 192 + 14326) (49 * b.aM))
  | .sigVerify m, a =>
      let b := bitCap (.inl (.sigVerify m)) a
      bGuard (fPTagDomChk (.sigVerify m) a) (authPTagWorstOut (.inl (.sigVerify m)),
        WorkP.lin (49 * b.c + 68 * capG (.inl (.sigVerify m)) + 192 + 14326) (49 * b.aM))
  | .kemKeyGen, a =>
      let b := bitCap (.inl .kemKeyGen) a
      bGuard (fPTagDomChk .kemKeyGen a) (authPTagWorstOut (.inl .kemKeyGen),
        WorkP.lin (49 * b.c + 68 * capG (.inl .kemKeyGen) + 192 + 14326) (49 * b.aM))
  | .kemEncaps, a =>
      let b := bitCap (.inl .kemEncaps) a
      bGuard (fPTagDomChk .kemEncaps a) (authPTagWorstOut (.inl .kemEncaps),
        WorkP.lin (49 * b.c + 68 * capG (.inl .kemEncaps) + 192 + 14326) (49 * b.aM))
  | .kemDecaps, a =>
      let b := bitCap (.inl .kemDecaps) a
      bGuard (fPTagDomChk .kemDecaps a) (authPTagWorstOut (.inl .kemDecaps),
        WorkP.lin (49 * b.c + 68 * capG (.inl .kemDecaps) + 192 + 14326) (49 * b.aM))
  | .hkdfDerive96 w, a =>
      let b := bitCap (.inl (.hkdfDerive96 w)) a
      bGuard (fPTagDomChk (.hkdfDerive96 w) a) (authPTagWorstOut (.inl (.hkdfDerive96 w)),
        WorkP.lin (49 * b.c + 68 * capG (.inl (.hkdfDerive96 w)) + 192 + 14326) (49 * b.aM))
  | .rootCreateChain, a =>
      let b := bitCap (.inr .rootCreateChain) a
      bGuard (fPTagDomChk .rootCreateChain a) (authPTagWorstOut (.inr .rootCreateChain),
        WorkP.lin (49 * b.c + 68 * capG (.inr .rootCreateChain) + 192 + 14326) (49 * b.aM))
  | .chainKdfSeed, a =>
      let b := bitCap (.inr .chainKdfSeed) a
      bGuard (fPTagDomChk .chainKdfSeed a) (authPTagWorstOut (.inr .chainKdfSeed),
        WorkP.lin (49 * b.c + 68 * capG (.inr .chainKdfSeed) + 192 + 14326) (49 * b.aM))
  | .chainKdfNext, a =>
      let b := bitCap (.inr .chainKdfNext) a
      bGuard (fPTagDomChk .chainKdfNext a) (authPTagWorstOut (.inr .chainKdfNext),
        WorkP.lin (49 * b.c + 68 * capG (.inr .chainKdfNext) + 192 + 14326) (49 * b.aM))
  | .spqrInitSend p c, a =>
      let b := bitCap (.inr (.spqrInitSend p c)) a
      bGuard (fPTagDomChk (.spqrInitSend p c) a) (authPTagWorstOut (.inr (.spqrInitSend p c)),
        WorkP.lin (49 * b.c + 68 * capG (.inr (.spqrInitSend p c)) + 192 + 14326) (49 * b.aM))
  | .spqrInitRecv p c, a =>
      let b := bitCap (.inr (.spqrInitRecv p c)) a
      bGuard (fPTagDomChk (.spqrInitRecv p c) a) (authPTagWorstOut (.inr (.spqrInitRecv p c)),
        WorkP.lin (49 * b.c + 68 * capG (.inr (.spqrInitRecv p c)) + 192 + 14326) (49 * b.aM))
  | .deriveMsgKeys s, a =>
      let b := bitCap (.inr (.deriveMsgKeys s)) a
      bGuard (fPTagDomChk (.deriveMsgKeys s) a) (authPTagWorstOut (.inr (.deriveMsgKeys s)),
        WorkP.lin (49 * b.c + 68 * capG (.inr (.deriveMsgKeys s)) + 192 + 14326) (49 * b.aM))
  | .aeadEnc a' m c, a =>
      let b := bitCap (.inr (.aeadEnc a' m c)) a
      bGuard (fPTagDomChk (.aeadEnc a' m c) a) (authPTagWorstOut (.inr (.aeadEnc a' m c)),
        WorkP.lin (49 * b.c + 68 * capG (.inr (.aeadEnc a' m c)) + 192 + 14326) (49 * b.aM))
  | .aeadDec a' c m, a =>
      let b := bitCap (.inr (.aeadDec a' c m)) a
      bGuard (fPTagDomChk (.aeadDec a' c m) a) (authPTagWorstOut (.inr (.aeadDec a' c m)),
        WorkP.lin (49 * b.c + 68 * capG (.inr (.aeadDec a' c m)) + 192 + 14326) (49 * b.aM))

/-- Parameterized fast short-answer query evaluator for legacy `pqPrimIface` tags. -/
@[expose] noncomputable def fPrimQryShortOf (kCap adCap : ℕ) :
    (t : PTag) → LShp (pqPrimIface.dom t) → Option (LShp (pqPrimIface.cod t) × WorkP)
  | .x25519, _ => some (authPTagShortOut (.inl .x25519), WorkP.zero)
  | .x25519Base, _ => some (authPTagShortOut (.inl .x25519Base), WorkP.zero)
  | .pow8, _ => some (authPTagShortOut (.inl .pow8), WorkP.zero)
  | .isCanonical, _ => some (authPTagShortOut (.inl .isCanonical), WorkP.zero)
  | .sigPkGen, _ => some (authPTagShortOut (.inl .sigPkGen), WorkP.zero)
  | .sigSign m, _ => some (authPTagShortOut (.inl (.sigSign m)), WorkP.zero)
  | .sigVerify m, _ => some (authPTagShortOut (.inl (.sigVerify m)), WorkP.zero)
  | .kemKeyGen, _ => some (authPTagShortOut (.inl .kemKeyGen), WorkP.zero)
  | .kemEncaps, _ => some (authPTagShortOut (.inl .kemEncaps), WorkP.zero)
  | .kemDecaps, _ => some (authPTagShortOut (.inl .kemDecaps), WorkP.zero)
  | .hkdfDerive96 w, _ => some (authPTagShortOut (.inl (.hkdfDerive96 w)), WorkP.zero)
  | .rootCreateChain, _ => some (authPTagShortOut (.inr .rootCreateChain), WorkP.zero)
  | .chainKdfSeed, _ => some (authPTagShortOut (.inr .chainKdfSeed), WorkP.zero)
  | .chainKdfNext, _ => some (authPTagShortOut (.inr .chainKdfNext), WorkP.zero)
  | .deriveMsgKeys s, _ => some (authPTagShortOut (.inr (.deriveMsgKeys s)), WorkP.zero)
  | .spqrInitSend p c, a =>
      bGuard (fPTagShortChk kCap adCap (.spqrInitSend p c) a)
        (authPTagShortOut (.inr (.spqrInitSend p c)), WorkP.zero)
  | .spqrInitRecv p c, a =>
      bGuard (fPTagShortChk kCap adCap (.spqrInitRecv p c) a)
        (authPTagShortOut (.inr (.spqrInitRecv p c)), WorkP.zero)
  | .aeadEnc a' m c, a =>
      bGuard (fPTagShortChk kCap adCap (.aeadEnc a' m c) a)
        (authPTagShortOut (.inr (.aeadEnc a' m c)), WorkP.zero)
  | .aeadDec a' c m, a =>
      bGuard (fPTagShortChk kCap adCap (.aeadDec a' c m) a)
        (authPTagShortOut (.inr (.aeadDec a' c m)), WorkP.zero)

/-- Fast `AuthPrim` domain query hook. -/
@[expose] noncomputable def fAuthPrimQryDom :
    (t : PTag) → LShp (pqPrimIface.dom t) → Option (LShp (pqPrimIface.cod t) × WorkP) :=
  fPrimQryDomOf authPTagBitCap (auAuthPrimCapG authAnsCap)

/-- Fast `AuthPrim` short-answer query hook. -/
@[expose] noncomputable def fAuthPrimQryShort :
    (t : PTag) → LShp (pqPrimIface.dom t) → Option (LShp (pqPrimIface.cod t) × WorkP) :=
  fPrimQryShortOf 14563 260000

/-- Fast `PrfMk` primitive-tag domain query hook. -/
@[expose] noncomputable def fMkPrimQryDom :
    (t : PTag) → LShp (pqPrimIface.dom t) → Option (LShp (pqPrimIface.cod t) × WorkP) :=
  fPrimQryDomOf (fun t => prfMkBitCap (.inl t)) (fun t => auPrfMkCapG authAnsCap (.inl t))

/-- Fast `PrfMk` full domain query hook. -/
@[expose] noncomputable def fMkQryDom :
    (g : mkI0.Tag) → LShp (mkI0.dom g) → Option (LShp (mkI0.cod g) × WorkP)
  | .inl t, a => fMkPrimQryDom t a
  | .inr s, (_, sb) =>
      let b := prfMkBitCap (.inr s) (OptTag.bot, sb)
      bGuard (fLinFitsOk sb) ((LinB.const 14563, (LinB.const 14563, LinB.const 14563)),
        WorkP.add
          (WorkP.lin (49 * b.c + 68 * auPrfMkCapG authAnsCap (.inr s) + 192 + 14326) (49 * b.aM))
          (WorkP.lin (76 * sb.c + 120000) (76 * sb.aM)))

/-- Fast `PrfMk` primitive-tag short-answer query hook. -/
@[expose] noncomputable def fMkPrimQryShort :
    (t : PTag) → LShp (pqPrimIface.dom t) → Option (LShp (pqPrimIface.cod t) × WorkP) :=
  fPrimQryShortOf 16384 180000

/-- Fast `PrfMk` full short-answer query hook. -/
@[expose] noncomputable def fMkQryShort :
    (g : mkI0.Tag) → LShp (mkI0.dom g) → Option (LShp (mkI0.cod g) × WorkP)
  | .inl t, a => fMkPrimQryShort t a
  | .inr _, _ => some ((LinB.const 14563, (LinB.const 14563, LinB.const 14563)), WorkP.zero)

/-- Fast `PrfHmac` primitive-tag domain query hook. -/
@[expose] noncomputable def fHmPrimQryDom :
    (t : PTag) → LShp (pqPrimIface.dom t) → Option (LShp (pqPrimIface.cod t) × WorkP) :=
  fPrimQryDomOf (fun t => prfHmacBitCap (.inl t)) (fun t => auPrfHmacCapG authAnsCap (.inl t))

/-- Fast `PrfHmac` full domain query hook. -/
@[expose] noncomputable def fHmQryDom :
    (g : hmI0.Tag) → LShp (hmI0.dom g) → Option (LShp (hmI0.cod g) × WorkP)
  | .inl t, a => fHmPrimQryDom t a
  | .inr s, a =>
      let b : LinB := ⟨2 + 9 * a.c, 9 * a.aM⟩
      bGuard (fLinFitsOk a) (LinB.const 14563,
        WorkP.lin (49 * b.c + 68 * auPrfHmacCapG authAnsCap (.inr s) + 192 + 14326) (49 * b.aM))

/-- Fast `PrfHmac` primitive-tag short-answer query hook. -/
@[expose] noncomputable def fHmPrimQryShort :
    (t : PTag) → LShp (pqPrimIface.dom t) → Option (LShp (pqPrimIface.cod t) × WorkP) :=
  fPrimQryShortOf 16384 180000

/-- Fast `PrfHmac` full short-answer query hook. -/
@[expose] noncomputable def fHmQryShort :
    (g : hmI0.Tag) → LShp (hmI0.dom g) → Option (LShp (hmI0.cod g) × WorkP)
  | .inl t, a => fHmPrimQryShort t a
  | .inr _, _ => some (LinB.const 14563, WorkP.zero)

/-- Fast honest-run query hook shared across `AuthPrim`, `PrfMk`, and `PrfHmac` primitive tags. -/
@[expose] noncomputable def fPrimQryHon :
    (t : PTag) → LShp (pqPrimIface.dom t) → Option (LShp (pqPrimIface.cod t) × WorkP)
  | .x25519, _ | .x25519Base, _ | .pow8, _ | .sigPkGen, _
  | .chainKdfSeed, _ | .chainKdfNext, _ => some (LinB.const 32, WorkP.zero)
  | .isCanonical, _ | .sigVerify _, _ => some (BoolAbs.top, WorkP.zero)
  | .sigSign _, _ => some (LinB.const 64, WorkP.zero)
  | .kemKeyGen, _ => some ((LinB.const 1568, LinB.const 3168), WorkP.zero)
  | .kemEncaps, _ => some ((.any, (LinB.const 32, LinB.const 1568)), WorkP.zero)
  | .kemDecaps, (_, bct) =>
      let o := match bAnd (Nat.beq bct.aM 0) (Nat.ble (Nat.add bct.c 1) 1568) with
        | true => (.none, LinB.const 0)
        | false => (.any, LinB.const 32)
      some (o, WorkP.zero)
  | .hkdfDerive96 _, _ => some ((LinB.const 32, (LinB.const 32, LinB.const 32)), WorkP.zero)
  | .rootCreateChain, _ => some ((LinB.const 32, LinB.const 32), WorkP.zero)
  | .deriveMsgKeys _, _ => some ((LinB.const 32, (LinB.const 32, LinB.const 16)), WorkP.zero)
  | .spqrInitSend _ _, (bk, br) =>
      let cap := fLinAdd (LinB.const 8128) (fLinAdd bk br)
      bGuard (fLinFitsOk cap) ((.any, (cap, ((.any, LinB.const 32), cap))), WorkP.zero)
  | .spqrInitRecv _ _, (bk, bm) =>
      let cap := fLinAdd (LinB.const 8160) (fLinAdd bk bm)
      bGuard (fLinFitsOk cap) ((.any, (cap, (.any, LinB.const 32))), WorkP.zero)
  | .aeadEnc _ _ _, (_, (_, bpt)) =>
      let cap := fLinAdd bpt (LinB.const 24)
      bGuard (fLinFitsOk cap) (cap, WorkP.zero)
  | .aeadDec _ _ _, (_, (_, bct)) =>
      bGuard (fLinFitsOk bct) ((.any, bct), WorkP.zero)

/-- Fast honest-run query hook for `PrfMk`. -/
@[expose] noncomputable def fMkQryHon :
    (g : mkI0.Tag) → LShp (mkI0.dom g) → Option (LShp (mkI0.cod g) × WorkP)
  | .inl t, a => fPrimQryHon t a
  | .inr _, _ => some ((LinB.const 32, (LinB.const 32, LinB.const 16)), WorkP.zero)

/-- Fast honest-run query hook for `PrfHmac`. -/
@[expose] noncomputable def fHmQryHon :
    (g : hmI0.Tag) → LShp (hmI0.dom g) → Option (LShp (hmI0.cod g) × WorkP)
  | .inl t, a => fPrimQryHon t a
  | .inr _, _ => some (LinB.const 32, WorkP.zero)

/-! ## §3. Query Hook Soundness Lemmas -/

theorem fAuthPrimQryDom_eq (t : PTag) (a : LShp (pqPrimIface.dom t)) :
    (fAuthPrimQryDom t a).map (fun r => (lToR _ r.1, r.2)) = evalQryPrim pqPrimHooksDom t (lToR _ a) := by
  have hc := fPTagDomChk_eq t a
  cases t <;> exact optMap_guard _ hc rfl

theorem fAuthPrimQryShort_eq (t : PTag) (a : LShp (pqPrimIface.dom t)) :
    (fAuthPrimQryShort t a).map (fun r => (lToR _ r.1, r.2)) =
      evalQryPrim pqPrimHooksShort t (lToR _ a) := by
  have hc := fPTagShortChk_eq 14563 260000 t a
  cases t with
  | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
      exact optMap_guard _ hc rfl
  | x25519 | x25519Base | pow8 | isCanonical | sigPkGen | sigSign _ | sigVerify _
  | kemKeyGen | kemEncaps | kemDecaps | hkdfDerive96 _ | rootCreateChain | chainKdfSeed
  | chainKdfNext | deriveMsgKeys _ => rfl

theorem fMkPrimQryDom_eq (t : PTag) (a : LShp (pqPrimIface.dom t)) :
    (fMkPrimQryDom t a).map (fun r => (lToR _ r.1, r.2)) =
      evalQryPrim (chalToPrimHooks msgKeyPrfOracle pqMkHooksDom) t (lToR _ a) := by
  have hc := fPTagDomChk_eq t a
  cases t <;> exact optMap_guard _ hc (Prod.ext rfl (workP_add_zero_r _).symm)

theorem fMkQryDom_eq (g : mkI0.Tag) (a : LShp (mkI0.dom g)) :
    (fMkQryDom g a).map (fun r => (lToR _ r.1, r.2)) = evalQryMk pqMkHooksDom g (lToR _ a) := by
  rcases g with t | s
  · exact fMkPrimQryDom_eq t a
  · rcases a with ⟨_, sb⟩
    exact optMap_guard _ ((fLinFitsOk_eq sb).trans (Bool.true_and _).symm) rfl

theorem fMkPrimQryShort_eq (t : PTag) (a : LShp (pqPrimIface.dom t)) :
    (fMkPrimQryShort t a).map (fun r => (lToR _ r.1, r.2)) =
      evalQryPrim (chalToPrimHooks msgKeyPrfOracle pqMkHooksShort) t (lToR _ a) := by
  have hc := fPTagShortChk_eq 16384 180000 t a
  cases t with
  | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
      exact optMap_guard _ hc rfl
  | x25519 | x25519Base | pow8 | isCanonical | sigPkGen | sigSign _ | sigVerify _
  | kemKeyGen | kemEncaps | kemDecaps | hkdfDerive96 _ | rootCreateChain | chainKdfSeed
  | chainKdfNext | deriveMsgKeys _ => rfl

theorem fMkQryShort_eq (g : mkI0.Tag) (a : LShp (mkI0.dom g)) :
    (fMkQryShort g a).map (fun r => (lToR _ r.1, r.2)) = evalQryMk pqMkHooksShort g (lToR _ a) := by
  rcases g with t | _
  · exact fMkPrimQryShort_eq t a
  · rfl

theorem fHmPrimQryDom_eq (t : PTag) (a : LShp (pqPrimIface.dom t)) :
    (fHmPrimQryDom t a).map (fun r => (lToR _ r.1, r.2)) =
      evalQryPrim (chalToPrimHooks hmacPrfOracle pqHmHooksDom) t (lToR _ a) := by
  have hc := fPTagDomChk_eq t a
  cases t <;> exact optMap_guard _ hc rfl

theorem fHmQryDom_eq (g : hmI0.Tag) (a : LShp (hmI0.dom g)) :
    (fHmQryDom g a).map (fun r => (lToR _ r.1, r.2)) = evalQryHm pqHmHooksDom g (lToR _ a) := by
  rcases g with t | s
  · exact fHmPrimQryDom_eq t a
  · exact optMap_guard _ ((fLinFitsOk_eq a).trans (Bool.true_and _).symm) rfl

theorem fHmPrimQryShort_eq (t : PTag) (a : LShp (pqPrimIface.dom t)) :
    (fHmPrimQryShort t a).map (fun r => (lToR _ r.1, r.2)) =
      evalQryPrim (chalToPrimHooks hmacPrfOracle pqHmHooksShort) t (lToR _ a) := by
  have hc := fPTagShortChk_eq 16384 180000 t a
  cases t with
  | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
      exact optMap_guard _ hc rfl
  | x25519 | x25519Base | pow8 | isCanonical | sigPkGen | sigSign _ | sigVerify _
  | kemKeyGen | kemEncaps | kemDecaps | hkdfDerive96 _ | rootCreateChain | chainKdfSeed
  | chainKdfNext | deriveMsgKeys _ => rfl

theorem fHmQryShort_eq (g : hmI0.Tag) (a : LShp (hmI0.dom g)) :
    (fHmQryShort g a).map (fun r => (lToR _ r.1, r.2)) = evalQryHm pqHmHooksShort g (lToR _ a) := by
  rcases g with t | _
  · exact fHmPrimQryShort_eq t a
  · rfl

theorem fPrimQryHon_eq (t : PTag) (a : LShp (pqPrimIface.dom t)) :
    (fPrimQryHon t a).map (fun r => (lToR _ r.1, r.2)) = evalQryPrim pqPrimHooksHonest t (lToR _ a) := by
  have h0 := linFitsOk_const_true (c := 0) (by omega)
  have h16 := linFitsOk_const_true (c := 16) (by omega)
  have h32 := linFitsOk_const_true (c := 32) (by omega)
  have h64 := linFitsOk_const_true (c := 64) (by omega)
  have h1568 := linFitsOk_const_true (c := 1568) (by omega)
  have h3168 := linFitsOk_const_true (c := 3168) (by omega)
  have h1568_3168 : (LinB.fitsOk (LinB.const 1568) && LinB.fitsOk (LinB.const 3168)) = true := by
    rw [h1568, h3168]; rfl
  have h32_1568 : (LinB.fitsOk (LinB.const 32) && LinB.fitsOk (LinB.const 1568)) = true := by
    rw [h32, h1568]; rfl
  have h32_32 : (LinB.fitsOk (LinB.const 32) && LinB.fitsOk (LinB.const 32)) = true := by
    rw [h32]; rfl
  have h32_32_32 :
      (LinB.fitsOk (LinB.const 32) && (LinB.fitsOk (LinB.const 32) && LinB.fitsOk (LinB.const 32))) = true := by
    rw [h32]; rfl
  have h32_32_16 :
      (LinB.fitsOk (LinB.const 32) && (LinB.fitsOk (LinB.const 32) && LinB.fitsOk (LinB.const 16))) = true := by
    rw [h32, h16]; rfl
  cases t with
  | x25519 | x25519Base | pow8 | sigPkGen | chainKdfSeed | chainKdfNext =>
      exact fSome_eq_ite_true h32 _
  | isCanonical | sigVerify _ => rfl
  | sigSign _ => exact fSome_eq_ite_true h64 _
  | kemKeyGen => exact fSome_eq_ite_true h1568_3168 _
  | kemEncaps => exact fSome_eq_ite_true h32_1568 _
  | kemDecaps =>
      rcases a with ⟨_, bct⟩
      have hc : bAnd (Nat.beq bct.aM 0) (Nat.ble (Nat.add bct.c 1) 1568) =
          (bct.aM == 0 && decide (bct.c < 1568)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [bAnd_eq, Bool.and_eq_true, beq0_iff, fLe_raw, nat_add_eq,
          beq_iff_eq, decide_eq_true_eq]
        omega
      exact kemDecaps_hon_eq hc h0 h32
  | hkdfDerive96 _ => exact fSome_eq_ite_true h32_32_32 _
  | rootCreateChain => exact fSome_eq_ite_true h32_32 _
  | deriveMsgKeys _ => exact fSome_eq_ite_true h32_32_16 _
  | spqrInitSend p c =>
      rcases a with ⟨bk, br⟩
      have hcap : fLinAdd (LinB.const 8128) (fLinAdd bk br) = LinB.add bk (LinB.add br (LinB.const 8128)) := by
        dsimp only [fLinAdd, LinB.add, LinB.const]; simp only [nat_add_eq]; congr 1 <;> omega
      refine optMap_id_apply (f := evalQryPrim pqPrimHooksHonest (.spqrInitSend p c)) (a := (bk, br)) ?_
      dsimp only [fPrimQryHon, evalQryPrim, pqPrimHooksHonest, authPTagHonestOut, RShp.capsOk, BaseShp.capsOk]
      exact spqrInitSend_hon_eq hcap h32
  | spqrInitRecv p c =>
      rcases a with ⟨bk, bm⟩
      have hcap : fLinAdd (LinB.const 8160) (fLinAdd bk bm) = LinB.add bk (LinB.add bm (LinB.const 8160)) := by
        dsimp only [fLinAdd, LinB.add, LinB.const]; simp only [nat_add_eq]; congr 1 <;> omega
      refine optMap_id_apply (f := evalQryPrim pqPrimHooksHonest (.spqrInitRecv p c)) (a := (bk, bm)) ?_
      dsimp only [fPrimQryHon, evalQryPrim, pqPrimHooksHonest, authPTagHonestOut, RShp.capsOk, BaseShp.capsOk]
      exact spqrInitRecv_hon_eq hcap h32
  | aeadEnc _ _ _ =>
      rcases a with ⟨_, _, bpt⟩
      exact optMap_guard _ (fLinFitsOk_eq _) rfl
  | aeadDec _ _ _ =>
      rcases a with ⟨_, _, bct⟩
      exact optMap_guard _ (fLinFitsOk_eq bct) rfl

theorem fMkPrimQryHon_eq (t : PTag) (a : LShp (pqPrimIface.dom t)) :
    (fPrimQryHon t a).map (fun r => (lToR _ r.1, r.2)) =
      evalQryPrim (chalToPrimHooks msgKeyPrfOracle pqMkHooksHonest) t (lToR _ a) := by
  exact fPrimQryHon_eq t a

theorem fMkQryHon_eq (g : mkI0.Tag) (a : LShp (mkI0.dom g)) :
    (fMkQryHon g a).map (fun r => (lToR _ r.1, r.2)) = evalQryMk pqMkHooksHonest g (lToR _ a) := by
  rcases g with t | _
  · exact fMkPrimQryHon_eq t a
  · have h32 := linFitsOk_const_true (c := 32) (by omega)
    have h16 := linFitsOk_const_true (c := 16) (by omega)
    have h : (LinB.fitsOk (LinB.const 32) && (LinB.fitsOk (LinB.const 32) && LinB.fitsOk (LinB.const 16))) = true := by
      rw [h32, h16]; rfl
    exact fSome_eq_ite_true h _

theorem fHmPrimQryHon_eq (t : PTag) (a : LShp (pqPrimIface.dom t)) :
    (fPrimQryHon t a).map (fun r => (lToR _ r.1, r.2)) =
      evalQryPrim (chalToPrimHooks hmacPrfOracle pqHmHooksHonest) t (lToR _ a) := by
  exact fPrimQryHon_eq t a

theorem fHmQryHon_eq (g : hmI0.Tag) (a : LShp (hmI0.dom g)) :
    (fHmQryHon g a).map (fun r => (lToR _ r.1, r.2)) = evalQryHm pqHmHooksHonest g (lToR _ a) := by
  rcases g with t | _
  · exact fHmPrimQryHon_eq t a
  · exact fSome_eq_ite_true (linFitsOk_const_true (c := 32) (by omega)) _

/-! ## §4. One-Line `mapPrim`, `mapMk`, `mapMkPrim`, & `mapHm` Certificate Drivers -/

theorem evalCompR_mapPrim_fast_dom {a b : PT} (c : Comp pqxdhOps pqPrimIface [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) :
    evalCompR pqAuthPrimIface pqPrimHooksDom true ts (.cons s .nil) (rawPrimLift1 c) =
      (evalLegCompFast pqPrimIface legSmpEval fAuthPrimQryDom true c ts (lOfR a s, ())).map
        (fun r => (lToR b r.1, r.2)) :=
  (evalCompR_mapPrim pqPrimHooksDom true ts (.cons s .nil) c).trans
    (evalLegCompFast_eq pqPrimIface _ _ legSmpEval (legSmpEval_eq aiAuthPrim pqPrimHooksDom rfl)
      fAuthPrimQryDom fAuthPrimQryDom_eq true c ts (.cons s .nil)).symm

theorem evalCompR_mapPrim_fast_short {a b : PT} (c : Comp pqxdhOps pqPrimIface [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) :
    evalCompR pqAuthPrimIface pqPrimHooksShort true ts (.cons s .nil) (rawPrimLift1 c) =
      (evalLegCompFast pqPrimIface legSmpEval fAuthPrimQryShort true c ts (lOfR a s, ())).map
        (fun r => (lToR b r.1, r.2)) :=
  (evalCompR_mapPrim pqPrimHooksShort true ts (.cons s .nil) c).trans
    (evalLegCompFast_eq pqPrimIface _ _ legSmpEval (legSmpEval_eq aiAuthPrim pqPrimHooksShort rfl)
      fAuthPrimQryShort fAuthPrimQryShort_eq true c ts (.cons s .nil)).symm

theorem evalCompR_mapPrim_fast_hon {a b : PT} (c : Comp pqxdhOps pqPrimIface [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) :
    evalCompR pqAuthPrimIface pqPrimHooksHonest true ts (.cons s .nil) (rawPrimLift1 c) =
      (evalLegCompFast pqPrimIface legSmpEval fPrimQryHon true c ts (lOfR a s, ())).map
        (fun r => (lToR b r.1, r.2)) :=
  (evalCompR_mapPrim pqPrimHooksHonest true ts (.cons s .nil) c).trans
    (evalLegCompFast_eq pqPrimIface _ _ legSmpEval (legSmpEval_eq aiAuthPrim pqPrimHooksHonest rfl)
      fPrimQryHon fPrimQryHon_eq true c ts (.cons s .nil)).symm

theorem checkWp1_mapPrim_dom {a b : PT} (c : Comp pqxdhOps pqPrimIface [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) (outS : RShp (embedTy b)) (c0 c1 c2 c3 : ℕ)
    (h : checkWp1L (lOfR b outS) c0 c1 c2 c3
      (evalLegCompFast pqPrimIface legSmpEval fAuthPrimQryDom true c ts (lOfR a s, ())) = true) :
    checkWp1 outS c0 c1 c2 c3
      (evalCompR pqAuthPrimIface pqPrimHooksDom true ts (.cons s .nil) (rawPrimLift1 c)) = true := by
  rw [evalCompR_mapPrim_fast_dom, checkWp1_map_toR]; exact h

theorem checkWp2_mapPrim_dom {a b1 b2 : PT} (c : Comp pqxdhOps pqPrimIface [a] (.prod b1 b2))
    (ts : List FuelTag) (s : RShp (embedTy a)) (out1 : RShp (embedTy b1)) (out2 : RShp (embedTy b2))
    (c0 c1 c2 c3 : ℕ)
    (h : checkWp2L (lOfR b1 out1) (lOfR b2 out2) c0 c1 c2 c3
      (evalLegCompFast pqPrimIface legSmpEval fAuthPrimQryDom true c ts (lOfR a s, ())) = true) :
    checkWp2 out1 out2 c0 c1 c2 c3
      (evalCompR pqAuthPrimIface pqPrimHooksDom true ts (.cons s .nil) (rawPrimLift1 c)) = true := by
  rw [evalCompR_mapPrim_fast_dom, checkWp2_map_toR]; exact h

theorem checkWpM_mapPrim_dom {a b : PT} (c : Comp pqxdhOps pqPrimIface [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) (outS : RShp (embedTy b)) (c0 cM cOn cRo cCap : ℕ)
    (h : checkWpML (lOfR b outS) c0 cM cOn cRo cCap
      (evalLegCompFast pqPrimIface legSmpEval fAuthPrimQryDom true c ts (lOfR a s, ())) = true) :
    checkWpM outS c0 cM cOn cRo cCap
      (evalCompR pqAuthPrimIface pqPrimHooksDom true ts (.cons s .nil) (rawPrimLift1 c)) = true := by
  rw [evalCompR_mapPrim_fast_dom, checkWpM_map_toR]; exact h

theorem checkFin_mapPrim_dom {a : PT} (c : Comp pqxdhOps pqPrimIface [a] .bool)
    (ts : List FuelTag) (s : RShp (embedTy a)) (c0 cOn cOn2 : ℕ)
    (h : checkFinL c0 cOn cOn2
      (evalLegCompFast pqPrimIface legSmpEval fAuthPrimQryDom true c ts (lOfR a s, ())) = true) :
    checkFin c0 cOn cOn2
      (evalCompR pqAuthPrimIface pqPrimHooksDom true ts (.cons s .nil) (rawPrimLift1 c)) = true := by
  rw [evalCompR_mapPrim_fast_dom, checkFin_map_toR]; exact h

theorem checkShort_mapPrim_short {a b : PT} (c : Comp pqxdhOps pqPrimIface [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a))
    (h : checkShortL
      (evalLegCompFast pqPrimIface legSmpEval fAuthPrimQryShort true c ts (lOfR a s, ())) = true) :
    checkShort
      (evalCompR pqAuthPrimIface pqPrimHooksShort true ts (.cons s .nil) (rawPrimLift1 c)) = true := by
  rw [evalCompR_mapPrim_fast_short, checkShort_map_toR]; exact h

theorem checkHon1_mapPrim_hon {a b : PT} (c : Comp pqxdhOps pqPrimIface [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) (outS : RShp (embedTy b))
    (h : checkHon1L (lOfR b outS)
      (evalLegCompFast pqPrimIface legSmpEval fPrimQryHon true c ts (lOfR a s, ())) = true) :
    checkHon1 outS
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true ts (.cons s .nil) (rawPrimLift1 c)) = true := by
  rw [evalCompR_mapPrim_fast_hon, checkHon1_map_toR]; exact h

theorem checkHon2_mapPrim_hon {a b1 b2 : PT} (c : Comp pqxdhOps pqPrimIface [a] (.prod b1 b2))
    (ts : List FuelTag) (s : RShp (embedTy a)) (out1 : RShp (embedTy b1)) (out2 : RShp (embedTy b2))
    (h : checkHon2L (lOfR b1 out1) (lOfR b2 out2)
      (evalLegCompFast pqPrimIface legSmpEval fPrimQryHon true c ts (lOfR a s, ())) = true) :
    checkHon2 out1 out2
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true ts (.cons s .nil) (rawPrimLift1 c)) = true := by
  rw [evalCompR_mapPrim_fast_hon, checkHon2_map_toR]; exact h

theorem evalCompR_mapMk_fast_dom {a b : PT} (c : Comp pqxdhOps mkI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) :
    evalCompR pqPrfMkIface pqMkHooksDom true ts (.cons s .nil) (mapComp tlPrfMk c) =
      (evalLegCompFast mkI0 legSmpEval fMkQryDom true c ts (lOfR a s, ())).map
        (fun r => (lToR b r.1, r.2)) :=
  (evalCompR_mapMk pqMkHooksDom true ts (.cons s .nil) c).trans
    (evalLegCompFast_eq mkI0 _ _ legSmpEval (legSmpEval_eq aiPrfMk pqMkHooksDom rfl)
      fMkQryDom fMkQryDom_eq true c ts (.cons s .nil)).symm

theorem evalCompR_mapMk_fast_short {a b : PT} (c : Comp pqxdhOps mkI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) :
    evalCompR pqPrfMkIface pqMkHooksShort true ts (.cons s .nil) (mapComp tlPrfMk c) =
      (evalLegCompFast mkI0 legSmpEval fMkQryShort true c ts (lOfR a s, ())).map
        (fun r => (lToR b r.1, r.2)) :=
  (evalCompR_mapMk pqMkHooksShort true ts (.cons s .nil) c).trans
    (evalLegCompFast_eq mkI0 _ _ legSmpEval (legSmpEval_eq aiPrfMk pqMkHooksShort rfl)
      fMkQryShort fMkQryShort_eq true c ts (.cons s .nil)).symm

theorem evalCompR_mapMk_fast_hon {a b : PT} (c : Comp pqxdhOps mkI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) :
    evalCompR pqPrfMkIface pqMkHooksHonest true ts (.cons s .nil) (mapComp tlPrfMk c) =
      (evalLegCompFast mkI0 legSmpEval fMkQryHon true c ts (lOfR a s, ())).map
        (fun r => (lToR b r.1, r.2)) :=
  (evalCompR_mapMk pqMkHooksHonest true ts (.cons s .nil) c).trans
    (evalLegCompFast_eq mkI0 _ _ legSmpEval (legSmpEval_eq aiPrfMk pqMkHooksHonest rfl)
      fMkQryHon fMkQryHon_eq true c ts (.cons s .nil)).symm

theorem evalCompR_mapMkPrim_fast_dom {a b : PT} (c : Comp pqxdhOps pqPrimIface [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) :
    evalCompR pqPrfMkIface pqMkHooksDom true ts (.cons s .nil)
        (embedPrim msgKeyPrfOracle (mapComp tlAuthPrim c)) =
      (evalLegCompFast pqPrimIface legSmpEval fMkPrimQryDom true c ts (lOfR a s, ())).map
        (fun r => (lToR b r.1, r.2)) :=
  (evalCompR_mapMkPrim pqMkHooksDom true ts (.cons s .nil) c).trans
    (evalLegCompFast_eq pqPrimIface _ _ legSmpEval
      (legSmpEval_eq aiAuthPrim (chalToPrimHooks msgKeyPrfOracle pqMkHooksDom) rfl)
      fMkPrimQryDom fMkPrimQryDom_eq true c ts (.cons s .nil)).symm

theorem evalCompR_mapMkPrim_fast_short {a b : PT} (c : Comp pqxdhOps pqPrimIface [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) :
    evalCompR pqPrfMkIface pqMkHooksShort true ts (.cons s .nil)
        (embedPrim msgKeyPrfOracle (mapComp tlAuthPrim c)) =
      (evalLegCompFast pqPrimIface legSmpEval fMkPrimQryShort true c ts (lOfR a s, ())).map
        (fun r => (lToR b r.1, r.2)) :=
  (evalCompR_mapMkPrim pqMkHooksShort true ts (.cons s .nil) c).trans
    (evalLegCompFast_eq pqPrimIface _ _ legSmpEval
      (legSmpEval_eq aiAuthPrim (chalToPrimHooks msgKeyPrfOracle pqMkHooksShort) rfl)
      fMkPrimQryShort fMkPrimQryShort_eq true c ts (.cons s .nil)).symm

theorem evalCompR_mapMkPrim_fast_hon {a b : PT} (c : Comp pqxdhOps pqPrimIface [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) :
    evalCompR pqPrfMkIface pqMkHooksHonest true ts (.cons s .nil)
        (embedPrim msgKeyPrfOracle (mapComp tlAuthPrim c)) =
      (evalLegCompFast pqPrimIface legSmpEval fPrimQryHon true c ts (lOfR a s, ())).map
        (fun r => (lToR b r.1, r.2)) :=
  (evalCompR_mapMkPrim pqMkHooksHonest true ts (.cons s .nil) c).trans
    (evalLegCompFast_eq pqPrimIface _ _ legSmpEval
      (legSmpEval_eq aiAuthPrim (chalToPrimHooks msgKeyPrfOracle pqMkHooksHonest) rfl)
      fPrimQryHon fMkPrimQryHon_eq true c ts (.cons s .nil)).symm

theorem checkWp1_mapMk_dom {a b : PT} (c : Comp pqxdhOps mkI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) (outS : RShp (embedTy b)) (c0 c1 c2 c3 : ℕ)
    (h : checkWp1L (lOfR b outS) c0 c1 c2 c3
      (evalLegCompFast mkI0 legSmpEval fMkQryDom true c ts (lOfR a s, ())) = true) :
    checkWp1 outS c0 c1 c2 c3
      (evalCompR pqPrfMkIface pqMkHooksDom true ts (.cons s .nil) (mapComp tlPrfMk c)) = true := by
  rw [evalCompR_mapMk_fast_dom, checkWp1_map_toR]; exact h

theorem checkShort_mapMk_short {a b : PT} (c : Comp pqxdhOps mkI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a))
    (h : checkShortL (evalLegCompFast mkI0 legSmpEval fMkQryShort true c ts (lOfR a s, ())) = true) :
    checkShort
      (evalCompR pqPrfMkIface pqMkHooksShort true ts (.cons s .nil) (mapComp tlPrfMk c)) = true := by
  rw [evalCompR_mapMk_fast_short, checkShort_map_toR]; exact h

theorem checkHon1_mapMk_hon {a b : PT} (c : Comp pqxdhOps mkI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) (outS : RShp (embedTy b))
    (h : checkHon1L (lOfR b outS)
      (evalLegCompFast mkI0 legSmpEval fMkQryHon true c ts (lOfR a s, ())) = true) :
    checkHon1 outS
      (evalCompR pqPrfMkIface pqMkHooksHonest true ts (.cons s .nil) (mapComp tlPrfMk c)) = true := by
  rw [evalCompR_mapMk_fast_hon, checkHon1_map_toR]; exact h

theorem checkWp1_mapMkPrim_dom {a b : PT} (c : Comp pqxdhOps pqPrimIface [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) (outS : RShp (embedTy b)) (c0 c1 c2 c3 : ℕ)
    (h : checkWp1L (lOfR b outS) c0 c1 c2 c3
      (evalLegCompFast pqPrimIface legSmpEval fMkPrimQryDom true c ts (lOfR a s, ())) = true) :
    checkWp1 outS c0 c1 c2 c3
      (evalCompR pqPrfMkIface pqMkHooksDom true ts (.cons s .nil)
        (embedPrim msgKeyPrfOracle (mapComp tlAuthPrim c))) = true := by
  rw [evalCompR_mapMkPrim_fast_dom, checkWp1_map_toR]; exact h

theorem checkWp2_mapMkPrim_dom {a b1 b2 : PT} (c : Comp pqxdhOps pqPrimIface [a] (.prod b1 b2))
    (ts : List FuelTag) (s : RShp (embedTy a)) (out1 : RShp (embedTy b1)) (out2 : RShp (embedTy b2))
    (c0 c1 c2 c3 : ℕ)
    (h : checkWp2L (lOfR b1 out1) (lOfR b2 out2) c0 c1 c2 c3
      (evalLegCompFast pqPrimIface legSmpEval fMkPrimQryDom true c ts (lOfR a s, ())) = true) :
    checkWp2 out1 out2 c0 c1 c2 c3
      (evalCompR pqPrfMkIface pqMkHooksDom true ts (.cons s .nil)
        (embedPrim msgKeyPrfOracle (mapComp tlAuthPrim c))) = true := by
  rw [evalCompR_mapMkPrim_fast_dom, checkWp2_map_toR]; exact h

theorem checkFin_mapMkPrim_dom {a : PT} (c : Comp pqxdhOps pqPrimIface [a] .bool)
    (ts : List FuelTag) (s : RShp (embedTy a)) (c0 cOn cOn2 : ℕ)
    (h : checkFinL c0 cOn cOn2
      (evalLegCompFast pqPrimIface legSmpEval fMkPrimQryDom true c ts (lOfR a s, ())) = true) :
    checkFin c0 cOn cOn2
      (evalCompR pqPrfMkIface pqMkHooksDom true ts (.cons s .nil)
        (embedPrim msgKeyPrfOracle (mapComp tlAuthPrim c))) = true := by
  rw [evalCompR_mapMkPrim_fast_dom, checkFin_map_toR]; exact h

theorem checkShort_mapMkPrim_short {a b : PT} (c : Comp pqxdhOps pqPrimIface [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a))
    (h : checkShortL
      (evalLegCompFast pqPrimIface legSmpEval fMkPrimQryShort true c ts (lOfR a s, ())) = true) :
    checkShort
      (evalCompR pqPrfMkIface pqMkHooksShort true ts (.cons s .nil)
        (embedPrim msgKeyPrfOracle (mapComp tlAuthPrim c))) = true := by
  rw [evalCompR_mapMkPrim_fast_short, checkShort_map_toR]; exact h

theorem checkHon1_mapMkPrim_hon {a b : PT} (c : Comp pqxdhOps pqPrimIface [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) (outS : RShp (embedTy b))
    (h : checkHon1L (lOfR b outS)
      (evalLegCompFast pqPrimIface legSmpEval fPrimQryHon true c ts (lOfR a s, ())) = true) :
    checkHon1 outS
      (evalCompR pqPrfMkIface pqMkHooksHonest true ts (.cons s .nil)
        (embedPrim msgKeyPrfOracle (mapComp tlAuthPrim c))) = true := by
  rw [evalCompR_mapMkPrim_fast_hon, checkHon1_map_toR]; exact h

theorem checkHon2_mapMkPrim_hon {a b1 b2 : PT} (c : Comp pqxdhOps pqPrimIface [a] (.prod b1 b2))
    (ts : List FuelTag) (s : RShp (embedTy a)) (out1 : RShp (embedTy b1)) (out2 : RShp (embedTy b2))
    (h : checkHon2L (lOfR b1 out1) (lOfR b2 out2)
      (evalLegCompFast pqPrimIface legSmpEval fPrimQryHon true c ts (lOfR a s, ())) = true) :
    checkHon2 out1 out2
      (evalCompR pqPrfMkIface pqMkHooksHonest true ts (.cons s .nil)
        (embedPrim msgKeyPrfOracle (mapComp tlAuthPrim c))) = true := by
  rw [evalCompR_mapMkPrim_fast_hon, checkHon2_map_toR]; exact h

theorem evalCompR_mapHm_fast_dom {a b : PT} (c : Comp pqxdhOps hmI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) :
    evalCompR pqPrfHmacIface pqHmHooksDom true ts (.cons s .nil) (mapComp tlPrfHmac c) =
      (evalLegCompFast hmI0 legSmpEval fHmQryDom true c ts (lOfR a s, ())).map
        (fun r => (lToR b r.1, r.2)) :=
  (evalCompR_mapHm pqHmHooksDom true ts (.cons s .nil) c).trans
    (evalLegCompFast_eq hmI0 _ _ legSmpEval (legSmpEval_eq aiPrfHmac pqHmHooksDom rfl)
      fHmQryDom fHmQryDom_eq true c ts (.cons s .nil)).symm

theorem evalCompR_mapHm_fast_short {a b : PT} (c : Comp pqxdhOps hmI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) :
    evalCompR pqPrfHmacIface pqHmHooksShort true ts (.cons s .nil) (mapComp tlPrfHmac c) =
      (evalLegCompFast hmI0 legSmpEval fHmQryShort true c ts (lOfR a s, ())).map
        (fun r => (lToR b r.1, r.2)) :=
  (evalCompR_mapHm pqHmHooksShort true ts (.cons s .nil) c).trans
    (evalLegCompFast_eq hmI0 _ _ legSmpEval (legSmpEval_eq aiPrfHmac pqHmHooksShort rfl)
      fHmQryShort fHmQryShort_eq true c ts (.cons s .nil)).symm

theorem evalCompR_mapHm_fast_hon {a b : PT} (c : Comp pqxdhOps hmI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) :
    evalCompR pqPrfHmacIface pqHmHooksHonest true ts (.cons s .nil) (mapComp tlPrfHmac c) =
      (evalLegCompFast hmI0 legSmpEval fHmQryHon true c ts (lOfR a s, ())).map
        (fun r => (lToR b r.1, r.2)) :=
  (evalCompR_mapHm pqHmHooksHonest true ts (.cons s .nil) c).trans
    (evalLegCompFast_eq hmI0 _ _ legSmpEval (legSmpEval_eq aiPrfHmac pqHmHooksHonest rfl)
      fHmQryHon fHmQryHon_eq true c ts (.cons s .nil)).symm

theorem checkWp1_mapHm_dom {a b : PT} (c : Comp pqxdhOps hmI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) (outS : RShp (embedTy b)) (c0 c1 c2 c3 : ℕ)
    (h : checkWp1L (lOfR b outS) c0 c1 c2 c3
      (evalLegCompFast hmI0 legSmpEval fHmQryDom true c ts (lOfR a s, ())) = true) :
    checkWp1 outS c0 c1 c2 c3
      (evalCompR pqPrfHmacIface pqHmHooksDom true ts (.cons s .nil) (mapComp tlPrfHmac c)) = true := by
  rw [evalCompR_mapHm_fast_dom, checkWp1_map_toR]; exact h

theorem checkFin_mapHm_dom {a : PT} (c : Comp pqxdhOps hmI0 [a] .bool)
    (ts : List FuelTag) (s : RShp (embedTy a)) (c0 cOn cOn2 : ℕ)
    (h : checkFinL c0 cOn cOn2
      (evalLegCompFast hmI0 legSmpEval fHmQryDom true c ts (lOfR a s, ())) = true) :
    checkFin c0 cOn cOn2
      (evalCompR pqPrfHmacIface pqHmHooksDom true ts (.cons s .nil) (mapComp tlPrfHmac c)) = true := by
  rw [evalCompR_mapHm_fast_dom, checkFin_map_toR]; exact h

theorem checkShort_mapHm_short {a b : PT} (c : Comp pqxdhOps hmI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a))
    (h : checkShortL (evalLegCompFast hmI0 legSmpEval fHmQryShort true c ts (lOfR a s, ())) = true) :
    checkShort
      (evalCompR pqPrfHmacIface pqHmHooksShort true ts (.cons s .nil) (mapComp tlPrfHmac c)) = true := by
  rw [evalCompR_mapHm_fast_short, checkShort_map_toR]; exact h

theorem checkHon1_mapHm_hon {a b : PT} (c : Comp pqxdhOps hmI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) (outS : RShp (embedTy b))
    (h : checkHon1L (lOfR b outS)
      (evalLegCompFast hmI0 legSmpEval fHmQryHon true c ts (lOfR a s, ())) = true) :
    checkHon1 outS
      (evalCompR pqPrfHmacIface pqHmHooksHonest true ts (.cons s .nil) (mapComp tlPrfHmac c)) = true := by
  rw [evalCompR_mapHm_fast_hon, checkHon1_map_toR]; exact h

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalHooks
