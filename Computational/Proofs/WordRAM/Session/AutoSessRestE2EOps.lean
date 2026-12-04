/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.DrSessionSim  -- proof-setup: allow-public-import drSendC/drReceiveC/e2eSamIfNec512C appear in exported ExprOps/CompOps bridge lemmas
public import Computational.Proofs.E2E.Dsl.DrSessionSimHooks  -- proof-setup: allow-public-import sendAddrsE/expectedAddrsE appear in exported ExprOps lemmas
public import Computational.Proofs.E2E.Dsl.SpqrSim  -- proof-setup: allow-public-import spqrDslHooks/spqrSendComp/spqrRecvComp appear in exported CompOps lemmas
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import liftExpr/liftCompEmpty/liftCompCoins/renExpr/renComp/wk1Expr/wk1Comp/atomicDraw256 appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon  -- proof-setup: allow-public-import idKeyLitE/idKeyPairLitE appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8State  -- proof-setup: allow-public-import pkLitE/idKeyAtomLitE/liftFig8Expr/runFig8WithIds appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompMFTable  -- proof-setup: allow-public-import compLitK appears in exported e2ePureOkB definition
public import Computational.Proofs.WordRAM.Session.SpkWidthCapOps  -- proof-setup: allow-public-import spkPureCapB appears in exported exprOps_liftExpr_of_spkPure
public import Computational.Proofs.WordRAM.Session.AutoSessRestOps  -- proof-setup: allow-public-import ExprOps/CompOps and auto_ops tactic
import Computational.Proofs.E2E.Dsl.SmReachInvParty

/-!
# Shared Predicate-Parametric E2E & Session `ExprOps` / `CompOps` Bridge (`AutoSessRestE2EOps`)

**Not trusted.** Factors the E2E-to-`atomicSessionOps` operator-predicate transport (`e2ePureOkB`,
`e2eOkOp`, `exprOps_liftExpr_of`, `compOps_liftCompEmpty_of`, `compOps_liftCompCoins_of`,
`exprOps_renExpr`, `compOps_renComp`, `exprOps_wk1Expr`, `compOps_wk1Comp`, `compOps_atomicDraw256`,
`exprOps_sendAddrsE`, `exprOps_expectedAddrsE`, `compOps_spqrSendComp`, `compOps_spqrRecvComp`,
`compOps_drSendC`, `compOps_drReceiveC`) once across `SimLiftedCaps`, `SpkOuterCoinCapRedOps`, and
`SpkOuterCoinRedOps`.
-/

public section

set_option autoImplicit false

open OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes toU8)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicPureOp AtomicSpqrKemOp AtomicSymOp
  Comp Expr Iface Ops Sig Ty Var atomicFig8Ops atomicSessionOps atomicSig)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drReceiveC drSendC)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (expectedAddrsE optBytes32LitE sendAddrsE)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (serializedPartyAddresses_length_le_128)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks spqrRecvComp spqrSendComp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256 coinE2EIface
  emptyE2EIface liftCompCoins liftCompEmpty liftCryptoOpExpr liftCurveOpExpr liftExpr liftOpExpr
  liftPureOpExpr liftTy renComp renExpr wk1Comp wk1Expr zeroPqxdhPrims)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (E2ECryptoOp
  E2ECurveCheckOp E2EPureOp e2eCurveCheckOps e2eOps e2eSig)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compLitK compMFOpB)
open Computational.Proofs.WordRAM.Session.SpkWidthCapOps (spkPureCapB)

namespace Computational.Proofs.WordRAM.Session.AutoSessRestE2EOps

/-! ## §1. `renExpr` / `renComp` / `wk1Expr` / `wk1Comp` & `atomicDraw256` -/

section RenAndSamp

theorem exprOps_renExpr {S0 : Sig} {O0 : Ops S0} (P : O0.Op → Prop) :
    ∀ {Γ₁ Γ₂ : List (Ty S0)} {t : Ty S0} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O0 Γ₁ t),
      ExprOps P e → ExprOps P (renExpr f e)
  | _, _, _, _, .var _, _ | _, _, _, _, .unit, _ | _, _, _, _, .bool _, _
  | _, _, _, _, .nat _, _ | _, _, _, _, .none, _ | _, _, _, _, .nil, _ => trivial
  | _, _, _, f, .op _ a, h => ⟨h.1, exprOps_renExpr P f a h.2⟩
  | _, _, _, f, .mulK _ a, h | _, _, _, f, .divK _ a, h | _, _, _, f, .modK _ a, h
  | _, _, _, f, .not a, h | _, _, _, f, .fst a, h | _, _, _, f, .snd a, h
  | _, _, _, f, .inl a, h | _, _, _, f, .inr a, h | _, _, _, f, .some a, h
  | _, _, _, f, .len a, h | _, _, _, f, .tconst a, h => exprOps_renExpr P f a h
  | _, _, _, f, .add a b, h | _, _, _, f, .sub a b, h | _, _, _, f, .lt a b, h
  | _, _, _, f, .eqN a b, h | _, _, _, f, .and a b, h | _, _, _, f, .pair a b, h
  | _, _, _, f, .cons a b, h | _, _, _, f, .take a b, h | _, _, _, f, .appendL _ a b, h
  | _, _, _, f, .tget a b, h =>
      ⟨exprOps_renExpr P f a h.1, exprOps_renExpr P f b h.2⟩
  | _, _, _, f, .findB _ a b, h | _, _, _, f, .anyB _ a b, h | _, _, _, f, .mapB _ a b, h
  | _, _, _, f, .letE a b, h =>
      ⟨exprOps_renExpr P f a h.1, exprOps_renExpr P _ b h.2⟩
  | _, _, _, f, .ite a b c, h | _, _, _, f, .tset a b c, h =>
      ⟨exprOps_renExpr P f a h.1, exprOps_renExpr P f b h.2.1, exprOps_renExpr P f c h.2.2⟩
  | _, _, _, f, .caseOpt a b c, h =>
      ⟨exprOps_renExpr P f a h.1, exprOps_renExpr P f b h.2.1, exprOps_renExpr P _ c h.2.2⟩
  | _, _, _, f, .caseSum a b c, h =>
      ⟨exprOps_renExpr P f a h.1, exprOps_renExpr P _ b h.2.1, exprOps_renExpr P _ c h.2.2⟩
  | _, _, _, f, .foldrB _ a b c, h =>
      ⟨exprOps_renExpr P f a h.1, exprOps_renExpr P f b h.2.1, exprOps_renExpr P _ c h.2.2⟩

theorem compOps_renComp {S0 : Sig} {O0 : Ops S0} {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T}
    (P : O0.Op → Prop) :
    ∀ {Γ₁ Γ₂ : List (Ty S0)} {t : Ty S0} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O0 I0 Γ₁ t),
      CompOps P c → CompOps P (renComp f c)
  | _, _, _, f, .ret e, h | _, _, _, f, .sample _ e, h | _, _, _, f, .query _ e, h =>
      exprOps_renExpr P f e h
  | _, _, _, f, .bind c k, h =>
      ⟨compOps_renComp P f c h.1, compOps_renComp P _ k h.2⟩
  | _, _, _, f, .ite b c d, h =>
      ⟨exprOps_renExpr P f b h.1, compOps_renComp P f c h.2.1, compOps_renComp P f d h.2.2⟩
  | _, _, _, f, .caseOpt e n s, h =>
      ⟨exprOps_renExpr P f e h.1, compOps_renComp P f n h.2.1, compOps_renComp P _ s h.2.2⟩
  | _, _, _, f, .caseSum e l r, h =>
      ⟨exprOps_renExpr P f e h.1, compOps_renComp P _ l h.2.1, compOps_renComp P _ r h.2.2⟩
  | _, _, _, f, .iter _ e body, h | _, _, _, f, .findM _ e body, h
  | _, _, _, f, .anyM _ e body, h | _, _, _, f, .mapM _ e body, h =>
      ⟨exprOps_renExpr P f e h.1, compOps_renComp P _ body h.2⟩
  | _, _, _, f, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_renExpr P f l h.1, compOps_renComp P _ p h.2.1, exprOps_renExpr P _ mk h.2.2⟩
  | _, _, _, f, .foldM _ l z fn, h =>
      ⟨exprOps_renExpr P f l h.1, exprOps_renExpr P f z h.2.1, compOps_renComp P _ fn h.2.2⟩

theorem exprOps_wk1Expr {S0 : Sig} {O0 : Ops S0} (P : O0.Op → Prop)
    {a b : Ty S0} {Γ : List (Ty S0)} (e : Expr O0 [a] b) (h : ExprOps P e) :
    ExprOps P (wk1Expr (Γ := Γ) e) :=
  exprOps_renExpr P _ e h

theorem compOps_wk1Comp {S0 : Sig} {O0 : Ops S0} {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T}
    (P : O0.Op → Prop) {a b : Ty S0} {Γ : List (Ty S0)} (c : Comp O0 I0 [a] b) (h : CompOps P c) :
    CompOps P (wk1Comp (Γ := Γ) c) :=
  compOps_renComp P _ c h

theorem compOps_atomicDraw256 {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O' : Ops (atomicSig ℓ Pt)} (P : O'.Op → Prop)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (h : I.smp = ReductionDsl.atomicSamplers ℓ Pt) {Γ : List (Ty (atomicSig ℓ Pt))} :
    CompOps P (atomicDraw256 (O := O') (I := I) h (Γ := Γ)) := by
  rcases I with ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, smp⟩
  dsimp only at h
  subst h
  trivial

end RenAndSamp

/-! ## §2. Unified E2E Operator Predicate & Predicate-Parametric `liftExpr`/`liftComp*` Transport -/

section E2ETransport

/-- Width-capped E2E pure-operator predicate (widths `≤ 4096`, literals `≤ compLitK`, no
`encodeSessionRecord`). -/
@[expose] def e2ePureCapB : E2EPureOp → Bool
  | .pbytesLit w v => decide ((w : ℕ) ≤ 4096 ∧ v.length ≤ compLitK)
  | .bytesLit w v => decide ((w : ℕ) ≤ 4096 ∧ v.length ≤ compLitK)
  | .pbytesCat m n | .pbytesEq m n | .bytesCat m n | .bytesEq m n | .bytesLtOp m n =>
      decide ((m : ℕ) ≤ 4096 ∧ (n : ℕ) ≤ 4096)
  | .pbytesCons _ w | .pbytesTake w | .pbytesDrop w
  | .bytesCons _ w | .bytesTake w | .bytesDrop w
  | .pbytesLen w | .bytesLen w | .pbytesToBytes w | .bytesToPbytes w =>
      decide ((w : ℕ) ≤ 4096)
  | .pbytesWiden w d | .bytesWiden w d =>
      decide ((w : ℕ) ≤ 4096 ∧ (d : ℕ) ≤ 4096)
  | .pbytesTakeK w k | .bytesTakeK w k =>
      decide ((w : ℕ) ≤ 4096 ∧ (k : ℕ) ≤ 4096)
  | .encodeSessionRecord => false
  | _ => true

/-- Width-capped operator predicate on `e2eOps`. -/
@[expose] def e2eCapOpB {ℓ : ℕ} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (e2eOps ℓ P C K decT encT).Op → Bool
  | .inl o => e2ePureCapB o
  | .inr _ => true

theorem exprOps_liftExpr_of {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (P : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop)
    (hPure : ∀ (p : E2EPureOp) {Γ : List (Ty (atomicSig ℓ Pt))}
      (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (liftTy (Pt := Pt) (p.dom ℓ))),
      e2ePureCapB p = true → ExprOps P a →
      ExprOps P (liftPureOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) p a))
    (hCurve : ∀ (cc : E2ECurveCheckOp) {Γ : List (Ty (atomicSig ℓ Pt))}
      (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
        (liftTy (Pt := Pt) ((e2eCurveCheckOps ℓ decT encT).dom cc))),
      ExprOps P a →
      ExprOps P (liftCurveOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) cc a))
    (hCrypto : ∀ (c : E2ECryptoOp) {Γ : List (Ty (atomicSig ℓ Pt))}
      (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (liftTy (Pt := Pt) (c.dom ℓ))),
      ExprOps P a →
      ExprOps P (liftCryptoOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) c a)) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t),
      ExprOps (fun o => e2eCapOpB o = true) e →
      ExprOps P (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) e)
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op (Sum.inl p) a, h =>
      hPure p _ h.1 (exprOps_liftExpr_of P hPure hCurve hCrypto a h.2)
  | _, _, .op (Sum.inr (Sum.inl cc)) a, h =>
      hCurve cc _ (exprOps_liftExpr_of P hPure hCurve hCrypto a h.2)
  | _, _, .op (Sum.inr (Sum.inr c)) a, h =>
      hCrypto c _ (exprOps_liftExpr_of P hPure hCurve hCrypto a h.2)
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h
  | _, _, .len a, h | _, _, .tconst a, h => exprOps_liftExpr_of P hPure hCurve hCrypto a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h =>
      ⟨exprOps_liftExpr_of P hPure hCurve hCrypto a h.1,
       exprOps_liftExpr_of P hPure hCurve hCrypto b h.2⟩
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h
  | _, _, .foldrB _ c a b, h | _, _, .tset c a b, h =>
      ⟨exprOps_liftExpr_of P hPure hCurve hCrypto c h.1,
       exprOps_liftExpr_of P hPure hCurve hCrypto a h.2.1,
       exprOps_liftExpr_of P hPure hCurve hCrypto b h.2.2⟩

theorem compOps_liftCompEmpty_of {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (P : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop)
    (hE : ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t),
      ExprOps (fun o => e2eCapOpB o = true) e →
      ExprOps P (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) e)) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eOps ℓ zeroPqxdhPrims C K decT encT) (emptyE2EIface I') Γ t),
      CompOps (fun o => e2eCapOpB o = true) c →
      CompOps P (liftCompEmpty (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I' := I') c)
  | _, _, .ret e, h => hE e h
  | _, _, .sample s _, _ | _, _, .query s _, _ => s.elim
  | _, _, .bind c k, h =>
      ⟨compOps_liftCompEmpty_of P hE c h.1, compOps_liftCompEmpty_of P hE k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨hE b h.1, compOps_liftCompEmpty_of P hE c h.2.1, compOps_liftCompEmpty_of P hE d h.2.2⟩
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h
  | _, _, .anyM _ e body, h | _, _, .mapM _ e body, h =>
      ⟨hE e h.1, compOps_liftCompEmpty_of P hE body h.2⟩
  | _, _, .consumeFirstM _ l body mk, h =>
      ⟨hE l h.1, compOps_liftCompEmpty_of P hE body h.2.1, hE mk h.2.2⟩
  | _, _, .foldM _ l z body, h =>
      ⟨hE l h.1, hE z h.2.1, compOps_liftCompEmpty_of P hE body h.2.2⟩

theorem compOps_liftCompCoins_of {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (hsmp : I'.smp = ReductionDsl.atomicSamplers ℓ Pt)
    (P : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop)
    (hE : ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t),
      ExprOps (fun o => e2eCapOpB o = true) e →
      ExprOps P (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) e)) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eOps ℓ zeroPqxdhPrims C K decT encT) (coinE2EIface I') Γ t),
      CompOps (fun o => e2eCapOpB o = true) c →
      CompOps P (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I' := I') hsmp c)
  | _, _, .ret e, h => hE e h
  | _, _, .query q _, _ => q.elim
  | _, _, .sample s e, h => by
      have ha := hE e h
      rcases I' with ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, smp⟩
      dsimp only at hsmp; subst hsmp
      rcases s with _ | _ | (_ | _) <;> exact ha
  | _, _, .bind c k, h =>
      ⟨compOps_liftCompCoins_of hsmp P hE c h.1, compOps_liftCompCoins_of hsmp P hE k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨hE b h.1, compOps_liftCompCoins_of hsmp P hE c h.2.1,
       compOps_liftCompCoins_of hsmp P hE d h.2.2⟩
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h
  | _, _, .anyM _ e body, h | _, _, .mapM _ e body, h =>
      ⟨hE e h.1, compOps_liftCompCoins_of hsmp P hE body h.2⟩
  | _, _, .consumeFirstM _ l body mk, h =>
      ⟨hE l h.1, compOps_liftCompCoins_of hsmp P hE body h.2.1, hE mk h.2.2⟩
  | _, _, .foldM _ l z body, h =>
      ⟨hE l h.1, hE z h.2.1, compOps_liftCompCoins_of hsmp P hE body h.2.2⟩

private theorem exprOps_optBytes32LitE_le {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (opt : Option Bytes) (h : ∀ bs ∈ opt, bs.length ≤ 128) :
    ExprOps (fun o => e2eCapOpB o = true)
      (optBytes32LitE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (Γ := Γ) opt) := by
  cases opt with
  | none => trivial
  | some bs =>
      have hbs := h bs rfl
      refine ⟨?_, trivial⟩
      show e2ePureCapB (.bytesLit 128 bs) = true
      simp [e2ePureCapB, compLitK, hbs]

theorem exprOps_sendAddrsE {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (isB : Expr (e2eOps ℓ P C K decT encT) Γ .bool)
    (h : ExprOps (fun o => e2eCapOpB o = true) isB) :
    ExprOps (fun o => e2eCapOpB o = true)
      (sendAddrsE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) isB) :=
  ⟨h,
   exprOps_optBytes32LitE_le _ (serializedPartyAddresses_length_le_128 uuidTryParse .B .A),
   exprOps_optBytes32LitE_le _ (serializedPartyAddresses_length_le_128 uuidTryParse .A .B)⟩

theorem exprOps_expectedAddrsE {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (isB : Expr (e2eOps ℓ P C K decT encT) Γ .bool)
    (h : ExprOps (fun o => e2eCapOpB o = true) isB) :
    ExprOps (fun o => e2eCapOpB o = true)
      (expectedAddrsE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) isB) :=
  ⟨h,
   exprOps_optBytes32LitE_le _ (serializedPartyAddresses_length_le_128 uuidTryParse .A .B),
   exprOps_optBytes32LitE_le _ (serializedPartyAddresses_length_le_128 uuidTryParse .B .A)⟩

theorem compOps_spqrSendComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I0 : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (e) (he : ExprOps (fun o => e2eCapOpB o = true) e) :
    CompOps (fun o => e2eCapOpB o = true)
      (spqrSendComp (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I0
        (Γ := Γ) e) := by
  auto_ops [he, exprOps_renExpr, compOps_renComp, exprOps_wk1Expr, compOps_wk1Comp]

theorem compOps_spqrRecvComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I0 : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (e) (he : ExprOps (fun o => e2eCapOpB o = true) e) :
    CompOps (fun o => e2eCapOpB o = true)
      (spqrRecvComp (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I0
        (Γ := Γ) e) := by
  auto_ops [he, exprOps_renExpr, compOps_renComp, exprOps_wk1Expr, compOps_wk1Comp]

theorem compOps_drSendC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I0 : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (e) (he : ExprOps (fun o => e2eCapOpB o = true) e) :
    CompOps (fun o => e2eCapOpB o = true)
      (drSendC (spqrDslHooks ℓ P C K decT encT) I0 (Γ := Γ) e) := by
  auto_ops [he, exprOps_renExpr, compOps_renComp, exprOps_wk1Expr, compOps_wk1Comp,
    exprOps_sendAddrsE, exprOps_expectedAddrsE, compOps_spqrSendComp]

theorem compOps_drReceiveC {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I0 : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (e) (he : ExprOps (fun o => e2eCapOpB o = true) e) :
    CompOps (fun o => e2eCapOpB o = true)
      (drReceiveC (spqrDslHooks ℓ P C K decT encT) I0 (Γ := Γ) e) := by
  auto_ops [he, exprOps_renExpr, compOps_renComp, exprOps_wk1Expr, compOps_wk1Comp,
    exprOps_sendAddrsE, exprOps_expectedAddrsE, compOps_spqrRecvComp]

/-- Single shared proof that `liftExpr` preserves any `atomicSessionOps` predicate accepting
`spkPureCapB` pure ops, small-width HMAC (`w < 2 ^ 32`), and all other non-pure ops. -/
theorem exprOps_liftExpr_of_spkPure {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (P : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop)
    (hPure : ∀ p : AtomicPureOp, spkPureCapB p = true →
      P (.inl (.inl (.inl (.inl p)))))
    (hSym : ∀ s : AtomicSymOp,
      (match s with | .hmacSha256Op w => w.1 < 2 ^ 32 | _ => True) →
      P (.inl (.inl (.inl (.inr (.inr s))))))
    (hOther :
      (∀ o, P (.inl (.inl (.inl (.inr (.inl o)))))) ∧
      (∀ o, P (.inl (.inl (.inr o)))) ∧
      (∀ o, P (.inl (.inr (.inl o)))) ∧
      (∀ o, P (.inl (.inr (.inr o)))) ∧
      (∀ o, P (.inr o)))
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t)
    (he : ExprOps (fun o => e2eCapOpB o = true) e) :
    ExprOps P (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) e) :=
  exprOps_liftExpr_of P
    (fun p {_} _ ho ha => by
      cases p with
      | encodeSessionRecord => exact nomatch ho
      | pbytesLit _ _ | bytesLit _ _ | pbytesCat _ _ | pbytesEq _ _ | bytesCat _ _ | bytesEq _ _
      | bytesLtOp _ _ | pbytesCons _ _ | pbytesTake _ | pbytesDrop _ | bytesCons _ _ | bytesTake _
      | bytesDrop _ | pbytesLen _ | bytesLen _ | pbytesToBytes _ | bytesToPbytes _
      | pbytesWiden _ _ | bytesWiden _ _ | pbytesTakeK _ _ | bytesTakeK _ _ =>
          exact ⟨hPure _ ho, ha⟩
      | _ => exact ⟨hPure _ rfl, ha⟩)
    (fun cc {_} _ ha => by
      cases cc with
      | decEncCheck | checkRatchetKeyOnCurve => exact ⟨hOther.2.2.2.1 _, ha⟩)
    (fun c {_} _ ha => by
      cases c with
      | x25519 | x25519Base | pow8 | sigSign =>
          exact ⟨ha, hPure _ rfl, trivial⟩
      | isCanonical | sigVerify | kemEncaps | kemDecaps =>
          exact ⟨ha, trivial⟩
      | kemKeyGen =>
          exact ⟨ha, ⟨hPure _ rfl, trivial⟩, hPure _ rfl, trivial⟩
      | hkdfDerive96 =>
          exact ⟨ha, ⟨hPure _ rfl, trivial⟩, ⟨hPure _ rfl, trivial⟩, hPure _ rfl, trivial⟩
      | sessionKeyPairGen | sessionRootCreateChain | chainStep | deriveMsgKeys
      | aes256CbcEnc | aes256CbcDec | signalMsgEncode | signalMsgVerifyMac =>
          exact ⟨hSym _ trivial, ha⟩
      | spqrV1InitOp | spqrNegotiateInit | spqrBraidSend | spqrBraidRecv
      | spqrChainFromVn | spqrChainAddEpoch | spqrChainNextKey =>
          exact ⟨hOther.2.2.2.2 _, ha⟩)
    e he

end E2ETransport

end Computational.Proofs.WordRAM.Session.AutoSessRestE2EOps
