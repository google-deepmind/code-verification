/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.SokS

/-!
# Per-arm cap-free `exactX` bounds for `canonAuCkR.handle` (`#17 PQ-AU-SIM-ck`)
(`AuthCkSimStepDynXArms`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

1. `canonAuthPrimC_compRename`: the `pqAuthPrimIface` canonicalizer commutes with renaming;
2. `prfCkKindHandleC_eq`: the ck handle is `dispatchAuthQ` over twelve named arms;
3. dispatch descents `dynX_ckHandle_*`: on a query of a given tag the canonicalized handle's raw
   `dynX` equals the canonicalized arm's on its own 3-entry environment.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXArms

open _root_.ReductionDsl (Comp Env Expr Ty Var PB pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface AuthPTag)

/-! ## §1. `canonAuthPrimC` commutes with renaming

The private width-normalizer rename helpers are copied from `AuthC3aRes` (as in
`AuthMkSimStepDynX` §5), specialised to the bare `pqAuthPrimIface` injection. -/

section Rename

open Computational.Proofs.SignalPqxdh.AtomicLift (compRename liftRen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthPrimC tightWidths)

private theorem castPB_exprRename {a b : ℕ+} (h : a = b) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t) (e : Expr pqAtomicOps Δ₁ (CanonComp.PBT a)) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.castPB h e) =
      CanonComp.castPB h (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  cases h; rfl

private theorem widenPBE_exprRename (k M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t) (e : Expr pqAtomicOps Δ₁ (CanonComp.PBT k)) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenPBE k M e) =
      CanonComp.widenPBE k M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenPBE
  split_ifs with h hlt
  · exact castPB_exprRename h ξ e
  · exact castPB_exprRename (CanonComp.k_add_pnatSub hlt) ξ _
  · rfl

private theorem widenSigDom_exprRename (m M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : Expr pqAtomicOps Δ₁ (.prod (CanonComp.PBT 32) (.prod (CanonComp.PBT m) (CanonComp.PBT 64)))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenSigDom m M e) =
      CanonComp.widenSigDom m M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenSigDom
  split_ifs with h
  · cases h; rfl
  · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
    rw [widenPBE_exprRename]; rfl

private theorem widenSpqrRecvDom_exprRename (c M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : Expr pqAtomicOps Δ₁ (.prod (CanonComp.PBT 32) (CanonComp.PBT c))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenSpqrRecvDom c M e) =
      CanonComp.widenSpqrRecvDom c M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenSpqrRecvDom
  split_ifs with h
  · cases h; rfl
  · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
    rw [widenPBE_exprRename]; rfl

private theorem widenDmkDom_exprRename (s M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : Expr pqAtomicOps Δ₁ (.prod (CanonComp.PBT 32) (.opt (CanonComp.PBT s)))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenDmkDom s M e) =
      CanonComp.widenDmkDom s M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenDmkDom
  split_ifs with h
  · cases h; rfl
  · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
    rw [widenPBE_exprRename]; rfl

private theorem widenAeadDom_exprRename (a b A B : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : Expr pqAtomicOps Δ₁
      (.prod SignalPqxdh.Costed.msgKeysT (.prod (CanonComp.PBT a) (CanonComp.PBT b)))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenAeadDom a b A B e) =
      CanonComp.widenAeadDom a b A B (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenAeadDom
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
    rw [widenPBE_exprRename, widenPBE_exprRename]; rfl

private theorem canonAuthPTagQuery_prim_compRename
    (W : CanonWidths) {Δ₁ Δ₂ : List (Ty pqAtomicSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (t0 : AuthPTag) (e : Expr pqAtomicOps Δ₁ t0.dom) :
    CanonComp.canonAuthPTagQuery W
      (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
      t0 (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) =
    compRename ξ (CanonComp.canonAuthPTagQuery W
      (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
      t0 e) := by
  rcases t0 with t1 | t1
  · cases t1 with
    | sigSign m =>
        exact congrArg (Comp.query (I := pqAuthPrimIface)
          (.inl (.sigSign W.sig))) (widenSigDom_exprRename m W.sig ξ e).symm
    | sigVerify m =>
        exact congrArg (Comp.query (I := pqAuthPrimIface)
          (.inl (.sigVerify W.sig))) (widenSigDom_exprRename m W.sig ξ e).symm
    | hkdfDerive96 m =>
        exact congrArg (Comp.query (I := pqAuthPrimIface)
          (.inl (.hkdfDerive96 W.hkdf))) (widenPBE_exprRename m W.hkdf ξ e).symm
    | _ => rfl
  · cases t1 with
    | rootCreateChain | chainKdfSeed | chainKdfNext => rfl
    | spqrInitSend p c =>
        dsimp only [CanonComp.canonAuthPTagQuery]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; rfl
        · refine congrArg
            (Comp.bind (Comp.query (I := pqAuthPrimIface)
              (.inr (.spqrInitSend W.spqrP W.spqrC)) _))
            (congrArg Comp.ret ?_)
          dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
          rw [widenPBE_exprRename, widenPBE_exprRename]; rfl
    | spqrInitRecv p c =>
        dsimp only [CanonComp.canonAuthPTagQuery]
        split_ifs with hp
        · subst hp
          exact congrArg (Comp.query (I := pqAuthPrimIface)
            (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)))
            (widenSpqrRecvDom_exprRename c W.spqrRecvC ξ e).symm
        · refine congrArg₂ Comp.bind
            (congrArg (Comp.query (I := pqAuthPrimIface)
              (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)))
              (widenSpqrRecvDom_exprRename c W.spqrRecvC ξ e).symm)
            (congrArg Comp.ret ?_)
          dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
          rw [widenPBE_exprRename]; rfl
    | deriveMsgKeys s =>
        exact congrArg (Comp.query (I := pqAuthPrimIface)
          (.inr (.deriveMsgKeys W.dmk))) (widenDmkDom_exprRename s W.dmk ξ e).symm
    | aeadEnc a m c =>
        dsimp only [CanonComp.canonAuthPTagQuery]
        split_ifs with hc
        · subst hc
          exact congrArg (Comp.query (I := pqAuthPrimIface)
            (.inr (.aeadEnc W.encA W.encM W.encC)))
            (widenAeadDom_exprRename a m W.encA W.encM ξ e).symm
        · refine congrArg₂ Comp.bind
            (congrArg (Comp.query (I := pqAuthPrimIface)
              (.inr (.aeadEnc W.encA W.encM W.encC)))
              (widenAeadDom_exprRename a m W.encA W.encM ξ e).symm)
            (congrArg Comp.ret ?_)
          rw [widenPBE_exprRename]; rfl
    | aeadDec a c m =>
        dsimp only [CanonComp.canonAuthPTagQuery]
        split_ifs with hm
        · subst hm
          exact congrArg (Comp.query (I := pqAuthPrimIface)
            (.inr (.aeadDec W.decA W.decC W.decM)))
            (widenAeadDom_exprRename a c W.decA W.decC ξ e).symm
        · refine congrArg₂ Comp.bind
            (congrArg (Comp.query (I := pqAuthPrimIface)
              (.inr (.aeadDec W.decA W.decC W.decM)))
              (widenAeadDom_exprRename a c W.decA W.decC ξ e).symm)
            (congrArg Comp.ret ?_)
          dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
          rw [widenPBE_exprRename]; rfl

/-- `canonAuthPrimC` commutes with `compRename`. -/
theorem canonAuthPrimC_compRename {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c0 : Comp pqAtomicOps pqAuthPrimIface Δ₁ τ) :
    canonAuthPrimC tightWidths (compRename ξ c0) =
      compRename ξ (canonAuthPrimC tightWidths c0) := by
  induction c0 generalizing Δ₂ with
  | ret _ | sample _ _ => rfl
  | bind _ _ ih1 ih2 => exact congrArg₂ Comp.bind (ih1 _) (ih2 _)
  | ite _ _ _ ih1 ih2 => exact congrArg₂ (Comp.ite _) (ih1 _) (ih2 _)
  | caseOpt _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseOpt _) (ih1 _) (ih2 _)
  | caseSum _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseSum _) (ih1 _) (ih2 _)
  | iter n _ _ ih => exact congrArg (Comp.iter n _) (ih _)
  | findM K _ _ ih => exact congrArg (Comp.findM K _) (ih _)
  | anyM K _ _ ih => exact congrArg (Comp.anyM K _) (ih _)
  | mapM K _ _ ih => exact congrArg (Comp.mapM K _) (ih _)
  | consumeFirstM K _ _ _ ih => exact congrArg (fun q => Comp.consumeFirstM K _ q _) (ih _)
  | foldM K _ _ _ ih => exact congrArg (Comp.foldM K _ _) (ih _)
  | query g e => exact canonAuthPTagQuery_prim_compRename tightWidths ξ g e

end Rename

/-! ## §2. The ck handle as `dispatchAuthQ` over twelve named arms -/

section Arms

open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy aiAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose (CkStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy dispatchAuthQ initPrin1KeyFixedKB
  corruptFixedKB genSpkFixedKB genOpkFixedKB registerFixedKB aNoneAtomicE roFixedShadowArmC
  roRootFixedShadowArmC syncFixedShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (ckRebuildE
  ckBaseArmC liftAuthPrim1 authCkSendKB authCkRecvKB prfCkKindHandleC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBind2C)

/-- `initPrin` arm. -/
@[expose] def ckInitPrinArmC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [.nat, CkStTy, (authCodec S).Q]
      (.prod (authCodec S).R CkStTy) :=
  shadowArmC (ckBaseArmC S (fun fhst u => initPrin1KeyFixedKB F fhst u))

/-- `corruptIK` arm. -/
@[expose] def ckCorruptArmC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [.nat, CkStTy, (authCodec S).Q]
      (.prod (authCodec S).R CkStTy) :=
  shadowArmC (ckBaseArmC S (fun fhst u => corruptFixedKB F fhst u))

/-- `genSPK` arm. -/
@[expose] def ckGenSpkArmC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [.prod .nat .nat, CkStTy, (authCodec S).Q]
      (.prod (authCodec S).R CkStTy) :=
  shadowArmC (ckBaseArmC S (fun fhst x => genSpkFixedKB F fhst x))

/-- `genOPK` arm. -/
@[expose] def ckGenOpkArmC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [.prod .nat (.prod .nat .nat), CkStTy, (authCodec S).Q]
      (.prod (authCodec S).R CkStTy) :=
  shadowArmC (ckBaseArmC S (fun fhst x => genOpkFixedKB F fhst x))

/-- `send{OPK,NoOPK}` arm. -/
@[expose] def ckSendArmC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, CkStTy, (authCodec S).Q]
      (.prod (authCodec S).R CkStTy) :=
  shadowBind2C (t := embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF)
    (liftAuthPrim1
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun s =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.fst (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))) fun idx =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.fst (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) fun chalP =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.snd (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) fun fhst =>
       authCkSendKB S F.K_on F.K_ro opk idx chalP fhst x sh)
      (.pair (.pair (.fst .v1) .v0) .v2))
    (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
    (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))

/-- `recv{OPK,NoOPK}` arm. -/
@[expose] def ckRecvArmC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, CkStTy, (authCodec S).Q]
      (.prod (authCodec S).R CkStTy) :=
  shadowBind2C (t := embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF)
    (liftAuthPrim1
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun s =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.fst (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))) fun idx =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.fst (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) fun chalP =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
         (.snd (.snd (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)))) fun fhst =>
       _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
         (authCkRecvKB S F.K_on F.K_ro opk idx chalP fhst x sh) fun r =>
       .ret (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v r)
         (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v sh)))
      (.pair (.pair (.fst .v1) .v0) .v2))
    (syncFixedShadowRespC F.K_cap .v0 (.snd .v2))
    (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0))))

/-- `roQuery` arm. -/
@[expose] def ckRoArmC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [PB 192, CkStTy, (authCodec S).Q]
      (.prod (authCodec S).R CkStTy) :=
  shadowArmC (.bind (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))))

/-- `roRootQuery` arm. -/
@[expose] def ckRoRootArmC (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), CkStTy, (authCodec S).Q]
      (.prod (authCodec S).R CkStTy) :=
  shadowArmC (.bind (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.snd (.fst .v1)))) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (ckRebuildE (.fst .v2) (.snd .v0)))))

/-- `revealDhSecrets` arm. -/
@[expose] def ckRevealDhArmC (S : Setup) :
    Comp pqAtomicOps pqAuthPrimIface [.unit, CkStTy, (authCodec S).Q]
      (.prod (authCodec S).R CkStTy) :=
  shadowArmC (.ret (.pair aNoneAtomicE .v1))

/-- `registerKey` arm. -/
@[expose] def ckRegisterArmC (S : Setup) :
    Comp pqAtomicOps pqAuthPrimIface [PB 32, CkStTy, (authCodec S).Q]
      (.prod (authCodec S).R CkStTy) :=
  shadowArmC (ckBaseArmC S (fun fhst sk => registerFixedKB fhst sk))

/-- The ck handle is `dispatchAuthQ` over the twelve named arms. -/
theorem prfCkKindHandleC_eq (S : Setup) (F : AuthKindFuels) :
    prfCkKindHandleC S F =
      dispatchAuthQ (.var (.succ .zero)) (ckInitPrinArmC S F) (ckCorruptArmC S F)
        (ckGenSpkArmC S F) (ckGenOpkArmC S F) (ckSendArmC S F true) (ckSendArmC S F false)
        (ckRecvArmC S F true) (ckRecvArmC S F false) (ckRoArmC S F) (ckRoRootArmC S F)
        (ckRevealDhArmC S) (ckRegisterArmC S) := rfl

end Arms

/-! ## §3. Dispatch descents -/

section Descent

open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC tightWidths)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (authQueryAtomicTy
  authSendQAtomicTy authRecvQAtomicTy dispatchAuthQ)
open Computational.Proofs.WordRAM.Form1.SokS (dynX_rename)

variable (A : AnsPred pqAuthPrimIface) (W : SiteD pqAtomicOps pqAuthPrimIface)

theorem dynX_canonP_caseSum_v0_inr {Γ : List (Ty pqAtomicSig)} {a c t : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqAuthPrimIface (a :: .sum a c :: Γ) t)
    (r : Comp pqAtomicOps pqAuthPrimIface (c :: .sum a c :: Γ) t) (x : c.denote) (ρ : Env Γ) :
    dynX A W (canonAuthPrimC tightWidths (.caseSum .v0 l r)) (.cons (Sum.inr x) ρ) =
      dynX A W (canonAuthPrimC tightWidths r) (.cons x (.cons (Sum.inr x) ρ)) :=
  Nat.zero_add _

theorem dynX_canonP_caseSum_v0_inl {Γ : List (Ty pqAtomicSig)} {a c t : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqAuthPrimIface (a :: .sum a c :: Γ) t)
    (r : Comp pqAtomicOps pqAuthPrimIface (c :: .sum a c :: Γ) t) (x : a.denote) (ρ : Env Γ) :
    dynX A W (canonAuthPrimC tightWidths (.caseSum .v0 l r)) (.cons (Sum.inl x) ρ) =
      dynX A W (canonAuthPrimC tightWidths l) (.cons x (.cons (Sum.inl x) ρ)) :=
  Nat.zero_add _

theorem dynX_canonP_caseSum_v1_inr {Γ : List (Ty pqAtomicSig)} {a c d t : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqAuthPrimIface (a :: d :: .sum a c :: Γ) t)
    (r : Comp pqAtomicOps pqAuthPrimIface (c :: d :: .sum a c :: Γ) t) (y : d.denote) (x : c.denote)
    (ρ : Env Γ) :
    dynX A W (canonAuthPrimC tightWidths (.caseSum (.var (.succ .zero)) l r))
        (.cons y (.cons (Sum.inr x) ρ)) =
      dynX A W (canonAuthPrimC tightWidths r) (.cons x (.cons y (.cons (Sum.inr x) ρ))) :=
  Nat.zero_add _

theorem dynX_canonP_caseSum_v1_inl {Γ : List (Ty pqAtomicSig)} {a c d t : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqAuthPrimIface (a :: d :: .sum a c :: Γ) t)
    (r : Comp pqAtomicOps pqAuthPrimIface (c :: d :: .sum a c :: Γ) t) (y : d.denote) (x : a.denote)
    (ρ : Env Γ) :
    dynX A W (canonAuthPrimC tightWidths (.caseSum (.var (.succ .zero)) l r))
        (.cons y (.cons (Sum.inl x) ρ)) =
      dynX A W (canonAuthPrimC tightWidths l) (.cons x (.cons y (.cons (Sum.inl x) ρ))) :=
  Nat.zero_add _

variable {σ : Ty pqAtomicSig} {Γ0 : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
  (a0 a1 : Comp pqAtomicOps pqAuthPrimIface (.nat :: σ :: authQueryAtomicTy :: Γ0) out)
  (a2 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: σ :: authQueryAtomicTy :: Γ0) out)
  (a3 : Comp pqAtomicOps pqAuthPrimIface
    (.prod .nat (.prod .nat .nat) :: σ :: authQueryAtomicTy :: Γ0) out)
  (a4 a5 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: σ :: authQueryAtomicTy :: Γ0) out)
  (a6 a7 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: σ :: authQueryAtomicTy :: Γ0) out)
  (a8 : Comp pqAtomicOps pqAuthPrimIface (PB 192 :: σ :: authQueryAtomicTy :: Γ0) out)
  (a9 : Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: σ :: authQueryAtomicTy :: Γ0) out)
  (a10 : Comp pqAtomicOps pqAuthPrimIface (.unit :: σ :: authQueryAtomicTy :: Γ0) out)
  (a11 : Comp pqAtomicOps pqAuthPrimIface (PB 32 :: σ :: authQueryAtomicTy :: Γ0) out)
  (s : σ.denote) (ρ : Env Γ0)

/-- Shorthand for the dispatched computation over `σ :: Q :: Γ0`. -/
local notation "DISP" => dispatchAuthQ (I := pqAuthPrimIface) (Γ := σ :: authQueryAtomicTy :: Γ0)
  (Expr.var (Var.succ Var.zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11

theorem dynX_dispatch_0 (x : ℕ) :
    dynX A W (canonAuthPrimC tightWidths DISP) (.cons s (.cons (Sum.inl x) ρ)) =
      dynX A W (canonAuthPrimC tightWidths a0) (.cons x (.cons s (.cons (Sum.inl x) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  exact dynX_canonP_caseSum_v1_inl A W _ _ _ _ _

theorem dynX_dispatch_1 (x : ℕ) :
    dynX A W (canonAuthPrimC tightWidths DISP) (.cons s (.cons (Sum.inr (Sum.inl x)) ρ)) =
      dynX A W (canonAuthPrimC tightWidths a1)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inl x)) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canonP_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  refine (dynX_canonP_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonAuthPrimC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

theorem dynX_dispatch_2 (x : (Ty.prod .nat .nat).denote) :
    dynX A W (canonAuthPrimC tightWidths DISP) (.cons s (.cons (Sum.inr (Sum.inr (Sum.inl x))) ρ)) =
      dynX A W (canonAuthPrimC tightWidths a2)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inl x))) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canonP_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 1 refine (dynX_canonP_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canonP_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonAuthPrimC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

theorem dynX_dispatch_3 (x : (Ty.prod .nat (.prod .nat .nat)).denote) :
    dynX A W (canonAuthPrimC tightWidths DISP) (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) ρ)) =
      dynX A W (canonAuthPrimC tightWidths a3)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canonP_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 2 refine (dynX_canonP_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canonP_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonAuthPrimC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

theorem dynX_dispatch_4 (x : authSendQAtomicTy.denote) :
    dynX A W (canonAuthPrimC tightWidths DISP) (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) ρ)) =
      dynX A W (canonAuthPrimC tightWidths a4)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canonP_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 3 refine (dynX_canonP_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canonP_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonAuthPrimC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

theorem dynX_dispatch_5 (x : authSendQAtomicTy.denote) :
    dynX A W (canonAuthPrimC tightWidths DISP) (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))) ρ)) =
      dynX A W (canonAuthPrimC tightWidths a5)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canonP_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 4 refine (dynX_canonP_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canonP_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonAuthPrimC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

theorem dynX_dispatch_6 (x : authRecvQAtomicTy.denote) :
    dynX A W (canonAuthPrimC tightWidths DISP) (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))))) ρ)) =
      dynX A W (canonAuthPrimC tightWidths a6)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))))) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canonP_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 5 refine (dynX_canonP_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canonP_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonAuthPrimC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

theorem dynX_dispatch_7 (x : authRecvQAtomicTy.denote) :
    dynX A W (canonAuthPrimC tightWidths DISP) (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))))) ρ)) =
      dynX A W (canonAuthPrimC tightWidths a7)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))))) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canonP_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 6 refine (dynX_canonP_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canonP_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonAuthPrimC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

theorem dynX_dispatch_8 (x : (PB 192).denote) :
    dynX A W (canonAuthPrimC tightWidths DISP) (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))))))) ρ)) =
      dynX A W (canonAuthPrimC tightWidths a8)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))))))) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canonP_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 7 refine (dynX_canonP_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canonP_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonAuthPrimC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

theorem dynX_dispatch_9 (x : (Ty.prod (PB 32) (PB 32)).denote) :
    dynX A W (canonAuthPrimC tightWidths DISP) (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))))))) ρ)) =
      dynX A W (canonAuthPrimC tightWidths a9)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))))))) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canonP_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 8 refine (dynX_canonP_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canonP_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonAuthPrimC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

theorem dynX_dispatch_10 (x : Unit) :
    dynX A W (canonAuthPrimC tightWidths DISP) (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))))))))) ρ)) =
      dynX A W (canonAuthPrimC tightWidths a10)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))))))))) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canonP_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 9 refine (dynX_canonP_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canonP_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonAuthPrimC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

theorem dynX_dispatch_11 (x : (PB 32).denote) :
    dynX A W (canonAuthPrimC tightWidths DISP) (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (x)))))))))))) ρ)) =
      dynX A W (canonAuthPrimC tightWidths a11)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (x)))))))))))) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canonP_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 10 refine (dynX_canonP_caseSum_v0_inr A W _ _ _ _).trans ?_
  rw [canonAuthPrimC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)
end Descent

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXArms
