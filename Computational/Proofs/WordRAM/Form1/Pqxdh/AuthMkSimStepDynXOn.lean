/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimLoopCaps
import Computational.Proofs.WordRAM.Form1.SokS

/-!
# Kind-`0` per-step `exactX` bound for `canonAuMkR.handle` (`AuthMkSimStepDynXOn`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

The ten online (kind `0`) arms of `prfMkKindHandleC`: the dispatch descent onto each arm, one
`evalCompDXG` certificate per arm, and the resulting per-step bound.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOn

open _root_.ReductionDsl (Comp Env Ty Var pqAtomicOps pqAtomicSig PB)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (prfMkStTy idealShadowTy prfMkCoreTy
  prfMkStepPreTy authRespTy letV bindV v liftPrimComp)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  roBothAvlTy fixedRoCacheE fixedRootRoCacheE authSendQAtomicTy authRecvQAtomicTy
  initPrin1KeyFixedKB corruptFixedKB genSpkFixedKB genOpkFixedKB registerFixedKB aNoneAtomicE
  syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (shA liftPrfMk1
  mkPostRunC mkBaseArmC authMkSendPreKB authMkRecvPreKB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase (MkStTy)

/-! ## §1. The online arms (un-renamed) -/

section Arms

/-- The arm environment (payload, state, query). -/
abbrev OnEnv (S : Setup) (arg : Ty pqAtomicSig) : List (Ty pqAtomicSig) :=
  [arg, .prod (.prod (embedTy prfMkStTy) roBothAvlTy) shA, (authCodec S).Q]

/-- The arm result type. -/
abbrev OnOut (S : Setup) : Ty pqAtomicSig :=
  .prod (authCodec S).R (.prod (.prod (embedTy prfMkStTy) roBothAvlTy) shA)

/-- A base (shadow-wrapped `mkBaseArmC`) arm. -/
@[expose] def mkBaseArm (S : Setup) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy → Var Γ₂ arg →
      Comp pqxdhOps pqPrimIface Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF) :
    Comp pqAtomicOps pqPrfMkIface (OnEnv S (embedTy arg)) (OnOut S) :=
  shadowArmC (mkBaseArmC S step)

/-- The `onlineArm` of `prfMkKindHandleC S F` (send/recv). -/
@[expose] def mkOnlineArm (S : Setup) (F : AuthKindFuels) {arg : Ty pqSig}
    (preStep : ∀ {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ],
      Var Γ₁ prfMkCoreTy → Var Γ₂ arg → Var Γ₃ idealShadowTy →
      Comp pqxdhOps pqPrimIface Δ (.prod prfMkStepPreTy idealShadowTy)) :
    Comp pqAtomicOps pqPrfMkIface (OnEnv S (embedTy arg)) (OnOut S) :=
  shadowBindC (t := embedTy (.prod authRespTy prfMkStTy))
    (liftPrfMk1
      (letV (.fst (.fst (.var .zero))) fun s =>
       letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
       letV (.fst (v s)) fun _bud =>
       letV (.snd (v s)) fun core =>
       bindV (liftPrimComp (preStep core x sh)) fun preSh =>
       letV (.fst (v preSh)) fun _pre =>
       letV (.snd (v preSh)) fun _sh1 =>
       mkPostRunC S F.K_on (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero)))
         (.succ .zero) .zero)
      (.pair (.pair (.fst .v1) .v0) .v2))
    (.bind (syncRoBothC F.K_cap
        (fixedRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
        (fixedRootRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
        (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))

@[expose] def armInitPrin (S : Setup) (F : AuthKindFuels) :=
  mkBaseArm S (fun fhst u => initPrin1KeyFixedKB F fhst u)
@[expose] def armCorrupt (S : Setup) (F : AuthKindFuels) :=
  mkBaseArm S (fun fhst u => corruptFixedKB F fhst u)
@[expose] def armGenSpk (S : Setup) (F : AuthKindFuels) :=
  mkBaseArm S (fun fhst x => genSpkFixedKB F fhst x)
@[expose] def armGenOpk (S : Setup) (F : AuthKindFuels) :=
  mkBaseArm S (fun fhst x => genOpkFixedKB F fhst x)
@[expose] def armRegister (S : Setup) :=
  mkBaseArm S (fun fhst sk => registerFixedKB fhst sk)
@[expose] def armRevealDh (S : Setup) :
    Comp pqAtomicOps pqPrfMkIface (OnEnv S .unit) (OnOut S) :=
  shadowArmC (.ret (.pair aNoneAtomicE .v1))
@[expose] def armSend (S : Setup) (F : AuthKindFuels) (opk : Bool) :=
  mkOnlineArm S F (fun core x sh => authMkSendPreKB S F.K_on F.K_ro opk core x sh)
@[expose] def armRecv (S : Setup) (F : AuthKindFuels) (opk : Bool) :=
  mkOnlineArm S F (fun core x sh => bindV (authMkRecvPreKB S F.K_on F.K_ro opk core x sh) fun r =>
    .ret (.pair (v r) (v sh)))

end Arms

/-! ## §2. Dispatch descent onto the online arms -/

section Descent

open _root_.ReductionDsl (Var)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (prfMkKindHandleC
  prfMsgKeys1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (dispatchAuthQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfMkC canonPrfMkR tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX (canonPrfMkC_compRename
  dynX_canon_caseSum_v0_inr dynX_canon_caseSum_v0_inl dynX_canon_caseSum_v1_inr)
open Computational.Proofs.WordRAM.Form1.SokS (dynX_rename)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)

variable (A : AnsPred pqPrfMkIface) (W : SiteD pqAtomicOps pqPrfMkIface)

theorem dynX_canon_caseSum_v1_inl {Γ : List (Ty pqAtomicSig)} {a c d t : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqPrfMkIface (a :: d :: .sum a c :: Γ) t)
    (r : Comp pqAtomicOps pqPrfMkIface (c :: d :: .sum a c :: Γ) t) (y : d.denote) (x : a.denote)
    (ρ : Env Γ) :
    dynX A W (canonPrfMkC tightWidths (.caseSum (.var (.succ .zero)) l r))
        (.cons y (.cons (Sum.inl x) ρ)) =
      dynX A W (canonPrfMkC tightWidths l) (.cons x (.cons y (.cons (Sum.inl x) ρ))) :=
  Nat.zero_add _

/-- **`initPrin` descent**: the handle's `dynX` is the `initPrin` arm's. -/
theorem dynX_mkHandle_initPrin (S : Setup) (b : QueryBudget) (s : MkStTy.denote) (t : AuthQuery S)
    (x : (show Ty pqAtomicSig from .nat).denote)
    (hq : (authCodec S).qenc t = .inl x) :
    dynX A W (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      dynX A W (canonPrfMkC tightWidths (armInitPrin S (AuthKindFuels.ofBudget S b)))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  rw [hq]
  show dynX A W (canonPrfMkC tightWidths (prfMkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  unfold prfMkKindHandleC dispatchAuthQ
  dsimp only
  refine (dynX_canon_caseSum_v1_inl A W _ _ _ _ _).trans ?_
  rfl

/-- **`corrupt` descent**: the handle's `dynX` is the `corrupt` arm's. -/
theorem dynX_mkHandle_corrupt (S : Setup) (b : QueryBudget) (s : MkStTy.denote) (t : AuthQuery S)
    (x : (show Ty pqAtomicSig from .nat).denote)
    (hq : (authCodec S).qenc t = .inr (.inl x)) :
    dynX A W (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      dynX A W (canonPrfMkC tightWidths (armCorrupt S (AuthKindFuels.ofBudget S b)))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  rw [hq]
  show dynX A W (canonPrfMkC tightWidths (prfMkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  unfold prfMkKindHandleC dispatchAuthQ
  dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  refine (dynX_canon_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

/-- **`genSpk` descent**: the handle's `dynX` is the `genSpk` arm's. -/
theorem dynX_mkHandle_genSpk (S : Setup) (b : QueryBudget) (s : MkStTy.denote) (t : AuthQuery S)
    (x : (show Ty pqAtomicSig from .prod .nat .nat).denote)
    (hq : (authCodec S).qenc t = .inr (.inr (.inl x))) :
    dynX A W (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      dynX A W (canonPrfMkC tightWidths (armGenSpk S (AuthKindFuels.ofBudget S b)))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  rw [hq]
  show dynX A W (canonPrfMkC tightWidths (prfMkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  unfold prfMkKindHandleC dispatchAuthQ
  dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 1 refine (dynX_canon_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canon_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

/-- **`genOpk` descent**: the handle's `dynX` is the `genOpk` arm's. -/
theorem dynX_mkHandle_genOpk (S : Setup) (b : QueryBudget) (s : MkStTy.denote) (t : AuthQuery S)
    (x : (show Ty pqAtomicSig from .prod .nat (.prod .nat .nat)).denote)
    (hq : (authCodec S).qenc t = .inr (.inr (.inr (.inl x)))) :
    dynX A W (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      dynX A W (canonPrfMkC tightWidths (armGenOpk S (AuthKindFuels.ofBudget S b)))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  rw [hq]
  show dynX A W (canonPrfMkC tightWidths (prfMkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  unfold prfMkKindHandleC dispatchAuthQ
  dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 2 refine (dynX_canon_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canon_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

/-- **`sendOpk` descent**: the handle's `dynX` is the `sendOpk` arm's. -/
theorem dynX_mkHandle_sendOpk (S : Setup) (b : QueryBudget) (s : MkStTy.denote) (t : AuthQuery S)
    (x : (show Ty pqAtomicSig from authSendQAtomicTy).denote)
    (hq : (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inl x))))) :
    dynX A W (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      dynX A W (canonPrfMkC tightWidths (armSend S (AuthKindFuels.ofBudget S b) true))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  rw [hq]
  show dynX A W (canonPrfMkC tightWidths (prfMkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  unfold prfMkKindHandleC dispatchAuthQ
  dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 3 refine (dynX_canon_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canon_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

/-- **`sendNoOpk` descent**: the handle's `dynX` is the `sendNoOpk` arm's. -/
theorem dynX_mkHandle_sendNoOpk (S : Setup) (b : QueryBudget) (s : MkStTy.denote) (t : AuthQuery S)
    (x : (show Ty pqAtomicSig from authSendQAtomicTy).denote)
    (hq : (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inl x)))))) :
    dynX A W (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      dynX A W (canonPrfMkC tightWidths (armSend S (AuthKindFuels.ofBudget S b) false))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  rw [hq]
  show dynX A W (canonPrfMkC tightWidths (prfMkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  unfold prfMkKindHandleC dispatchAuthQ
  dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 4 refine (dynX_canon_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canon_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

/-- **`recvOpk` descent**: the handle's `dynX` is the `recvOpk` arm's. -/
theorem dynX_mkHandle_recvOpk (S : Setup) (b : QueryBudget) (s : MkStTy.denote) (t : AuthQuery S)
    (x : (show Ty pqAtomicSig from authRecvQAtomicTy).denote)
    (hq : (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) :
    dynX A W (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      dynX A W (canonPrfMkC tightWidths (armRecv S (AuthKindFuels.ofBudget S b) true))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  rw [hq]
  show dynX A W (canonPrfMkC tightWidths (prfMkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  unfold prfMkKindHandleC dispatchAuthQ
  dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 5 refine (dynX_canon_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canon_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

/-- **`recvNoOpk` descent**: the handle's `dynX` is the `recvNoOpk` arm's. -/
theorem dynX_mkHandle_recvNoOpk (S : Setup) (b : QueryBudget) (s : MkStTy.denote) (t : AuthQuery S)
    (x : (show Ty pqAtomicSig from authRecvQAtomicTy).denote)
    (hq : (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) :
    dynX A W (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      dynX A W (canonPrfMkC tightWidths (armRecv S (AuthKindFuels.ofBudget S b) false))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  rw [hq]
  show dynX A W (canonPrfMkC tightWidths (prfMkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  unfold prfMkKindHandleC dispatchAuthQ
  dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 6 refine (dynX_canon_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canon_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

/-- **`revealDh` descent**: the handle's `dynX` is the `revealDh` arm's. -/
theorem dynX_mkHandle_revealDh (S : Setup) (b : QueryBudget) (s : MkStTy.denote) (t : AuthQuery S)
    (x : (show Ty pqAtomicSig from .unit).denote)
    (hq : (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))))) :
    dynX A W (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      dynX A W (canonPrfMkC tightWidths (armRevealDh S))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  rw [hq]
  show dynX A W (canonPrfMkC tightWidths (prfMkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  unfold prfMkKindHandleC dispatchAuthQ
  dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 9 refine (dynX_canon_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canon_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

/-- **`register` descent**: the handle's `dynX` is the `register` arm's. -/
theorem dynX_mkHandle_register (S : Setup) (b : QueryBudget) (s : MkStTy.denote) (t : AuthQuery S)
    (x : (show Ty pqAtomicSig from PB 32).denote)
    (hq : (authCodec S).qenc t = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (x)))))))))))) :
    dynX A W (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      dynX A W (canonPrfMkC tightWidths (armRegister S))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  rw [hq]
  show dynX A W (canonPrfMkC tightWidths (prfMkKindHandleC S (AuthKindFuels.ofBudget S b))) _ = _
  unfold prfMkKindHandleC dispatchAuthQ
  dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 10 refine (dynX_canon_caseSum_v0_inr A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]
  exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

end Descent

/-! ## §3. Kind `0` per-step bound from the ten arm bounds -/

section KindOn

open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatPrfMkG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuMkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfMkC canonPrfMkR tightWidths)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (prfMsgKeys1KeyKindProgH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase (auMkAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (EnvBShp EnvBShpOK auMkRawAns
  auMkRawTightSiteD)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX (bshpBot mkHandleEnvShp MkDynStInv
  BShpOK.mono authQ_bshpOK canonAuMk_handle_exactX_le_rawDynX)
open _root_.SignalPqxdh.Security.RAM (authGame)

/-- The send/recv (online-ratchet) queries. -/
@[expose] def IsSendRecvAuthQ {S : Setup} : AuthQuery S → Prop
  | .sendOPK .. | .sendNoOPK .. | .recvOPK .. | .recvNoOPK .. => True
  | _ => False

instance {S : Setup} (t : AuthQuery S) : Decidable (IsSendRecvAuthQ t) := by
  cases t <;> unfold IsSendRecvAuthQ <;> infer_instance

/-- Arm environment shape (payload, state, query). -/
@[expose] def onEnvShp (S : Setup) (arg : Ty pqAtomicSig) : EnvBShp (OnEnv S arg) :=
  .cons (bshpBot ⟨0, 1⟩ _) (mkHandleEnvShp S)

/-- Per-arm `dynX` bound on the arm's shape-conforming environments. -/
abbrev ArmLe (S : Setup) {arg : Ty pqAtomicSig} (w Lq T : ℕ)
    (c : Comp pqAtomicOps pqPrfMkIface (OnEnv S arg) (OnOut S)) : Prop :=
  ∀ ρ, EnvBShpOK Lq (onEnvShp S arg) ρ →
    dynX auMkRawAns (auMkRawTightSiteD w) (canonPrfMkC tightWidths c) ρ ≤ T

/-- **Kind `0` per-step bound** from the ten online-arm bounds (base arms `≤ TB`, send/recv
arms `≤ TSR`). -/
theorem canonAuMk_handle_exactX_le_onArmsT (S : Setup) (b : QueryBudget) {w : ℕ} (hw6 : 6 ≤ w)
    {Lq TB TSR : ℕ}
    (hInit : ArmLe S w Lq TB (armInitPrin S (AuthKindFuels.ofBudget S b)))
    (hCorr : ArmLe S w Lq TB (armCorrupt S (AuthKindFuels.ofBudget S b)))
    (hSpk : ArmLe S w Lq TB (armGenSpk S (AuthKindFuels.ofBudget S b)))
    (hOpk : ArmLe S w Lq TB (armGenOpk S (AuthKindFuels.ofBudget S b)))
    (hRev : ArmLe S w Lq TB (armRevealDh S))
    (hReg : ArmLe S w Lq TB (armRegister S))
    (hSend : ∀ opk, ArmLe S w Lq TSR (armSend S (AuthKindFuels.ofBudget S b) opk))
    (hRecv : ∀ opk, ArmLe S w Lq TSR (armRecv S (AuthKindFuels.ofBudget S b) opk))
    {s : MkStTy.denote} (t : AuthQuery S) (hk : (authGame S).kind t = 0) (hs : MkDynStInv Lq s)
    (hq : ((authGame S).encQ t).length / 9 ≤ Lq) :
    exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
        (canonAuMkR S b w (by omega)).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      if IsSendRecvAuthQ t then TSR else TB := by
  have hQ := BShpOK.mono hq _ _ _ (authQ_bshpOK S t)
  have hraw : dynX auMkRawAns (auMkRawTightSiteD w)
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)).handle
      (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤ if IsSendRecvAuthQ t then TSR else TB := by
    cases t with
    | initPrin u =>
        rw [dynX_mkHandle_initPrin _ _ S b s _ _ rfl]
        exact hInit _ ⟨hQ.1 _ rfl, hs, hQ, trivial⟩
    | corruptIK u =>
        rw [dynX_mkHandle_corrupt _ _ S b s _ _ rfl]
        exact hCorr _ ⟨hQ.2 _ rfl |>.1 _ rfl, hs, hQ, trivial⟩
    | genSPK u j =>
        rw [dynX_mkHandle_genSpk _ _ S b s _ _ rfl]
        exact hSpk _ ⟨hQ.2 _ rfl |>.2 _ rfl |>.1 _ rfl, hs, hQ, trivial⟩
    | genOPK u j o =>
        rw [dynX_mkHandle_genOpk _ _ S b s _ _ rfl]
        exact hOpk _ ⟨hQ.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.1 _ rfl, hs, hQ, trivial⟩
    | sendOPK u i bu m0 m1 =>
        rw [dynX_mkHandle_sendOpk _ _ S b s _ _ rfl]
        exact hSend true _ ⟨hQ.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.1 _ rfl, hs, hQ, trivial⟩
    | sendNoOPK u i bu m0 m1 =>
        rw [dynX_mkHandle_sendNoOpk _ _ S b s _ _ rfl]
        exact hSend false _ ⟨hQ.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.1 _ rfl, hs,
          hQ, trivial⟩
    | recvOPK k j o msg =>
        rw [dynX_mkHandle_recvOpk _ _ S b s _ _ rfl]
        exact hRecv true _ ⟨hQ.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl
          |>.1 _ rfl, hs, hQ, trivial⟩
    | recvNoOPK k j l msg =>
        rw [dynX_mkHandle_recvNoOpk _ _ S b s _ _ rfl]
        exact hRecv false _ ⟨hQ.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl
          |>.2 _ rfl |>.1 _ rfl, hs, hQ, trivial⟩
    | roQuery sec =>
        exact absurd (hk.symm.trans (show (authGame S).kind (.roQuery sec) = (1 : Fin 2) from rfl))
          (by decide)
    | roRootQuery rk dh =>
        exact absurd
          (hk.symm.trans (show (authGame S).kind (.roRootQuery rk dh) = (1 : Fin 2) from rfl))
          (by decide)
    | revealDhSecrets =>
        rw [dynX_mkHandle_revealDh _ _ S b s _ _ rfl]
        exact hRev _ ⟨hQ.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl
          |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.1 _ rfl, hs, hQ, trivial⟩
    | registerKey sk =>
        rw [dynX_mkHandle_register _ _ S b s _ _ rfl]
        exact hReg _ ⟨hQ.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl
          |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl |>.2 _ rfl, hs, hQ, trivial⟩
  exact (canonAuMk_handle_exactX_le_rawDynX S b hw6 _).trans hraw

end KindOn

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOn
