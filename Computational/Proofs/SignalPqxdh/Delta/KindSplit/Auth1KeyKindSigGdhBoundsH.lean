/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Soundness -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SoundnessTwoClass -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoist
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigStepBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigWire
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhSessionSplit -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhSessionSplit
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElimQueryBound
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSiggdhEq

/-!
# Query caps for the hoisted one-key `Auth` `sig` (`a1s2KindProgH`) and `gdh` (`a1g2KindProgH`) programs (E8 lane A1)

Proves all three query-class caps required by `sigAdvOf` and `gdhAdvOf` in
`Computational/Specifications/Pqxdh/Security/HeadlineRAM.lean` for the hoisted shadow-indexed
programs `a1s2KindProgH` and `a1g2KindProgH`:

1. **`isSigChalQuery` cap `2 * min S.N_spk_tot S.N_recv`**: proved both modulo
   `simulateQ (primElimL sigAndDdhSpec P)` (`a1s2KindProgH_sigCap`, `a1g2KindProgH_sigCap`) and
   directly on `H.eval` (`a1s2KindProgH_sigBounded`, `a1g2KindProgH_sigBounded`).
2. **`isDdhChalQuery` cap `authGdhQueryBudget S b`**: proved both modulo
   `simulateQ (primElimL sigAndDdhSpec P)` (`a1s2KindProgH_ddhCap`, `a1g2KindProgH_ddhCap`) and
   directly on `H.eval` (`a1s2KindProgH_ddhBounded`, `a1g2KindProgH_ddhBounded`).
3. **Structural `isPrimQuery` cap `gdhPrimQueryBudget S b`** directly on `H.eval`
   (`a1s2KindProgH_primBounded_gdhPrimQueryBudget`, `a1g2KindProgH_primBounded_gdhPrimQueryBudget`)
   via `CostedReduction.queryBound_eval₂` with heavy session class `isAuthSessionQ`, plus syntactic
   `primQueryBudget S b` totals (`a1s2KindProgH_q_prim`, `a1g2KindProgH_q_prim`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Var Expr Comp CostedReduction pqAtomicSig pqAtomicOps PB
  isGameQuery onGame)
open _root_.SignalPqxdh (Primitives CryptoWellFormedPrimitivesδ PrimBaseSpec Setup QueryBudget Bytes AuthQuery AuthAdversary
  BoundedAdv authSpec sigAndDdhSpec isSigChalQuery isDdhChalQuery isPrimQuery primQueryBudget)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqGapDhIface pqSigAndDdhIface
  chalIfacePrimQueryWeight)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec)
open _root_.SignalPqxdh.Security (authGdhQueryBudget gdhPrimQueryBudget
  authChalIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (liftBase)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp
  split_prim_eq_gdhPrimQueryBudget)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs
  (onBaseF corruptB genOpkB registerB fgRegisterC fgGenSpk2C a1gInitPrin2C a1gGenSpk2C
   isAuthSessionQ authAdv_sessionBound_on authAdv_gameBound)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthSigDdh mapComp compRename tlAuthSigDdh
  compRename_queries mapComp_queries_le tlAuthSigDdh_primW samplerZeroQueryWeight_eq authQenc_eq)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElimQueryBound
  (isQueryBoundP_simulateQ_primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels wk1 dispatchAuthQ authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy
   authRespAtomicTy aNoneAtomicE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (dispatchAuthQ_queries_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
  (dispatchAuthQEval dispatchAuthQ_eval_qenc)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (aop avlSearchResTy avlSearchPair32C avlInsertAtPathC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
  (avlSearchPair32C_queries avlInsertAtPathC_queries)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (seqRootEntryTy fgAuthShadowAuxTy a1g2ShadowStTy a1s2ShadowStTy fgCoreOutTy
   auxFgRootRoAvlE auxFgRootSessE auxFgRootCtrE wk0 liftCs0 liftCs1 liftGdh0 liftGdh1
   a1sCaseAPa2AtomicE a1sSimAtomicE a1sSigBAtomicE patchWithShadowC rootPatchWithShadowC
   sampleRootPair64LegC rootSessScanC a1gInitPrin2LegC fgCorruptLegC a1gGenSpk2LegC fgGenOpkLegC fgRegisterLegC
   fgCoreArm_initPrin fgCoreArm_corrupt fgCoreArm_genSPK fgCoreArm_genOPK fgCoreArm_revealDh
   fgCoreArm_registerKey a1gWrapCoreArm a1sDelegateCoreArm a1sWrapNonSendArm
   a1gArm_initPrin a1gArm_corrupt a1gArm_genSPK a1gArm_genOPK a1gArm_recv a1gArm_roQuery
   a1gArm_revealDh a1gArm_registerKey
   a1sArm_initPrin a1sArm_corrupt a1sArm_genSPK a1sArm_genOPK a1sArm_recv a1sArm_roQuery
   a1sArm_revealDh a1sArm_registerKey)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (sendBundleOkB5E fgGenSpk2CH a1gGenSpk2CH a1gGenSpk2LegCH fgCoreArm_genSPKH
   a1gArm_genSPKH a1sArm_genSPKH fgSend2ShadowCH a1sSendCheckLegCH fgCoreArm_sendH
   a1gArm_sendH a1sArm_sendH fgCoreArm_roRootQueryH a1gArm_roRootQueryH a1sArm_roRootQueryH
   a1g2KindHandleH a1s2KindHandleH a1g2KindProgH a1s2KindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine
  (isQueryBoundP_of_authCoinDropRel a1g2KindProgH_elim a1s2KindProgH_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
  (mkSecretPosAtomic_prim_le rootSessScanAtomic_prim_eq
   a1gArm_roQuery_prim_le a1sArm_roQuery_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
  (a1gArm_recv_prim_le a1sArm_recv_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
  (a1g2KindInit_prim_eq a1s2KindInit_prim_eq a1g2KindFinish_prim_le a1s2KindFinish_prim_eq)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSiggdhEq
  (pqxdhAuth1KeyKind_sig_bounded pqxdhAuth1KeyKind_gdh_bounded)

/-! ## 1. Non-primitive query caps (`isSigChalQuery`, `isDdhChalQuery`) -/

section NonPrimCaps

variable (P : Primitives) (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b)

/-- `isSigChalQuery` cap of `a1s2KindProgH` modulo `primElimL sigAndDdhSpec P`. -/
theorem a1s2KindProgH_sigCap (hP : CryptoWellFormedPrimitivesδ P)
    (pk : Bytes) (hpk : ∃ sk, pk = P.x25519Base sk) :
    IsQueryBoundP (simulateQ (primElimL sigAndDdhSpec P)
        ((a1s2KindProgH S b).eval (fun _ => A.1.run) pk))
      (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) :=
  isQueryBoundP_of_authCoinDropRel _ (fun _ => by simp [isSigChalQuery])
    (a1s2KindProgH_elim S b P hP (fun _ => A.1.run) pk hpk)
    (isQueryBoundP_simulateQ_primElimL P _ (fun _ => by simp [isSigChalQuery]) _ _
      ((pqxdhAuth1KeyKind_sig_bounded S b A).1 pk))

/-- `isDdhChalQuery` cap of `a1s2KindProgH` modulo `primElimL sigAndDdhSpec P`. -/
theorem a1s2KindProgH_ddhCap (hP : CryptoWellFormedPrimitivesδ P)
    (pk : Bytes) (hpk : ∃ sk, pk = P.x25519Base sk) :
    IsQueryBoundP (simulateQ (primElimL sigAndDdhSpec P)
        ((a1s2KindProgH S b).eval (fun _ => A.1.run) pk))
      (fun q => isDdhChalQuery q = true) (authGdhQueryBudget S b) :=
  isQueryBoundP_of_authCoinDropRel _ (fun _ => by simp [isDdhChalQuery])
    (a1s2KindProgH_elim S b P hP (fun _ => A.1.run) pk hpk)
    (isQueryBoundP_simulateQ_primElimL P _ (fun _ => by simp [isDdhChalQuery]) _ _
      ((pqxdhAuth1KeyKind_sig_bounded S b A).2.1 pk))

/-- `isDdhChalQuery` cap of `a1g2KindProgH` modulo `primElimL sigAndDdhSpec P`. -/
theorem a1g2KindProgH_ddhCap (hP : CryptoWellFormedPrimitivesδ P)
    (U V : Bytes) (hUV : (∃ u, U = P.x25519Base u) ∧ (∃ v, V = P.x25519Base v)) :
    IsQueryBoundP (simulateQ (primElimL sigAndDdhSpec P)
        ((a1g2KindProgH S b).eval (fun _ => A.1.run) (U, V)))
      (fun q => isDdhChalQuery q = true) (authGdhQueryBudget S b) :=
  isQueryBoundP_of_authCoinDropRel _ (fun _ => by simp [isDdhChalQuery])
    (a1g2KindProgH_elim S b P hP (fun _ => A.1.run) (U, V) hUV)
    (isQueryBoundP_simulateQ_primElimL P _ (fun _ => by simp [isDdhChalQuery]) _ _
      ((pqxdhAuth1KeyKind_gdh_bounded S b A).1 U V))

/-- `isSigChalQuery` cap of `a1g2KindProgH` modulo `primElimL sigAndDdhSpec P`. -/
theorem a1g2KindProgH_sigCap (hP : CryptoWellFormedPrimitivesδ P)
    (U V : Bytes) (hUV : (∃ u, U = P.x25519Base u) ∧ (∃ v, V = P.x25519Base v)) :
    IsQueryBoundP (simulateQ (primElimL sigAndDdhSpec P)
        ((a1g2KindProgH S b).eval (fun _ => A.1.run) (U, V)))
      (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) :=
  isQueryBoundP_of_authCoinDropRel _ (fun _ => by simp [isSigChalQuery])
    (a1g2KindProgH_elim S b P hP (fun _ => A.1.run) (U, V) hUV)
    (isQueryBoundP_simulateQ_primElimL P _ (fun _ => by simp [isSigChalQuery]) _ _
      ((pqxdhAuth1KeyKind_gdh_bounded S b A).2.1 U V))

end NonPrimCaps

/-! ## 2. Per-arm primitive-query bounds for hoisted send arms and light non-session arms -/

section ArmPrimBounds

private theorem comp_queries_ai_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (x : Comp pqAtomicOps aiAuthSigDdh.toIface Γ t) (wq : pqAuthSigAndDdhIface.Tag → ℕ) :
    Comp.queries (I := pqAuthSigAndDdhIface) wq samplerZeroQueryWeight x =
      Comp.queries (I := aiAuthSigDdh.toIface) wq (fun _ => 0) x := rfl

private theorem liftCs1_prim_eq {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] out)
    (argE : Expr pqAtomicOps Γ (AtomicLift.embedTy a)) :
    Comp.queries (I := pqAuthSigAndDdhIface) authChalIfacePrimQueryWeight samplerZeroQueryWeight
        (liftCs1 c argE) =
      (mapComp tlAuthSigDdh c).queries authChalIfacePrimQueryWeight (fun _ => 0) :=
  (Nat.zero_add _).trans ((compRename_queries (ξ := fun {_} => wk1 (Γ := Γ))
    authChalIfacePrimQueryWeight samplerZeroQueryWeight (mapComp tlAuthSigDdh c)).trans
      (comp_queries_ai_eq (mapComp tlAuthSigDdh c) authChalIfacePrimQueryWeight))

private theorem liftGdh1_prim_eq {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out)
    (argE : Expr pqAtomicOps Γ (AtomicLift.embedTy a)) :
    Comp.queries (I := pqAuthSigAndDdhIface) authChalIfacePrimQueryWeight samplerZeroQueryWeight
        (liftGdh1 c argE) =
      (mapComp tlAuthSigDdh (liftGdhComp c)).queries authChalIfacePrimQueryWeight (fun _ => 0) :=
  liftCs1_prim_eq (liftGdhComp c) argE

private theorem mapComp_prim_le {Δ : List (Ty pqSig)} {out : Ty pqSig}
    (c : Comp pqxdhOps pqSigAndDdhIface Δ out) :
    (mapComp tlAuthSigDdh c).queries authChalIfacePrimQueryWeight (fun _ => 0) ≤
      c.queries chalIfacePrimQueryWeight (fun _ => 0) :=
  mapComp_queries_le tlAuthSigDdh _ (fun _ => 0) _ tlAuthSigDdh_primW c

private theorem a1gWrapCoreArm_prim_eq (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1g2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    (a1gWrapCoreArm F stE core).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight =
      core.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight := by
  simp [a1gWrapCoreArm, Comp.queries, compRename_queries]

private theorem a1sDelegateCoreArm_prim_eq (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    (a1sDelegateCoreArm F stE core).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight =
      core.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight := by
  simp [a1sDelegateCoreArm, Comp.queries, compRename_queries]

private theorem a1sWrapNonSendArm_prim_eq (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) :
    (a1sWrapNonSendArm F stE core).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight =
      core.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight := by
  simp [a1sWrapNonSendArm, a1sDelegateCoreArm, Comp.queries, compRename_queries]

local macro "leg_prim_simp" : tactic => `(tactic|
  simp [liftGdhComp, Comp.liftChal, liftBase, patchWithShadowC, rootPatchWithShadowC,
    sampleRootPair64LegC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.entryMatchesC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.ddhEqOptC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.ddhEqC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideOptC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkSecretPosC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkPairPosC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.resolveSigPkC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.koskBundleOkPowsC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.koskSenderOkPowsC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.lookupSpkSkC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestHC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkHC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkHC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.koskBundleOkPowsHC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.resolveSigPkHC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.honestPeerHC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.extractHC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bundleLenOkE,
    sendBundleOkB5E, fgGenSpk2CH, a1gGenSpk2CH, a1gGenSpk2LegCH,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseSumV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findMV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mapMV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.anyMV,
    Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC,
    Comp.findBoundedM, Comp.anyBoundedM, Comp.mapBoundedM,
    Comp.sampleBytes32, Comp.sampleRandom64, Comp.sampleDrKey96,
    Comp.sampleBytes32C, Comp.sampleRandom64C, Comp.sampleDrKey96C,
    Comp.queryPrim, Comp.queryPrimC, Comp.queryChal,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.sigChalQ_dsl,
    chalIfacePrimQueryWeight,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.gdhPrimW,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.gdhWS,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.primW,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.primWS,
    Comp.queries])

set_option linter.unusedSimpArgs false in
private theorem a1sSendCheckLegCH_prim_le (S : Setup) (F : AuthKindFuels) :
    (mapComp tlAuthSigDdh (a1sSendCheckLegCH S F)).queries
      authChalIfacePrimQueryWeight (fun _ => 0) ≤ 3 + 2 * min F.K_on S.N_dh := by
  refine (mapComp_prim_le (a1sSendCheckLegCH S F)).trans ?_
  simp only [a1sSendCheckLegCH]
  leg_prim_simp
  omega

set_option linter.unusedSimpArgs false in
private theorem fgSend2ShadowCH_prim_le_true (S : Setup) (F : AuthKindFuels) :
    (liftGdhComp (fgSend2ShadowCH S F true)).queries
      chalIfacePrimQueryWeight (fun _ => 0) ≤ 40 + 12 * min F.K_on S.N_dh := by
  simp only [fgSend2ShadowCH]; leg_prim_simp; omega

set_option linter.unusedSimpArgs false in
private theorem fgSend2ShadowCH_prim_le_false (S : Setup) (F : AuthKindFuels) :
    (liftGdhComp (fgSend2ShadowCH S F false)).queries
      chalIfacePrimQueryWeight (fun _ => 0) ≤ 40 + 12 * min F.K_on S.N_dh := by
  simp only [fgSend2ShadowCH]; leg_prim_simp; omega

private theorem fgSend2ShadowCH_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (mapComp tlAuthSigDdh (liftGdhComp (fgSend2ShadowCH S F opk))).queries
      authChalIfacePrimQueryWeight (fun _ => 0) ≤ 40 + 12 * min F.K_on S.N_dh := by
  refine (mapComp_prim_le (liftGdhComp (fgSend2ShadowCH S F opk))).trans ?_
  cases opk
  · exact fgSend2ShadowCH_prim_le_false S F
  · exact fgSend2ShadowCH_prim_le_true S F

private theorem fgCoreArm_sendH_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (AtomicLift.embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (AtomicLift.embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ authSendQAtomicTy) :
    (fgCoreArm_sendH S F opk paE simE sigBE auxE xE).queries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 40 + 12 * min F.K_on S.N_dh := by
  unfold fgCoreArm_sendH
  simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
  rw [liftGdh1_prim_eq]
  exact fgSend2ShadowCH_prim_le S F opk

theorem a1gArm_sendH_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1gArm_sendH S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      174 + 30 * min F.K_on S.N_dh := by
  unfold a1gArm_sendH
  rw [a1gWrapCoreArm_prim_eq]
  exact (fgCoreArm_sendH_prim_le S F opk _ _ _ _ _).trans (by omega)

theorem a1sArm_sendH_prim_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (a1sArm_sendH S F opk).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      176 + 32 * min F.K_on S.N_dh := by
  let Γ0 : List (Ty pqAtomicSig) := [authSendQAtomicTy, a1s2ShadowStTy, authQueryAtomicTy]
  let Γ2 : List (Ty pqAtomicSig) :=
    AtomicLift.embedTy .unit :: AtomicLift.embedTy (.sum _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1sRS .unit) :: Γ0
  have h1 := a1sSendCheckLegCH_prim_le S F
  have h2 := fgCoreArm_sendH_prim_le S F opk (Γ := Γ2)
    (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3))
    (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2
  unfold a1sArm_sendH
  simp only [Comp.queries, Nat.zero_max]
  rw [liftCs1_prim_eq, a1sDelegateCoreArm_prim_eq]
  omega

set_option linter.unusedSimpArgs false in
private theorem a1gArm_initPrin_prim_sharp (F : AuthKindFuels) :
    (a1gArm_initPrin F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
  unfold a1gArm_initPrin fgCoreArm_initPrin
  rw [a1gWrapCoreArm_prim_eq]
  simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
  rw [liftGdh1_prim_eq]
  refine (mapComp_prim_le _).trans ?_
  simp only [a1gInitPrin2LegC, a1gInitPrin2C]; leg_prim_simp

set_option linter.unusedSimpArgs false in
private theorem a1gArm_corrupt_prim_sharp (F : AuthKindFuels) :
    (a1gArm_corrupt F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
  unfold a1gArm_corrupt fgCoreArm_corrupt
  rw [a1gWrapCoreArm_prim_eq]
  simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
  rw [liftGdh1_prim_eq]
  refine (mapComp_prim_le _).trans ?_
  simp only [fgCorruptLegC, onBaseF, corruptB]; leg_prim_simp

set_option linter.unusedSimpArgs false in
private theorem a1gArm_genSPKH_prim_sharp (F : AuthKindFuels) :
    (a1gArm_genSPKH F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
  unfold a1gArm_genSPKH fgCoreArm_genSPKH
  rw [a1gWrapCoreArm_prim_eq]
  simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
  rw [liftCs1_prim_eq]
  refine (mapComp_prim_le _).trans ?_
  simp only [a1gGenSpk2LegCH, a1gGenSpk2CH, fgGenSpk2CH]; leg_prim_simp

set_option linter.unusedSimpArgs false in
private theorem a1gArm_genOPK_prim_sharp (F : AuthKindFuels) :
    (a1gArm_genOPK F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
  unfold a1gArm_genOPK fgCoreArm_genOPK
  rw [a1gWrapCoreArm_prim_eq]
  simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
  rw [liftGdh1_prim_eq]
  refine (mapComp_prim_le _).trans ?_
  simp only [fgGenOpkLegC, onBaseF, genOpkB]; leg_prim_simp

private theorem a1gArm_revealDh_prim_sharp (F : AuthKindFuels) :
    (a1gArm_revealDh F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
  unfold a1gArm_revealDh fgCoreArm_revealDh
  rw [a1gWrapCoreArm_prim_eq]
  simp [Comp.queries]

set_option linter.unusedSimpArgs false in
private theorem a1gArm_registerKey_prim_sharp (F : AuthKindFuels) :
    (a1gArm_registerKey F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
  unfold a1gArm_registerKey fgCoreArm_registerKey
  rw [a1gWrapCoreArm_prim_eq]
  simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
  rw [liftGdh1_prim_eq]
  refine (mapComp_prim_le _).trans ?_
  simp only [fgRegisterLegC, fgRegisterC, registerB]; leg_prim_simp

set_option linter.unusedSimpArgs false in
private theorem a1sArm_initPrin_prim_sharp (F : AuthKindFuels) :
    (a1sArm_initPrin F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
  unfold a1sArm_initPrin fgCoreArm_initPrin
  rw [a1sWrapNonSendArm_prim_eq]
  simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
  rw [liftGdh1_prim_eq]
  refine (mapComp_prim_le _).trans ?_
  simp only [a1gInitPrin2LegC, a1gInitPrin2C]; leg_prim_simp

set_option linter.unusedSimpArgs false in
private theorem a1sArm_corrupt_prim_sharp (F : AuthKindFuels) :
    (a1sArm_corrupt F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
  unfold a1sArm_corrupt fgCoreArm_corrupt
  rw [a1sWrapNonSendArm_prim_eq]
  simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
  rw [liftGdh1_prim_eq]
  refine (mapComp_prim_le _).trans ?_
  simp only [fgCorruptLegC, onBaseF, corruptB]; leg_prim_simp

set_option linter.unusedSimpArgs false in
private theorem a1sArm_genSPKH_prim_sharp (F : AuthKindFuels) :
    (a1sArm_genSPKH F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
  unfold a1sArm_genSPKH fgCoreArm_genSPKH
  rw [a1sWrapNonSendArm_prim_eq]
  simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
  rw [liftCs1_prim_eq]
  refine (mapComp_prim_le _).trans ?_
  simp only [a1gGenSpk2LegCH, a1gGenSpk2CH, fgGenSpk2CH]; leg_prim_simp

set_option linter.unusedSimpArgs false in
private theorem a1sArm_genOPK_prim_sharp (F : AuthKindFuels) :
    (a1sArm_genOPK F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
  unfold a1sArm_genOPK fgCoreArm_genOPK
  rw [a1sWrapNonSendArm_prim_eq]
  simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
  rw [liftGdh1_prim_eq]
  refine (mapComp_prim_le _).trans ?_
  simp only [fgGenOpkLegC, onBaseF, genOpkB]; leg_prim_simp

private theorem a1sArm_revealDh_prim_sharp (F : AuthKindFuels) :
    (a1sArm_revealDh F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
  unfold a1sArm_revealDh fgCoreArm_revealDh
  rw [a1sWrapNonSendArm_prim_eq]
  simp [Comp.queries]

set_option linter.unusedSimpArgs false in
private theorem a1sArm_registerKey_prim_sharp (F : AuthKindFuels) :
    (a1sArm_registerKey F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
  unfold a1sArm_registerKey fgCoreArm_registerKey
  rw [a1sWrapNonSendArm_prim_eq]
  simp only [Comp.queries, Nat.zero_add, Nat.add_zero]
  rw [liftGdh1_prim_eq]
  refine (mapComp_prim_le _).trans ?_
  simp only [fgRegisterLegC, fgRegisterC, registerB]; leg_prim_simp

private theorem liftGdh0_sampleRootPair64LegC_prim_eq {Γ : List (Ty pqAtomicSig)} :
    (liftGdh0 (Γ := Γ) sampleRootPair64LegC).queries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := by
  have hq : (liftCs0 (Γ := Γ) (liftGdhComp sampleRootPair64LegC)).queries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight =
      (mapComp tlAuthSigDdh (liftGdhComp sampleRootPair64LegC)).queries
        authChalIfacePrimQueryWeight (fun _ => 0) := by
    rw [liftCs0, samplerZeroQueryWeight_eq]
    exact compRename_queries (I := _root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface)
      authChalIfacePrimQueryWeight (fun _ => 0) wk0 _
  rw [liftGdh0, hq]
  simp only [sampleRootPair64LegC, liftGdhComp, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    Comp.sampleBytes32C, mapComp, tlAuthSigDdh, AtomicLift.mapSampCast, AtomicLift.mapSampH,
    AtomicLift.castLegacySamp, AtomicLift.mapSamp, Comp.queries, Nat.add_zero]
  rfl

private theorem fgCoreArm_roRootQueryH_prim_le (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (AtomicLift.embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) :
    (fgCoreArm_roRootQueryH F simE sigBE auxE inpE).queries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 1 := by
  let RoRootTup0Ty : Ty pqAtomicSig :=
    .prod (AtomicLift.embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy)
      (.prod .nat (.prod fgAuthShadowAuxTy
        (.prod (.prod (PB 32) (PB 32))
          (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)))))
  let PosTy : Ty pqAtomicSig := AtomicLift.embedTy _root_.SignalPqxdh.Security.ReductionDsl.fgPosTy
  let RootValTy : Ty pqAtomicSig := .prod (.prod (PB 32) (PB 32)) .nat
  have hPos := mkSecretPosAtomic_prim_le (Γ := RoRootTup0Ty :: Γ)
    (aop (.pbytesTakeK 32 32) (.snd (.fst (.snd (.snd (.snd .v0))))))
  have hS := avlSearchPair32C_queries (I := pqAuthSigAndDdhIface)
    authChalIfacePrimQueryWeight samplerZeroQueryWeight F.K_cap
    (Γ := PosTy :: RoRootTup0Ty :: Γ) (V := RootValTy)
    (auxFgRootRoAvlE (.fst (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd .v1))))
  have hScan := rootSessScanAtomic_prim_eq F.K_on (Γ := avlSearchResTy RootValTy :: PosTy :: RoRootTup0Ty :: Γ)
    (.pair (.pair (aop (.pbytesTakeK 32 32) (.fst (.fst (.snd (.snd (.snd .v2)))))) .v1)
      (.pair (.caseOpt (.fst .v0) (.nat 0) (.add (.snd .v0) (.nat 1)))
        (auxFgRootSessE (.fst (.snd (.snd .v2))))))
  have hD := liftGdh0_sampleRootPair64LegC_prim_eq
    (Γ := AtomicLift.embedTy (.opt seqRootEntryTy) :: avlSearchResTy RootValTy :: PosTy :: RoRootTup0Ty :: Γ)
  have hI := avlInsertAtPathC_queries (I := pqAuthSigAndDdhIface)
    authChalIfacePrimQueryWeight samplerZeroQueryWeight F.K_cap
    (Γ := .prod (PB 32) (PB 32) :: AtomicLift.embedTy (.opt seqRootEntryTy) ::
      avlSearchResTy RootValTy :: PosTy :: RoRootTup0Ty :: Γ)
    (auxFgRootRoAvlE (.fst (.snd (.snd .v4)))) (.snd .v2) (.snd (.snd (.snd (.snd .v4))))
    (.pair .v0 (auxFgRootCtrE (.fst (.snd (.snd .v4)))))
  simp only [fgCoreArm_roRootQueryH, Comp.queries, hS, hScan, hD, hI] at hPos ⊢
  omega

theorem a1gArm_roRootQueryH_prim_le (F : AuthKindFuels) :
    (a1gArm_roRootQueryH F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 1 := by
  unfold a1gArm_roRootQueryH
  rw [a1gWrapCoreArm_prim_eq]
  exact fgCoreArm_roRootQueryH_prim_le F _ _ _ _

theorem a1sArm_roRootQueryH_prim_le (F : AuthKindFuels) :
    (a1sArm_roRootQueryH F).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 1 := by
  unfold a1sArm_roRootQueryH
  rw [a1sWrapNonSendArm_prim_eq]
  exact fgCoreArm_roRootQueryH_prim_le F _ _ _ _

end ArmPrimBounds

/-! ## 3. Session/non-session handler split & structural `gdhPrimQueryBudget` caps -/

section StructuralPrimCaps

private theorem dispatchAuthQ_prim_le {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ authQueryAtomicTy}
    {a1 a2 : Comp pqAtomicOps pqAuthSigAndDdhIface (.nat :: Γ) out}
    {a3 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod .nat .nat :: Γ) out}
    {a4 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod .nat (.prod .nat .nat) :: Γ) out}
    {a5 a6 : Comp pqAtomicOps pqAuthSigAndDdhIface (authSendQAtomicTy :: Γ) out}
    {a7 a8 : Comp pqAtomicOps pqAuthSigAndDdhIface (authRecvQAtomicTy :: Γ) out}
    {a9 : Comp pqAtomicOps pqAuthSigAndDdhIface (PB 192 :: Γ) out}
    {a10 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod (PB 32) (PB 32) :: Γ) out}
    {a11 : Comp pqAtomicOps pqAuthSigAndDdhIface (.unit :: Γ) out}
    {a12 : Comp pqAtomicOps pqAuthSigAndDdhIface (PB 32 :: Γ) out}
    {Q : ℕ}
    (h1 : a1.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h2 : a2.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h3 : a3.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h4 : a4.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h5 : a5.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h6 : a6.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h7 : a7.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h8 : a8.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h9 : a9.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h10 : a10.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h11 : a11.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q)
    (h12 : a12.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q) :
    (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).queries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ Q :=
  dispatchAuthQ_queries_le qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    authChalIfacePrimQueryWeight samplerZeroQueryWeight
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

private def a1g2KindHandleNS (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqAuthSigAndDdhIface [a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy) :=
  let F := AuthKindFuels.ofBudget S b
  dispatchAuthQ .v1
    (a1gArm_initPrin F)
    (a1gArm_corrupt F)
    (a1gArm_genSPKH F)
    (a1gArm_genOPK F)
    (.ret (.pair aNoneAtomicE .v1))
    (.ret (.pair aNoneAtomicE .v1))
    (.ret (.pair aNoneAtomicE .v1))
    (.ret (.pair aNoneAtomicE .v1))
    (a1gArm_roQuery F)
    (a1gArm_roRootQueryH F)
    (a1gArm_revealDh F)
    (a1gArm_registerKey F)

private def a1s2KindHandleNS (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqAuthSigAndDdhIface [a1s2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1s2ShadowStTy) :=
  let F := AuthKindFuels.ofBudget S b
  dispatchAuthQ .v1
    (a1sArm_initPrin F)
    (a1sArm_corrupt F)
    (a1sArm_genSPKH F)
    (a1sArm_genOPK F)
    (.ret (.pair aNoneAtomicE .v1))
    (.ret (.pair aNoneAtomicE .v1))
    (.ret (.pair aNoneAtomicE .v1))
    (.ret (.pair aNoneAtomicE .v1))
    (a1sArm_roQuery F)
    (a1sArm_roRootQueryH F)
    (a1sArm_revealDh F)
    (a1sArm_registerKey F)

private theorem dispatchAuthQEval_eq_of_not_session {S : Setup} {Γ : List (Ty pqAtomicSig)}
    {out : Ty pqAtomicSig} (ρ : _root_.ReductionDsl.Env Γ) (t : AuthQuery S)
    (ht : isAuthSessionQ t = false)
    (a1 a2 : Comp pqAtomicOps pqAuthSigAndDdhIface (.nat :: Γ) out)
    (a3 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod .nat .nat :: Γ) out)
    (a4 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a5 a6 a5' a6' : Comp pqAtomicOps pqAuthSigAndDdhIface (authSendQAtomicTy :: Γ) out)
    (a7 a8 a7' a8' : Comp pqAtomicOps pqAuthSigAndDdhIface (authRecvQAtomicTy :: Γ) out)
    (a9 : Comp pqAtomicOps pqAuthSigAndDdhIface (PB 192 :: Γ) out)
    (a10 : Comp pqAtomicOps pqAuthSigAndDdhIface (.prod (PB 32) (PB 32) :: Γ) out)
    (a11 : Comp pqAtomicOps pqAuthSigAndDdhIface (.unit :: Γ) out)
    (a12 : Comp pqAtomicOps pqAuthSigAndDdhIface (PB 32 :: Γ) out) :
    dispatchAuthQEval ρ t a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
      dispatchAuthQEval ρ t a1 a2 a3 a4 a5' a6' a7' a8' a9 a10 a11 a12 := by
  dsimp only [dispatchAuthQEval]
  rw [authQenc_eq t]
  cases t <;> simp only [isAuthSessionQ, Bool.true_eq_false] at ht <;> rfl

private theorem a1g2KindHandleH_eval_NS (S : Setup) (b : QueryBudget)
    (s : a1g2ShadowStTy.denote) (t : AuthQuery S) (ht : isAuthSessionQ t = false) :
    (a1g2KindHandleH S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      (a1g2KindHandleNS S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  dsimp only [a1g2KindHandleH, a1g2KindHandleNS]
  rw [dispatchAuthQ_eval_qenc .v1 (.cons s (.cons ((authCodec S).qenc t) .nil)) t rfl,
    dispatchAuthQ_eval_qenc .v1 (.cons s (.cons ((authCodec S).qenc t) .nil)) t rfl]
  exact dispatchAuthQEval_eq_of_not_session _ t ht _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem a1s2KindHandleH_eval_NS (S : Setup) (b : QueryBudget)
    (s : a1s2ShadowStTy.denote) (t : AuthQuery S) (ht : isAuthSessionQ t = false) :
    (a1s2KindHandleH S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)) =
      (a1s2KindHandleNS S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  dsimp only [a1s2KindHandleH, a1s2KindHandleNS]
  rw [dispatchAuthQ_eval_qenc .v1 (.cons s (.cons ((authCodec S).qenc t) .nil)) t rfl,
    dispatchAuthQ_eval_qenc .v1 (.cons s (.cons ((authCodec S).qenc t) .nil)) t rfl]
  exact dispatchAuthQEval_eq_of_not_session _ t ht _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem a1g2KindHandleNS_primQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2KindHandleNS S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 := by
  let F := AuthKindFuels.ofBudget S b
  dsimp only [a1g2KindHandleNS]
  exact dispatchAuthQ_prim_le
    ((a1gArm_initPrin_prim_sharp F).trans (by omega))
    ((a1gArm_corrupt_prim_sharp F).trans (by omega))
    ((a1gArm_genSPKH_prim_sharp F).trans (by omega))
    ((a1gArm_genOPK_prim_sharp F).trans (by omega))
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    ((a1gArm_roQuery_prim_le F).trans (by omega))
    ((a1gArm_roRootQueryH_prim_le F).trans (by omega))
    ((a1gArm_revealDh_prim_sharp F).trans (by omega))
    ((a1gArm_registerKey_prim_sharp F).trans (by omega))

private theorem a1s2KindHandleNS_primQueries_le (S : Setup) (b : QueryBudget) :
    (a1s2KindHandleNS S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 32 := by
  let F := AuthKindFuels.ofBudget S b
  dsimp only [a1s2KindHandleNS]
  exact dispatchAuthQ_prim_le
    ((a1sArm_initPrin_prim_sharp F).trans (by omega))
    ((a1sArm_corrupt_prim_sharp F).trans (by omega))
    ((a1sArm_genSPKH_prim_sharp F).trans (by omega))
    ((a1sArm_genOPK_prim_sharp F).trans (by omega))
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    ((a1sArm_roQuery_prim_le F).trans (by omega))
    ((a1sArm_roRootQueryH_prim_le F).trans (by omega))
    ((a1sArm_revealDh_prim_sharp F).trans (by omega))
    ((a1sArm_registerKey_prim_sharp F).trans (by omega))

theorem a1g2KindHandleH_primQueries_le (S : Setup) (b : QueryBudget) :
    (a1g2KindHandleH S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      174 + 30 * S.N_dh := by
  let F := AuthKindFuels.ofBudget S b
  have hMin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  dsimp only [a1g2KindHandleH]
  exact dispatchAuthQ_prim_le
    ((a1gArm_initPrin_prim_sharp F).trans (by omega))
    ((a1gArm_corrupt_prim_sharp F).trans (by omega))
    ((a1gArm_genSPKH_prim_sharp F).trans (by omega))
    ((a1gArm_genOPK_prim_sharp F).trans (by omega))
    ((a1gArm_sendH_prim_le S F true).trans (by omega))
    ((a1gArm_sendH_prim_le S F false).trans (by omega))
    ((a1gArm_recv_prim_le S F true).trans (by omega))
    ((a1gArm_recv_prim_le S F false).trans (by omega))
    ((a1gArm_roQuery_prim_le F).trans (by omega))
    ((a1gArm_roRootQueryH_prim_le F).trans (by omega))
    ((a1gArm_revealDh_prim_sharp F).trans (by omega))
    ((a1gArm_registerKey_prim_sharp F).trans (by omega))

theorem a1s2KindHandleH_primQueries_le (S : Setup) (b : QueryBudget) :
    (a1s2KindHandleH S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      176 + 32 * S.N_dh := by
  let F := AuthKindFuels.ofBudget S b
  have hMin : min F.K_on S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
  dsimp only [a1s2KindHandleH]
  exact dispatchAuthQ_prim_le
    ((a1sArm_initPrin_prim_sharp F).trans (by omega))
    ((a1sArm_corrupt_prim_sharp F).trans (by omega))
    ((a1sArm_genSPKH_prim_sharp F).trans (by omega))
    ((a1sArm_genOPK_prim_sharp F).trans (by omega))
    ((a1sArm_sendH_prim_le S F true).trans (by omega))
    ((a1sArm_sendH_prim_le S F false).trans (by omega))
    ((a1sArm_recv_prim_le S F true).trans (by omega))
    ((a1sArm_recv_prim_le S F false).trans (by omega))
    ((a1sArm_roQuery_prim_le F).trans (by omega))
    ((a1sArm_roRootQueryH_prim_le F).trans (by omega))
    ((a1sArm_revealDh_prim_sharp F).trans (by omega))
    ((a1sArm_registerKey_prim_sharp F).trans (by omega))

theorem pqAuthSigAndDdhIface_primW_hw :
    ∀ (g : pqAuthSigAndDdhIface.Tag) (x : (pqAuthSigAndDdhIface.dom g).denote),
      isPrimQuery (pqAuthSigAndDdhIface.enc g x) = true → 1 ≤ authChalIfacePrimQueryWeight g := by
  intro g x hx
  rcases g with t | c
  · simp [authChalIfacePrimQueryWeight]
  · simp [isPrimQuery] at hx

theorem pqAuthSigAndDdhIface_fwdU_primBound (n : ℕ) :
    (pqAuthSigAndDdhIface.fwdU n).IsQueryBoundP (fun q => isPrimQuery q = true) 0 := by
  change IsQueryBoundP (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec)
    (.inl (.inl n))) : OracleComp (PrimBaseSpec + sigAndDdhSpec) _)
    (fun qr => isPrimQuery qr = true) 0
  rw [isQueryBoundP_query_iff]; simp [isPrimQuery]

private theorem split_arith_kind (q k X F : ℕ) (hk : k ≤ q) (hX : 2 ≤ X) (hF : F ≤ 16 * X) :
    0 + (q * 32 + k * (16 * X - 32)) + F ≤ 32 * (q - k) + 16 * (k + 1) * X := by
  obtain ⟨r, rfl⟩ : ∃ r, q = k + r := ⟨q - k, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, 16 * X = 32 + d := ⟨16 * X - 32, by omega⟩
  have h1 : 16 * X - 32 = d := by omega
  have h2 : k + r - k = r := by omega
  have h3 : 16 * (k + 1) * X = (k + 1) * (32 + d) := by rw [← hd]; ring
  rw [h1, h2, h3]
  nlinarith

/-- Syntactic `primQueryBudget` total for the hoisted `gdh` program `a1g2KindProgH`. -/
theorem a1g2KindProgH_q_prim (S : Setup) (b : QueryBudget) :
    (a1g2KindProgH S b).totalQueries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b := by
  have hI := a1g2KindInit_prim_eq S b
  have hH : (a1g2KindProgH S b).handle.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      174 + 30 * S.N_dh := a1g2KindHandleH_primQueries_le S b
  have hF := a1g2KindFinish_prim_le S b
  have hMul := Nat.mul_le_mul_left b.q_total hH
  have hE1 : b.q_total * (174 + 30 * S.N_dh) = 174 * b.q_total + 30 * (b.q_total * S.N_dh) := by ring
  have hE2 : 16 * (b.q_total + 1) * (5 * S.N_dh + S.N_sess_tot + 12) =
      80 * (b.q_total * S.N_dh) + 16 * (b.q_total * S.N_sess_tot) + 192 * b.q_total +
        80 * S.N_dh + 16 * S.N_sess_tot + 192 := by ring
  unfold primQueryBudget
  dsimp only [CostedReduction.totalQueries]
  dsimp only [a1g2KindProgH] at hI hF ⊢
  change (a1g2KindProgH S b).init.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight +
      b.q_total * (a1g2KindProgH S b).handle.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight +
      (a1g2KindProgH S b).finish.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ _
  rw [show (a1g2KindProgH S b).init.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 from hI]
  have hF' : (a1g2KindProgH S b).finish.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      4 * S.N_dh + 2 * S.N_sess_tot := hF
  omega

/-- Syntactic `primQueryBudget` total for the hoisted `sig` program `a1s2KindProgH`. -/
theorem a1s2KindProgH_q_prim (S : Setup) (b : QueryBudget) :
    (a1s2KindProgH S b).totalQueries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b := by
  have hI := a1s2KindInit_prim_eq S b
  have hH : (a1s2KindProgH S b).handle.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      176 + 32 * S.N_dh := a1s2KindHandleH_primQueries_le S b
  have hF := a1s2KindFinish_prim_eq
  have hMul := Nat.mul_le_mul_left b.q_total hH
  have hE1 : b.q_total * (176 + 32 * S.N_dh) = 176 * b.q_total + 32 * (b.q_total * S.N_dh) := by ring
  have hE2 : 16 * (b.q_total + 1) * (5 * S.N_dh + S.N_sess_tot + 12) =
      80 * (b.q_total * S.N_dh) + 16 * (b.q_total * S.N_sess_tot) + 192 * b.q_total +
        80 * S.N_dh + 16 * S.N_sess_tot + 192 := by ring
  unfold primQueryBudget
  change (a1s2KindProgH S b).init.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight +
      b.q_total * (a1s2KindProgH S b).handle.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight +
      (a1s2KindProgH S b).finish.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ _
  rw [show (a1s2KindProgH S b).init.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 from hI,
    show (a1s2KindProgH S b).finish.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0 from hF]
  omega

theorem a1g2KindProgH_primBounded_split (S : Setup) (b : QueryBudget) (q m : Nat)
    (A : Unit → OracleComp (unifSpec + authSpec S) Bool)
    (hA : ∀ a, (A a).IsQueryBoundP (isGameQuery (G := authSpec S)) q)
    (hAH : ∀ a, (A a).IsQueryBoundP (onGame (G := authSpec S) (fun t => isAuthSessionQ t = true)) m)
    (uv : Bytes × Bytes) :
    ((a1g2KindProgH S b).eval A uv).IsQueryBoundP (fun q => isPrimQuery q = true)
      (32 * (q - min q m) + 16 * (min q m + 1) * (5 * S.N_dh + S.N_sess_tot + 12)) := by
  refine (CostedReduction.queryBound_eval₂ (a1g2KindProgH S b)
    (fun q => isPrimQuery q = true) authChalIfacePrimQueryWeight samplerZeroQueryWeight
    pqAuthSigAndDdhIface_primW_hw pqAuthSigAndDdhIface_fwdU_primBound
    (fun t => isAuthSessionQ t = true) (kL := 32)
    (kH := 16 * (5 * S.N_dh + S.N_sess_tot + 12)) (by omega)
    (fun t s _ => (Comp.queryBound_eval _ _ _ pqAuthSigAndDdhIface_primW_hw
      pqAuthSigAndDdhIface_fwdU_primBound _ _).mono
        ((a1g2KindHandleH_primQueries_le S b).trans (by omega)))
    (fun t s ht => by
      change ((a1g2KindHandleH S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil))).IsQueryBoundP
        (fun q => isPrimQuery q = true) 32
      rw [a1g2KindHandleH_eval_NS S b s t (by simpa using ht)]
      exact (Comp.queryBound_eval _ _ _ pqAuthSigAndDdhIface_primW_hw
        pqAuthSigAndDdhIface_fwdU_primBound _ _).mono (a1g2KindHandleNS_primQueries_le S b))
    A q m hA hAH uv).mono ?_
  dsimp only [a1g2KindProgH]
  rw [a1g2KindInit_prim_eq]
  have hFin := a1g2KindFinish_prim_le S b
  exact split_arith_kind q (min q m) _ _ (min_le_left _ _) (by omega) (by omega)

theorem a1s2KindProgH_primBounded_split (S : Setup) (b : QueryBudget) (q m : Nat)
    (A : Unit → OracleComp (unifSpec + authSpec S) Bool)
    (hA : ∀ a, (A a).IsQueryBoundP (isGameQuery (G := authSpec S)) q)
    (hAH : ∀ a, (A a).IsQueryBoundP (onGame (G := authSpec S) (fun t => isAuthSessionQ t = true)) m)
    (pk : Bytes) :
    ((a1s2KindProgH S b).eval A pk).IsQueryBoundP (fun q => isPrimQuery q = true)
      (32 * (q - min q m) + 16 * (min q m + 1) * (5 * S.N_dh + S.N_sess_tot + 12)) := by
  refine (CostedReduction.queryBound_eval₂ (a1s2KindProgH S b)
    (fun q => isPrimQuery q = true) authChalIfacePrimQueryWeight samplerZeroQueryWeight
    pqAuthSigAndDdhIface_primW_hw pqAuthSigAndDdhIface_fwdU_primBound
    (fun t => isAuthSessionQ t = true) (kL := 32)
    (kH := 16 * (5 * S.N_dh + S.N_sess_tot + 12)) (by omega)
    (fun t s _ => (Comp.queryBound_eval _ _ _ pqAuthSigAndDdhIface_primW_hw
      pqAuthSigAndDdhIface_fwdU_primBound _ _).mono
        ((a1s2KindHandleH_primQueries_le S b).trans (by omega)))
    (fun t s ht => by
      change ((a1s2KindHandleH S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil))).IsQueryBoundP
        (fun q => isPrimQuery q = true) 32
      rw [a1s2KindHandleH_eval_NS S b s t (by simpa using ht)]
      exact (Comp.queryBound_eval _ _ _ pqAuthSigAndDdhIface_primW_hw
        pqAuthSigAndDdhIface_fwdU_primBound _ _).mono (a1s2KindHandleNS_primQueries_le S b))
    A q m hA hAH pk).mono ?_
  dsimp only [a1s2KindProgH]
  rw [a1s2KindInit_prim_eq, a1s2KindFinish_prim_eq]
  exact split_arith_kind q (min q m) _ 0 (min_le_left _ _) (by omega) (Nat.zero_le _)

/-- **Structural primitive cap** of the hoisted `gdh` program `a1g2KindProgH` at
`gdhPrimQueryBudget S b`. -/
theorem a1g2KindProgH_primBounded_gdhPrimQueryBudget (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    ((a1g2KindProgH S b).eval (fun _ => A.1.run) (U, V)).IsQueryBoundP
      (fun q => isPrimQuery q = true) (gdhPrimQueryBudget S b) :=
  (a1g2KindProgH_primBounded_split S b b.q_total (min b.q_on S.N_sess_tot)
    (fun _ => A.1.run) (authAdv_gameBound S b A) (fun _ => authAdv_sessionBound_on S b A) (U, V)).mono
    (le_of_eq (split_prim_eq_gdhPrimQueryBudget S b))

/-- Pair-input variant of `a1g2KindProgH_primBounded_gdhPrimQueryBudget`. -/
theorem a1g2KindProgH_primBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (uv : Bytes × Bytes) :
    ((a1g2KindProgH S b).eval (fun _ => A.1.run) uv).IsQueryBoundP
      (fun q => isPrimQuery q = true) (gdhPrimQueryBudget S b) :=
  a1g2KindProgH_primBounded_gdhPrimQueryBudget S b A uv.1 uv.2

/-- **Structural primitive cap** of the hoisted `sig` program `a1s2KindProgH` at
`gdhPrimQueryBudget S b`. -/
theorem a1s2KindProgH_primBounded_gdhPrimQueryBudget (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (pk : Bytes) :
    ((a1s2KindProgH S b).eval (fun _ => A.1.run) pk).IsQueryBoundP
      (fun q => isPrimQuery q = true) (gdhPrimQueryBudget S b) :=
  (a1s2KindProgH_primBounded_split S b b.q_total (min b.q_on S.N_sess_tot)
    (fun _ => A.1.run) (authAdv_gameBound S b A) (fun _ => authAdv_sessionBound_on S b A) pk).mono
    (le_of_eq (split_prim_eq_gdhPrimQueryBudget S b))

/-- Alias matching `*_primBounded` naming in `Auth1KeyKindPrfCpaPrimBoundsH`. -/
theorem a1s2KindProgH_primBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (pk : Bytes) :
    ((a1s2KindProgH S b).eval (fun _ => A.1.run) pk).IsQueryBoundP
      (fun q => isPrimQuery q = true) (gdhPrimQueryBudget S b) :=
  a1s2KindProgH_primBounded_gdhPrimQueryBudget S b A pk

end StructuralPrimCaps

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
