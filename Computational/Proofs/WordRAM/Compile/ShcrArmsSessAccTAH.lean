/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.AuthArmPrelude  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.ShcrArmsSessAH
import Computational.Proofs.WordRAM.Compile.NatRangeCutSplit

/-!
# `NatRange` SOK session leg of the hoisted two-stage Auth handlers: `acceptOpk` (`ShcrArmsSessAccTAH`)

Untrusted. `acceptOpkSOKA` (`shcrAcceptKB … true`) at default elaboration and kernel recursion
limits, reusing the wire-arithmetic leaf closers of `ShcrArmsSessAH`.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.ShcrArmsSessAccTAH

open Computational.Proofs.WordRAM.Compile.AuthArmPrelude (AuthArmHyp leaf_of_aokA)
open Computational.Proofs.WordRAM.Compile.NatRange (Shp)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (fitB genIfHooks)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pqOpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif)
open Computational.Proofs.WordRAM.Compile.NatRangeDispatch (AOK)
open Computational.Proofs.WordRAM.Compile.NatRangeAuthPrimTl (tlAuthPrim_mapQuery)
open Computational.Proofs.WordRAM.Compile.NatRangeAuthTl (compRename_query_eq)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK)
open _root_.ReductionDsl (Comp pqAtomicSig)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAtomicOps pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqPrimIface)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (shcrStTy recvQTy SCS)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (shcrAcceptKB)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp tlAuthPrim mapAuthPrimQuery)

macro "shcr_acc_wleaf" h:ident cap:ident Bm:ident Nm:ident : tactic => `(tactic| first
  | ((fail_if_success sok_in_defer); shcr_sess_wleaf $h $cap $Bm $Nm)
  | (auth_isRet; shcr_sess_wleaf $h $cap $Bm $Nm)
  | (try ck_optNorm
     try ck_varNorm
     apply leaf_of_aokA (hH := by assumption) (hS := by assumption) (hA := by assumption)
     unfold AOK
     dsimp only [_root_.ReductionDsl.Comp.queryPrim,
       Computational.Proofs.SignalPqxdh.AtomicLift.mapComp]
     repeat erw [tlAuthPrim_mapQuery]
     dsimp only [mapAuthPrimQuery]
     try (ck_headIn compRename_query_eq; repeat erw [compRename_query_eq])
     try auth_go
     try auth_getEval
     try auth_projNormAll
     try dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
       Computational.Proofs.SignalPqxdh.AtomicLift.liftRen,
       Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk1,
       Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk2]
     try auth_go
     auth_andSplitS
     all_goals (try auth_getEval)
     all_goals (try dsimp only [fitB])
     all_goals (try auth_projNormAll)
     shcr_sess_ucloseD $h $cap $Bm $Nm)
  | shcr_sess_wleaf $h $cap $Bm $Nm)

set_option sok_walk.wideCut true in
sok_split_sel acceptOpkSOKA (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) (S : Setup) (b : QueryBudget)
    (Bp Np Bk Nk δ Bm Nm Kio : Nat)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)
    (h : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (E : Nat) (hE : 16384 ≤ E) (hEδ : 65536 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound enc)
    (hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound enc)
    (hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound enc A) :
    SOK w enc A
      (.cons (Shp.unif cap Bk Nk (embedTy (.prod shcrStTy recvQTy))) .nil)
      (mapComp tlAuthPrim
        ((_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
         shcrAcceptKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro true s x) :
          Comp pqxdhOps pqPrimIface [.prod shcrStTy recvQTy] SCS) :
        Comp pqAtomicOps pqAuthPrimIface [embedTy (.prod shcrStTy recvQTy)] _)
      (Shp.unif cap (Bk + δ) (Nk + δ) (embedTy SCS))
  sok_pre (have h' := h; cases h'; try ck_clearLitLB δ; have _hfh : _root_.SignalPqxdh.firstMsgHdrLen = 106 := rfl; have _hbfh : _root_.ReductionDsl.bits _root_.SignalPqxdh.firstMsgHdrLen = 7 := by show _root_.ReductionDsl.bits 106 = 7; decide; try natr_unfold_local [])
  sok_with (pqOpHooks cap) hH cap Bk Nk E
    using shcr_acc_wleaf h cap Bm Nm ; auth_sexprB h cap Bm Nm E ; auth_ucloseB h cap Bm Nm E sok_depth 1000 let_split sok_defer part65

end Computational.Proofs.WordRAM.Compile.ShcrArmsSessAccTAH
