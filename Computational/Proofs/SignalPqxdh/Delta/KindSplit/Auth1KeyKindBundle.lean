/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.Auth1KeyHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindProgs -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigBounds
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindGdhBounds
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrBounds
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindCpaBounds
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfBounds
import Computational.Proofs.SignalPqxdh.PqxdhIoFacts
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSiggdhEq -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrEq -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindCpaEq -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfEq -- proof-setup: allow-public-import

/-!
# One-Key PQXDH δ `Auth` Kind-Split Reduction Bundle

Packages the per-query-kind costed reduction family `pqxdhAuth1KeyKindCostedSims` with its
syntactic resource bounds (`Auth1KeyCostedReductionBounds`), semantic query bounds
(`Auth1KeyReductionQueryBounds`), and advantage transfer lemmas into `auth1KeyKindDslFamily`.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle

public section

set_option autoImplicit false

open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Security (Auth1KeyCostedReductionBounds Auth1KeyReductionQueryBounds)
open _root_.Computational.Proofs.ReductionDsl.AtomicSizeHonest
  (pqAtomicOps_sizeHonest pqAtomicSamplers_sizeHonest)
open _root_.Proofs.SignalPqxdh.Security.PqxdhDelta (Auth1KeyDslFamily)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindProgs
  (pqxdhAuth1KeyKindCostedSims)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigBounds
  (auth1KeyKindSig_totalCost_le_stepCostBudget auth1KeyKindSig_q_sig
   auth1KeyKindSig_q_ddh auth1KeyKindSig_q_prim auth1KeyKindSig_blocks
   auth1KeyKindSig_costByKind)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindGdhBounds
  (auth1KeyKindGdhSend_totalCost_le_stepCostBudget auth1KeyKindGdhSend_q_sig
   auth1KeyKindGdhSend_q_ddh auth1KeyKindGdhSend_q_prim auth1KeyKindGdhSend_blocks
   auth1KeyKindGdhSend_costByKind
   auth1KeyKindGdhRecv_totalCost_le_stepCostBudget auth1KeyKindGdhRecv_q_sig
   auth1KeyKindGdhRecv_q_ddh auth1KeyKindGdhRecv_q_prim auth1KeyKindGdhRecv_blocks
   auth1KeyKindGdhRecv_costByKind)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrBounds
  (shcrAuth1KeyKindProg_totalCost_le_stepCostBudget shcrAuth1KeyKindProg_q_prim
   shcrAuth1KeyKindProg_blocks shcrAuth1KeyKindProg_costByKind
   pqxdhAuth1KeyKind_shcr_bounded)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindCpaBounds
  (auth1KeyKindCpa_totalCost_le_stepCostBudget auth1KeyKindCpa_q_prim
   auth1KeyKindCpa_blocks auth1KeyKindCpa_costByKind
   pqxdhAuth1KeyKind_cpa_bounded)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfBounds
  (auth1KeyKindCkSend_totalCost_le_stepCostBudget auth1KeyKindCkSend_q_prim
   auth1KeyKindCkSend_blocks auth1KeyKindCkSend_costByKind
   auth1KeyKindCkRecv_totalCost_le_stepCostBudget auth1KeyKindCkRecv_q_prim
   auth1KeyKindCkRecv_blocks auth1KeyKindCkRecv_costByKind
   auth1KeyKindMkSend_totalCost_le_stepCostBudget auth1KeyKindMkSend_q_prim
   auth1KeyKindMkSend_blocks auth1KeyKindMkSend_costByKind
   auth1KeyKindMkRecv_totalCost_le_stepCostBudget auth1KeyKindMkRecv_q_prim
   auth1KeyKindMkRecv_blocks auth1KeyKindMkRecv_costByKind
   auth1KeyKindInt_totalCost_le_stepCostBudget auth1KeyKindInt_q_prim
   auth1KeyKindInt_blocks auth1KeyKindInt_costByKind)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSiggdhEq
  (pqxdhAuth1KeyKind_sig_bounded pqxdhAuth1KeyKind_sig_le
   pqxdhAuth1KeyKind_gdhSend_bounded pqxdhAuth1KeyKind_gdhSend_le
   pqxdhAuth1KeyKind_gdhRecv_bounded pqxdhAuth1KeyKind_gdhRecv_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrEq
  (pqxdhAuth1KeyKind_shcr_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindCpaEq
  (pqxdhAuth1KeyKind_cpa_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfEq
  (pqxdhAuth1KeyKind_ckSend_bounded pqxdhAuth1KeyKind_ckSend_le
   pqxdhAuth1KeyKind_ckRecv_bounded pqxdhAuth1KeyKind_ckRecv_le
   pqxdhAuth1KeyKind_mkSend_bounded pqxdhAuth1KeyKind_mkSend_le
   pqxdhAuth1KeyKind_mkRecv_bounded pqxdhAuth1KeyKind_mkRecv_le
   pqxdhAuth1KeyKind_int_bounded pqxdhAuth1KeyKind_int_le)

/-- Syntactic cost, query, block-size, and per-kind cost bounds for `pqxdhAuth1KeyKindCostedSims S`. -/
theorem pqxdhAuth1KeyKindCostedSims_costedBounds (S : Setup) :
    Auth1KeyCostedReductionBounds S (pqxdhAuth1KeyKindCostedSims S) where
  ops_sizeHonest      := pqAtomicOps_sizeHonest
  samp_sizeHonest     := pqAtomicSamplers_sizeHonest
  sig_ioCapSound      := Computational.Proofs.SignalPqxdh.PqxdhIoFacts.pqAtomicSig_ioCapSound
  ops_noTbl           := Computational.Proofs.SignalPqxdh.PqxdhIoFacts.pqAtomicOps_noTbl
  sig_cost            := auth1KeyKindSig_totalCost_le_stepCostBudget S
  shcr_cost           := shcrAuth1KeyKindProg_totalCost_le_stepCostBudget S
  gdhSend_cost        := auth1KeyKindGdhSend_totalCost_le_stepCostBudget S
  gdhRecv_cost        := auth1KeyKindGdhRecv_totalCost_le_stepCostBudget S
  ckSend_cost         := auth1KeyKindCkSend_totalCost_le_stepCostBudget S
  ckRecv_cost         := auth1KeyKindCkRecv_totalCost_le_stepCostBudget S
  mkSend_cost         := auth1KeyKindMkSend_totalCost_le_stepCostBudget S
  mkRecv_cost         := auth1KeyKindMkRecv_totalCost_le_stepCostBudget S
  cpa_cost            := auth1KeyKindCpa_totalCost_le_stepCostBudget S
  int_cost            := auth1KeyKindInt_totalCost_le_stepCostBudget S
  sig_q_sig           := auth1KeyKindSig_q_sig S
  sig_q_ddh           := auth1KeyKindSig_q_ddh S
  sig_q_prim          := auth1KeyKindSig_q_prim S
  shcr_q_prim         := shcrAuth1KeyKindProg_q_prim S
  gdhSend_q_sig       := auth1KeyKindGdhSend_q_sig S
  gdhSend_q_ddh       := auth1KeyKindGdhSend_q_ddh S
  gdhSend_q_prim      := auth1KeyKindGdhSend_q_prim S
  gdhRecv_q_sig       := auth1KeyKindGdhRecv_q_sig S
  gdhRecv_q_ddh       := auth1KeyKindGdhRecv_q_ddh S
  gdhRecv_q_prim      := auth1KeyKindGdhRecv_q_prim S
  ckSend_q_prim       := auth1KeyKindCkSend_q_prim S
  ckRecv_q_prim       := auth1KeyKindCkRecv_q_prim S
  mkSend_q_prim       := auth1KeyKindMkSend_q_prim S
  mkRecv_q_prim       := auth1KeyKindMkRecv_q_prim S
  cpa_q_prim          := auth1KeyKindCpa_q_prim S
  int_q_prim          := auth1KeyKindInt_q_prim S
  sig_blocks          := auth1KeyKindSig_blocks S
  shcr_blocks         := shcrAuth1KeyKindProg_blocks S
  gdhSend_blocks      := auth1KeyKindGdhSend_blocks S
  gdhRecv_blocks      := auth1KeyKindGdhRecv_blocks S
  ckSend_blocks       := auth1KeyKindCkSend_blocks S
  ckRecv_blocks       := auth1KeyKindCkRecv_blocks S
  mkSend_blocks       := auth1KeyKindMkSend_blocks S
  mkRecv_blocks       := auth1KeyKindMkRecv_blocks S
  cpa_blocks          := auth1KeyKindCpa_blocks S
  int_blocks          := auth1KeyKindInt_blocks S
  sig_costByKind      := auth1KeyKindSig_costByKind S
  shcr_costByKind     := shcrAuth1KeyKindProg_costByKind S
  gdhSend_costByKind  := auth1KeyKindGdhSend_costByKind S
  gdhRecv_costByKind  := auth1KeyKindGdhRecv_costByKind S
  ckSend_costByKind   := auth1KeyKindCkSend_costByKind S
  ckRecv_costByKind   := auth1KeyKindCkRecv_costByKind S
  mkSend_costByKind   := auth1KeyKindMkSend_costByKind S
  mkRecv_costByKind   := auth1KeyKindMkRecv_costByKind S
  cpa_costByKind      := auth1KeyKindCpa_costByKind S
  int_costByKind      := auth1KeyKindInt_costByKind S

/-- Semantic query bounds for `(pqxdhAuth1KeyKindCostedSims S).eval`. -/
theorem pqxdhAuth1KeyKindCostedSims_simBounds (S : Setup) :
    Auth1KeyReductionQueryBounds S (pqxdhAuth1KeyKindCostedSims S).eval where
  sig_bounded     := pqxdhAuth1KeyKind_sig_bounded S
  shcr_bounded    := pqxdhAuth1KeyKind_shcr_bounded S
  gdhSend_bounded := pqxdhAuth1KeyKind_gdhSend_bounded S
  gdhRecv_bounded := pqxdhAuth1KeyKind_gdhRecv_bounded S
  ckSend_bounded  := pqxdhAuth1KeyKind_ckSend_bounded S
  ckRecv_bounded  := pqxdhAuth1KeyKind_ckRecv_bounded S
  mkSend_bounded  := pqxdhAuth1KeyKind_mkSend_bounded S
  mkRecv_bounded  := pqxdhAuth1KeyKind_mkRecv_bounded S
  cpa_bounded     := pqxdhAuth1KeyKind_cpa_bounded S
  int_bounded     := pqxdhAuth1KeyKind_int_bounded S

/-- One-key `Auth` `ReductionDsl` family backed by `pqxdhAuth1KeyKindCostedSims S`. -/
@[expose] def auth1KeyKindDslFamily (S : Setup) : Auth1KeyDslFamily S where
  R              := pqxdhAuth1KeyKindCostedSims S
  bounds         := pqxdhAuth1KeyKindCostedSims_costedBounds S
  queryBounds    := pqxdhAuth1KeyKindCostedSims_simBounds S
  sig_le P b A     := pqxdhAuth1KeyKind_sig_le P S b A
  gdhSend_le P b A := pqxdhAuth1KeyKind_gdhSend_le P S b A
  gdhRecv_le P b A := pqxdhAuth1KeyKind_gdhRecv_le P S b A
  shcr_le P b A    := pqxdhAuth1KeyKind_shcr_le P S b A
  ckSend_le P b A  := pqxdhAuth1KeyKind_ckSend_le P S b A
  ckRecv_le P b A  := pqxdhAuth1KeyKind_ckRecv_le P S b A
  mkSend_le P b A  := pqxdhAuth1KeyKind_mkSend_le P S b A
  mkRecv_le P b A  := pqxdhAuth1KeyKind_mkRecv_le P S b A
  cpa_le P b A     := pqxdhAuth1KeyKind_cpa_le P S b A
  int_le P b A     := pqxdhAuth1KeyKind_int_le P S b A

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle
