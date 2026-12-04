/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQueryE2E  -- proof-setup: allow-public-import (TEmbed, e2eTbl in API)
public import Computational.Proofs.ReductionDsl.OpQuerySessBij  -- proof-setup: allow-public-import (AnsOK, TblOK in API)
public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM  -- proof-setup: allow-public-import (MPrimG, ModelPrimArgs)

/-!
# `AnsOK` for the composition primitive simulator (`OpQueryModelSim`)

Untrusted. The composition transducers (`redsHalted`: `kindRed`, `prefixRed k`, the CLI adapter)
target `unifSpec + W`; their op-as-query lifts target `unifSpec + (MPrimG ℓ Pt + W)`, and the trusted
`ModelPrimArgs.sim MP W` answers the lifted target back into `unifSpec + W`. This file:

* fixes the three single-query embeddings `modelE` (= `TEmbed.mid`), `modelPP` (handshake
  primitives) and `modelPE` (session primitives);
* proves `PrimDetP` (handshake) and `PrimDet` (session, at `MP.sp`) for `MP.sim W`;
* gives `modelTbl` (`e2eTbl` through `modelPE` / `modelPP`) and `sim_ansOK`: `AnsOK` for
  `MP.sim W` at **every** interface `I` over `unifSpec + W` with ops `atomicE2EOps` at `MP`
  and no sampler table (the composition samplers are coin-only).
-/

public section

set_option autoImplicit false

open Computational.Proofs.ReductionDsl.OpQuery (AnsOK OpQTbl TEmbed)
open Computational.Proofs.ReductionDsl.OpQueryE2E
  (PrimDetP e2eTbl e2eTbl_ok primImpl_eq_pure_primAns)
open Computational.Proofs.ReductionDsl.OpQuerySess (PrimDet TblOK adapterTbl adapterTbl_ok noStbl)
open ReductionDsl (Iface Ops atomicAdapterOps atomicE2EOps atomicSig)
open SessionPrim (isSessPrimSample sessPrimImpl sessPrimSpec)

namespace Computational.Proofs.ReductionDsl.OpQueryModelSim

open OracleSpec OracleComp
open SignalPqxdh (PrimQuery primSpec)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs SessPrimArgs)

variable (ℓ : ℕ) (Pt : Type) {ιW : Type} (W : OracleSpec ιW)

/-- `unifSpec + W` inside the lifted target (coins and `W` routed unchanged). -/
abbrev modelE : TEmbed (unifSpec + W) (unifSpec + (MPrimG ℓ Pt + W)) :=
  Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid (MPrimG ℓ Pt) W

/-- Handshake primitives `primSpec` inside the lifted target. -/
@[expose] def modelPP : TEmbed primSpec (unifSpec + (MPrimG ℓ Pt + W)) where
  emb := fun q => .inr (.inl (.inl q))
  cast := fun _ a => a

/-- Session primitives `sessPrimSpec ℓ Pt` inside the lifted target. -/
@[expose] def modelPE : TEmbed (sessPrimSpec ℓ Pt) (unifSpec + (MPrimG ℓ Pt + W)) where
  emb := fun q => .inr (.inl (.inr q))
  cast := fun _ a => a

/-- The op-as-query table of `atomicE2EOps` at the composition primitives `MP`. -/
@[expose] def modelTbl (MP : ModelPrimArgs ℓ Pt) :
    OpQTbl (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (unifSpec + (MPrimG ℓ Pt + W)) :=
  e2eTbl ℓ Pt (modelPE ℓ Pt W) (modelPP ℓ Pt W) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {ℓ Pt}

/-- `MP.sim` answers every handshake-primitive query deterministically by `primAns MP.P`. -/
theorem sim_primDetP (MP : ModelPrimArgs ℓ Pt) :
    PrimDetP (modelPP ℓ Pt W) MP.P (MP.sim W) := by
  intro q
  simp only [modelPP, CryptoVerification.E2E.RAM.ModelPrimArgs.sim, primImpl_eq_pure_primAns,
    liftM_pure, id_map']

set_option linter.unusedSimpArgs false in
/-- `MP.sim` answers every non-sampling session-primitive query by `SessOp.eval` at `MP.sp`. -/
theorem sim_primDet (MP : ModelPrimArgs ℓ Pt) :
    PrimDet ℓ Pt (modelPE ℓ Pt W) MP.sp.C MP.sp.K MP.sp.Dh MP.sp.encPt MP.sp.encT MP.sp.decT
      MP.sp.lam (MP.sim W) := by
  rintro ⟨o, x⟩ hq
  cases o
  all_goals first
    | (simp only [modelPE, CryptoVerification.E2E.RAM.ModelPrimArgs.sim,
          CryptoVerification.E2E.RAM.SessPrimArgs.impl, sessPrimImpl, liftM_pure, id_map']; done)
    | (simp only [modelPE, CryptoVerification.E2E.RAM.ModelPrimArgs.sim,
          CryptoVerification.E2E.RAM.SessPrimArgs.impl, sessPrimImpl, liftM_pure, id_map']; rfl)
    | (simp [isSessPrimSample] at hq)

/-- `MP.sim` forwards the embedded coins and `W` queries. -/
theorem sim_emb (MP : ModelPrimArgs ℓ Pt) (i : ℕ ⊕ ιW) :
    (modelE ℓ Pt W).cast i <$> MP.sim W ((modelE ℓ Pt W).emb i) =
      (liftM ((unifSpec + W).query i) : OracleComp (unifSpec + W) _) := by
  rcases i with u | t
  · simp only [modelE, Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid,
      CryptoVerification.E2E.RAM.ModelPrimArgs.sim, id_map]; rfl
  · simp only [modelE, Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid,
      CryptoVerification.E2E.RAM.ModelPrimArgs.sim, id_map]; rfl

/-- `modelTbl` is correct under `MP.sim W`. -/
theorem modelTbl_ok (MP : ModelPrimArgs ℓ Pt) :
    TblOK (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (modelTbl ℓ Pt W MP)
      (MP.sim W) :=
  e2eTbl_ok (sim_primDet W MP) (sim_primDetP W MP)

/-- **`AnsOK` for the composition simulator from table correctness**: any ops `O` and any table
correct under `MP.sim W`, at every interface over `unifSpec + W` with no sampler table. -/
theorem sim_ansOK_of_tblOK (MP : ModelPrimArgs ℓ Pt) {O : Ops (atomicSig ℓ Pt)}
    {tbl : OpQTbl O (unifSpec + (MPrimG ℓ Pt + W))} (htbl : TblOK O tbl (MP.sim W))
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    AnsOK I (modelE ℓ Pt W) tbl (noStbl I) (MP.sim W) where
  emb := sim_emb W MP
  op := htbl.ansOp
  samp := fun _ h _ => by simp [noStbl] at h

/-- **`AnsOK` for the composition simulator** at every interface over `unifSpec + W` with ops
`atomicE2EOps` at `MP` (the `redsHalted` ops) and no sampler table. -/
theorem sim_ansOK (MP : ModelPrimArgs ℓ Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    AnsOK (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) I (modelE ℓ Pt W)
      (modelTbl ℓ Pt W MP) (noStbl I) (MP.sim W) :=
  sim_ansOK_of_tblOK W MP (modelTbl_ok W MP) I

/-- The op-as-query table of the CLI adapter ops `atomicAdapterOps` at `MP`. -/
abbrev modelAdapterTbl (MP : ModelPrimArgs ℓ Pt) :
    OpQTbl (atomicAdapterOps ℓ MP.sp.decT MP.sp.encT) (unifSpec + (MPrimG ℓ Pt + W)) :=
  adapterTbl ℓ Pt (modelPE ℓ Pt W) MP.sp.decT MP.sp.encT

/-- **`AnsOK` for the CLI adapter** (ops `atomicAdapterOps`, table `adapterTbl`). -/
theorem sim_ansOK_adapter (MP : ModelPrimArgs ℓ Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    AnsOK (O := atomicAdapterOps ℓ MP.sp.decT MP.sp.encT) I (modelE ℓ Pt W)
      (modelAdapterTbl W MP) (noStbl I) (MP.sim W) :=
  sim_ansOK_of_tblOK W MP (adapterTbl_ok (sim_primDet W MP)) I

end Computational.Proofs.ReductionDsl.OpQueryModelSim
