/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK`, `KCOK` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`spqrRecvComp` in exported signatures)
public import Computational.Proofs.E2E.Dsl.SpqrSimRecv
-- proof-setup: allow-public-import (`liftE2ECoinComp`, `liftE2EExpr`, `emptyTargetE2EIface` in exported signatures)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
-- proof-setup: allow-public-import (`compKindBij` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1
-- proof-setup: allow-public-import (`modelRawTbl` in exported signatures)
public import Computational.Proofs.ReductionDsl.OpQueryE2EBij

/-! # `KCOK` certificate for `spqrRecvComp` (`HaltedKindSpqrRecvKCOK`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Comp Ty atomicE2EOps e2eKeyIndTargetIface AtomicSpqrKemOp)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface compKindBij hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KCOK)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftCtx)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (stepAIface)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (emptyTargetE2EIface liftE2ECoinComp
  liftE2EExpr)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrRecvComp)

abbrev drIe (ℓ : ℕ) := stepAIface ℓ (emptyTargetE2EIface ℓ)

abbrev drOO (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

abbrev liftDrC (S : Setup) (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (c : Comp (drOO ℓ MP) (drIe ℓ) Γ t) :
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (liftCtx (Pt := Pt) Γ) (liftTy (Pt := Pt) t) :=
  liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl c

abbrev bLen (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (x : (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32).denote) : ℕ :=
  (aEnc ℓ Pt (.bytes 32) x).length

abbrev spqrAOp (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) (op : AtomicSpqrKemOp) :
    (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
  .inr (.inr (.inr (.inl op)))

theorem spqrAOp_tabled (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt)
    (op : AtomicSpqrKemOp) :
    (modelRawTbl ℓ Pt (keyIndSpec S) MP (spqrAOp ℓ MP op)).isSome = true := rfl

abbrev spqrKTag (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hWin : RAMWordWindow w) (op : AtomicSpqrKemOp) :
    (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag :=
  .inl (.inl ⟨spqrAOp ℓ MP op, spqrAOp_tabled S ℓ Pt MP op⟩)

section Certs

variable (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt]
  (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
  (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

@[expose] def SpqrQryOK (op : AtomicSpqrKemOp) (N Bq : ℕ) : Prop :=
  ∀ x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (spqrKTag S ℓ Pt MP w hWin op)).denote,
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin op) x)).length ≤ N →
    qc.XQ (spqrKTag S ℓ Pt MP w hWin op) x + 6 ≤ Bq ∧ Q_dom (spqrKTag S ℓ Pt MP w hWin op) x

@[expose] def SpqrRecvQry (BqNeg BqFromVn BqAdd BqNk BqNkF : ℕ) (BqBraid : ℕ → ℕ) : Prop :=
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrNegotiateInit 6100000 BqNeg ∧
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainFromVn 6100000 BqFromVn ∧
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainAddEpoch 6100000 BqAdd ∧
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 1024 BqNk ∧
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNkF ∧
  ∀ W : ℕ, SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidRecv (W + 2 ^ 21) (BqBraid W)

@[expose] def spqrRecvSlope : ℕ := 16
@[expose] def spqrRecvJoinK : ℕ := 10200000000
@[expose] def spqrRecvGlueK : ℕ := 2 ^ 30
@[expose] def spqrRecvResA : ℕ := 10000000000
@[expose] def spqrRecvAddA : ℕ := 10000000000
@[expose] def spqrRecvCrkA : ℕ := 10000000000
@[expose] def spqrRecvPrepA : ℕ := 2 ^ 16

@[expose] def spqrRecvConstK : ℕ :=
  spqrRecvJoinK + spqrRecvGlueK + 2 * spqrRecvResA + spqrRecvAddA + spqrRecvCrkA + spqrRecvPrepA

@[expose] def spqrRecvBudget (BqNeg BqFromVn BqAdd BqNk BqNkF : ℕ) (BqBraid : ℕ → ℕ) (W : ℕ) :
    ℕ :=
  BqNeg + BqBraid W + 2 * BqFromVn + BqAdd + 25100 * BqNk + BqNkF + spqrRecvSlope * W +
    spqrRecvConstK

@[expose] def SpqrRecvKCOKStmt : Prop :=
  ∀ [Inhabited Pt] [Zero Pt], ℓ < 10 ^ 6 → cap ≤ 2 ^ 30 →
  (∀ p : Pt, (BitCodec.encode p).length ≤ 768) →
  ∀ (BqNeg BqFromVn BqAdd BqNk BqNkF : ℕ) (BqBraid : ℕ → ℕ),
    SpqrRecvQry S ℓ w Pt MP hWin qc Q_dom BqNeg BqFromVn BqAdd BqNk BqNkF BqBraid →
  ∀ (W_msg : ℕ), Fits w (16 * w * (W_msg + 64)) →
  ∀ (Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))
    (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (e : Expr (drOO ℓ MP) Γ
      (.prod (CryptoVerification.E2E.Costed.B 32) (CryptoVerification.E2E.Costed.B 32)))
    (Be : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr e)
      (fun _ x => bLen ℓ Pt x.1 ≤ 2 ^ 25 ∧ bLen ℓ Pt x.2 ≤ W_msg) Be →
    KCOK S ℓ w cap MP hWin qc Q_dom P (liftDrC S ℓ MP (spqrRecvComp (drIe ℓ) e))
      (fun _ y => Sat (aEnc ℓ Pt)
        (.opt (.prod (_root_.ReductionDsl.B 32) (.opt _root_.ReductionDsl.BV256)))
        ((11000, 9 * 352000 + 1), (1, 256)) y)
      (Be + spqrRecvBudget BqNeg BqFromVn BqAdd BqNk BqNkF BqBraid W_msg)

end Certs

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK
