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

/-!
# `KCOK` certificate for `spqrRecvComp` (`HaltedKindSpqrRecvKCOK`, H3 for `#66`)

Untrusted, proofs only.

`SpqrRecvKCOKStmt` is the `DrSpqrRecvCert` hole of `HaltedKindDrRecvCert` (P3b-3), with one extra
query premise per tabled SPQR op that `spqrRecvComp` calls. Its conclusion is the body of
`DrSpqrRecvCert` verbatim. The program abbreviations `drIe`/`drOO`/`liftDrC`/`bLen` are restated
here as `abbrev`s with the same bodies, so the two statements agree definitionally.

Query premises (`SpqrQryOK`). For each tabled op `o`, the premise says: every argument `x` whose
encoded query has length at most `N` costs `qc.XQ + 6 ≤ Bq` and satisfies `Q_dom`. These premises
mention only `qc.XQ` and `Q_dom`.
* `.spqrNegotiateInit`, `.spqrChainFromVn`, `.spqrChainAddEpoch`: `N = 6100000` (constants
  `BqNeg`, `BqFromVn`, `BqAdd`). At `compKindQueryCode17`, `.spqrNegotiateInit` comes from
  `xq17_medium_static_op_le`, `.spqrChainAddEpoch` from `xq17_spqrChainAddEpoch_le`, and
  `.spqrChainFromVn` directly from `compKindQueryCode_XQ_static_le` (raw extent `2 ^ 23`, guard
  cap `2048`; see `HaltedKindSpqrRecvGlueMain.spqrRecvQry_xq17`).
* `.spqrBraidRecv`: `N = W + 2 ^ 21` for every `W` (budget function `BqBraid W`), because the
  message remainder is part of the query.
* `.spqrChainNextKey`: `N = 1024` (constant `BqNk`, from `xq17_tiny_static_op_le`). It is called
  inside the `Comp.iter 25000` key-advance loop, which runs only on 32-byte keys.
* `.spqrChainNextKey` again, at `N = 6100000` (constant `BqNkF`, from `xq17_medium_static_op_le`):
  the one forward call outside the loop, keyed by the chain's stored next key, which only the
  `6000000`-bit chain answer cap bounds.

The budget `spqrRecvBudget` is sharp on the worst (V1) path. It charges each query once per call
site on that path (`2` chain-from-vn calls, `25100` in-loop next-key calls on the ONE taken
key-advance branch, `1` forward next-key call), plus `spqrRecvSlope * W_msg` of pure per-bit work
(preamble parse `12 * W_msg` and the remainder plumbing) and the constant `spqrRecvConstK`. That
constant is an explicit sum of the `spqrStateJoin` floor, the glue's own pure overhead, and one
named allowance per sub-certificate. Each sub-certificate slack in `HaltedKindSpqrRecvSubStmts`
must be at most its allowance.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Comp Ty atomicE2EOps atomicSig e2eKeyIndTargetIface
  AtomicSpqrKemOp)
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

/-! ## Program abbreviations (same bodies as in `HaltedKindDrRecvCert`) -/

/-- The e2e coin interface `drReceiveC` runs under in the halted DR arms. -/
abbrev drIe (ℓ : ℕ) := stepAIface ℓ (emptyTargetE2EIface ℓ)

/-- `e2eOps` at the model primitives. -/
abbrev drOO (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

/-- Lift an e2e coin computation into the keyInd target interface, as the halted arms do. -/
abbrev liftDrC (S : Setup) (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (c : Comp (drOO ℓ MP) (drIe ℓ) Γ t) :
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (liftCtx (Pt := Pt) Γ) (liftTy (Pt := Pt) t) :=
  liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl c

/-- Bit length of an encoded 32-byte-chunk blob. -/
abbrev bLen (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (x : (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32).denote) : ℕ :=
  (aEnc ℓ Pt (.bytes 32) x).length

/-! ## SPQR op tags -/

/-- The atomic op of an SPQR/KEM `MPrimG` op. -/
abbrev spqrAOp (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) (op : AtomicSpqrKemOp) :
    (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
  .inr (.inr (.inr (.inl op)))

/-- Every SPQR/KEM op is tabled in `modelRawTbl`. -/
theorem spqrAOp_tabled (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt)
    (op : AtomicSpqrKemOp) :
    (modelRawTbl ℓ Pt (keyIndSpec S) MP (spqrAOp ℓ MP op)).isSome = true := rfl

/-- The `compKindIface` tag of an SPQR/KEM op. -/
abbrev spqrKTag (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hWin : RAMWordWindow w) (op : AtomicSpqrKemOp) :
    (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag :=
  .inl (.inl ⟨spqrAOp ℓ MP op, spqrAOp_tabled S ℓ Pt MP op⟩)

/-! ## Query premises and budget -/

section Certs

variable (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt]
  (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
  (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

/-- Query premise for op `op` at query-length threshold `N` and budget `Bq`. -/
@[expose] def SpqrQryOK (op : AtomicSpqrKemOp) (N Bq : ℕ) : Prop :=
  ∀ x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (spqrKTag S ℓ Pt MP w hWin op)).denote,
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin op) x)).length ≤ N →
    qc.XQ (spqrKTag S ℓ Pt MP w hWin op) x + 6 ≤ Bq ∧ Q_dom (spqrKTag S ℓ Pt MP w hWin op) x

/-- The bundle of the six SPQR query premises used by `spqrRecvComp`. -/
@[expose] def SpqrRecvQry (BqNeg BqFromVn BqAdd BqNk BqNkF : ℕ) (BqBraid : ℕ → ℕ) : Prop :=
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrNegotiateInit 6100000 BqNeg ∧
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainFromVn 6100000 BqFromVn ∧
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainAddEpoch 6100000 BqAdd ∧
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 1024 BqNk ∧
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNkF ∧
  ∀ W : ℕ, SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidRecv (W + 2 ^ 21) (BqBraid W)

/-- Pure per-bit slope of `spqrRecvComp` in `W_msg`: preamble parse `12` plus remainder plumbing. -/
@[expose] def spqrRecvSlope : ℕ := 16
/-- `KEOK.spqrStateJoin` cost (`1600 * (11200 + ioW)` at chain `io ≤ 6,300,000`). -/
@[expose] def spqrRecvJoinK : ℕ := 10200000000
/-- The glue's own pure overhead: `spqrStateSplit` (`400,000,000`), parse constant (`50,000`), header,
`ite`, and `struct` steps. -/
@[expose] def spqrRecvGlueK : ℕ := 2 ^ 30
/-- Allowance for `spqrResSlack` (`(a1)`, charged twice on the V1 path). -/
@[expose] def spqrRecvResA : ℕ := 10000000000
/-- Allowance for `spqrAddSlack` (`(a2)`). -/
@[expose] def spqrRecvAddA : ℕ := 10000000000
/-- Allowance for `spqrCrkSlack` (`(b)`). -/
@[expose] def spqrRecvCrkA : ℕ := 10000000000
/-- Allowance for `spqrPrepSlack` (`(c)`; natural value `48,000`). -/
@[expose] def spqrRecvPrepA : ℕ := 2 ^ 16

/-- Pure constant of `spqrRecvComp` on the V1 path. -/
@[expose] def spqrRecvConstK : ℕ :=
  spqrRecvJoinK + spqrRecvGlueK + 2 * spqrRecvResA + spqrRecvAddA + spqrRecvCrkA + spqrRecvPrepA

/-- Budget slope of `spqrRecvComp` (the `Bspqr` of `DrSpqrRecvCert`). -/
@[expose] def spqrRecvBudget (BqNeg BqFromVn BqAdd BqNk BqNkF : ℕ) (BqBraid : ℕ → ℕ) (W : ℕ) :
    ℕ :=
  BqNeg + BqBraid W + 2 * BqFromVn + BqAdd + 25100 * BqNk + BqNkF + spqrRecvSlope * W +
    spqrRecvConstK

/-- **SpqrRecvKCOK** (H3). Under the SPQR query premises, `DrSpqrRecvCert (spqrRecvBudget …)`
holds: the body below is `DrSpqrRecvCert`'s body verbatim. -/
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
