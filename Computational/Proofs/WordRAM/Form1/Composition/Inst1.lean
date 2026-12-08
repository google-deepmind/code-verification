/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
public import Computational.Proofs.ReductionDsl.OpQueryE2EBij  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSimOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.LiftOpsOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Link  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.WireBij  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.GenOKCAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindBudgetRAM  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindFuelSim2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindHandle  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.LiftModelCapsAtomic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.ReSampModelLink  -- proof-setup: allow-public-import

/-!
# Concrete 1-Stage `kindRed` Word-RAM Instantiation (`Composition/Inst1`)

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.Inst1

open scoped BigOperators ENNReal
open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMMacros TransducerWireSpec RAMWordWindow)
open _root_.MainSecurity.RAMBound (RAMKindBudget)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface GameCodec CostedReduction bits
  Expr.one_le_cost Comp.renameM_cost Comp.wk1 Comp.wk2 AtomicPureOp AtomicSymOp AtomicPqxdhOp
  atomicSig atomicPureOps atomicE2EOps e2eKeyIndTargetIface)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (bhTargetGameSpec e2eTargetGameCodec)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs kindWire)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl RestQ Iface.addRest guardQ liftE liftC WireBij)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2ePbTake pqxdhRawPost pqxdhRawEntry
  e2eRawTbl modelRawTbl e2eRest e2eIface e2eWireBij)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (runRAMHandleLoop_zero_tStep)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps tblPostOps_of_some
  redOps_inlRed redOps_liftRed redOps_liftRed_of_untabled redQueriesIn_inlRed redQueriesIn_liftRed)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR size_reSampR totalCost_reSampR
  compOps_reSampC)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ liftRestRed)
open Computational.Proofs.WordRAM.Form1.LiftModelCaps (ModelTblOK)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Form1.Composition.WireBij (e2eKeyIndWireBij
  bridgeCompatJ_ofBij_unifBridge)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp redOps_redUnInl
  pureifyRed pureifyRed_totalCost queriesIn_pureifyRed redOps_opSize_le compOpSizeCap)

/-! ## 1. `PostLe60` (`×122` lifted `totalCost`) on `e2eRawTbl` -/

section PostLe60

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
  {stbl : Computational.Proofs.ReductionDsl.OpQuery.SampQTbl I T'}

@[expose] def PostLe60 (tbl : OpQTbl O T') : Prop :=
  ∀ o (h : (tbl o).isSome = true), ((tbl o).get h).post.cost + 4 ≤ 60 * O.cost o

private theorem ite_cost_le_of {α : Type} {c : Prop} [Decidable c] (f : α → ℕ) (x y : α) {B : ℕ}
    (hx : f x ≤ B) (hy : f y ≤ B) : f (if c then x else y) ≤ B := by
  split <;> assumption

private theorem liftE_cost_le60 (hc1 : ∀ o, 1 ≤ O.cost o) (hP : PostLe60 tbl)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    1 ≤ e.cost ∧ (liftE I Emb tbl stbl e).cost ≤ 61 * e.cost := by
  induction e with
  | op o a iha =>
    obtain ⟨ha, iha⟩ := iha; have h1 := hc1 o
    refine ⟨by simp only [Expr.cost]; omega, ?_⟩
    by_cases h : (tbl o).isSome = true
    · have hp := hP o h
      simp only [liftE, h, ↓reduceDIte, Comp.cost, Expr.cost,
        Computational.Proofs.ReductionDsl.OpQuery.withOpQ_qCost_inl]
      erw [Computational.Proofs.ReductionDsl.OpQuery.OpQ.postE_cost]; omega
    · simp only [liftE, h, ↓reduceDIte, Bool.false_eq_true, guardQ]
      split_ifs <;> simp only [Comp.cost, Expr.cost] <;> omega
  | findB M _ _ ihl ihp | anyB M _ _ ihl ihp | mapB M _ _ ihl ihp =>
    obtain ⟨hl, ihl⟩ := ihl; obtain ⟨hp, ihp⟩ := ihp; have hm := Nat.mul_le_mul_left M ihp
    refine ⟨by simp only [Expr.cost]; omega, ?_⟩
    simp only [liftE, guardQ]; split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost] <;> nlinarith
  | foldrB M _ _ _ ihl ihz ihf =>
    obtain ⟨hl, ihl⟩ := ihl; obtain ⟨hz, ihz⟩ := ihz; obtain ⟨hf, ihf⟩ := ihf
    have hm := Nat.mul_le_mul_left M ihf
    refine ⟨by simp only [Expr.cost]; omega, ?_⟩
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost, Comp.wk2] <;> nlinarith
  | _ =>
    try casesm* _ ∧ _
    refine ⟨Expr.one_le_cost _, ?_⟩; simp only [liftE, guardQ]; try split_ifs
    all_goals simp only [Comp.cost, Expr.cost, Comp.renameM_cost, Comp.wk1, bits, max_def] at *
    all_goals first | omega | (split_ifs at * <;> omega)

theorem liftC_cost_le60 (hc1 : ∀ o, 1 ≤ O.cost o) (hP : PostLe60 tbl)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    1 ≤ c.cost ∧ (liftC I Emb tbl stbl c).cost ≤ 122 * c.cost := by
  refine ⟨CryptoVerification.E2E.Costed.Comp.one_le_cost c, ?_⟩
  have hE := fun {Γ' t'} (e : Expr O Γ' t') =>
    liftE_cost_le60 (I := I) (Emb := Emb) (tbl := tbl) (stbl := stbl) hc1 hP e
  induction c with
  | ret e => have := hE e; simp only [liftC, Comp.cost]; omega
  | bind _ _ ihc ihk => simp only [liftC, Comp.cost]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    have := hE b; simp only [liftC]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost, Comp.wk1, max_def] <;> split_ifs <;> omega
  | sample s e =>
    obtain ⟨h1, h2⟩ := hE e; simp only [liftC]
    split <;> refine ite_cost_le_of Comp.cost _ _ ?_ ?_ <;>
      first | exact (show e.cost + I.smp.sCost s ≤ 122 * (e.cost + I.smp.sCost s) by omega)
            | exact (show (liftE I Emb tbl stbl e).cost + (1 + I.smp.sCost s) + 1 ≤
                122 * (e.cost + I.smp.sCost s) by omega)
  | query g e =>
    obtain ⟨h1, h2⟩ := hE e; simp only [liftC]; refine ite_cost_le_of Comp.cost _ _ ?_ ?_ <;>
      first | exact (show e.cost + I.qCost g ≤ 122 * (e.cost + I.qCost g) by omega)
            | exact (show (liftE I Emb tbl stbl e).cost + (1 + I.qCost g) + 1 ≤
                122 * (e.cost + I.qCost g) by omega)
  | iter M e _ ih | findM M e _ ih | anyM M e _ ih | mapM M e _ ih =>
    have := hE e; have := Nat.mul_le_mul_left M ih
    simp only [liftC]; split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost] <;> nlinarith
  | consumeFirstM M l _ mk ih =>
    have := hE l; have hmk := hE mk; have := Nat.mul_le_mul_left M ih; have := Nat.mul_le_mul_left M hmk.2
    simp only [liftC]; split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost] <;> nlinarith
  | foldM M l z _ ih =>
    have := hE l; have := hE z; have := Nat.mul_le_mul_left M ih
    simp only [liftC]; split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost, Comp.wk1] <;> nlinarith

private theorem inlR_cost {I' : Iface S T'} (Rt : RestQ S T') {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I' Γ t) :
    (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR I' Rt c).cost = c.cost := by
  induction c <;> simp_all [Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR, Comp.cost, Iface.addRest]

theorem liftRestRed_totalCost_le60 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (Rt : RestQ S T')
    (hc1 : ∀ o, 1 ≤ O.cost o) (hP : PostLe60 tbl)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (q : ℕ) :
    (liftRestRed I Emb tbl stbl Rt R).totalCost q ≤ 122 * R.totalCost q := by
  have hi := (liftC_cost_le60 (I := I) (Emb := Emb) (tbl := tbl) (stbl := stbl) hc1 hP R.init).2
  have hh := (liftC_cost_le60 (I := I) (Emb := Emb) (tbl := tbl) (stbl := stbl) hc1 hP R.handle).2
  have hf := (liftC_cost_le60 (I := I) (Emb := Emb) (tbl := tbl) (stbl := stbl) hc1 hP R.finish).2
  have hm : q * max I.uCost ((liftC I Emb tbl stbl R.handle).cost + Cd.codecCost) ≤
      122 * (q * max I.uCost (R.handle.cost + Cd.codecCost)) := by
    calc _ ≤ q * (122 * max I.uCost (R.handle.cost + Cd.codecCost)) := Nat.mul_le_mul_left q (by omega)
      _ = _ := by ring
  show (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR _ Rt (liftC I Emb tbl stbl R.init)).cost +
      q * max I.uCost ((Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR _ Rt (liftC I Emb tbl stbl R.handle)).cost + Cd.codecCost) +
      (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR _ Rt (liftC I Emb tbl stbl R.finish)).cost ≤ _
  rw [inlR_cost, inlR_cost, inlR_cost]; dsimp only [CostedReduction.totalCost]; omega

end PostLe60

theorem atomicE2EOps_one_le_cost (ℓ : ℕ) {Pt : Type} (P : SignalPqxdh.Primitives) (C : Crypto)
    (K : MlKem) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) :
    1 ≤ (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).cost o := by
  rcases o with (o | cc) | ((⟨⟩ | ⟨⟩) | o | (o | o))
  · change 1 ≤ o.cost ℓ
    cases o <;> dsimp only [AtomicPureOp.cost] <;> (try have := PNat.pos ‹ℕ+›) <;> omega
  · cases cc <;> dsimp [atomicE2EOps, Ops.sum, _root_.ReductionDsl.atomicAdapterOps,
      _root_.ReductionDsl.atomicCurveCheckOps] <;> omega
  · dsimp [atomicE2EOps, Ops.sum, _root_.ReductionDsl.atomicPtEncOps]; omega
  · dsimp [atomicE2EOps, Ops.sum, _root_.ReductionDsl.atomicPtDecOps]; omega
  · cases o <;> dsimp [atomicE2EOps, Ops.sum, _root_.ReductionDsl.atomicSymOps, AtomicSymOp.cost] <;> omega
  · cases o <;> dsimp [atomicE2EOps, Ops.sum, _root_.ReductionDsl.atomicSpqrKemOps,
      _root_.ReductionDsl.AtomicSpqrKemOp.cost] <;> omega
  · cases o <;> dsimp [atomicE2EOps, Ops.sum, _root_.ReductionDsl.atomicPqxdhOps, AtomicPqxdhOp.cost] <;> omega

theorem modelRawTbl_postLe60 (ℓ : ℕ) (Pt : Type) {ιW : Type} (W : OracleSpec ιW)
    (MP : ModelPrimArgs ℓ Pt) : PostLe60 (modelRawTbl ℓ Pt W MP) := by
  intro o h
  rcases o with (_ | cc) | ((⟨⟩ | ⟨⟩) | o | (o | o))
  · exact nomatch h
  · have := atomicE2EOps_one_le_cost ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT (.inl (.inr cc))
    cases cc <;> dsimp only [modelRawTbl, e2eRawTbl, Option.get, Expr.cost] <;> omega
  · dsimp only [modelRawTbl, e2eRawTbl, Option.get, Expr.cost, atomicE2EOps, Ops.sum, Sum.elim,
      _root_.ReductionDsl.atomicPtEncOps]; omega
  · dsimp only [modelRawTbl, e2eRawTbl, Option.get, Expr.cost, atomicE2EOps, Ops.sum, Sum.elim,
      _root_.ReductionDsl.atomicPtDecOps]; omega
  · have := atomicE2EOps_one_le_cost ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT (.inr (.inr (.inl o)))
    dsimp only [modelRawTbl, e2eRawTbl, Option.get, Expr.cost]; omega
  · have := atomicE2EOps_one_le_cost ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT (.inr (.inr (.inr (.inl o))))
    dsimp only [modelRawTbl, e2eRawTbl, Option.get, Expr.cost]; omega
  · cases o <;> dsimp only [modelRawTbl, e2eRawTbl, Option.get, pqxdhRawEntry, pqxdhRawPost,
      e2ePbTake, Expr.cost, AtomicPqxdhOp.cost, AtomicPureOp.cost, atomicE2EOps, Ops.sum, Sum.elim,
      _root_.ReductionDsl.atomicAdapterOps, _root_.ReductionDsl.atomicPqxdhOps, atomicPureOps] <;> decide

theorem modelTblOK_modelRawTbl (ℓ : ℕ) (Pt : Type) {ιW : Type} (W : OracleSpec ιW)
    (MP : ModelPrimArgs ℓ Pt) : ModelTblOK (W := W) (modelRawTbl ℓ Pt W MP) := by
  intro o io h
  refine ⟨atomicE2EOps_one_le_cost ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT o, ?_⟩
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | _ | (_ | _)) <;>
    dsimp only [modelRawTbl, e2eRawTbl] at h <;> cases h <;> intro _ <;> rfl

/-! ## 2. Zero-query step-fuel guard (`zeroStepAtZero`) -/

@[expose] def zeroStepAtZero (qTot : Nat) (R : OracleRAMTransducer) : OracleRAMTransducer :=
  if qTot = 0 then { R with tStep := 0 } else R

@[simp] theorem zeroStepAtZero_descBits (qTot : Nat) (R : OracleRAMTransducer) :
    (zeroStepAtZero qTot R).descBits = R.descBits := by
  unfold zeroStepAtZero; split <;> rfl

@[simp] theorem zeroStepAtZero_total (qTot : Nat) (R : OracleRAMTransducer) :
    (zeroStepAtZero qTot R).tInit + qTot * (zeroStepAtZero qTot R).tStep + (zeroStepAtZero qTot R).tFin =
      R.tInit + qTot * R.tStep + R.tFin := by
  rcases Nat.eq_zero_or_pos qTot with rfl | hq
  · simp [zeroStepAtZero]
  · simp [zeroStepAtZero, Nat.ne_of_gt hq]

theorem zeroStepAtZero_tStep_le (qTot : Nat) (R : OracleRAMTransducer) {T : Nat}
    (hT : R.tInit + qTot * R.tStep + R.tFin ≤ T) :
    (zeroStepAtZero qTot R).tStep ≤ T := by
  rcases Nat.eq_zero_or_pos qTot with rfl | hq
  · simp [zeroStepAtZero]
  · simp only [zeroStepAtZero, Nat.ne_of_gt hq, ↓reduceIte]
    have := Nat.le_mul_of_pos_left R.tStep hq; omega

@[simp] theorem zeroStepAtZero_kindBudget (qTot : Nat) (R : OracleRAMTransducer)
    (w n K : Nat) (counts : Fin K → Nat) (steps : Nat) :
    RAMKindBudget (zeroStepAtZero qTot R) w n K counts steps ↔ RAMKindBudget R w n K counts steps := by
  unfold zeroStepAtZero; split <;> exact Iff.rfl

theorem zeroStepAtZero_eval {ιG ιW ιT : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    {T : OracleSpec ιT} {In aIn aOut Out : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (qTot wd : Nat) (M : RAMMacros) (R : OracleRAMTransducer)
    (wt : TransducerWireSpec G W_chal T In aIn aOut Out)
    (Adv : aIn → OracleComp (unifSpec + G) aOut) (x : In) :
    (zeroStepAtZero qTot R).eval wd M wt Adv x qTot = R.eval wd M wt Adv x qTot := by
  rcases Nat.eq_zero_or_pos qTot with rfl | hq
  · simp only [zeroStepAtZero, ↓reduceIte, OracleRAMTransducer.eval, OracleRAMTransducer.evalKernel]
    congr 1; refine bind_congr fun _ => ?_; congr 1
    exact runRAMHandleLoop_zero_tStep _ _ _ _ _ _ _ _ _
  · simp [zeroStepAtZero, Nat.ne_of_gt hq]

/-! ## 3. Non-HMAC active-tag invariant (`isNonHmacE2EOp`, `e2eActiveTag`) -/

@[expose] def isNonHmacE2EOp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → Bool
  | .inr (.inr (.inl (.hmacSha256Op _))) => false
  | _ => true

@[expose] def e2eActiveTag {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    {MP : ModelPrimArgs ℓ Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    (e2eIface ℓ Pt W MP I).Tag → Prop
  | .inl (.inl ⟨o, _⟩) => isNonHmacE2EOp o = true
  | .inl (.inr (.inl _)) => False
  | .inl (.inr (.inr _)) => True
  | .inr _ => False

/-! ## 4. Re-sampled `kindRed` interface, `pureKindRedOf`, and static bounds -/

abbrev hwPos {w : ℕ} (hw : RAMWordWindow w) : 0 < w :=
  Nat.lt_of_lt_of_le (by decide) hw.1

abbrev e2eKeyIndTargetIfaceR (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (w : ℕ) (hw : 0 < w) : Iface (atomicSig ℓ Pt) (unifSpec + SignalPqxdh.keyIndSpec S) :=
  reSampI (e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw)

@[expose] def e2eKeyIndWireBijR (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (w : ℕ) (hw : 0 < w) : WireBij (SignalPqxdh.keyIndSpec S) (e2eKeyIndTargetIfaceR S ℓ Pt w hw) :=
  let B := e2eKeyIndWireBij S ℓ Pt
  { toQ := B.toQ, enc_eq := B.enc_eq, ofQ := B.ofQ, ofQ_toQ := B.ofQ_toQ, toQ_ofQ := B.toQ_ofQ
    ansBack := B.ansBack, dec_heq := B.dec_heq, ansFwd := B.ansFwd, back_fwd := B.back_fwd,
    fwd_back := B.fwd_back }

abbrev compKindIface (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S)) :=
  e2eIface ℓ Pt (SignalPqxdh.keyIndSpec S) MP (e2eKeyIndTargetIfaceR S ℓ Pt w hw)

@[expose] def compKindBij (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    WireBij (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S) (compKindIface S ℓ Pt MP w hw) :=
  e2eWireBij ℓ Pt (SignalPqxdh.keyIndSpec S) MP (e2eKeyIndTargetIfaceR S ℓ Pt w hw)
    (e2eKeyIndWireBijR S ℓ Pt w hw)

local instance instCompKindDomCodec (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    BitCodec (Σ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote) :=
  (compKindBij S ℓ Pt MP w hw).domCodec

local instance instCompKindPairCodec (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    BitCodec (Σ q : (Σ g : (compKindIface S ℓ Pt MP w hw).Tag,
        ((compKindIface S ℓ Pt MP w hw).dom g).denote),
      (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q) :=
  (compKindBij S ℓ Pt MP w hw).pairCodec

section PureKindRed

@[expose] def compKindIso (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    WireIso (wireSpec (compKindIface S ℓ Pt MP w hw)) (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S) :=
  WireIso.ofBij (compKindBij S ℓ Pt MP w hw)

theorem compKindBridgeCompat (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    BridgeCompatJ (compKindIso S ℓ Pt MP w hw) (kindWire S ℓ Pt).bridge :=
  bridgeCompatJ_ofBij_unifBridge (compKindBij S ℓ Pt MP w hw) (fun _ => rfl)

@[expose] def compKindSampCode (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) : SampCode (compKindIface S ℓ Pt MP w hw) :=
  atomicSampCodeR w hw rfl

theorem tblPostOps_isPureE2EOp (ℓ : ℕ) (Pt : Type) {ιW : Type} (W : OracleSpec ιW)
    (MP : ModelPrimArgs ℓ Pt) : TblPostOps IsPureE2EOp (modelRawTbl ℓ Pt W MP) := by
  refine tblPostOps_of_some fun o _ he => ?_
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | _ | (_ | o)) <;>
    dsimp only [modelRawTbl, e2eRawTbl] at he <;> cases he
  case inr.inr.inr.inr.refl => cases o <;> simp [pqxdhRawEntry, pqxdhRawPost, e2ePbTake, ExprOps, IsPureE2EOp]
  all_goals trivial

theorem tblPostOps_pureOpSize_le (ℓ : ℕ) (Pt : Type) {ιW : Type} (W : OracleSpec ιW)
    (MP : ModelPrimArgs ℓ Pt) (Z : ℕ) :
    TblPostOps (Sum.elim (Sum.elim (fun p : AtomicPureOp => p.opSize ≤ Z) (fun _ => False)) (fun _ => False))
      (modelRawTbl ℓ Pt W MP) := by
  refine tblPostOps_of_some fun o _ he => ?_
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | _ | (_ | o)) <;>
    dsimp only [modelRawTbl, e2eRawTbl] at he <;> cases he
  case inr.inr.inr.inr.refl =>
    cases o <;> simp [pqxdhRawEntry, pqxdhRawPost, e2ePbTake, ExprOps, AtomicPureOp.opSize, Sum.elim]
  all_goals trivial

theorem redOps_isPure_liftRestRed (ℓ : ℕ) (Pt : Type) {ιW : Type} (W : OracleSpec ιW)
    (MP : ModelPrimArgs ℓ Pt) {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut out) :
    RedOps IsPureE2EOp
      (liftRestRed I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) (e2eRest ℓ Pt W) R) := by
  refine redOps_inlRed _ _ _ (redOps_liftRed_of_untabled (tblPostOps_isPureE2EOp ℓ Pt W MP) ?_ R)
  intro o ho; rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | _ | (_ | _))
  · trivial
  all_goals cases ho

section KindRedOps

variable (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
  (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
  (R_orig : CostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
    (e2eKeyIndTargetIface S ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512))
    (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool)

@[expose] def pureKindRedOf :
    CostedReduction (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w hw)
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool :=
  let R₀ := reSampR (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw) R_orig
  pureifyRed
    (liftRestRed (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (SignalPqxdh.keyIndSpec S))
      (modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) MP)
      (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)) (e2eRest ℓ Pt (SignalPqxdh.keyIndSpec S)) R₀)
    (redOps_isPure_liftRestRed ℓ Pt (SignalPqxdh.keyIndSpec S) MP R₀)

theorem pureKindRedOf_totalCost_le {qTot c : ℕ} (hc : R_orig.totalCost qTot ≤ c) :
    (pureKindRedOf S ℓ Pt MP w hw R_orig).totalCost qTot ≤ 122 * c := by
  have hRe : (reSampR (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw) R_orig).totalCost qTot ≤ c := by
    rw [totalCost_reSampR]; exact hc
  unfold pureKindRedOf; rw [pureifyRed_totalCost]
  exact (liftRestRed_totalCost_le60 (I := e2eKeyIndTargetIfaceR S ℓ Pt w hw) _
    (atomicE2EOps_one_le_cost ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
    (modelRawTbl_postLe60 ℓ Pt (SignalPqxdh.keyIndSpec S) MP) _ qTot).trans
    (Nat.mul_le_mul_left 122 hRe)

theorem pureKindRedOf_opSize_le_cap (hsz0 : R_orig.size ≤ compOpSizeCap) :
    RedOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      (pureKindRedOf S ℓ Pt MP w hw R_orig) := by
  let R₀ := reSampR (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw) R_orig
  have hR₀ := redOps_opSize_le R₀ (by show R₀.size ≤ compOpSizeCap; rw [size_reSampR]; exact hsz0)
  have hImp : ∀ o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op,
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).opSize o ≤ compOpSizeCap →
      (modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) MP o).isSome = true ∨
        Sum.elim (Sum.elim (fun p : AtomicPureOp => p.opSize ≤ compOpSizeCap) (fun _ => False))
          (fun _ => False) o := by
    rintro ((_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | _ | (_ | _))) hp
    · exact Or.inr hp
    all_goals exact Or.inl rfl
  have hL := redOps_liftRed (I := e2eKeyIndTargetIfaceR S ℓ Pt w hw)
    (Emb := modelE ℓ Pt (SignalPqxdh.keyIndSpec S))
    (tbl := modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) MP)
    (stbl := noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
    (tblPostOps_pureOpSize_le ℓ Pt (SignalPqxdh.keyIndSpec S) MP compOpSizeCap) R₀
    ⟨CompOps.mono hImp _ hR₀.1, CompOps.mono hImp _ hR₀.2.1, CompOps.mono hImp _ hR₀.2.2⟩
  unfold pureKindRedOf pureifyRed
  exact redOps_redUnInl _ _ (redOps_redUnInl _ _
    (redOps_inlRed _ (e2eRest ℓ Pt (SignalPqxdh.keyIndSpec S)) _ hL))

theorem pureKindRedOf_queriesIn_active (hNH : RedOps (fun o => isNonHmacE2EOp o = true) R_orig) :
    RedQueriesIn e2eActiveTag (pureKindRedOf S ℓ Pt MP w hw R_orig) := by
  let R₀ := reSampR (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw) R_orig
  have hMono : ∀ o, isNonHmacE2EOp o = true →
      ∀ (h : (modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) MP o).isSome = true),
        (@e2eActiveTag ℓ Pt _ (SignalPqxdh.keyIndSpec S) MP (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
          (.inl (.inl ⟨o, h⟩)) := fun _ ho _ => ho
  have hRe : RedOps (fun o => ∀ (h : (modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) MP o).isSome = true),
      (@e2eActiveTag ℓ Pt _ (SignalPqxdh.keyIndSpec S) MP (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
        (.inl (.inl ⟨o, h⟩))) R₀ :=
    ⟨CompOps.mono hMono _ ((compOps_reSampC (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw) _ R_orig.init).2 hNH.1),
     CompOps.mono hMono _ ((compOps_reSampC (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw) _ R_orig.handle).2 hNH.2.1),
     CompOps.mono hMono _ ((compOps_reSampC (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw) _ R_orig.finish).2 hNH.2.2)⟩
  have hInl := redQueriesIn_inlRed _ (e2eRest ℓ Pt (SignalPqxdh.keyIndSpec S)) _
    (redQueriesIn_liftRed (I := e2eKeyIndTargetIfaceR S ℓ Pt w hw)
      (Emb := modelE ℓ Pt (SignalPqxdh.keyIndSpec S))
      (tbl := modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) MP)
      (stbl := noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
      (fun _ hs => nomatch hs) R₀ hRe
      ⟨Computational.Proofs.WordRAM.Compile.CompCompileOn.queriesIn_true _,
       Computational.Proofs.WordRAM.Compile.CompCompileOn.queriesIn_true _,
       Computational.Proofs.WordRAM.Compile.CompCompileOn.queriesIn_true _⟩)
  unfold pureKindRedOf
  have hP := queriesIn_pureifyRed _ (redOps_isPure_liftRestRed ℓ Pt (SignalPqxdh.keyIndSpec S) MP R₀)
    hInl.init hInl.handle hInl.finish
  exact ⟨hP.1, hP.2.1, hP.2.2⟩

end KindRedOps

end PureKindRed

end Computational.Proofs.WordRAM.Form1.Composition.Inst1
