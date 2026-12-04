/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqOpsBlobA1s2 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqIteChkRBA1s2 -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.CompOpsBLemmas
import Computational.Proofs.WordRAM.Compile.CompIteChkRLemmas
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Compile.Touched.Basic
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.Touched.CompLoops
import Computational.Proofs.WordRAM.Compile.Touched.Samplers
import Computational.Proofs.WordRAM.Compile.Touched.Queries
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.NatInvAt
import Computational.Proofs.WordRAM.Form1.PqSitesAuthH
import Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed
import Computational.Proofs.WordRAM.Form1.PhaseOKGHalts
import Computational.Proofs.WordRAM.Form1.QueryCountSim
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoist
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
import Computational.Proofs.WordRAM.Form1.PqOpsLinAuthA1H
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps

/-!
# Reflective `ValLev` / `CheckPostGen` Engine & `a1s2` Certificates (`AuthSigValLev`)

Untrusted proof infrastructure module (`std3` axioms only). Provides the generic fuel-bounded
`CheckPostGen` / `ValLev` abstract-interpretation soundness engine (`checkPostGen_sound_gsupp`)
together with the `a1s2` (`Auth.sig`) per-arm byte-length and query-fit certificates.
End-to-end PQXDH `Auth` leaves `#4 PQ-AU-RES-sig` and `#14 PQ-AU-SIM-sig` are closed downstream in
`Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigSimRes`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface Ops PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthChalIface pqAuthSigAndDdhIface sigAndDdhOracle)
open _root_.SignalPqxdh.Security (authChalIfaceDdhQueryWeight authChalIfacePrimQueryWeight
  authChalIfaceSigQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (authGame sigWire)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1s2KindFinish
  a1s2KindInit a1s2ShadowStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1s2KindProgH)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampR)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthPTag
  canonAuthSigDdhC_queries canonAuthSigDdhQuery canonAuthSigDdhR mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG auPTagCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps (wireEval_isRight_queryBound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (canonAuthSigDdhTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (SigInHonest authNIO)

/-! ## §1. Static Operator Certificates, `NoDhSecretsAuth`, & `.isRight` Query Counts -/

section StaticCerts

/-- `auAuthSigDdhCapG cap` is invariant under `canonAuthSigDdhTag W`. -/
theorem auAuthSigDdhCapG_canon_eq (W : CanonWidths) (cap : ℕ) (g : pqAuthSigAndDdhIface.Tag) :
    auAuthSigDdhCapG cap (canonAuthSigDdhTag W g) = auAuthSigDdhCapG cap g := by
  rcases g with t | (_ | ⟨⟩)
  · rcases t with pt | ft
    · cases pt <;> rfl
    · cases ft <;> simp [canonAuthSigDdhTag, canonAuthPTag, auAuthSigDdhCapG, auPTagCapG]
  · rfl
  · rfl

/-- Honest `SigInHonest` challenge inputs (`pk.length ≤ 32`) encode in `≤ 300 ≤ authNIO n` bits. -/
theorem sigInHonest_encode_le_authNIO (S : Setup) (n : ℕ) {pk : Bytes} (h : SigInHonest pk) :
    ((sigWire (authGame S)).cIn.encode pk).length ≤ authNIO n := by
  have hlen : ((sigWire (authGame S)).cIn.encode pk).length ≤ 300 := by
    change (BitCodec.encode pk).length ≤ 300
    rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len]
    have : pk.length ≤ 32 := h
    omega
  have h20 : 300 ≤ authNIO n := by
    unfold authNIO; exact le_trans (by decide : 300 ≤ 2 ^ 20) (Nat.le_max_right _ _)
  exact hlen.trans h20

/-! ### Static `.isRight` Query-Count Bounds on `canonAuSigR` -/

private theorem reSampC_queries_unit {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      (reSampC f c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0)
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by
      dsimp only [reSampC, Comp.queries]
      rw [reSampC_queries_unit f c, reSampC_queries_unit f k]
  | _, _, .ite _ c d => by
      dsimp only [reSampC, Comp.queries]
      rw [reSampC_queries_unit f c, reSampC_queries_unit f d]
  | _, _, .caseOpt _ n s => by
      dsimp only [reSampC, Comp.queries]
      rw [reSampC_queries_unit f n, reSampC_queries_unit f s]
  | _, _, .caseSum _ l r => by
      dsimp only [reSampC, Comp.queries]
      rw [reSampC_queries_unit f l, reSampC_queries_unit f r]
  | _, _, .iter _ _ b => by
      dsimp only [reSampC, Comp.queries]; rw [reSampC_queries_unit f b]
  | _, _, .findM _ _ p => by
      dsimp only [reSampC, Comp.queries]; rw [reSampC_queries_unit f p]
  | _, _, .anyM _ _ p => by
      dsimp only [reSampC, Comp.queries]; rw [reSampC_queries_unit f p]
  | _, _, .mapM _ _ g => by
      dsimp only [reSampC, Comp.queries]; rw [reSampC_queries_unit f g]
  | _, _, .consumeFirstM _ _ p _ => by
      dsimp only [reSampC, Comp.queries]; rw [reSampC_queries_unit f p]
  | _, _, .foldM _ _ _ g => by
      dsimp only [reSampC, Comp.queries]; rw [reSampC_queries_unit f g]

private theorem mapQueryComp_canonAuthSigDdh_queries_unit {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    (mapQueryComp (fun {Γ'} g e => canonAuthSigDdhQuery tightWidths (Γ := Γ') g e) c).queries
      (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0) :=
  canonAuthSigDdhC_queries tightWidths (fun _ => rfl) (fun _ => rfl) c

private def authChalUnitWeight : AuthPTag ⊕ PNat ⊕ Unit → ℕ := fun _ => 1

private theorem pqAuthSigDdh_queries_unit_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    c.queries authChalUnitWeight samplerZeroQueryWeight ≤
      c.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight +
      c.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight +
      c.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight := by
  induction c with
  | ret _ | sample _ _ => simp [Comp.queries, samplerZeroQueryWeight]
  | query g _ =>
      rcases g with _ | (_ | ⟨⟩) <;>
        simp [Comp.queries, authChalUnitWeight, authChalIfacePrimQueryWeight,
          authChalIfaceSigQueryWeight, authChalIfaceDdhQueryWeight]
  | bind _ _ ih1 ih2 =>
      dsimp only [Comp.queries]; omega
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [Comp.queries]; omega
  | iter n _ body ih =>
      dsimp only [Comp.queries]
      calc n * body.queries authChalUnitWeight samplerZeroQueryWeight
          ≤ n * (body.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight +
              body.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight +
              body.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight) :=
            Nat.mul_le_mul_left n ih
        _ = n * body.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight +
              n * body.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight +
              n * body.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight := by ring
  | findM K _ body ih | anyM K _ body ih | mapM K _ body ih
  | consumeFirstM K _ body _ ih | foldM K _ _ body ih =>
      dsimp only [Comp.queries]
      calc K * body.queries authChalUnitWeight samplerZeroQueryWeight
          ≤ K * (body.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight +
              body.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight +
              body.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight) :=
            Nat.mul_le_mul_left K ih
        _ = K * body.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight +
              K * body.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight +
              K * body.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight := by ring

/-- `.isRight` query bound (`0 ≤ pqCanonQFix`) on `(canonAuSigR S b w hw).init`. -/
theorem canonAuSig_init_nq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w) (pk : Bytes) :
    IsQueryBoundP
      (wireEval (canonAuSigR S b w hw).init (.cons pk .nil))
      (fun q => q.isRight = true)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) := by
  refine (wireEval_isRight_queryBound (fun _ => 1) (fun _ => 0) (fun _ => le_rfl) _ _).mono ?_
  dsimp only [canonAuSigR, reSampR, canonAuthSigDdhR, CanonComp.mapQueryRed,
    clampIn1, a1s2KindProgH]
  rw [reSampC_queries_unit,
    mapQueryComp_canonAuthSigDdh_queries_unit,
    PqCanonClampIn.queries_clampPhase1 (fun _ => 1) (fun _ => 0) (a1s2KindInit S b)]
  have h0 : (fun _ : pqAuthSigAndDdhIface.smp.Samp => 0) = samplerZeroQueryWeight :=
    Computational.Proofs.SignalPqxdh.AtomicLift.samplerZeroQueryWeight_eq.symm
  have hu : (fun _ : pqAuthSigAndDdhIface.Tag => 1) = authChalUnitWeight := rfl
  rw [h0, hu]
  refine (pqAuthSigDdh_queries_unit_le (a1s2KindInit S b)).trans ?_
  rw [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost.a1s2KindInit_prim_eq,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost.a1s2KindInit_sig_eq,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost.a1s2KindInit_ddh_eq]
  exact Nat.zero_le _

/-- `.isRight` query bound (`0 ≤ pqCanonQFix`) on `(canonAuSigR S b w hw).finish`. -/
theorem canonAuSig_finish_nq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (s : a1s2ShadowStTy.denote) (bv : Bool) :
    IsQueryBoundP
      (wireEval (canonAuSigR S b w hw).finish (.cons s (.cons bv .nil)))
      (fun q => q.isRight = true)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) := by
  refine (wireEval_isRight_queryBound (fun _ => 1) (fun _ => 0) (fun _ => le_rfl) _ _).mono ?_
  dsimp only [canonAuSigR, reSampR, canonAuthSigDdhR, CanonComp.mapQueryRed,
    clampIn1, a1s2KindProgH, a1s2KindFinish]
  rw [reSampC_queries_unit, mapQueryComp_canonAuthSigDdh_queries_unit]
  exact Nat.zero_le _

end StaticCerts

/-! ## §2. Reflective Byte-Shape (`BLen` / `TyLev`), `NatLN` Growth, `compFitsW`, & Query-Arg Soundness -/

section ReflectiveBounds

set_option linter.unusedSimpArgs false

open _root_.ReductionDsl (AtomicSort UniformSamplerTag atomicPureOps bits foldML iterM)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_consumeFirstML_mem
  gsupp_findML_mem gsupp_mapML_mem gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (iterM_succ_right foldML_append_single)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthPTagArgLen AuthSigDdhArgLen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (AuthSpqrKeyGuard)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthSigDdhDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach (BoundedVal boundedVal_valFitsW
  sEnc_bytes_len sEnc_pbytes_len sEnc_pu32_len)

/-- Refined query-domain guard for `Auth.sig` (`#4 PQ-AU-RES-sig`), bounding `mk` (`≤ 16384`),
`ad` (`≤ 200000`), and `pt`/`ct` (`≤ 2 ^ 17`) so `pqChalAnsBudget` stays strictly below `2 ^ 23`. -/
@[expose] def AuSigShortDom :
    (g : pqAuthSigAndDdhIface.Tag) → (pqAuthSigAndDdhIface.dom g).denote → Prop
  | .inl (.inr (.spqrInitSend _ _)), (k, r) => k.length ≤ 32 ∧ r.length ≤ 32
  | .inl (.inr (.spqrInitRecv _ _)), (k, msg) => k.length ≤ 32 ∧ msg.length ≤ 2 ^ 17
  | .inl (.inr (.aeadEnc _ _ _)), (mk, (ad, pt)) =>
      (mk.1.length ≤ 16384 ∧ mk.2.1.length ≤ 16384 ∧ mk.2.2.length ≤ 16384) ∧
        ad.length ≤ 200000 ∧ pt.length ≤ 2 ^ 17
  | .inl (.inr (.aeadDec _ _ _)), (mk, (ad, ct)) =>
      (mk.1.length ≤ 16384 ∧ mk.2.1.length ≤ 16384 ∧ mk.2.2.length ≤ 16384) ∧
        ad.length ≤ 200000 ∧ ct.length ≤ 2 ^ 17
  | _, _ => True

/-- Symbolic 5-component linear byte-length bound `c + k1*L1 + k2*L2 + k3*L3 + k4*L4`. -/
structure BLen where
  c  : ℕ
  k1 : ℕ
  k2 : ℕ
  k3 : ℕ
  k4 : ℕ
  deriving DecidableEq, Repr

@[expose] def BLen.eval (L1 L2 L3 L4 : ℕ) (b : BLen) : ℕ :=
  b.c + b.k1 * L1 + b.k2 * L2 + b.k3 * L3 + b.k4 * L4

@[expose] def BLen.const (c : ℕ) : BLen := ⟨c, 0, 0, 0, 0⟩

@[expose] def BLen.inc (d : ℕ) (b : BLen) : BLen := ⟨b.c + d, b.k1, b.k2, b.k3, b.k4⟩

@[expose] def BLen.add (a b : BLen) : BLen :=
  ⟨a.c + b.c, a.k1 + b.k1, a.k2 + b.k2, a.k3 + b.k3, a.k4 + b.k4⟩

@[expose] def natMaxB (a b : ℕ) : ℕ := if Nat.ble a b then b else a

private theorem le_natMaxB_left (a b : ℕ) : a ≤ natMaxB a b := by
  dsimp only [natMaxB]; split
  · rename_i h; exact Nat.ble_eq.mp h
  · exact le_rfl

private theorem le_natMaxB_right (a b : ℕ) : b ≤ natMaxB a b := by
  dsimp only [natMaxB]
  rcases hb : Nat.ble a b with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬ a ≤ b := fun h => by rw [Nat.ble_eq.mpr h] at hb; cases hb
    omega
  · simp only [↓reduceIte]; exact le_rfl

private theorem natMaxB_le {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) : natMaxB a b ≤ c := by
  dsimp only [natMaxB]; split <;> assumption

@[expose] def BLen.normL4 (b : BLen) : BLen :=
  ⟨b.c, 0, 0, 0, natMaxB b.k1 (natMaxB b.k2 b.k3) + b.k4⟩

@[expose] def BLen.join (a b : BLen) : BLen :=
  if Nat.beq a.k4 0 && Nat.beq b.k4 0 then
    ⟨natMaxB a.c b.c, natMaxB a.k1 b.k1, natMaxB a.k2 b.k2, natMaxB a.k3 b.k3, 0⟩
  else
    let na := a.normL4
    let nb := b.normL4
    ⟨natMaxB na.c nb.c, 0, 0, 0, natMaxB na.k4 nb.k4⟩

@[expose] def BLen.leB (a b : BLen) : Bool :=
  Nat.ble a.c b.c && Nat.ble a.k1 b.k1 && Nat.ble a.k2 b.k2 &&
    Nat.ble a.k3 b.k3 && Nat.ble a.k4 b.k4

theorem BLen.eval_const (L1 L2 L3 L4 c : ℕ) : (BLen.const c).eval L1 L2 L3 L4 = c := by
  simp [BLen.const, BLen.eval]

theorem BLen.eval_inc (L1 L2 L3 L4 d : ℕ) (b : BLen) :
    (b.inc d).eval L1 L2 L3 L4 = b.eval L1 L2 L3 L4 + d := by
  simp [BLen.inc, BLen.eval]; omega

theorem BLen.eval_add (L1 L2 L3 L4 : ℕ) (a b : BLen) :
    (a.add b).eval L1 L2 L3 L4 = a.eval L1 L2 L3 L4 + b.eval L1 L2 L3 L4 := by
  simp only [BLen.add, BLen.eval, Nat.add_mul]; omega

theorem BLen.eval_le_of_leB {a b : BLen} (h : a.leB b = true) (L1 L2 L3 L4 : ℕ) :
    a.eval L1 L2 L3 L4 ≤ b.eval L1 L2 L3 L4 := by
  simp only [BLen.leB, Bool.and_eq_true, Nat.ble_eq] at h
  simp only [BLen.eval]
  have h1 := Nat.mul_le_mul_right L1 h.1.1.1.2
  have h2 := Nat.mul_le_mul_right L2 h.1.1.2
  have h3 := Nat.mul_le_mul_right L3 h.1.2
  have h4 := Nat.mul_le_mul_right L4 h.2
  omega

theorem BLen.eval_le_normL4 {L1 L2 L3 L4 : ℕ} (hsum : L1 + L2 + L3 ≤ L4) (b : BLen) :
    b.eval L1 L2 L3 L4 ≤ b.normL4.eval L1 L2 L3 L4 := by
  set M := natMaxB b.k1 (natMaxB b.k2 b.k3)
  have hk1 : b.k1 ≤ M := le_natMaxB_left _ _
  have hk2 : b.k2 ≤ M := le_trans (le_natMaxB_left _ _) (le_natMaxB_right _ _)
  have hk3 : b.k3 ≤ M := le_trans (le_natMaxB_right _ _) (le_natMaxB_right _ _)
  have m1 := Nat.mul_le_mul_right L1 hk1
  have m2 := Nat.mul_le_mul_right L2 hk2
  have m3 := Nat.mul_le_mul_right L3 hk3
  have msum : M * L1 + M * L2 + M * L3 ≤ M * L4 := by
    have e : M * L1 + M * L2 + M * L3 = M * (L1 + L2 + L3) := by ring
    rw [e]; exact Nat.mul_le_mul_left M hsum
  simp only [BLen.normL4, BLen.eval, Nat.zero_mul, Nat.add_mul]
  change b.c + b.k1 * L1 + b.k2 * L2 + b.k3 * L3 + b.k4 * L4 ≤
    b.c + 0 + 0 + 0 + (M * L4 + b.k4 * L4)
  omega

theorem BLen.eval_join_left {L1 L2 L3 L4 : ℕ} (hsum : L1 + L2 + L3 ≤ L4) (a b : BLen) :
    a.eval L1 L2 L3 L4 ≤ (a.join b).eval L1 L2 L3 L4 := by
  unfold BLen.join
  rcases h0 : (Nat.beq a.k4 0 && Nat.beq b.k4 0) with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine le_trans (BLen.eval_le_normL4 hsum a) ?_
    simp only [BLen.eval]
    have hc := le_natMaxB_left a.normL4.c b.normL4.c
    have hk := Nat.mul_le_mul_right L4 (le_natMaxB_left a.normL4.k4 b.normL4.k4)
    have h1 : a.normL4.k1 = 0 := rfl
    have h2 : a.normL4.k2 = 0 := rfl
    have h3 : a.normL4.k3 = 0 := rfl
    rw [h1, h2, h3]; omega
  · simp only [↓reduceIte]
    have ha0 : a.k4 = 0 := Nat.eq_of_beq_eq_true ((Bool.and_eq_true _ _).mp h0).1
    simp only [BLen.eval, ha0]
    have h1 := Nat.mul_le_mul_right L1 (le_natMaxB_left a.k1 b.k1)
    have h2 := Nat.mul_le_mul_right L2 (le_natMaxB_left a.k2 b.k2)
    have h3 := Nat.mul_le_mul_right L3 (le_natMaxB_left a.k3 b.k3)
    have hc := le_natMaxB_left a.c b.c
    omega

theorem BLen.eval_join_right {L1 L2 L3 L4 : ℕ} (hsum : L1 + L2 + L3 ≤ L4) (a b : BLen) :
    b.eval L1 L2 L3 L4 ≤ (a.join b).eval L1 L2 L3 L4 := by
  unfold BLen.join
  rcases h0 : (Nat.beq a.k4 0 && Nat.beq b.k4 0) with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine le_trans (BLen.eval_le_normL4 hsum b) ?_
    simp only [BLen.eval]
    have hc := le_natMaxB_right a.normL4.c b.normL4.c
    have hk := Nat.mul_le_mul_right L4 (le_natMaxB_right a.normL4.k4 b.normL4.k4)
    have h1 : b.normL4.k1 = 0 := rfl
    have h2 : b.normL4.k2 = 0 := rfl
    have h3 : b.normL4.k3 = 0 := rfl
    rw [h1, h2, h3]; omega
  · simp only [↓reduceIte]
    have hb0 : b.k4 = 0 := Nat.eq_of_beq_eq_true ((Bool.and_eq_true _ _).mp h0).2
    simp only [BLen.eval, hb0]
    have h1 := Nat.mul_le_mul_right L1 (le_natMaxB_right a.k1 b.k1)
    have h2 := Nat.mul_le_mul_right L2 (le_natMaxB_right a.k2 b.k2)
    have h3 := Nat.mul_le_mul_right L3 (le_natMaxB_right a.k3 b.k3)
    have hc := le_natMaxB_right a.c b.c
    omega

/-- Base-sort byte-length shape (`BLen` on `.pbytes` and `.bytes`, `Unit` on other sorts). -/
@[reducible, expose] def BaseLev : AtomicSort → Type
  | .pbytes _ => BLen
  | .bytes _ => BLen
  | _ => Unit

@[expose] def baseLevConst (b : BLen) : (s : AtomicSort) → BaseLev s
  | .pbytes _ => b
  | .bytes _ => b
  | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 | .fin _ | .pk | .idKey
  | .plain | .pt | .ghostSt | .binSt => ()

@[expose] def baseLevJoin : (s : AtomicSort) → BaseLev s → BaseLev s → BaseLev s
  | .pbytes _, a, b => a.join b
  | .bytes _, a, b => a.join b
  | .pu32, _, _ | .u8, _, _ | .u32, _, _ | .u64, _, _ | .bv128, _, _ | .bv256, _, _
  | .bv512, _, _ | .fin _, _, _ | .pk, _, _ | .idKey, _, _ | .plain, _, _
  | .pt, _, _ | .ghostSt, _, _ | .binSt, _, _ => ()

@[expose] def baseLevNormL4 : (s : AtomicSort) → BaseLev s → BaseLev s
  | .pbytes _, b => b.normL4
  | .bytes _, b => b.normL4
  | .pu32, _ | .u8, _ | .u32, _ | .u64, _ | .bv128, _ | .bv256, _ | .bv512, _
  | .fin _, _ | .pk, _ | .idKey, _ | .plain, _ | .pt, _ | .ghostSt, _ | .binSt, _ => ()

@[expose] def baseLevLeB : (s : AtomicSort) → BaseLev s → BaseLev s → Bool
  | .pbytes _, a, b => a.leB b
  | .bytes _, a, b => a.leB b
  | .pu32, _, _ | .u8, _, _ | .u32, _, _ | .u64, _, _ | .bv128, _, _ | .bv256, _, _
  | .bv512, _, _ | .fin _, _, _ | .pk, _, _ | .idKey, _, _ | .plain, _, _
  | .pt, _, _ | .ghostSt, _, _ | .binSt, _, _ => true

/-- Per-type byte-length shape tree (`BLen` on `.pbytes` and `.bytes`, `Unit` on other leaves). -/
@[reducible, expose] def TyLev : Ty pqAtomicSig → Type
  | .base s => BaseLev s
  | .unit => Unit
  | .bool => Unit
  | .nat => Bool
  | .opt t => TyLev t
  | .prod t u => TyLev t × TyLev u
  | .sum t u => TyLev t × TyLev u
  | .list t => TyLev t
  | .tbl t => TyLev t

@[expose] def tyLevConst (b : BLen) : (t : Ty pqAtomicSig) → TyLev t
  | .base s => baseLevConst b s
  | .unit | .bool => ()
  | .nat => false
  | .opt t => tyLevConst b t
  | .prod t u => (tyLevConst b t, tyLevConst b u)
  | .sum t u => (tyLevConst b t, tyLevConst b u)
  | .list t => tyLevConst b t
  | .tbl t => tyLevConst b t

@[expose] def tyLevJoin : (t : Ty pqAtomicSig) → TyLev t → TyLev t → TyLev t
  | .base s, a, b => baseLevJoin s a b
  | .unit, _, _ | .bool, _, _ => ()
  | .nat, a, b => a && b
  | .opt t, a, b => tyLevJoin t a b
  | .prod t u, a, b => (tyLevJoin t a.1 b.1, tyLevJoin u a.2 b.2)
  | .sum t u, a, b => (tyLevJoin t a.1 b.1, tyLevJoin u a.2 b.2)
  | .list t, a, b => tyLevJoin t a b
  | .tbl t, a, b => tyLevJoin t a b

@[expose] def tyLevNormL4 : (t : Ty pqAtomicSig) → TyLev t → TyLev t
  | .base s, a => baseLevNormL4 s a
  | .unit, _ | .bool, _ => ()
  | .nat, b => b
  | .opt t, a => tyLevNormL4 t a
  | .prod t u, a => (tyLevNormL4 t a.1, tyLevNormL4 u a.2)
  | .sum t u, a => (tyLevNormL4 t a.1, tyLevNormL4 u a.2)
  | .list t, a => tyLevNormL4 t a
  | .tbl t, a => tyLevNormL4 t a

@[expose] def tyLevLeB : (t : Ty pqAtomicSig) → TyLev t → TyLev t → Bool
  | .base s, a, b => baseLevLeB s a b
  | .unit, _, _ | .bool, _, _ => true
  | .nat, a, b => !b || a
  | .opt t, a, b => tyLevLeB t a b
  | .prod t u, a, b => tyLevLeB t a.1 b.1 && tyLevLeB u a.2 b.2
  | .sum t u, a, b => tyLevLeB t a.1 b.1 && tyLevLeB u a.2 b.2
  | .list t, a, b => tyLevLeB t a b
  | .tbl t, a, b => tyLevLeB t a b

/-- Base sorts allowed in `Auth.sig` (fixed-width bitvectors/words + `pbytes` + `bytes`). -/
@[expose] def auSigBaseOk : AtomicSort → Bool
  | .pbytes _ | .bytes _ | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 => true
  | _ => false

/-- Type free of `.list` and `.tbl` (holds on all reached `AtomicPureOp` domains/codomains). -/
@[expose] def auSigFlatTy : Ty pqAtomicSig → Bool
  | .base s => auSigBaseOk s
  | .unit | .bool | .nat => true
  | .opt t => auSigFlatTy t
  | .prod t u | .sum t u => auSigFlatTy t && auSigFlatTy u
  | .list _ | .tbl _ => false

@[expose] def tyNodeCnt : Ty pqAtomicSig → ℕ
  | .base _ | .unit | .bool | .nat | .list _ | .tbl _ => 1
  | .opt t => tyNodeCnt t + 1
  | .prod t u | .sum t u => tyNodeCnt t + tyNodeCnt u + 1

/-- Semantic meaning of `TyLev`: every `.pbytes`/`.bytes` leaf has byte length `≤ b.eval L1 L2 L3 L4`,
and every base sort satisfies `auSigBaseOk`. -/
@[expose] def ValLev (L1 L2 L3 L4 : ℕ) : (t : Ty pqAtomicSig) → TyLev t → t.denote → Prop
  | .base (.pbytes _), b, v => List.length v ≤ b.eval L1 L2 L3 L4
  | .base (.bytes _), b, v => List.length v ≤ b.eval L1 L2 L3 L4
  | .base s, _, _ => auSigBaseOk s = true
  | .unit, _, _ => True
  | .bool, _, _ => True
  | .nat, b, v => b = true → v < 2 ^ 200
  | .opt _, _, none => True
  | .opt t, sh, some x => ValLev L1 L2 L3 L4 t sh x
  | .prod t u, sh, v => ValLev L1 L2 L3 L4 t sh.1 v.1 ∧ ValLev L1 L2 L3 L4 u sh.2 v.2
  | .sum t _, sh, .inl x => ValLev L1 L2 L3 L4 t sh.1 x
  | .sum _ u, sh, .inr y => ValLev L1 L2 L3 L4 u sh.2 y
  | .list t, sh, xs => ∀ x ∈ xs, ValLev L1 L2 L3 L4 t sh x
  | .tbl t, sh, f => ∀ i, ValLev L1 L2 L3 L4 t sh (f i)

/-- Context of `TyLev` shapes. -/
inductive EnvLevShp : List (Ty pqAtomicSig) → Type
  | nil : EnvLevShp []
  | cons {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} :
      TyLev t → EnvLevShp Γ → EnvLevShp (t :: Γ)

@[expose] def EnvLevShp.get : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    EnvLevShp Γ → Var Γ t → TyLev t
  | _, _, .cons s _, .zero => s
  | _, _, .cons _ sh, .succ v => sh.get v

@[expose] def EnvLev (L1 L2 L3 L4 : ℕ) : {Γ : List (Ty pqAtomicSig)} →
    EnvLevShp Γ → Env Γ → Prop
  | [], .nil, .nil => True
  | t :: _, .cons s sh, .cons x ρ => ValLev L1 L2 L3 L4 t s x ∧ EnvLev L1 L2 L3 L4 sh ρ

theorem envLev_get {L1 L2 L3 L4 : ℕ} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (sh : EnvLevShp Γ) (ρ : Env Γ)
      (v : Var Γ t), EnvLev L1 L2 L3 L4 sh ρ → ValLev L1 L2 L3 L4 t (sh.get v) (ρ.get v)
  | _ :: _, _, .cons _ _, .cons _ _, .zero, h => h.1
  | _ :: _, _, .cons _ sh, .cons _ ρ, .succ v, h => envLev_get sh ρ v h.2

theorem valLev_join_left {L1 L2 L3 L4 : ℕ} (hsum : L1 + L2 + L3 ≤ L4) :
    ∀ (t : Ty pqAtomicSig) (a b : TyLev t) {v : t.denote},
      ValLev L1 L2 L3 L4 t a v → ValLev L1 L2 L3 L4 t (tyLevJoin t a b) v
  | .base s, a, b, v, h => by
      cases s <;> first | exact h | exact le_trans h (BLen.eval_join_left hsum a b)
  | .unit, _, _, _, _ | .bool, _, _, _, _ => trivial
  | .nat, a, b, _, h => fun hab => h ((Bool.and_eq_true a b).mp hab).1
  | .opt _, _, _, none, _ => trivial
  | .opt t, a, b, some _, h => valLev_join_left hsum t a b h
  | .prod t u, a, b, _, h => ⟨valLev_join_left hsum t a.1 b.1 h.1, valLev_join_left hsum u a.2 b.2 h.2⟩
  | .sum t _, a, b, .inl _, h => valLev_join_left hsum t a.1 b.1 h
  | .sum _ u, a, b, .inr _, h => valLev_join_left hsum u a.2 b.2 h
  | .list t, a, b, _, h => fun x hx => valLev_join_left hsum t a b (h x hx)
  | .tbl t, a, b, _, h => fun i => valLev_join_left hsum t a b (h i)

theorem valLev_join_right {L1 L2 L3 L4 : ℕ} (hsum : L1 + L2 + L3 ≤ L4) :
    ∀ (t : Ty pqAtomicSig) (a b : TyLev t) {v : t.denote},
      ValLev L1 L2 L3 L4 t b v → ValLev L1 L2 L3 L4 t (tyLevJoin t a b) v
  | .base s, a, b, v, h => by
      cases s <;> first | exact h | exact le_trans h (BLen.eval_join_right hsum a b)
  | .unit, _, _, _, _ | .bool, _, _, _, _ => trivial
  | .nat, a, b, _, h => fun hab => h ((Bool.and_eq_true a b).mp hab).2
  | .opt _, _, _, none, _ => trivial
  | .opt t, a, b, some _, h => valLev_join_right hsum t a b h
  | .prod t u, a, b, _, h => ⟨valLev_join_right hsum t a.1 b.1 h.1, valLev_join_right hsum u a.2 b.2 h.2⟩
  | .sum t _, a, b, .inl _, h => valLev_join_right hsum t a.1 b.1 h
  | .sum _ u, a, b, .inr _, h => valLev_join_right hsum u a.2 b.2 h
  | .list t, a, b, _, h => fun x hx => valLev_join_right hsum t a b (h x hx)
  | .tbl t, a, b, _, h => fun i => valLev_join_right hsum t a b (h i)

theorem valLev_of_leB {L1 L2 L3 L4 : ℕ} :
    ∀ (t : Ty pqAtomicSig) (a b : TyLev t) {v : t.denote},
      tyLevLeB t a b = true → ValLev L1 L2 L3 L4 t a v → ValLev L1 L2 L3 L4 t b v
  | .base s, a, b, v, hle, hv => by
      cases s <;> first | exact hv | exact le_trans hv (BLen.eval_le_of_leB hle L1 L2 L3 L4)
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ => trivial
  | .nat, a, b, _, hle, hv => fun hb => by subst hb; simp [tyLevLeB] at hle; exact hv hle
  | .opt _, _, _, none, _, _ => trivial
  | .opt t, a, b, some _, hle, hv => valLev_of_leB t a b hle hv
  | .prod t u, a, b, _, hle, hv => by
      simp only [tyLevLeB, Bool.and_eq_true] at hle
      exact ⟨valLev_of_leB t a.1 b.1 hle.1 hv.1, valLev_of_leB u a.2 b.2 hle.2 hv.2⟩
  | .sum t _, a, b, .inl _, hle, hv => by
      simp only [tyLevLeB, Bool.and_eq_true] at hle
      exact valLev_of_leB t a.1 b.1 hle.1 hv
  | .sum _ u, a, b, .inr _, hle, hv => by
      simp only [tyLevLeB, Bool.and_eq_true] at hle
      exact valLev_of_leB u a.2 b.2 hle.2 hv
  | .list t, a, b, _, hle, hv => fun x hx => valLev_of_leB t a b hle (hv x hx)
  | .tbl t, a, b, _, hle, hv => fun i => valLev_of_leB t a b hle (hv i)

theorem valLev_normL4 {L1 L2 L3 L4 : ℕ} (hsum : L1 + L2 + L3 ≤ L4) :
    ∀ (t : Ty pqAtomicSig) (sh : TyLev t) {v : t.denote},
      ValLev L1 L2 L3 L4 t sh v → ValLev L1 L2 L3 L4 t (tyLevNormL4 t sh) v
  | .base s, sh, v, hv => by
      cases s <;> first | exact hv | exact le_trans hv (BLen.eval_le_normL4 hsum sh)
  | .unit, _, _, _ | .bool, _, _, _ => trivial
  | .nat, _, _, hv => hv
  | .opt _, _, none, _ => trivial
  | .opt t, sh, some _, hv => valLev_normL4 hsum t sh hv
  | .prod t u, sh, _, hv => ⟨valLev_normL4 hsum t sh.1 hv.1, valLev_normL4 hsum u sh.2 hv.2⟩
  | .sum t _, sh, .inl _, hv => valLev_normL4 hsum t sh.1 hv
  | .sum _ u, sh, .inr _, hv => valLev_normL4 hsum u sh.2 hv
  | .list t, sh, _, hv => fun x hx => valLev_normL4 hsum t sh (hv x hx)
  | .tbl t, sh, _, hv => fun i => valLev_normL4 hsum t sh (hv i)

/-- Global intermediate `BLen` ceiling (`4000000 + 2*L1 + 2*L2 + 2*L3 + 4*L4`). -/
@[expose] def BLen.okCap (b : BLen) : Bool :=
  Nat.ble b.c 4000000 && Nat.ble (natMaxB b.k1 (natMaxB b.k2 b.k3) + b.k4) 3

theorem BLen.okCap_to_leB {b : BLen} (h : b.okCap = true) :
    b.leB ⟨4000000, 3, 3, 3, 3⟩ = true := by
  simp only [BLen.okCap, BLen.leB, Bool.and_eq_true, Nat.ble_eq] at h ⊢
  have hM : natMaxB b.k1 (natMaxB b.k2 b.k3) ≤ 3 := by omega
  have h1 : b.k1 ≤ 3 := le_trans (le_natMaxB_left b.k1 (natMaxB b.k2 b.k3)) hM
  have h23 : natMaxB b.k2 b.k3 ≤ 3 := le_trans (le_natMaxB_right b.k1 (natMaxB b.k2 b.k3)) hM
  have h2 : b.k2 ≤ 3 := le_trans (le_natMaxB_left b.k2 b.k3) h23
  have h3 : b.k3 ≤ 3 := le_trans (le_natMaxB_right b.k2 b.k3) h23
  exact ⟨⟨⟨⟨h.1, h1⟩, h2⟩, h3⟩, by omega⟩

@[expose] def baseLevCapOk : (s : AtomicSort) → BaseLev s → Bool
  | .pbytes _, b => b.okCap
  | .bytes _, b => b.okCap
  | .pu32, _ | .u8, _ | .u32, _ | .u64, _ | .bv128, _ | .bv256, _ | .bv512, _
  | .fin _, _ | .pk, _ | .idKey, _ | .plain, _ | .pt, _ | .ghostSt, _ | .binSt, _ => true

@[expose] def tyLevCapOk : (t : Ty pqAtomicSig) → TyLev t → Bool
  | .base s, b => baseLevCapOk s b
  | .unit, _ | .bool, _ | .nat, _ => true
  | .opt t, a => tyLevCapOk t a
  | .prod t u, a => tyLevCapOk t a.1 && tyLevCapOk u a.2
  | .sum t u, a => tyLevCapOk t a.1 && tyLevCapOk u a.2
  | .list t, a => tyLevCapOk t a
  | .tbl t, a => tyLevCapOk t a

@[expose] def envLevCapOk : {Γ : List (Ty pqAtomicSig)} → EnvLevShp Γ → Bool
  | [], .nil => true
  | t :: _, .cons s sh => tyLevCapOk t s && envLevCapOk sh

/-- Operator byte-shape transfer (`none` rejects unreached composite/wire ops or oversized blobs). -/
@[expose] def evalOpLevRaw : (o : AtomicPureOp) → TyLev (pqAtomicOps.dom o) →
    Option (TyLev (pqAtomicOps.cod o))
  | .pbytesLit _ v, _ => some (.const v.length)
  | .bytesLit _ v, _ => some (.const v.length)
  | .pbytesCat _ _, s => some (s.1.add s.2)
  | .bytesCat _ _, s => some (s.1.add s.2)
  | .pbytesCons _ _, a => some (a.inc 1)
  | .bytesCons _ _, a => some (a.inc 1)
  | .pbytesWiden _ _, a => some a
  | .bytesWiden _ _, a => some a
  | .pbytesTakeK _ k, _ => some (.const k)
  | .bytesTakeK _ k, _ => some (.const k)
  | .pbytesTake _, s => some s.2
  | .bytesTake _, s => some s.2
  | .pbytesDrop _, s => some s.2
  | .bytesDrop _, s => some s.2
  | .pbytesToBytes _, a => some a
  | .bytesToPbytes _, a => some a
  | .bv256ToPbytes32, _ => some (.const 32)
  | .bv256ToBytes32, _ => some (.const 32)
  | .u32BeBytes, _ => some (.const 4)
  | .u64LeBytes, _ => some (.const 8)
  | .bv128ToBytes16, _ => some (.const 16)
  | .bv512ToBytes64, _ => some (.const 64)
  | .bv512ToPbytes64, _ => some (.const 64)
  | .pbVarint, b => if b then some (.const 201) else none
  | .pbytesLen _, b => if b.okCap then some true else none
  | .bytesLen _, b => if b.okCap then some true else none
  | .pu32ToNat, _ | .u8ToNat, _ | .u32ToNat, _ => some true
  | .pbytesEq _ _, _ | .bytesEq _ _, _ | .bytesLtOp _ _, _
  | .pu32Lit _, _ | .pu32OfNat, _ | .pu32Eq, _ | .pu32ToU32, _ | .u32ToPu32, _
  | .u8Lit _, _ | .u8OfNat, _ | .u8Eq, _ | .u8Lt, _
  | .u32Lit _, _ | .u32OfNat, _ | .u32Eq, _ | .u32Lt, _ | .u32Add, _ | .u32Sub, _
  | .u64Lit _, _ | .u64OfNat, _ | .u64Eq, _ | .u64Lt, _ | .u64Add, _ | .u64Sub, _ | .u64Trunc8, _
  | .bytesToU64Le, _
  | .bv128Lit _, _ | .bv128Eq, _ | .bv128Xor, _ | .bytesToBv128, _
  | .bv256Lit _, _ | .bv256Eq, _ | .pbytesToBv256, _ | .bytesToBv256, _
  | .bv512Lit _, _ => some ()
  | _, _ => none

@[expose] def evalOpLev (o : AtomicPureOp) (s : TyLev (pqAtomicOps.dom o)) :
    Option (TyLev (pqAtomicOps.cod o)) :=
  match evalOpLevRaw o s with
  | some s' => if tyLevCapOk (pqAtomicOps.cod o) s' then some s' else none
  | none => none

theorem evalOpLev_unfold {o : AtomicPureOp} {s : TyLev (pqAtomicOps.dom o)}
    {s' : TyLev (pqAtomicOps.cod o)} (h : evalOpLev o s = some s') :
    evalOpLevRaw o s = some s' ∧ tyLevCapOk (pqAtomicOps.cod o) s' = true := by
  dsimp only [evalOpLev] at h
  rcases hr : evalOpLevRaw o s with _ | r <;> simp [hr] at h
  exact ⟨h.2 ▸ rfl, h.2 ▸ h.1⟩

theorem evalOpLev_flat {o : AtomicPureOp} {s : TyLev (pqAtomicOps.dom o)}
    {s' : TyLev (pqAtomicOps.cod o)} (h : evalOpLev o s = some s') :
    auSigFlatTy (pqAtomicOps.dom o) = true ∧ auSigFlatTy (pqAtomicOps.cod o) = true ∧
      tyNodeCnt (pqAtomicOps.dom o) ≤ 8 ∧ tyNodeCnt (pqAtomicOps.cod o) ≤ 8 := by
  have ⟨hr, _⟩ := evalOpLev_unfold h
  cases o <;>
    first
    | (solve | cases hr)
    | (dsimp [auSigFlatTy, auSigBaseOk, tyNodeCnt, pqAtomicOps, atomicPureOps, AtomicPureOp.dom,
         AtomicPureOp.cod, PB, ReductionDsl.B, ReductionDsl.PU32, ReductionDsl.U8, ReductionDsl.U32,
         ReductionDsl.U64, ReductionDsl.BV128, ReductionDsl.BV256, ReductionDsl.BV512]; decide)

theorem evalOpLev_sound {L1 L2 L3 L4 : ℕ} (hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194) (o : AtomicPureOp)
    (s : TyLev (pqAtomicOps.dom o)) {s' : TyLev (pqAtomicOps.cod o)}
    (ho0 : evalOpLev o s = some s') (v : (pqAtomicOps.dom o).denote)
    (hv : ValLev L1 L2 L3 L4 (pqAtomicOps.dom o) s v) :
    ValLev L1 L2 L3 L4 (pqAtomicOps.cod o) s' (pqAtomicOps.eval o v) := by
  have ⟨ho, _⟩ := evalOpLev_unfold ho0
  cases o
  case pbytesLit w x =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, PB]
    rw [BLen.eval_const]
  case bytesLit w x =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval,
      ReductionDsl.B]
    rw [BLen.eval_const]
  case pbytesCat m n =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
      AtomicPureOp.eval, PB] at hv ⊢
    rw [List.length_append, BLen.eval_add]
    exact Nat.add_le_add hv.1 hv.2
  case bytesCat m n =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
      AtomicPureOp.eval, ReductionDsl.B] at hv ⊢
    rw [List.length_append, BLen.eval_add]
    exact Nat.add_le_add hv.1 hv.2
  case pbytesCons b w =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
      AtomicPureOp.eval, PB] at hv ⊢
    rw [List.length_cons, BLen.eval_inc]
    exact Nat.add_le_add_right hv 1
  case bytesCons b w =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
      AtomicPureOp.eval, ReductionDsl.B] at hv ⊢
    rw [List.length_cons, BLen.eval_inc]
    exact Nat.add_le_add_right hv 1
  case pbytesWiden w d => cases ho; exact hv
  case bytesWiden w d => cases ho; exact hv
  case pbytesTakeK w k =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, PB]
    rw [BLen.eval_const]; exact List.length_take_le _ _
  case bytesTakeK w k =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval,
      ReductionDsl.B]
    rw [BLen.eval_const]; exact List.length_take_le _ _
  case pbytesTake w =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
      AtomicPureOp.eval, PB] at hv ⊢
    exact le_trans (List.length_take_le' v.1 v.2) hv.2
  case bytesTake w =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
      AtomicPureOp.eval, ReductionDsl.B] at hv ⊢
    exact le_trans (List.length_take_le' v.1 v.2) hv.2
  case pbytesDrop w =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
      AtomicPureOp.eval, PB] at hv ⊢
    simp only [List.length_drop]; exact le_trans (Nat.sub_le _ _) hv.2
  case bytesDrop w =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
      AtomicPureOp.eval, ReductionDsl.B] at hv ⊢
    simp only [List.length_drop]; exact le_trans (Nat.sub_le _ _) hv.2
  case pbytesToBytes w =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
      AtomicPureOp.eval, PB, ReductionDsl.B] at hv ⊢
    simpa [CryptoVerification.E2E.ofU8, CryptoVerification.E2E.toU8] using hv
  case bytesToPbytes w =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
      AtomicPureOp.eval, PB, ReductionDsl.B] at hv ⊢
    simpa [CryptoVerification.E2E.ofU8, CryptoVerification.E2E.toU8] using hv
  case bv256ToPbytes32 =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, PB]
    rw [BLen.eval_const]
    simp [SignalPqxdh.word256ToBytes]
  case bv256ToBytes32 =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval,
      ReductionDsl.B]
    rw [BLen.eval_const]
    simp [SignalPqxdh.word256ToBytes]
  case u32BeBytes =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval,
      ReductionDsl.B, CryptoGames.HMAC.toBEBytes]
    rw [BLen.eval_const]; simp
  case u64LeBytes =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval,
      ReductionDsl.B]
    rw [BLen.eval_const]; simp [ReductionDsl.toLEBytes]
  case bv128ToBytes16 =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval,
      ReductionDsl.B, ReductionDsl.toLEBytes, CryptoVerification.LibsignalAesCbc.toLEBytes]
    rw [BLen.eval_const]; simp
  case bv512ToBytes64 =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval,
      ReductionDsl.B, CryptoVerification.LibsignalSpqrV1.coinBytes, ReductionDsl.toLEBytes,
      CryptoVerification.LibsignalAesCbc.toLEBytes]
    rw [BLen.eval_const]; simp
  case bv512ToPbytes64 =>
    cases ho
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, PB,
      CryptoVerification.LibsignalSpqrV1.coinBytes, ReductionDsl.toLEBytes,
      CryptoVerification.LibsignalAesCbc.toLEBytes]
    rw [BLen.eval_const]; simp
  case pbVarint =>
    dsimp only [evalOpLevRaw] at ho
    rcases hs : (s : Bool) with _ | _ <;> simp [hs] at ho
    subst ho
    have hlt : (v : ℕ) < 2 ^ 200 := hv hs
    have hbits : bits (v : ℕ) ≤ 200 :=
      Computational.Proofs.WordRAM.Compile.CodeSizeReq.bits_le_of_lt_two_pow
        (by decide : 0 < 200) hlt
    have hlen := Computational.Proofs.ReductionDsl.AtomicSizeHonest.pbVarint_length_le_bits (v : ℕ)
    dsimp only [ValLev, pqAtomicOps, atomicPureOps, AtomicPureOp.cod, AtomicPureOp.eval, PB]
    rw [BLen.eval_const]; exact le_trans hlen (Nat.add_le_add_right hbits 1)
  case pbytesLen w =>
    dsimp only [evalOpLevRaw] at ho
    rcases hcap : s.okCap with _ | _ <;> simp [hcap] at ho
    subst ho; intro _
    have hle := le_trans hv (BLen.eval_le_of_leB (BLen.okCap_to_leB hcap) L1 L2 L3 L4)
    simp only [BLen.eval] at hle
    change List.length v < 2 ^ 200; omega
  case bytesLen w =>
    dsimp only [evalOpLevRaw] at ho
    rcases hcap : s.okCap with _ | _ <;> simp [hcap] at ho
    subst ho; intro _
    have hle := le_trans hv (BLen.eval_le_of_leB (BLen.okCap_to_leB hcap) L1 L2 L3 L4)
    simp only [BLen.eval] at hle
    change List.length v < 2 ^ 200; omega
  case pu32ToNat =>
    cases ho; intro _
    exact lt_trans (v : UInt32).toBitVec.isLt (by decide : 4294967296 < 2 ^ 200)
  case u8ToNat =>
    cases ho; intro _
    exact lt_trans (v : BitVec 8).isLt (by decide : 256 < 2 ^ 200)
  case u32ToNat =>
    cases ho; intro _
    exact lt_trans (v : BitVec 32).isLt (by decide : 4294967296 < 2 ^ 200)
  all_goals
    simp [evalOpLevRaw] at ho
    try simp [ValLev, auSigBaseOk, pqAtomicOps, atomicPureOps, AtomicPureOp.cod,
      ReductionDsl.PU32, ReductionDsl.U8, ReductionDsl.U32, ReductionDsl.U64,
      ReductionDsl.BV128, ReductionDsl.BV256, ReductionDsl.BV512]

/-- Symbolic-free expression byte-shape evaluator (`2`-step fixed point on `foldrB`). -/
@[expose] def evalExprLev : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    EnvLevShp Γ → Expr pqAtomicOps Γ t → Option (TyLev t)
  | _, _, sh, .var v => some (sh.get v)
  | _, _, _, .unit | _, _, _, .bool _ => some ()
  | _, _, _, .nat _ => some false
  | _, .opt t, _, .none => some (tyLevConst (.const 0) t)
  | _, .list t, _, .nil => some (tyLevConst (.const 0) t)
  | _, _, sh, .add a b | _, _, sh, .sub a b =>
      match evalExprLev sh a, evalExprLev sh b with
      | some _, some _ => some false
      | _, _ => none
  | _, _, sh, .lt a b | _, _, sh, .eqN a b | _, _, sh, .and a b =>
      match evalExprLev sh a, evalExprLev sh b with
      | some _, some _ => some ()
      | _, _ => none
  | _, _, sh, .mulK _ a | _, _, sh, .divK _ a | _, _, sh, .modK _ a | _, _, sh, .len a =>
      match evalExprLev sh a with
      | some _ => some false
      | none => none
  | _, _, sh, .not a =>
      match evalExprLev sh a with
      | some _ => some ()
      | none => none
  | _, _, sh, .pair a b =>
      match evalExprLev sh a, evalExprLev sh b with
      | some sa, some sb => some (sa, sb)
      | _, _ => none
  | _, _, sh, .fst a =>
      match evalExprLev sh a with
      | some s => some s.1
      | none => none
  | _, _, sh, .snd a =>
      match evalExprLev sh a with
      | some s => some s.2
      | none => none
  | _, .sum _ u, sh, .inl a =>
      match evalExprLev sh a with
      | some sa => some (sa, tyLevConst (.const 0) u)
      | none => none
  | _, .sum t _, sh, .inr b =>
      match evalExprLev sh b with
      | some sb => some (tyLevConst (.const 0) t, sb)
      | none => none
  | _, _, sh, .some (t := t0) a =>
      match evalExprLev sh a with
      | some sa => some (sa : TyLev (.opt t0))
      | none => none
  | _, t, sh, .ite c a b =>
      match evalExprLev sh c, evalExprLev sh a, evalExprLev sh b with
      | some _, some sa, some sb => some (tyLevJoin t sa sb)
      | _, _, _ => none
  | _, t, sh, .caseOpt (t := t0) e n s =>
      match evalExprLev sh e with
      | some se =>
          match evalExprLev sh n, evalExprLev (EnvLevShp.cons (t := t0) se sh) s with
          | some sn, some ss => some (tyLevJoin t sn ss)
          | _, _ => none
      | none => none
  | _, t, sh, .caseSum e l r =>
      match evalExprLev sh e with
      | some se =>
          match evalExprLev (.cons se.1 sh) l, evalExprLev (.cons se.2 sh) r with
          | some sl, some sr => some (tyLevJoin t sl sr)
          | _, _ => none
      | none => none
  | _, _, sh, .letE e b =>
      match evalExprLev sh e with
      | some se => evalExprLev (.cons se sh) b
      | none => none
  | _, _, sh, .op o a =>
      match evalExprLev sh a with
      | some sa => evalOpLev o sa
      | none => none
  | _, .list t, sh, .cons x l =>
      match evalExprLev sh x, evalExprLev sh l with
      | some sx, some sl =>
          let sx' := tyLevNormL4 t sx
          if tyLevCapOk t sx' then some (tyLevJoin t sx' sl) else none
      | _, _ => none
  | _, _, sh, .take n l =>
      match evalExprLev sh n, evalExprLev sh l with
      | some _, some sl => some sl
      | _, _ => none
  | _, .list t, sh, .appendL _ a b =>
      match evalExprLev sh a, evalExprLev sh b with
      | some sa, some sb => some (tyLevJoin t sa sb)
      | _, _ => none
  | _, _, sh, .findB (t := t0) _ l p =>
      match evalExprLev sh l with
      | some sl =>
          match evalExprLev (EnvLevShp.cons (t := t0) sl sh) p with
          | some _ => some (sl : TyLev (.opt t0))
          | none => none
      | none => none
  | _, _, sh, .anyB (t := t0) _ l p =>
      match evalExprLev sh l with
      | some sl =>
          match evalExprLev (EnvLevShp.cons (t := t0) sl sh) p with
          | some _ => some ()
          | none => none
      | none => none
  | _, _, sh, .mapB (t := t0) (u := u0) _ l f =>
      match evalExprLev sh l with
      | some sl =>
          match evalExprLev (EnvLevShp.cons (t := t0) sl sh) f with
          | some sf => some (sf : TyLev (.list u0))
          | none => none
      | none => none
  | _, t, sh, .foldrB (t := t0) _ l z f =>
      match evalExprLev sh l, evalExprLev sh z with
      | some sl, some sz =>
          match evalExprLev (EnvLevShp.cons (t := t0) sl (.cons sz sh)) f with
          | some s1 =>
              let inv := tyLevJoin t sz s1
              match evalExprLev (EnvLevShp.cons (t := t0) sl (.cons inv sh)) f with
              | some s2 => if tyLevLeB t s2 inv then some inv else none
              | none => none
          | none => none
      | _, _ => none
  | _, _, sh, .tconst (t := t0) a =>
      match evalExprLev sh a with
      | some sa => some (sa : TyLev (.tbl t0))
      | none => none
  | _, _, sh, .tget m i =>
      match evalExprLev sh m, evalExprLev sh i with
      | some sm, some _ => some sm
      | _, _ => none
  | _, .tbl t, sh, .tset m i a =>
      match evalExprLev sh m, evalExprLev sh i, evalExprLev sh a with
      | some sm, some _, some sa => some (tyLevJoin t sm sa)
      | _, _, _ => none

theorem evalExprLev_sound {L1 L2 L3 L4 : ℕ} (hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194)
    (hsum : L1 + L2 + L3 ≤ L4) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
      (sh : EnvLevShp Γ) {s : TyLev t} (ρ : Env Γ),
      evalExprLev sh e = some s → EnvLev L1 L2 L3 L4 sh ρ →
        ValLev L1 L2 L3 L4 t s (e.eval ρ) := by
  intro Γ t e
  induction e with
  | var v => intro sh s ρ he hρ; injection he with he; subst he; exact envLev_get sh ρ v hρ
  | unit | bool _ | none => intro _ _ _ _ _; trivial
  | nat _ =>
      intro _ s _ he _; injection he with he; subst he; intro h; cases h
  | nil => intro _ _ _ _ _ _ hx; nomatch hx
  | add a b _ _ | sub a b _ _ =>
      intro sh s _ he _
      dsimp only [evalExprLev] at he
      rcases ha : evalExprLev sh a with _ | _
      · rw [ha] at he; cases he
      · rcases hb : evalExprLev sh b with _ | _
        · rw [ha, hb] at he; cases he
        · rw [ha, hb] at he; injection he with he; subst he; intro h; cases h
  | lt _ _ _ _ | eqN _ _ _ _ | and _ _ _ _ =>
      intro _ _ _ _ _; trivial
  | mulK _ a _ | divK _ a _ | modK _ a _ | len a _ =>
      intro sh s _ he _
      dsimp only [evalExprLev] at he
      rcases ha : evalExprLev sh a with _ | _
      · rw [ha] at he; cases he
      · rw [ha] at he; injection he with he; subst he; intro h; cases h
  | not _ _ =>
      intro _ _ _ _ _; trivial
  | pair a b iha ihb =>
      intro sh s ρ he hρ
      dsimp only [evalExprLev] at he
      rcases ha : evalExprLev sh a with _ | sa
      · rw [ha] at he; cases he
      · rcases hb : evalExprLev sh b with _ | sb
        · rw [ha, hb] at he; cases he
        · rw [ha, hb] at he; injection he with he; subst he
          exact ⟨iha sh ρ ha hρ, ihb sh ρ hb hρ⟩
  | fst a iha =>
      intro sh s ρ he hρ
      dsimp only [evalExprLev] at he
      rcases ha : evalExprLev sh a with _ | sa
      · rw [ha] at he; cases he
      · rw [ha] at he; injection he with he; subst he
        exact (iha sh ρ ha hρ).1
  | snd a iha =>
      intro sh s ρ he hρ
      dsimp only [evalExprLev] at he
      rcases ha : evalExprLev sh a with _ | sa
      · rw [ha] at he; cases he
      · rw [ha] at he; injection he with he; subst he
        exact (iha sh ρ ha hρ).2
  | inl a iha =>
      intro sh s ρ he hρ
      dsimp only [evalExprLev] at he
      rcases ha : evalExprLev sh a with _ | sa
      · rw [ha] at he; cases he
      · rw [ha] at he; injection he with he; subst he
        exact iha sh ρ ha hρ
  | inr b ihb =>
      intro sh s ρ he hρ
      dsimp only [evalExprLev] at he
      rcases hb : evalExprLev sh b with _ | sb
      · rw [hb] at he; cases he
      · rw [hb] at he; injection he with he; subst he
        exact ihb sh ρ hb hρ
  | some a iha =>
      intro sh s ρ he hρ
      dsimp only [evalExprLev] at he
      rcases ha : evalExprLev sh a with _ | sa
      · rw [ha] at he; cases he
      · rw [ha] at he; injection he with he; subst he
        exact iha sh ρ ha hρ
  | ite c a b _ iha ihb =>
      intro sh s ρ he hρ
      dsimp only [evalExprLev] at he
      rcases hc : evalExprLev sh c with _ | sc
      · rw [hc] at he; cases he
      · rcases ha : evalExprLev sh a with _ | sa
        · rw [hc, ha] at he; cases he
        · rcases hb : evalExprLev sh b with _ | sb
          · rw [hc, ha, hb] at he; cases he
          · rw [hc, ha, hb] at he; injection he with he; subst he
            simp only [Expr.eval]
            split
            · exact valLev_join_left hsum _ sa sb (iha sh ρ ha hρ)
            · exact valLev_join_right hsum _ sa sb (ihb sh ρ hb hρ)
  | @caseOpt _ t0 _ e n s0 ihe ihn ihs =>
      intro sh s ρ he hρ
      dsimp only [evalExprLev] at he
      rcases he0 : evalExprLev sh e with _ | se
      · rw [he0] at he; cases he
      · rw [he0] at he; dsimp only at he
        rcases hn : evalExprLev sh n with _ | sn
        · rw [hn] at he; cases he
        · rcases hs : evalExprLev (EnvLevShp.cons (t := t0) se sh) s0 with _ | ss
          · rw [hn, hs] at he; cases he
          · rw [hn, hs] at he; injection he with he; subst he
            have hve := ihe sh ρ he0 hρ
            simp only [Expr.eval]
            rcases hx : e.eval ρ with _ | x
            · exact valLev_join_left hsum _ sn ss (ihn sh ρ hn hρ)
            · rw [hx] at hve
              exact valLev_join_right hsum _ sn ss
                (ihs (EnvLevShp.cons (t := t0) se sh) (.cons x ρ) hs ⟨hve, hρ⟩)
  | caseSum e l r ihe ihl ihr =>
      intro sh s ρ he hρ
      dsimp only [evalExprLev] at he
      rcases he0 : evalExprLev sh e with _ | se
      · rw [he0] at he; cases he
      · rw [he0] at he; dsimp only at he
        rcases hl : evalExprLev (.cons se.1 sh) l with _ | sl
        · rw [hl] at he; cases he
        · rcases hr : evalExprLev (.cons se.2 sh) r with _ | sr
          · rw [hl, hr] at he; cases he
          · rw [hl, hr] at he; injection he with he; subst he
            have hve := ihe sh ρ he0 hρ
            simp only [Expr.eval]
            rcases hx : e.eval ρ with x | y
            · rw [hx] at hve
              exact valLev_join_left hsum _ sl sr (ihl (.cons se.1 sh) (.cons x ρ) hl ⟨hve, hρ⟩)
            · rw [hx] at hve
              exact valLev_join_right hsum _ sl sr (ihr (.cons se.2 sh) (.cons y ρ) hr ⟨hve, hρ⟩)
  | letE e b ihe ihb =>
      intro sh s ρ he hρ
      dsimp only [evalExprLev] at he
      rcases he0 : evalExprLev sh e with _ | se
      · rw [he0] at he; cases he
      · rw [he0] at he
        exact ihb (.cons se sh) (.cons (e.eval ρ) ρ) he ⟨ihe sh ρ he0 hρ, hρ⟩
  | op o a iha =>
      intro sh s ρ he hρ
      dsimp only [evalExprLev] at he
      rcases ha : evalExprLev sh a with _ | sa
      · rw [ha] at he; cases he
      · rw [ha] at he
        exact evalOpLev_sound hL200 o sa he (a.eval ρ) (iha sh ρ ha hρ)
  | @cons _ t0 x l ihx ihl =>
      intro sh s ρ he hρ
      dsimp only [evalExprLev] at he
      rcases hx : evalExprLev sh x with _ | sx
      · rw [hx] at he; cases he
      · rcases hl : evalExprLev sh l with _ | sl
        · rw [hx, hl] at he; cases he
        · rw [hx, hl] at he; dsimp only at he
          rcases hcx : tyLevCapOk t0 (tyLevNormL4 t0 sx) with _ | _
          · rw [hcx] at he; cases he
          · rw [hcx] at he; injection he with he; subst he
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact valLev_join_left hsum t0 (tyLevNormL4 t0 sx) sl
                (valLev_normL4 hsum t0 sx (ihx sh ρ hx hρ))
            · exact valLev_join_right hsum t0 (tyLevNormL4 t0 sx) sl (ihl sh ρ hl hρ y hy')
  | take n l _ ihl =>
      intro sh s ρ he hρ
      dsimp only [evalExprLev] at he
      rcases hn : evalExprLev sh n with _ | sn
      · rw [hn] at he; cases he
      · rcases hl : evalExprLev sh l with _ | sl
        · rw [hn, hl] at he; cases he
        · rw [hn, hl] at he; injection he with he; subst he
          intro y hy
          exact ihl sh ρ hl hρ y (List.mem_of_mem_take hy)
  | @appendL _ t0 K a b iha ihb =>
      intro sh s ρ he hρ
      dsimp only [evalExprLev] at he
      rcases ha : evalExprLev sh a with _ | sa
      · rw [ha] at he; cases he
      · rcases hb : evalExprLev sh b with _ | sb
        · rw [ha, hb] at he; cases he
        · rw [ha, hb] at he; injection he with he; subst he
          intro y hy
          rcases List.mem_append.mp (List.mem_of_mem_take hy) with hy' | hy'
          · exact valLev_join_left hsum t0 sa sb (iha sh ρ ha hρ y hy')
          · exact valLev_join_right hsum t0 sa sb (ihb sh ρ hb hρ y hy')
  | @findB _ t0 K l p ihl _ =>
      intro sh s ρ he hρ
      dsimp only [evalExprLev] at he
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at he; cases he
      · rw [hl] at he; dsimp only at he
        rcases hp : evalExprLev (EnvLevShp.cons (t := t0) sl sh) p with _ | sp
        · rw [hp] at he; cases he
        · rw [hp] at he; injection he with he; subst he
          have hvl := ihl sh ρ hl hρ
          simp only [Expr.eval]
          rcases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | v
          · trivial
          · exact hvl v (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  | @anyB _ t0 K l p _ _ =>
      intro _ _ _ _ _; trivial
  | @mapB _ t0 u0 K l f ihl ihf =>
      intro sh s ρ he hρ
      dsimp only [evalExprLev] at he
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at he; cases he
      · rw [hl] at he; dsimp only at he
        rcases hf : evalExprLev (EnvLevShp.cons (t := t0) sl sh) f with _ | sf
        · rw [hf] at he; cases he
        · rw [hf] at he; injection he with he; subst he
          have hvl := ihl sh ρ hl hρ
          intro y hy
          dsimp only [Expr.eval] at hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact ihf (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) hf
            ⟨hvl x (List.mem_of_mem_take hx), hρ⟩
  | @foldrB _ t0 u0 K l z f ihl ihz ihf =>
      intro sh s ρ he hρ
      dsimp only [evalExprLev] at he
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at he; cases he
      · rcases hz : evalExprLev sh z with _ | sz
        · rw [hl, hz] at he; cases he
        · rw [hl, hz] at he; dsimp only at he
          rcases hf1 : evalExprLev (EnvLevShp.cons (t := t0) sl (.cons sz sh)) f with _ | s1
          · rw [hf1] at he; cases he
          · rw [hf1] at he; dsimp only at he
            set inv := tyLevJoin u0 sz s1
            rcases hf2 : evalExprLev (EnvLevShp.cons (t := t0) sl (.cons inv sh)) f with _ | s2
            · rw [hf2] at he; cases he
            · rw [hf2] at he; dsimp only at he
              rcases hle : tyLevLeB u0 s2 inv with _ | _
              · rw [hle] at he; cases he
              · rw [hle] at he; injection he with he; subst he
                have hvl := ihl sh ρ hl hρ
                have hvz : ValLev L1 L2 L3 L4 u0 inv (z.eval ρ) :=
                  valLev_join_left hsum u0 sz s1 (ihz sh ρ hz hρ)
                suffices ∀ ys : List _,
                    (∀ x ∈ ys, ValLev L1 L2 L3 L4 t0 (sl : TyLev t0) x) →
                    ValLev L1 L2 L3 L4 u0 inv
                      (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) by
                  exact this ((l.eval ρ).take K) (fun x hx => hvl x (List.mem_of_mem_take hx))
                intro ys hys
                induction ys with
                | nil => exact hvz
                | cons y ys ih =>
                  have hacc := ih (fun x hx => hys x (List.mem_cons_of_mem y hx))
                  have hy := hys y List.mem_cons_self
                  exact valLev_of_leB u0 s2 inv hle
                    (ihf (EnvLevShp.cons (t := t0) sl (.cons inv sh)) (.cons y (.cons _ ρ))
                      hf2 ⟨hy, hacc, hρ⟩)
  | tconst a iha =>
      intro sh s ρ he hρ
      dsimp only [evalExprLev] at he
      rcases ha : evalExprLev sh a with _ | sa
      · rw [ha] at he; cases he
      · rw [ha] at he; injection he with he; subst he
        intro _; exact iha sh ρ ha hρ
  | tget m i ihm _ =>
      intro sh s ρ he hρ
      dsimp only [evalExprLev] at he
      rcases hm : evalExprLev sh m with _ | sm
      · rw [hm] at he; cases he
      · rcases hi : evalExprLev sh i with _ | si
        · rw [hm, hi] at he; cases he
        · rw [hm, hi] at he; injection he with he; subst he
          exact ihm sh ρ hm hρ _
  | @tset _ t0 m i a ihm _ iha =>
      intro sh s ρ he hρ
      dsimp only [evalExprLev] at he
      rcases hm : evalExprLev sh m with _ | sm
      · rw [hm] at he; cases he
      · rcases hi : evalExprLev sh i with _ | si
        · rw [hm, hi] at he; cases he
        · rcases ha : evalExprLev sh a with _ | sa
          · rw [hm, hi, ha] at he; cases he
          · rw [hm, hi, ha] at he; injection he with he; subst he
            intro j; simp only [Expr.eval]
            split
            · exact valLev_join_right hsum t0 sm sa (iha sh ρ ha hρ)
            · exact valLev_join_left hsum t0 sm sa (ihm sh ρ hm hρ j)

/-- Output `TyLev` byte-cap of `pqAuthSigAndDdhIface` oracle answers (`spqrSendCap` on
`spqrInitSend`, `932068` on `spqrInitRecv` / `aeadEnc` / `aeadDec`, and `14564` on fixed tags). -/
@[expose] def queryOutLevCap (spqrSendCap : ℕ) : pqAuthSigAndDdhIface.Tag → ℕ
  | .inl (.inr (.spqrInitSend _ _)) => spqrSendCap
  | .inl (.inr (.spqrInitRecv _ _)) | .inl (.inr (.aeadEnc _ _ _))
  | .inl (.inr (.aeadDec _ _ _)) => 932068
  | .inl (.inl .kemKeyGen) | .inl (.inl .kemEncaps) => 29128
  | _ => 14564

@[expose] def queryOutLev (spqrSendCap : ℕ) (g : pqAuthSigAndDdhIface.Tag) :
    TyLev (pqAuthSigAndDdhIface.cod g) :=
  tyLevConst (.const (queryOutLevCap spqrSendCap g)) (pqAuthSigAndDdhIface.cod g)

/-- Query-argument `BLen` checker:
* Always checks `AuthSpqrKeyGuard` (`≤ 32`B on `spqrInitSend` `(k, r)` and `spqrInitRecv` `k`),
  and that all variable-width query arguments have `normL4` bounded by `(1000000, 0, 0, 0, 2)`
  (giving `AuthSigDdhArgLen (1000000 + 2 * L4)` at all `n`), plus `pt`/`ct`/`spqrRecv msg` `normL4`
  bounded by `(0, 0, 0, 0, 1)` (giving `AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)` whenever
  `L4 ≤ 2 ^ 17`).
* When `tight = true`, ALSO checks `mk.leB ⟨16384, 0, 0, 0, 0⟩` and `ad.normL4.leB ⟨65000, 0, 0, 0, 1⟩`
  on `aeadEnc` and `aeadDec` (giving `AuSigShortDom` whenever `L1 + L2 + L3 ≤ L4 ≤ 2 ^ 17`). -/
@[expose] def qArgLevChk (tight : Bool) :
    (g : pqAuthSigAndDdhIface.Tag) → TyLev (pqAuthSigAndDdhIface.dom g) → Bool
  | .inl (.inl (.sigSign _)), (_, (bm, _)) => bm.normL4.leB ⟨1000000, 0, 0, 0, 2⟩
  | .inl (.inl (.sigVerify _)), (_, (bm, _)) => bm.normL4.leB ⟨1000000, 0, 0, 0, 2⟩
  | .inl (.inl (.hkdfDerive96 _)), bm => bm.normL4.leB ⟨1000000, 0, 0, 0, 2⟩
  | .inl (.inl _), _ => true
  | .inl (.inr (.spqrInitSend _ _)), (bk, br) =>
      bk.leB (.const 32) && br.leB (.const 32)
  | .inl (.inr (.spqrInitRecv _ _)), (bk, bm) =>
      bk.leB (.const 32) && bm.normL4.leB ⟨0, 0, 0, 0, 1⟩
  | .inl (.inr (.deriveMsgKeys _)), (_, bs) =>
      bs.normL4.leB ⟨1000000, 0, 0, 0, 2⟩
  | .inl (.inr (.aeadEnc _ _ _)), (bmk, (bad, bpt)) =>
      bad.normL4.leB ⟨1000000, 0, 0, 0, 2⟩ && bpt.normL4.leB ⟨0, 0, 0, 0, 1⟩ &&
        (!tight || (bmk.1.leB (.const 16384) && bmk.2.1.leB (.const 16384) &&
          bmk.2.2.leB (.const 16384) && bad.normL4.leB ⟨65000, 0, 0, 0, 1⟩))
  | .inl (.inr (.aeadDec _ _ _)), (bmk, (bad, bct)) =>
      bad.normL4.leB ⟨1000000, 0, 0, 0, 2⟩ && bct.normL4.leB ⟨0, 0, 0, 0, 1⟩ &&
        (!tight || (bmk.1.leB (.const 16384) && bmk.2.1.leB (.const 16384) &&
          bmk.2.2.leB (.const 16384) && bad.normL4.leB ⟨65000, 0, 0, 0, 1⟩))
  | .inl (.inr _), _ => true
  | .inr (.inl _), bm => bm.normL4.leB ⟨1000000, 0, 0, 0, 2⟩
  | .inr (.inr ()), _ => true

/-- Symbolic-free computation byte-shape evaluator + query-argument checker (`2`-step fixed point on
`iter` and `foldM`). -/
@[expose] def evalCompLev (spqrSendCap : ℕ) (tight : Bool) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    EnvLevShp Γ → Comp pqAtomicOps pqAuthSigAndDdhIface Γ t → Option (TyLev t)
  | _, _, sh, .ret e => evalExprLev sh e
  | _, _, sh, .bind c k =>
      match evalCompLev spqrSendCap tight sh c with
      | some sc => evalCompLev spqrSendCap tight (.cons sc sh) k
      | none => none
  | _, t, sh, .ite b c d =>
      match evalExprLev sh b, evalCompLev spqrSendCap tight sh c,
          evalCompLev spqrSendCap tight sh d with
      | some _, some sc, some sd => some (tyLevJoin t sc sd)
      | _, _, _ => none
  | _, t, sh, .caseOpt (t := t0) e n s =>
      match evalExprLev sh e with
      | some se =>
          match evalCompLev spqrSendCap tight sh n,
              evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) se sh) s with
          | some sn, some ss => some (tyLevJoin t sn ss)
          | _, _ => none
      | none => none
  | _, t, sh, .caseSum e l r =>
      match evalExprLev sh e with
      | some se =>
          match evalCompLev spqrSendCap tight (.cons se.1 sh) l,
              evalCompLev spqrSendCap tight (.cons se.2 sh) r with
          | some sl, some sr => some (tyLevJoin t sl sr)
          | _, _ => none
      | none => none
  | _, _, sh, .sample s e =>
      match evalExprLev sh e with
      | some _ => some (tyLevConst (.const 0) (pqAuthSigAndDdhIface.smp.sTy s))
      | none => none
  | _, _, sh, .query g e =>
      match evalExprLev sh e with
      | some se =>
          if qArgLevChk tight g se then some (queryOutLev spqrSendCap g) else none
      | none => none
  | _, t, sh, .iter _ e body =>
      match evalExprLev sh e with
      | some se =>
          match evalCompLev spqrSendCap tight (.cons se sh) body with
          | some s1 =>
              let inv := tyLevJoin t se s1
              match evalCompLev spqrSendCap tight (.cons inv sh) body with
              | some s2 => if tyLevLeB t s2 inv then some inv else none
              | none => none
          | none => none
      | none => none
  | _, _, sh, .findM (t := t0) _ l p =>
      match evalExprLev sh l with
      | some sl =>
          match evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) p with
          | some _ => some (sl : TyLev (.opt t0))
          | none => none
      | none => none
  | _, _, sh, .anyM (t := t0) _ l p =>
      match evalExprLev sh l with
      | some sl =>
          match evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) p with
          | some _ => some ()
          | none => none
      | none => none
  | _, _, sh, .mapM (t := t0) (u := u0) _ l f =>
      match evalExprLev sh l with
      | some sl =>
          match evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) f with
          | some sf => some (sf : TyLev (.list u0))
          | none => none
      | none => none
  | _, _, sh, .consumeFirstM (t := t0) _ l p mk =>
      match evalExprLev sh l with
      | some sl =>
          match evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) p,
              evalExprLev (EnvLevShp.cons (t := t0) sl sh) mk with
          | some _, some sm => some ((), tyLevJoin t0 (sl : TyLev t0) sm)
          | _, _ => none
      | none => none
  | _, b, sh, .foldM (t := t0) _ l z f =>
      match evalExprLev sh l, evalExprLev sh z with
      | some sl, some sz =>
          match evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl (.cons sz sh)) f with
          | some s1 =>
              let inv := tyLevJoin b sz s1
              match evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl (.cons inv sh)) f with
              | some s2 => if tyLevLeB b s2 inv then some inv else none
              | none => none
          | none => none
      | _, _ => none

/-! ### §2b. Soundness of `evalCompLev`, `NatLN` / `compFitsW`, & 12-Arm Shape Certificates -/

theorem BLen.eval_normL4_eq (L1 L2 L3 L4 : ℕ) (b : BLen) :
    b.normL4.eval L1 L2 L3 L4 = b.normL4.eval 0 0 0 L4 := by
  simp [BLen.normL4, BLen.eval]

private def layOnlyPbytes : {t : Ty pqAtomicSig} →
    Computational.Proofs.WordRAM.Native.Layout.Lay t → Bool
  | _, .unit | _, .bool => true
  | _, .base s _ => match (s : AtomicSort) with | .pbytes _ => true | _ => false
  | _, .opt L => layOnlyPbytes L
  | _, .prod L M | _, .sum L M => layOnlyPbytes L && layOnlyPbytes M
  | _, .nat | _, .natFix _ | _, .list _ | _, .tag _ => false

private theorem valLev_const_of_layOnlyPbytes (L1 L2 L3 L4 K : ℕ) :
    ∀ {t : Ty pqAtomicSig} (L : Computational.Proofs.WordRAM.Native.Layout.Lay t),
      layOnlyPbytes L = true → ∀ (v : t.denote),
      (layEnc sEnc L v).length ≤ K * 9 → ValLev L1 L2 L3 L4 t (tyLevConst (.const K) t) v
  | _, .unit, _, _, _ | _, .bool, _, _, _ => trivial
  | _, .base s fr, h, v, hlen => by
      change AtomicSort at s
      cases s <;> simp [layOnlyPbytes] at h
      rename_i k
      have hs : (sEnc (S := pqAtomicSig) (AtomicSort.pbytes k) v).length = List.length v * 9 + 1 :=
        sEnc_pbytes_len k v
      simp only [layEnc] at hlen
      dsimp only [ValLev, tyLevConst, baseLevConst]
      rw [BLen.eval_const]
      omega
  | _, .opt _, _, none, _ => trivial
  | _, .opt L, h, some a, hlen =>
      valLev_const_of_layOnlyPbytes L1 L2 L3 L4 K L h a
        (le_trans (by simp [layEnc]) hlen)
  | _, .prod L M, h, v, hlen => by
      dsimp only [layOnlyPbytes] at h
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      exact ⟨valLev_const_of_layOnlyPbytes L1 L2 L3 L4 K L h1 v.1
          (le_trans (by simp [layEnc]) hlen),
        valLev_const_of_layOnlyPbytes L1 L2 L3 L4 K M h2 v.2
          (le_trans (by simp [layEnc]) hlen)⟩
  | _, .sum L _, h, .inl a, hlen => by
      dsimp only [layOnlyPbytes] at h
      exact valLev_const_of_layOnlyPbytes L1 L2 L3 L4 K L ((Bool.and_eq_true _ _).mp h).1 a
        (le_trans (by simp [layEnc]) hlen)
  | _, .sum _ M, h, .inr b, hlen => by
      dsimp only [layOnlyPbytes] at h
      exact valLev_const_of_layOnlyPbytes L1 L2 L3 L4 K M ((Bool.and_eq_true _ _).mp h).2 b
        (le_trans (by simp [layEnc]) hlen)
  | _, .nat, h, _, _ | _, .natFix _, h, _, _ | _, .list _, h, _, _ | _, .tag _, h, _, _ => by
      simp [layOnlyPbytes] at h

theorem queryOutLev_sound {L1 L2 L3 L4 spqrSendCap : ℕ}
    {capG : pqAuthSigAndDdhIface.Tag → ℕ}
    (hSend : ∀ p c, capG (.inl (.inr (.spqrInitSend p c))) ≤ spqrSendCap * 9)
    (hAll : ∀ g, capG g ≤ auAuthSigDdhCapG authAnsCap g)
    (g : pqAuthSigAndDdhIface.Tag) (x : (pqAuthSigAndDdhIface.dom g).denote)
    (y : (pqAuthSigAndDdhIface.cod g).denote)
    (hy : nativeAnsAG pqAuthSigDdhAnsBridge capG g x y) :
    ValLev L1 L2 L3 L4 (pqAuthSigAndDdhIface.cod g) (queryOutLev spqrSendCap g) y := by
  have hc := hAll g
  have hLay : layOnlyPbytes (pqAuthSigDdhAnsBridge.codLay g) = true := by
    dsimp only [pqAuthSigDdhAnsBridge,
      Computational.Proofs.WordRAM.Native.PqAnsBridge.pqAuthSigDdhCodLay,
      Computational.Proofs.WordRAM.Native.PqAnsBridge.authPTagLay,
      Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay,
      Computational.Proofs.WordRAM.Native.PqAnsBridge.msgKeysLay,
      Computational.Proofs.WordRAM.Native.PqLay.ptagLay,
      Computational.Proofs.WordRAM.Native.PqLay.pbLay]
    rcases g with (pt | ft) | (m | ⟨⟩)
    · cases pt <;> rfl
    · cases ft <;> rfl
    · rfl
    · rfl
  have hCap : capG g ≤ queryOutLevCap spqrSendCap g * 9 := by
    rcases g with (pt | ft) | (m | ⟨⟩)
    · cases pt <;> (dsimp only [auAuthSigDdhCapG, auPTagCapG, queryOutLevCap] at hc ⊢; omega)
    · cases ft with
      | spqrInitSend p c => exact hSend p c
      | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
          dsimp only [auAuthSigDdhCapG, auPTagCapG, authAnsCap, queryOutLevCap] at hc ⊢; omega
      | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ =>
          dsimp only [auAuthSigDdhCapG, auPTagCapG, queryOutLevCap] at hc ⊢; omega
    · dsimp only [auAuthSigDdhCapG, queryOutLevCap] at hc ⊢; omega
    · dsimp only [auAuthSigDdhCapG, queryOutLevCap] at hc ⊢; omega
  exact valLev_const_of_layOnlyPbytes L1 L2 L3 L4 (queryOutLevCap spqrSendCap g)
    (pqAuthSigDdhAnsBridge.codLay g) hLay y (le_trans hy hCap)

/-- Bundled query-argument guarantee established by `qArgLevChk`. -/
@[expose] def AuSigQArgInv (L4 : ℕ) (tight : Bool)
    (g : pqAuthSigAndDdhIface.Tag) (x : (pqAuthSigAndDdhIface.dom g).denote) : Prop :=
  AuthSigDdhArgLen (1000000 + 2 * L4) g x ∧
  (match g with | .inl t => AuthSpqrKeyGuard t x | .inr _ => True) ∧
  (L4 ≤ 2 ^ 17 → AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x) ∧
  (tight = true → L4 ≤ 2 ^ 17 → AuSigShortDom g x)

theorem qArgLevChk_sound {L1 L2 L3 L4 : ℕ} (hsum : L1 + L2 + L3 ≤ L4) (tight : Bool)
    (g : pqAuthSigAndDdhIface.Tag) (se : TyLev (pqAuthSigAndDdhIface.dom g))
    (x : (pqAuthSigAndDdhIface.dom g).denote)
    (hq : qArgLevChk tight g se = true)
    (hv : ValLev L1 L2 L3 L4 (pqAuthSigAndDdhIface.dom g) se x) :
    AuSigQArgInv L4 tight g x := by
  have norm_le : ∀ {b c : BLen} {n : ℕ}, n ≤ b.eval L1 L2 L3 L4 → b.normL4.leB c = true →
      n ≤ c.eval L1 L2 L3 L4 := fun hn hle =>
    le_trans hn (le_trans (BLen.eval_le_normL4 hsum _) (BLen.eval_le_of_leB hle L1 L2 L3 L4))
  rcases g with (pt | ft) | (m | ⟨⟩)
  · cases pt with
    | sigSign _ =>
        rcases x with ⟨x1, xm, x3⟩
        dsimp only [pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface, AuthPTag.dom,
          ReductionDsl.PTag.dom, ValLev, PB, Ty.denote, pqAtomicSig, ReductionDsl.atomicSig,
          AtomicSort.den] at hv
        have h1 := norm_le hv.2.1 hq
        simp only [BLen.eval, AuSigQArgInv, AuthSigDdhArgLen, AuthPTagArgLen] at h1 ⊢
        exact ⟨by omega, trivial, fun _ => trivial, fun _ _ => trivial⟩
    | sigVerify _ =>
        rcases x with ⟨x1, xm, x3⟩
        dsimp only [pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface, AuthPTag.dom,
          ReductionDsl.PTag.dom, ValLev, PB, Ty.denote, pqAtomicSig, ReductionDsl.atomicSig,
          AtomicSort.den] at hv
        have h1 := norm_le hv.2.1 hq
        simp only [BLen.eval, AuSigQArgInv, AuthSigDdhArgLen, AuthPTagArgLen] at h1 ⊢
        exact ⟨by omega, trivial, fun _ => trivial, fun _ _ => trivial⟩
    | hkdfDerive96 _ =>
        dsimp only [pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface, AuthPTag.dom,
          ReductionDsl.PTag.dom, ValLev, PB, Ty.denote, pqAtomicSig, ReductionDsl.atomicSig,
          AtomicSort.den] at hv
        have h1 := norm_le hv hq
        simp only [BLen.eval, AuSigQArgInv, AuthSigDdhArgLen, AuthPTagArgLen] at h1 ⊢
        exact ⟨by omega, trivial, fun _ => trivial, fun _ _ => trivial⟩
    | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps =>
        exact ⟨trivial, trivial, fun _ => trivial, fun _ _ => trivial⟩
  · cases ft with
    | spqrInitSend _ _ =>
        rcases x with ⟨xk, xr⟩
        dsimp only [pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface, AuthPTag.dom,
          SignalPqxdh.Costed.FirstMsgPTag.dom, ValLev, PB, Ty.denote, pqAtomicSig,
          ReductionDsl.atomicSig, AtomicSort.den] at hv
        simp only [qArgLevChk, Bool.and_eq_true] at hq
        have hk := le_trans hv.1 (BLen.eval_le_of_leB hq.1 L1 L2 L3 L4)
        have hr := le_trans hv.2 (BLen.eval_le_of_leB hq.2 L1 L2 L3 L4)
        simp only [BLen.const, BLen.eval, AuSigQArgInv, AuthSigDdhArgLen, AuthPTagArgLen,
          AuthSpqrKeyGuard, AuthSigDdhDomShort,
          Computational.Proofs.WordRAM.Form1.PqAuthAnsBg.AuthDomShort,
          AuSigShortDom] at hk hr ⊢
        exact ⟨trivial, ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩,
          fun _ _ => ⟨by omega, by omega⟩⟩
    | spqrInitRecv _ _ =>
        rcases x with ⟨xk, xm⟩
        dsimp only [pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface, AuthPTag.dom,
          SignalPqxdh.Costed.FirstMsgPTag.dom, ValLev, PB, Ty.denote, pqAtomicSig,
          ReductionDsl.atomicSig, AtomicSort.den] at hv
        simp only [qArgLevChk, Bool.and_eq_true] at hq
        have hk := le_trans hv.1 (BLen.eval_le_of_leB hq.1 L1 L2 L3 L4)
        have hm := norm_le hv.2 hq.2
        simp only [BLen.const, BLen.eval, AuSigQArgInv, AuthSigDdhArgLen, AuthPTagArgLen,
          AuthSpqrKeyGuard, AuthSigDdhDomShort,
          Computational.Proofs.WordRAM.Form1.PqAuthAnsBg.AuthDomShort,
          AuSigShortDom] at hk hm ⊢
        exact ⟨by omega, by omega,
          fun hL4 => ⟨by omega, le_trans (by omega) (by decide : 131072 ≤ 2 ^ 17)⟩,
          fun _ hL4 => ⟨by omega, le_trans (by omega) (by decide : 131072 ≤ 2 ^ 17)⟩⟩
    | deriveMsgKeys s =>
        rcases x with ⟨x1, x2⟩
        cases hx2 : (x2 : Option (PB s).denote) with
        | none =>
          simp only [AuSigQArgInv, AuthSigDdhArgLen, AuthPTagArgLen]
          refine ⟨?_, trivial, fun _ => trivial, fun _ _ => trivial⟩
          intro bs' hbs'
          simp at hbs'
        | some bs =>
          have hv2 : List.length bs ≤ se.2.eval L1 L2 L3 L4 := by
            dsimp only [pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface, AuthPTag.dom,
              SignalPqxdh.Costed.FirstMsgPTag.dom, ValLev] at hv
            have hv' := hv.2
            change ValLev L1 L2 L3 L4 (.opt (PB s)) se.2 (x2 : Option (PB s).denote) at hv'
            rw [hx2] at hv'
            exact hv'
          have h1 := norm_le hv2 hq
          simp only [BLen.eval, AuSigQArgInv, AuthSigDdhArgLen, AuthPTagArgLen] at h1 ⊢
          refine ⟨?_, trivial, fun _ => trivial, fun _ _ => trivial⟩
          intro bs' hbs'
          simp only [Option.mem_def, Option.some.injEq] at hbs'
          subst hbs'
          omega
    | aeadEnc _ _ _ =>
        rcases x with ⟨⟨mk1, mk2, mk3⟩, ad, pt⟩
        rcases se with ⟨⟨smk1, smk2, smk3⟩, sad, spt⟩
        dsimp only [pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface, AuthPTag.dom,
          SignalPqxdh.Costed.FirstMsgPTag.dom, SignalPqxdh.Costed.msgKeysT, ValLev, PB,
          Ty.denote, pqAtomicSig, ReductionDsl.atomicSig, AtomicSort.den] at hv
        simp only [qArgLevChk, Bool.and_eq_true] at hq
        have had := norm_le hv.2.1 hq.1.1
        have hpt := norm_le hv.2.2 hq.1.2
        simp only [BLen.eval, AuSigQArgInv, AuthSigDdhArgLen, AuthPTagArgLen, AuthSigDdhDomShort,
          Computational.Proofs.WordRAM.Form1.PqAuthAnsBg.AuthDomShort,
          AuSigShortDom] at had hpt ⊢
        refine ⟨⟨by omega, by omega⟩, trivial,
          fun hL4 => le_trans (by omega) (by decide : 131072 ≤ 2 ^ 17), fun ht hL4 => ?_⟩
        subst ht
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hq
        have hmk1 := le_trans hv.1.1 (BLen.eval_le_of_leB hq.2.1.1.1 L1 L2 L3 L4)
        have hmk2 := le_trans hv.1.2.1 (BLen.eval_le_of_leB hq.2.1.1.2 L1 L2 L3 L4)
        have hmk3 := le_trans hv.1.2.2 (BLen.eval_le_of_leB hq.2.1.2 L1 L2 L3 L4)
        have had2 := norm_le hv.2.1 hq.2.2
        simp only [BLen.const, BLen.eval] at hmk1 hmk2 hmk3 had2
        exact ⟨⟨by omega, by omega, by omega⟩, by omega,
          le_trans (by omega) (by decide : 131072 ≤ 2 ^ 17)⟩
    | aeadDec _ _ _ =>
        rcases x with ⟨⟨mk1, mk2, mk3⟩, ad, ct⟩
        rcases se with ⟨⟨smk1, smk2, smk3⟩, sad, sct⟩
        dsimp only [pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface, AuthPTag.dom,
          SignalPqxdh.Costed.FirstMsgPTag.dom, SignalPqxdh.Costed.msgKeysT, ValLev, PB,
          Ty.denote, pqAtomicSig, ReductionDsl.atomicSig, AtomicSort.den] at hv
        simp only [qArgLevChk, Bool.and_eq_true] at hq
        have had := norm_le hv.2.1 hq.1.1
        have hct := norm_le hv.2.2 hq.1.2
        simp only [BLen.eval, AuSigQArgInv, AuthSigDdhArgLen, AuthPTagArgLen, AuthSigDdhDomShort,
          Computational.Proofs.WordRAM.Form1.PqAuthAnsBg.AuthDomShort,
          AuSigShortDom] at had hct ⊢
        refine ⟨⟨by omega, by omega⟩, trivial,
          fun hL4 => le_trans (by omega) (by decide : 131072 ≤ 2 ^ 17), fun ht hL4 => ?_⟩
        subst ht
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hq
        have hmk1 := le_trans hv.1.1 (BLen.eval_le_of_leB hq.2.1.1.1 L1 L2 L3 L4)
        have hmk2 := le_trans hv.1.2.1 (BLen.eval_le_of_leB hq.2.1.1.2 L1 L2 L3 L4)
        have hmk3 := le_trans hv.1.2.2 (BLen.eval_le_of_leB hq.2.1.2 L1 L2 L3 L4)
        have had2 := norm_le hv.2.1 hq.2.2
        simp only [BLen.const, BLen.eval] at hmk1 hmk2 hmk3 had2
        exact ⟨⟨by omega, by omega, by omega⟩, by omega,
          le_trans (by omega) (by decide : 131072 ≤ 2 ^ 17)⟩
    | rootCreateChain | chainKdfSeed | chainKdfNext =>
        exact ⟨trivial, trivial, fun _ => trivial, fun _ _ => trivial⟩
  · dsimp only [pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface,
      SignalPqxdh.Costed.sigAndDdhOracle, ValLev, PB, Ty.denote, pqAtomicSig,
      ReductionDsl.atomicSig, AtomicSort.den] at hv
    have h1 := norm_le hv hq
    simp only [BLen.eval, AuSigQArgInv, AuthSigDdhArgLen] at h1 ⊢
    exact ⟨by omega, trivial, fun _ => trivial, fun _ _ => trivial⟩
  · exact ⟨trivial, trivial, fun _ => trivial, fun _ _ => trivial⟩

theorem sample_valLev_const_zero (L1 L2 L3 L4 : ℕ)
    (s : pqAuthSigAndDdhIface.smp.Samp) (_ : (pqAuthSigAndDdhIface.smp.sDom s).denote)
    (v : (pqAuthSigAndDdhIface.smp.sTy s).denote) :
    ValLev L1 L2 L3 L4 (pqAuthSigAndDdhIface.smp.sTy s)
      (tyLevConst (.const 0) (pqAuthSigAndDdhIface.smp.sTy s)) v := by
  rcases s with _ | _ | mb
  · trivial
  · intro h; cases h
  · cases mb <;> rfl

theorem evalCompLev_sound {L1 L2 L3 L4 spqrSendCap : ℕ} (hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194)
    (hsum : L1 + L2 + L3 ≤ L4)
    (tight : Bool) {capG : pqAuthSigAndDdhIface.Tag → ℕ}
    (hSend : ∀ p c, capG (.inl (.inr (.spqrInitSend p c))) ≤ spqrSendCap * 9)
    (hAll : ∀ g, capG g ≤ auAuthSigDdhCapG authAnsCap g) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
      (sh : EnvLevShp Γ) {sc : TyLev t} (ρ : Env Γ),
      evalCompLev spqrSendCap tight sh c = some sc →
      EnvLev L1 L2 L3 L4 sh ρ →
      (∀ v ∈ gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG) (wireEval c ρ),
        ValLev L1 L2 L3 L4 t sc v) ∧
      compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) (AuSigQArgInv L4 tight) c ρ := by
  let A := nativeAnsAG pqAuthSigDdhAnsBridge capG
  intro Γ t c
  induction c with
  | ret e =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLev] at hc
      refine ⟨fun v hv => ?_, trivial⟩
      have heq : v = e.eval ρ := mem_gsupp_pure hv
      rw [heq]
      exact evalExprLev_sound hL200 hsum e sh ρ hc hρ
  | bind c k ihc ihk =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLev] at hc
      rcases hc0 : evalCompLev spqrSendCap tight sh c with _ | s0
      · rw [hc0] at hc; cases hc
      · rw [hc0] at hc; dsimp only at hc
        obtain ⟨hvc, hqc⟩ := ihc sh ρ hc0 hρ
        refine ⟨fun v hv => ?_, hqc, fun x hx => (ihk (.cons s0 sh) (.cons x ρ) hc ⟨hvc x hx, hρ⟩).2⟩
        obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
        exact (ihk (.cons s0 sh) (.cons x ρ) hc ⟨hvc x hx, hρ⟩).1 v hv'
  | ite b c d ihc ihd =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLev] at hc
      rcases hb : evalExprLev sh b with _ | sb
      · rw [hb] at hc; cases hc
      · rcases hc1 : evalCompLev spqrSendCap tight sh c with _ | s1
        · rw [hb, hc1] at hc; cases hc
        · rcases hd1 : evalCompLev spqrSendCap tight sh d with _ | s2
          · rw [hb, hc1, hd1] at hc; cases hc
          · rw [hb, hc1, hd1] at hc; injection hc with hc; subst hc
            simp only [wireEval, compQFit]
            cases hbv : b.eval ρ
            · simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hvd, hqd⟩ := ihd sh ρ hd1 hρ
              exact ⟨fun v hv => valLev_join_right hsum _ s1 s2 (hvd v hv), hqd⟩
            · simp only [↓reduceIte]
              obtain ⟨hvc, hqc⟩ := ihc sh ρ hc1 hρ
              exact ⟨fun v hv => valLev_join_left hsum _ s1 s2 (hvc v hv), hqc⟩
  | @caseOpt _ t0 _ e n s0 ihn ihs =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLev] at hc
      rcases he : evalExprLev sh e with _ | se
      · rw [he] at hc; cases hc
      · rw [he] at hc; dsimp only at hc
        rcases hn : evalCompLev spqrSendCap tight sh n with _ | sn
        · rw [hn] at hc; cases hc
        · rcases hs : evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) se sh) s0 with _ | ss
          · rw [hn, hs] at hc; cases hc
          · rw [hn, hs] at hc; injection hc with hc; subst hc
            have hve := evalExprLev_sound hL200 hsum e sh ρ he hρ
            simp only [wireEval, compQFit]
            rcases hex : e.eval ρ with _ | x
            · obtain ⟨hvn, hqn⟩ := ihn sh ρ hn hρ
              exact ⟨fun v hv => valLev_join_left hsum _ sn ss (hvn v hv), hqn⟩
            · rw [hex] at hve
              obtain ⟨hvs, hqs⟩ := ihs (EnvLevShp.cons (t := t0) se sh) (.cons x ρ) hs ⟨hve, hρ⟩
              exact ⟨fun v hv => valLev_join_right hsum _ sn ss (hvs v hv), hqs⟩
  | caseSum e l r ihl ihr =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLev] at hc
      rcases he : evalExprLev sh e with _ | se
      · rw [he] at hc; cases hc
      · rw [he] at hc; dsimp only at hc
        rcases hl : evalCompLev spqrSendCap tight (.cons se.1 sh) l with _ | sl
        · rw [hl] at hc; cases hc
        · rcases hr : evalCompLev spqrSendCap tight (.cons se.2 sh) r with _ | sr
          · rw [hl, hr] at hc; cases hc
          · rw [hl, hr] at hc; injection hc with hc; subst hc
            have hve := evalExprLev_sound hL200 hsum e sh ρ he hρ
            simp only [wireEval, compQFit]
            rcases hex : e.eval ρ with x | y
            · rw [hex] at hve
              obtain ⟨hvl, hql⟩ := ihl (.cons se.1 sh) (.cons x ρ) hl ⟨hve, hρ⟩
              exact ⟨fun v hv => valLev_join_left hsum _ sl sr (hvl v hv), hql⟩
            · rw [hex] at hve
              obtain ⟨hvr, hqr⟩ := ihr (.cons se.2 sh) (.cons y ρ) hr ⟨hve, hρ⟩
              exact ⟨fun v hv => valLev_join_right hsum _ sl sr (hvr v hv), hqr⟩
  | sample s e =>
      intro sh sc ρ hc _
      dsimp only [evalCompLev] at hc
      rcases he : evalExprLev sh e with _ | se
      · rw [he] at hc; cases hc
      · rw [he] at hc; injection hc with hc; subst hc
        exact ⟨fun v _ => sample_valLev_const_zero L1 L2 L3 L4 s (e.eval ρ) v, trivial⟩
  | query g e =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLev] at hc
      rcases he : evalExprLev sh e with _ | se
      · rw [he] at hc; cases hc
      · rw [he] at hc; dsimp only at hc
        rcases hq : qArgLevChk tight g se with _ | _
        · rw [hq] at hc; cases hc
        · rw [hq] at hc; injection hc with hc; subst hc
          have hve := evalExprLev_sound hL200 hsum e sh ρ he hρ
          exact ⟨fun y hy => queryOutLev_sound hSend hAll g (e.eval ρ) y
              (gsupp_query_inr_subset A g (e.eval ρ) hy),
            qArgLevChk_sound hsum tight g se (e.eval ρ) hq hve⟩
  | iter n e body ihb =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLev] at hc
      rcases he : evalExprLev sh e with _ | se
      · rw [he] at hc; cases hc
      · rw [he] at hc; dsimp only at hc
        rcases hb1 : evalCompLev spqrSendCap tight (.cons se sh) body with _ | s1
        · rw [hb1] at hc; cases hc
        · rw [hb1] at hc; dsimp only at hc
          set inv := tyLevJoin _ se s1
          rcases hb2 : evalCompLev spqrSendCap tight (.cons inv sh) body with _ | s2
          · rw [hb2] at hc; cases hc
          · rw [hb2] at hc; dsimp only at hc
            rcases hle : tyLevLeB _ s2 inv with _ | _
            · rw [hle] at hc; cases hc
            · rw [hle] at hc; injection hc with hc; subst hc
              have hve : ValLev L1 L2 L3 L4 _ inv (e.eval ρ) :=
                valLev_join_left hsum _ se s1 (evalExprLev_sound hL200 hsum e sh ρ he hρ)
              have hIter : ∀ j : ℕ, ∀ a ∈ gsupp pqAuthSigAndDdhIface A
                  (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
                  ValLev L1 L2 L3 L4 _ inv a := by
                intro j
                induction j with
                | zero =>
                    intro a ha
                    dsimp only [iterM] at ha
                    have heq : a = e.eval ρ := mem_gsupp_pure ha
                    rw [heq]; exact hve
                | succ j ih =>
                    intro a ha
                    rw [iterM_succ_right] at ha
                    obtain ⟨a0, ha0, ha'⟩ := mem_gsupp_bind ha
                    have hva0 := ih a0 ha0
                    exact valLev_of_leB _ s2 inv hle
                      ((ihb (.cons inv sh) (.cons a0 ρ) hb2 ⟨hva0, hρ⟩).1 a ha')
              exact ⟨hIter n, fun j _ a ha =>
                (ihb (.cons inv sh) (.cons a ρ) hb2 ⟨hIter j a ha, hρ⟩).2⟩
  | @findM _ t0 K l p ihp =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLev] at hc
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at hc; cases hc
      · rw [hl] at hc; dsimp only at hc
        rcases hp : evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) p with _ | sp
        · rw [hp] at hc; cases hc
        · rw [hp] at hc; injection hc with hc; subst hc
          have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hρ
          refine ⟨fun v hv => ?_, fun x hx =>
            (ihp (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) hp
              ⟨hvl x (List.mem_of_mem_take hx), hρ⟩).2⟩
          rcases v with _ | x
          · trivial
          · exact hvl x (List.mem_of_mem_take (gsupp_findML_mem A _ _ x hv))
  | @anyM _ t0 K l p ihp =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLev] at hc
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at hc; cases hc
      · rw [hl] at hc; dsimp only at hc
        rcases hp : evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) p with _ | sp
        · rw [hp] at hc; cases hc
        · rw [hp] at hc; injection hc with hc; subst hc
          have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hρ
          exact ⟨fun _ _ => trivial, fun x hx =>
            (ihp (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) hp
              ⟨hvl x (List.mem_of_mem_take hx), hρ⟩).2⟩
  | @mapM _ t0 u0 K l f ihf =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLev] at hc
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at hc; cases hc
      · rw [hl] at hc; dsimp only at hc
        rcases hf : evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) f with _ | sf
        · rw [hf] at hc; cases hc
        · rw [hf] at hc; injection hc with hc; subst hc
          have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hρ
          refine ⟨fun ys hys y hy => ?_, fun x hx =>
            (ihf (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) hf
              ⟨hvl x (List.mem_of_mem_take hx), hρ⟩).2⟩
          obtain ⟨_, hmem⟩ := gsupp_mapML_mem A _ _ _ hys
          obtain ⟨x, hx, hy'⟩ := hmem y hy
          exact (ihf (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) hf
            ⟨hvl x (List.mem_of_mem_take hx), hρ⟩).1 y hy'
  | @consumeFirstM _ t0 K l p mk ihp =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLev] at hc
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at hc; cases hc
      · rw [hl] at hc; dsimp only at hc
        rcases hp : evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) p with _ | sp
        · rw [hp] at hc; cases hc
        · rcases hm : evalExprLev (EnvLevShp.cons (t := t0) sl sh) mk with _ | sm
          · rw [hp, hm] at hc; cases hc
          · rw [hp, hm] at hc; injection hc with hc; subst hc
            have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hρ
            refine ⟨fun v hv => ⟨trivial, fun y hy => ?_⟩, fun x hx =>
              (ihp (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) hp
                ⟨hvl x (List.mem_of_mem_take hx), hρ⟩).2⟩
            obtain ⟨_, hmem⟩ := gsupp_consumeFirstML_mem A _ _ _ _ hv
            obtain ⟨x, hx, hy_eq | rfl⟩ := hmem y hy
            · rw [hy_eq]; exact valLev_join_left hsum t0 (sl : TyLev t0) sm (hvl x (List.mem_of_mem_take hx))
            · exact valLev_join_right hsum t0 (sl : TyLev t0) sm
                (evalExprLev_sound hL200 hsum mk (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) hm
                  ⟨hvl x (List.mem_of_mem_take hx), hρ⟩)
  | @foldM _ t0 b0 K l z f ihf =>
      intro sh sc ρ hc hρ
      dsimp only [evalCompLev] at hc
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at hc; cases hc
      · rcases hz : evalExprLev sh z with _ | sz
        · rw [hl, hz] at hc; cases hc
        · rw [hl, hz] at hc; dsimp only at hc
          rcases hf1 : evalCompLev spqrSendCap tight
              (EnvLevShp.cons (t := t0) sl (.cons sz sh)) f with _ | s1
          · rw [hf1] at hc; cases hc
          · rw [hf1] at hc; dsimp only at hc
            set inv := tyLevJoin b0 sz s1
            rcases hf2 : evalCompLev spqrSendCap tight
                (EnvLevShp.cons (t := t0) sl (.cons inv sh)) f with _ | s2
            · rw [hf2] at hc; cases hc
            · rw [hf2] at hc; dsimp only at hc
              rcases hle : tyLevLeB b0 s2 inv with _ | _
              · rw [hle] at hc; cases hc
              · rw [hle] at hc; injection hc with hc; subst hc
                have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hρ
                have hvz : ValLev L1 L2 L3 L4 b0 inv (z.eval ρ) :=
                  valLev_join_left hsum b0 sz s1 (evalExprLev_sound hL200 hsum z sh ρ hz hρ)
                have hFold : ∀ xs : List t0.denote,
                    (∀ x ∈ xs, ValLev L1 L2 L3 L4 t0 (sl : TyLev t0) x) →
                    ∀ acc ∈ gsupp pqAuthSigAndDdhIface A
                      (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) xs),
                    ValLev L1 L2 L3 L4 b0 inv acc := by
                  intro xs
                  induction xs using List.reverseRecOn with
                  | nil =>
                      intro _ acc hacc
                      dsimp only [foldML] at hacc
                      have heq : acc = z.eval ρ := mem_gsupp_pure hacc
                      rw [heq]; exact hvz
                  | append_singleton xs x ih =>
                      intro hxs acc hacc
                      rw [foldML_append_single] at hacc
                      obtain ⟨acc0, hacc0, hacc'⟩ := mem_gsupp_bind hacc
                      have hv0 := ih (fun y hy => hxs y (List.mem_append_left _ hy)) acc0 hacc0
                      have hvx := hxs x (List.mem_append_right _ (by simp))
                      exact valLev_of_leB b0 s2 inv hle
                        ((ihf (EnvLevShp.cons (t := t0) sl (.cons inv sh))
                          (.cons x (.cons acc0 ρ)) hf2 ⟨hvx, hv0, hρ⟩).1 acc hacc')
                refine ⟨hFold ((l.eval ρ).take K) (fun x hx => hvl x (List.mem_of_mem_take hx)),
                  fun j _ x hx acc hacc => ?_⟩
                have hvx : ValLev L1 L2 L3 L4 t0 (sl : TyLev t0) x :=
                  hvl x (List.mem_of_getElem? hx)
                have hvacc : ValLev L1 L2 L3 L4 b0 inv acc :=
                  hFold ((l.eval ρ).take j) (fun y hy => hvl y (List.mem_of_mem_take hy)) acc hacc
                exact (ihf (EnvLevShp.cons (t := t0) sl (.cons inv sh))
                  (.cons x (.cons acc ρ)) hf2 ⟨hvx, hvacc, hρ⟩).2

theorem BLen.okCap_const {c : ℕ} (hc : c ≤ 4000000) : (BLen.const c).okCap = true := by
  simp [BLen.okCap, BLen.const, natMaxB, Nat.ble_eq, hc]

theorem BLen.okCap_join {a b : BLen} (ha : a.okCap = true) (hb : b.okCap = true) :
    (a.join b).okCap = true := by
  simp only [BLen.okCap, Bool.and_eq_true, Nat.ble_eq] at ha hb
  have haM : natMaxB a.k1 (natMaxB a.k2 a.k3) ≤ 3 := by omega
  have hbM : natMaxB b.k1 (natMaxB b.k2 b.k3) ≤ 3 := by omega
  have ha1 : a.k1 ≤ 3 := le_trans (le_natMaxB_left a.k1 (natMaxB a.k2 a.k3)) haM
  have ha23 : natMaxB a.k2 a.k3 ≤ 3 := le_trans (le_natMaxB_right a.k1 (natMaxB a.k2 a.k3)) haM
  have ha2 : a.k2 ≤ 3 := le_trans (le_natMaxB_left a.k2 a.k3) ha23
  have ha3 : a.k3 ≤ 3 := le_trans (le_natMaxB_right a.k2 a.k3) ha23
  have hb1 : b.k1 ≤ 3 := le_trans (le_natMaxB_left b.k1 (natMaxB b.k2 b.k3)) hbM
  have hb23 : natMaxB b.k2 b.k3 ≤ 3 := le_trans (le_natMaxB_right b.k1 (natMaxB b.k2 b.k3)) hbM
  have hb2 : b.k2 ≤ 3 := le_trans (le_natMaxB_left b.k2 b.k3) hb23
  have hb3 : b.k3 ≤ 3 := le_trans (le_natMaxB_right b.k2 b.k3) hb23
  unfold BLen.join
  rcases h0 : (Nat.beq a.k4 0 && Nat.beq b.k4 0) with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte, BLen.okCap, BLen.normL4, Bool.and_eq_true, Nat.ble_eq]
    have hm0 : natMaxB 0 (natMaxB 0 0) = 0 := rfl
    rw [hm0, Nat.zero_add]
    exact ⟨natMaxB_le ha.1 hb.1, natMaxB_le ha.2 hb.2⟩
  · simp only [↓reduceIte, BLen.okCap, Bool.and_eq_true, Nat.ble_eq, Nat.add_zero]
    exact ⟨natMaxB_le ha.1 hb.1,
      natMaxB_le (natMaxB_le ha1 hb1) (natMaxB_le (natMaxB_le ha2 hb2) (natMaxB_le ha3 hb3))⟩

theorem BLen.eval_of_okCap {L1 L2 L3 L4 L : ℕ} (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L)
    (h4 : L4 ≤ L) {b : BLen} (hb : b.okCap = true) :
    b.eval L1 L2 L3 L4 ≤ 4000000 + 10 * L := by
  simp only [BLen.okCap, Bool.and_eq_true, Nat.ble_eq] at hb
  set M := natMaxB b.k1 (natMaxB b.k2 b.k3)
  have hk1 : b.k1 ≤ M := le_natMaxB_left _ _
  have hk2 : b.k2 ≤ M := le_trans (le_natMaxB_left _ _) (le_natMaxB_right _ _)
  have hk3 : b.k3 ≤ M := le_trans (le_natMaxB_right _ _) (le_natMaxB_right _ _)
  have m1 : b.k1 * L1 ≤ M * L := Nat.mul_le_mul hk1 h1
  have m2 : b.k2 * L2 ≤ M * L := Nat.mul_le_mul hk2 h2
  have m3 : b.k3 * L3 ≤ M * L := Nat.mul_le_mul hk3 h3
  have m4 : b.k4 * L4 ≤ b.k4 * L := Nat.mul_le_mul_left b.k4 h4
  have hsumM : 3 * M + b.k4 ≤ 10 := by omega
  have htot : (3 * M + b.k4) * L ≤ 10 * L := Nat.mul_le_mul_right L hsumM
  simp only [BLen.eval]
  have heq : M * L + M * L + M * L + b.k4 * L = (3 * M + b.k4) * L := by ring
  omega

theorem tyLevCapOk_const {c : ℕ} (hc : c ≤ 4000000) :
    ∀ (t : Ty pqAtomicSig), tyLevCapOk t (tyLevConst (.const c) t) = true
  | .base s => by cases s <;> simp [tyLevConst, baseLevConst, tyLevCapOk, baseLevCapOk, BLen.okCap_const hc]
  | .unit | .bool | .nat => rfl
  | .opt t | .list t | .tbl t => tyLevCapOk_const hc t
  | .prod t u | .sum t u => by
      simp [tyLevConst, tyLevCapOk, tyLevCapOk_const hc t, tyLevCapOk_const hc u]

theorem tyLevCapOk_join :
    ∀ (t : Ty pqAtomicSig) (a b : TyLev t),
      tyLevCapOk t a = true → tyLevCapOk t b = true → tyLevCapOk t (tyLevJoin t a b) = true
  | .base s, a, b, ha, hb => by
      cases s <;> first | rfl | exact BLen.okCap_join ha hb
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .nat, _, _, _, _ => rfl
  | .opt t, a, b, ha, hb | .list t, a, b, ha, hb | .tbl t, a, b, ha, hb =>
      tyLevCapOk_join t a b ha hb
  | .prod t u, a, b, ha, hb | .sum t u, a, b, ha, hb => by
      simp only [tyLevCapOk, Bool.and_eq_true] at ha hb
      simp [tyLevJoin, tyLevCapOk, tyLevCapOk_join t a.1 b.1 ha.1 hb.1,
        tyLevCapOk_join u a.2 b.2 ha.2 hb.2]

theorem envLevCapOk_cons {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {s : TyLev t} {sh : EnvLevShp Γ} (hs : tyLevCapOk t s = true) (hsh : envLevCapOk sh = true) :
    envLevCapOk (EnvLevShp.cons (t := t) s sh) = true := by
  unfold envLevCapOk; simp [hs, hsh]

theorem EnvLev_cons {L1 L2 L3 L4 : ℕ} {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {s : TyLev t} {sh : EnvLevShp Γ} {x : t.denote} {ρ : Env Γ}
    (hx : ValLev L1 L2 L3 L4 t s x) (hρ : EnvLev L1 L2 L3 L4 sh ρ) :
    EnvLev L1 L2 L3 L4 (EnvLevShp.cons (t := t) s sh) (.cons x ρ) :=
  ⟨hx, hρ⟩

theorem envLevCapOk_get :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (sh : EnvLevShp Γ) (v : Var Γ t),
      envLevCapOk sh = true → tyLevCapOk t (sh.get v) = true
  | _ :: _, _, .cons _ _, .zero, h => (Bool.and_eq_true _ _).mp h |>.1
  | _ :: _, _, .cons _ sh, .succ v, h => envLevCapOk_get sh v ((Bool.and_eq_true _ _).mp h |>.2)

theorem evalExprLev_capOk :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
      (sh : EnvLevShp Γ) {se : TyLev t},
      envLevCapOk sh = true → evalExprLev sh e = some se → tyLevCapOk t se = true := by
  intro Γ t e
  induction e with
  | var v => intro sh se hsh he; injection he with he; subst he; exact envLevCapOk_get sh v hsh
  | unit | bool _ | nat _ => intro _ _ _ _; rfl
  | none | nil => intro _ se _ he; injection he with he; subst he; exact tyLevCapOk_const (Nat.zero_le _) _
  | add _ _ _ _ | sub _ _ _ _ | lt _ _ _ _ | eqN _ _ _ _ | and _ _ _ _ =>
      intro _ _ _ _; rfl
  | mulK _ _ _ | divK _ _ _ | modK _ _ _ | not _ _ | len _ _ | anyB _ _ _ _ _ =>
      intro _ _ _ _; rfl
  | pair a b iha ihb =>
      intro sh se hsh he
      dsimp only [evalExprLev] at he
      rcases ha : evalExprLev sh a with _ | sa
      · rw [ha] at he; cases he
      · rcases hb : evalExprLev sh b with _ | sb
        · rw [ha, hb] at he; cases he
        · rw [ha, hb] at he; injection he with he; subst he
          simp [tyLevCapOk, iha sh hsh ha, ihb sh hsh hb]
  | fst a iha =>
      intro sh se hsh he
      dsimp only [evalExprLev] at he
      rcases ha : evalExprLev sh a with _ | sa
      · rw [ha] at he; cases he
      · rw [ha] at he; injection he with he; subst he
        exact ((Bool.and_eq_true _ _).mp (iha sh hsh ha)).1
  | snd a iha =>
      intro sh se hsh he
      dsimp only [evalExprLev] at he
      rcases ha : evalExprLev sh a with _ | sa
      · rw [ha] at he; cases he
      · rw [ha] at he; injection he with he; subst he
        exact ((Bool.and_eq_true _ _).mp (iha sh hsh ha)).2
  | inl a iha =>
      intro sh se hsh he
      dsimp only [evalExprLev] at he
      rcases ha : evalExprLev sh a with _ | sa
      · rw [ha] at he; cases he
      · rw [ha] at he; injection he with he; subst he
        simp [tyLevCapOk, iha sh hsh ha, tyLevCapOk_const (Nat.zero_le _)]
  | inr b ihb =>
      intro sh se hsh he
      dsimp only [evalExprLev] at he
      rcases hb : evalExprLev sh b with _ | sb
      · rw [hb] at he; cases he
      · rw [hb] at he; injection he with he; subst he
        simp [tyLevCapOk, tyLevCapOk_const (Nat.zero_le _), ihb sh hsh hb]
  | some a iha =>
      intro sh se hsh he
      dsimp only [evalExprLev] at he
      rcases ha : evalExprLev sh a with _ | sa
      · rw [ha] at he; cases he
      · rw [ha] at he; injection he with he; subst he
        exact iha sh hsh ha
  | ite c a b _ iha ihb =>
      intro sh se hsh he
      dsimp only [evalExprLev] at he
      rcases hc : evalExprLev sh c with _ | sc
      · rw [hc] at he; cases he
      · rcases ha : evalExprLev sh a with _ | sa
        · rw [hc, ha] at he; cases he
        · rcases hb : evalExprLev sh b with _ | sb
          · rw [hc, ha, hb] at he; cases he
          · rw [hc, ha, hb] at he; injection he with he; subst he
            exact tyLevCapOk_join _ sa sb (iha sh hsh ha) (ihb sh hsh hb)
  | @caseOpt _ t0 _ e n s0 ihe ihn ihs =>
      intro sh se hsh he
      dsimp only [evalExprLev] at he
      rcases he0 : evalExprLev sh e with _ | se0
      · rw [he0] at he; cases he
      · rw [he0] at he; dsimp only at he
        rcases hn : evalExprLev sh n with _ | sn
        · rw [hn] at he; cases he
        · rcases hs : evalExprLev (EnvLevShp.cons (t := t0) se0 sh) s0 with _ | ss
          · rw [hn, hs] at he; cases he
          · rw [hn, hs] at he; injection he with he; subst he
            have hc0 : envLevCapOk (EnvLevShp.cons (t := t0) se0 sh) = true :=
              envLevCapOk_cons (ihe sh hsh he0) hsh
            exact tyLevCapOk_join _ sn ss (ihn sh hsh hn)
              (ihs (EnvLevShp.cons (t := t0) se0 sh) hc0 hs)
  | caseSum e l r ihe ihl ihr =>
      intro sh se hsh he
      dsimp only [evalExprLev] at he
      rcases he0 : evalExprLev sh e with _ | se0
      · rw [he0] at he; cases he
      · rw [he0] at he; dsimp only at he
        rcases hl : evalExprLev (.cons se0.1 sh) l with _ | sl
        · rw [hl] at he; cases he
        · rcases hr : evalExprLev (.cons se0.2 sh) r with _ | sr
          · rw [hl, hr] at he; cases he
          · rw [hl, hr] at he; injection he with he; subst he
            have ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp (ihe sh hsh he0)
            exact tyLevCapOk_join _ sl sr
              (ihl (.cons se0.1 sh) (by simp [envLevCapOk, hc1, hsh]) hl)
              (ihr (.cons se0.2 sh) (by simp [envLevCapOk, hc2, hsh]) hr)
  | letE e b ihe ihb =>
      intro sh se hsh he
      dsimp only [evalExprLev] at he
      rcases he0 : evalExprLev sh e with _ | se0
      · rw [he0] at he; cases he
      · rw [he0] at he; dsimp only at he
        exact ihb (.cons se0 sh) (by simp [envLevCapOk, ihe sh hsh he0, hsh]) he
  | op o a _ =>
      intro sh se _ he
      dsimp only [evalExprLev] at he
      rcases ha : evalExprLev sh a with _ | sa
      · rw [ha] at he; cases he
      · rw [ha] at he; dsimp only at he
        exact (evalOpLev_unfold he).2
  | @cons _ t0 x l _ ihl =>
      intro sh se hsh he
      dsimp only [evalExprLev] at he
      rcases hx : evalExprLev sh x with _ | sx
      · rw [hx] at he; cases he
      · rcases hl : evalExprLev sh l with _ | sl
        · rw [hx, hl] at he; cases he
        · rw [hx, hl] at he; dsimp only at he
          rcases hcx : tyLevCapOk t0 (tyLevNormL4 t0 sx) with _ | _
          · rw [hcx] at he; cases he
          · rw [hcx] at he; injection he with he; subst he
            exact tyLevCapOk_join t0 (tyLevNormL4 t0 sx) sl hcx (ihl sh hsh hl)
  | take n l _ ihl =>
      intro sh se hsh he
      dsimp only [evalExprLev] at he
      rcases hn : evalExprLev sh n with _ | sn
      · rw [hn] at he; cases he
      · rcases hl : evalExprLev sh l with _ | sl
        · rw [hn, hl] at he; cases he
        · rw [hn, hl] at he; injection he with he; subst he
          exact ihl sh hsh hl
  | @appendL _ t0 _ a b iha ihb =>
      intro sh se hsh he
      dsimp only [evalExprLev] at he
      rcases ha : evalExprLev sh a with _ | sa
      · rw [ha] at he; cases he
      · rcases hb : evalExprLev sh b with _ | sb
        · rw [ha, hb] at he; cases he
        · rw [ha, hb] at he; injection he with he; subst he
          exact tyLevCapOk_join t0 sa sb (iha sh hsh ha) (ihb sh hsh hb)
  | @findB _ t0 _ l p ihl _ =>
      intro sh se hsh he
      dsimp only [evalExprLev] at he
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at he; cases he
      · rw [hl] at he; dsimp only at he
        rcases hp : evalExprLev (EnvLevShp.cons (t := t0) sl sh) p with _ | sp
        · rw [hp] at he; cases he
        · rw [hp] at he; injection he with he; subst he
          exact ihl sh hsh hl
  | @mapB _ t0 _ _ l f ihl ihf =>
      intro sh se hsh he
      dsimp only [evalExprLev] at he
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at he; cases he
      · rw [hl] at he; dsimp only at he
        rcases hf : evalExprLev (EnvLevShp.cons (t := t0) sl sh) f with _ | sf
        · rw [hf] at he; cases he
        · rw [hf] at he; injection he with he; subst he
          exact ihf (EnvLevShp.cons (t := t0) sl sh)
            (envLevCapOk_cons (ihl sh hsh hl) hsh) hf
  | @foldrB _ t0 u0 _ l z f ihl ihz ihf =>
      intro sh se hsh he
      dsimp only [evalExprLev] at he
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at he; cases he
      · rcases hz : evalExprLev sh z with _ | sz
        · rw [hl, hz] at he; cases he
        · rw [hl, hz] at he; dsimp only at he
          rcases hf1 : evalExprLev (EnvLevShp.cons (t := t0) sl (.cons sz sh)) f with _ | s1
          · rw [hf1] at he; cases he
          · rw [hf1] at he; dsimp only at he
            set inv := tyLevJoin u0 sz s1
            rcases hf2 : evalExprLev (EnvLevShp.cons (t := t0) sl (.cons inv sh)) f with _ | s2
            · rw [hf2] at he; cases he
            · rw [hf2] at he; dsimp only at he
              rcases hle : tyLevLeB u0 s2 inv with _ | _
              · rw [hle] at he; cases he
              · rw [hle] at he; injection he with he; subst he
                have hcl : tyLevCapOk t0 sl = true := ihl sh hsh hl
                have hcz := ihz sh hsh hz
                have hcs1 := ihf (EnvLevShp.cons (t := t0) sl (.cons sz sh))
                  (envLevCapOk_cons hcl (envLevCapOk_cons hcz hsh)) hf1
                exact tyLevCapOk_join u0 sz s1 hcz hcs1
  | tconst a iha =>
      intro sh se hsh he
      dsimp only [evalExprLev] at he
      rcases ha : evalExprLev sh a with _ | sa
      · rw [ha] at he; cases he
      · rw [ha] at he; injection he with he; subst he
        exact iha sh hsh ha
  | tget m i ihm _ =>
      intro sh se hsh he
      dsimp only [evalExprLev] at he
      rcases hm : evalExprLev sh m with _ | sm
      · rw [hm] at he; cases he
      · rcases hi : evalExprLev sh i with _ | si
        · rw [hm, hi] at he; cases he
        · rw [hm, hi] at he; injection he with he; subst he
          exact ihm sh hsh hm
  | @tset _ t0 m i a ihm _ iha =>
      intro sh se hsh he
      dsimp only [evalExprLev] at he
      rcases hm : evalExprLev sh m with _ | sm
      · rw [hm] at he; cases he
      · rcases hi : evalExprLev sh i with _ | si
        · rw [hm, hi] at he; cases he
        · rcases ha : evalExprLev sh a with _ | sa
          · rw [hm, hi, ha] at he; cases he
          · rw [hm, hi, ha] at he; injection he with he; subst he
            exact tyLevCapOk_join t0 sm sa (ihm sh hsh hm) (iha sh hsh ha)

theorem queryOutLev_capOk {spqrSendCap : ℕ} (hs : spqrSendCap ≤ 4000000)
    (g : pqAuthSigAndDdhIface.Tag) :
    tyLevCapOk (pqAuthSigAndDdhIface.cod g) (queryOutLev spqrSendCap g) = true := by
  have hle : queryOutLevCap spqrSendCap g ≤ 4000000 := by
    rcases g with (pt | ft) | (m | ⟨⟩)
    · cases pt <;> (dsimp only [queryOutLevCap]; omega)
    · cases ft <;> (dsimp only [queryOutLevCap]; omega)
    · dsimp only [queryOutLevCap]; omega
    · dsimp only [queryOutLevCap]; omega
  exact tyLevCapOk_const hle _

theorem evalCompLev_capOk {spqrSendCap : ℕ} (hs : spqrSendCap ≤ 4000000) (tight : Bool) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
      (sh : EnvLevShp Γ) {sc : TyLev t},
      envLevCapOk sh = true → evalCompLev spqrSendCap tight sh c = some sc →
      tyLevCapOk t sc = true := by
  intro Γ t c
  induction c with
  | ret e => intro sh sc hsh hc; dsimp only [evalCompLev] at hc; exact evalExprLev_capOk e sh hsh hc
  | bind c k ihc ihk =>
      intro sh sc hsh hc
      dsimp only [evalCompLev] at hc
      rcases hc0 : evalCompLev spqrSendCap tight sh c with _ | s0
      · rw [hc0] at hc; cases hc
      · rw [hc0] at hc; dsimp only at hc
        exact ihk (.cons s0 sh) (by simp [envLevCapOk, ihc sh hsh hc0, hsh]) hc
  | ite b c d ihc ihd =>
      intro sh sc hsh hc
      dsimp only [evalCompLev] at hc
      rcases hb : evalExprLev sh b with _ | sb
      · rw [hb] at hc; cases hc
      · rcases hc1 : evalCompLev spqrSendCap tight sh c with _ | s1
        · rw [hb, hc1] at hc; cases hc
        · rcases hd1 : evalCompLev spqrSendCap tight sh d with _ | s2
          · rw [hb, hc1, hd1] at hc; cases hc
          · rw [hb, hc1, hd1] at hc; injection hc with hc; subst hc
            exact tyLevCapOk_join _ s1 s2 (ihc sh hsh hc1) (ihd sh hsh hd1)
  | @caseOpt _ t0 _ e n s0 ihn ihs =>
      intro sh sc hsh hc
      dsimp only [evalCompLev] at hc
      rcases he : evalExprLev sh e with _ | se
      · rw [he] at hc; cases hc
      · rw [he] at hc; dsimp only at hc
        rcases hn : evalCompLev spqrSendCap tight sh n with _ | sn
        · rw [hn] at hc; cases hc
        · rcases hs0 : evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) se sh) s0 with _ | ss
          · rw [hn, hs0] at hc; cases hc
          · rw [hn, hs0] at hc; injection hc with hc; subst hc
            have hce : tyLevCapOk t0 se = true := evalExprLev_capOk e sh hsh he
            exact tyLevCapOk_join _ sn ss (ihn sh hsh hn)
              (ihs (EnvLevShp.cons (t := t0) se sh) (envLevCapOk_cons hce hsh) hs0)
  | caseSum e l r ihl ihr =>
      intro sh sc hsh hc
      dsimp only [evalCompLev] at hc
      rcases he : evalExprLev sh e with _ | se
      · rw [he] at hc; cases hc
      · rw [he] at hc; dsimp only at hc
        rcases hl : evalCompLev spqrSendCap tight (.cons se.1 sh) l with _ | sl
        · rw [hl] at hc; cases hc
        · rcases hr : evalCompLev spqrSendCap tight (.cons se.2 sh) r with _ | sr
          · rw [hl, hr] at hc; cases hc
          · rw [hl, hr] at hc; injection hc with hc; subst hc
            have ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp (evalExprLev_capOk e sh hsh he)
            exact tyLevCapOk_join _ sl sr
              (ihl (.cons se.1 sh) (by simp [envLevCapOk, hc1, hsh]) hl)
              (ihr (.cons se.2 sh) (by simp [envLevCapOk, hc2, hsh]) hr)
  | sample s e =>
      intro sh sc _ hc
      dsimp only [evalCompLev] at hc
      rcases he : evalExprLev sh e with _ | se
      · rw [he] at hc; cases hc
      · rw [he] at hc; injection hc with hc; subst hc
        exact tyLevCapOk_const (Nat.zero_le _) _
  | query g e =>
      intro sh sc _ hc
      dsimp only [evalCompLev] at hc
      rcases he : evalExprLev sh e with _ | se
      · rw [he] at hc; cases hc
      · rw [he] at hc; dsimp only at hc
        rcases hq : qArgLevChk tight g se with _ | _
        · rw [hq] at hc; cases hc
        · rw [hq] at hc; injection hc with hc; subst hc
          exact queryOutLev_capOk hs g
  | iter n e body ihb =>
      intro sh sc hsh hc
      dsimp only [evalCompLev] at hc
      rcases he : evalExprLev sh e with _ | se
      · rw [he] at hc; cases hc
      · rw [he] at hc; dsimp only at hc
        rcases hb1 : evalCompLev spqrSendCap tight (.cons se sh) body with _ | s1
        · rw [hb1] at hc; cases hc
        · rw [hb1] at hc; dsimp only at hc
          set inv := tyLevJoin _ se s1
          rcases hb2 : evalCompLev spqrSendCap tight (.cons inv sh) body with _ | s2
          · rw [hb2] at hc; cases hc
          · rw [hb2] at hc; dsimp only at hc
            rcases hle : tyLevLeB _ s2 inv with _ | _
            · rw [hle] at hc; cases hc
            · rw [hle] at hc; injection hc with hc; subst hc
              have hce := evalExprLev_capOk e sh hsh he
              exact tyLevCapOk_join _ se s1 hce
                (ihb (.cons se sh) (by simp [envLevCapOk, hce, hsh]) hb1)
  | @findM _ t0 _ l p _ =>
      intro sh sc hsh hc
      dsimp only [evalCompLev] at hc
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at hc; cases hc
      · rw [hl] at hc; dsimp only at hc
        rcases hp : evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) p with _ | sp
        · rw [hp] at hc; cases hc
        · rw [hp] at hc; injection hc with hc; subst hc
          exact evalExprLev_capOk l sh hsh hl
  | @anyM _ _ _ _ _ _ =>
      intro _ _ _ _; rfl
  | @mapM _ t0 _ _ l f ihf =>
      intro sh sc hsh hc
      dsimp only [evalCompLev] at hc
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at hc; cases hc
      · rw [hl] at hc; dsimp only at hc
        rcases hf : evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) f with _ | sf
        · rw [hf] at hc; cases hc
        · rw [hf] at hc; injection hc with hc; subst hc
          have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hsh hl
          exact ihf (EnvLevShp.cons (t := t0) sl sh) (envLevCapOk_cons hcl hsh) hf
  | @consumeFirstM _ t0 _ l p mk _ =>
      intro sh sc hsh hc
      dsimp only [evalCompLev] at hc
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at hc; cases hc
      · rw [hl] at hc; dsimp only at hc
        rcases hp : evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) p with _ | sp
        · rw [hp] at hc; cases hc
        · rcases hm : evalExprLev (EnvLevShp.cons (t := t0) sl sh) mk with _ | sm
          · rw [hp, hm] at hc; cases hc
          · rw [hp, hm] at hc; injection hc with hc; subst hc
            have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hsh hl
            exact tyLevCapOk_join t0 (sl : TyLev t0) sm hcl
              (evalExprLev_capOk mk (EnvLevShp.cons (t := t0) sl sh)
                (envLevCapOk_cons hcl hsh) hm)
  | @foldM _ t0 b0 _ l z f ihf =>
      intro sh sc hsh hc
      dsimp only [evalCompLev] at hc
      rcases hl : evalExprLev sh l with _ | sl
      · rw [hl] at hc; cases hc
      · rcases hz : evalExprLev sh z with _ | sz
        · rw [hl, hz] at hc; cases hc
        · rw [hl, hz] at hc; dsimp only at hc
          rcases hf1 : evalCompLev spqrSendCap tight
              (EnvLevShp.cons (t := t0) sl (.cons sz sh)) f with _ | s1
          · rw [hf1] at hc; cases hc
          · rw [hf1] at hc; dsimp only at hc
            set inv := tyLevJoin b0 sz s1
            rcases hf2 : evalCompLev spqrSendCap tight
                (EnvLevShp.cons (t := t0) sl (.cons inv sh)) f with _ | s2
            · rw [hf2] at hc; cases hc
            · rw [hf2] at hc; dsimp only at hc
              rcases hle : tyLevLeB b0 s2 inv with _ | _
              · rw [hle] at hc; cases hc
              · rw [hle] at hc; injection hc with hc; subst hc
                have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hsh hl
                have hcz := evalExprLev_capOk z sh hsh hz
                exact tyLevCapOk_join b0 sz s1 hcz
                  (ihf (EnvLevShp.cons (t := t0) sl (.cons sz sh))
                    (envLevCapOk_cons hcl (envLevCapOk_cons hcz hsh)) hf1)

/-- Recursive `.nat` and `.list`-length upper bound `N`. -/
@[expose] def NatLN (N : ℕ) : (t : Ty pqAtomicSig) → t.denote → Prop
  | .nat, n => n ≤ N
  | .list t, xs => xs.length ≤ N ∧ ∀ x ∈ xs, NatLN N t x
  | .opt _, none => True
  | .opt t, some x => NatLN N t x
  | .prod t u, v => NatLN N t v.1 ∧ NatLN N u v.2
  | .sum t _, .inl x => NatLN N t x
  | .sum _ u, .inr y => NatLN N u y
  | .tbl t, f => ∀ i, NatLN N t (f i)
  | .base _, _ | .unit, _ | .bool, _ => True

@[expose] def EnvLN (N : ℕ) : {Γ : List (Ty pqAtomicSig)} → Env Γ → Prop
  | [], .nil => True
  | t :: _, .cons x ρ => NatLN N t x ∧ EnvLN N ρ

theorem NatLN.mono {N N' : ℕ} (h : N ≤ N') :
    ∀ (t : Ty pqAtomicSig) {v : t.denote}, NatLN N t v → NatLN N' t v
  | .nat, _, hv => le_trans hv h
  | .list t, _, hv => ⟨le_trans hv.1 h, fun x hx => NatLN.mono h t (hv.2 x hx)⟩
  | .opt _, none, _ => trivial
  | .opt t, some _, hv => NatLN.mono h t hv
  | .prod t u, _, hv => ⟨NatLN.mono h t hv.1, NatLN.mono h u hv.2⟩
  | .sum t _, .inl _, hv => NatLN.mono h t hv
  | .sum _ u, .inr _, hv => NatLN.mono h u hv
  | .tbl t, _, hv => fun i => NatLN.mono h t (hv i)
  | .base _, _, _ | .unit, _, _ | .bool, _, _ => trivial

theorem EnvLN.mono {N N' : ℕ} (h : N ≤ N') :
    ∀ {Γ : List (Ty pqAtomicSig)} {ρ : Env Γ}, EnvLN N ρ → EnvLN N' ρ
  | [], .nil, _ => trivial
  | t :: _, .cons _ _, hρ => ⟨NatLN.mono h t hρ.1, EnvLN.mono h hρ.2⟩

theorem envLN_get {N : ℕ} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (ρ : Env Γ) (v : Var Γ t),
      EnvLN N ρ → NatLN N t (ρ.get v)
  | _ :: _, _, .cons _ _, .zero, h => h.1
  | _ :: _, _, .cons _ ρ, .succ v, h => envLN_get ρ v h.2

/-- Types containing neither `.nat` nor `.list` have `NatLN N t v` unconditionally. -/
@[expose] def noNatListTy : Ty pqAtomicSig → Bool
  | .base _ | .unit | .bool => true
  | .nat | .list _ => false
  | .opt t | .tbl t => noNatListTy t
  | .prod t u | .sum t u => noNatListTy t && noNatListTy u

theorem natLN_of_noNatList (N : ℕ) :
    ∀ (t : Ty pqAtomicSig) (v : t.denote), noNatListTy t = true → NatLN N t v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ => trivial
  | .nat, _, h | .list _, _, h => Bool.noConfusion h
  | .opt _, none, _ => trivial
  | .opt t, some x, h => natLN_of_noNatList N t x h
  | .prod t u, v, h => by
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      exact ⟨natLN_of_noNatList N t v.1 h1, natLN_of_noNatList N u v.2 h2⟩
  | .sum t _, .inl x, h => natLN_of_noNatList N t x ((Bool.and_eq_true _ _).mp h).1
  | .sum _ u, .inr y, h => natLN_of_noNatList N u y ((Bool.and_eq_true _ _).mp h).2
  | .tbl t, f, h => fun i => natLN_of_noNatList N t (f i) h

theorem sEnc_base_le {L1 L2 L3 L4 L : ℕ} (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L) (h4 : L4 ≤ L)
    (s : AtomicSort) (sh : BaseLev s) (v : pqAtomicSig.den s)
    (hc : baseLevCapOk s sh = true)
    (hv : ValLev L1 L2 L3 L4 (.base s) sh v) :
    (sEnc (S := pqAtomicSig) s v).length ≤ 9 * (4000000 + 10 * L) + 512 := by
  cases s with
  | pbytes k =>
      rw [sEnc_pbytes_len]
      have hb := le_trans hv (BLen.eval_of_okCap h1 h2 h3 h4 hc)
      omega
  | bytes k =>
      rw [sEnc_bytes_len]
      have hb := le_trans hv (BLen.eval_of_okCap h1 h2 h3 h4 hc)
      omega
  | pu32 => rw [sEnc_pu32_len]; omega
  | u8 => change (BitCodec.encode (α := BitVec 8) v).length ≤ _; simp
  | u32 => change (BitCodec.encode (α := BitVec 32) v).length ≤ _; simp
  | u64 => change (BitCodec.encode (α := BitVec 64) v).length ≤ _; simp
  | bv128 => change (BitCodec.encode (α := BitVec 128) v).length ≤ _; simp
  | bv256 => change (BitCodec.encode (α := BitVec 256) v).length ≤ _; simp
  | bv512 => change (BitCodec.encode (α := BitVec 512) v).length ≤ _; simp
  | fin _ | pk | idKey | plain | pt | ghostSt | binSt =>
      simp [ValLev, auSigBaseOk] at hv

theorem valLev_natLN_boundedVal {L1 L2 L3 L4 L N : ℕ}
    (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L) (h4 : L4 ≤ L) :
    ∀ (t : Ty pqAtomicSig) (sh : TyLev t) {v : t.denote},
      tyLevCapOk t sh = true →
      ValLev L1 L2 L3 L4 t sh v →
      NatLN N t v →
      BoundedVal (9 * (4000000 + 10 * L) + 512) N N t v
  | .base s, sh, v, hc, hv, _ => sEnc_base_le h1 h2 h3 h4 s sh v hc hv
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ => trivial
  | .nat, _, _, _, _, hn => hn
  | .opt _, _, none, _, _, _ => trivial
  | .opt t, sh, some _, hc, hv, hn => valLev_natLN_boundedVal h1 h2 h3 h4 t sh hc hv hn
  | .prod t u, sh, _, hc, hv, hn => by
      obtain ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp hc
      exact ⟨valLev_natLN_boundedVal h1 h2 h3 h4 t sh.1 hc1 hv.1 hn.1,
        valLev_natLN_boundedVal h1 h2 h3 h4 u sh.2 hc2 hv.2 hn.2⟩
  | .sum t _, sh, .inl _, hc, hv, hn =>
      valLev_natLN_boundedVal h1 h2 h3 h4 t sh.1 ((Bool.and_eq_true _ _).mp hc).1 hv hn
  | .sum _ u, sh, .inr _, hc, hv, hn =>
      valLev_natLN_boundedVal h1 h2 h3 h4 u sh.2 ((Bool.and_eq_true _ _).mp hc).2 hv hn
  | .list t, sh, _, hc, hv, hn =>
      ⟨hn.1, fun x hx => valLev_natLN_boundedVal h1 h2 h3 h4 t sh hc (hv x hx) (hn.2 x hx)⟩
  | .tbl t, sh, _, hc, hv, hn =>
      fun i => valLev_natLN_boundedVal h1 h2 h3 h4 t sh hc (hv i) (hn i)

theorem valLev_natLN_valFitsW {w L1 L2 L3 L4 L N : ℕ}
    (hb : Fits w (9 * (4000000 + 10 * L) + 512)) (hn : Fits w N)
    (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L) (h4 : L4 ≤ L)
    {t : Ty pqAtomicSig} {sh : TyLev t} {v : t.denote}
    (hc : tyLevCapOk t sh = true) (hv : ValLev L1 L2 L3 L4 t sh v) (hln : NatLN N t v) :
    ValFitsW w sEnc t v :=
  boundedVal_valFitsW hb hn hn (valLev_natLN_boundedVal h1 h2 h3 h4 t sh hc hv hln)

theorem flatTy_io_le {w L1 L2 L3 L4 L : ℕ}
    (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L) (h4 : L4 ≤ L) :
    ∀ (t : Ty pqAtomicSig) (sh : TyLev t) (v : t.denote),
      auSigFlatTy t = true →
      tyLevCapOk t sh = true →
      ValLev L1 L2 L3 L4 t sh v →
      ValFitsW w sEnc t v →
      t.io v ≤ tyNodeCnt t * (w + 4000000 + 10 * L + 16)
  | .base s, sh, v, _, hc, hv, _ => by
      cases s with
      | pbytes k =>
          have hb := le_trans hv (BLen.eval_of_okCap h1 h2 h3 h4 hc)
          dsimp only [ReductionDsl.Ty.io, pqAtomicSig, ReductionDsl.atomicSig,
            AtomicSort.io, tyNodeCnt]
          omega
      | bytes k =>
          have hb := le_trans hv (BLen.eval_of_okCap h1 h2 h3 h4 hc)
          dsimp only [ReductionDsl.Ty.io, pqAtomicSig, ReductionDsl.atomicSig,
            AtomicSort.io, tyNodeCnt]
          omega
      | pu32 | u8 | u32 | u64 | bv128 | bv256 | bv512 =>
          simp only [ReductionDsl.Ty.io, pqAtomicSig, ReductionDsl.atomicSig,
            AtomicSort.io, tyNodeCnt]
          omega
      | fin _ | pk | idKey | plain | pt | ghostSt | binSt =>
          simp [ValLev, auSigBaseOk] at hv
  | .unit, _, _, _, _, _, _ => by simp [ReductionDsl.Ty.io, tyNodeCnt]
  | .bool, _, _, _, _, _, _ => by simp [ReductionDsl.Ty.io, tyNodeCnt]
  | .nat, _, n, _, _, _, hf => by
      have hbw : bits n ≤ w + 1 := by
        rcases Nat.eq_zero_or_pos w with rfl | hw1
        · have hlt1 : @LT.lt Nat _ n 1 := hf
          have hn0 : @Eq Nat n 0 := Nat.lt_one_iff.mp hlt1
          change bits (n : ℕ) ≤ 1
          rw [hn0]; decide
        · exact le_trans
            (Computational.Proofs.WordRAM.Compile.CodeSizeReq.bits_le_of_lt_two_pow hw1 hf)
            (Nat.le_succ w)
      dsimp only [ReductionDsl.Ty.io, tyNodeCnt]
      omega
  | .opt _, _, none, _, _, _, _ => by
      dsimp only [ReductionDsl.Ty.io, tyNodeCnt]
      rw [Nat.add_mul, Nat.one_mul]; omega
  | .opt t, sh, some a, hfl, hc, hv, hf => by
      have ih := flatTy_io_le h1 h2 h3 h4 t sh a hfl hc hv hf
      dsimp only [ReductionDsl.Ty.io, tyNodeCnt]
      rw [Nat.add_mul, Nat.one_mul]; omega
  | .prod t u, sh, v, hfl, hc, hv, hf => by
      obtain ⟨hfl1, hfl2⟩ := (Bool.and_eq_true _ _).mp hfl
      obtain ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp hc
      have ih1 := flatTy_io_le h1 h2 h3 h4 t sh.1 v.1 hfl1 hc1 hv.1 hf.1
      have ih2 := flatTy_io_le h1 h2 h3 h4 u sh.2 v.2 hfl2 hc2 hv.2 hf.2
      dsimp only [ReductionDsl.Ty.io, tyNodeCnt]
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | .sum t u, sh, .inl x, hfl, hc, hv, hf => by
      obtain ⟨hfl1, _⟩ := (Bool.and_eq_true _ _).mp hfl
      obtain ⟨hc1, _⟩ := (Bool.and_eq_true _ _).mp hc
      have ih1 := flatTy_io_le h1 h2 h3 h4 t sh.1 x hfl1 hc1 hv hf
      dsimp only [ReductionDsl.Ty.io, tyNodeCnt]
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | .sum t u, sh, .inr y, hfl, hc, hv, hf => by
      obtain ⟨_, hfl2⟩ := (Bool.and_eq_true _ _).mp hfl
      obtain ⟨_, hc2⟩ := (Bool.and_eq_true _ _).mp hc
      have ih2 := flatTy_io_le h1 h2 h3 h4 u sh.2 y hfl2 hc2 hv hf
      dsimp only [ReductionDsl.Ty.io, tyNodeCnt]
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | .list _, _, _, hfl, _, _, _ | .tbl _, _, _, hfl, _, _, _ => Bool.noConfusion hfl

/-- Extracts literal `k` from `Expr.nat k` without indexed dependent elimination. -/
@[expose] def isNatLit? : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → Option ℕ
  | _, _, .nat k => some k
  | _, _, _ => none

private theorem isNatLit?_spec_aux {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) {k : ℕ} (h : isNatLit? e = some k) (w : ℕ) (ρ : Env Γ) :
    t = .nat ∧ HEq (e.eval ρ) k ∧ (Fits w k → exprFitsW w sEnc e ρ) := by
  cases e <;> simp [isNatLit?] at h
  subst h; exact ⟨rfl, HEq.rfl, id⟩

theorem isNatLit?_spec {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ .nat) {k : ℕ}
    (h : isNatLit? e = some k) (w : ℕ) (ρ : Env Γ) :
    e.eval ρ = k ∧ (Fits w k → exprFitsW w sEnc e ρ) := by
  obtain ⟨_, heq, hf⟩ := isNatLit?_spec_aux e h w ρ
  exact ⟨eq_of_heq heq, hf⟩

/-- Structural `.nat`/`.list` growth checker (no `.mulK`, and every `.add` adds a `.nat` literal). -/
@[expose] def exprLNOk : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .mulK _ _ => false
  | _, _, .add a b =>
      match isNatLit? b with
      | some _ => exprLNOk a
      | none => match isNatLit? a with
        | some _ => exprLNOk b
        | none => false
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b | _, _, .pair a b
  | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b
  | _, _, .letE a b => exprLNOk a && exprLNOk b
  | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .len a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a
  | _, _, .tconst a => exprLNOk a
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      exprLNOk c && exprLNOk a && exprLNOk b
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p => exprLNOk l && exprLNOk p
  | _, _, .foldrB _ l z f => exprLNOk l && exprLNOk z && exprLNOk f

@[expose] def exprDelta : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .mulK _ a => exprDelta a
  | _, _, .add a b =>
      match isNatLit? b with
      | some k => exprDelta a + k
      | none => match isNatLit? a with
        | some k => k + exprDelta b
        | none => exprDelta a + exprDelta b
  | _, _, .cons x l => exprDelta x + exprDelta l + 1
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b | _, _, .pair a b
  | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b | _, _, .letE a b =>
      exprDelta a + exprDelta b
  | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .len a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a
  | _, _, .tconst a => exprDelta a
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      exprDelta c + exprDelta a + exprDelta b
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p => exprDelta l + exprDelta p
  | _, _, .foldrB K l z f => exprDelta l + exprDelta z + K * exprDelta f

@[expose] def sumCapsExpr : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => 0
  | _, _, .nat n => n
  | _, _, .mulK k a | _, _, .divK k a | _, _, .modK k a => k + sumCapsExpr a
  | _, _, .not a | _, _, .len a | _, _, .fst a | _, _, .snd a | _, _, .inl a
  | _, _, .inr a | _, _, .some a | _, _, .op _ a | _, _, .tconst a => sumCapsExpr a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .letE a b => sumCapsExpr a + sumCapsExpr b
  | _, _, .appendL K a b => K + sumCapsExpr a + sumCapsExpr b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      sumCapsExpr c + sumCapsExpr a + sumCapsExpr b
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
      K + sumCapsExpr l + sumCapsExpr p
  | _, _, .foldrB K l z f => K + sumCapsExpr l + sumCapsExpr z + sumCapsExpr f

theorem isNatLit?_le_sumCaps {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) {k : ℕ} (h : isNatLit? e = some k) : k ≤ sumCapsExpr e := by
  cases e <;> simp [isNatLit?, sumCapsExpr] at h ⊢
  omega

@[expose] def compLNOk : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqAuthSigAndDdhIface Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprLNOk e
  | _, _, .bind c k => compLNOk c && compLNOk k
  | _, _, .ite b c d => exprLNOk b && compLNOk c && compLNOk d
  | _, _, .caseOpt e n s => exprLNOk e && compLNOk n && compLNOk s
  | _, _, .caseSum e l r => exprLNOk e && compLNOk l && compLNOk r
  | _, _, .iter _ e body => exprLNOk e && compLNOk body
  | _, _, .findM _ l p | _, _, .anyM _ l p | _, _, .mapM _ l p => exprLNOk l && compLNOk p
  | _, _, .consumeFirstM _ l p mk => exprLNOk l && compLNOk p && exprLNOk mk
  | _, _, .foldM _ l z f => exprLNOk l && exprLNOk z && compLNOk f

@[expose] def compDelta : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqAuthSigAndDdhIface Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprDelta e
  | _, _, .bind c k => compDelta c + compDelta k
  | _, _, .ite b c d => exprDelta b + compDelta c + compDelta d
  | _, _, .caseOpt e n s => exprDelta e + compDelta n + compDelta s
  | _, _, .caseSum e l r => exprDelta e + compDelta l + compDelta r
  | _, _, .iter K e body => exprDelta e + K * compDelta body
  | _, _, .findM _ l p | _, _, .anyM _ l p | _, _, .mapM _ l p => exprDelta l + compDelta p
  | _, _, .consumeFirstM _ l p mk => exprDelta l + compDelta p + exprDelta mk
  | _, _, .foldM K l z f => exprDelta l + exprDelta z + K * compDelta f

@[expose] def sampIdxCap : pqAuthSigAndDdhIface.smp.Samp → ℕ
  | UniformSamplerTag.index K => K
  | _ => 0

@[expose] def sumCapsComp : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqAuthSigAndDdhIface Γ t → ℕ
  | _, _, .ret e | _, _, .query _ e => sumCapsExpr e
  | _, _, .sample s e => sampIdxCap s + sumCapsExpr e
  | _, _, .bind c k => sumCapsComp c + sumCapsComp k
  | _, _, .ite b c d => sumCapsExpr b + sumCapsComp c + sumCapsComp d
  | _, _, .caseOpt e n s => sumCapsExpr e + sumCapsComp n + sumCapsComp s
  | _, _, .caseSum e l r => sumCapsExpr e + sumCapsComp l + sumCapsComp r
  | _, _, .iter K e body => K + sumCapsExpr e + sumCapsComp body
  | _, _, .findM K l p | _, _, .anyM K l p | _, _, .mapM K l p =>
      K + sumCapsExpr l + sumCapsComp p
  | _, _, .consumeFirstM K l p mk => K + sumCapsExpr l + sumCapsComp p + sumCapsExpr mk
  | _, _, .foldM K l z f => K + sumCapsExpr l + sumCapsExpr z + sumCapsComp f

theorem evalOp_natLN {L1 L2 L3 L4 L N : ℕ}
    (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L) (h4 : L4 ≤ L)
    (hN : 9000000000 + 10 * L ≤ N)
    (o : AtomicPureOp) (sa : TyLev (pqAtomicOps.dom o)) {s' : TyLev (pqAtomicOps.cod o)}
    (ho : evalOpLev o sa = some s') (hca : tyLevCapOk (pqAtomicOps.dom o) sa = true)
    (x : (pqAtomicOps.dom o).denote) (hvx : ValLev L1 L2 L3 L4 (pqAtomicOps.dom o) sa x) :
    NatLN N (pqAtomicOps.cod o) (pqAtomicOps.eval o x) := by
  have ⟨hr, _⟩ := evalOpLev_unfold ho
  cases o with
  | pbytesLen w =>
      have hb : List.length x ≤ 4000000 + 10 * L :=
        le_trans hvx (BLen.eval_of_okCap h1 h2 h3 h4 hca)
      show List.length x ≤ N
      omega
  | bytesLen w =>
      have hb : List.length x ≤ 4000000 + 10 * L :=
        le_trans hvx (BLen.eval_of_okCap h1 h2 h3 h4 hca)
      show List.length x ≤ N
      omega
  | pu32ToNat =>
      have hlt : (x : UInt32).toNat < 4294967296 := (x : UInt32).toBitVec.isLt
      show (x : UInt32).toNat ≤ N
      omega
  | u8ToNat =>
      have hlt : (x : BitVec 8).toNat < 256 := (x : BitVec 8).isLt
      show (x : BitVec 8).toNat ≤ N
      omega
  | u32ToNat =>
      have hlt : (x : BitVec 32).toNat < 4294967296 := (x : BitVec 32).isLt
      show (x : BitVec 32).toNat ≤ N
      omega
  | _ =>
      first
      | (solve | cases hr)
      | exact natLN_of_noNatList N _ _ rfl

theorem EnvLN_cons {N : ℕ} {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {x : t.denote} {ρ : Env Γ} (hx : NatLN N t x) (hρ : EnvLN N ρ) :
    EnvLN N (.cons x ρ) :=
  ⟨hx, hρ⟩

theorem exprLN_fitsW_sound {w L1 L2 L3 L4 L : ℕ}
    (hL : L ≤ 2 ^ 192)
    (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L) (h4 : L4 ≤ L)
    (hsum : L1 + L2 + L3 ≤ L4)
    (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * L + 16) + 1))) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
      (sh : EnvLevShp Γ) {se : TyLev t} (ρ : Env Γ) (N : ℕ),
      9000000000 + 10 * L + sumCapsExpr e ≤ N →
      Fits w (N + exprDelta e + 1) →
      envLevCapOk sh = true →
      EnvLev L1 L2 L3 L4 sh ρ →
      EnvLN N ρ →
      evalExprLev sh e = some se →
      exprLNOk e = true →
      NatLN (N + exprDelta e) t (e.eval ρ) ∧ exprFitsW w sEnc e ρ := by
  have hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194 := by omega
  intro Γ t e
  induction e with
  | var v =>
      intro _ _ ρ N _ _ _ _ hln _ _
      exact ⟨NatLN.mono (by dsimp only [exprDelta]; omega) _ (envLN_get ρ v hln), trivial⟩
  | unit | bool _ | none =>
      intro _ _ _ _ _ _ _ _ _ _ _
      exact ⟨trivial, trivial⟩
  | nil =>
      intro _ _ _ _ _ _ _ _ _ _ _
      exact ⟨⟨Nat.zero_le _, fun _ hx => nomatch hx⟩, trivial⟩
  | nat n =>
      intro _ _ _ N hB hNF _ _ _ _ _
      dsimp only [sumCapsExpr, exprDelta] at hB hNF
      exact ⟨by show n ≤ N + 0; omega, fits_mono (by omega) hNF⟩
  | mulK _ _ _ =>
      intro _ _ _ _ _ _ _ _ _ _ hok
      simp [exprLNOk] at hok
  | add a b iha ihb =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases ha : evalExprLev sh a with
      | none => simp [ha] at he
      | some sa =>
        cases hb : evalExprLev sh b with
        | none => simp [ha, hb] at he
        | some sb =>
          dsimp only [sumCapsExpr, exprLNOk, exprDelta] at hB hok hNF ⊢
          cases hb_lit : isNatLit? b with
          | none =>
            simp only [hb_lit] at hok hNF ⊢
            cases ha_lit : isNatLit? a with
            | none => simp [ha_lit] at hok
            | some k =>
              simp only [ha_lit] at hok hNF ⊢
              have hk_le := isNatLit?_le_sumCaps a ha_lit
              obtain ⟨ha_ev, ha_fit⟩ := isNatLit?_spec a ha_lit w ρ
              obtain ⟨hnb, hfb⟩ := ihb sh ρ N (by omega) (fits_mono (by omega) hNF)
                hcap hlev hln hb hok
              have hsum_le : @LE.le Nat _ (Nat.add (a.eval ρ) (b.eval ρ))
                  (N + (k + exprDelta b)) :=
                Nat.le_trans (Nat.add_le_add (Nat.le_of_eq ha_ev) hnb) (by omega)
              have hk_fit : Fits w k :=
                fits_mono (by show k ≤ N + (k + exprDelta b) + 1; omega) hNF
              refine ⟨hsum_le, ha_fit hk_fit, hfb, ?_⟩
              exact fits_mono (Nat.le_trans hsum_le
                (by show N + (k + exprDelta b) ≤ N + (k + exprDelta b) + 1; omega)) hNF
          | some k =>
            simp only [hb_lit] at hok hNF ⊢
            have hk_le := isNatLit?_le_sumCaps b hb_lit
            obtain ⟨hb_ev, hb_fit⟩ := isNatLit?_spec b hb_lit w ρ
            obtain ⟨hna, hfa⟩ := iha sh ρ N (by omega) (fits_mono (by omega) hNF)
              hcap hlev hln ha hok
            have hsum_le : @LE.le Nat _ (Nat.add (a.eval ρ) (b.eval ρ))
                (N + (exprDelta a + k)) :=
              Nat.le_trans (Nat.add_le_add hna (Nat.le_of_eq hb_ev)) (by omega)
            have hk_fit : Fits w k :=
              fits_mono (by show k ≤ N + (exprDelta a + k) + 1; omega) hNF
            refine ⟨hsum_le, hfa, hb_fit hk_fit, ?_⟩
            exact fits_mono (Nat.le_trans hsum_le
              (by show N + (exprDelta a + k) ≤ N + (exprDelta a + k) + 1; omega)) hNF
  | sub a b iha ihb =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases ha : evalExprLev sh a with
      | none => simp [ha] at he
      | some sa =>
        cases hb : evalExprLev sh b with
        | none => simp [ha, hb] at he
        | some sb =>
          obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
          dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
          obtain ⟨hna, hfa⟩ := iha sh ρ N (by omega) (fits_mono (by omega) hNF)
            hcap hlev hln ha hok1
          obtain ⟨_, hfb⟩ := ihb sh ρ N (by omega) (fits_mono (by omega) hNF)
            hcap hlev hln hb hok2
          have hsub_le : @LE.le Nat _ (Nat.sub (a.eval ρ) (b.eval ρ))
              (N + (exprDelta a + exprDelta b)) :=
            Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hna (by omega))
          exact ⟨hsub_le, hfa, hfb⟩
  | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases ha : evalExprLev sh a with
      | none => simp [ha] at he
      | some sa =>
        cases hb : evalExprLev sh b with
        | none => simp [ha, hb] at he
        | some sb =>
          obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
          dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
          obtain ⟨_, hfa⟩ := iha sh ρ N (by omega) (fits_mono (by omega) hNF)
            hcap hlev hln ha hok1
          obtain ⟨_, hfb⟩ := ihb sh ρ N (by omega) (fits_mono (by omega) hNF)
            hcap hlev hln hb hok2
          exact ⟨trivial, hfa, hfb⟩
  | divK k a iha =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases ha : evalExprLev sh a with
      | none => simp [ha] at he
      | some sa =>
        dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
        obtain ⟨hna, hfa⟩ := iha sh ρ N (by omega) hNF hcap hlev hln ha hok
        exact ⟨le_trans (Nat.div_le_self _ _) hna, fits_mono (by omega) hNF, hfa⟩
  | modK k a iha =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases ha : evalExprLev sh a with
      | none => simp [ha] at he
      | some sa =>
        dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
        obtain ⟨hna, hfa⟩ := iha sh ρ N (by omega) hNF hcap hlev hln ha hok
        exact ⟨le_trans (Nat.mod_le _ _) hna, fits_mono (by omega) hNF, hfa⟩
  | not a iha =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases ha : evalExprLev sh a with
      | none => simp [ha] at he
      | some sa =>
        dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
        exact ⟨trivial, (iha sh ρ N hB hNF hcap hlev hln ha hok).2⟩
  | len a iha =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases ha : evalExprLev sh a with
      | none => simp [ha] at he
      | some sa =>
        dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
        obtain ⟨hna, hfa⟩ := iha sh ρ N hB hNF hcap hlev hln ha hok
        exact ⟨hna.1, hfa⟩
  | pair a b iha ihb =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases ha : evalExprLev sh a with
      | none => simp [ha] at he
      | some sa =>
        cases hb : evalExprLev sh b with
        | none => simp [ha, hb] at he
        | some sb =>
          obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
          dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
          obtain ⟨hna, hfa⟩ := iha sh ρ N (by omega) (fits_mono (by omega) hNF)
            hcap hlev hln ha hok1
          obtain ⟨hnb, hfb⟩ := ihb sh ρ N (by omega) (fits_mono (by omega) hNF)
            hcap hlev hln hb hok2
          exact ⟨⟨NatLN.mono (by omega) _ hna, NatLN.mono (by omega) _ hnb⟩, hfa, hfb⟩
  | fst a iha =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases ha : evalExprLev sh a with
      | none => simp [ha] at he
      | some sa =>
        dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
        obtain ⟨hna, hfa⟩ := iha sh ρ N hB hNF hcap hlev hln ha hok
        exact ⟨hna.1, hfa⟩
  | snd a iha =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases ha : evalExprLev sh a with
      | none => simp [ha] at he
      | some sa =>
        dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
        obtain ⟨hna, hfa⟩ := iha sh ρ N hB hNF hcap hlev hln ha hok
        exact ⟨hna.2, hfa⟩
  | inl a iha =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases ha : evalExprLev sh a with
      | none => simp [ha] at he
      | some sa =>
        dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
        exact iha sh ρ N hB hNF hcap hlev hln ha hok
  | inr b ihb =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases hb : evalExprLev sh b with
      | none => simp [hb] at he
      | some sb =>
        dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
        exact ihb sh ρ N hB hNF hcap hlev hln hb hok
  | some a iha =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases ha : evalExprLev sh a with
      | none => simp [ha] at he
      | some sa =>
        dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
        exact iha sh ρ N hB hNF hcap hlev hln ha hok
  | ite c a b ihc iha ihb =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases hc : evalExprLev sh c with
      | none => simp [hc] at he
      | some sc =>
        cases ha : evalExprLev sh a with
        | none => simp [hc, ha] at he
        | some sa =>
          cases hb : evalExprLev sh b with
          | none => simp [hc, ha, hb] at he
          | some sb =>
            simp only [exprLNOk, Bool.and_eq_true] at hok
            dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
            obtain ⟨_, hfc⟩ := ihc sh ρ N (by omega) (fits_mono (by omega) hNF)
              hcap hlev hln hc hok.1.1
            simp only [Expr.eval, exprFitsW]
            cases hcv : c.eval ρ
            · obtain ⟨hnb, hfb⟩ := ihb sh ρ N (by omega) (fits_mono (by omega) hNF)
                hcap hlev hln hb hok.2
              exact ⟨NatLN.mono (by omega) _ hnb, hfc, hfb⟩
            · obtain ⟨hna, hfa⟩ := iha sh ρ N (by omega) (fits_mono (by omega) hNF)
                hcap hlev hln ha hok.1.2
              exact ⟨NatLN.mono (by omega) _ hna, hfc, hfa⟩
  | @caseOpt _ t0 _ e n s0 ihe ihn ihs =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases he0 : evalExprLev sh e with
      | none => simp [he0] at he
      | some se0 =>
        simp only [he0] at he
        cases hn : evalExprLev sh n with
        | none => simp [hn] at he
        | some sn =>
          cases hs : evalExprLev (EnvLevShp.cons (t := t0) se0 sh) s0 with
          | none => simp [hn, hs] at he
          | some ss =>
            simp only [exprLNOk, Bool.and_eq_true] at hok
            dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
            obtain ⟨hne, hfe⟩ := ihe sh ρ N (by omega) (fits_mono (by omega) hNF)
              hcap hlev hln he0 hok.1.1
            have hve := evalExprLev_sound hL200 hsum e sh ρ he0 hlev
            have hce : tyLevCapOk t0 se0 = true := evalExprLev_capOk e sh hcap he0
            simp only [Expr.eval, exprFitsW]
            rcases hex : e.eval ρ with _ | x
            · obtain ⟨hnn, hfn⟩ := ihn sh ρ N (by omega) (fits_mono (by omega) hNF)
                hcap hlev hln hn hok.1.2
              exact ⟨NatLN.mono (by omega) _ hnn, hfe, hfn⟩
            · rw [hex] at hve hne
              obtain ⟨hns, hfs⟩ := ihs (EnvLevShp.cons (t := t0) se0 sh) (.cons x ρ) (N + exprDelta e)
                (by omega) (fits_mono (by omega) hNF)
                (envLevCapOk_cons hce hcap) (EnvLev_cons hve hlev)
                (EnvLN_cons hne (EnvLN.mono (by omega) hln)) hs hok.2
              exact ⟨NatLN.mono (by omega) _ hns, hfe, hfs⟩
  | caseSum e l r ihe ihl ihr =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases he0 : evalExprLev sh e with
      | none => simp [he0] at he
      | some se0 =>
        simp only [he0] at he
        cases hl : evalExprLev (.cons se0.1 sh) l with
        | none => simp [hl] at he
        | some sl =>
          cases hr : evalExprLev (.cons se0.2 sh) r with
          | none => simp [hl, hr] at he
          | some sr =>
            simp only [exprLNOk, Bool.and_eq_true] at hok
            dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
            obtain ⟨hne, hfe⟩ := ihe sh ρ N (by omega) (fits_mono (by omega) hNF)
              hcap hlev hln he0 hok.1.1
            have hve := evalExprLev_sound hL200 hsum e sh ρ he0 hlev
            have ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp (evalExprLev_capOk e sh hcap he0)
            simp only [Expr.eval, exprFitsW]
            rcases hex : e.eval ρ with x | y
            · rw [hex] at hve hne
              obtain ⟨hnl, hfl⟩ := ihl (.cons se0.1 sh) (.cons x ρ) (N + exprDelta e)
                (by omega) (fits_mono (by omega) hNF)
                (envLevCapOk_cons hc1 hcap) (EnvLev_cons hve hlev)
                (EnvLN_cons hne (EnvLN.mono (by omega) hln)) hl hok.1.2
              exact ⟨NatLN.mono (by omega) _ hnl, hfe, hfl⟩
            · rw [hex] at hve hne
              obtain ⟨hnr, hfr⟩ := ihr (.cons se0.2 sh) (.cons y ρ) (N + exprDelta e)
                (by omega) (fits_mono (by omega) hNF)
                (envLevCapOk_cons hc2 hcap) (EnvLev_cons hve hlev)
                (EnvLN_cons hne (EnvLN.mono (by omega) hln)) hr hok.2
              exact ⟨NatLN.mono (by omega) _ hnr, hfe, hfr⟩
  | letE e b ihe ihb =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases he0 : evalExprLev sh e with
      | none => simp [he0] at he
      | some se0 =>
        simp only [he0] at he
        obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
        dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
        obtain ⟨hne, hfe⟩ := ihe sh ρ N (by omega) (fits_mono (by omega) hNF)
          hcap hlev hln he0 hok1
        have hve := evalExprLev_sound hL200 hsum e sh ρ he0 hlev
        have hce := evalExprLev_capOk e sh hcap he0
        obtain ⟨hnb, hfb⟩ := ihb (.cons se0 sh) (.cons (e.eval ρ) ρ) (N + exprDelta e)
          (by omega) (fits_mono (by omega) hNF)
          (envLevCapOk_cons hce hcap) (EnvLev_cons hve hlev)
          (EnvLN_cons hne (EnvLN.mono (by omega) hln)) he hok2
        exact ⟨NatLN.mono (by omega) _ hnb, hfe, hfb⟩
  | op o a iha =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases ha : evalExprLev sh a with
      | none => simp [ha] at he
      | some sa =>
        simp only [ha] at he
        dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
        obtain ⟨hna, hfa⟩ := iha sh ρ N hB hNF hcap hlev hln ha hok
        have hva := evalExprLev_sound hL200 hsum a sh ρ ha hlev
        have hca := evalExprLev_capOk a sh hcap ha
        have hvo := evalOpLev_sound hL200 o sa he (a.eval ρ) hva
        have hco := (evalOpLev_unfold he).2
        have hno := evalOp_natLN (N := N + exprDelta a) h1 h2 h3 h4 (by omega) o sa he hca
          (a.eval ρ) hva
        have hfl := evalOpLev_flat he
        have hnFit : Fits w (N + exprDelta a) := fits_mono (by omega) hNF
        have hvFitsDom : ValFitsW w sEnc (pqAtomicOps.dom o) (a.eval ρ) :=
          valLev_natLN_valFitsW hbFits hnFit h1 h2 h3 h4 hca hva hna
        have hvFitsCod : ValFitsW w sEnc (pqAtomicOps.cod o) (pqAtomicOps.eval o (a.eval ρ)) :=
          valLev_natLN_valFitsW hbFits hnFit h1 h2 h3 h4 hco hvo hno
        have hioDom := flatTy_io_le h1 h2 h3 h4 (pqAtomicOps.dom o) sa (a.eval ρ)
          hfl.1 hca hva hvFitsDom
        have hioCod := flatTy_io_le h1 h2 h3 h4 (pqAtomicOps.cod o) se
          (pqAtomicOps.eval o (a.eval ρ)) hfl.2.1 hco hvo hvFitsCod
        have hioW : pqAtomicOps.ioW o (a.eval ρ) ≤ 16 * (w + 4000000 + 10 * L + 16) := by
          dsimp only [pqAtomicOps, atomicPureOps, ReductionDsl.Ops.ioW] at hioDom hioCod hfl ⊢
          have m1 := Nat.mul_le_mul_right (w + 4000000 + 10 * L + 16) hfl.2.2.1
          have m2 := Nat.mul_le_mul_right (w + 4000000 + 10 * L + 16) hfl.2.2.2
          omega
        have hio := Nat.mul_le_mul_left (opFitsK * w) (Nat.add_le_add_right hioW 1)
        exact ⟨hno, hfa, hvFitsCod, fits_mono hio hioFits⟩
  | cons x l ihx ihl =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases hx : evalExprLev sh x with
      | none => simp [hx] at he
      | some sx =>
        cases hl : evalExprLev sh l with
        | none => simp [hx, hl] at he
        | some sl =>
          obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
          dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
          obtain ⟨hnx, hfx⟩ := ihx sh ρ N (by omega) (fits_mono (by omega) hNF)
            hcap hlev hln hx hok1
          obtain ⟨hnl, hfl⟩ := ihl sh ρ N (by omega) (fits_mono (by omega) hNF)
            hcap hlev hln hl hok2
          have hlen : (l.eval ρ).length + 1 ≤ N + (exprDelta x + exprDelta l + 1) := by
            have := hnl.1; omega
          refine ⟨⟨hlen, fun y hy => ?_⟩, hfx, hfl, fits_mono hlen (fits_mono (by omega) hNF)⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact NatLN.mono (by omega) _ hnx
          · exact NatLN.mono (by omega) _ (hnl.2 y hy')
  | take n l ihn ihl =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases hn : evalExprLev sh n with
      | none => simp [hn] at he
      | some sn =>
        cases hl : evalExprLev sh l with
        | none => simp [hn, hl] at he
        | some sl =>
          obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
          dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
          obtain ⟨_, hfn⟩ := ihn sh ρ N (by omega) (fits_mono (by omega) hNF)
            hcap hlev hln hn hok1
          obtain ⟨hnl, hfl⟩ := ihl sh ρ N (by omega) (fits_mono (by omega) hNF)
            hcap hlev hln hl hok2
          refine ⟨⟨by dsimp only [Expr.eval]; have := List.length_take_le' (n.eval ρ) (l.eval ρ); have := hnl.1; omega,
            fun y hy => NatLN.mono (by omega) _ (hnl.2 y (List.mem_of_mem_take hy))⟩, hfn, hfl⟩
  | appendL K a b iha ihb =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases ha : evalExprLev sh a with
      | none => simp [ha] at he
      | some sa =>
        cases hb : evalExprLev sh b with
        | none => simp [ha, hb] at he
        | some sb =>
          obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
          dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
          obtain ⟨hna, hfa⟩ := iha sh ρ N (by omega) (fits_mono (by omega) hNF)
            hcap hlev hln ha hok1
          obtain ⟨hnb, hfb⟩ := ihb sh ρ N (by omega) (fits_mono (by omega) hNF)
            hcap hlev hln hb hok2
          refine ⟨⟨by dsimp only [Expr.eval]; have := List.length_take_le K (a.eval ρ ++ b.eval ρ); omega, fun y hy => ?_⟩,
            fits_mono (by omega) hNF, hfa, hfb⟩
          rcases List.mem_append.mp (List.mem_of_mem_take hy) with hy' | hy'
          · exact NatLN.mono (by omega) _ (hna.2 y hy')
          · exact NatLN.mono (by omega) _ (hnb.2 y hy')
  | @findB _ t0 K l p ihl ihp =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases hl : evalExprLev sh l with
      | none => simp [hl] at he
      | some sl =>
        simp only [hl] at he
        cases hp : evalExprLev (EnvLevShp.cons (t := t0) sl sh) p with
        | none => simp [hp] at he
        | some sp =>
          obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
          dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
          obtain ⟨hnl, hfl⟩ := ihl sh ρ N (by omega) (fits_mono (by omega) hNF)
            hcap hlev hln hl hok1
          have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hlev
          have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hcap hl
          refine ⟨?_, fits_mono (by omega) hNF, hfl, fun x hx => ?_⟩
          · simp only [Expr.eval]
            rcases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | v
            · trivial
            · exact NatLN.mono (by omega) _
                (hnl.2 v (List.mem_of_mem_take (List.mem_of_find?_eq_some hf)))
          · have hx' := List.mem_of_mem_take hx
            exact (ihp (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) (N + exprDelta l)
              (by omega) (fits_mono (by omega) hNF)
              (envLevCapOk_cons hcl hcap) (EnvLev_cons (hvl x hx') hlev)
              (EnvLN_cons (hnl.2 x hx') (EnvLN.mono (by omega) hln)) hp hok2).2
  | @anyB _ t0 K l p ihl ihp =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases hl : evalExprLev sh l with
      | none => simp [hl] at he
      | some sl =>
        simp only [hl] at he
        cases hp : evalExprLev (EnvLevShp.cons (t := t0) sl sh) p with
        | none => simp [hp] at he
        | some sp =>
          obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
          dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
          obtain ⟨hnl, hfl⟩ := ihl sh ρ N (by omega) (fits_mono (by omega) hNF)
            hcap hlev hln hl hok1
          have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hlev
          have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hcap hl
          refine ⟨trivial, fits_mono (by omega) hNF, hfl, fun x hx => ?_⟩
          have hx' := List.mem_of_mem_take hx
          exact (ihp (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) (N + exprDelta l)
            (by omega) (fits_mono (by omega) hNF)
            (envLevCapOk_cons hcl hcap) (EnvLev_cons (hvl x hx') hlev)
            (EnvLN_cons (hnl.2 x hx') (EnvLN.mono (by omega) hln)) hp hok2).2
  | @mapB _ t0 _ K l f ihl ihf =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases hl : evalExprLev sh l with
      | none => simp [hl] at he
      | some sl =>
        simp only [hl] at he
        cases hf : evalExprLev (EnvLevShp.cons (t := t0) sl sh) f with
        | none => simp [hf] at he
        | some sf =>
          obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
          dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
          obtain ⟨hnl, hfl⟩ := ihl sh ρ N (by omega) (fits_mono (by omega) hNF)
            hcap hlev hln hl hok1
          have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hlev
          have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hcap hl
          have step : ∀ x ∈ (l.eval ρ).take K,
              NatLN (N + exprDelta l + exprDelta f) _ (f.eval (.cons x ρ)) ∧
                exprFitsW w sEnc f (.cons x ρ) := fun x hx => by
            have hx' := List.mem_of_mem_take hx
            exact ihf (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) (N + exprDelta l)
              (by omega) (fits_mono (by omega) hNF)
              (envLevCapOk_cons hcl hcap) (EnvLev_cons (hvl x hx') hlev)
              (EnvLN_cons (hnl.2 x hx') (EnvLN.mono (by omega) hln)) hf hok2
          have hlen_map : (((l.eval ρ).take K).map (fun x => f.eval (.cons x ρ))).length ≤
              N + (exprDelta l + exprDelta f) := by
            rw [List.length_map]
            have := List.length_take_le K (l.eval ρ)
            omega
          refine ⟨⟨hlen_map, ?_⟩, fits_mono (by omega) hNF, hfl, fun x hx => (step x hx).2⟩
          simp only [Expr.eval, List.mem_map]
          rintro y ⟨x, hx, rfl⟩
          exact NatLN.mono (by omega) _ (step x hx).1
  | @foldrB _ t0 u0 K l z f ihl ihz ihf =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases hl : evalExprLev sh l with
      | none => simp [hl] at he
      | some sl =>
        cases hz : evalExprLev sh z with
        | none => simp [hl, hz] at he
        | some sz =>
          simp only [hl, hz] at he
          cases hf1 : evalExprLev (EnvLevShp.cons (t := t0) sl (.cons sz sh)) f with
          | none => simp [hf1] at he
          | some s1 =>
            simp only [hf1] at he
            set inv := tyLevJoin u0 sz s1
            cases hf2 : evalExprLev (EnvLevShp.cons (t := t0) sl (.cons inv sh)) f with
            | none => simp [hf2] at he
            | some s2 =>
              simp only [hf2] at he
              cases hle : tyLevLeB u0 s2 inv with
              | false => simp [hle] at he
              | true =>
                simp only [exprLNOk, Bool.and_eq_true] at hok
                dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
                obtain ⟨hnl, hfl⟩ := ihl sh ρ N (by omega) (fits_mono (by omega) hNF)
                  hcap hlev hln hl hok.1.1
                obtain ⟨hnz, hfz⟩ := ihz sh ρ N (by omega) (fits_mono (by omega) hNF)
                  hcap hlev hln hz hok.1.2
                have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hlev
                have hvz : ValLev L1 L2 L3 L4 u0 inv (z.eval ρ) :=
                  valLev_join_left hsum u0 sz s1 (evalExprLev_sound hL200 hsum z sh ρ hz hlev)
                have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hcap hl
                have hcz := evalExprLev_capOk z sh hcap hz
                have hcs1 := evalExprLev_capOk f (EnvLevShp.cons (t := t0) sl (.cons sz sh))
                  (envLevCapOk_cons hcl (envLevCapOk_cons hcz hcap)) hf1
                have hcinv : tyLevCapOk u0 inv = true := tyLevCapOk_join u0 sz s1 hcz hcs1
                let N0 := N + exprDelta l + exprDelta z
                have hFold : ∀ ys : List t0.denote, ys.length ≤ K →
                    (∀ x ∈ ys, ValLev L1 L2 L3 L4 t0 (sl : TyLev t0) x ∧ NatLN (N + exprDelta l) t0 x) →
                    ValLev L1 L2 L3 L4 u0 inv
                      (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) ∧
                    NatLN (N0 + ys.length * exprDelta f) u0
                      (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) := by
                  intro ys
                  induction ys with
                  | nil =>
                      intro _ _
                      exact ⟨hvz, NatLN.mono (by dsimp only [N0]; omega) u0 hnz⟩
                  | cons y ys ih =>
                      intro hlen hys
                      simp only [List.length_cons] at hlen
                      obtain ⟨hv_acc, hn_acc⟩ := ih (by omega)
                        (fun x hx => hys x (List.mem_cons_of_mem y hx))
                      obtain ⟨hvy, hny⟩ := hys y List.mem_cons_self
                      have hmul : ys.length * exprDelta f + exprDelta f ≤ K * exprDelta f := by
                        simpa [Nat.succ_mul] using Nat.mul_le_mul_right (exprDelta f) hlen
                      obtain ⟨hnf, _⟩ := ihf (EnvLevShp.cons (t := t0) sl (.cons inv sh))
                        (.cons y (.cons _ ρ)) (N0 + ys.length * exprDelta f)
                        (by dsimp only [N0]; omega)
                        (fits_mono (by dsimp only [N0]; omega) hNF)
                        (envLevCapOk_cons hcl (envLevCapOk_cons hcinv hcap))
                        (EnvLev_cons hvy (EnvLev_cons hv_acc hlev))
                        (EnvLN_cons (NatLN.mono (by dsimp only [N0]; omega) t0 hny)
                          (EnvLN_cons hn_acc (EnvLN.mono (by dsimp only [N0]; omega) hln)))
                        hf2 hok.2
                      refine ⟨valLev_of_leB u0 s2 inv hle
                          (evalExprLev_sound hL200 hsum f (EnvLevShp.cons (t := t0) sl (.cons inv sh)) _ hf2
                            (EnvLev_cons hvy (EnvLev_cons hv_acc hlev))),
                        NatLN.mono (by dsimp only [N0]; simp [Nat.add_mul]; omega) u0 hnf⟩
                have htake_len : ((l.eval ρ).take K).length ≤ K := List.length_take_le K (l.eval ρ)
                have htake_mem : ∀ x ∈ (l.eval ρ).take K,
                    ValLev L1 L2 L3 L4 t0 (sl : TyLev t0) x ∧ NatLN (N + exprDelta l) t0 x :=
                  fun x hx => ⟨hvl x (List.mem_of_mem_take hx), hnl.2 x (List.mem_of_mem_take hx)⟩
                have htake_mul : ((l.eval ρ).take K).length * exprDelta f ≤ K * exprDelta f :=
                  Nat.mul_le_mul_right _ htake_len
                refine ⟨NatLN.mono (by dsimp only [N0]; omega) u0
                    (hFold ((l.eval ρ).take K) htake_len htake_mem).2,
                  fits_mono (by omega) hNF, hfl, hfz, fun j x hjx => ?_⟩
                have hx_mem : x ∈ (l.eval ρ).take K := List.mem_of_getElem? hjx
                have hdrop_lt : (((l.eval ρ).take K).drop (j + 1)).length < K := by
                  have hlt : j < ((l.eval ρ).take K).length := (List.getElem?_eq_some_iff.mp hjx).1
                  simp only [List.length_drop]
                  omega
                have hdrop_mem : ∀ y ∈ ((l.eval ρ).take K).drop (j + 1),
                    ValLev L1 L2 L3 L4 t0 (sl : TyLev t0) y ∧ NatLN (N + exprDelta l) t0 y :=
                  fun y hy => htake_mem y (List.mem_of_mem_drop hy)
                obtain ⟨hv_acc, hn_acc⟩ := hFold _ (Nat.le_of_lt hdrop_lt) hdrop_mem
                have hmul : (((l.eval ρ).take K).drop (j + 1)).length * exprDelta f + exprDelta f ≤
                    K * exprDelta f := by
                  simpa [Nat.succ_mul] using Nat.mul_le_mul_right (exprDelta f) hdrop_lt
                exact (ihf (EnvLevShp.cons (t := t0) sl (.cons inv sh)) (.cons x (.cons _ ρ))
                  (N0 + (((l.eval ρ).take K).drop (j + 1)).length * exprDelta f)
                  (by dsimp only [N0]; omega)
                  (fits_mono (by dsimp only [N0]; omega) hNF)
                  (envLevCapOk_cons hcl (envLevCapOk_cons hcinv hcap))
                  (EnvLev_cons (htake_mem x hx_mem).1 (EnvLev_cons hv_acc hlev))
                  (EnvLN_cons (NatLN.mono (by dsimp only [N0]; omega) t0 (htake_mem x hx_mem).2)
                    (EnvLN_cons hn_acc (EnvLN.mono (by dsimp only [N0]; omega) hln)))
                  hf2 hok.2).2
  | tconst a iha =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases ha : evalExprLev sh a with
      | none => simp [ha] at he
      | some sa =>
        dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
        obtain ⟨hna, hfa⟩ := iha sh ρ N hB hNF hcap hlev hln ha hok
        exact ⟨fun _ => hna, hfa⟩
  | tget m i ihm ihi =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases hm : evalExprLev sh m with
      | none => simp [hm] at he
      | some sm =>
        cases hi : evalExprLev sh i with
        | none => simp [hm, hi] at he
        | some si =>
          obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
          dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
          obtain ⟨hnm, hfm⟩ := ihm sh ρ N (by omega) (fits_mono (by omega) hNF)
            hcap hlev hln hm hok1
          obtain ⟨_, hfi⟩ := ihi sh ρ N (by omega) (fits_mono (by omega) hNF)
            hcap hlev hln hi hok2
          exact ⟨NatLN.mono (by omega) _ (hnm _), hfm, hfi⟩
  | tset m i a ihm ihi iha =>
      intro sh se ρ N hB hNF hcap hlev hln he hok
      dsimp only [evalExprLev] at he
      cases hm : evalExprLev sh m with
      | none => simp [hm] at he
      | some sm =>
        cases hi : evalExprLev sh i with
        | none => simp [hm, hi] at he
        | some si =>
          cases ha : evalExprLev sh a with
          | none => simp [hm, hi, ha] at he
          | some sa =>
            simp only [exprLNOk, Bool.and_eq_true] at hok
            dsimp only [sumCapsExpr, exprDelta] at hB hNF ⊢
            obtain ⟨hnm, hfm⟩ := ihm sh ρ N (by omega) (fits_mono (by omega) hNF)
              hcap hlev hln hm hok.1.1
            obtain ⟨_, hfi⟩ := ihi sh ρ N (by omega) (fits_mono (by omega) hNF)
              hcap hlev hln hi hok.1.2
            obtain ⟨hna, hfa⟩ := iha sh ρ N (by omega) (fits_mono (by omega) hNF)
              hcap hlev hln ha hok.2
            refine ⟨fun j => ?_, hfm, hfi, hfa⟩
            simp only [Expr.eval]
            split
            · exact NatLN.mono (by omega) _ hna
            · exact NatLN.mono (by omega) _ (hnm j)

theorem sample_natLN_fitsW {w N : ℕ} (hb : Fits w (9 * 4000000 + 512)) (hn : Fits w N)
    (s : pqAuthSigAndDdhIface.smp.Samp) (x : (pqAuthSigAndDdhIface.smp.sDom s).denote)
    (hTag : sampIdxCap s ≤ N)
    (v : (pqAuthSigAndDdhIface.smp.sTy s).denote)
    (hv : v ∈ support (pqAuthSigAndDdhIface.smp.samp s x)) :
    NatLN N (pqAuthSigAndDdhIface.smp.sTy s) v ∧
      ValFitsW w sEnc (pqAuthSigAndDdhIface.smp.sTy s) v := by
  rcases s with _ | K | mb
  · exact ⟨trivial, trivial⟩
  · dsimp only [sampIdxCap] at hTag
    dsimp only [pqAuthSigAndDdhIface, SignalPqxdh.Costed.pqAuthChalIface,
      ReductionDsl.atomicBaseSamplers, ReductionDsl.unifSamplers,
      ReductionDsl.sampleIndex] at hv ⊢
    split at hv
    · have hlt : @LT.lt Nat _ v K := by simpa using hv
      have hvle : @LE.le Nat _ v N := Nat.le_trans (Nat.le_of_lt hlt) hTag
      exact ⟨hvle, fits_mono hvle hn⟩
    · have hv0 : @Eq Nat v 0 := by simpa using hv
      have hvle : @LE.le Nat _ v N := by rw [hv0]; exact Nat.zero_le N
      exact ⟨hvle, fits_mono hvle hn⟩
  · have hvl := sample_valLev_const_zero 0 0 0 0 (.base mb) x v
    have hcap := tyLevCapOk_const (Nat.zero_le _) (pqAuthSigAndDdhIface.smp.sTy (.base mb))
    have hno : NatLN N (pqAuthSigAndDdhIface.smp.sTy (.base mb)) v := by cases mb <;> trivial
    exact ⟨hno, valLev_natLN_valFitsW (L := 0) (by simpa using hb) hn le_rfl le_rfl le_rfl le_rfl
      hcap hvl hno⟩

theorem query_cod_noNatList (g : pqAuthSigAndDdhIface.Tag) :
    noNatListTy (pqAuthSigAndDdhIface.cod g) = true := by
  rcases g with (pt | ft) | (m | ⟨⟩)
  · cases pt <;> rfl
  · cases ft <;> rfl
  · rfl
  · rfl

theorem compLN_fitsW_sound {w L1 L2 L3 L4 L spqrSendCap : ℕ}
    (hsCap : spqrSendCap ≤ 4000000)
    (hL : L ≤ 2 ^ 192)
    (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L) (h4 : L4 ≤ L)
    (hsum : L1 + L2 + L3 ≤ L4)
    (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * L + 16) + 1)))
    (tight : Bool) {capG : pqAuthSigAndDdhIface.Tag → ℕ}
    (hSend : ∀ p c, capG (.inl (.inr (.spqrInitSend p c))) ≤ spqrSendCap * 9)
    (hAll : ∀ g, capG g ≤ auAuthSigDdhCapG authAnsCap g) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
      (sh : EnvLevShp Γ) {sc : TyLev t} (ρ : Env Γ) (N : ℕ),
      9000000000 + 10 * L + sumCapsComp c ≤ N →
      Fits w (N + compDelta c + 1) →
      envLevCapOk sh = true →
      EnvLev L1 L2 L3 L4 sh ρ →
      EnvLN N ρ →
      evalCompLev spqrSendCap tight sh c = some sc →
      compLNOk c = true →
      (∀ v ∈ gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG) (wireEval c ρ),
        NatLN (N + compDelta c) t v) ∧
      compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge capG) c ρ := by
  have hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194 := by omega
  let A := nativeAnsAG pqAuthSigDdhAnsBridge capG
  intro Γ t c
  induction c with
  | ret e =>
      intro sh sc ρ N hB hNF hcap hlev hln hc hok
      dsimp only [evalCompLev, sumCapsComp, compDelta] at hc hB hNF ⊢
      obtain ⟨hne, hfe⟩ := exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits e sh ρ N
        hB hNF hcap hlev hln hc hok
      refine ⟨fun v hv => ?_, hfe⟩
      have heq : v = e.eval ρ := mem_gsupp_pure hv; rw [heq]; exact hne
  | bind c k ihc ihk =>
      intro sh sc ρ N hB hNF hcap hlev hln hc hok
      dsimp only [evalCompLev] at hc
      cases hc0 : evalCompLev spqrSendCap tight sh c with
      | none => simp [hc0] at hc
      | some s0 =>
        simp only [hc0] at hc
        obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
        dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
        obtain ⟨hnc, hfc⟩ := ihc sh ρ N (by omega) (fits_mono (by omega) hNF)
          hcap hlev hln hc0 hok1
        have hvc := (evalCompLev_sound hL200 hsum tight hSend hAll c sh ρ hc0 hlev).1
        have hcs0 := evalCompLev_capOk hsCap tight c sh hcap hc0
        refine ⟨fun v hv => ?_, hfc, fun x hx => ?_⟩
        · obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
          have hk_res := ihk (.cons s0 sh) (.cons x ρ) (N + compDelta c)
            (by omega) (fits_mono (by omega) hNF)
            (envLevCapOk_cons hcs0 hcap) (EnvLev_cons (hvc x hx) hlev)
            (EnvLN_cons (hnc x hx) (EnvLN.mono (by omega) hln)) hc hok2
          exact NatLN.mono (by omega) _ (hk_res.1 v hv')
        · have hvfx : ValFitsW w sEnc _ x :=
            valLev_natLN_valFitsW hbFits (fits_mono (by omega) hNF) h1 h2 h3 h4
              hcs0 (hvc x hx) (hnc x hx)
          exact ⟨hvfx, (ihk (.cons s0 sh) (.cons x ρ) (N + compDelta c)
            (by omega) (fits_mono (by omega) hNF)
            (envLevCapOk_cons hcs0 hcap) (EnvLev_cons (hvc x hx) hlev)
            (EnvLN_cons (hnc x hx) (EnvLN.mono (by omega) hln)) hc hok2).2⟩
  | ite b c d ihc ihd =>
      intro sh sc ρ N hB hNF hcap hlev hln hc hok
      dsimp only [evalCompLev] at hc
      cases hb : evalExprLev sh b with
      | none => simp [hb] at hc
      | some sb =>
        cases hc1 : evalCompLev spqrSendCap tight sh c with
        | none => simp [hb, hc1] at hc
        | some s1 =>
          cases hd1 : evalCompLev spqrSendCap tight sh d with
          | none => simp [hb, hc1, hd1] at hc
          | some s2 =>
            simp only [compLNOk, Bool.and_eq_true] at hok
            dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
            obtain ⟨_, hfb⟩ := exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits b sh ρ N
              (by omega) (fits_mono (by omega) hNF) hcap hlev hln hb hok.1.1
            simp only [wireEval, compFitsW]
            cases hbv : b.eval ρ
            · simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hnd, hfd⟩ := ihd sh ρ N (by omega) (fits_mono (by omega) hNF)
                hcap hlev hln hd1 hok.2
              exact ⟨fun v hv => NatLN.mono (by omega) _ (hnd v hv), hfb, hfd⟩
            · simp only [↓reduceIte]
              obtain ⟨hnc, hfc⟩ := ihc sh ρ N (by omega) (fits_mono (by omega) hNF)
                hcap hlev hln hc1 hok.1.2
              exact ⟨fun v hv => NatLN.mono (by omega) _ (hnc v hv), hfb, hfc⟩
  | @caseOpt _ t0 _ e n s0 ihn ihs =>
      intro sh sc ρ N hB hNF hcap hlev hln hc hok
      dsimp only [evalCompLev] at hc
      cases he : evalExprLev sh e with
      | none => simp [he] at hc
      | some se =>
        simp only [he] at hc
        cases hn : evalCompLev spqrSendCap tight sh n with
        | none => simp [hn] at hc
        | some sn =>
          cases hs : evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) se sh) s0 with
          | none => simp [hn, hs] at hc
          | some ss =>
            simp only [compLNOk, Bool.and_eq_true] at hok
            dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
            obtain ⟨hne, hfe⟩ := exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits e sh ρ N
              (by omega) (fits_mono (by omega) hNF) hcap hlev hln he hok.1.1
            have hve := evalExprLev_sound hL200 hsum e sh ρ he hlev
            have hce : tyLevCapOk t0 se = true := evalExprLev_capOk e sh hcap he
            simp only [wireEval, compFitsW]
            rcases hex : e.eval ρ with _ | x
            · obtain ⟨hnn, hfn⟩ := ihn sh ρ N (by omega) (fits_mono (by omega) hNF)
                hcap hlev hln hn hok.1.2
              exact ⟨fun v hv => NatLN.mono (by omega) _ (hnn v hv), hfe, hfn⟩
            · rw [hex] at hve hne
              obtain ⟨hns, hfs⟩ := ihs (EnvLevShp.cons (t := t0) se sh) (.cons x ρ) (N + exprDelta e)
                (by omega) (fits_mono (by omega) hNF)
                (envLevCapOk_cons hce hcap) (EnvLev_cons hve hlev)
                (EnvLN_cons hne (EnvLN.mono (by omega) hln)) hs hok.2
              exact ⟨fun v hv => NatLN.mono (by omega) _ (hns v hv), hfe, hfs⟩
  | caseSum e l r ihl ihr =>
      intro sh sc ρ N hB hNF hcap hlev hln hc hok
      dsimp only [evalCompLev] at hc
      cases he : evalExprLev sh e with
      | none => simp [he] at hc
      | some se =>
        simp only [he] at hc
        cases hl : evalCompLev spqrSendCap tight (.cons se.1 sh) l with
        | none => simp [hl] at hc
        | some sl =>
          cases hr : evalCompLev spqrSendCap tight (.cons se.2 sh) r with
          | none => simp [hl, hr] at hc
          | some sr =>
            simp only [compLNOk, Bool.and_eq_true] at hok
            dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
            obtain ⟨hne, hfe⟩ := exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits e sh ρ N
              (by omega) (fits_mono (by omega) hNF) hcap hlev hln he hok.1.1
            have hve := evalExprLev_sound hL200 hsum e sh ρ he hlev
            have ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp (evalExprLev_capOk e sh hcap he)
            simp only [wireEval, compFitsW]
            rcases hex : e.eval ρ with x | y
            · rw [hex] at hve hne
              obtain ⟨hnl, hfl⟩ := ihl (.cons se.1 sh) (.cons x ρ) (N + exprDelta e)
                (by omega) (fits_mono (by omega) hNF)
                (envLevCapOk_cons hc1 hcap) (EnvLev_cons hve hlev)
                (EnvLN_cons hne (EnvLN.mono (by omega) hln)) hl hok.1.2
              exact ⟨fun v hv => NatLN.mono (by omega) _ (hnl v hv), hfe, hfl⟩
            · rw [hex] at hve hne
              obtain ⟨hnr, hfr⟩ := ihr (.cons se.2 sh) (.cons y ρ) (N + exprDelta e)
                (by omega) (fits_mono (by omega) hNF)
                (envLevCapOk_cons hc2 hcap) (EnvLev_cons hve hlev)
                (EnvLN_cons hne (EnvLN.mono (by omega) hln)) hr hok.2
              exact ⟨fun v hv => NatLN.mono (by omega) _ (hnr v hv), hfe, hfr⟩
  | sample s e =>
      intro sh sc ρ N hB hNF hcap hlev hln hc hok
      dsimp only [evalCompLev] at hc
      cases he : evalExprLev sh e with
      | none => simp [he] at hc
      | some se =>
        dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
        have hTag : sampIdxCap s ≤ N + exprDelta e := by omega
        obtain ⟨_, hfe⟩ := exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits e sh ρ N
          (by omega) hNF hcap hlev hln he hok
        have hb0 : Fits w (9 * 4000000 + 512) := fits_mono (by omega) hbFits
        have hn0 : Fits w (N + exprDelta e) := fits_mono (by omega) hNF
        exact ⟨fun v hv => (sample_natLN_fitsW hb0 hn0 s (e.eval ρ) hTag v
            (gsupp_coins_subset A _ hv)).1,
          hfe, fun v hv => (sample_natLN_fitsW hb0 hn0 s (e.eval ρ) hTag v hv).2⟩
  | query g e =>
      intro sh sc ρ N hB hNF hcap hlev hln hc hok
      dsimp only [evalCompLev] at hc
      cases he : evalExprLev sh e with
      | none => simp [he] at hc
      | some se =>
        simp only [he] at hc
        cases hq : qArgLevChk tight g se with
        | false => simp [hq] at hc
        | true =>
          dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
          obtain ⟨_, hfe⟩ := exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits e sh ρ N
            hB hNF hcap hlev hln he hok
          refine ⟨fun y _ => natLN_of_noNatList (N + exprDelta e) _ y (query_cod_noNatList g),
            hfe, fun y hy => ?_⟩
          have hvy := queryOutLev_sound (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4)
            hSend hAll g (e.eval ρ) y hy
          have hny := natLN_of_noNatList (N + exprDelta e) _ y (query_cod_noNatList g)
          exact valLev_natLN_valFitsW hbFits (fits_mono (by omega) hNF) h1 h2 h3 h4
            (queryOutLev_capOk hsCap g) hvy hny
  | iter K e body ihb =>
      intro sh sc ρ N hB hNF hcap hlev hln hc hok
      dsimp only [evalCompLev] at hc
      cases he : evalExprLev sh e with
      | none => simp [he] at hc
      | some se =>
        simp only [he] at hc
        cases hb1 : evalCompLev spqrSendCap tight (.cons se sh) body with
        | none => simp [hb1] at hc
        | some s1 =>
          simp only [hb1] at hc
          set inv := tyLevJoin _ se s1
          cases hb2 : evalCompLev spqrSendCap tight (.cons inv sh) body with
          | none => simp [hb2] at hc
          | some s2 =>
            simp only [hb2] at hc
            cases hle : tyLevLeB _ s2 inv with
            | false => simp [hle] at hc
            | true =>
              obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
              dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
              obtain ⟨hne, hfe⟩ := exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits e sh ρ N
                (by omega) (fits_mono (by omega) hNF) hcap hlev hln he hok1
              have hve : ValLev L1 L2 L3 L4 _ inv (e.eval ρ) :=
                valLev_join_left hsum _ se s1 (evalExprLev_sound hL200 hsum e sh ρ he hlev)
              have hce := evalExprLev_capOk e sh hcap he
              have hcinv : tyLevCapOk _ inv = true := tyLevCapOk_join _ se s1 hce
                (evalCompLev_capOk hsCap tight body (.cons se sh)
                  (envLevCapOk_cons hce hcap) hb1)
              have hIter : ∀ j ≤ K, ∀ a ∈ gsupp pqAuthSigAndDdhIface A
                  (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
                  ValLev L1 L2 L3 L4 _ inv a ∧
                  NatLN (N + exprDelta e + j * compDelta body) _ a := by
                intro j
                induction j with
                | zero =>
                    intro _ a ha
                    dsimp only [iterM] at ha; have heq : a = e.eval ρ := mem_gsupp_pure ha; rw [heq]
                    exact ⟨hve, by simpa using hne⟩
                | succ j ih =>
                    intro hj a ha
                    rw [iterM_succ_right] at ha
                    obtain ⟨a0, ha0, ha'⟩ := mem_gsupp_bind ha
                    obtain ⟨hva0, hna0⟩ := ih (by omega) a0 ha0
                    have hmul : j * compDelta body + compDelta body ≤ K * compDelta body := by
                      simpa [Nat.succ_mul] using Nat.mul_le_mul_right (compDelta body) hj
                    have hstep_n := (ihb (.cons inv sh) (.cons a0 ρ)
                      (N + exprDelta e + j * compDelta body)
                      (by omega) (fits_mono (by omega) hNF)
                      (envLevCapOk_cons hcinv hcap) (EnvLev_cons hva0 hlev)
                      (EnvLN_cons hna0 (EnvLN.mono (by omega) hln)) hb2 hok2).1 a ha'
                    have hstep_v := valLev_of_leB _ s2 inv hle
                      ((evalCompLev_sound hL200 hsum tight hSend hAll body (.cons inv sh) (.cons a0 ρ)
                        hb2 (EnvLev_cons hva0 hlev)).1 a ha')
                    exact ⟨hstep_v, NatLN.mono (by simp [Nat.add_mul]; omega) _ hstep_n⟩
              refine ⟨fun v hv => NatLN.mono (by omega) _ (hIter K le_rfl v hv).2,
                fits_mono (by omega) hNF, hfe, fun j hj a ha => ?_⟩
              obtain ⟨hva, hna⟩ := hIter j (Nat.le_of_lt hj) a ha
              have hmul : j * compDelta body + compDelta body ≤ K * compDelta body := by
                simpa [Nat.succ_mul] using Nat.mul_le_mul_right (compDelta body) hj
              exact ⟨valLev_natLN_valFitsW hbFits (fits_mono (by omega) hNF) h1 h2 h3 h4
                  hcinv hva hna,
                (ihb (.cons inv sh) (.cons a ρ) (N + exprDelta e + j * compDelta body)
                  (by omega) (fits_mono (by omega) hNF)
                  (envLevCapOk_cons hcinv hcap) (EnvLev_cons hva hlev)
                  (EnvLN_cons hna (EnvLN.mono (by omega) hln)) hb2 hok2).2⟩
  | @findM _ t0 K l p ihp =>
      intro sh sc ρ N hB hNF hcap hlev hln hc hok
      dsimp only [evalCompLev] at hc
      cases hl : evalExprLev sh l with
      | none => simp [hl] at hc
      | some sl =>
        simp only [hl] at hc
        cases hp : evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) p with
        | none => simp [hp] at hc
        | some sp =>
          obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
          dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
          obtain ⟨hnl, hfl⟩ := exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits l sh ρ N
            (by omega) (fits_mono (by omega) hNF) hcap hlev hln hl hok1
          have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hlev
          have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hcap hl
          refine ⟨fun v hv => ?_, fits_mono (by omega) hNF, hfl, fun x hx => ?_⟩
          · rcases v with _ | x
            · trivial
            · exact NatLN.mono (by omega) _
                (hnl.2 x (List.mem_of_mem_take (gsupp_findML_mem A _ _ x hv)))
          · have hx' := List.mem_of_mem_take hx
            exact (ihp (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) (N + exprDelta l)
              (by omega) (fits_mono (by omega) hNF)
              (envLevCapOk_cons hcl hcap) (EnvLev_cons (hvl x hx') hlev)
              (EnvLN_cons (hnl.2 x hx') (EnvLN.mono (by omega) hln)) hp hok2).2
  | @anyM _ t0 K l p ihp =>
      intro sh sc ρ N hB hNF hcap hlev hln hc hok
      dsimp only [evalCompLev] at hc
      cases hl : evalExprLev sh l with
      | none => simp [hl] at hc
      | some sl =>
        simp only [hl] at hc
        cases hp : evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) p with
        | none => simp [hp] at hc
        | some sp =>
          obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
          dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
          obtain ⟨hnl, hfl⟩ := exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits l sh ρ N
            (by omega) (fits_mono (by omega) hNF) hcap hlev hln hl hok1
          have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hlev
          have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hcap hl
          refine ⟨fun _ _ => trivial, fits_mono (by omega) hNF, hfl, fun x hx => ?_⟩
          have hx' := List.mem_of_mem_take hx
          exact (ihp (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) (N + exprDelta l)
            (by omega) (fits_mono (by omega) hNF)
            (envLevCapOk_cons hcl hcap) (EnvLev_cons (hvl x hx') hlev)
            (EnvLN_cons (hnl.2 x hx') (EnvLN.mono (by omega) hln)) hp hok2).2
  | @mapM _ t0 _ K l f ihf =>
      intro sh sc ρ N hB hNF hcap hlev hln hc hok
      dsimp only [evalCompLev] at hc
      cases hl : evalExprLev sh l with
      | none => simp [hl] at hc
      | some sl =>
        simp only [hl] at hc
        cases hf : evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) f with
        | none => simp [hf] at hc
        | some sf =>
          obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
          dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
          obtain ⟨hnl, hfl⟩ := exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits l sh ρ N
            (by omega) (fits_mono (by omega) hNF) hcap hlev hln hl hok1
          have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hlev
          have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hcap hl
          have step : ∀ x ∈ (l.eval ρ).take K,
              (∀ y ∈ gsupp pqAuthSigAndDdhIface A (wireEval f (.cons x ρ)),
                NatLN (N + exprDelta l + compDelta f) _ y) ∧
              compFitsW w sEnc A f (.cons x ρ) := fun x hx => by
            have hx' := List.mem_of_mem_take hx
            exact ihf (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) (N + exprDelta l)
              (by omega) (fits_mono (by omega) hNF)
              (envLevCapOk_cons hcl hcap) (EnvLev_cons (hvl x hx') hlev)
              (EnvLN_cons (hnl.2 x hx') (EnvLN.mono (by omega) hln)) hf hok2
          refine ⟨fun ys hys => ?_, fits_mono (by omega) hNF, hfl, fun x hx => (step x hx).2⟩
          obtain ⟨hlen, hmem⟩ := gsupp_mapML_mem A _ _ _ hys
          refine ⟨by have := List.length_take_le K (l.eval ρ); omega, fun y hy => ?_⟩
          obtain ⟨x, hx, hy'⟩ := hmem y hy
          exact NatLN.mono (by omega) _ ((step x hx).1 y hy')
  | @consumeFirstM _ t0 K l p mk ihp =>
      intro sh sc ρ N hB hNF hcap hlev hln hc hok
      dsimp only [evalCompLev] at hc
      cases hl : evalExprLev sh l with
      | none => simp [hl] at hc
      | some sl =>
        simp only [hl] at hc
        cases hp : evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl sh) p with
        | none => simp [hp] at hc
        | some sp =>
          cases hm : evalExprLev (EnvLevShp.cons (t := t0) sl sh) mk with
          | none => simp [hp, hm] at hc
          | some sm =>
            simp only [compLNOk, Bool.and_eq_true] at hok
            dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
            obtain ⟨hnl, hfl⟩ := exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits l sh ρ N
              (by omega) (fits_mono (by omega) hNF) hcap hlev hln hl hok.1.1
            have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hlev
            have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hcap hl
            have stepM : ∀ x ∈ (l.eval ρ).take K,
                NatLN (N + exprDelta l + exprDelta mk) t0 (mk.eval (.cons x ρ)) ∧
                  exprFitsW w sEnc mk (.cons x ρ) := fun x hx => by
              have hx' := List.mem_of_mem_take hx
              exact exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits mk (EnvLevShp.cons (t := t0) sl sh)
                (.cons x ρ) (N + exprDelta l) (by omega) (fits_mono (by omega) hNF)
                (envLevCapOk_cons hcl hcap) (EnvLev_cons (hvl x hx') hlev)
                (EnvLN_cons (hnl.2 x hx') (EnvLN.mono (by omega) hln)) hm hok.2
            refine ⟨fun v hv => ⟨trivial, ?_⟩, fits_mono (by omega) hNF, hfl, fun x hx => ?_⟩
            · obtain ⟨hlen, hmem⟩ := gsupp_consumeFirstML_mem A _ _ _ _ hv
              refine ⟨by have := List.length_take_le' K (l.eval ρ); have := hnl.1; omega, fun y hy => ?_⟩
              obtain ⟨x, hx, hy_eq | rfl⟩ := hmem y hy
              · rw [hy_eq]; exact NatLN.mono (by omega) _ (hnl.2 x (List.mem_of_mem_take hx))
              · exact NatLN.mono (by omega) _ (stepM x hx).1
            · have hx' := List.mem_of_mem_take hx
              exact ⟨(ihp (EnvLevShp.cons (t := t0) sl sh) (.cons x ρ) (N + exprDelta l)
                  (by omega) (fits_mono (by omega) hNF)
                  (envLevCapOk_cons hcl hcap) (EnvLev_cons (hvl x hx') hlev)
                  (EnvLN_cons (hnl.2 x hx') (EnvLN.mono (by omega) hln)) hp hok.1.2).2,
                (stepM x hx).2⟩
  | @foldM _ t0 b0 K l z f ihf =>
      intro sh sc ρ N hB hNF hcap hlev hln hc hok
      dsimp only [evalCompLev] at hc
      cases hl : evalExprLev sh l with
      | none => simp [hl] at hc
      | some sl =>
        cases hz : evalExprLev sh z with
        | none => simp [hl, hz] at hc
        | some sz =>
          simp only [hl, hz] at hc
          cases hf1 : evalCompLev spqrSendCap tight
              (EnvLevShp.cons (t := t0) sl (.cons sz sh)) f with
          | none => simp [hf1] at hc
          | some s1 =>
            simp only [hf1] at hc
            set inv := tyLevJoin b0 sz s1
            cases hf2 : evalCompLev spqrSendCap tight
                (EnvLevShp.cons (t := t0) sl (.cons inv sh)) f with
            | none => simp [hf2] at hc
            | some s2 =>
              simp only [hf2] at hc
              cases hle : tyLevLeB b0 s2 inv with
              | false => simp [hle] at hc
              | true =>
                simp only [compLNOk, Bool.and_eq_true] at hok
                dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
                obtain ⟨hnl, hfl⟩ := exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits l sh ρ N
                  (by omega) (fits_mono (by omega) hNF) hcap hlev hln hl hok.1.1
                obtain ⟨hnz, hfz⟩ := exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits z sh ρ N
                  (by omega) (fits_mono (by omega) hNF) hcap hlev hln hz hok.1.2
                have hvl := evalExprLev_sound hL200 hsum l sh ρ hl hlev
                have hvz : ValLev L1 L2 L3 L4 b0 inv (z.eval ρ) :=
                  valLev_join_left hsum b0 sz s1 (evalExprLev_sound hL200 hsum z sh ρ hz hlev)
                have hcl : tyLevCapOk t0 sl = true := evalExprLev_capOk l sh hcap hl
                have hcz := evalExprLev_capOk z sh hcap hz
                have hcinv : tyLevCapOk b0 inv = true := tyLevCapOk_join b0 sz s1 hcz
                  (evalCompLev_capOk hsCap tight f (EnvLevShp.cons (t := t0) sl (.cons sz sh))
                    (envLevCapOk_cons hcl (envLevCapOk_cons hcz hcap)) hf1)
                let N0 := N + exprDelta l + exprDelta z
                have hFold : ∀ xs : List t0.denote, xs.length ≤ K →
                    (∀ x ∈ xs, ValLev L1 L2 L3 L4 t0 (sl : TyLev t0) x ∧ NatLN (N + exprDelta l) t0 x) →
                    ∀ acc ∈ gsupp pqAuthSigAndDdhIface A
                      (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) xs),
                    ValLev L1 L2 L3 L4 b0 inv acc ∧ NatLN (N0 + xs.length * compDelta f) b0 acc := by
                  intro xs
                  induction xs using List.reverseRecOn with
                  | nil =>
                      intro _ _ acc hacc
                      dsimp only [foldML] at hacc
                      have heq : acc = z.eval ρ := mem_gsupp_pure hacc
                      rw [heq]; exact ⟨hvz, NatLN.mono (by dsimp only [N0]; omega) b0 hnz⟩
                  | append_singleton xs x ih =>
                      intro hlen hxs acc hacc
                      simp only [List.length_append, List.length_singleton] at hlen
                      rw [foldML_append_single] at hacc
                      obtain ⟨acc0, hacc0, hacc'⟩ := mem_gsupp_bind hacc
                      obtain ⟨hv0, hn0⟩ := ih (by omega)
                        (fun y hy => hxs y (List.mem_append_left _ hy)) acc0 hacc0
                      obtain ⟨hvx, hnx⟩ := hxs x (List.mem_append_right _ (by simp))
                      have hmul : xs.length * compDelta f + compDelta f ≤ K * compDelta f := by
                        simpa [Nat.succ_mul] using Nat.mul_le_mul_right (compDelta f) hlen
                      have hstep_n := (ihf (EnvLevShp.cons (t := t0) sl (.cons inv sh))
                        (.cons x (.cons acc0 ρ)) (N0 + xs.length * compDelta f)
                        (by dsimp only [N0]; omega)
                        (fits_mono (by dsimp only [N0]; omega) hNF)
                        (envLevCapOk_cons hcl (envLevCapOk_cons hcinv hcap))
                        (EnvLev_cons hvx (EnvLev_cons hv0 hlev))
                        (EnvLN_cons (NatLN.mono (by dsimp only [N0]; omega) t0 hnx)
                          (EnvLN_cons hn0 (EnvLN.mono (by dsimp only [N0]; omega) hln)))
                        hf2 hok.2).1 acc hacc'
                      have hstep_v := valLev_of_leB b0 s2 inv hle
                        ((evalCompLev_sound hL200 hsum tight hSend hAll f
                          (EnvLevShp.cons (t := t0) sl (.cons inv sh))
                          (.cons x (.cons acc0 ρ)) hf2 (EnvLev_cons hvx (EnvLev_cons hv0 hlev))).1 acc hacc')
                      exact ⟨hstep_v, NatLN.mono (by dsimp only [N0]; simp [Nat.add_mul]; omega) b0 hstep_n⟩
                have htake_len : ((l.eval ρ).take K).length ≤ K := List.length_take_le K (l.eval ρ)
                have htake_mem : ∀ x ∈ (l.eval ρ).take K,
                    ValLev L1 L2 L3 L4 t0 (sl : TyLev t0) x ∧ NatLN (N + exprDelta l) t0 x :=
                  fun x hx => ⟨hvl x (List.mem_of_mem_take hx), hnl.2 x (List.mem_of_mem_take hx)⟩
                have htake_mul : ((l.eval ρ).take K).length * compDelta f ≤ K * compDelta f :=
                  Nat.mul_le_mul_right _ htake_len
                refine ⟨fun v hv => NatLN.mono (by dsimp only [N0]; omega) b0
                    (hFold ((l.eval ρ).take K) htake_len htake_mem v hv).2,
                  fits_mono (by omega) hNF, hfl, hfz, fun j hj x hjx acc hacc => ?_⟩
                have hvx : ValLev L1 L2 L3 L4 t0 (sl : TyLev t0) x :=
                  hvl x (List.mem_of_getElem? hjx)
                have hnx : NatLN (N + exprDelta l) t0 x :=
                  hnl.2 x (List.mem_of_getElem? hjx)
                have hj_len : ((l.eval ρ).take j).length ≤ j := List.length_take_le j (l.eval ρ)
                obtain ⟨hvacc, hnacc⟩ := hFold ((l.eval ρ).take j)
                  (le_trans hj_len (Nat.le_of_lt hj))
                  (fun y hy => ⟨hvl y (List.mem_of_mem_take hy), hnl.2 y (List.mem_of_mem_take hy)⟩)
                  acc hacc
                have hj_mul : ((l.eval ρ).take j).length * compDelta f ≤ j * compDelta f :=
                  Nat.mul_le_mul_right _ hj_len
                have hnacc' : NatLN (N0 + j * compDelta f) b0 acc :=
                  NatLN.mono (by dsimp only [N0]; omega) b0 hnacc
                have hmul : j * compDelta f + compDelta f ≤ K * compDelta f := by
                  simpa [Nat.succ_mul] using Nat.mul_le_mul_right (compDelta f) hj
                exact ⟨valLev_natLN_valFitsW hbFits
                    (fits_mono (by dsimp only [N0]; omega) hNF) h1 h2 h3 h4 hcinv hvacc hnacc',
                  (ihf (EnvLevShp.cons (t := t0) sl (.cons inv sh)) (.cons x (.cons acc ρ))
                    (N0 + j * compDelta f)
                    (by dsimp only [N0]; omega)
                    (fits_mono (by dsimp only [N0]; omega) hNF)
                    (envLevCapOk_cons hcl (envLevCapOk_cons hcinv hcap))
                    (EnvLev_cons hvx (EnvLev_cons hvacc hlev))
                    (EnvLN_cons (NatLN.mono (by dsimp only [N0]; omega) t0 hnx)
                      (EnvLN_cons hnacc' (EnvLN.mono (by dsimp only [N0]; omega) hln)))
                    hf2 hok.2).2⟩

theorem valLev_zero_of_normL4 {L1 L2 L3 L4 : ℕ} :
    ∀ (t : Ty pqAtomicSig) (sh : TyLev t) {v : t.denote},
      ValLev L1 L2 L3 L4 t (tyLevNormL4 t sh) v → ValLev 0 0 0 L4 t (tyLevNormL4 t sh) v
  | .base s, sh, v, hv => by
      cases s with
      | pbytes _ | bytes _ =>
          dsimp only [ValLev, tyLevNormL4, baseLevNormL4] at hv ⊢
          rw [← BLen.eval_normL4_eq L1 L2 L3 L4]
          exact hv
      | _ => exact hv
  | .unit, _, _, _ | .bool, _, _, _ => trivial
  | .nat, _, _, hv => hv
  | .opt _, _, none, _ => trivial
  | .opt t, sh, some _, hv => valLev_zero_of_normL4 t sh hv
  | .prod t u, sh, _, hv =>
      ⟨valLev_zero_of_normL4 t sh.1 hv.1, valLev_zero_of_normL4 u sh.2 hv.2⟩
  | .sum t _, sh, .inl _, hv => valLev_zero_of_normL4 t sh.1 hv
  | .sum _ u, sh, .inr _, hv => valLev_zero_of_normL4 u sh.2 hv
  | .list t, sh, _, hv => fun x hx => valLev_zero_of_normL4 t sh (hv x hx)
  | .tbl t, sh, _, hv => fun i => valLev_zero_of_normL4 t sh (hv i)

private theorem envLevShp_get_liftRen {Γ Δ : List (Ty pqAtomicSig)} (t0 : Ty pqAtomicSig)
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (s0 : TyLev t0) (shΓ : EnvLevShp Γ) (shΔ : EnvLevShp Δ)
    (h : ∀ {a} (v : Var Γ a), shΔ.get (ξ v) = shΓ.get v) :
    ∀ {a} (v : Var (t0 :: Γ) a),
      (EnvLevShp.cons (t := t0) s0 shΔ).get
        (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ v) =
      (EnvLevShp.cons (t := t0) s0 shΓ).get v
  | _, .zero => rfl
  | _, .succ v => h v

theorem evalExprLev_rename {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a)
      (shΓ : EnvLevShp Γ) (shΔ : EnvLevShp Δ),
      (∀ {a} (v : Var Γ a), shΔ.get (ξ v) = shΓ.get v) →
      evalExprLev shΔ (exprRename ξ e) = evalExprLev shΓ e := by
  induction e with
  | var v => intro Δ ξ shΓ shΔ h; simp [exprRename, evalExprLev, h]
  | unit | bool _ | nat _ | none | nil => intro _ _ _ _ _; rfl
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
      intro Δ ξ shΓ shΔ h
      dsimp only [exprRename, evalExprLev]
      rw [iha ξ shΓ shΔ h, ihb ξ shΓ shΔ h]
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | len a iha | fst a iha
  | snd a iha | inl a iha | inr a iha | some a iha | op _ a iha | tconst a iha =>
      intro Δ ξ shΓ shΔ h
      dsimp only [exprRename, evalExprLev]
      rw [iha ξ shΓ shΔ h]
  | ite c a b ihc iha ihb | tset c a b ihc iha ihb =>
      intro Δ ξ shΓ shΔ h
      dsimp only [exprRename, evalExprLev]
      rw [ihc ξ shΓ shΔ h, iha ξ shΓ shΔ h, ihb ξ shΓ shΔ h]
  | @caseOpt _ t0 _ e n s ihe ihn ihs =>
      intro Δ ξ shΓ shΔ h
      dsimp only [exprRename, evalExprLev]
      rw [ihe ξ shΓ shΔ h]
      cases evalExprLev shΓ e with
      | none => rfl
      | some se =>
        dsimp only
        rw [ihn ξ shΓ shΔ h, ihs _ (EnvLevShp.cons (t := t0) se shΓ)
          (EnvLevShp.cons (t := t0) se shΔ) (envLevShp_get_liftRen t0 ξ se shΓ shΔ h)]
  | @caseSum _ t1 t2 _ e l r ihe ihl ihr =>
      intro Δ ξ shΓ shΔ h
      dsimp only [exprRename, evalExprLev]
      rw [ihe ξ shΓ shΔ h]
      cases evalExprLev shΓ e with
      | none => rfl
      | some se =>
        dsimp only
        rw [ihl _ (.cons se.1 shΓ) (.cons se.1 shΔ) (envLevShp_get_liftRen t1 ξ se.1 shΓ shΔ h),
            ihr _ (.cons se.2 shΓ) (.cons se.2 shΔ) (envLevShp_get_liftRen t2 ξ se.2 shΓ shΔ h)]
  | @letE _ t0 _ e b ihe ihb =>
      intro Δ ξ shΓ shΔ h
      dsimp only [exprRename, evalExprLev]
      rw [ihe ξ shΓ shΔ h]
      cases evalExprLev shΓ e with
      | none => rfl
      | some se =>
        exact ihb _ (.cons se shΓ) (.cons se shΔ) (envLevShp_get_liftRen t0 ξ se shΓ shΔ h)
  | @findB _ t0 _ l p ihl ihp | @anyB _ t0 _ l p ihl ihp | @mapB _ t0 _ _ l p ihl ihp =>
      intro Δ ξ shΓ shΔ h
      dsimp only [exprRename, evalExprLev]
      rw [ihl ξ shΓ shΔ h]
      cases evalExprLev shΓ l with
      | none => rfl
      | some sl =>
        dsimp only
        rw [ihp _ (EnvLevShp.cons (t := t0) sl shΓ) (EnvLevShp.cons (t := t0) sl shΔ)
          (envLevShp_get_liftRen t0 ξ sl shΓ shΔ h)]
  | @foldrB _ t0 u0 _ l z f ihl ihz ihf =>
      intro Δ ξ shΓ shΔ h
      dsimp only [exprRename, evalExprLev]
      rw [ihl ξ shΓ shΔ h, ihz ξ shΓ shΔ h]
      cases evalExprLev shΓ l with
      | none => rfl
      | some sl =>
        cases evalExprLev shΓ z with
        | none => rfl
        | some sz =>
          dsimp only
          rw [ihf _ (EnvLevShp.cons (t := t0) sl (.cons sz shΓ))
            (EnvLevShp.cons (t := t0) sl (.cons sz shΔ))
            (envLevShp_get_liftRen t0 _ sl _ _ (envLevShp_get_liftRen u0 ξ sz shΓ shΔ h))]
          cases evalExprLev (EnvLevShp.cons (t := t0) sl (.cons sz shΓ)) f with
          | none => rfl
          | some s1 =>
            dsimp only
            rw [ihf _ (EnvLevShp.cons (t := t0) sl (.cons (tyLevJoin u0 sz s1) shΓ))
              (EnvLevShp.cons (t := t0) sl (.cons (tyLevJoin u0 sz s1) shΔ))
              (envLevShp_get_liftRen t0 _ sl _ _
                (envLevShp_get_liftRen u0 ξ (tyLevJoin u0 sz s1) shΓ shΔ h))]

theorem evalCompLev_rename (spqrSendCap : ℕ) (tight : Bool)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a)
      (shΓ : EnvLevShp Γ) (shΔ : EnvLevShp Δ),
      (∀ {a} (v : Var Γ a), shΔ.get (ξ v) = shΓ.get v) →
      evalCompLev spqrSendCap tight shΔ (compRename ξ c) = evalCompLev spqrSendCap tight shΓ c := by
  induction c with
  | ret e => intro Δ ξ shΓ shΔ h; exact evalExprLev_rename e ξ shΓ shΔ h
  | @bind _ t0 _ c k ihc ihk =>
      intro Δ ξ shΓ shΔ h
      dsimp only [compRename, evalCompLev]
      rw [ihc ξ shΓ shΔ h]
      cases evalCompLev spqrSendCap tight shΓ c with
      | none => rfl
      | some sc =>
        exact ihk _ (.cons sc shΓ) (.cons sc shΔ) (envLevShp_get_liftRen t0 ξ sc shΓ shΔ h)
  | ite b c d ihc ihd =>
      intro Δ ξ shΓ shΔ h
      dsimp only [compRename, evalCompLev]
      rw [evalExprLev_rename b ξ shΓ shΔ h, ihc ξ shΓ shΔ h, ihd ξ shΓ shΔ h]
  | @caseOpt _ t0 _ e n s ihn ihs =>
      intro Δ ξ shΓ shΔ h
      dsimp only [compRename, evalCompLev]
      rw [evalExprLev_rename e ξ shΓ shΔ h]
      cases evalExprLev shΓ e with
      | none => rfl
      | some se =>
        dsimp only
        rw [ihn ξ shΓ shΔ h, ihs _ (EnvLevShp.cons (t := t0) se shΓ)
          (EnvLevShp.cons (t := t0) se shΔ) (envLevShp_get_liftRen t0 ξ se shΓ shΔ h)]
  | @caseSum _ t1 t2 _ e l r ihl ihr =>
      intro Δ ξ shΓ shΔ h
      dsimp only [compRename, evalCompLev]
      rw [evalExprLev_rename e ξ shΓ shΔ h]
      cases evalExprLev shΓ e with
      | none => rfl
      | some se =>
        dsimp only
        rw [ihl _ (.cons se.1 shΓ) (.cons se.1 shΔ) (envLevShp_get_liftRen t1 ξ se.1 shΓ shΔ h),
            ihr _ (.cons se.2 shΓ) (.cons se.2 shΔ) (envLevShp_get_liftRen t2 ξ se.2 shΓ shΔ h)]
  | sample _ e | query _ e =>
      intro Δ ξ shΓ shΔ h
      dsimp only [compRename, evalCompLev]
      rw [evalExprLev_rename e ξ shΓ shΔ h]
  | @iter _ t0 _ e body ihb =>
      intro Δ ξ shΓ shΔ h
      dsimp only [compRename, evalCompLev]
      rw [evalExprLev_rename e ξ shΓ shΔ h]
      cases evalExprLev shΓ e with
      | none => rfl
      | some se =>
        dsimp only
        rw [ihb _ (.cons se shΓ) (.cons se shΔ) (envLevShp_get_liftRen t0 ξ se shΓ shΔ h)]
        cases evalCompLev spqrSendCap tight (.cons se shΓ) body with
        | none => rfl
        | some s1 =>
          dsimp only
          rw [ihb _ (.cons (tyLevJoin t0 se s1) shΓ) (.cons (tyLevJoin t0 se s1) shΔ)
            (envLevShp_get_liftRen t0 ξ (tyLevJoin t0 se s1) shΓ shΔ h)]
  | @findM _ t0 _ l p ihp | @anyM _ t0 _ l p ihp | @mapM _ t0 _ _ l p ihp =>
      intro Δ ξ shΓ shΔ h
      dsimp only [compRename, evalCompLev]
      rw [evalExprLev_rename l ξ shΓ shΔ h]
      cases evalExprLev shΓ l with
      | none => rfl
      | some sl =>
        dsimp only
        rw [ihp _ (EnvLevShp.cons (t := t0) sl shΓ) (EnvLevShp.cons (t := t0) sl shΔ)
          (envLevShp_get_liftRen t0 ξ sl shΓ shΔ h)]
  | @consumeFirstM _ t0 _ l p mk ihp =>
      intro Δ ξ shΓ shΔ h
      dsimp only [compRename, evalCompLev]
      rw [evalExprLev_rename l ξ shΓ shΔ h]
      cases evalExprLev shΓ l with
      | none => rfl
      | some sl =>
        dsimp only
        rw [ihp _ (EnvLevShp.cons (t := t0) sl shΓ) (EnvLevShp.cons (t := t0) sl shΔ)
          (envLevShp_get_liftRen t0 ξ sl shΓ shΔ h),
          evalExprLev_rename mk _ (EnvLevShp.cons (t := t0) sl shΓ)
          (EnvLevShp.cons (t := t0) sl shΔ) (envLevShp_get_liftRen t0 ξ sl shΓ shΔ h)]
  | @foldM _ t0 b0 _ l z f ihf =>
      intro Δ ξ shΓ shΔ h
      dsimp only [compRename, evalCompLev]
      rw [evalExprLev_rename l ξ shΓ shΔ h, evalExprLev_rename z ξ shΓ shΔ h]
      cases evalExprLev shΓ l with
      | none => rfl
      | some sl =>
        cases evalExprLev shΓ z with
        | none => rfl
        | some sz =>
          dsimp only
          rw [ihf _ (EnvLevShp.cons (t := t0) sl (.cons sz shΓ))
            (EnvLevShp.cons (t := t0) sl (.cons sz shΔ))
            (envLevShp_get_liftRen t0 _ sl _ _ (envLevShp_get_liftRen b0 ξ sz shΓ shΔ h))]
          cases evalCompLev spqrSendCap tight (EnvLevShp.cons (t := t0) sl (.cons sz shΓ)) f with
          | none => rfl
          | some s1 =>
            dsimp only
            rw [ihf _ (EnvLevShp.cons (t := t0) sl (.cons (tyLevJoin b0 sz s1) shΓ))
              (EnvLevShp.cons (t := t0) sl (.cons (tyLevJoin b0 sz s1) shΔ))
              (envLevShp_get_liftRen t0 _ sl _ _
                (envLevShp_get_liftRen b0 ξ (tyLevJoin b0 sz s1) shΓ shΔ h))]

theorem isNatLit?_rename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ t) :
    isNatLit? (exprRename ξ e) = isNatLit? e := by
  cases e <;> rfl

theorem exprLNOk_rename {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      exprLNOk (exprRename ξ e) = exprLNOk e := by
  induction e <;> intro Δ ξ <;> simp [exprRename, exprLNOk, isNatLit?_rename, *]

theorem compLNOk_rename {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      compLNOk (compRename ξ c) = compLNOk c := by
  induction c <;> intro Δ ξ <;> simp [compRename, compLNOk, exprLNOk_rename, *]

theorem BLen.eval_zero_le (L1 L2 L3 L4 : ℕ) (b : BLen) :
    b.eval 0 0 0 L4 ≤ b.eval L1 L2 L3 L4 := by
  simp only [BLen.eval]; omega

theorem valLev_mono_L123 (L1 L2 L3 L4 : ℕ) :
    ∀ (t : Ty pqAtomicSig) (sh : TyLev t) {v : t.denote},
      ValLev 0 0 0 L4 t sh v → ValLev L1 L2 L3 L4 t sh v
  | .base s, sh, v, hv => by
      cases s with
      | pbytes _ | bytes _ =>
          exact le_trans hv (BLen.eval_zero_le L1 L2 L3 L4 sh)
      | _ => exact hv
  | .unit, _, _, _ | .bool, _, _, _ => trivial
  | .nat, _, _, hv => hv
  | .opt _, _, none, _ => trivial
  | .opt t, sh, some _, hv => valLev_mono_L123 L1 L2 L3 L4 t sh hv
  | .prod t u, sh, _, hv =>
      ⟨valLev_mono_L123 L1 L2 L3 L4 t sh.1 hv.1, valLev_mono_L123 L1 L2 L3 L4 u sh.2 hv.2⟩
  | .sum t _, sh, .inl _, hv => valLev_mono_L123 L1 L2 L3 L4 t sh.1 hv
  | .sum _ u, sh, .inr _, hv => valLev_mono_L123 L1 L2 L3 L4 u sh.2 hv
  | .list t, sh, _, hv => fun x hx => valLev_mono_L123 L1 L2 L3 L4 t sh (hv x hx)
  | .tbl t, sh, _, hv => fun i => valLev_mono_L123 L1 L2 L3 L4 t sh (hv i)

/-- Postcondition-checking `Bool` evaluator: splits `.ite`, `.caseOpt`, and `.caseSum` without
constructing `tyLevJoin` thunk trees on tail branches. Compiled structurally on `c`. -/
@[expose] def checkCompPostAux (spqrSendCap : ℕ) (tight : Bool) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqAuthSigAndDdhIface Γ t → EnvLevShp Γ → TyLev t → Bool
  | _, _, .ret e, sh, post =>
      match evalExprLev sh e with
      | some se => tyLevLeB _ (tyLevNormL4 _ se) post
      | none => false
  | _, _, .bind c1 k, sh, post =>
      match evalCompLev spqrSendCap tight sh c1 with
      | some sc => checkCompPostAux spqrSendCap tight k (.cons sc sh) post
      | none => false
  | _, _, .ite b c1 d, sh, post =>
      match evalExprLev sh b with
      | some _ =>
          checkCompPostAux spqrSendCap tight c1 sh post &&
            checkCompPostAux spqrSendCap tight d sh post
      | none => false
  | _, _, .caseOpt (t := t0) e n s, sh, post =>
      match evalExprLev sh e with
      | some se =>
          checkCompPostAux spqrSendCap tight n sh post &&
            checkCompPostAux spqrSendCap tight s (EnvLevShp.cons (t := t0) se sh) post
      | none => false
  | _, _, .caseSum e l r, sh, post =>
      match evalExprLev sh e with
      | some se =>
          checkCompPostAux spqrSendCap tight l (.cons se.1 sh) post &&
            checkCompPostAux spqrSendCap tight r (.cons se.2 sh) post
      | none => false
  | _, _, .sample s e, sh, post =>
      match evalCompLev spqrSendCap tight sh (.sample s e) with
      | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post
      | none => false
  | _, _, .query g e, sh, post =>
      match evalCompLev spqrSendCap tight sh (.query g e) with
      | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post
      | none => false
  | _, _, .iter n e body, sh, post =>
      match evalCompLev spqrSendCap tight sh (.iter n e body) with
      | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post
      | none => false
  | _, _, .findM K l p, sh, post =>
      match evalCompLev spqrSendCap tight sh (.findM K l p) with
      | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post
      | none => false
  | _, _, .anyM K l p, sh, post =>
      match evalCompLev spqrSendCap tight sh (.anyM K l p) with
      | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post
      | none => false
  | _, _, .mapM K l f, sh, post =>
      match evalCompLev spqrSendCap tight sh (.mapM K l f) with
      | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post
      | none => false
  | _, _, .consumeFirstM K l p mk, sh, post =>
      match evalCompLev spqrSendCap tight sh (.consumeFirstM K l p mk) with
      | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post
      | none => false
  | _, _, .foldM K l z f, sh, post =>
      match evalCompLev spqrSendCap tight sh (.foldM K l z f) with
      | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post
      | none => false

@[expose] def checkCompPost (spqrSendCap : ℕ) (tight : Bool)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (sh : EnvLevShp Γ) (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (post : TyLev t) : Bool :=
  checkCompPostAux spqrSendCap tight c sh post

theorem checkCompPost_rename (spqrSendCap : ℕ) (tight : Bool)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a)
      (shΓ : EnvLevShp Γ) (shΔ : EnvLevShp Δ),
      (∀ {a} (v : Var Γ a), shΔ.get (ξ v) = shΓ.get v) →
      ∀ (post : TyLev t),
      checkCompPost spqrSendCap tight shΔ (compRename ξ c) post =
        checkCompPost spqrSendCap tight shΓ c post := by
  induction c with
  | ret e =>
      intro Δ ξ shΓ shΔ h post
      dsimp only [compRename, checkCompPost, checkCompPostAux]
      rw [evalExprLev_rename e ξ shΓ shΔ h]
  | @bind _ t0 _ c k _ ihk =>
      intro Δ ξ shΓ shΔ h post
      dsimp only [compRename, checkCompPost, checkCompPostAux]
      rw [evalCompLev_rename spqrSendCap tight c ξ shΓ shΔ h]
      cases evalCompLev spqrSendCap tight shΓ c with
      | none => rfl
      | some sc =>
        exact ihk _ (.cons sc shΓ) (.cons sc shΔ) (envLevShp_get_liftRen t0 ξ sc shΓ shΔ h) post
  | ite b c d ihc ihd =>
      intro Δ ξ shΓ shΔ h post
      dsimp only [compRename, checkCompPost, checkCompPostAux]
      rw [evalExprLev_rename b ξ shΓ shΔ h]
      cases evalExprLev shΓ b with
      | none => rfl
      | some _ =>
        dsimp only
        exact congrArg₂ Bool.and (ihc ξ shΓ shΔ h post) (ihd ξ shΓ shΔ h post)
  | @caseOpt _ t0 _ e n s ihn ihs =>
      intro Δ ξ shΓ shΔ h post
      dsimp only [compRename, checkCompPost, checkCompPostAux]
      rw [evalExprLev_rename e ξ shΓ shΔ h]
      cases evalExprLev shΓ e with
      | none => rfl
      | some se =>
        dsimp only
        exact congrArg₂ Bool.and (ihn ξ shΓ shΔ h post)
          (ihs _ (EnvLevShp.cons (t := t0) se shΓ)
            (EnvLevShp.cons (t := t0) se shΔ) (envLevShp_get_liftRen t0 ξ se shΓ shΔ h) post)
  | @caseSum _ t1 t2 _ e l r ihl ihr =>
      intro Δ ξ shΓ shΔ h post
      dsimp only [compRename, checkCompPost, checkCompPostAux]
      rw [evalExprLev_rename e ξ shΓ shΔ h]
      cases evalExprLev shΓ e with
      | none => rfl
      | some se =>
        dsimp only
        exact congrArg₂ Bool.and
          (ihl _ (.cons se.1 shΓ) (.cons se.1 shΔ) (envLevShp_get_liftRen t1 ξ se.1 shΓ shΔ h) post)
          (ihr _ (.cons se.2 shΓ) (.cons se.2 shΔ) (envLevShp_get_liftRen t2 ξ se.2 shΓ shΔ h) post)
  | sample s e =>
      intro Δ ξ shΓ shΔ h post
      change (match evalCompLev spqrSendCap tight shΔ (compRename ξ (.sample s e)) with
          | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post | none => false) =
        (match evalCompLev spqrSendCap tight shΓ (.sample s e) with
          | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post | none => false)
      rw [evalCompLev_rename spqrSendCap tight (.sample s e) ξ shΓ shΔ h]
  | query g e =>
      intro Δ ξ shΓ shΔ h post
      change (match evalCompLev spqrSendCap tight shΔ (compRename ξ (.query g e)) with
          | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post | none => false) =
        (match evalCompLev spqrSendCap tight shΓ (.query g e) with
          | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post | none => false)
      rw [evalCompLev_rename spqrSendCap tight (.query g e) ξ shΓ shΔ h]
  | iter n e body _ =>
      intro Δ ξ shΓ shΔ h post
      change (match evalCompLev spqrSendCap tight shΔ (compRename ξ (.iter n e body)) with
          | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post | none => false) =
        (match evalCompLev spqrSendCap tight shΓ (.iter n e body) with
          | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post | none => false)
      rw [evalCompLev_rename spqrSendCap tight (.iter n e body) ξ shΓ shΔ h]
  | findM K l p _ =>
      intro Δ ξ shΓ shΔ h post
      change (match evalCompLev spqrSendCap tight shΔ (compRename ξ (.findM K l p)) with
          | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post | none => false) =
        (match evalCompLev spqrSendCap tight shΓ (.findM K l p) with
          | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post | none => false)
      rw [evalCompLev_rename spqrSendCap tight (.findM K l p) ξ shΓ shΔ h]
  | anyM K l p _ =>
      intro Δ ξ shΓ shΔ h post
      change (match evalCompLev spqrSendCap tight shΔ (compRename ξ (.anyM K l p)) with
          | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post | none => false) =
        (match evalCompLev spqrSendCap tight shΓ (.anyM K l p) with
          | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post | none => false)
      rw [evalCompLev_rename spqrSendCap tight (.anyM K l p) ξ shΓ shΔ h]
  | mapM K l f _ =>
      intro Δ ξ shΓ shΔ h post
      change (match evalCompLev spqrSendCap tight shΔ (compRename ξ (.mapM K l f)) with
          | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post | none => false) =
        (match evalCompLev spqrSendCap tight shΓ (.mapM K l f) with
          | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post | none => false)
      rw [evalCompLev_rename spqrSendCap tight (.mapM K l f) ξ shΓ shΔ h]
  | consumeFirstM K l p mk _ =>
      intro Δ ξ shΓ shΔ h post
      change (match evalCompLev spqrSendCap tight shΔ (compRename ξ (.consumeFirstM K l p mk)) with
          | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post | none => false) =
        (match evalCompLev spqrSendCap tight shΓ (.consumeFirstM K l p mk) with
          | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post | none => false)
      rw [evalCompLev_rename spqrSendCap tight (.consumeFirstM K l p mk) ξ shΓ shΔ h]
  | foldM K l z f _ =>
      intro Δ ξ shΓ shΔ h post
      change (match evalCompLev spqrSendCap tight shΔ (compRename ξ (.foldM K l z f)) with
          | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post | none => false) =
        (match evalCompLev spqrSendCap tight shΓ (.foldM K l z f) with
          | some sc => tyLevLeB _ (tyLevNormL4 _ sc) post | none => false)
      rw [evalCompLev_rename spqrSendCap tight (.foldM K l z f) ξ shΓ shΔ h]

theorem checkCompPost_sound {w L1 L2 L3 L4 L spqrSendCap : ℕ}
    (hsCap : spqrSendCap ≤ 4000000)
    (hL : L ≤ 2 ^ 192)
    (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L) (h4 : L4 ≤ L)
    (hsum : L1 + L2 + L3 ≤ L4)
    (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * L + 16) + 1)))
    (tight : Bool) {capG : pqAuthSigAndDdhIface.Tag → ℕ}
    (hSend : ∀ p c, capG (.inl (.inr (.spqrInitSend p c))) ≤ spqrSendCap * 9)
    (hAll : ∀ g, capG g ≤ auAuthSigDdhCapG authAnsCap g) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
      (sh : EnvLevShp Γ) (post : TyLev t) (ρ : Env Γ) (N : ℕ),
      9000000000 + 10 * L + sumCapsComp c ≤ N →
      Fits w (N + compDelta c + 1) →
      envLevCapOk sh = true →
      EnvLev L1 L2 L3 L4 sh ρ →
      EnvLN N ρ →
      checkCompPost spqrSendCap tight sh c post = true →
      compLNOk c = true →
      (∀ v ∈ gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG) (wireEval c ρ),
        ValLev 0 0 0 L4 t post v ∧ NatLN (N + compDelta c) t v) ∧
      compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) (AuSigQArgInv L4 tight) c ρ ∧
      compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge capG) c ρ := by
  have hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194 := by omega
  have leaf_eval : ∀ {Γ' : List (Ty pqAtomicSig)} {t' : Ty pqAtomicSig}
      (c' : Comp pqAtomicOps pqAuthSigAndDdhIface Γ' t')
      (sh' : EnvLevShp Γ') (post' : TyLev t') (ρ' : Env Γ') (N' : ℕ)
      (sc : TyLev t'),
      evalCompLev spqrSendCap tight sh' c' = some sc →
      9000000000 + 10 * L + sumCapsComp c' ≤ N' →
      Fits w (N' + compDelta c' + 1) →
      envLevCapOk sh' = true →
      EnvLev L1 L2 L3 L4 sh' ρ' →
      EnvLN N' ρ' →
      tyLevLeB t' (tyLevNormL4 t' sc) post' = true →
      compLNOk c' = true →
      (∀ v ∈ gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG) (wireEval c' ρ'),
        ValLev 0 0 0 L4 t' post' v ∧ NatLN (N' + compDelta c') t' v) ∧
      compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) (AuSigQArgInv L4 tight) c' ρ' ∧
      compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge capG) c' ρ' := by
    intro Γ' t' c' sh' post' ρ' N' sc hc hB hNF hcap hlev hln hchk hok
    obtain ⟨hvc, hqc⟩ := evalCompLev_sound hL200 hsum tight hSend hAll c' sh' ρ' hc hlev
    obtain ⟨hnc, hfc⟩ := compLN_fitsW_sound hsCap hL h1 h2 h3 h4 hsum hbFits hioFits tight
      hSend hAll c' sh' ρ' N' hB hNF hcap hlev hln hc hok
    refine ⟨fun v hv => ⟨?_, hnc v hv⟩, hqc, hfc⟩
    exact valLev_of_leB t' _ post' hchk
      (valLev_zero_of_normL4 t' sc (valLev_normL4 hsum t' sc (hvc v hv)))
  intro Γ t c
  induction c with
  | ret e =>
      intro sh post ρ N hB hNF hcap hlev hln hchk hok
      unfold checkCompPost checkCompPostAux at hchk
      dsimp only [checkCompPost, checkCompPostAux, sumCapsComp, compDelta] at hchk hB hNF ⊢
      cases he : evalExprLev sh e with
      | none => rw [he] at hchk; cases hchk
      | some se =>
        rw [he] at hchk; dsimp only at hchk
        obtain ⟨hne, hfe⟩ := exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits e sh ρ N
          hB hNF hcap hlev hln he hok
        have hve := evalExprLev_sound hL200 hsum e sh ρ he hlev
        refine ⟨fun v hv => ?_, trivial, hfe⟩
        have heq : v = e.eval ρ := mem_gsupp_pure hv; rw [heq]
        exact ⟨valLev_of_leB _ _ post hchk (valLev_zero_of_normL4 _ se (valLev_normL4 hsum _ se hve)),
          hne⟩
  | bind c k _ ihk =>
      intro sh post ρ N hB hNF hcap hlev hln hchk hok
      unfold checkCompPost checkCompPostAux at hchk
      cases hc : evalCompLev spqrSendCap tight sh c with
      | none => rw [hc] at hchk; cases hchk
      | some sc =>
        rw [hc] at hchk; dsimp only at hchk
        obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
        dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
        obtain ⟨hvc, hqc⟩ := evalCompLev_sound hL200 hsum tight hSend hAll c sh ρ hc hlev
        obtain ⟨hnc, hfc⟩ := compLN_fitsW_sound hsCap hL h1 h2 h3 h4 hsum hbFits hioFits tight
          hSend hAll c sh ρ N (by omega) (fits_mono (by omega) hNF) hcap hlev hln hc hok1
        have hcs0 := evalCompLev_capOk hsCap tight c sh hcap hc
        have step := fun x hx => ihk (.cons sc sh) post (.cons x ρ) (N + compDelta c)
          (by omega) (fits_mono (by omega) hNF)
          (envLevCapOk_cons hcs0 hcap) (EnvLev_cons (hvc x hx) hlev)
          (EnvLN_cons (hnc x hx) (EnvLN.mono (by omega) hln)) hchk hok2
        refine ⟨fun v hv => ?_, ⟨hqc, fun x hx => (step x hx).2.1⟩,
          ⟨hfc, fun x hx => ⟨valLev_natLN_valFitsW hbFits (fits_mono (by omega) hNF)
            h1 h2 h3 h4 hcs0 (hvc x hx) (hnc x hx), (step x hx).2.2⟩⟩⟩
        obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
        obtain ⟨hvpost, hvn⟩ := (step x hx).1 v hv'
        exact ⟨hvpost, NatLN.mono (by omega) _ hvn⟩
  | ite b c d ihc ihd =>
      intro sh post ρ N hB hNF hcap hlev hln hchk hok
      unfold checkCompPost checkCompPostAux at hchk
      cases hb : evalExprLev sh b with
      | none => rw [hb] at hchk; cases hchk
      | some sb =>
        rw [hb] at hchk; simp only [Bool.and_eq_true] at hchk
        simp only [compLNOk, Bool.and_eq_true] at hok
        dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
        obtain ⟨_, hfb⟩ := exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits b sh ρ N
          (by omega) (fits_mono (by omega) hNF) hcap hlev hln hb hok.1.1
        simp only [wireEval, compQFit, compFitsW]
        cases hbv : b.eval ρ
        · simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hr, hq, hf⟩ := ihd sh post ρ N (by omega) (fits_mono (by omega) hNF)
            hcap hlev hln hchk.2 hok.2
          exact ⟨fun v hv => ⟨(hr v hv).1, NatLN.mono (by omega) _ (hr v hv).2⟩, hq, hfb, hf⟩
        · simp only [↓reduceIte]
          obtain ⟨hr, hq, hf⟩ := ihc sh post ρ N (by omega) (fits_mono (by omega) hNF)
            hcap hlev hln hchk.1 hok.1.2
          exact ⟨fun v hv => ⟨(hr v hv).1, NatLN.mono (by omega) _ (hr v hv).2⟩, hq, hfb, hf⟩
  | @caseOpt _ t0 _ e n s0 ihn ihs =>
      intro sh post ρ N hB hNF hcap hlev hln hchk hok
      unfold checkCompPost checkCompPostAux at hchk
      cases he : evalExprLev sh e with
      | none => rw [he] at hchk; cases hchk
      | some se =>
        rw [he] at hchk; simp only [Bool.and_eq_true] at hchk
        simp only [compLNOk, Bool.and_eq_true] at hok
        dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
        obtain ⟨hne, hfe⟩ := exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits e sh ρ N
          (by omega) (fits_mono (by omega) hNF) hcap hlev hln he hok.1.1
        have hve := evalExprLev_sound hL200 hsum e sh ρ he hlev
        have hce : tyLevCapOk t0 se = true := evalExprLev_capOk e sh hcap he
        simp only [wireEval, compQFit, compFitsW]
        rcases hex : e.eval ρ with _ | x
        · obtain ⟨hr, hq, hf⟩ := ihn sh post ρ N (by omega) (fits_mono (by omega) hNF)
            hcap hlev hln hchk.1 hok.1.2
          exact ⟨fun v hv => ⟨(hr v hv).1, NatLN.mono (by omega) _ (hr v hv).2⟩, hq, hfe, hf⟩
        · rw [hex] at hve hne
          obtain ⟨hr, hq, hf⟩ := ihs (EnvLevShp.cons (t := t0) se sh) post (.cons x ρ)
            (N + exprDelta e) (by omega) (fits_mono (by omega) hNF)
            (envLevCapOk_cons hce hcap) (EnvLev_cons hve hlev)
            (EnvLN_cons hne (EnvLN.mono (by omega) hln)) hchk.2 hok.2
          exact ⟨fun v hv => ⟨(hr v hv).1, NatLN.mono (by omega) _ (hr v hv).2⟩, hq, hfe, hf⟩
  | caseSum e l r ihl ihr =>
      intro sh post ρ N hB hNF hcap hlev hln hchk hok
      unfold checkCompPost checkCompPostAux at hchk
      cases he : evalExprLev sh e with
      | none => rw [he] at hchk; cases hchk
      | some se =>
        rw [he] at hchk; simp only [Bool.and_eq_true] at hchk
        simp only [compLNOk, Bool.and_eq_true] at hok
        dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
        obtain ⟨hne, hfe⟩ := exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits e sh ρ N
          (by omega) (fits_mono (by omega) hNF) hcap hlev hln he hok.1.1
        have hve := evalExprLev_sound hL200 hsum e sh ρ he hlev
        have ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp (evalExprLev_capOk e sh hcap he)
        simp only [wireEval, compQFit, compFitsW]
        rcases hex : e.eval ρ with x | y
        · rw [hex] at hve hne
          obtain ⟨hr, hq, hf⟩ := ihl (.cons se.1 sh) post (.cons x ρ) (N + exprDelta e)
            (by omega) (fits_mono (by omega) hNF)
            (envLevCapOk_cons hc1 hcap) (EnvLev_cons hve hlev)
            (EnvLN_cons hne (EnvLN.mono (by omega) hln)) hchk.1 hok.1.2
          exact ⟨fun v hv => ⟨(hr v hv).1, NatLN.mono (by omega) _ (hr v hv).2⟩, hq, hfe, hf⟩
        · rw [hex] at hve hne
          obtain ⟨hr, hq, hf⟩ := ihr (.cons se.2 sh) post (.cons y ρ) (N + exprDelta e)
            (by omega) (fits_mono (by omega) hNF)
            (envLevCapOk_cons hc2 hcap) (EnvLev_cons hve hlev)
            (EnvLN_cons hne (EnvLN.mono (by omega) hln)) hchk.2 hok.2
          exact ⟨fun v hv => ⟨(hr v hv).1, NatLN.mono (by omega) _ (hr v hv).2⟩, hq, hfe, hf⟩
  | sample s e =>
      intro sh post ρ N hB hNF hcap hlev hln hchk hok
      unfold checkCompPost checkCompPostAux at hchk
      cases hc : evalCompLev spqrSendCap tight sh (.sample s e) with
      | none => rw [hc] at hchk; cases hchk
      | some sc =>
        rw [hc] at hchk; dsimp only at hchk
        exact leaf_eval (.sample s e) sh post ρ N sc hc hB hNF hcap hlev hln hchk hok
  | query g e =>
      intro sh post ρ N hB hNF hcap hlev hln hchk hok
      unfold checkCompPost checkCompPostAux at hchk
      cases hc : evalCompLev spqrSendCap tight sh (.query g e) with
      | none => rw [hc] at hchk; cases hchk
      | some sc =>
        rw [hc] at hchk; dsimp only at hchk
        exact leaf_eval (.query g e) sh post ρ N sc hc hB hNF hcap hlev hln hchk hok
  | iter n e body _ =>
      intro sh post ρ N hB hNF hcap hlev hln hchk hok
      unfold checkCompPost checkCompPostAux at hchk
      cases hc : evalCompLev spqrSendCap tight sh (.iter n e body) with
      | none => rw [hc] at hchk; cases hchk
      | some sc =>
        rw [hc] at hchk; dsimp only at hchk
        exact leaf_eval (.iter n e body) sh post ρ N sc hc hB hNF hcap hlev hln hchk hok
  | findM K l p _ =>
      intro sh post ρ N hB hNF hcap hlev hln hchk hok
      unfold checkCompPost checkCompPostAux at hchk
      cases hc : evalCompLev spqrSendCap tight sh (.findM K l p) with
      | none => rw [hc] at hchk; cases hchk
      | some sc =>
        rw [hc] at hchk; dsimp only at hchk
        exact leaf_eval (.findM K l p) sh post ρ N sc hc hB hNF hcap hlev hln hchk hok
  | anyM K l p _ =>
      intro sh post ρ N hB hNF hcap hlev hln hchk hok
      unfold checkCompPost checkCompPostAux at hchk
      cases hc : evalCompLev spqrSendCap tight sh (.anyM K l p) with
      | none => rw [hc] at hchk; cases hchk
      | some sc =>
        rw [hc] at hchk; dsimp only at hchk
        exact leaf_eval (.anyM K l p) sh post ρ N sc hc hB hNF hcap hlev hln hchk hok
  | mapM K l f _ =>
      intro sh post ρ N hB hNF hcap hlev hln hchk hok
      unfold checkCompPost checkCompPostAux at hchk
      cases hc : evalCompLev spqrSendCap tight sh (.mapM K l f) with
      | none => rw [hc] at hchk; cases hchk
      | some sc =>
        rw [hc] at hchk; dsimp only at hchk
        exact leaf_eval (.mapM K l f) sh post ρ N sc hc hB hNF hcap hlev hln hchk hok
  | consumeFirstM K l p mk _ =>
      intro sh post ρ N hB hNF hcap hlev hln hchk hok
      unfold checkCompPost checkCompPostAux at hchk
      cases hc : evalCompLev spqrSendCap tight sh (.consumeFirstM K l p mk) with
      | none => rw [hc] at hchk; cases hchk
      | some sc =>
        rw [hc] at hchk; dsimp only at hchk
        exact leaf_eval (.consumeFirstM K l p mk) sh post ρ N sc hc hB hNF hcap hlev hln hchk hok
  | foldM K l z f _ =>
      intro sh post ρ N hB hNF hcap hlev hln hchk hok
      unfold checkCompPost checkCompPostAux at hchk
      cases hc : evalCompLev spqrSendCap tight sh (.foldM K l z f) with
      | none => rw [hc] at hchk; cases hchk
      | some sc =>
        rw [hc] at hchk; dsimp only at hchk
        exact leaf_eval (.foldM K l z f) sh post ρ N sc hc hB hNF hcap hlev hln hchk hok

/-- Compositional postcondition derivation tree allowing `.bind`, `.ite`, `.caseSum`, and
syntactic `compRename` stripping (`CheckPostGen.rename`) without evaluating `compRename` or
10-way `tyLevJoin`s in the kernel. -/
inductive CheckPostGen (spqrSendCap : ℕ) (tight : Bool) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    EnvLevShp Γ → Comp pqAtomicOps pqAuthSigAndDdhIface Γ t → TyLev t → Prop
  | leaf {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
      {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t} {post : TyLev t} :
      checkCompPost spqrSendCap tight sh c post = true →
      CheckPostGen spqrSendCap tight sh c post
  | bind {Γ : List (Ty pqAtomicSig)} {t0 t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
      {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t0}
      {k : Comp pqAtomicOps pqAuthSigAndDdhIface (t0 :: Γ) t}
      {mid : TyLev t0} {post : TyLev t} :
      tyLevCapOk t0 mid = true →
      CheckPostGen spqrSendCap tight sh c mid →
      CheckPostGen spqrSendCap tight (.cons mid sh) k post →
      CheckPostGen spqrSendCap tight sh (.bind c k) post
  | letExpr {Γ : List (Ty pqAtomicSig)} {t0 t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
      {e : Expr pqAtomicOps Γ t0} {se : TyLev t0}
      {k : Comp pqAtomicOps pqAuthSigAndDdhIface (t0 :: Γ) t} {post : TyLev t} :
      evalExprLev sh e = some se →
      CheckPostGen spqrSendCap tight (.cons se sh) k post →
      CheckPostGen spqrSendCap tight sh (.bind (.ret e) k) post
  | ite {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
      {b : Expr pqAtomicOps Γ .bool}
      {c d : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t} {post : TyLev t} :
      evalExprLev sh b = some () →
      CheckPostGen spqrSendCap tight sh c post →
      CheckPostGen spqrSendCap tight sh d post →
      CheckPostGen spqrSendCap tight sh (.ite b c d) post
  | caseSum {Γ : List (Ty pqAtomicSig)} {t1 t2 t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
      {e : Expr pqAtomicOps Γ (.sum t1 t2)} {s1 : TyLev t1} {s2 : TyLev t2}
      {l : Comp pqAtomicOps pqAuthSigAndDdhIface (t1 :: Γ) t}
      {r : Comp pqAtomicOps pqAuthSigAndDdhIface (t2 :: Γ) t} {post : TyLev t} :
      evalExprLev sh e = some (s1, s2) →
      CheckPostGen spqrSendCap tight (.cons s1 sh) l post →
      CheckPostGen spqrSendCap tight (.cons s2 sh) r post →
      CheckPostGen spqrSendCap tight sh (.caseSum e l r) post

theorem CheckPostGen.rename {spqrSendCap : ℕ} {tight : Bool}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {shΓ : EnvLevShp Γ}
    {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t} {post : TyLev t}
    (hc : CheckPostGen spqrSendCap tight shΓ c post) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (shΔ : EnvLevShp Δ),
      (∀ {a} (v : Var Γ a), shΔ.get (ξ v) = shΓ.get v) →
      CheckPostGen spqrSendCap tight shΔ (compRename ξ c) post := by
  induction hc with
  | @leaf _ _ sh0 c0 post0 h =>
      intro Δ ξ shΔ hξ
      exact .leaf (by rw [checkCompPost_rename spqrSendCap tight c0 ξ sh0 shΔ hξ post0]; exact h)
  | @bind _ t0 _ _ _ _ mid _ hcap _ _ ihc ihk =>
      intro Δ ξ shΔ hξ
      exact .bind hcap (ihc ξ shΔ hξ)
        (ihk _ (.cons mid shΔ) (envLevShp_get_liftRen t0 ξ mid _ shΔ hξ))
  | @letExpr _ t0 _ _ _ se _ _ he _ ihk =>
      intro Δ ξ shΔ hξ
      exact .letExpr (by rw [evalExprLev_rename _ ξ _ shΔ hξ]; exact he)
        (ihk _ (.cons se shΔ) (envLevShp_get_liftRen t0 ξ se _ shΔ hξ))
  | ite hb _ _ ihc ihd =>
      intro Δ ξ shΔ hξ
      exact .ite (by rw [evalExprLev_rename _ ξ _ shΔ hξ]; exact hb) (ihc ξ shΔ hξ) (ihd ξ shΔ hξ)
  | @caseSum _ t1 t2 _ _ _ s1 s2 _ _ _ he _ _ ihl ihr =>
      intro Δ ξ shΔ hξ
      exact .caseSum (by rw [evalExprLev_rename _ ξ _ shΔ hξ]; exact he)
        (ihl _ (.cons s1 shΔ) (envLevShp_get_liftRen t1 ξ s1 _ shΔ hξ))
        (ihr _ (.cons s2 shΔ) (envLevShp_get_liftRen t2 ξ s2 _ shΔ hξ))

theorem CheckPostGen.sound {w L1 L2 L3 L4 L spqrSendCap : ℕ}
    (hsCap : spqrSendCap ≤ 4000000)
    (hL : L ≤ 2 ^ 192)
    (h1 : L1 ≤ L) (h2 : L2 ≤ L) (h3 : L3 ≤ L) (h4 : L4 ≤ L)
    (hsum : L1 + L2 + L3 ≤ L4)
    (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * L + 16) + 1)))
    (tight : Bool) {capG : pqAuthSigAndDdhIface.Tag → ℕ}
    (hSend : ∀ p c, capG (.inl (.inr (.spqrInitSend p c))) ≤ spqrSendCap * 9)
    (hAll : ∀ g, capG g ≤ auAuthSigDdhCapG authAnsCap g)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {sh : EnvLevShp Γ} {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t} {post : TyLev t}
    (hchk : CheckPostGen spqrSendCap tight sh c post) :
    ∀ (ρ : Env Γ) (N : ℕ),
      9000000000 + 10 * L + sumCapsComp c ≤ N →
      Fits w (N + compDelta c + 1) →
      envLevCapOk sh = true →
      EnvLev L1 L2 L3 L4 sh ρ →
      EnvLN N ρ →
      compLNOk c = true →
      (∀ v ∈ gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge capG) (wireEval c ρ),
        ValLev 0 0 0 L4 t post v ∧ NatLN (N + compDelta c) t v) ∧
      compQFit (nativeAnsAG pqAuthSigDdhAnsBridge capG) (AuSigQArgInv L4 tight) c ρ ∧
      compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge capG) c ρ := by
  have hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194 := by omega
  induction hchk with
  | leaf h =>
      intro ρ N hB hNF hcap hlev hln hok
      exact checkCompPost_sound hsCap hL h1 h2 h3 h4 hsum hbFits hioFits tight hSend hAll
        _ _ _ ρ N hB hNF hcap hlev hln h hok
  | @bind _ t0 _ _ c k mid _ hcap_mid _ _ ihc ihk =>
      intro ρ N hB hNF hcap hlev hln hok
      obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
      dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
      obtain ⟨hrc, hqc, hfc⟩ := ihc ρ N (by omega) (fits_mono (by omega) hNF)
        hcap hlev hln hok1
      have step := fun x hx =>
        have hvx := valLev_mono_L123 L1 L2 L3 L4 t0 mid (hrc x hx).1
        ihk (.cons x ρ) (N + compDelta c) (by omega) (fits_mono (by omega) hNF)
          (envLevCapOk_cons hcap_mid hcap) (EnvLev_cons hvx hlev)
          (EnvLN_cons (hrc x hx).2 (EnvLN.mono (by omega) hln)) hok2
      refine ⟨fun v hv => ?_, ⟨hqc, fun x hx => (step x hx).2.1⟩,
        ⟨hfc, fun x hx => ⟨valLev_natLN_valFitsW hbFits (fits_mono (by omega) hNF)
          h1 h2 h3 h4 hcap_mid (valLev_mono_L123 L1 L2 L3 L4 t0 mid (hrc x hx).1) (hrc x hx).2,
          (step x hx).2.2⟩⟩⟩
      obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
      obtain ⟨hvpost, hvn⟩ := (step x hx).1 v hv'
      exact ⟨hvpost, NatLN.mono (by omega) _ hvn⟩
  | letExpr he _ ihk =>
      intro ρ N hB hNF hcap hlev hln hok
      obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
      dsimp only [compLNOk] at hok1
      dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
      obtain ⟨hne, hfe⟩ := exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits _ _ ρ N
        (by omega) (fits_mono (by omega) hNF) hcap hlev hln he hok1
      have hve := evalExprLev_sound hL200 hsum _ _ ρ he hlev
      have hce := evalExprLev_capOk _ _ hcap he
      have hvfits := valLev_natLN_valFitsW hbFits (fits_mono (by omega) hNF)
        h1 h2 h3 h4 hce hve hne
      obtain ⟨hrk, hqk, hfk⟩ := ihk (.cons (Expr.eval _ ρ) ρ) (N + exprDelta _)
        (by omega) (fits_mono (by omega) hNF)
        (envLevCapOk_cons hce hcap) (EnvLev_cons hve hlev)
        (EnvLN_cons hne (EnvLN.mono (by omega) hln)) hok2
      refine ⟨fun v hv => ?_, ⟨trivial, fun x hx => ?_⟩, ⟨hfe, fun x hx => ?_⟩⟩
      · obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
        rw [mem_gsupp_pure hx] at hv'
        obtain ⟨hvpost, hvn⟩ := hrk v hv'
        exact ⟨hvpost, NatLN.mono (by omega) _ hvn⟩
      · rw [mem_gsupp_pure hx]; exact hqk
      · rw [mem_gsupp_pure hx]; exact ⟨hvfits, hfk⟩
  | ite hb _ _ ihc ihd =>
      intro ρ N hB hNF hcap hlev hln hok
      simp only [compLNOk, Bool.and_eq_true] at hok
      dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
      obtain ⟨_, hfb⟩ := exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits _ _ ρ N
        (by omega) (fits_mono (by omega) hNF) hcap hlev hln hb hok.1.1
      simp only [wireEval, compQFit, compFitsW]
      cases hbv : Expr.eval _ ρ
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hr, hq, hf⟩ := ihd ρ N (by omega) (fits_mono (by omega) hNF)
          hcap hlev hln hok.2
        exact ⟨fun v hv => ⟨(hr v hv).1, NatLN.mono (by omega) _ (hr v hv).2⟩, hq, hfb, hf⟩
      · simp only [↓reduceIte]
        obtain ⟨hr, hq, hf⟩ := ihc ρ N (by omega) (fits_mono (by omega) hNF)
          hcap hlev hln hok.1.2
        exact ⟨fun v hv => ⟨(hr v hv).1, NatLN.mono (by omega) _ (hr v hv).2⟩, hq, hfb, hf⟩
  | caseSum he _ _ ihl ihr =>
      intro ρ N hB hNF hcap hlev hln hok
      simp only [compLNOk, Bool.and_eq_true] at hok
      dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
      obtain ⟨hne, hfe⟩ := exprLN_fitsW_sound hL h1 h2 h3 h4 hsum hbFits hioFits _ _ ρ N
        (by omega) (fits_mono (by omega) hNF) hcap hlev hln he hok.1.1
      have hve := evalExprLev_sound hL200 hsum _ _ ρ he hlev
      have ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp (evalExprLev_capOk _ _ hcap he)
      simp only [wireEval, compQFit, compFitsW]
      rcases hex : Expr.eval _ ρ with x | y
      · rw [hex] at hve hne
        obtain ⟨hres, hql, hfl⟩ := ihl (.cons x ρ) (N + exprDelta _)
          (by omega) (fits_mono (by omega) hNF)
          (envLevCapOk_cons hc1 hcap) (EnvLev_cons hve hlev)
          (EnvLN_cons hne (EnvLN.mono (by omega) hln)) hok.1.2
        exact ⟨fun v hv => ⟨(hres v hv).1, NatLN.mono (by omega) _ (hres v hv).2⟩,
          hql, hfe, hfl⟩
      · rw [hex] at hve hne
        obtain ⟨hres, hqr, hfr⟩ := ihr (.cons y ρ) (N + exprDelta _)
          (by omega) (fits_mono (by omega) hNF)
          (envLevCapOk_cons hc2 hcap) (EnvLev_cons hve hlev)
          (EnvLN_cons hne (EnvLN.mono (by omega) hln)) hok.2
        exact ⟨fun v hv => ⟨(hres v hv).1, NatLN.mono (by omega) _ (hres v hv).2⟩,
          hqr, hfe, hfr⟩

theorem checkPostGen_liftCs1 {spqrSendCap : ℕ} {tight : Bool}
    {a out : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} {Γ : List (Ty pqAtomicSig)}
    {sh : EnvLevShp Γ}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface [a] out)
    (argE : Expr pqAtomicOps Γ (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy a))
    {argShp : TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy a)}
    {post : TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy out)}
    (harg : evalExprLev sh argE = some argShp)
    (hc : checkCompPost spqrSendCap tight (.cons argShp .nil)
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh c) post = true) :
    CheckPostGen spqrSendCap tight sh
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.liftCs1 c argE)
      post :=
  .letExpr harg
    ((CheckPostGen.leaf hc).rename
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk1 (Γ := Γ))
      (.cons argShp sh)
      (fun v => by cases v with | zero => rfl | succ v => nomatch v))

theorem checkPostGen_liftGdh1 {spqrSendCap : ℕ} {tight : Bool}
    {a out : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} {Γ : List (Ty pqAtomicSig)}
    {sh : EnvLevShp Γ}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqGapDhIface [a] out)
    (argE : Expr pqAtomicOps Γ (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy a))
    {argShp : TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy a)}
    {post : TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy out)}
    (harg : evalExprLev sh argE = some argShp)
    (hc : checkCompPost spqrSendCap tight (.cons argShp .nil)
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c)) post = true) :
    CheckPostGen spqrSendCap tight sh
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.liftGdh1 c argE)
      post :=
  checkPostGen_liftCs1 (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp c)
    argE harg hc

/-- Splits `CheckPostGen` across `dispatchAuthQ` AND strips all 11 `compRename` weakenings! -/
theorem checkPostGen_dispatchAuthQ {spqrSendCap : ℕ} {tight : Bool}
    {out : Ty pqAtomicSig} {stShp : TyLev a1s2ShadowStTy}
    {qShp : TyLev Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy}
    {post : TyLev out}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12}
    (h1 : CheckPostGen spqrSendCap tight (.cons qShp.1 (.cons stShp (.cons qShp .nil))) a1 post)
    (h2 : CheckPostGen spqrSendCap tight (.cons qShp.2.1 (.cons stShp (.cons qShp .nil))) a2 post)
    (h3 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.1 (.cons stShp (.cons qShp .nil))) a3 post)
    (h4 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.1 (.cons stShp (.cons qShp .nil))) a4 post)
    (h5 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a5 post)
    (h6 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a6 post)
    (h7 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a7 post)
    (h8 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a8 post)
    (h9 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a9 post)
    (h10 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a10 post)
    (h11 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a11 post)
    (h12 : CheckPostGen spqrSendCap tight (.cons qShp.2.2.2.2.2.2.2.2.2.2.2 (.cons stShp (.cons qShp .nil))) a12 post) :
    CheckPostGen spqrSendCap tight (.cons stShp (.cons qShp .nil))
      (dispatchAuthQ .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) post := by
  dsimp only [dispatchAuthQ]
  refine .caseSum rfl h1 (.caseSum rfl ?_ (.caseSum rfl ?_
    (.caseSum rfl ?_ (.caseSum rfl ?_ (.caseSum rfl ?_
    (.caseSum rfl ?_ (.caseSum rfl ?_ (.caseSum rfl ?_
    (.caseSum rfl ?_ (.caseSum rfl ?_ ?_))))))))))
  · exact h2.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h3.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h4.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h5.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h6.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h7.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h8.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h9.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h10.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h11.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
  · exact h12.rename _ _ (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)

theorem compLNOk_dispatchAuthQ {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Comp pqAtomicOps pqAuthSigAndDdhIface _ out}
    (hq : exprLNOk qE = true)
    (h1 : compLNOk a1 = true) (h2 : compLNOk a2 = true) (h3 : compLNOk a3 = true)
    (h4 : compLNOk a4 = true) (h5 : compLNOk a5 = true) (h6 : compLNOk a6 = true)
    (h7 : compLNOk a7 = true) (h8 : compLNOk a8 = true) (h9 : compLNOk a9 = true)
    (h10 : compLNOk a10 = true) (h11 : compLNOk a11 = true) (h12 : compLNOk a12 = true) :
    compLNOk (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) = true := by
  simp [dispatchAuthQ, compLNOk, compLNOk_rename, Expr.v0, exprLNOk, *]

/-- Input `TyLev` shape on `authQT` tracking `(L1, L2, L3) = (ikAPk, ephAPk, pqRatchetMsg)` on
`recvOPK`/`recvNoOPK` and `L4` (`n / 9`) on all other wire byte fields. -/
@[expose] def auSigHdrShp : TyLev (ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)) :=
  (⟨0, 1, 0, 0, 0⟩, (⟨0, 0, 0, 0, 1⟩,
    (tyLevConst (.const 0) _, (tyLevConst (.const 0) _, (tyLevConst (.const 0) _, ⟨0, 0, 0, 0, 1⟩)))))

@[expose] def auSigPkmShp : TyLev _root_.SignalPqxdh.Costed.preKeyMsgT :=
  (auSigHdrShp, (⟨0, 0, 1, 0, 0⟩, (⟨0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 1⟩)))

@[expose] def auSigQShp : TyLev _root_.SignalPqxdh.Costed.authQT :=
  let L4b : BLen := ⟨0, 0, 0, 0, 1⟩
  (tyLevConst L4b _, (tyLevConst L4b _, (tyLevConst L4b _, (tyLevConst L4b _,
    (tyLevConst L4b _, (tyLevConst L4b _,
    ((tyLevConst (.const 0) _, (tyLevConst (.const 0) _, (tyLevConst (.const 0) _, auSigPkmShp))),
    ((tyLevConst (.const 0) _, (tyLevConst (.const 0) _, (tyLevConst (.const 0) _, auSigPkmShp))),
    (tyLevConst L4b _, (tyLevConst L4b _, (tyLevConst L4b _, tyLevConst L4b _)))))))))))

/-- Explicit O(1) post-fixed-point `TyLev` shape on `a1s2ShadowStTy`. -/
@[expose] def auSigStShp : TyLev a1s2ShadowStTy :=
  let c0 : BLen := BLen.const 0
  let c32 : BLen := BLen.const 32
  let c15k : BLen := BLen.const 14564
  let g30k : BLen := ⟨30000, 0, 0, 0, 1⟩
  let g100k : BLen := ⟨100000, 0, 0, 0, 1⟩
  let dkShp : BLen × (BLen × BLen) := (c32, (c32, c32))
  let fgPosShp := tyLevConst g30k
    (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.fgPosTy)
  let fgPatchShp := (fgPosShp, (fgPosShp, (fgPosShp, (fgPosShp, (g30k, dkShp)))))
  let authStShp : TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.authStateTy) :=
    (tyLevConst c0 _, (tyLevConst c0 _, ((tyLevConst c0 _, tyLevConst c15k _),
      (tyLevConst g30k _, (tyLevConst g30k _, (tyLevConst g30k _, (tyLevConst g30k _,
        (tyLevConst g30k _, (tyLevConst g30k _, (tyLevConst g30k _,
          (tyLevConst g30k _, (tyLevConst g30k _, (tyLevConst g30k _, (tyLevConst g30k _,
            ((g100k, dkShp), (tyLevConst g30k _, tyLevConst g30k _))))))))))))))))
  let fgSimShp : TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy) :=
    (authStShp, (fgPatchShp, (tyLevConst g30k _,
      ((g100k, dkShp), (g100k, (tyLevConst g30k _, tyLevConst g30k _))))))
  let a1sStShp : TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1sStTy) :=
    (((tyLevConst c32 _, fgSimShp), tyLevConst c0 _), (tyLevConst c0 _, (c32, (g30k, g30k))))
  let fgRoAvlShp : TyLev Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgRoAvlTy :=
    (tyLevConst c0 _, (tyLevConst c0 _, ((g100k, (dkShp, tyLevConst c0 _)), tyLevConst c0 _)))
  let rawAvlShp : TyLev Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.rawAvlTy :=
    (tyLevConst c0 _, (tyLevConst c0 _, ((g100k, dkShp), tyLevConst c0 _)))
  let auxShp : TyLev Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.fgAuthShadowAuxTy :=
    ((tyLevConst c0 _, fgPatchShp),
      (tyLevConst c0 _, (fgRoAvlShp, (tyLevConst g30k _, (tyLevConst c0 _, (tyLevConst g30k _, rawAvlShp))))))
  (a1sStShp, auxShp)

@[expose] def auSigRespShp :
    TyLev Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy :=
  tyLevConst ⟨1000000, 0, 0, 0, 2⟩ _

@[expose] def auSigFinShp : TyLev (.prod (PB 1569) (PB 64)) :=
  (⟨30000, 0, 0, 0, 1⟩, ⟨30000, 0, 0, 0, 1⟩)

@[expose] def auSigSimShp :
    TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy) :=
  auSigStShp.1.1.1.2

@[expose] def auSigPaShp :
    TyLev (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1gParams2Ty) :=
  tyLevConst (.const 32) _

end ReflectiveBounds

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev
