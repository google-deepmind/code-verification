/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqMFSampR
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.PqMFTable
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.DslWordCodecProofs

/-!
# Reflective `dynX` + `PosCanon32` Evaluator for `Auth.sig` & `Auth.gdh` (`AutoPqAuthSigGdhDX`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

Extends the reflective `evalCompDXG` engine (`AuthMkSimDynXEval`/`Sound`/`Hooks`) to
`pqAuthSigAndDdhIface` under `canonAuTruncC tightWidths` (pre-expansion!), adding a 1-bit
`canon32` refinement flag on `.prod (PB 32) .bool`:

1. `mkSecretPosC` creation rule: `.bind (.query .isCanonical (.var v)) (.ret (.inl (.pair (.var (.succ v')) (.var .zero))))`
   sets `canon32 = true` via `CanonAuFuelsT.canonAuTruncQuery_isCanonical_gsupp_eq_false`.
2. `ddhEqC` consumption rule: `.ite (.snd (.var v)) c d` refines `v.1` to `BLin ⟨32, 0⟩` inside `c`
   whenever `canon32 = true` on `v`.
3. Direct `canonAuTruncQuery` query hook `auTruncQOut`: tracks exact declared-width `truncE` output
   shapes on `KiTruncTag`, `|x| = 32` guard on `.isCanonical`, and `|u| = 32 ∧ |v| = 32` guard on
   `.ddh` (`≤ 441 * |z| + 45000`).

Single soundness theorem `evalCompDXC_sound` proves **both** `exactX ≤ fp.eval F M L` **and**
state-shape / `PosCanon32` preservation across `Auth.sig` (`a1s2KindProgH`) and `Auth.gdh`
(`a1g2KindProgH`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigGdhDX

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (AtomicPureOp AtomicSort Comp Env Expr Iface PB PTag Sig Ty Var
  pqAtomicOps pqAtomicSig iterM findML anyML mapML consumeFirstML foldML)
open _root_.SignalPqxdh (Bytes)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag pqAuthSigAndDdhIface)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX foldrX)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireSpec wireEval)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX exactX_le_dynX loopX_mono)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_pure_subset gsupp_query_inr_subset
  mem_gsupp_bind mem_gsupp_pure gsupp_iterM_fits gsupp_foldML_fits gsupp_findML_mem
  gsupp_mapML_mem gsupp_consumeFirstML_mem gsupp_coins_subset)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB pqAuthMFTbl)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB pqMFOpB_covers pqMFTbl)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (exprCalls_of_exprOps sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampC)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge pqAuthSigDdhAnsBridge
  pqAuthSigDdhToQ)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthSigDdhQuerySer flatSer authPTagDomSer
  ptagIdx ptagIdx_encode_len_le fmTagIdx fmTagIdx_encode_len_le regQ_ge_13 ptagDom_flat fmTagDom_flat)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG auPTagCapG nativeAnsAG
  pqECNatAuthSigDdhCapG pqECNatReSampG_queryX_bits_le pqECNatReSampG_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths ansBridgeReSamp
  canonAuthPTagQuery canonAuthSigDdhQuery mapQueryComp tightWidths widenAeadDom widenDmkDom
  widenPBE widenPBE_eval widenSigDom widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (DeclLe declLe_truncE_eval truncE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncQuery truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTruncC canonAuTruncQuery
  canonAuTruncQuery_isCanonical_gsupp_eq_false)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (bytes_encode_length
  pqEMF_opX_pbytesLen pqEMF_opX_pbytesTakeK pqEMF_opX_pbytesWiden toQ_ddh_encode_len)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auTGdhAns)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BLin BLin.add BLin.eval BLin.le
  BLin.max BShp BShpOK EnvBShp EnvBShpOK FuelPoly FuelPoly.add FuelPoly.const FuelPoly.eval
  FuelPoly.max FuelPoly.mulTag FuelPoly.zero LoopCapTag baseOK compLoopCaps exprLoopCaps guardB
  natAdd natJoin natLe natMulK natOK popCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (BLin.eval_max_left
  BLin.eval_max_right BLin.eval_of_le CapsOK FuelPoly.eval_add FuelPoly.eval_le_max_left
  FuelPoly.eval_le_max_right FuelPoly.eval_mono FuelPoly.eval_zero FuelPoly.max_eval_le
  FuelPoly.mulTag_sound OpHookOK capsOK_cons foldrX_le_inv guardB_eq loopX_le_mul_mem natAdd_ok
  natMulK_ok natOK_of_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (FuelPoly.lin auMkOpH auMkOpH_ok
  bcapS capShp capShp_ok flatBits_le layFlat sampleIndex_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX (BShpOK.mono)

/-! ## §1. Raw (pre-`reSampC`) site table & `exactX ≤ dynX` for `pqAuthSigAndDdhIface` -/

/-- Native per-tag answer guard on raw `pqAuthSigAndDdhIface`. -/
@[expose] def auSigDdhRawAns : AnsPred pqAuthSigAndDdhIface :=
  nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap)

/-- Raw query weight matching `pqECNatAuthSigDdhCapG`. -/
@[expose] def auSigDdhRawBitsQ (w : ℕ) (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote) : ℕ :=
  49 * (BitCodec.encode (pqAuthSigDdhAnsBridge.toQ g x)).length +
    68 * auAuthSigDdhCapG authAnsCap g + w + 14306

/-- Raw tight site table: exact `(pqAuthEMF w).opX`, samplers `6`, queries `auSigDdhRawBitsQ`. -/
@[expose] def auSigDdhRawSiteD (w : ℕ) : SiteD pqAtomicOps pqAuthSigAndDdhIface :=
  ⟨(pqAuthEMF w).opX, fun _ _ => 6, auSigDdhRawBitsQ w⟩

/-- Resampled tight site table on `reSampI pqAuthSigAndDdhIface _`. -/
@[expose] def auSigDdhSiteD (w : ℕ) (hw0 : 0 < w) :
    SiteD pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) :=
  ⟨(pqAuthEMF w).opX, fun _ _ => 6, auSigDdhRawBitsQ w⟩

theorem auSigDdhAns_gsuppFiniteAll (w : ℕ) (hw0 : 0 < w) :
    GsuppFiniteAll (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) (auTGdhAns w hw0) := by
  refine gsupp_finite_of_ansFinite (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
    (auTGdhAns w hw0) fun g x => ?_
  have hinj : Function.Injective (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay g)) :=
    AuthGapDhReach.pqAuthSigDdh_layEnc_injective g x
  exact ((Set.finite_Iio (auAuthSigDdhCapG authAnsCap g + 1)).biUnion fun n _ =>
    (Set.finite_univ (α := List.Vector Bool n)).image (·.toList)).preimage
      (hinj.injOn) |>.subset fun y hy => by
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Set.mem_Iio]
    have hy' : (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay g) y).length ≤
        auAuthSigDdhCapG authAnsCap g := hy
    exact ⟨_, Nat.lt_succ_of_le hy', ⟨_, rfl⟩, Set.mem_univ _, rfl⟩

theorem auSigDdh_exactX_le_dynX {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) Γ t)
    (hOps : CompOps (fun o => pqAuthMFOpB o = true) cm) (ρ : Env Γ) :
    exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) cm ρ ≤
      dynX (auTGdhAns w hw0) (auSigDdhSiteD w hw0) cm ρ :=
  exactX_le_dynX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
    (auSigDdhSiteD w hw0) (auSigDdhAns_gsuppFiniteAll w hw0)
    (fun e _ => Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps
      (fun o => pqAuthMFOpB o = true) e)
    (fun e ρ he => Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls.imp
      (fun _ _ _ => le_refl _) e ρ (exprCalls_of_exprOps e he ρ))
    (fun s _ e ρ _ => le_of_eq (pqECNatReSampG_sampX (B := pqAuthSigDdhAnsBridge) w hw0
      (pqBaseSampFn w hw0) rfl (pqAuthSigDdhQuerySer hw0) (auAuthSigDdhCapG authAnsCap) s (e.eval ρ)))
    (fun g _ e ρ _ => pqECNatReSampG_queryX_bits_le (B := pqAuthSigDdhAnsBridge) w hw0
      (pqBaseSampFn w hw0) rfl (pqAuthSigDdhQuerySer hw0) (auAuthSigDdhCapG authAnsCap) g (e.eval ρ))
    cm ρ (sitesOK_of_compOps (auTGdhAns w hw0) cm hOps ρ)

theorem gsupp_reSampC_sigDdh {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (ρ : Env Γ) :
    gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) (auTGdhAns w hw0)
        (wireEval (reSampC (pqBaseSampFn w hw0) c) ρ) =
      gsupp pqAuthSigAndDdhIface auSigDdhRawAns (wireEval c ρ) :=
  Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.gsupp_reSampC_eq (pqBaseSampFn w hw0)
    (fun s x => Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort.pqBaseSampFn_support_eq
      w hw0 s x) auSigDdhRawAns c ρ

theorem dynX_reSampC_eq_sigDdh {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (ρ : Env Γ) :
    dynX (auTGdhAns w hw0) (auSigDdhSiteD w hw0) (reSampC (pqBaseSampFn w hw0) c) ρ =
      dynX auSigDdhRawAns (auSigDdhRawSiteD w) c ρ := by
  have hf : (auSigDdhSiteD w hw0).f = (auSigDdhRawSiteD w).f := rfl
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind c k ihc ihk =>
    simp only [reSampC, dynX] at *
    rw [ihc, gsupp_reSampC_sigDdh hw0 c ρ]; simp only [ihk]
  | ite b c d ihc ihd => simp only [reSampC, dynX, ihc, ihd, hf]
  | caseOpt e n s ihn ihs => simp only [reSampC, dynX, hf]; cases e.eval ρ <;> simp [ihn, ihs]
  | caseSum e l r ihl ihr => simp only [reSampC, dynX, hf]; cases e.eval ρ <;> simp [ihl, ihr]
  | iter n e body ih =>
    have hS : ∀ k, gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) (auTGdhAns w hw0)
        (iterM (fun a => wireEval (reSampC (pqBaseSampFn w hw0) body) (.cons a ρ)) k (e.eval ρ)) =
        gsupp pqAuthSigAndDdhIface auSigDdhRawAns (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)) :=
      fun k => by simpa only [reSampC, wireEval] using gsupp_reSampC_sigDdh hw0 (.iter k e body) ρ
    simp only [reSampC, dynX, hf, hS, ih]
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    simp only [reSampC, dynX, ih, hf]
  | foldM K l z f ih =>
    have hS : ∀ k, gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) (auTGdhAns w hw0)
        (foldML (fun x acc => wireEval (reSampC (pqBaseSampFn w hw0) f) (.cons x (.cons acc ρ)))
          (z.eval ρ) ((l.eval ρ).take k)) =
        gsupp pqAuthSigAndDdhIface auSigDdhRawAns
          (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)) :=
      fun k => by simpa only [reSampC, wireEval] using gsupp_reSampC_sigDdh hw0 (.foldM k l z f) ρ
    simp only [reSampC, dynX, hf, hS, ih]

/-! ## §2. `CShp`: `BShp` enriched with 1-bit `PosCanon32` flag on `.prod (PB 32) .bool` -/

/-- `CShp`: value shapes carrying an extra `canon32 : Bool` flag on products. -/
@[reducible, expose] def CShp : Ty pqAtomicSig → Type
  | .base _ => BLin
  | .nat => Option BLin
  | .prod t u => CShp t × CShp u × Bool
  | .sum t u => CShp t × CShp u
  | .opt t | .list t | .tbl t => CShp t
  | .unit | .bool => Unit

/-- Canonical 32-byte payload property: meaningful on `(PB 32, .bool)`. -/
@[expose] def canon32Prop : (t u : Ty pqAtomicSig) → t.denote → u.denote → Prop
  | .base (.pbytes 32), .bool, z, b => b = true → z.length = 32
  | _, _, _, _ => True

/-- Value-shape validity with optional `canon32` bit. -/
@[expose] def CShpOK (L : ℕ) : (t : Ty pqAtomicSig) → CShp t → t.denote → Prop
  | .base s, sh, v => baseOK L s sh v
  | .nat, sh, n => natOK L sh n
  | .unit, _, _ | .bool, _, _ => True
  | .opt t, s, x => ∀ v, x = some v → CShpOK L t s v
  | .prod t u, s, v =>
      CShpOK L t s.1 v.1 ∧ CShpOK L u s.2.1 v.2 ∧ (s.2.2 = true → canon32Prop t u v.1 v.2)
  | .sum t u, s, x =>
      (∀ a, x = .inl a → CShpOK L t s.1 a) ∧ (∀ b, x = .inr b → CShpOK L u s.2 b)
  | .list t, s, xs => ∀ x ∈ xs, CShpOK L t s x
  | .tbl t, s, f => ∀ i, CShpOK L t s (f i)

@[expose] def CShp.toBShp : (t : Ty pqAtomicSig) → CShp t → BShp t
  | .base _, s => s
  | .nat, s => s
  | .prod t u, s => (CShp.toBShp t s.1, CShp.toBShp u s.2.1)
  | .sum t u, s => (CShp.toBShp t s.1, CShp.toBShp u s.2)
  | .opt t, s | .list t, s | .tbl t, s => CShp.toBShp t s
  | .unit, _ | .bool, _ => ()

@[expose] def CShp.ofBShp : (t : Ty pqAtomicSig) → BShp t → CShp t
  | .base _, s => s
  | .nat, s => s
  | .prod t u, s => (CShp.ofBShp t s.1, CShp.ofBShp u s.2, false)
  | .sum t u, s => (CShp.ofBShp t s.1, CShp.ofBShp u s.2)
  | .opt t, s | .list t, s | .tbl t, s => CShp.ofBShp t s
  | .unit, _ | .bool, _ => ()

@[expose] def CShp.bot (b : BLin) : (t : Ty pqAtomicSig) → CShp t
  | .base _ => b
  | .nat => none
  | .prod t u => (CShp.bot b t, CShp.bot b u, false)
  | .sum t u => (CShp.bot b t, CShp.bot b u)
  | .opt t | .list t | .tbl t => CShp.bot b t
  | .unit | .bool => ()

@[expose] def CShp.join : (t : Ty pqAtomicSig) → CShp t → CShp t → CShp t
  | .base _, a, b => BLin.max a b
  | .nat, a, b => natJoin a b
  | .prod t u, a, b => (CShp.join t a.1 b.1, CShp.join u a.2.1 b.2.1, a.2.2 && b.2.2)
  | .sum t u, a, b => (CShp.join t a.1 b.1, CShp.join u a.2 b.2)
  | .opt t, a, b | .list t, a, b | .tbl t, a, b => CShp.join t a b
  | .unit, _, _ | .bool, _, _ => ()

@[expose] def CShp.le : (t : Ty pqAtomicSig) → CShp t → CShp t → Bool
  | .base _, a, b => BLin.le a b
  | .nat, a, b => natLe a b
  | .prod t u, a, b => CShp.le t a.1 b.1 && CShp.le u a.2.1 b.2.1 && (!b.2.2 || a.2.2)
  | .sum t u, a, b => CShp.le t a.1 b.1 && CShp.le u a.2 b.2
  | .opt t, a, b | .list t, a, b | .tbl t, a, b => CShp.le t a b
  | .unit, _, _ | .bool, _, _ => true

/-- Declared-width shape for `truncE` outputs (`pbytes k ↦ ⟨k, 0⟩`, rest `capShp cap`). -/
@[expose] def CShp.decl (cap : ℕ) : (t : Ty pqAtomicSig) → CShp t
  | .base (.pbytes k) => ⟨k, 0⟩
  | .base _ => ⟨cap, 0⟩
  | .nat => none
  | .prod t u => (CShp.decl cap t, CShp.decl cap u, false)
  | .opt t => CShp.decl cap t
  | .sum t u => CShp.ofBShp (.sum t u) (capShp cap (.sum t u))
  | .list t => CShp.ofBShp (.list t) (capShp cap (.list t))
  | .tbl t => CShp.ofBShp (.tbl t) (capShp cap (.tbl t))
  | .unit | .bool => ()

theorem CShpOK.toBShp {L : ℕ} : ∀ (t : Ty pqAtomicSig) (s : CShp t) (v : t.denote),
    CShpOK L t s v → BShpOK L t (CShp.toBShp t s) v
  | .base _, _, _, h => h
  | .nat, _, _, h => h
  | .unit, _, _, _ | .bool, _, _, _ => trivial
  | .opt t, s, _, h => fun v hv => CShpOK.toBShp t s v (h v hv)
  | .prod t u, s, v, h => ⟨CShpOK.toBShp t s.1 v.1 h.1, CShpOK.toBShp u s.2.1 v.2 h.2.1⟩
  | .sum t u, s, _, h => ⟨fun a ha => CShpOK.toBShp t s.1 a (h.1 a ha),
      fun b hb => CShpOK.toBShp u s.2 b (h.2 b hb)⟩
  | .list t, s, _, h => fun x hx => CShpOK.toBShp t s x (h x hx)
  | .tbl t, s, _, h => fun i => CShpOK.toBShp t s _ (h i)

theorem CShpOK.ofBShp {L : ℕ} : ∀ (t : Ty pqAtomicSig) (s : BShp t) (v : t.denote),
    BShpOK L t s v → CShpOK L t (CShp.ofBShp t s) v
  | .base _, _, _, h => h
  | .nat, _, _, h => h
  | .unit, _, _, _ | .bool, _, _, _ => trivial
  | .opt t, s, _, h => fun v hv => CShpOK.ofBShp t s v (h v hv)
  | .prod t u, s, v, h => ⟨CShpOK.ofBShp t s.1 v.1 h.1, CShpOK.ofBShp u s.2 v.2 h.2,
      fun hc => nomatch hc⟩
  | .sum t u, s, _, h => ⟨fun a ha => CShpOK.ofBShp t s.1 a (h.1 a ha),
      fun b hb => CShpOK.ofBShp u s.2 b (h.2 b hb)⟩
  | .list t, s, _, h => fun x hx => CShpOK.ofBShp t s x (h x hx)
  | .tbl t, s, _, h => fun i => CShpOK.ofBShp t s _ (h i)

theorem CShpOK.mono {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    ∀ (t : Ty pqAtomicSig) (s : CShp t) (v : t.denote), CShpOK L₁ t s v → CShpOK L₂ t s v
  | .base s, sh, v, hv => by
      have hb : sh.eval L₁ ≤ sh.eval L₂ := by
        simp only [BLin.eval]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
      cases s <;> first | exact le_trans hv hb | trivial
  | .nat, some b, _, hv => le_trans hv (by
      simp only [BLin.eval]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)
  | .nat, none, _, _ | .unit, _, _, _ | .bool, _, _, _ => trivial
  | .opt t, s, _, hv => fun v hx => CShpOK.mono h t s v (hv v hx)
  | .prod t u, s, v, hv => ⟨CShpOK.mono h t s.1 v.1 hv.1, CShpOK.mono h u s.2.1 v.2 hv.2.1, hv.2.2⟩
  | .sum t u, s, _, hv =>
      ⟨fun a ha => CShpOK.mono h t s.1 a (hv.1 a ha), fun b hb => CShpOK.mono h u s.2 b (hv.2 b hb)⟩
  | .list t, s, _, hv => fun x hx => CShpOK.mono h t s x (hv x hx)
  | .tbl t, s, _, hv => fun i => CShpOK.mono h t s _ (hv i)

theorem CShp.le_ok {L : ℕ} : ∀ (t : Ty pqAtomicSig) (a b : CShp t) (v : t.denote),
    CShp.le t a b = true → CShpOK L t a v → CShpOK L t b v
  | .base s, a, b, v, h, hv => by
      have hb := BLin.eval_of_le L h
      cases s <;> first | exact le_trans hv hb | trivial
  | .nat, a, b, _, h, hv => by
      cases a <;> cases b <;> first | exact trivial | cases h | exact le_trans hv (BLin.eval_of_le L h)
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ => trivial
  | .opt t, a, b, _, h, hv => fun x hx => CShp.le_ok t a b x h (hv x hx)
  | .prod t u, a, b, v, h, hv => by
      simp only [CShp.le, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      exact ⟨CShp.le_ok t a.1 b.1 v.1 h.1.1 hv.1, CShp.le_ok u a.2.1 b.2.1 v.2 h.1.2 hv.2.1,
        fun hb => hv.2.2 (by rcases h.2 with h2 | h2 <;> simp_all)⟩
  | .sum t u, a, b, _, h, hv => by
      simp only [CShp.le, Bool.and_eq_true] at h
      exact ⟨fun x hx => CShp.le_ok t a.1 b.1 x h.1 (hv.1 x hx),
        fun y hy => CShp.le_ok u a.2 b.2 y h.2 (hv.2 y hy)⟩
  | .list t, a, b, _, h, hv => fun x hx => CShp.le_ok t a b x h (hv x hx)
  | .tbl t, a, b, _, h, hv => fun i => CShp.le_ok t a b _ h (hv i)

/-- Sound shape subsumption at any `L ≤ Lmax` into a `kq = 0` target shape `b` (`CShpOK 0`). -/
@[expose] def CShp.leAt (Lmax : ℕ) : (t : Ty pqAtomicSig) → CShp t → CShp t → Bool
  | .base _, a, b => decide (a.c + a.kq * Lmax ≤ b.c)
  | .nat, some a, some b => decide (a.c + a.kq * Lmax ≤ b.c)
  | .nat, _, none => true
  | .nat, none, some _ => false
  | .unit, _, _ | .bool, _, _ => true
  | .opt t, a, b | .list t, a, b | .tbl t, a, b => CShp.leAt Lmax t a b
  | .prod t u, a, b => CShp.leAt Lmax t a.1 b.1 && CShp.leAt Lmax u a.2.1 b.2.1 && (!b.2.2 || a.2.2)
  | .sum t u, a, b => CShp.leAt Lmax t a.1 b.1 && CShp.leAt Lmax u a.2 b.2

theorem CShp.leAt_ok {L Lmax : ℕ} (hL : L ≤ Lmax) : ∀ (t : Ty pqAtomicSig) (a b : CShp t) (v : t.denote),
    CShp.leAt Lmax t a b = true → CShpOK L t a v → CShpOK 0 t b v
  | .base s, a, b, v, h, hv => by
      have h1 : a.c + a.kq * Lmax ≤ b.c := of_decide_eq_true h
      have h2 : a.eval L ≤ b.eval 0 := by
        simp only [BLin.eval, Nat.mul_zero, Nat.add_zero]
        exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hL) _) h1
      cases s <;> first | exact le_trans hv h2 | trivial
  | .nat, none, none, _, _, _ | .nat, some _, none, _, _, _ => trivial
  | .nat, none, some _, _, h, _ => nomatch h
  | .nat, some a, some b, v, h, hv => by
      have h1 : a.c + a.kq * Lmax ≤ b.c := of_decide_eq_true h
      have h2 : a.eval L ≤ b.eval 0 := by
        simp only [BLin.eval, Nat.mul_zero, Nat.add_zero]
        exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hL) _) h1
      exact le_trans hv h2
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ => trivial
  | .opt t, a, b, _, h, hv => fun x hx => CShp.leAt_ok hL t a b x h (hv x hx)
  | .prod t u, a, b, v, h, hv => by
      simp only [CShp.leAt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      exact ⟨CShp.leAt_ok hL t a.1 b.1 v.1 h.1.1 hv.1, CShp.leAt_ok hL u a.2.1 b.2.1 v.2 h.1.2 hv.2.1,
        fun hb => hv.2.2 (by rcases h.2 with h2 | h2 <;> simp_all)⟩
  | .sum t u, a, b, _, h, hv => by
      simp only [CShp.leAt, Bool.and_eq_true] at h
      exact ⟨fun x hx => CShp.leAt_ok hL t a.1 b.1 x h.1 (hv.1 x hx),
        fun y hy => CShp.leAt_ok hL u a.2 b.2 y h.2 (hv.2 y hy)⟩
  | .list t, a, b, _, h, hv => fun x hx => CShp.leAt_ok hL t a b x h (hv x hx)
  | .tbl t, a, b, _, h, hv => fun i => CShp.leAt_ok hL t a b _ h (hv i)

theorem CShp.join_ok_left {L : ℕ} : ∀ (t : Ty pqAtomicSig) (a b : CShp t) (v : t.denote),
    CShpOK L t a v → CShpOK L t (CShp.join t a b) v
  | .base s, a, b, v, hv => by
      have hb := BLin.eval_max_left L a b
      cases s <;> first | exact le_trans hv hb | trivial
  | .nat, a, b, v, hv => by
      cases a <;> cases b <;> try exact trivial
      exact le_trans hv (BLin.eval_max_left L _ _)
  | .unit, _, _, _, _ | .bool, _, _, _, _ => trivial
  | .opt t, a, b, _, hv => fun x hx => CShp.join_ok_left t a b x (hv x hx)
  | .prod t u, a, b, v, hv =>
      ⟨CShp.join_ok_left t a.1 b.1 v.1 hv.1, CShp.join_ok_left u a.2.1 b.2.1 v.2 hv.2.1,
        fun h => hv.2.2 (Bool.and_eq_true_iff.1 h).1⟩
  | .sum t u, a, b, _, hv =>
      ⟨fun x hx => CShp.join_ok_left t a.1 b.1 x (hv.1 x hx),
        fun y hy => CShp.join_ok_left u a.2 b.2 y (hv.2 y hy)⟩
  | .list t, a, b, _, hv => fun x hx => CShp.join_ok_left t a b x (hv x hx)
  | .tbl t, a, b, _, hv => fun i => CShp.join_ok_left t a b _ (hv i)

theorem CShp.join_ok_right {L : ℕ} : ∀ (t : Ty pqAtomicSig) (a b : CShp t) (v : t.denote),
    CShpOK L t b v → CShpOK L t (CShp.join t a b) v
  | .base s, a, b, v, hv => by
      have hb := BLin.eval_max_right L a b
      cases s <;> first | exact le_trans hv hb | trivial
  | .nat, a, b, v, hv => by
      cases a <;> cases b <;> try exact trivial
      exact le_trans hv (BLin.eval_max_right L _ _)
  | .unit, _, _, _, _ | .bool, _, _, _, _ => trivial
  | .opt t, a, b, _, hv => fun x hx => CShp.join_ok_right t a b x (hv x hx)
  | .prod t u, a, b, v, hv =>
      ⟨CShp.join_ok_right t a.1 b.1 v.1 hv.1, CShp.join_ok_right u a.2.1 b.2.1 v.2 hv.2.1,
        fun h => hv.2.2 (Bool.and_eq_true_iff.1 h).2⟩
  | .sum t u, a, b, _, hv =>
      ⟨fun x hx => CShp.join_ok_right t a.1 b.1 x (hv.1 x hx),
        fun y hy => CShp.join_ok_right u a.2 b.2 y (hv.2 y hy)⟩
  | .list t, a, b, _, hv => fun x hx => CShp.join_ok_right t a b x (hv x hx)
  | .tbl t, a, b, _, hv => fun i => CShp.join_ok_right t a b _ (hv i)

private theorem CShp.join_el_left {L : ℕ} {t : Ty pqAtomicSig} {a b : CShp t} {v : t.denote}
    (h : CShpOK L t a v) : CShpOK L t (CShp.join t a b) v :=
  CShp.join_ok_left t a b v h

private theorem CShp.join_el_right {L : ℕ} {t : Ty pqAtomicSig} {a b : CShp t} {v : t.denote}
    (h : CShpOK L t b v) : CShpOK L t (CShp.join t a b) v :=
  CShp.join_ok_right t a b v h

private theorem canon32Prop_false (t : Ty pqAtomicSig) (x : t.denote) :
    canon32Prop t .bool x false := by
  cases t with
  | base sb =>
      cases sb with
      | pbytes k =>
          by_cases hk : k = 32
          · subst hk; intro h; cases h
          · simp [canon32Prop, hk]
      | _ => trivial
  | _ => trivial

theorem CShp.decl_ok {L cap : ℕ} : ∀ (t : Ty pqAtomicSig) (v : t.denote),
    DeclLe t v → BShpOK L t (capShp cap t) v → CShpOK L t (CShp.decl cap t) v
  | .base s, v, hd, hb => by
      cases s with
      | pbytes k => show v.length ≤ k + 0 * L; simp only [Nat.zero_mul, Nat.add_zero]; exact hd
      | bytes _ => exact hb
      | _ => trivial
  | .nat, _, _, _ | .unit, _, _, _ | .bool, _, _, _ => trivial
  | .opt t, _, hd, hb => fun x hx => CShp.decl_ok t x (hd x hx) (hb x hx)
  | .prod t u, v, hd, hb =>
      ⟨CShp.decl_ok t v.1 hd.1 hb.1, CShp.decl_ok u v.2 hd.2 hb.2, fun h => nomatch h⟩
  | .sum t u, v, _, hb => CShpOK.ofBShp (.sum t u) (capShp cap (.sum t u)) v hb
  | .list t, v, _, hb => CShpOK.ofBShp (.list t) (capShp cap (.list t)) v hb
  | .tbl t, v, _, hb => CShpOK.ofBShp (.tbl t) (capShp cap (.tbl t)) v hb

/-- Environment of `CShp` shapes. -/
inductive EnvCShp : List (Ty pqAtomicSig) → Type
  | nil : EnvCShp []
  | cons {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} : CShp t → EnvCShp Γ → EnvCShp (t :: Γ)

@[expose] def EnvCShp.get : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → EnvCShp Γ →
    Var Γ t → CShp t
  | _, _, .cons s _, .zero => s
  | _, _, .cons _ sh, .succ v => EnvCShp.get sh v

@[expose] def EnvCShpOK (L : ℕ) : {Γ : List (Ty pqAtomicSig)} → EnvCShp Γ → Env Γ → Prop
  | _, .nil, _ => True
  | _, .cons s sh, .cons x ρ => CShpOK L _ s x ∧ EnvCShpOK L sh ρ

theorem EnvCShpOK.get {L : ℕ} : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {sh : EnvCShp Γ} {ρ : Env Γ} (v : Var Γ t), EnvCShpOK L sh ρ → CShpOK L t (sh.get v) (ρ.get v)
  | _, _, .cons _ _, .cons _ _, .zero, h => h.1
  | _, _, .cons _ _, .cons _ _, .succ v, h => EnvCShpOK.get v h.2

/-- Refine a `(PB 32, .bool)` variable `v` in `sh` to `BLin ⟨32, 0⟩` on its first component. -/
@[expose] def EnvCShp.setFst32 : {Γ : List (Ty pqAtomicSig)} →
    Var Γ (.prod (PB 32) .bool) → EnvCShp Γ → EnvCShp Γ
  | _, .zero, .cons s sh => .cons (⟨32, 0⟩, (), s.2.2) sh
  | _, .succ v, .cons s sh => .cons s (EnvCShp.setFst32 v sh)

theorem EnvCShpOK.setFst32 {L : ℕ} : ∀ {Γ : List (Ty pqAtomicSig)}
    (v : Var Γ (.prod (PB 32) .bool)) (sh : EnvCShp Γ) (ρ : Env Γ),
    EnvCShpOK L sh ρ → (sh.get v).2.2 = true → (ρ.get v).2 = true →
    EnvCShpOK L (EnvCShp.setFst32 v sh) ρ
  | _, .zero, .cons s sh, .cons x ρ, h, hc, hb => by
      have h32 : x.1.length = 32 := h.1.2.2 hc hb
      exact ⟨⟨by show x.1.length ≤ 32 + 0 * L; omega, trivial, h.1.2.2⟩, h.2⟩
  | _, .succ v, .cons s sh, .cons x ρ, h, hc, hb =>
      ⟨h.1, EnvCShpOK.setFst32 v sh ρ h.2 hc hb⟩

/-- Decidable variable equality at the same type. -/
@[expose] def varEq : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Var Γ t → Var Γ t → Bool
  | _, _, .zero, .zero => true
  | _, _, .succ v₁, .succ v₂ => varEq v₁ v₂
  | _, _, _, _ => false

theorem varEq_eq : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {v₁ v₂ : Var Γ t},
    varEq v₁ v₂ = true → v₁ = v₂
  | _, _, .zero, .zero, _ => rfl
  | _, _, .succ _, .succ _, h => congrArg Var.succ (varEq_eq h)
  | _, _, .zero, .succ _, h => nomatch h
  | _, _, .succ _, .zero, h => nomatch h

/-! ## §3. Expression evaluator `evalExprDXC` & soundness -/

abbrev DXCRes (t : Ty pqAtomicSig) : Type := FuelPoly × CShp t × List LoopCapTag

/-- Operator evaluation through `auMkOpH`, erasing/restoring `CShp` ↔ `BShp`. -/
@[expose] def auOpC (o : AtomicPureOp) (s : CShp (pqAtomicOps.dom o)) :
    Option (FuelPoly × CShp (pqAtomicOps.cod o)) :=
  (auMkOpH o (CShp.toBShp _ s)).map fun r => (r.1, CShp.ofBShp _ r.2)

@[expose] def evalExprDXC : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    List LoopCapTag → EnvCShp Γ → Expr pqAtomicOps Γ t → Option (DXCRes t)
  | _, _, cs, sh, .var v => some (.zero, sh.get v, cs)
  | _, _, cs, _, .unit | _, _, cs, _, .bool _ => some (.zero, (), cs)
  | _, _, cs, _, .nat n => some (.zero, some ⟨n, 0⟩, cs)
  | _, _, cs, sh, .add a b =>
      (evalExprDXC cs sh a).bind fun ra => (evalExprDXC ra.2.2 sh b).bind fun rb =>
        some (ra.1.add rb.1, natAdd ra.2.1 rb.2.1, rb.2.2)
  | _, _, cs, sh, .sub a b =>
      (evalExprDXC cs sh a).bind fun ra => (evalExprDXC ra.2.2 sh b).bind fun rb =>
        some (ra.1.add rb.1, ra.2.1, rb.2.2)
  | _, _, cs, sh, .mulK k a =>
      (evalExprDXC cs sh a).bind fun ra => some (ra.1, natMulK k ra.2.1, ra.2.2)
  | _, _, cs, sh, .divK _ a | _, _, cs, sh, .modK _ a =>
      (evalExprDXC cs sh a).bind fun ra => some (ra.1, ra.2.1, ra.2.2)
  | _, _, cs, sh, .lt a b | _, _, cs, sh, .eqN a b | _, _, cs, sh, .and a b =>
      (evalExprDXC cs sh a).bind fun ra => (evalExprDXC ra.2.2 sh b).bind fun rb =>
        some (ra.1.add rb.1, (), rb.2.2)
  | _, _, cs, sh, .not a =>
      (evalExprDXC cs sh a).bind fun ra => some (ra.1, (), ra.2.2)
  | _, t, cs, sh, .ite c a b =>
      (evalExprDXC cs sh c).bind fun rc => (evalExprDXC rc.2.2 sh a).bind fun ra =>
        (evalExprDXC ra.2.2 sh b).bind fun rb =>
          some (rc.1.add (ra.1.max rb.1), CShp.join t ra.2.1 rb.2.1, rb.2.2)
  | _, _, cs, sh, .pair a b =>
      (evalExprDXC cs sh a).bind fun ra => (evalExprDXC ra.2.2 sh b).bind fun rb =>
        let c32 : Bool := match b with | .bool false => true | _ => false
        some (ra.1.add rb.1, (ra.2.1, rb.2.1, c32), rb.2.2)
  | _, _, cs, sh, .fst a => (evalExprDXC cs sh a).bind fun ra => some (ra.1, ra.2.1.1, ra.2.2)
  | _, _, cs, sh, .snd a => (evalExprDXC cs sh a).bind fun ra => some (ra.1, ra.2.1.2.1, ra.2.2)
  | _, .sum _ u, cs, sh, .inl a =>
      (evalExprDXC cs sh a).bind fun ra => some (ra.1, (ra.2.1, CShp.bot ⟨0, 0⟩ u), ra.2.2)
  | _, .sum t _, cs, sh, .inr a =>
      (evalExprDXC cs sh a).bind fun ra => some (ra.1, (CShp.bot ⟨0, 0⟩ t, ra.2.1), ra.2.2)
  | _, .opt t, cs, _, .none => some (.zero, CShp.bot ⟨0, 0⟩ t, cs)
  | _, _, cs, sh, .some a => (evalExprDXC cs sh a).bind fun ra => some (ra.1, ra.2.1, ra.2.2)
  | _, u, cs, sh, .caseOpt (t := a) e n s =>
      (evalExprDXC cs sh e).bind fun re => (evalExprDXC re.2.2 sh n).bind fun rn =>
        (evalExprDXC rn.2.2 (@EnvCShp.cons a _ re.2.1 sh) s).bind fun rs =>
          some (re.1.add (rn.1.max rs.1), CShp.join u rn.2.1 rs.2.1, rs.2.2)
  | _, v, cs, sh, .caseSum e l r =>
      (evalExprDXC cs sh e).bind fun re => (evalExprDXC re.2.2 (.cons re.2.1.1 sh) l).bind fun rl =>
        (evalExprDXC rl.2.2 (.cons re.2.1.2 sh) r).bind fun rr =>
          some (re.1.add (rl.1.max rr.1), CShp.join v rl.2.1 rr.2.1, rr.2.2)
  | _, _, cs, sh, .letE x b =>
      (evalExprDXC cs sh x).bind fun rx => (evalExprDXC rx.2.2 (.cons rx.2.1 sh) b).bind fun rb =>
        some (rx.1.add rb.1, rb.2.1, rb.2.2)
  | _, _, cs, sh, .op o a =>
      (evalExprDXC cs sh a).bind fun ra => (auOpC o ra.2.1).bind fun ro =>
        some (ra.1.add ro.1, ro.2, ra.2.2)
  | _, .list t, cs, _, .nil => some (.zero, CShp.bot ⟨0, 0⟩ t, cs)
  | _, .list t, cs, sh, .cons x l =>
      (evalExprDXC cs sh x).bind fun rx => (evalExprDXC rx.2.2 sh l).bind fun rl =>
        some (rx.1.add rl.1, CShp.join t rx.2.1 rl.2.1, rl.2.2)
  | _, _, cs, sh, .len l => (evalExprDXC cs sh l).bind fun rl => some (rl.1, none, rl.2.2)
  | _, _, cs, sh, .take n l =>
      (evalExprDXC cs sh n).bind fun rn => (evalExprDXC rn.2.2 sh l).bind fun rl =>
        some (rn.1.add rl.1, rl.2.1, rl.2.2)
  | _, .list t, cs, sh, .appendL _ a b =>
      (evalExprDXC cs sh a).bind fun ra => (evalExprDXC ra.2.2 sh b).bind fun rb =>
        some (ra.1.add rb.1, CShp.join t ra.2.1 rb.2.1, rb.2.2)
  | _, _, cs, sh, .findB (t := a) _ l p =>
      (popCap cs).bind fun pc => (evalExprDXC pc.2 sh l).bind fun rl =>
        (evalExprDXC rl.2.2 (@EnvCShp.cons a _ rl.2.1 sh) p).bind fun rp =>
          (rp.1.mulTag pc.1).bind fun m => some (rl.1.add m, rl.2.1, rp.2.2)
  | _, _, cs, sh, .anyB (t := a) _ l p =>
      (popCap cs).bind fun pc => (evalExprDXC pc.2 sh l).bind fun rl =>
        (evalExprDXC rl.2.2 (@EnvCShp.cons a _ rl.2.1 sh) p).bind fun rp =>
          (rp.1.mulTag pc.1).bind fun m => some (rl.1.add m, (), rp.2.2)
  | _, _, cs, sh, .mapB (t := a) _ l f =>
      (popCap cs).bind fun pc => (evalExprDXC pc.2 sh l).bind fun rl =>
        (evalExprDXC rl.2.2 (@EnvCShp.cons a _ rl.2.1 sh) f).bind fun rf =>
          (rf.1.mulTag pc.1).bind fun m => some (rl.1.add m, rf.2.1, rf.2.2)
  | _, u, cs, sh, .foldrB (t := a) _ l z f =>
      (popCap cs).bind fun pc => (evalExprDXC pc.2 sh l).bind fun rl =>
        (evalExprDXC rl.2.2 sh z).bind fun rz =>
          (evalExprDXC rz.2.2 (@EnvCShp.cons a _ rl.2.1 (.cons rz.2.1 sh)) f).bind fun rf0 =>
          (evalExprDXC rz.2.2
            (@EnvCShp.cons a _ rl.2.1 (.cons (CShp.join u rz.2.1 rf0.2.1) sh)) f).bind fun rf =>
            (guardB (CShp.le u rf.2.1 (CShp.join u rz.2.1 rf0.2.1))).bind fun _ =>
              (rf.1.mulTag pc.1).bind fun m =>
                some ((rl.1.add rz.1).add m, CShp.join u rz.2.1 rf0.2.1, rf.2.2)
  | _, _, cs, sh, .tconst a => (evalExprDXC cs sh a).bind fun ra => some (ra.1, ra.2.1, ra.2.2)
  | _, _, cs, sh, .tget m i =>
      (evalExprDXC cs sh m).bind fun rm => (evalExprDXC rm.2.2 sh i).bind fun ri =>
        some (rm.1.add ri.1, rm.2.1, ri.2.2)
  | _, .tbl t, cs, sh, .tset m i a =>
      (evalExprDXC cs sh m).bind fun rm => (evalExprDXC rm.2.2 sh i).bind fun ri =>
        (evalExprDXC ri.2.2 sh a).bind fun ra =>
          some ((rm.1.add ri.1).add ra.1, CShp.join t rm.2.1 ra.2.1, ra.2.2)

theorem evalExprDXC_sound {w : ℕ} (hw : 64 ≤ w) (F : AuthKindFuels) (M L : ℕ)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) :
    ∀ cs sh r, evalExprDXC cs sh e = some r → ∀ Ks, CapsOK F M (exprLoopCaps e ++ Ks) cs →
      CapsOK F M Ks r.2.2 ∧
      ∀ ρ, EnvCShpOK L sh ρ →
        exprWork (pqAuthEMF w).opX e ρ ≤ r.1.eval F M L ∧ CShpOK L t r.2.1 (e.eval ρ) := by
  have hOp : OpHookOK F M L (pqAuthEMF w).opX auMkOpH := auMkOpH_ok F M L hw
  induction e with
  | var v =>
      intro cs sh r h Ks hc; simp only [evalExprDXC, Option.some.injEq] at h; subst h
      exact ⟨hc, fun _ hρ => ⟨Nat.zero_le _, hρ.get v⟩⟩
  | unit | bool _ =>
      intro cs _ r h Ks hc; simp only [evalExprDXC, Option.some.injEq] at h; subst h
      exact ⟨hc, fun _ _ => ⟨Nat.zero_le _, trivial⟩⟩
  | nat n =>
      intro cs _ r h Ks hc; simp only [evalExprDXC, Option.some.injEq] at h; subst h
      exact ⟨hc, fun _ _ => ⟨Nat.zero_le _, by show n ≤ n + 0 * L; omega⟩⟩
  | none | nil =>
      intro cs _ r h Ks hc; simp only [evalExprDXC, Option.some.injEq] at h; subst h
      exact ⟨hc, fun _ _ => ⟨Nat.zero_le _, fun _ hx => nomatch hx⟩⟩
  | add a b iha ihb =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ra, ha, rb, hb, rfl⟩ := h
      simp only [exprLoopCaps, List.append_assoc] at hc
      obtain ⟨h1, sa⟩ := iha cs sh ra ha _ hc; obtain ⟨h2, sb⟩ := ihb _ sh rb hb _ h1
      refine ⟨h2, fun ρ hρ => ?_⟩
      obtain ⟨wa, va⟩ := sa ρ hρ; obtain ⟨wb, vb⟩ := sb ρ hρ
      exact ⟨by simp only [exprWork, FuelPoly.eval_add]; omega, natAdd_ok L va vb⟩
  | sub a b iha ihb =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ra, ha, rb, hb, rfl⟩ := h
      simp only [exprLoopCaps, List.append_assoc] at hc
      obtain ⟨h1, sa⟩ := iha cs sh ra ha _ hc; obtain ⟨h2, sb⟩ := ihb _ sh rb hb _ h1
      refine ⟨h2, fun ρ hρ => ?_⟩
      obtain ⟨wa, va⟩ := sa ρ hρ; obtain ⟨wb, _⟩ := sb ρ hρ
      exact ⟨by simp only [exprWork, FuelPoly.eval_add]; omega, natOK_of_le L va (Nat.sub_le _ _)⟩
  | mulK k a iha =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ra, ha, rfl⟩ := h; obtain ⟨h1, sa⟩ := iha cs sh ra ha _ hc
      exact ⟨h1, fun ρ hρ => let ⟨wa, va⟩ := sa ρ hρ; ⟨wa, natMulK_ok L k va⟩⟩
  | divK k a iha =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ra, ha, rfl⟩ := h; obtain ⟨h1, sa⟩ := iha cs sh ra ha _ hc
      exact ⟨h1, fun ρ hρ => let ⟨wa, va⟩ := sa ρ hρ; ⟨wa, natOK_of_le L va (Nat.div_le_self _ _)⟩⟩
  | modK k a iha =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ra, ha, rfl⟩ := h; obtain ⟨h1, sa⟩ := iha cs sh ra ha _ hc
      exact ⟨h1, fun ρ hρ => let ⟨wa, va⟩ := sa ρ hρ; ⟨wa, natOK_of_le L va (Nat.mod_le _ _)⟩⟩
  | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ra, ha, rb, hb, rfl⟩ := h
      simp only [exprLoopCaps, List.append_assoc] at hc
      obtain ⟨h1, sa⟩ := iha cs sh ra ha _ hc; obtain ⟨h2, sb⟩ := ihb _ sh rb hb _ h1
      refine ⟨h2, fun ρ hρ => ?_⟩
      obtain ⟨wa, _⟩ := sa ρ hρ; obtain ⟨wb, _⟩ := sb ρ hρ
      exact ⟨by simp only [exprWork, FuelPoly.eval_add]; omega, trivial⟩
  | not a iha | len a iha =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ra, ha, rfl⟩ := h; obtain ⟨h1, sa⟩ := iha cs sh ra ha _ hc
      exact ⟨h1, fun ρ hρ => ⟨(sa ρ hρ).1, trivial⟩⟩
  | ite c a b ihc iha ihb =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨rc, hrc, ra, ha, rb, hb, rfl⟩ := h
      simp only [exprLoopCaps, List.append_assoc] at hc
      obtain ⟨h1, sc⟩ := ihc cs sh rc hrc _ hc
      obtain ⟨h2, sa⟩ := iha _ sh ra ha _ h1; obtain ⟨h3, sb⟩ := ihb _ sh rb hb _ h2
      refine ⟨h3, fun ρ hρ => ?_⟩
      obtain ⟨wc, _⟩ := sc ρ hρ; obtain ⟨wa, va⟩ := sa ρ hρ; obtain ⟨wb, vb⟩ := sb ρ hρ
      have hm1 := FuelPoly.eval_le_max_left F M L ra.1 rb.1
      have hm2 := FuelPoly.eval_le_max_right F M L ra.1 rb.1
      dsimp only [exprWork, Expr.eval]
      cases c.eval ρ
      · exact ⟨by simp only [FuelPoly.eval_add]; omega, CShp.join_ok_right _ ra.2.1 rb.2.1 _ vb⟩
      · exact ⟨by simp only [FuelPoly.eval_add]; omega, CShp.join_ok_left _ ra.2.1 rb.2.1 _ va⟩
  | pair a b iha ihb =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ra, ha, rb, hb, rfl⟩ := h
      simp only [exprLoopCaps, List.append_assoc] at hc
      obtain ⟨h1, sa⟩ := iha cs sh ra ha _ hc; obtain ⟨h2, sb⟩ := ihb _ sh rb hb _ h1
      refine ⟨h2, fun ρ hρ => ?_⟩
      obtain ⟨wa, va⟩ := sa ρ hρ; obtain ⟨wb, vb⟩ := sb ρ hρ
      refine ⟨by simp only [exprWork, FuelPoly.eval_add]; omega, va, vb, ?_⟩
      cases b with
      | bool b0 =>
          cases b0 with
          | false => intro _; exact canon32Prop_false _ _
          | true => intro hc0; cases hc0
      | _ => intro hc0; cases hc0
  | fst a iha =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ra, ha, rfl⟩ := h; obtain ⟨h1, sa⟩ := iha cs sh ra ha _ hc
      exact ⟨h1, fun ρ hρ => let ⟨wa, va⟩ := sa ρ hρ; ⟨wa, va.1⟩⟩
  | snd a iha =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ra, ha, rfl⟩ := h; obtain ⟨h1, sa⟩ := iha cs sh ra ha _ hc
      exact ⟨h1, fun ρ hρ => let ⟨wa, va⟩ := sa ρ hρ; ⟨wa, va.2.1⟩⟩
  | inl a iha =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ra, ha, rfl⟩ := h; obtain ⟨h1, sa⟩ := iha cs sh ra ha _ hc
      exact ⟨h1, fun ρ hρ => let ⟨wa, va⟩ := sa ρ hρ;
        ⟨wa, (fun _ he => by cases he; exact va), (fun _ he => by cases he)⟩⟩
  | inr a iha =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ra, ha, rfl⟩ := h; obtain ⟨h1, sa⟩ := iha cs sh ra ha _ hc
      exact ⟨h1, fun ρ hρ => let ⟨wa, va⟩ := sa ρ hρ;
        ⟨wa, (fun _ he => by cases he), (fun _ he => by cases he; exact va)⟩⟩
  | some a iha =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ra, ha, rfl⟩ := h; obtain ⟨h1, sa⟩ := iha cs sh ra ha _ hc
      exact ⟨h1, fun ρ hρ => let ⟨wa, va⟩ := sa ρ hρ; ⟨wa, fun _ he => by cases he; exact va⟩⟩
  | caseOpt e n s ihe ihn ihs =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨re, he, rn, hn, rs, hs, rfl⟩ := h
      simp only [exprLoopCaps, List.append_assoc] at hc
      obtain ⟨h1, se⟩ := ihe cs sh re he _ hc
      obtain ⟨h2, sn⟩ := ihn _ sh rn hn _ h1; obtain ⟨h3, ss⟩ := ihs _ _ rs hs _ h2
      refine ⟨h3, fun ρ hρ => ?_⟩
      obtain ⟨we, ve⟩ := se ρ hρ
      have hm1 := FuelPoly.eval_le_max_left F M L rn.1 rs.1
      have hm2 := FuelPoly.eval_le_max_right F M L rn.1 rs.1
      dsimp only [exprWork, Expr.eval]
      cases hv : e.eval ρ with
      | none =>
          obtain ⟨wn, vn⟩ := sn ρ hρ
          exact ⟨by simp only [Option.elim, FuelPoly.eval_add]; omega, CShp.join_ok_left _ rn.2.1 rs.2.1 _ vn⟩
      | some x =>
          obtain ⟨ws, vs⟩ := ss (.cons x ρ) ⟨ve x hv, hρ⟩
          exact ⟨by simp only [Option.elim, FuelPoly.eval_add]; omega, CShp.join_ok_right _ rn.2.1 rs.2.1 _ vs⟩
  | caseSum e l r ihe ihl ihr =>
      intro cs sh res h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨re, he, rl, hl, rr, hr2, rfl⟩ := h
      simp only [exprLoopCaps, List.append_assoc] at hc
      obtain ⟨h1, se⟩ := ihe cs sh re he _ hc
      obtain ⟨h2, sl⟩ := ihl _ _ rl hl _ h1; obtain ⟨h3, sr⟩ := ihr _ _ rr hr2 _ h2
      refine ⟨h3, fun ρ hρ => ?_⟩
      obtain ⟨we, ve⟩ := se ρ hρ
      have hm1 := FuelPoly.eval_le_max_left F M L rl.1 rr.1
      have hm2 := FuelPoly.eval_le_max_right F M L rl.1 rr.1
      dsimp only [exprWork, Expr.eval]
      cases hv : e.eval ρ with
      | inl x =>
          obtain ⟨wl, vl⟩ := sl (.cons x ρ) ⟨ve.1 x hv, hρ⟩
          exact ⟨by simp only [Sum.elim, FuelPoly.eval_add]; omega, CShp.join_ok_left _ rl.2.1 rr.2.1 _ vl⟩
      | inr y =>
          obtain ⟨wr, vr⟩ := sr (.cons y ρ) ⟨ve.2 y hv, hρ⟩
          exact ⟨by simp only [Sum.elim, FuelPoly.eval_add]; omega, CShp.join_ok_right _ rl.2.1 rr.2.1 _ vr⟩
  | letE x b ihx ihb =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨rx, hx, rb, hb, rfl⟩ := h
      simp only [exprLoopCaps, List.append_assoc] at hc
      obtain ⟨h1, sx⟩ := ihx cs sh rx hx _ hc; obtain ⟨h2, sb⟩ := ihb _ _ rb hb _ h1
      refine ⟨h2, fun ρ hρ => ?_⟩
      obtain ⟨wx, vx⟩ := sx ρ hρ; obtain ⟨wb, vb⟩ := sb (.cons (x.eval ρ) ρ) ⟨vx, hρ⟩
      exact ⟨by simp only [exprWork, FuelPoly.eval_add]; omega, vb⟩
  | op o a iha =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ra, ha, ro, ho, rfl⟩ := h
      simp only [auOpC, Option.map_eq_some_iff] at ho
      obtain ⟨ro', ho', rfl⟩ := ho
      obtain ⟨h1, sa⟩ := iha cs sh ra ha _ hc
      refine ⟨h1, fun ρ hρ => ?_⟩
      obtain ⟨wa, va⟩ := sa ρ hρ
      obtain ⟨wo, vo⟩ := hOp o (CShp.toBShp _ ra.2.1) ro' ho' (a.eval ρ) (va.toBShp _ _)
      exact ⟨by simp only [exprWork, FuelPoly.eval_add]; omega, CShpOK.ofBShp _ _ _ vo⟩
  | cons x l ihx ihl =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨rx, hx, rl, hl, rfl⟩ := h
      simp only [exprLoopCaps, List.append_assoc] at hc
      obtain ⟨h1, sx⟩ := ihx cs sh rx hx _ hc; obtain ⟨h2, sl⟩ := ihl _ sh rl hl _ h1
      refine ⟨h2, fun ρ hρ => ?_⟩
      obtain ⟨wx, vx⟩ := sx ρ hρ; obtain ⟨wl, vl⟩ := sl ρ hρ
      refine ⟨by simp only [exprWork, FuelPoly.eval_add]; omega, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact CShp.join_el_left vx
      · exact CShp.join_el_right (vl y hy)
  | take n l ihn ihl =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨rn, hn, rl, hl, rfl⟩ := h
      simp only [exprLoopCaps, List.append_assoc] at hc
      obtain ⟨h1, sn⟩ := ihn cs sh rn hn _ hc; obtain ⟨h2, sl⟩ := ihl _ sh rl hl _ h1
      refine ⟨h2, fun ρ hρ => ?_⟩
      obtain ⟨wn, _⟩ := sn ρ hρ; obtain ⟨wl, vl⟩ := sl ρ hρ
      exact ⟨by simp only [exprWork, FuelPoly.eval_add]; omega,
        fun y hy => vl y (List.mem_of_mem_take hy)⟩
  | appendL K a b iha ihb =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ra, ha, rb, hb, rfl⟩ := h
      simp only [exprLoopCaps, List.append_assoc] at hc
      obtain ⟨h1, sa⟩ := iha cs sh ra ha _ hc; obtain ⟨h2, sb⟩ := ihb _ sh rb hb _ h1
      refine ⟨h2, fun ρ hρ => ?_⟩
      obtain ⟨wa, va⟩ := sa ρ hρ; obtain ⟨wb, vb⟩ := sb ρ hρ
      refine ⟨by simp only [exprWork, FuelPoly.eval_add]; omega, fun y hy => ?_⟩
      simp only [Expr.eval] at hy
      rcases List.mem_append.1 (List.mem_of_mem_take hy) with hy | hy
      · exact CShp.join_el_left (va y hy)
      · exact CShp.join_el_right (vb y hy)
  | findB K l p ihl ihp =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨pc, hpc, rl, hl, rp, hp, m, hm, rfl⟩ := h
      simp only [exprLoopCaps, List.cons_append, List.append_assoc] at hc
      obtain ⟨hK, hc0⟩ := capsOK_cons F M hpc hc
      obtain ⟨h1, sl⟩ := ihl _ sh rl hl _ hc0; obtain ⟨h2, sp⟩ := ihp _ _ rp hp _ h1
      refine ⟨h2, fun ρ hρ => ?_⟩
      obtain ⟨wl, vl⟩ := sl ρ hρ
      have hloop : loopX K (l.eval ρ) (fun x => exprWork (pqAuthEMF w).opX p (.cons x ρ)) ≤
          K * rp.1.eval F M L :=
        loopX_le_mul_mem K _ _ fun x hx => (sp (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).1
      have hm' := FuelPoly.mulTag_sound F M L hK hm
      exact ⟨by simp only [exprWork, FuelPoly.eval_add]; omega,
        fun v hv => vl v (List.mem_of_mem_take (List.mem_of_find?_eq_some hv))⟩
  | anyB K l p ihl ihp =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨pc, hpc, rl, hl, rp, hp, m, hm, rfl⟩ := h
      simp only [exprLoopCaps, List.cons_append, List.append_assoc] at hc
      obtain ⟨hK, hc0⟩ := capsOK_cons F M hpc hc
      obtain ⟨h1, sl⟩ := ihl _ sh rl hl _ hc0; obtain ⟨h2, sp⟩ := ihp _ _ rp hp _ h1
      refine ⟨h2, fun ρ hρ => ?_⟩
      obtain ⟨wl, vl⟩ := sl ρ hρ
      have hloop : loopX K (l.eval ρ) (fun x => exprWork (pqAuthEMF w).opX p (.cons x ρ)) ≤
          K * rp.1.eval F M L :=
        loopX_le_mul_mem K _ _ fun x hx => (sp (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).1
      have hm' := FuelPoly.mulTag_sound F M L hK hm
      exact ⟨by simp only [exprWork, FuelPoly.eval_add]; omega, trivial⟩
  | mapB K l f ihl ihf =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨pc, hpc, rl, hl, rf, hf, m, hm, rfl⟩ := h
      simp only [exprLoopCaps, List.cons_append, List.append_assoc] at hc
      obtain ⟨hK, hc0⟩ := capsOK_cons F M hpc hc
      obtain ⟨h1, sl⟩ := ihl _ sh rl hl _ hc0; obtain ⟨h2, sf⟩ := ihf _ _ rf hf _ h1
      refine ⟨h2, fun ρ hρ => ?_⟩
      obtain ⟨wl, vl⟩ := sl ρ hρ
      have hloop : loopX K (l.eval ρ) (fun x => exprWork (pqAuthEMF w).opX f (.cons x ρ)) ≤
          K * rf.1.eval F M L :=
        loopX_le_mul_mem K _ _ fun x hx => (sf (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).1
      have hm' := FuelPoly.mulTag_sound F M L hK hm
      refine ⟨by simp only [exprWork, FuelPoly.eval_add]; omega, fun y hy => ?_⟩
      simp only [Expr.eval, List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact (sf (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).2
  | foldrB K l z f ihl ihz ihf =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨pc, hpc, rl, hl, rz, hz, rf0, -, rf, hf, _, hg, m, hm, rfl⟩ := h
      have hle := guardB_eq hg
      simp only [exprLoopCaps, List.cons_append, List.append_assoc] at hc
      obtain ⟨hK, hc0⟩ := capsOK_cons F M hpc hc
      obtain ⟨h1, sl⟩ := ihl _ sh rl hl _ hc0; obtain ⟨h2, sz⟩ := ihz _ sh rz hz _ h1
      obtain ⟨h3, sf⟩ := ihf _ _ rf hf _ h2
      refine ⟨h3, fun ρ hρ => ?_⟩
      obtain ⟨wl, vl⟩ := sl ρ hρ; obtain ⟨wz, vz⟩ := sz ρ hρ
      obtain ⟨hfx, hfv⟩ := foldrX_le_inv (fun x acc => f.eval (.cons x (.cons acc ρ)))
        (fun x acc => exprWork (pqAuthEMF w).opX f (.cons x (.cons acc ρ)))
        (fun acc => CShpOK L _ (CShp.join _ rz.2.1 rf0.2.1) acc)
        (fun x => x ∈ (l.eval ρ).take K) (rf.1.eval F M L)
        (fun x acc hx hacc => (sf (.cons x (.cons acc ρ)) ⟨vl x (List.mem_of_mem_take hx), hacc, hρ⟩).1)
        (fun x acc hx hacc => CShp.le_ok _ _ _ _ hle
          (sf (.cons x (.cons acc ρ)) ⟨vl x (List.mem_of_mem_take hx), hacc, hρ⟩).2)
        ((l.eval ρ).take K) (z.eval ρ) (fun _ hx => hx) (CShp.join_ok_left _ _ _ _ vz)
      have hlen : ((l.eval ρ).take K).length * rf.1.eval F M L ≤ K * rf.1.eval F M L :=
        Nat.mul_le_mul_right _ (List.length_take_le K _)
      have hm' := FuelPoly.mulTag_sound F M L hK hm
      exact ⟨by simp only [exprWork, FuelPoly.eval_add]; omega, hfv⟩
  | tconst a iha =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ra, ha, rfl⟩ := h; obtain ⟨h1, sa⟩ := iha cs sh ra ha _ hc
      exact ⟨h1, fun ρ hρ => ⟨(sa ρ hρ).1, fun _ => (sa ρ hρ).2⟩⟩
  | tget m i ihm ihi =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨rm, hm, ri, hi, rfl⟩ := h
      simp only [exprLoopCaps, List.append_assoc] at hc
      obtain ⟨h1, sm⟩ := ihm cs sh rm hm _ hc; obtain ⟨h2, si⟩ := ihi _ sh ri hi _ h1
      refine ⟨h2, fun ρ hρ => ?_⟩
      obtain ⟨wm, vm⟩ := sm ρ hρ; obtain ⟨wi, _⟩ := si ρ hρ
      exact ⟨by simp only [exprWork, FuelPoly.eval_add]; omega, vm _⟩
  | tset m i a ihm ihi iha =>
      intro cs sh r h Ks hc
      simp only [evalExprDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨rm, hm, ri, hi, ra, ha, rfl⟩ := h
      simp only [exprLoopCaps, List.append_assoc] at hc
      obtain ⟨h1, sm⟩ := ihm cs sh rm hm _ hc
      obtain ⟨h2, si⟩ := ihi _ sh ri hi _ h1; obtain ⟨h3, sa⟩ := iha _ sh ra ha _ h2
      refine ⟨h3, fun ρ hρ => ?_⟩
      obtain ⟨wm, vm⟩ := sm ρ hρ; obtain ⟨wi, _⟩ := si ρ hρ; obtain ⟨wa, va⟩ := sa ρ hρ
      refine ⟨by simp only [exprWork, FuelPoly.eval_add]; omega, fun j => ?_⟩
      dsimp only [Expr.eval]; split_ifs
      · exact CShp.join_el_right va
      · exact CShp.join_el_left (vm j)

/-! ## §4. Direct `canonAuTruncQuery` Hook (`auTruncQOut`) & Soundness -/

private theorem pqAuthEMF_opX_of_pqMFOpB {w : ℕ} (hw : 64 ≤ w) (o : AtomicPureOp)
    (ho : pqMFOpB o = true) (x : (pqAtomicOps.dom o).denote) :
    (pqAuthEMF w).opX o x = (pqEMF w).opX o x := by
  have hc : pqMFTbl w o ≠ none := pqMFOpB_covers w hw o ho
  cases hm : pqMFTbl w o with
  | none => exact absurd hm hc
  | some io =>
    have hAuth : pqAuthMFTbl w o = some io := by
      simp [pqAuthMFTbl, Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl.orElse, hm]
    show (Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE
        (Computational.Proofs.WordRAM.Compile.LoopBaseExt.loopBase pqAtomicOps) (pqAuthMFTbl w)).opX o x =
      (Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE
        (Computational.Proofs.WordRAM.Compile.LoopBaseExt.loopBase pqAtomicOps) (pqMFTbl w)).opX o x
    simp [Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE, hAuth, hm]

private theorem authOpX_pbytesLit32_nil_le {w : ℕ} (hw : 64 ≤ w) :
    (pqAuthEMF w).opX (.pbytesLit 32 []) () ≤ 45 := by
  rw [pqAuthEMF_opX_of_pqMFOpB hw (.pbytesLit 32 []) rfl ()]
  have hw0 : ¬w = 0 := by omega
  let io := Computational.Proofs.WordRAM.Compile.InlineLitOps.litOp (O := pqAtomicOps) w
    (@sEnc pqAtomicSig _ (.pbytes 32) []) (.pbytesLit 32 [])
  have hLit : Computational.Proofs.WordRAM.Compile.InlineLitOps.atomicLitTbl 0 Empty w 36
      (.pbytesLit 32 []) = some io := by
    simp [Computational.Proofs.WordRAM.Compile.InlineLitOps.atomicLitTbl, hw0, io]
  have hTbl : pqMFTbl w (.pbytesLit 32 []) = some io := by
    simp [pqMFTbl, Computational.Proofs.WordRAM.Compile.PqMFTable.pqLitAllTbl,
      Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl.orElse,
      show Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFTbl0 w (.pbytesLit 32 []) = none from rfl,
      hLit]
  show (Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE
      (Computational.Proofs.WordRAM.Compile.LoopBaseExt.loopBase pqAtomicOps) (pqMFTbl w)).opX
      (.pbytesLit 32 []) () ≤ 45
  simp only [Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE, hTbl, io,
    Computational.Proofs.WordRAM.Compile.InlineLitOps.litOp, sEnc]
  rw [Computational.Proofs.WordRAM.Compile.InlineLitOps.litWords_length (by omega)]
  have h1 : (BitCodec.encode ([] : Bytes)).length = 1 := rfl
  rw [h1]
  have hwf : _root_.MainSecurity.wordsFor w 1 ≤ 1 := by
    unfold _root_.MainSecurity.wordsFor
    simp only [hw0, ↓reduceIte]
    exact Nat.div_le_of_le_mul (by omega)
  omega

private theorem authOpX_pbytesWiden {w : ℕ} (hw : 64 ≤ w) (m n : ℕ+) (bs : Bytes) :
    (pqAuthEMF w).opX (.pbytesWiden m n) bs = 6 :=
  (pqAuthEMF_opX_of_pqMFOpB hw (.pbytesWiden m n) rfl bs).trans (pqEMF_opX_pbytesWiden w m n bs)

private theorem authOpX_pbytesLen {w : ℕ} (hw : 64 ≤ w) (m : ℕ+) (bs : Bytes) :
    (pqAuthEMF w).opX (.pbytesLen m) bs = 13 :=
  (pqAuthEMF_opX_of_pqMFOpB hw (.pbytesLen m) rfl bs).trans (pqEMF_opX_pbytesLen w m bs)

private theorem authOpX_pbytesTakeK {w : ℕ} (hw : 64 ≤ w) (n k : ℕ+) (bs : Bytes) :
    (pqAuthEMF w).opX (.pbytesTakeK n k) bs = 38 * bs.length + 66 :=
  (pqAuthEMF_opX_of_pqMFOpB hw (.pbytesTakeK n k) rfl bs).trans (pqEMF_opX_pbytesTakeK w n k bs)

private theorem exprWork_castPB {w : ℕ} {a b : ℕ+} (h : a = b) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PB a)) (ρ : Env Γ) :
    exprWork (pqAuthEMF w).opX (CanonComp.castPB h e) ρ = exprWork (pqAuthEMF w).opX e ρ := by
  subst h; rfl

private theorem castPB_eval {a b : ℕ+} (h : a = b) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PB a)) (ρ : Env Γ) :
    (CanonComp.castPB h e).eval ρ = e.eval ρ := by
  subst h; rfl

private theorem widenPBE_eval_len_le (m n : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PB m)) (ρ : Env Γ) :
    ((widenPBE m n e).eval ρ).length ≤ (e.eval ρ).length := by
  unfold widenPBE; split_ifs with h1 h2
  · rw [castPB_eval h1]
  · rw [castPB_eval]; rfl
  · exact List.length_take_le' n (e.eval ρ)

private theorem exprWork_widenPBE_le {w : ℕ} (hw : 64 ≤ w) (m n : ℕ+)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PB m)) (ρ : Env Γ) :
    exprWork (pqAuthEMF w).opX (widenPBE m n e) ρ ≤
      exprWork (pqAuthEMF w).opX e ρ + 38 * (e.eval ρ).length + 66 := by
  unfold widenPBE; split_ifs with h1 h2
  · rw [exprWork_castPB h1]; omega
  · rw [exprWork_castPB]; dsimp only [exprWork]; rw [authOpX_pbytesWiden hw]; omega
  · dsimp only [exprWork]; rw [authOpX_pbytesTakeK hw]; omega

/-- Number of `pbytes` leaves truncated by `truncE t`. -/
@[expose] def truncLeaves : Ty pqAtomicSig → ℕ
  | .base (.pbytes _) => 1
  | .prod a b => truncLeaves a + truncLeaves b
  | .opt a => truncLeaves a
  | _ => 0

private theorem exprWork_truncE_le {w : ℕ} (hw : 64 ≤ w) (cap : ℕ) :
    ∀ (t : Ty pqAtomicSig) {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ t) (ρ : Env Γ),
      exprWork (pqAuthEMF w).opX e ρ = 0 →
      BShpOK 0 t (capShp cap t) (e.eval ρ) →
      exprWork (pqAuthEMF w).opX (truncE t e) ρ ≤ truncLeaves t * (38 * cap + 66)
  | .base s, _, e, ρ, hz, hb => by
      cases s with
      | pbytes k =>
          dsimp only [truncE, exprWork, truncLeaves]
          rw [hz, authOpX_pbytesTakeK hw]
          have hl : (e.eval ρ).length ≤ cap := by simpa [BShpOK, baseOK, capShp, BLin.eval] using hb
          omega
      | _ => dsimp only [truncE]; rw [hz]; exact Nat.zero_le _
  | .prod a b, _, e, ρ, hz, hb => by
      dsimp only [truncE, exprWork, truncLeaves]
      have ha := exprWork_truncE_le hw cap a (.fst e) ρ (by dsimp only [exprWork]; exact hz) hb.1
      have hbb := exprWork_truncE_le hw cap b (.snd e) ρ (by dsimp only [exprWork]; exact hz) hb.2
      rw [Nat.add_mul]; omega
  | .opt a, _, e, ρ, hz, hb => by
      dsimp only [truncE, exprWork, truncLeaves]
      rw [hz, Nat.zero_add]
      rcases hv : e.eval ρ with _ | x
      · exact Nat.zero_le _
      · exact exprWork_truncE_le hw cap a (.var .zero) (.cons x ρ) rfl (hb x hv)
  | .unit, _, _, _, hz, _ | .bool, _, _, _, hz, _ | .nat, _, _, _, hz, _
  | .sum _ _, _, _, _, hz, _ | .list _, _, _, _, hz, _ | .tbl _, _, _, _, hz, _ => by
      dsimp only [truncE]; rw [hz]; exact Nat.zero_le _

/-- Bit-length cap on `pqAuthSigDdhAnsBridge.toQ g x` from input shape. -/
@[expose] def bcapQSigDdh (g : pqAuthSigAndDdhIface.Tag)
    (sh : BShp (pqAuthSigAndDdhIface.dom g)) : Option BLin :=
  match g with
  | .inl _ => (bcapS _ sh).map fun b => ⟨b.c + 13, b.kq⟩
  | .inr (.inl _) => some ⟨9 * sh.c + 70, 9 * sh.kq⟩
  | .inr (.inr ()) => some ⟨9 * (sh.1.c + sh.2.1.c + sh.2.2.c) + 5,
      9 * (sh.1.kq + sh.2.1.kq + sh.2.2.kq)⟩

private theorem bcapQSigDdh_ok {w : ℕ} (hw0 : 0 < w) (L : ℕ) (g : pqAuthSigAndDdhIface.Tag)
    (sh : BShp (pqAuthSigAndDdhIface.dom g)) (b : BLin)
    (x : (pqAuthSigAndDdhIface.dom g).denote)
    (hb : bcapQSigDdh g sh = some b) (hx : BShpOK L _ sh x) :
    (BitCodec.encode (pqAuthSigDdhAnsBridge.toQ g x)).length ≤ b.eval L := by
  rcases g with t | (m | u)
  · rw [← (pqAuthSigDdhQuerySer hw0).bits_eq (.inl t) x]
    simp only [bcapQSigDdh, Option.map_eq_some_iff] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    show (false :: (authPTagDomSer (w := w) regQ_ge_13 t).bits x).length ≤ _
    rcases t with p | p
    · have hp := ptagIdx_encode_len_le p
      have hf := flatBits_le (w := w) regQ_ge_13 L _ (ptagDom_flat p) [] sh a x ha hx
      show (false :: (BitCodec.encode (ptagIdx p) ++
        (flatSer (w := w) regQ_ge_13 _ (ptagDom_flat p) []).bits x)).length ≤ _
      simp only [List.length_cons, List.length_append, BLin.eval] at hf ⊢; omega
    · have hp := fmTagIdx_encode_len_le p
      have hf := flatBits_le (w := w) regQ_ge_13 L _ (fmTagDom_flat p) [] sh a x ha hx
      show (false :: (BitCodec.encode (fmTagIdx p) ++
        (flatSer (w := w) regQ_ge_13 _ (fmTagDom_flat p) []).bits x)).length ≤ _
      simp only [List.length_cons, List.length_append, BLin.eval] at hf ⊢; omega
  · simp only [bcapQSigDdh, Option.some.injEq] at hb; subst hb
    let xb : Bytes := x
    have hlen : (BitCodec.encode (pqAuthSigDdhAnsBridge.toQ (.inr (.inl m)) xb)).length =
        2 + (BitCodec.encode xb).length := by
      change (true :: false :: BitCodec.encode xb).length = _; simp; omega
    have hxb := bytes_encode_length xb
    have hx' : xb.length ≤ sh.c + sh.kq * L := hx
    change (BitCodec.encode (pqAuthSigDdhAnsBridge.toQ (.inr (.inl m)) xb)).length ≤ _
    rw [hlen]; simp only [BLin.eval]
    have e : 9 * sh.kq * L = 9 * (sh.kq * L) := Nat.mul_assoc _ _ _
    rw [e]; omega
  · cases u
    simp only [bcapQSigDdh, Option.some.injEq] at hb; subst hb
    obtain ⟨u0, v0, z0⟩ := x
    change (BitCodec.encode (pqAuthSigDdhToQ (.inr (.inr ())) (u0, v0, z0))).length ≤ _
    rw [toQ_ddh_encode_len u0 v0 z0]
    have h1 : u0.length ≤ sh.1.c + sh.1.kq * L := hx.1
    have h2 : v0.length ≤ sh.2.1.c + sh.2.1.kq * L := hx.2.1
    have h3 : z0.length ≤ sh.2.2.c + sh.2.2.kq * L := hx.2.2
    simp only [BLin.eval]
    have e : 9 * (sh.1.kq + sh.2.1.kq + sh.2.2.kq) * L =
        9 * (sh.1.kq * L) + 9 * (sh.2.1.kq * L) + 9 * (sh.2.2.kq * L) := by ring
    rw [e]; omega

/-- Direct query hook for `canonAuTruncQuery tightWidths g e`! -/
@[expose] def auTruncQOut (g : pqAuthSigAndDdhIface.Tag)
    (sh : CShp (pqAuthSigAndDdhIface.dom g)) :
    Option (FuelPoly × CShp (pqAuthSigAndDdhIface.cod g)) :=
  match g with
  | .inl (.inl .isCanonical) => some (FuelPoly.const 45000, ())
  | .inr (.inr ()) =>
      let sz := sh.2.1.2.1
      some (FuelPoly.lin (441 * sz.c + 45000) (441 * sz.kq), ())
  | .inl (.inl t) =>
      let cap := auPTagCapG authAnsCap (.inl t)
      let tCost := truncLeaves (pqAuthSigAndDdhIface.cod (.inl (.inl t))) * (38 * (cap / 9) + 66)
      (bcapQSigDdh (.inl (.inl t)) (CShp.toBShp _ sh)).map fun a =>
        (FuelPoly.lin (54 * a.c + 68 * cap + 192 + 14306 + 200 + tCost) (54 * a.kq),
          CShp.decl (cap / 9) _)
  | .inr (.inl m) =>
      let cap := 2 ^ 17
      let tCost := 38 * (cap / 9) + 66
      (bcapQSigDdh (.inr (.inl m)) (CShp.toBShp _ sh)).map fun a =>
        (FuelPoly.lin (54 * a.c + 68 * cap + 192 + 14306 + 200 + tCost) (54 * a.kq),
          CShp.decl (cap / 9) _)
  | .inl (.inr t) =>
      let cap := auPTagCapG authAnsCap (.inr t)
      let oCost := 2 * (38 * (cap / 9) + 66)
      if layFlat (pqAuthSigDdhAnsBridge.codLay (.inl (.inr t))) then
        (bcapQSigDdh (.inl (.inr t)) (CShp.toBShp _ sh)).map fun a =>
          (FuelPoly.lin (54 * a.c + 68 * cap + 192 + 14306 + 200 + oCost) (54 * a.kq),
            CShp.ofBShp _ (capShp (cap / 9) _))
      else none

private theorem gsupp_truncQ_mem {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (ρ : Env Γ) {y : t.denote}
    (hy : y ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns (wireEval (truncQ c) ρ)) :
    ∃ x ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns (wireEval c ρ),
      y = (truncE t (.var .zero)).eval (.cons x ρ) := by
  dsimp only [truncQ, wireEval] at hy
  obtain ⟨x, hx, hyx⟩ := Computational.Proofs.WordRAM.Compile.CompileSim.gsupp_bind_elim hy
  exact ⟨x, hx, gsupp_pure_subset _ _ hyx⟩

private theorem dynX_bind_ret {w : ℕ} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ a) (k : Comp pqAtomicOps pqAuthSigAndDdhIface (a :: Γ) b) (ρ : Env Γ) :
    dynX auSigDdhRawAns (auSigDdhRawSiteD w) (.bind (.ret e) k) ρ =
      exprWork (pqAuthEMF w).opX e ρ +
        dynX auSigDdhRawAns (auSigDdhRawSiteD w) k (.cons (e.eval ρ) ρ) := by
  dsimp only [dynX, wireEval]
  have h : gsupp pqAuthSigAndDdhIface auSigDdhRawAns (pure (e.eval ρ)) = {e.eval ρ} := by
    ext v; simp [gsupp]
  rw [h, Set.image_singleton, csSup_singleton]; rfl

private theorem dynX_truncQ_le {w : ℕ} (hw : 64 ≤ w) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (ρ : Env Γ)
    (hB : ∀ x ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns (wireEval c ρ),
      BShpOK 0 t (capShp cap t) x) :
    dynX auSigDdhRawAns (auSigDdhRawSiteD w) (truncQ c) ρ ≤
      dynX auSigDdhRawAns (auSigDdhRawSiteD w) c ρ + truncLeaves t * (38 * cap + 66) := by
  dsimp only [truncQ, dynX]
  refine Nat.add_le_add_left ?_ _
  refine csSup_le' ?_
  rintro _ ⟨x, hx, rfl⟩
  exact exprWork_truncE_le hw cap t (.var .zero) (.cons x ρ) rfl (hB x hx)

private theorem dynX_qSingle {w : ℕ} (hw192 : w ≤ 192) (F : AuthKindFuels) (M L : ℕ)
    {Γ : List (Ty pqAtomicSig)} {t0 : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t0)
    (g' : pqAuthSigAndDdhIface.Tag) (e' : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g'))
    (ρ : Env Γ) (a : BLin) (Δ : ℕ)
    (hW : exprWork (pqAuthEMF w).opX e' ρ ≤ exprWork (pqAuthEMF w).opX e ρ + 5 * a.eval L + Δ)
    (hE : (BitCodec.encode (pqAuthSigDdhAnsBridge.toQ g' (e'.eval ρ))).length ≤ a.eval L) :
    dynX auSigDdhRawAns (auSigDdhRawSiteD w) (.query g' e') ρ ≤
      exprWork (pqAuthEMF w).opX e ρ +
        (FuelPoly.lin (54 * a.c + 68 * auAuthSigDdhCapG authAnsCap g' + 192 + 14306 + Δ)
          (54 * a.kq)).eval F M L := by
  dsimp only [dynX, auSigDdhRawSiteD, auSigDdhRawBitsQ]
  simp only [FuelPoly.eval, FuelPoly.lin, BLin.eval] at hW hE ⊢
  have e1 : 54 * a.kq * L = 54 * (a.kq * L) := Nat.mul_assoc _ _ _
  rw [e1]; omega

private theorem gsupp_qAnsCap {Γ : List (Ty pqAtomicSig)} (g' : pqAuthSigAndDdhIface.Tag)
    (e' : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g')) (ρ : Env Γ)
    (hf : layFlat (pqAuthSigDdhAnsBridge.codLay g') = true) (y : (pqAuthSigAndDdhIface.cod g').denote)
    (hy : y ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns (wireEval (.query g' e') ρ)) :
    BShpOK 0 _ (capShp (auAuthSigDdhCapG authAnsCap g' / 9) _) y :=
  capShp_ok 0 _ _ y hf (gsupp_query_inr_subset auSigDdhRawAns g' (e'.eval ρ) hy)

private theorem bshp_truncE_le (cap : ℕ) :
    ∀ (t0 : Ty pqAtomicSig) {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ t0) (ρ : Env Γ),
      BShpOK 0 t0 (capShp cap t0) (e.eval ρ) →
      BShpOK 0 t0 (capShp cap t0) ((truncE t0 e).eval ρ)
  | .base s, _, e, ρ, hv => by
      cases s with
      | pbytes k =>
          show ((e.eval ρ).take k).length ≤ _
          exact le_trans (List.length_take_le' k (e.eval ρ)) hv
      | _ => exact hv
  | .prod t1 t2, _, e, ρ, hv =>
      ⟨bshp_truncE_le cap t1 (.fst e) ρ hv.1, bshp_truncE_le cap t2 (.snd e) ρ hv.2⟩
  | .opt t1, _, e, ρ, hv => fun z hz => by
      dsimp only [truncE, Expr.eval] at hz
      rcases hv' : e.eval ρ with _ | v0
      · simp [hv'] at hz
      · simp only [hv', Option.some.injEq] at hz; subst hz
        exact bshp_truncE_le cap t1 (.var .zero) (.cons v0 ρ) (hv v0 hv')
  | .unit, _, _, _, hv | .bool, _, _, _, hv | .nat, _, _, _, hv
  | .sum _ _, _, _, _, hv | .list _, _, _, _, hv | .tbl _, _, _, _, hv => hv

private theorem auTruncQOut_ok_isCanonical {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (F : AuthKindFuels) (M L : ℕ) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ) :
    dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncQuery tightWidths (.inl (.inl .isCanonical)) e) ρ ≤
      exprWork (pqAuthEMF w).opX e ρ + (FuelPoly.const 45000).eval F M L := by
  have hw0 : 0 < w := by omega
  dsimp only [canonAuTruncQuery]
  rw [dynX_bind_ret, dynX_bind_ret]
  have hok : exprWork (pqAuthEMF w).opX
      (.eqN (.op (O := pqAtomicOps) (.pbytesLen 32) .v0) (.nat 32)) (.cons (e.eval ρ) ρ) = 13 := by
    simp [exprWork, Expr.v0, authOpX_pbytesLen hw64]
  have hlit := authOpX_pbytesLit32_nil_le hw64
  rw [hok]
  set b0 : Bool := decide ((e.eval ρ).length = 32)
  have hb0 : (Expr.eqN (.op (O := pqAtomicOps) (.pbytesLen 32) .v0) (.nat 32)).eval
      (.cons (e.eval ρ) ρ) = b0 := rfl
  rw [hb0]
  dsimp only [dynX, auSigDdhRawSiteD, FuelPoly.eval, FuelPoly.const]
  have h0 : ∀ S : Set Bool, sSup ((fun x : Bool => exprWork (pqAuthEMF w).opX (.and .v1 .v0)
      (.cons x (.cons b0 (.cons (e.eval ρ) ρ)))) '' S) = 0 :=
    fun _ => Nat.le_zero.mp (csSup_le' (by rintro _ ⟨_, _, rfl⟩; simp [exprWork, Expr.v0, Expr.v1]))
  rw [h0]
  have hargW : exprWork (pqAuthEMF w).opX
      (.ite .v0 .v1 (.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit))
      (.cons b0 (.cons (e.eval ρ) ρ)) ≤ 45 := by
    dsimp only [exprWork, Expr.eval, Expr.v0, Expr.v1, Env.get]
    omega
  have hargL : ((Expr.ite (O := pqAtomicOps) .v0 .v1 (.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit)).eval
      (.cons b0 (.cons (e.eval ρ) ρ))).length ≤ 32 := by
    dsimp only [Expr.eval, Expr.v0, Expr.v1, Env.get]
    by_cases h32 : (e.eval ρ).length = 32 <;> simp [b0, h32, AtomicPureOp.eval]
  have hq : auSigDdhRawBitsQ w (.inl (.inl .isCanonical))
      ((Expr.ite (O := pqAtomicOps) .v0 .v1 (.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit)).eval
        (.cons b0 (.cons (e.eval ρ) ρ))) ≤ 44800 := by
    unfold auSigDdhRawBitsQ
    have hb := bcapQSigDdh_ok hw0 0 (.inl (.inl .isCanonical)) ⟨32, 0⟩ ⟨302, 0⟩ _ rfl
      (by show _ ≤ 32 + 0 * 0; omega)
    have hcap : auAuthSigDdhCapG authAnsCap (.inl (.inl .isCanonical)) = 8 := rfl
    simp only [BLin.eval] at hb; rw [hcap]; omega
  omega

private theorem auTruncQOut_ok_ptag {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (F : AuthKindFuels) (M L : ℕ) {Γ : List (Ty pqAtomicSig)} (pt : PTag) (hIso : pt ≠ .isCanonical)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom (.inl (.inl pt))))
    (sh : CShp (pqAuthSigAndDdhIface.dom (.inl (.inl pt))))
    (r : FuelPoly × CShp (pqAuthSigAndDdhIface.cod (.inl (.inl pt))))
    (hr : auTruncQOut (.inl (.inl pt)) sh = some r) (ρ : Env Γ) (he : CShpOK L _ sh (e.eval ρ)) :
    dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncQuery tightWidths (.inl (.inl pt)) e) ρ ≤
      exprWork (pqAuthEMF w).opX e ρ + r.1.eval F M L ∧
    ∀ y ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
        (wireEval (canonAuTruncQuery tightWidths (.inl (.inl pt)) e) ρ),
      CShpOK L _ r.2 y := by
  have hw0 : 0 < w := by omega
  have hB : BShpOK L _ (CShp.toBShp _ sh) (e.eval ρ) := he.toBShp _ _
  have hr' : (bcapQSigDdh (.inl (.inl pt)) (CShp.toBShp _ sh)).map (fun a =>
      (FuelPoly.lin (54 * a.c + 68 * auPTagCapG authAnsCap (.inl pt) + 192 + 14306 + 200 +
        truncLeaves (pqAuthSigAndDdhIface.cod (.inl (.inl pt))) *
          (38 * (auPTagCapG authAnsCap (.inl pt) / 9) + 66)) (54 * a.kq),
       CShp.decl (auPTagCapG authAnsCap (.inl pt) / 9) _)) = some r := by
    cases pt with | isCanonical => exact absurd rfl hIso | _ => exact hr
  simp only [Option.map_eq_some_iff] at hr'
  obtain ⟨a, ha, rfl⟩ := hr'
  have htr : canonAuTruncQuery tightWidths (.inl (.inl pt)) e =
      truncQ (canonAuthSigDdhQuery tightWidths (.inl (.inl pt)) e) := by
    cases pt with | isCanonical => exact absurd rfl hIso | _ => rfl
  rw [htr]
  have hinner :
      dynX auSigDdhRawAns (auSigDdhRawSiteD w)
          (canonAuthSigDdhQuery tightWidths (.inl (.inl pt)) e) ρ ≤
        exprWork (pqAuthEMF w).opX e ρ +
          (FuelPoly.lin (54 * a.c + 68 * auPTagCapG authAnsCap (.inl pt) + 192 + 14306 + 200)
            (54 * a.kq)).eval F M L ∧
      ∀ x ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
          (wireEval (canonAuthSigDdhQuery tightWidths (.inl (.inl pt)) e) ρ),
        BShpOK 0 _ (capShp (auPTagCapG authAnsCap (.inl pt) / 9) _) x := by
    cases pt with
    | isCanonical => exact absurd rfl hIso
    | x25519 | x25519Base | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps =>
        exact ⟨dynX_qSingle hw192 F M L e _ e ρ a 200 (by omega)
          (bcapQSigDdh_ok hw0 L _ _ a _ ha hB), fun x hx => gsupp_qAnsCap _ _ ρ (by decide) x hx⟩
    | sigSign m =>
        dsimp only [canonAuthSigDdhQuery, canonAuthPTagQuery]
        dsimp only [bcapQSigDdh, bcapS, BLin.add, CShp.toBShp, Option.map] at ha
        simp only [Option.some.injEq] at ha; subst ha
        refine ⟨?_, fun x hx => gsupp_qAnsCap (.inl (.inl (.sigSign tightWidths.sig))) _ ρ (by decide) x hx⟩
        have hlen2 : (e.eval ρ).2.1.length ≤ sh.2.1.1.eval L := hB.2.1
        have h5a : 38 * (e.eval ρ).2.1.length ≤ 5 * (BLin.mk (9 * sh.1.c + 1 + (9 * sh.2.1.1.c + 1 + (9 * sh.2.1.2.1.c + 1)) + 13)
            (9 * sh.1.kq + (9 * sh.2.1.1.kq + 9 * sh.2.1.2.1.kq))).eval L := by
          simp only [BLin.eval] at hlen2 ⊢
          have e0 : (9 * sh.1.kq + (9 * sh.2.1.1.kq + 9 * sh.2.1.2.1.kq)) * L =
              9 * (sh.1.kq * L) + 9 * (sh.2.1.1.kq * L) + 9 * (sh.2.1.2.1.kq * L) := by ring
          rw [e0]; omega
        have hwW : exprWork (pqAuthEMF w).opX (widenSigDom m tightWidths.sig e) ρ ≤
            exprWork (pqAuthEMF w).opX e ρ + 5 * (BLin.mk (9 * sh.1.c + 1 + (9 * sh.2.1.1.c + 1 + (9 * sh.2.1.2.1.c + 1)) + 13)
              (9 * sh.1.kq + (9 * sh.2.1.1.kq + 9 * sh.2.1.2.1.kq))).eval L + 200 := by
          unfold widenSigDom; split_ifs with hm
          · subst hm; dsimp only; omega
          · dsimp only [exprWork]
            have h1 := exprWork_widenPBE_le hw64 m tightWidths.sig (.fst (.snd (.var .zero)))
              (.cons (e.eval ρ) ρ)
            simp only [exprWork, Expr.eval, Env.get] at h1; omega
        have hB' : BShpOK L _ (CShp.toBShp _ sh) ((widenSigDom m tightWidths.sig e).eval ρ) := by
          unfold widenSigDom; split_ifs with hm
          · subst hm; exact hB
          · exact ⟨hB.1, le_trans (widenPBE_eval_len_le m tightWidths.sig (.fst (.snd (.var .zero)))
              (.cons (e.eval ρ) ρ)) hB.2.1, hB.2.2⟩
        exact dynX_qSingle hw192 F M L e (.inl (.inl (.sigSign tightWidths.sig))) _ ρ _ 200 hwW
          (bcapQSigDdh_ok hw0 L (.inl (.inl (.sigSign tightWidths.sig))) _ _ _ rfl hB')
    | sigVerify m =>
        dsimp only [canonAuthSigDdhQuery, canonAuthPTagQuery]
        dsimp only [bcapQSigDdh, bcapS, BLin.add, CShp.toBShp, Option.map] at ha
        simp only [Option.some.injEq] at ha; subst ha
        refine ⟨?_, fun x hx => gsupp_qAnsCap (.inl (.inl (.sigVerify tightWidths.sig))) _ ρ (by decide) x hx⟩
        have hlen2 : (e.eval ρ).2.1.length ≤ sh.2.1.1.eval L := hB.2.1
        have h5a : 38 * (e.eval ρ).2.1.length ≤ 5 * (BLin.mk (9 * sh.1.c + 1 + (9 * sh.2.1.1.c + 1 + (9 * sh.2.1.2.1.c + 1)) + 13)
            (9 * sh.1.kq + (9 * sh.2.1.1.kq + 9 * sh.2.1.2.1.kq))).eval L := by
          simp only [BLin.eval] at hlen2 ⊢
          have e0 : (9 * sh.1.kq + (9 * sh.2.1.1.kq + 9 * sh.2.1.2.1.kq)) * L =
              9 * (sh.1.kq * L) + 9 * (sh.2.1.1.kq * L) + 9 * (sh.2.1.2.1.kq * L) := by ring
          rw [e0]; omega
        have hwW : exprWork (pqAuthEMF w).opX (widenSigDom m tightWidths.sig e) ρ ≤
            exprWork (pqAuthEMF w).opX e ρ + 5 * (BLin.mk (9 * sh.1.c + 1 + (9 * sh.2.1.1.c + 1 + (9 * sh.2.1.2.1.c + 1)) + 13)
              (9 * sh.1.kq + (9 * sh.2.1.1.kq + 9 * sh.2.1.2.1.kq))).eval L + 200 := by
          unfold widenSigDom; split_ifs with hm
          · subst hm; dsimp only; omega
          · dsimp only [exprWork]
            have h1 := exprWork_widenPBE_le hw64 m tightWidths.sig (.fst (.snd (.var .zero)))
              (.cons (e.eval ρ) ρ)
            simp only [exprWork, Expr.eval, Env.get] at h1; omega
        have hB' : BShpOK L _ (CShp.toBShp _ sh) ((widenSigDom m tightWidths.sig e).eval ρ) := by
          unfold widenSigDom; split_ifs with hm
          · subst hm; exact hB
          · exact ⟨hB.1, le_trans (widenPBE_eval_len_le m tightWidths.sig (.fst (.snd (.var .zero)))
              (.cons (e.eval ρ) ρ)) hB.2.1, hB.2.2⟩
        exact dynX_qSingle hw192 F M L e (.inl (.inl (.sigVerify tightWidths.sig))) _ ρ _ 200 hwW
          (bcapQSigDdh_ok hw0 L (.inl (.inl (.sigVerify tightWidths.sig))) _ _ _ rfl hB')
    | hkdfDerive96 m =>
        dsimp only [canonAuthSigDdhQuery, canonAuthPTagQuery]
        dsimp only [bcapQSigDdh, bcapS, CShp.toBShp, Option.map] at ha
        simp only [Option.some.injEq] at ha; subst ha
        refine ⟨?_, fun x hx => gsupp_qAnsCap (.inl (.inl (.hkdfDerive96 tightWidths.hkdf))) _ ρ (by decide) x hx⟩
        have hlen : (e.eval ρ).length ≤ sh.eval L := hB
        have h5a : 38 * (e.eval ρ).length ≤ 5 * (BLin.mk (9 * sh.c + 1 + 13) (9 * sh.kq)).eval L := by
          simp only [BLin.eval] at hlen ⊢
          have e0 : 9 * sh.kq * L = 9 * (sh.kq * L) := Nat.mul_assoc _ _ _; rw [e0]; omega
        have hwW : exprWork (pqAuthEMF w).opX (widenPBE m tightWidths.hkdf e) ρ ≤
            exprWork (pqAuthEMF w).opX e ρ + 5 * (BLin.mk (9 * sh.c + 1 + 13) (9 * sh.kq)).eval L + 200 :=
          (exprWork_widenPBE_le hw64 m tightWidths.hkdf e ρ).trans (by omega)
        have hB' : BShpOK L _ (CShp.toBShp _ sh) ((widenPBE m tightWidths.hkdf e).eval ρ) :=
          le_trans (widenPBE_eval_len_le m tightWidths.hkdf e ρ) hB
        exact dynX_qSingle hw192 F M L e (.inl (.inl (.hkdfDerive96 tightWidths.hkdf))) _ ρ _ 200 hwW
          (bcapQSigDdh_ok hw0 L (.inl (.inl (.hkdfDerive96 tightWidths.hkdf))) _ _ _ rfl hB')
  refine ⟨?_, fun y hy => ?_⟩
  · have ht := dynX_truncQ_le hw64 (auPTagCapG authAnsCap (.inl pt) / 9) _ ρ hinner.2
    have htl : truncLeaves (pqAuthSigAndDdhIface.cod (.inl (.inl pt))) =
        truncLeaves (AuthPTag.cod (.inl pt)) := rfl
    rw [htl] at ht
    have h1 := hinner.1
    simp only [FuelPoly.eval, FuelPoly.lin] at h1 ⊢; omega
  · obtain ⟨x, hx, rfl⟩ := gsupp_truncQ_mem _ ρ hy
    exact CShp.decl_ok _ _ (declLe_truncE_eval _ (.var .zero) (.cons x ρ))
      (BShpOK.mono (Nat.zero_le L) _ _ _ (bshp_truncE_le _ _ (.var .zero) (.cons x ρ) (hinner.2 x hx)))

private theorem codLay_flat_fmt (t : FirstMsgPTag) :
    layFlat (pqAuthSigDdhAnsBridge.codLay (.inl (.inr t))) = true := by
  cases t <;> rfl

private theorem auTruncQOut_ok_aeadEnc {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (F : AuthKindFuels) (M L : ℕ) {Γ : List (Ty pqAtomicSig)} (a0 m0 c0 : ℕ+)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom (.inl (.inr (.aeadEnc a0 m0 c0)))))
    (sh : CShp (pqAuthSigAndDdhIface.dom (.inl (.inr (.aeadEnc a0 m0 c0)))))
    (a : BLin) (ha : bcapQSigDdh (.inl (.inr (.aeadEnc a0 m0 c0))) (CShp.toBShp _ sh) = some a)
    (hfFlat : layFlat (pqAuthSigDdhAnsBridge.codLay (.inl (.inr (.aeadEnc a0 m0 c0)))) = true)
    (ρ : Env Γ) (hB : BShpOK L _ (CShp.toBShp _ sh) (e.eval ρ)) :
    dynX auSigDdhRawAns (auSigDdhRawSiteD w)
      (canonAuTruncQuery tightWidths (.inl (.inr (.aeadEnc a0 m0 c0))) e) ρ ≤
      exprWork (pqAuthEMF w).opX e ρ +
        (FuelPoly.lin (54 * a.c + 68 * auPTagCapG authAnsCap (.inr (.aeadEnc a0 m0 c0)) + 192 + 14306 + 200 +
          2 * (38 * (auPTagCapG authAnsCap (.inr (.aeadEnc a0 m0 c0)) / 9) + 66)) (54 * a.kq)).eval F M L ∧
    ∀ y ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
        (wireEval (canonAuTruncQuery tightWidths (.inl (.inr (.aeadEnc a0 m0 c0))) e) ρ),
      CShpOK L _ (CShp.ofBShp _ (capShp (auPTagCapG authAnsCap (.inr (.aeadEnc a0 m0 c0)) / 9) _)) y := by
  have hw0 : 0 < w := by omega
  dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery]
  have h5a : 38 * (e.eval ρ).2.1.length + 38 * (e.eval ρ).2.2.length ≤ 5 * a.eval L := by
    dsimp only [bcapQSigDdh, bcapS, BLin.add, CShp.toBShp, Option.map] at ha
    simp only [Option.some.injEq] at ha; subst ha
    have hlen1 : (e.eval ρ).2.1.length ≤ sh.2.1.1.eval L := hB.2.1
    have hlen2 : (e.eval ρ).2.2.length ≤ sh.2.1.2.1.eval L := hB.2.2
    simp only [BLin.eval, Nat.add_mul, Nat.mul_assoc] at hlen1 hlen2 ⊢; omega
  have hwW : exprWork (pqAuthEMF w).opX (widenAeadDom a0 m0 tightWidths.encA tightWidths.encM e) ρ ≤
      exprWork (pqAuthEMF w).opX e ρ + 5 * a.eval L + 200 := by
    unfold widenAeadDom; split_ifs with h12
    · obtain ⟨rfl, rfl⟩ := h12; dsimp only; omega
    · dsimp only [exprWork]
      have h1 := exprWork_widenPBE_le hw64 a0 tightWidths.encA (.fst (.snd (.var .zero)))
        (.cons (e.eval ρ) ρ)
      have h2 := exprWork_widenPBE_le hw64 m0 tightWidths.encM (.snd (.snd (.var .zero)))
        (.cons (e.eval ρ) ρ)
      simp only [exprWork, Expr.eval, Env.get] at h1 h2; omega
  have hB' : BShpOK L _ (CShp.toBShp _ sh)
      ((widenAeadDom a0 m0 tightWidths.encA tightWidths.encM e).eval ρ) := by
    unfold widenAeadDom; split_ifs with h12
    · obtain ⟨rfl, rfl⟩ := h12; exact hB
    · exact ⟨hB.1,
        le_trans (widenPBE_eval_len_le a0 tightWidths.encA (.fst (.snd (.var .zero)))
          (.cons (e.eval ρ) ρ)) hB.2.1,
        le_trans (widenPBE_eval_len_le m0 tightWidths.encM (.snd (.snd (.var .zero)))
          (.cons (e.eval ρ) ρ)) hB.2.2⟩
  have hE' := bcapQSigDdh_ok hw0 L
    (.inl (.inr (.aeadEnc tightWidths.encA tightWidths.encM tightWidths.encC))) _ a _ ha hB'
  split_ifs with hc
  · subst hc
    have hq0 := dynX_qSingle hw192 F M L e (.inl (.inr (.aeadEnc tightWidths.encA tightWidths.encM tightWidths.encC))) _ ρ a 200 hwW hE'
    refine ⟨le_trans hq0 (Nat.add_le_add_left (by simp only [FuelPoly.eval, FuelPoly.lin, auAuthSigDdhCapG, auPTagCapG]; omega) _),
      fun y hy => CShpOK.ofBShp _ _ _ (BShpOK.mono (Nat.zero_le L) _ _ _ (gsupp_qAnsCap (.inl (.inr (.aeadEnc tightWidths.encA tightWidths.encM tightWidths.encC))) _ ρ hfFlat y hy))⟩
  · have hq0 := dynX_qSingle hw192 F M L e (.inl (.inr (.aeadEnc tightWidths.encA tightWidths.encM tightWidths.encC))) _ ρ a 200 hwW hE'
    refine ⟨?_, fun y hy => ?_⟩
    · dsimp only [dynX]
      refine (Nat.add_le_add hq0 (csSup_le' (a := 2 * (38 * (auPTagCapG authAnsCap (.inr (.aeadEnc a0 m0 c0)) / 9) + 66)) ?_)).trans ?_
      · rintro _ ⟨x, hx, rfl⟩
        have hcx : x.length ≤ auPTagCapG authAnsCap (.inr (.aeadEnc a0 m0 c0)) / 9 := by
          simpa [BShpOK, baseOK, capShp, BLin.eval, auAuthSigDdhCapG, auPTagCapG] using gsupp_qAnsCap (.inl (.inr (.aeadEnc tightWidths.encA tightWidths.encM tightWidths.encC))) _ ρ (codLay_flat_fmt _) x hx
        have w1 := exprWork_widenPBE_le hw64 tightWidths.encC c0 (.var .zero) (.cons x ρ)
        simp only [exprWork, Expr.eval, Env.get, Nat.zero_add] at w1
        exact le_trans w1 (by omega : 38 * x.length + 66 ≤ 2 * (38 * (auPTagCapG authAnsCap (.inr (.aeadEnc a0 m0 c0)) / 9) + 66))
      · simp only [FuelPoly.eval, FuelPoly.lin, auAuthSigDdhCapG, auPTagCapG]; omega
    · obtain ⟨x, hx, hyx⟩ := Computational.Proofs.WordRAM.Compile.CompileSim.gsupp_bind_elim (oa := wireEval (.query _ _) ρ) hy
      have hcx := gsupp_qAnsCap (.inl (.inr (.aeadEnc tightWidths.encA tightWidths.encM tightWidths.encC))) _ ρ (codLay_flat_fmt _) x hx
      rw [gsupp_pure_subset _ _ hyx]
      refine CShpOK.ofBShp _ _ _ (BShpOK.mono (Nat.zero_le L) _ _ _ ?_)
      exact le_trans (widenPBE_eval_len_le tightWidths.encC c0 (.var .zero) (.cons x ρ)) hcx

private theorem auTruncQOut_ok_aeadDec {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (F : AuthKindFuels) (M L : ℕ) {Γ : List (Ty pqAtomicSig)} (a0 c0 m0 : ℕ+)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom (.inl (.inr (.aeadDec a0 c0 m0)))))
    (sh : CShp (pqAuthSigAndDdhIface.dom (.inl (.inr (.aeadDec a0 c0 m0)))))
    (a : BLin) (ha : bcapQSigDdh (.inl (.inr (.aeadDec a0 c0 m0))) (CShp.toBShp _ sh) = some a)
    (hfFlat : layFlat (pqAuthSigDdhAnsBridge.codLay (.inl (.inr (.aeadDec a0 c0 m0)))) = true)
    (ρ : Env Γ) (hB : BShpOK L _ (CShp.toBShp _ sh) (e.eval ρ)) :
    dynX auSigDdhRawAns (auSigDdhRawSiteD w)
      (canonAuTruncQuery tightWidths (.inl (.inr (.aeadDec a0 c0 m0))) e) ρ ≤
      exprWork (pqAuthEMF w).opX e ρ +
        (FuelPoly.lin (54 * a.c + 68 * auPTagCapG authAnsCap (.inr (.aeadDec a0 c0 m0)) + 192 + 14306 + 200 +
          2 * (38 * (auPTagCapG authAnsCap (.inr (.aeadDec a0 c0 m0)) / 9) + 66)) (54 * a.kq)).eval F M L ∧
    ∀ y ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
        (wireEval (canonAuTruncQuery tightWidths (.inl (.inr (.aeadDec a0 c0 m0))) e) ρ),
      CShpOK L _ (CShp.ofBShp _ (capShp (auPTagCapG authAnsCap (.inr (.aeadDec a0 c0 m0)) / 9) _)) y := by
  have hw0 : 0 < w := by omega
  dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery]
  have h5a : 38 * (e.eval ρ).2.1.length + 38 * (e.eval ρ).2.2.length ≤ 5 * a.eval L := by
    dsimp only [bcapQSigDdh, bcapS, BLin.add, CShp.toBShp, Option.map] at ha
    simp only [Option.some.injEq] at ha; subst ha
    have hlen1 : (e.eval ρ).2.1.length ≤ sh.2.1.1.eval L := hB.2.1
    have hlen2 : (e.eval ρ).2.2.length ≤ sh.2.1.2.1.eval L := hB.2.2
    simp only [BLin.eval, Nat.add_mul, Nat.mul_assoc] at hlen1 hlen2 ⊢; omega
  have hwW : exprWork (pqAuthEMF w).opX (widenAeadDom a0 c0 tightWidths.decA tightWidths.decC e) ρ ≤
      exprWork (pqAuthEMF w).opX e ρ + 5 * a.eval L + 200 := by
    unfold widenAeadDom; split_ifs with h12
    · obtain ⟨rfl, rfl⟩ := h12; dsimp only; omega
    · dsimp only [exprWork]
      have h1 := exprWork_widenPBE_le hw64 a0 tightWidths.decA (.fst (.snd (.var .zero)))
        (.cons (e.eval ρ) ρ)
      have h2 := exprWork_widenPBE_le hw64 c0 tightWidths.decC (.snd (.snd (.var .zero)))
        (.cons (e.eval ρ) ρ)
      simp only [exprWork, Expr.eval, Env.get] at h1 h2; omega
  have hB' : BShpOK L _ (CShp.toBShp _ sh)
      ((widenAeadDom a0 c0 tightWidths.decA tightWidths.decC e).eval ρ) := by
    unfold widenAeadDom; split_ifs with h12
    · obtain ⟨rfl, rfl⟩ := h12; exact hB
    · exact ⟨hB.1,
        le_trans (widenPBE_eval_len_le a0 tightWidths.decA (.fst (.snd (.var .zero)))
          (.cons (e.eval ρ) ρ)) hB.2.1,
        le_trans (widenPBE_eval_len_le c0 tightWidths.decC (.snd (.snd (.var .zero)))
          (.cons (e.eval ρ) ρ)) hB.2.2⟩
  have hE' := bcapQSigDdh_ok hw0 L
    (.inl (.inr (.aeadDec tightWidths.decA tightWidths.decC tightWidths.decM))) _ a _ ha hB'
  split_ifs with hm
  · subst hm
    have hq0 := dynX_qSingle hw192 F M L e (.inl (.inr (.aeadDec tightWidths.decA tightWidths.decC tightWidths.decM))) _ ρ a 200 hwW hE'
    refine ⟨le_trans hq0 (Nat.add_le_add_left (by simp only [FuelPoly.eval, FuelPoly.lin, auAuthSigDdhCapG, auPTagCapG]; omega) _),
      fun y hy => CShpOK.ofBShp _ _ _ (BShpOK.mono (Nat.zero_le L) _ _ _ (gsupp_qAnsCap (.inl (.inr (.aeadDec tightWidths.decA tightWidths.decC tightWidths.decM))) _ ρ hfFlat y hy))⟩
  · have hq0 := dynX_qSingle hw192 F M L e (.inl (.inr (.aeadDec tightWidths.decA tightWidths.decC tightWidths.decM))) _ ρ a 200 hwW hE'
    refine ⟨?_, fun y hy => ?_⟩
    · dsimp only [dynX]
      refine (Nat.add_le_add hq0 (csSup_le' (a := 2 * (38 * (auPTagCapG authAnsCap (.inr (.aeadDec a0 c0 m0)) / 9) + 66)) ?_)).trans ?_
      · rintro _ ⟨x, hx, rfl⟩
        have hcx := gsupp_qAnsCap (.inl (.inr (.aeadDec tightWidths.decA tightWidths.decC tightWidths.decM))) _ ρ (codLay_flat_fmt _) x hx
        dsimp only [exprWork, Expr.eval, Env.get]
        rcases x with _ | pt
        · exact Nat.zero_le _
        · simp only [Env.get, Option.elim, Nat.zero_add]
          have hpt : pt.length ≤ auPTagCapG authAnsCap (.inr (.aeadDec a0 c0 m0)) / 9 := by
            simpa [BShpOK, baseOK, capShp, BLin.eval, auAuthSigDdhCapG, auPTagCapG] using hcx pt rfl
          have w1 := exprWork_widenPBE_le hw64 tightWidths.decM m0 (.var .zero)
            (.cons pt (Env.cons (t := .opt (PB tightWidths.decM)) (some pt) ρ))
          simp only [exprWork, Expr.eval, Env.get, Nat.zero_add] at w1
          exact le_trans w1 (by omega : 38 * pt.length + 66 ≤ 2 * (38 * (auPTagCapG authAnsCap (.inr (.aeadDec a0 c0 m0)) / 9) + 66))
      · simp only [FuelPoly.eval, FuelPoly.lin, auAuthSigDdhCapG, auPTagCapG]; omega
    · obtain ⟨x, hx, hyx⟩ := Computational.Proofs.WordRAM.Compile.CompileSim.gsupp_bind_elim (oa := wireEval (.query _ _) ρ) hy
      have hcx := gsupp_qAnsCap (.inl (.inr (.aeadDec tightWidths.decA tightWidths.decC tightWidths.decM))) _ ρ (codLay_flat_fmt _) x hx
      rw [gsupp_pure_subset _ _ hyx]
      refine CShpOK.ofBShp _ _ _ (BShpOK.mono (Nat.zero_le L) _ _ _ ?_)
      intro z hz
      rcases x with _ | pt
      · simp [Expr.eval] at hz
      · simp only [Expr.eval, Env.get, Option.some.injEq] at hz; subst hz
        exact le_trans (widenPBE_eval_len_le tightWidths.decM m0 (.var .zero)
          (.cons pt (Env.cons (t := .opt (PB tightWidths.decM)) (some pt) ρ))) (hcx pt rfl)

private theorem auTruncQOut_ok_fmt {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (F : AuthKindFuels) (M L : ℕ) {Γ : List (Ty pqAtomicSig)} (fmt : FirstMsgPTag)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom (.inl (.inr fmt))))
    (sh : CShp (pqAuthSigAndDdhIface.dom (.inl (.inr fmt))))
    (r : FuelPoly × CShp (pqAuthSigAndDdhIface.cod (.inl (.inr fmt))))
    (hr : auTruncQOut (.inl (.inr fmt)) sh = some r) (ρ : Env Γ) (he : CShpOK L _ sh (e.eval ρ)) :
    dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncQuery tightWidths (.inl (.inr fmt)) e) ρ ≤
      exprWork (pqAuthEMF w).opX e ρ + r.1.eval F M L ∧
    ∀ y ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
        (wireEval (canonAuTruncQuery tightWidths (.inl (.inr fmt)) e) ρ),
      CShpOK L _ r.2 y := by
  have hw0 : 0 < w := by omega
  have hB : BShpOK L _ (CShp.toBShp _ sh) (e.eval ρ) := he.toBShp _ _
  simp only [auTruncQOut] at hr
  split at hr
  swap; · cases hr
  rename_i hfFlat
  simp only [Option.map_eq_some_iff] at hr
  obtain ⟨a, ha, rfl⟩ := hr
  have hE := bcapQSigDdh_ok hw0 L (.inl (.inr fmt)) _ a (e.eval ρ) ha hB
  cases fmt with
  | rootCreateChain =>
      dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery]
      have hq0 := dynX_qSingle hw192 F M L e (.inl (.inr .rootCreateChain)) e ρ a 200 (by omega) hE
      refine ⟨le_trans hq0 (Nat.add_le_add_left (by simp only [FuelPoly.eval, FuelPoly.lin, auAuthSigDdhCapG]; omega) _),
        fun y hy => CShpOK.ofBShp _ _ _ (BShpOK.mono (Nat.zero_le L) _ _ _ (gsupp_qAnsCap (.inl (.inr .rootCreateChain)) e ρ hfFlat y hy))⟩
  | chainKdfSeed =>
      dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery]
      have hq0 := dynX_qSingle hw192 F M L e (.inl (.inr .chainKdfSeed)) e ρ a 200 (by omega) hE
      refine ⟨le_trans hq0 (Nat.add_le_add_left (by simp only [FuelPoly.eval, FuelPoly.lin, auAuthSigDdhCapG]; omega) _),
        fun y hy => CShpOK.ofBShp _ _ _ (BShpOK.mono (Nat.zero_le L) _ _ _ (gsupp_qAnsCap (.inl (.inr .chainKdfSeed)) e ρ hfFlat y hy))⟩
  | chainKdfNext =>
      dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery]
      have hq0 := dynX_qSingle hw192 F M L e (.inl (.inr .chainKdfNext)) e ρ a 200 (by omega) hE
      refine ⟨le_trans hq0 (Nat.add_le_add_left (by simp only [FuelPoly.eval, FuelPoly.lin, auAuthSigDdhCapG]; omega) _),
        fun y hy => CShpOK.ofBShp _ _ _ (BShpOK.mono (Nat.zero_le L) _ _ _ (gsupp_qAnsCap (.inl (.inr .chainKdfNext)) e ρ hfFlat y hy))⟩
  | deriveMsgKeys s =>
      dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery]
      dsimp only [bcapQSigDdh, bcapS, BLin.add, CShp.toBShp, Option.map] at ha
      simp only [Option.some.injEq] at ha; subst ha
      have h5a : ∀ x2 : Bytes, x2.length ≤ sh.2.1.eval L →
          38 * x2.length ≤ 5 * (BLin.mk (9 * sh.1.c + 1 + (9 * sh.2.1.c + 1 + 1) + 13)
            (9 * sh.1.kq + 9 * sh.2.1.kq)).eval L := fun x2 hx2 => by
        simp only [BLin.eval] at hx2 ⊢
        have e0 : (9 * sh.1.kq + 9 * sh.2.1.kq) * L = 9 * (sh.1.kq * L) + 9 * (sh.2.1.kq * L) := by ring
        rw [e0]; omega
      have hwW : exprWork (pqAuthEMF w).opX (widenDmkDom s tightWidths.dmk e) ρ ≤
          exprWork (pqAuthEMF w).opX e ρ + 5 * (BLin.mk (9 * sh.1.c + 1 + (9 * sh.2.1.c + 1 + 1) + 13)
            (9 * sh.1.kq + 9 * sh.2.1.kq)).eval L + 200 := by
        unfold widenDmkDom; split_ifs with hs
        · subst hs; dsimp only; omega
        · simp only [exprWork, Expr.eval, Env.get]
          cases hv2 : (e.eval ρ).2 with
          | none => simp only [Option.elim]; omega
          | some x2 =>
              simp only [Option.elim]
              have h1 := exprWork_widenPBE_le hw64 s tightWidths.dmk (.var .zero)
                (.cons x2 (.cons (e.eval ρ) ρ))
              simp only [exprWork, Expr.eval, Env.get] at h1
              have h2 := h5a x2 (hB.2 x2 hv2); omega
      have hB' : BShpOK L _ (CShp.toBShp _ sh) ((widenDmkDom s tightWidths.dmk e).eval ρ) := by
        unfold widenDmkDom; split_ifs with hs
        · subst hs; exact hB
        · refine ⟨hB.1, fun v hv => ?_⟩
          simp only [Expr.eval, Env.get] at hv
          cases hv2 : (e.eval ρ).2 with
          | none => simp [hv2] at hv
          | some x2 =>
              simp only [hv2, Option.some.injEq] at hv; subst hv
              exact le_trans (widenPBE_eval_len_le s tightWidths.dmk (.var .zero)
                (.cons x2 (.cons (e.eval ρ) ρ))) (hB.2 x2 hv2)
      have hq0 := dynX_qSingle hw192 F M L e (.inl (.inr (.deriveMsgKeys tightWidths.dmk))) _ ρ _ 200 hwW
        (bcapQSigDdh_ok hw0 L (.inl (.inr (.deriveMsgKeys tightWidths.dmk))) _ _ _ rfl hB')
      refine ⟨le_trans hq0 (Nat.add_le_add_left (by simp only [FuelPoly.eval, FuelPoly.lin, auAuthSigDdhCapG, auPTagCapG]; omega) _),
        fun y hy => CShpOK.ofBShp _ _ _ (BShpOK.mono (Nat.zero_le L) _ _ _ (gsupp_qAnsCap (.inl (.inr (.deriveMsgKeys tightWidths.dmk))) _ ρ hfFlat y hy))⟩
  | spqrInitSend p c =>
      dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery]
      split_ifs with hpc
      · obtain ⟨rfl, rfl⟩ := hpc
        have hq0 := dynX_qSingle hw192 F M L e (.inl (.inr (.spqrInitSend tightWidths.spqrP tightWidths.spqrC))) e ρ a 200 (by omega) hE
        refine ⟨le_trans hq0 (Nat.add_le_add_left (by simp only [FuelPoly.eval, FuelPoly.lin, auAuthSigDdhCapG]; omega) _),
          fun y hy => CShpOK.ofBShp _ _ _ (BShpOK.mono (Nat.zero_le L) _ _ _ (gsupp_qAnsCap (.inl (.inr (.spqrInitSend tightWidths.spqrP tightWidths.spqrC))) e ρ hfFlat y hy))⟩
      · have hq0 := dynX_qSingle hw192 F M L e (.inl (.inr (.spqrInitSend tightWidths.spqrP tightWidths.spqrC))) e ρ a 200
          (by omega) hE
        refine ⟨?_, fun y hy => ?_⟩
        · dsimp only [dynX]
          refine (Nat.add_le_add hq0 (csSup_le' (a := 2 * (38 * (auPTagCapG authAnsCap (.inr (.spqrInitSend p c)) / 9) + 66)) ?_)).trans ?_
          · rintro _ ⟨x, hx, rfl⟩
            have hcx := gsupp_qAnsCap (.inl (.inr (.spqrInitSend tightWidths.spqrP tightWidths.spqrC))) _ ρ (codLay_flat_fmt _) x hx
            dsimp only [exprWork, Expr.eval, Env.get]
            rcases x with _ | ⟨x1, x2, x3⟩
            · exact Nat.zero_le _
            · simp only [Env.get, Option.elim, Nat.zero_add]
              have h13 := hcx (x1, x2, x3) rfl
              have h1l : x1.length ≤ auPTagCapG authAnsCap (.inr (.spqrInitSend p c)) / 9 := by
                simpa [BShpOK, baseOK, capShp, BLin.eval, auAuthSigDdhCapG, auPTagCapG] using h13.1
              have h3l : x3.length ≤ auPTagCapG authAnsCap (.inr (.spqrInitSend p c)) / 9 := by
                simpa [BShpOK, baseOK, capShp, BLin.eval, auAuthSigDdhCapG, auPTagCapG] using h13.2.2
              let ρS := Env.cons (t := .prod (PB tightWidths.spqrP) (.prod (.opt (PB 32)) (PB tightWidths.spqrC))) (x1, x2, x3)
                (Env.cons (t := .opt (.prod (PB tightWidths.spqrP) (.prod (.opt (PB 32)) (PB tightWidths.spqrC)))) (some (x1, x2, x3)) ρ)
              have w1 := exprWork_widenPBE_le hw64 tightWidths.spqrP p (.fst (.var .zero)) ρS
              have w2 := exprWork_widenPBE_le hw64 tightWidths.spqrC c (.snd (.snd (.var .zero))) ρS
              simp only [ρS, exprWork, Expr.eval, Env.get, Nat.zero_add] at w1 w2
              exact le_trans (Nat.add_le_add w1 w2)
                (by omega : 38 * x1.length + 66 + (38 * x3.length + 66) ≤
                  2 * (38 * (auPTagCapG authAnsCap (.inr (.spqrInitSend p c)) / 9) + 66))
          · simp only [FuelPoly.eval, FuelPoly.lin, auAuthSigDdhCapG, auPTagCapG]; omega
        · obtain ⟨x, hx, hyx⟩ := Computational.Proofs.WordRAM.Compile.CompileSim.gsupp_bind_elim (oa := wireEval (.query _ _) ρ) hy
          have hcx := gsupp_qAnsCap (.inl (.inr (.spqrInitSend tightWidths.spqrP tightWidths.spqrC))) _ ρ (codLay_flat_fmt _) x hx
          rw [gsupp_pure_subset _ _ hyx]
          refine CShpOK.ofBShp _ _ _ (BShpOK.mono (Nat.zero_le L) _ _ _ ?_)
          intro z hz
          rcases x with _ | ⟨x1, x2, x3⟩
          · simp [Expr.eval] at hz
          · simp only [Expr.eval, Env.get, Option.some.injEq] at hz; subst hz
            have h13 := hcx (x1, x2, x3) rfl
            let ρS := Env.cons (t := .prod (PB tightWidths.spqrP) (.prod (.opt (PB 32)) (PB tightWidths.spqrC))) (x1, x2, x3)
              (Env.cons (t := .opt (.prod (PB tightWidths.spqrP) (.prod (.opt (PB 32)) (PB tightWidths.spqrC)))) (some (x1, x2, x3)) ρ)
            exact ⟨le_trans (widenPBE_eval_len_le tightWidths.spqrP p (.fst (.var .zero)) ρS) h13.1,
              h13.2.1,
              le_trans (widenPBE_eval_len_le tightWidths.spqrC c (.snd (.snd (.var .zero))) ρS) h13.2.2⟩
  | spqrInitRecv p c =>
      dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery]
      have haEq : a = ⟨9 * sh.1.c + 1 + (9 * sh.2.1.c + 1) + 13, 9 * sh.1.kq + 9 * sh.2.1.kq⟩ := by
        dsimp only [bcapQSigDdh, bcapS, BLin.add, CShp.toBShp, Option.map] at ha; simp only [Option.some.injEq] at ha; exact ha.symm
      have hlen2 : (e.eval ρ).2.length ≤ sh.2.1.eval L := hB.2
      have h5a : 38 * (e.eval ρ).2.length ≤ 5 * a.eval L := by
        rw [haEq]; simp only [BLin.eval] at hlen2 ⊢
        have e0 : (9 * sh.1.kq + 9 * sh.2.1.kq) * L = 9 * (sh.1.kq * L) + 9 * (sh.2.1.kq * L) := by ring
        rw [e0]; omega
      have hwW : exprWork (pqAuthEMF w).opX (widenSpqrRecvDom c tightWidths.spqrRecvC e) ρ ≤
          exprWork (pqAuthEMF w).opX e ρ + 5 * a.eval L + 200 := by
        unfold widenSpqrRecvDom; split_ifs with hc
        · subst hc; dsimp only; omega
        · dsimp only [exprWork]
          have h1 := exprWork_widenPBE_le hw64 c tightWidths.spqrRecvC (.snd (.var .zero))
            (.cons (e.eval ρ) ρ)
          simp only [exprWork, Expr.eval, Env.get] at h1; omega
      have hB' : BShpOK L _ (CShp.toBShp _ sh) ((widenSpqrRecvDom c tightWidths.spqrRecvC e).eval ρ) := by
        unfold widenSpqrRecvDom; split_ifs with hc
        · subst hc; exact hB
        · exact ⟨hB.1, le_trans (widenPBE_eval_len_le c tightWidths.spqrRecvC (.snd (.var .zero))
            (.cons (e.eval ρ) ρ)) hB.2⟩
      have hE' := bcapQSigDdh_ok hw0 L (.inl (.inr (.spqrInitRecv tightWidths.spqrP tightWidths.spqrRecvC)))
        _ a _ ha hB'
      split_ifs with hp
      · subst hp
        have hq0 := dynX_qSingle hw192 F M L e (.inl (.inr (.spqrInitRecv tightWidths.spqrP tightWidths.spqrRecvC))) _ ρ a 200 hwW hE'
        refine ⟨le_trans hq0 (Nat.add_le_add_left (by simp only [FuelPoly.eval, FuelPoly.lin, auAuthSigDdhCapG, auPTagCapG]; omega) _),
          fun y hy => CShpOK.ofBShp _ _ _ (BShpOK.mono (Nat.zero_le L) _ _ _ (gsupp_qAnsCap (.inl (.inr (.spqrInitRecv tightWidths.spqrP tightWidths.spqrRecvC))) _ ρ hfFlat y hy))⟩
      · have hq0 := dynX_qSingle hw192 F M L e (.inl (.inr (.spqrInitRecv tightWidths.spqrP tightWidths.spqrRecvC))) _ ρ a 200 hwW hE'
        refine ⟨?_, fun y hy => ?_⟩
        · dsimp only [dynX]
          refine (Nat.add_le_add hq0 (csSup_le' (a := 2 * (38 * (auPTagCapG authAnsCap (.inr (.spqrInitRecv p c)) / 9) + 66)) ?_)).trans ?_
          · rintro _ ⟨x, hx, rfl⟩
            have hcx := gsupp_qAnsCap (.inl (.inr (.spqrInitRecv tightWidths.spqrP tightWidths.spqrRecvC))) _ ρ (codLay_flat_fmt _) x hx
            dsimp only [exprWork, Expr.eval, Env.get]
            rcases x with _ | ⟨x1, x2⟩
            · exact Nat.zero_le _
            · simp only [Env.get, Option.elim, Nat.zero_add, Nat.add_zero]
              have h1l : x1.length ≤ auPTagCapG authAnsCap (.inr (.spqrInitRecv p c)) / 9 := by
                simpa [BShpOK, baseOK, capShp, BLin.eval, auAuthSigDdhCapG, auPTagCapG] using (hcx (x1, x2) rfl).1
              let ρR := Env.cons (t := .prod (PB tightWidths.spqrP) (.opt (PB 32))) (x1, x2)
                (Env.cons (t := .opt (.prod (PB tightWidths.spqrP) (.opt (PB 32)))) (some (x1, x2)) ρ)
              have w1 := exprWork_widenPBE_le hw64 tightWidths.spqrP p (.fst (.var .zero)) ρR
              simp only [ρR, exprWork, Expr.eval, Env.get, Nat.zero_add] at w1
              exact le_trans w1
                (by omega : 38 * x1.length + 66 ≤
                  2 * (38 * (auPTagCapG authAnsCap (.inr (.spqrInitRecv p c)) / 9) + 66))
          · simp only [FuelPoly.eval, FuelPoly.lin, auAuthSigDdhCapG, auPTagCapG]; omega
        · obtain ⟨x, hx, hyx⟩ := Computational.Proofs.WordRAM.Compile.CompileSim.gsupp_bind_elim (oa := wireEval (.query _ _) ρ) hy
          have hcx := gsupp_qAnsCap (.inl (.inr (.spqrInitRecv tightWidths.spqrP tightWidths.spqrRecvC))) _ ρ (codLay_flat_fmt _) x hx
          rw [gsupp_pure_subset _ _ hyx]
          refine CShpOK.ofBShp _ _ _ (BShpOK.mono (Nat.zero_le L) _ _ _ ?_)
          intro z hz
          rcases x with _ | ⟨x1, x2⟩
          · simp [Expr.eval] at hz
          · simp only [Expr.eval, Env.get, Option.some.injEq] at hz; subst hz
            have h12 := hcx (x1, x2) rfl
            let ρR := Env.cons (t := .prod (PB tightWidths.spqrP) (.opt (PB 32))) (x1, x2)
              (Env.cons (t := .opt (.prod (PB tightWidths.spqrP) (.opt (PB 32)))) (some (x1, x2)) ρ)
            exact ⟨le_trans (widenPBE_eval_len_le tightWidths.spqrP p (.fst (.var .zero)) ρR) h12.1, h12.2⟩
  | aeadEnc a0 m0 c0 =>
      exact auTruncQOut_ok_aeadEnc hw64 hw192 F M L a0 m0 c0 e sh a ha hfFlat ρ hB
  | aeadDec a0 c0 m0 =>
      exact auTruncQOut_ok_aeadDec hw64 hw192 F M L a0 c0 m0 e sh a ha hfFlat ρ hB

private theorem auTruncQOut_ok_chal {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (F : AuthKindFuels) (M L : ℕ) {Γ : List (Ty pqAtomicSig)} (c : ℕ+ ⊕ Unit)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom (.inr c)))
    (sh : CShp (pqAuthSigAndDdhIface.dom (.inr c)))
    (r : FuelPoly × CShp (pqAuthSigAndDdhIface.cod (.inr c)))
    (hr : auTruncQOut (.inr c) sh = some r) (ρ : Env Γ) (he : CShpOK L _ sh (e.eval ρ)) :
    dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncQuery tightWidths (.inr c) e) ρ ≤
      exprWork (pqAuthEMF w).opX e ρ + r.1.eval F M L ∧
    ∀ y ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
        (wireEval (canonAuTruncQuery tightWidths (.inr c) e) ρ),
      CShpOK L _ r.2 y := by
  have hw0 : 0 < w := by omega
  have hB : BShpOK L _ (CShp.toBShp _ sh) (e.eval ρ) := he.toBShp _ _
  cases c with
  | inl m =>
    simp only [auTruncQOut, Option.map_eq_some_iff] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery]
    have haEq : a = ⟨9 * sh.c + 70, 9 * sh.kq⟩ := by
      dsimp only [bcapQSigDdh, CShp.toBShp] at ha; simp only [Option.some.injEq] at ha; exact ha.symm
    have hlen : (e.eval ρ).length ≤ sh.eval L := hB
    have h5a : 38 * (e.eval ρ).length ≤ 5 * a.eval L := by
      rw [haEq]; simp only [BLin.eval] at hlen ⊢
      have e0 : 9 * sh.kq * L = 9 * (sh.kq * L) := Nat.mul_assoc _ _ _; rw [e0]; omega
    have hwW : exprWork (pqAuthEMF w).opX (widenPBE m tightWidths.sig e) ρ ≤
        exprWork (pqAuthEMF w).opX e ρ + 5 * a.eval L + 200 := by
      have h1 : exprWork (pqAuthEMF w).opX (widenPBE m tightWidths.sig e) ρ ≤
          exprWork (pqAuthEMF w).opX e ρ + 38 * (e.eval ρ).length + 66 :=
        exprWork_widenPBE_le hw64 m tightWidths.sig e ρ
      exact le_trans h1 (Nat.add_le_add (Nat.add_le_add_left h5a _) (by decide))
    have hB' : BShpOK L _ (CShp.toBShp _ sh) ((widenPBE m tightWidths.sig e).eval ρ) :=
      le_trans (widenPBE_eval_len_le m tightWidths.sig e ρ) hB
    have hE' := bcapQSigDdh_ok hw0 L (.inr (.inl tightWidths.sig)) _ a _ ha hB'
    have hq0 := dynX_qSingle hw192 F M L e (.inr (.inl tightWidths.sig)) (widenPBE m tightWidths.sig e) ρ a 200 hwW hE'
    have hinnerCap : ∀ x ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
        (wireEval (.query (I := pqAuthSigAndDdhIface) (.inr (.inl tightWidths.sig)) (widenPBE m tightWidths.sig e)) ρ),
        BShpOK 0 (PB 64) (capShp (2 ^ 17 / 9) (PB 64)) x :=
      fun x hx => gsupp_qAnsCap (.inr (.inl tightWidths.sig)) _ ρ (by decide) x hx
    refine ⟨?_, fun y hy => ?_⟩
    · have ht := dynX_truncQ_le hw64 (2 ^ 17 / 9) _ ρ hinnerCap
      have htl : truncLeaves (pqAuthSigAndDdhIface.cod (.inr (.inl tightWidths.sig))) = 1 := rfl
      rw [htl] at ht
      refine le_trans ht ?_
      simp only [Nat.one_mul, FuelPoly.eval, FuelPoly.lin, auAuthSigDdhCapG] at hq0 ⊢
      omega
    · obtain ⟨x, hx, rfl⟩ := gsupp_truncQ_mem _ ρ hy
      exact CShp.decl_ok (PB 64) _ (declLe_truncE_eval (PB 64) (.var .zero) (.cons x ρ))
        (BShpOK.mono (Nat.zero_le L) _ _ _ (le_trans (List.length_take_le' 64 x) (hinnerCap x hx)))
  | inr u =>
    cases u
    simp only [auTruncQOut, Option.some.injEq] at hr; subst hr
    refine ⟨?_, fun _ _ => trivial⟩
    dsimp only [canonAuTruncQuery]
    rw [dynX_bind_ret, dynX_bind_ret]
    have hlit := authOpX_pbytesLit32_nil_le hw64
    have hok : exprWork (pqAuthEMF w).opX
        (.and (.eqN (.op (O := pqAtomicOps) (.pbytesLen 32) (.fst .v0)) (.nat 32))
          (.eqN (.op (O := pqAtomicOps) (.pbytesLen 32) (.fst (.snd .v0))) (.nat 32)))
        (.cons (e.eval ρ) ρ) = 26 := by
      simp [exprWork, Expr.v0, authOpX_pbytesLen hw64]
    erw [hok]
    set b0 : Bool := decide ((e.eval ρ).1.length = 32) && decide ((e.eval ρ).2.1.length = 32)
    have hb0 : (Expr.and (.eqN (.op (O := pqAtomicOps) (.pbytesLen 32) (.fst .v0)) (.nat 32))
        (.eqN (.op (O := pqAtomicOps) (.pbytesLen 32) (.fst (.snd .v0))) (.nat 32))).eval
        (.cons (e.eval ρ) ρ) = b0 := rfl
    erw [hb0]
    dsimp only [dynX, auSigDdhRawSiteD, FuelPoly.eval, FuelPoly.lin]
    have h0 : ∀ S : Set Bool, sSup ((fun x : Bool => exprWork (pqAuthEMF w).opX (.and .v1 .v0)
        (.cons x (.cons b0 (.cons (e.eval ρ) ρ)))) '' S) = 0 :=
      fun _ => Nat.le_zero.mp (csSup_le' (by rintro _ ⟨_, _, rfl⟩; simp [exprWork, Expr.v0, Expr.v1]))
    erw [h0]
    have hargW : exprWork (pqAuthEMF w).opX
        (.ite .v0 .v1 (.pair (.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit)
          (.pair (.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit) (.snd (.snd .v1)))))
        (.cons b0 (.cons (e.eval ρ) ρ)) ≤ 90 := by
      dsimp only [exprWork, Expr.eval, Expr.v0, Expr.v1, Env.get]
      omega
    have hqb : auSigDdhRawBitsQ w (.inr (.inr ()))
        ((Expr.ite (O := pqAtomicOps) .v0 .v1 (.pair (.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit)
          (.pair (.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit) (.snd (.snd .v1))))).eval
          (.cons b0 (.cons (e.eval ρ) ρ))) ≤
        441 * (e.eval ρ).2.2.length + 43600 := by
      have hget : (Expr.ite (O := pqAtomicOps) .v0 .v1 (.pair (.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit)
          (.pair (.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit) (.snd (.snd .v1))))).eval
          (.cons b0 (.cons (e.eval ρ) ρ)) =
          if b0 then e.eval ρ else ([], [], (e.eval ρ).2.2) := rfl
      rw [hget]
      unfold auSigDdhRawBitsQ
      have hcap : auAuthSigDdhCapG authAnsCap (.inr (.inr ())) = 8 := rfl
      rw [hcap]
      by_cases hok0 : b0 = true
      · simp only [hok0, ↓reduceIte]
        rcases hv : e.eval ρ with ⟨u0, v0, z0⟩
        have h12 : u0.length = 32 ∧ v0.length = 32 := by
          simp only [b0, hv, Bool.and_eq_true, decide_eq_true_eq] at hok0; exact hok0
        have hb := bcapQSigDdh_ok hw0 0 (.inr (.inr ())) (⟨32, 0⟩, (⟨32, 0⟩, ⟨z0.length, 0⟩))
          ⟨9 * (32 + 32 + z0.length) + 5, 0⟩ (u0, v0, z0) rfl
          ⟨by show u0.length ≤ 32 + 0 * 0; omega,
           by show v0.length ≤ 32 + 0 * 0; omega,
           by show z0.length ≤ z0.length + 0 * 0; omega⟩
        simp only [BLin.eval] at hb; dsimp only at ⊢; omega
      · simp only [hok0, Bool.false_eq_true, ↓reduceIte]
        have hb := bcapQSigDdh_ok hw0 0 (.inr (.inr ())) (⟨0, 0⟩, (⟨0, 0⟩, ⟨(e.eval ρ).2.2.length, 0⟩))
          ⟨9 * (0 + 0 + (e.eval ρ).2.2.length) + 5, 0⟩ ([], [], (e.eval ρ).2.2) rfl
          ⟨by show ([] : Bytes).length ≤ 0 + 0 * 0; simp,
           by show ([] : Bytes).length ≤ 0 + 0 * 0; simp,
           by show (e.eval ρ).2.2.length ≤ (e.eval ρ).2.2.length + 0 * 0; omega⟩
        simp only [BLin.eval] at hb; omega
    have hz : (e.eval ρ).2.2.length ≤ sh.2.1.2.1.c + sh.2.1.2.1.kq * L := he.2.1.2.1
    have e1 : 441 * sh.2.1.2.1.kq * L = 441 * (sh.2.1.2.1.kq * L) := Nat.mul_assoc _ _ _
    have hsum : exprWork (pqAuthEMF w).opX e ρ + (26 + (exprWork (pqAuthEMF w).opX
        (.ite .v0 .v1 (.pair (.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit)
          (.pair (.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit) (.snd (.snd .v1)))))
        (.cons b0 (.cons (e.eval ρ) ρ)) +
        auSigDdhRawBitsQ w (.inr (.inr ()))
          ((Expr.ite (O := pqAtomicOps) .v0 .v1 (.pair (.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit)
            (.pair (.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit) (.snd (.snd .v1))))).eval
            (.cons b0 (.cons (e.eval ρ) ρ))) + 0)) ≤
        exprWork (pqAuthEMF w).opX e ρ + (441 * sh.2.1.2.1.c + 45000 + 441 * sh.2.1.2.1.kq * L) := by
      rw [e1]; omega
    exact le_trans hsum (by omega)

/-- Core soundness of `auTruncQOut` on `canonAuTruncQuery tightWidths g e` (`64 ≤ w ≤ 192`). -/
theorem auTruncQOut_ok {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (F : AuthKindFuels) (M L : ℕ)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (sh : CShp (pqAuthSigAndDdhIface.dom g)) (r : FuelPoly × CShp (pqAuthSigAndDdhIface.cod g))
    (hr : auTruncQOut g sh = some r) (ρ : Env Γ) (he : CShpOK L _ sh (e.eval ρ)) :
    dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncQuery tightWidths g e) ρ ≤
      exprWork (pqAuthEMF w).opX e ρ + r.1.eval F M L ∧
    ∀ y ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
        (wireEval (canonAuTruncQuery tightWidths g e) ρ),
      CShpOK L _ r.2 y := by
  rcases g with (pt | fmt) | c
  · by_cases hIso : pt = .isCanonical
    · subst hIso; simp only [auTruncQOut, Option.some.injEq] at hr; subst hr
      exact ⟨auTruncQOut_ok_isCanonical hw64 hw192 F M L e ρ, fun _ _ => trivial⟩
    · exact auTruncQOut_ok_ptag hw64 hw192 F M L pt hIso e sh r hr ρ he
  · exact auTruncQOut_ok_fmt hw64 hw192 F M L fmt e sh r hr ρ he
  · exact auTruncQOut_ok_chal hw64 hw192 F M L c e sh r hr ρ he

/-! ## §5. Computation evaluator `evalCompDXC` (with `PosCanon32` fusion) & soundness -/

/-- Sampler hook on `pqAuthSigAndDdhIface`: charge `6`; index draws `≤ N`. -/
@[expose] def auSigDdhSOut : (s : pqAuthSigAndDdhIface.smp.Samp) →
    CShp (pqAuthSigAndDdhIface.smp.sDom s) → Option (FuelPoly × CShp (pqAuthSigAndDdhIface.smp.sTy s))
  | .bool, _ => some (FuelPoly.const 6, ())
  | .index N, _ => some (FuelPoly.const 6, some ⟨N, 0⟩)
  | .base _, _ => some (FuelPoly.const 6, (⟨0, 0⟩ : BLin))

@[expose] def asVar {Γ : List (Ty pqAtomicSig)} : {t : Ty pqAtomicSig} → Expr pqAtomicOps Γ t → Option (Var Γ t)
  | _, .var v => some v
  | _, _ => none

private theorem asVar_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
    {v : Var Γ t} (h : asVar e = some v) : e = .var v := by
  cases e <;> simp only [asVar] at h <;> first | (cases h; rfl) | cases h

@[expose] def asSnd {Γ : List (Ty pqAtomicSig)} : {t : Ty pqAtomicSig} → Expr pqAtomicOps Γ t →
    Option (Σ u, Expr pqAtomicOps Γ (.prod u t))
  | _, .snd e => some ⟨_, e⟩
  | _, _ => none

private theorem asSnd_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
    {u : Ty pqAtomicSig} {e' : Expr pqAtomicOps Γ (.prod u t)} (h : asSnd e = some ⟨u, e'⟩) :
    e = .snd e' := by
  cases e <;> simp only [asSnd] at h <;> first | (cases h; rfl) | cases h

@[expose] def asRet {Γ : List (Ty pqAtomicSig)} : {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqAuthSigAndDdhIface Γ t → Option (Expr pqAtomicOps Γ t)
  | _, .ret e => some e
  | _, _ => none

private theorem asRet_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) {e : Expr pqAtomicOps Γ t}
    (h : asRet c = some e) : c = .ret e := by
  cases c <;> simp only [asRet] at h <;> first | (cases h; rfl) | cases h

@[expose] def asInl {Γ : List (Ty pqAtomicSig)} : {t : Ty pqAtomicSig} → Expr pqAtomicOps Γ t →
    Option (Σ a b, PLift (t = .sum a b) × Expr pqAtomicOps Γ a)
  | _, .inl e => some ⟨_, _, ⟨rfl⟩, e⟩
  | _, _ => none

private theorem asInl_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
    {a b : Ty pqAtomicSig} {ht : t = .sum a b} {e' : Expr pqAtomicOps Γ a}
    (h : asInl e = some ⟨a, b, ⟨ht⟩, e'⟩) : ht ▸ e = .inl e' := by
  cases e <;> simp only [asInl] at h <;> first | (cases h; rfl) | cases h

@[expose] def asPair {Γ : List (Ty pqAtomicSig)} : {t : Ty pqAtomicSig} → Expr pqAtomicOps Γ t →
    Option (Σ a b, PLift (t = .prod a b) × Expr pqAtomicOps Γ a × Expr pqAtomicOps Γ b)
  | _, .pair e1 e2 => some ⟨_, _, ⟨rfl⟩, e1, e2⟩
  | _, _ => none

private theorem asPair_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
    {a b : Ty pqAtomicSig} {ht : t = .prod a b} {e1 : Expr pqAtomicOps Γ a} {e2 : Expr pqAtomicOps Γ b}
    (h : asPair e = some ⟨a, b, ⟨ht⟩, e1, e2⟩) : ht ▸ e = .pair e1 e2 := by
  cases e <;> simp only [asPair] at h <;> first | (cases h; rfl) | cases h

@[expose] def asSndVar {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) :
    Option (Σ u, Var Γ (.prod u t)) :=
  (asSnd e).bind fun ⟨u, e'⟩ => (asVar e').map fun v => ⟨u, v⟩

private theorem asSndVar_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
    {u : Ty pqAtomicSig} {v : Var Γ (.prod u t)} (h : asSndVar e = some ⟨u, v⟩) : e = .snd (.var v) := by
  simp only [asSndVar, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨u0, e'⟩, hs, v0, hv, heq⟩ := h
  cases heq
  rw [asSnd_eq e hs, asVar_eq e' hv]

@[expose] def asRetInlPairSuccZero {Γ : List (Ty pqAtomicSig)} {a t : Ty pqAtomicSig}
    (k : Comp pqAtomicOps pqAuthSigAndDdhIface (a :: Γ) t) :
    Option (Σ t1 u, PLift (t = .sum (.prod t1 a) u) × Var Γ t1) :=
  (asRet k).bind fun e =>
  (asInl e).bind fun ⟨ab, u, ⟨ht1⟩, e1⟩ =>
  (asPair e1).bind fun ⟨t1, a', ⟨ht2⟩, eL, eR⟩ =>
  (asVar eL).bind fun vL =>
  (asVar eR).bind fun vR =>
    match vL with
    | .succ v' =>
        match vR with
        | .zero =>
            by
              subst ht1; subst ht2
              exact some ⟨t1, u, ⟨rfl⟩, v'⟩
        | .succ _ => none
    | .zero => none

private theorem asRetInlPairSuccZero_eq {Γ : List (Ty pqAtomicSig)} {a t : Ty pqAtomicSig}
    (k : Comp pqAtomicOps pqAuthSigAndDdhIface (a :: Γ) t)
    {t1 u : Ty pqAtomicSig} {ht : t = .sum (.prod t1 a) u} {v' : Var Γ t1}
    (h : asRetInlPairSuccZero k = some ⟨t1, u, ⟨ht⟩, v'⟩) :
    ht ▸ k = .ret (.inl (.pair (.var (.succ v')) (.var .zero))) := by
  unfold asRetInlPairSuccZero at h
  cases h1 : asRet k with
  | none => rw [h1] at h; cases h
  | some e =>
      rw [h1] at h; dsimp only [Option.bind] at h
      have hk := asRet_eq k h1; subst hk
      cases h2 : asInl e with
      | none => rw [h2] at h; cases h
      | some p2 =>
          rcases p2 with ⟨ab, u0, ⟨ht1⟩, e1⟩
          rw [h2] at h; dsimp only [Option.bind] at h
          have he := asInl_eq e h2; subst ht1; dsimp only at he; subst he
          cases h3 : asPair e1 with
          | none => rw [h3] at h; cases h
          | some p3 =>
              rcases p3 with ⟨t1', a', ⟨ht2⟩, eL, eR⟩
              rw [h3] at h; dsimp only [Option.bind] at h
              have he1 := asPair_eq e1 h3; subst ht2; dsimp only at he1; subst he1
              cases h4 : asVar eL with
              | none => rw [h4] at h; cases h
              | some vL =>
                  rw [h4] at h; dsimp only [Option.bind] at h
                  have heL := asVar_eq eL h4; subst heL
                  cases h5 : asVar eR with
                  | none => rw [h5] at h; cases h
                  | some vR =>
                      rw [h5] at h; dsimp only [Option.bind] at h
                      have heR := asVar_eq eR h5; subst heR
                      cases vL with
                      | zero => cases h
                      | succ v0 =>
                          cases vR with
                          | succ _ => cases h
                          | zero => cases h; rfl

/-- Fused `mkSecretPosC` pattern (`bind (query isCanonical (var v)) (ret (inl (pair (var (succ v)) (var zero))))`). -/
@[expose] def matchIsCanonBind {Γ : List (Ty pqAtomicSig)} {a t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ a)
    (k : Comp pqAtomicOps pqAuthSigAndDdhIface (a :: Γ) t)
    (cs : List LoopCapTag) (sh : EnvCShp Γ) : Option (DXCRes t) :=
  match c, k with
  | .query g e, k =>
      match g, e, k with
      | .inl (.inl .isCanonical), e, k =>
          match asVar e, asRetInlPairSuccZero k with
          | some v, some ⟨t1, u, ⟨ht⟩, v'⟩ =>
              match t1, ht, v' with
              | .base (.pbytes m), ht, v' =>
                  if hm : m = 32 then by
                    subst hm; subst ht
                    exact if varEq v v' then
                      some (FuelPoly.const 45000, ((sh.get v, (), true), CShp.bot ⟨0, 0⟩ u), cs)
                    else none
                  else none
              | _, _, _ => none
          | _, _ => none
      | _, _, _ => none
  | _, _ => none

/-- Refine `sh` along the true branch of `.ite (.snd (.var v))` when `v : PB 32 × Bool` has `canon32 = true`. -/
@[expose] def refineSndVar {Γ : List (Ty pqAtomicSig)}
    (b : Expr pqAtomicOps Γ .bool) (sh : EnvCShp Γ) : EnvCShp Γ :=
  match asSndVar b with
  | some ⟨.base (.pbytes m), v⟩ =>
      if hm : m = 32 then by
        subst hm
        exact if (sh.get v).2.2 then EnvCShp.setFst32 v sh else sh
      else sh
  | _ => sh

private theorem refineSndVar_sound {L : ℕ} {Γ : List (Ty pqAtomicSig)}
    (b : Expr pqAtomicOps Γ .bool) (sh : EnvCShp Γ) (ρ : Env Γ)
    (hρ : EnvCShpOK L sh ρ) (hb : b.eval ρ = true) :
    EnvCShpOK L (refineSndVar b sh) ρ := by
  dsimp only [refineSndVar]
  cases hs : asSndVar b with
  | none => exact hρ
  | some p =>
      rcases p with ⟨t1, v⟩
      have hbeq := asSndVar_eq b hs
      subst hbeq
      cases t1 with
      | base s =>
          cases s with
          | pbytes m =>
              dsimp only
              split_ifs with hm
              · subst hm
                dsimp only
                split_ifs with hcn
                · exact EnvCShpOK.setFst32 v sh ρ hρ hcn hb
                · exact hρ
              · exact hρ
          | _ => exact hρ
      | _ => exact hρ

/-- Abstract computation evaluator for `canonAuTruncC tightWidths c`, with fused `mkSecretPosC`
(`isCanonical`) creation and `ddhEqC` (`.ite (.snd (.var v))`) refinement. -/
@[expose] def evalCompDXC : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    List LoopCapTag → EnvCShp Γ → Comp pqAtomicOps pqAuthSigAndDdhIface Γ t → Option (DXCRes t)
  | _, _, cs, sh, .ret e => evalExprDXC cs sh e
  | _, _, cs, sh, .sample s e =>
      (evalExprDXC cs sh e).bind fun re => (auSigDdhSOut s re.2.1).bind fun ro =>
        some (re.1.add ro.1, ro.2, re.2.2)
  | _, _, cs, sh, .query g e =>
      (evalExprDXC cs sh e).bind fun re => (auTruncQOut g re.2.1).bind fun ro =>
        some (re.1.add ro.1, ro.2, re.2.2)
  | _, _, cs, sh, .bind c k =>
      match matchIsCanonBind c k cs sh with
      | some r => some r
      | none =>
          (evalCompDXC cs sh c).bind fun r₁ => (evalCompDXC r₁.2.2 (.cons r₁.2.1 sh) k).bind fun r₂ =>
            some (r₁.1.add r₂.1, r₂.2.1, r₂.2.2)
  | _, t, cs, sh, .ite b c d =>
      (evalExprDXC cs sh b).bind fun rb => (evalCompDXC rb.2.2 (refineSndVar b sh) c).bind fun rc =>
        (evalCompDXC rc.2.2 sh d).bind fun rd =>
          some (rb.1.add (rc.1.max rd.1), CShp.join t rc.2.1 rd.2.1, rd.2.2)
  | _, u, cs, sh, .caseOpt (t := a) e n s =>
      (evalExprDXC cs sh e).bind fun re => (evalCompDXC re.2.2 sh n).bind fun rn =>
        (evalCompDXC rn.2.2 (@EnvCShp.cons a _ re.2.1 sh) s).bind fun rs =>
          some (re.1.add (rn.1.max rs.1), CShp.join u rn.2.1 rs.2.1, rs.2.2)
  | _, v, cs, sh, .caseSum e l r =>
      (evalExprDXC cs sh e).bind fun re => (evalCompDXC re.2.2 (.cons re.2.1.1 sh) l).bind fun rl =>
        (evalCompDXC rl.2.2 (.cons re.2.1.2 sh) r).bind fun rr =>
          some (re.1.add (rl.1.max rr.1), CShp.join v rl.2.1 rr.2.1, rr.2.2)
  | _, t, cs, sh, .iter _ e body =>
      (popCap cs).bind fun pc => (evalExprDXC pc.2 sh e).bind fun re =>
        (evalCompDXC re.2.2 (.cons re.2.1 sh) body).bind fun rb0 =>
        (evalCompDXC re.2.2 (.cons (CShp.join t re.2.1 rb0.2.1) sh) body).bind fun rb =>
          (guardB (CShp.le t rb.2.1 (CShp.join t re.2.1 rb0.2.1))).bind fun _ =>
            (rb.1.mulTag pc.1).bind fun m => some (re.1.add m, CShp.join t re.2.1 rb0.2.1, rb.2.2)
  | _, _, cs, sh, .findM (t := a) _ l p =>
      (popCap cs).bind fun pc => (evalExprDXC pc.2 sh l).bind fun rl =>
        (evalCompDXC rl.2.2 (@EnvCShp.cons a _ rl.2.1 sh) p).bind fun rp =>
          (rp.1.mulTag pc.1).bind fun m => some (rl.1.add m, rl.2.1, rp.2.2)
  | _, _, cs, sh, .anyM (t := a) _ l p =>
      (popCap cs).bind fun pc => (evalExprDXC pc.2 sh l).bind fun rl =>
        (evalCompDXC rl.2.2 (@EnvCShp.cons a _ rl.2.1 sh) p).bind fun rp =>
          (rp.1.mulTag pc.1).bind fun m => some (rl.1.add m, (), rp.2.2)
  | _, _, cs, sh, .mapM (t := a) _ l f =>
      (popCap cs).bind fun pc => (evalExprDXC pc.2 sh l).bind fun rl =>
        (evalCompDXC rl.2.2 (@EnvCShp.cons a _ rl.2.1 sh) f).bind fun rf =>
          (rf.1.mulTag pc.1).bind fun m => some (rl.1.add m, rf.2.1, rf.2.2)
  | _, .prod .bool (.list t), cs, sh, .consumeFirstM _ l p mk =>
      (popCap cs).bind fun pc => (evalExprDXC pc.2 sh l).bind fun rl =>
        (evalCompDXC rl.2.2 (@EnvCShp.cons t _ rl.2.1 sh) p).bind fun rp =>
          (evalExprDXC rp.2.2 (@EnvCShp.cons t _ rl.2.1 sh) mk).bind fun rm =>
            ((rp.1.add rm.1).mulTag pc.1).bind fun m =>
              some (rl.1.add m, ((), CShp.join t rl.2.1 rm.2.1, false), rm.2.2)
  | _, u, cs, sh, .foldM (t := a) _ l z f =>
      (popCap cs).bind fun pc => (evalExprDXC pc.2 sh l).bind fun rl =>
        (evalExprDXC rl.2.2 sh z).bind fun rz =>
          (evalCompDXC rz.2.2 (@EnvCShp.cons a _ rl.2.1 (.cons rz.2.1 sh)) f).bind fun rf0 =>
          (evalCompDXC rz.2.2
            (@EnvCShp.cons a _ rl.2.1 (.cons (CShp.join u rz.2.1 rf0.2.1) sh)) f).bind fun rf =>
            (guardB (CShp.le u rf.2.1 (CShp.join u rz.2.1 rf0.2.1))).bind fun _ =>
              (rf.1.mulTag pc.1).bind fun m =>
                some ((rl.1.add rz.1).add m, CShp.join u rz.2.1 rf0.2.1, rf.2.2)

/-- **Main soundness theorem of `evalCompDXC`:** simultaneously bounds `dynX` of
`canonAuTruncC tightWidths c` AND proves `CShpOK` (including `PosCanon32`!) on every reachable
output. -/
theorem evalCompDXC_sound {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (F : AuthKindFuels) (M L : ℕ)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    ∀ cs sh r, evalCompDXC cs sh c = some r → ∀ Ks, CapsOK F M (compLoopCaps c ++ Ks) cs →
      CapsOK F M Ks r.2.2 ∧
      ∀ ρ, EnvCShpOK L sh ρ →
        dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths c) ρ ≤ r.1.eval F M L ∧
        ∀ y ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
            (wireEval (canonAuTruncC tightWidths c) ρ),
          CShpOK L t r.2.1 y := by
  have hw0 : 0 < w := by omega
  induction c with
  | ret e =>
      intro cs sh r h Ks hc
      obtain ⟨h1, se⟩ := evalExprDXC_sound hw64 F M L e cs sh r h Ks hc
      refine ⟨h1, fun ρ hρ => ?_⟩
      obtain ⟨we, ve⟩ := se ρ hρ
      exact ⟨we, fun y hy => by rw [gsupp_pure_subset _ _ hy]; exact ve⟩
  | sample s e =>
      intro cs sh r h Ks hc
      simp only [evalCompDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨re, he, ro, ho, rfl⟩ := h
      obtain ⟨h1, se⟩ := evalExprDXC_sound hw64 F M L e cs sh re he Ks hc
      refine ⟨h1, fun ρ hρ => ?_⟩
      obtain ⟨we, _⟩ := se ρ hρ
      have hc6 : (FuelPoly.const 6).eval F M L = 6 := by simp [FuelPoly.eval, FuelPoly.const]
      cases s with
      | bool =>
          simp only [auSigDdhSOut, Option.some.injEq] at ho; subst ho
          exact ⟨by rw [FuelPoly.eval_add, hc6]; simp only [canonAuTruncC, mapQueryComp, dynX, auSigDdhRawSiteD]; omega,
            fun _ _ => trivial⟩
      | index N =>
          simp only [auSigDdhSOut, Option.some.injEq] at ho; subst ho
          refine ⟨by rw [FuelPoly.eval_add, hc6]; simp only [canonAuTruncC, mapQueryComp, dynX, auSigDdhRawSiteD]; omega,
            fun y hy => ?_⟩
          have hy' : y ≤ N := sampleIndex_le N y (gsupp_coins_subset _ _ hy)
          show y ≤ N + 0 * L; simp only [Nat.zero_mul, Nat.add_zero]; exact hy'
      | base b =>
          simp only [auSigDdhSOut, Option.some.injEq] at ho; subst ho
          exact ⟨by rw [FuelPoly.eval_add, hc6]; simp only [canonAuTruncC, mapQueryComp, dynX, auSigDdhRawSiteD]; omega,
            fun _ _ => by cases b <;> trivial⟩
  | query g e =>
      intro cs sh r h Ks hc
      simp only [evalCompDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨re, he, ro, ho, rfl⟩ := h
      obtain ⟨h1, se⟩ := evalExprDXC_sound hw64 F M L e cs sh re he Ks hc
      refine ⟨h1, fun ρ hρ => ?_⟩
      obtain ⟨we, ve⟩ := se ρ hρ
      obtain ⟨wq, vq⟩ := auTruncQOut_ok hw64 hw192 F M L g e re.2.1 ro ho ρ ve
      exact ⟨le_trans wq (by rw [FuelPoly.eval_add]; omega), vq⟩
  | bind c k ihc ihk =>
      intro cs sh r h Ks hc
      dsimp only [evalCompDXC] at h
      cases hm : matchIsCanonBind c k cs sh with
      | some r0 =>
          rw [hm] at h; simp only [Option.some.injEq] at h; subst h
          cases c with
          | query g e =>
              cases g with
              | inl g1 =>
                  cases g1 with
                  | inl pt =>
                      cases pt with
                      | isCanonical =>
                          dsimp only [matchIsCanonBind] at hm
                          cases hev : asVar e with
                          | none => rw [hev] at hm; cases hm
                          | some v =>
                              have heq := asVar_eq e hev; subst heq
                              cases hk : asRetInlPairSuccZero k with
                              | none => rw [hev, hk] at hm; cases hm
                              | some pk =>
                                  rcases pk with ⟨t1, u, ⟨ht⟩, v'⟩
                                  have hkeq := asRetInlPairSuccZero_eq k hk
                                  subst ht; dsimp only at hkeq; subst hkeq
                                  rw [hev, hk] at hm
                                  cases t1 with
                                  | base sb =>
                                      cases sb with
                                      | pbytes m =>
                                          dsimp only at hm
                                          by_cases h32 : m = 32
                                          · subst h32
                                            simp only [↓reduceDIte] at hm
                                            by_cases hveq : varEq v v' = true
                                            · simp only [hveq, ↓reduceIte, Option.some.injEq] at hm; subst hm
                                              have hv := varEq_eq hveq; subst hv
                                              refine ⟨hc, fun ρ hρ => ?_⟩
                                              have hq := auTruncQOut_ok hw64 hw192 F M L (.inl (.inl .isCanonical)) (.var v)
                                                (sh.get v) (FuelPoly.const 45000, ()) rfl ρ (hρ.get v)
                                              refine ⟨?_, fun y hy => ?_⟩
                                              · dsimp only [canonAuTruncC, mapQueryComp, dynX]
                                                have h0 : ∀ S : Set Bool, sSup ((fun x : Bool => exprWork (pqAuthEMF w).opX
                                                    (.inl (u := u) (.pair (.var (.succ v)) (.var .zero)))
                                                    (Env.cons (t := .bool) x ρ)) '' S) = 0 :=
                                                  fun _ => Nat.le_zero.mp (csSup_le' (by rintro _ ⟨_, _, rfl⟩; simp [exprWork]))
                                                erw [h0]
                                                have h1 : dynX auSigDdhRawAns (auSigDdhRawSiteD w)
                                                    (canonAuTruncQuery tightWidths (.inl (.inl .isCanonical)) (.var v)) ρ ≤
                                                    (FuelPoly.const 45000).eval F M L := by
                                                  have h1' := hq.1; simp only [exprWork, Nat.zero_add] at h1'; exact h1'
                                                exact le_trans (Nat.add_zero _).le h1
                                              · obtain ⟨b, hb, hyb⟩ := Computational.Proofs.WordRAM.Compile.CompileSim.gsupp_bind_elim
                                                  (oa := wireEval (canonAuTruncQuery tightWidths (.inl (.inl .isCanonical)) (.var v)) ρ) hy
                                                rw [gsupp_pure_subset _ _ hyb]
                                                refine ⟨fun a ha => ?_, fun _ hcontra => by cases hcontra⟩
                                                cases ha
                                                refine ⟨hρ.get v, trivial, fun _ hbTrue => ?_⟩
                                                by_contra hne
                                                have hfalse := canonAuTruncQuery_isCanonical_gsupp_eq_false tightWidths
                                                  (pqBaseSampFn w hw0) (auTGdhAns w hw0) (.var v) ρ hne
                                                  (by rwa [gsupp_reSampC_sigDdh hw0])
                                                have hbT : b = true := hbTrue
                                                rw [hbT] at hfalse; cases hfalse
                                            · simp only [hveq, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
                                          · simp only [h32, ↓reduceDIte] at hm; cases hm
                                      | _ => cases hm
                                  | _ => cases hm
                      | _ => cases hm
                  | _ => cases hm
              | _ => cases hm
          | _ => cases hm
      | none =>
          rw [hm] at h
          simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨r1, h1, r2, h2, rfl⟩ := h
          simp only [compLoopCaps, List.append_assoc] at hc
          obtain ⟨hc1, sc⟩ := ihc cs sh r1 h1 _ hc; obtain ⟨hc2, sk⟩ := ihk _ _ r2 h2 _ hc1
          refine ⟨hc2, fun ρ hρ => ?_⟩
          obtain ⟨w1, s1⟩ := sc ρ hρ
          refine ⟨?_, fun y hy => ?_⟩
          · dsimp only [canonAuTruncC, mapQueryComp, dynX]
            have hs2 : sSup ((fun x => dynX auSigDdhRawAns (auSigDdhRawSiteD w)
                (canonAuTruncC tightWidths k) (.cons x ρ)) '' _) ≤ r2.1.eval F M L :=
              csSup_le' (by rintro _ ⟨x, hx, rfl⟩; exact (sk (.cons x ρ) ⟨s1 x hx, hρ⟩).1)
            rw [FuelPoly.eval_add]; exact Nat.add_le_add w1 hs2
          · obtain ⟨x, hx, hyx⟩ := Computational.Proofs.WordRAM.Compile.CompileSim.gsupp_bind_elim
                (oa := wireEval (canonAuTruncC tightWidths c) ρ) hy
            exact (sk (.cons x ρ) ⟨s1 x hx, hρ⟩).2 y hyx
  | ite b c d ihc ihd =>
      intro cs sh r h Ks hc
      simp only [evalCompDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨rb, hrb, rc, hrc, rd, hrd, rfl⟩ := h
      simp only [compLoopCaps, List.append_assoc] at hc
      obtain ⟨h1, sb⟩ := evalExprDXC_sound hw64 F M L b cs sh rb hrb _ hc
      obtain ⟨h2, sc⟩ := ihc _ _ rc hrc _ h1; obtain ⟨h3, sd⟩ := ihd _ sh rd hrd _ h2
      refine ⟨h3, fun ρ hρ => ?_⟩
      obtain ⟨wb, _⟩ := sb ρ hρ
      have hm1 := FuelPoly.eval_le_max_left F M L rc.1 rd.1
      have hm2 := FuelPoly.eval_le_max_right F M L rc.1 rd.1
      dsimp only [canonAuTruncC, mapQueryComp, dynX, wireEval]
      cases hb : b.eval ρ with
      | false =>
          obtain ⟨wd, vd⟩ := sd ρ hρ
          exact ⟨by rw [FuelPoly.eval_add]; exact Nat.add_le_add wb (le_trans wd hm2),
            fun y hy => CShp.join_ok_right _ rc.2.1 rd.2.1 y (vd y hy)⟩
      | true =>
          obtain ⟨wc, vc⟩ := sc ρ (refineSndVar_sound b sh ρ hρ hb)
          exact ⟨by rw [FuelPoly.eval_add]; exact Nat.add_le_add wb (le_trans wc hm1),
            fun y hy => CShp.join_ok_left _ rc.2.1 rd.2.1 y (vc y hy)⟩
  | caseOpt e n s ihn ihs =>
      intro cs sh r h Ks hc
      simp only [evalCompDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨re, he, rn, hn, rs, hs, rfl⟩ := h
      simp only [compLoopCaps, List.append_assoc] at hc
      obtain ⟨h1, se⟩ := evalExprDXC_sound hw64 F M L e cs sh re he _ hc
      obtain ⟨h2, sn⟩ := ihn _ sh rn hn _ h1; obtain ⟨h3, ss⟩ := ihs _ _ rs hs _ h2
      refine ⟨h3, fun ρ hρ => ?_⟩
      obtain ⟨we, ve⟩ := se ρ hρ
      have hm1 := FuelPoly.eval_le_max_left F M L rn.1 rs.1
      have hm2 := FuelPoly.eval_le_max_right F M L rn.1 rs.1
      dsimp only [canonAuTruncC, mapQueryComp, dynX, wireEval]
      cases hv : e.eval ρ with
      | none =>
          obtain ⟨wn, vn⟩ := sn ρ hρ
          exact ⟨by rw [FuelPoly.eval_add]; exact Nat.add_le_add we (le_trans wn hm1),
            fun y hy => CShp.join_ok_left _ rn.2.1 rs.2.1 y (vn y hy)⟩
      | some x =>
          obtain ⟨ws, vs⟩ := ss (.cons x ρ) ⟨ve x hv, hρ⟩
          exact ⟨by rw [FuelPoly.eval_add]; exact Nat.add_le_add we (le_trans ws hm2),
            fun y hy => CShp.join_ok_right _ rn.2.1 rs.2.1 y (vs y hy)⟩
  | caseSum e l r ihl ihr =>
      intro cs sh res h Ks hc
      simp only [evalCompDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨re, he, rl, hl, rr, hr2, rfl⟩ := h
      simp only [compLoopCaps, List.append_assoc] at hc
      obtain ⟨h1, se⟩ := evalExprDXC_sound hw64 F M L e cs sh re he _ hc
      obtain ⟨h2, sl⟩ := ihl _ _ rl hl _ h1; obtain ⟨h3, sr⟩ := ihr _ _ rr hr2 _ h2
      refine ⟨h3, fun ρ hρ => ?_⟩
      obtain ⟨we, ve⟩ := se ρ hρ
      have hm1 := FuelPoly.eval_le_max_left F M L rl.1 rr.1
      have hm2 := FuelPoly.eval_le_max_right F M L rl.1 rr.1
      dsimp only [canonAuTruncC, mapQueryComp, dynX, wireEval]
      cases hv : e.eval ρ with
      | inl x =>
          obtain ⟨wl, vl⟩ := sl (.cons x ρ) ⟨ve.1 x hv, hρ⟩
          exact ⟨by rw [FuelPoly.eval_add]; exact Nat.add_le_add we (le_trans wl hm1),
            fun y hy => CShp.join_ok_left _ rl.2.1 rr.2.1 y (vl y hy)⟩
      | inr y0 =>
          obtain ⟨wr, vr⟩ := sr (.cons y0 ρ) ⟨ve.2 y0 hv, hρ⟩
          exact ⟨by rw [FuelPoly.eval_add]; exact Nat.add_le_add we (le_trans wr hm2),
            fun y hy => CShp.join_ok_right _ rl.2.1 rr.2.1 y (vr y hy)⟩
  | iter n e body ih =>
      intro cs sh r h Ks hc
      simp only [evalCompDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨pc, hpc, re, hre, rb0, -, rb, hrb, _, hg, m, hm, rfl⟩ := h
      have hle := guardB_eq hg
      simp only [compLoopCaps, List.cons_append, List.append_assoc] at hc
      obtain ⟨hK, hc0⟩ := capsOK_cons F M hpc hc
      obtain ⟨h1, se⟩ := evalExprDXC_sound hw64 F M L e _ sh re hre _ hc0
      obtain ⟨h2, sb⟩ := ih _ _ rb hrb _ h1
      refine ⟨h2, fun ρ hρ => ?_⟩
      obtain ⟨we, ve⟩ := se ρ hρ
      have hinv : ∀ k, ∀ a ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
          (iterM (fun a => wireEval (canonAuTruncC tightWidths body) (.cons a ρ)) k (e.eval ρ)),
          CShpOK L _ (CShp.join _ re.2.1 rb0.2.1) a := fun k a ha =>
        gsupp_iterM_fits auSigDdhRawAns (fun _ a => CShpOK L _ (CShp.join _ re.2.1 rb0.2.1) a) 0
          (fun a => wireEval (canonAuTruncC tightWidths body) (.cons a ρ))
          (fun _ a ha y hy => CShp.le_ok _ _ _ _ hle ((sb (.cons a ρ) ⟨ha, hρ⟩).2 y hy))
          k 0 (e.eval ρ) (CShp.join_ok_left _ _ _ _ ve) a ha
      have hS : sSup {v | ∃ k < n, ∃ a ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
          (iterM (fun a => wireEval (canonAuTruncC tightWidths body) (.cons a ρ)) k (e.eval ρ)),
            v = dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths body)
              (.cons a ρ)} ≤ rb.1.eval F M L :=
        csSup_le' (by rintro _ ⟨k, -, a, ha, rfl⟩; exact (sb (.cons a ρ) ⟨hinv k a ha, hρ⟩).1)
      have hm' := FuelPoly.mulTag_sound F M L hK hm
      have hmul := Nat.mul_le_mul_left n hS
      exact ⟨by rw [FuelPoly.eval_add]; exact Nat.add_le_add we (le_trans hmul hm'),
        fun y hy => hinv n y hy⟩
  | findM K l p ih =>
      intro cs sh r h Ks hc
      simp only [evalCompDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨pc, hpc, rl, hrl, rp, hrp, m, hm, rfl⟩ := h
      simp only [compLoopCaps, List.cons_append, List.append_assoc] at hc
      obtain ⟨hK, hc0⟩ := capsOK_cons F M hpc hc
      obtain ⟨h1, sl⟩ := evalExprDXC_sound hw64 F M L l _ sh rl hrl _ hc0
      obtain ⟨h2, sp⟩ := ih _ _ rp hrp _ h1
      refine ⟨h2, fun ρ hρ => ?_⟩
      obtain ⟨wl, vl⟩ := sl ρ hρ
      have hloop : Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K (l.eval ρ)
          (fun x => dynX auSigDdhRawAns (auSigDdhRawSiteD w)
            (canonAuTruncC tightWidths p) (.cons x ρ)) ≤ K * rp.1.eval F M L :=
        loopX_le_mul_mem K _ _ fun x hx => (sp (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).1
      have hm' := FuelPoly.mulTag_sound F M L hK hm
      refine ⟨by rw [FuelPoly.eval_add]; exact Nat.add_le_add wl (le_trans hloop hm'),
        fun y hy v hv => ?_⟩
      subst hv; simp only [canonAuTruncC, mapQueryComp, wireEval] at hy
      exact vl v (List.mem_of_mem_take (gsupp_findML_mem auSigDdhRawAns _ _ v hy))
  | anyM K l p ih =>
      intro cs sh r h Ks hc
      simp only [evalCompDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨pc, hpc, rl, hrl, rp, hrp, m, hm, rfl⟩ := h
      simp only [compLoopCaps, List.cons_append, List.append_assoc] at hc
      obtain ⟨hK, hc0⟩ := capsOK_cons F M hpc hc
      obtain ⟨h1, sl⟩ := evalExprDXC_sound hw64 F M L l _ sh rl hrl _ hc0
      obtain ⟨h2, sp⟩ := ih _ _ rp hrp _ h1
      refine ⟨h2, fun ρ hρ => ?_⟩
      obtain ⟨wl, vl⟩ := sl ρ hρ
      have hloop : Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K (l.eval ρ)
          (fun x => dynX auSigDdhRawAns (auSigDdhRawSiteD w)
            (canonAuTruncC tightWidths p) (.cons x ρ)) ≤ K * rp.1.eval F M L :=
        loopX_le_mul_mem K _ _ fun x hx => (sp (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).1
      have hm' := FuelPoly.mulTag_sound F M L hK hm
      exact ⟨by rw [FuelPoly.eval_add]; exact Nat.add_le_add wl (le_trans hloop hm'),
        fun _ _ => trivial⟩
  | mapM K l f ih =>
      intro cs sh r h Ks hc
      simp only [evalCompDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨pc, hpc, rl, hrl, rf, hrf, m, hm, rfl⟩ := h
      simp only [compLoopCaps, List.cons_append, List.append_assoc] at hc
      obtain ⟨hK, hc0⟩ := capsOK_cons F M hpc hc
      obtain ⟨h1, sl⟩ := evalExprDXC_sound hw64 F M L l _ sh rl hrl _ hc0
      obtain ⟨h2, sf⟩ := ih _ _ rf hrf _ h1
      refine ⟨h2, fun ρ hρ => ?_⟩
      obtain ⟨wl, vl⟩ := sl ρ hρ
      have hloop : Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K (l.eval ρ)
          (fun x => dynX auSigDdhRawAns (auSigDdhRawSiteD w)
            (canonAuTruncC tightWidths f) (.cons x ρ)) ≤ K * rf.1.eval F M L :=
        loopX_le_mul_mem K _ _ fun x hx => (sf (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).1
      have hm' := FuelPoly.mulTag_sound F M L hK hm
      refine ⟨by rw [FuelPoly.eval_add]; exact Nat.add_le_add wl (le_trans hloop hm'),
        fun ys hys z hz => ?_⟩
      simp only [canonAuTruncC, mapQueryComp, wireEval] at hys
      obtain ⟨x, hx, hz'⟩ := (gsupp_mapML_mem auSigDdhRawAns _ _ _ hys).2 z hz
      exact (sf (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).2 z hz'
  | consumeFirstM K l p mk ih =>
      intro cs sh r h Ks hc
      simp only [evalCompDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨pc, hpc, rl, hrl, rp, hrp, rm, hrm, m, hm, rfl⟩ := h
      simp only [compLoopCaps, List.cons_append, List.append_assoc] at hc
      obtain ⟨hK, hc0⟩ := capsOK_cons F M hpc hc
      obtain ⟨h1, sl⟩ := evalExprDXC_sound hw64 F M L l _ sh rl hrl _ hc0
      obtain ⟨h2, sp⟩ := ih _ _ rp hrp _ h1
      obtain ⟨h3, sm⟩ := evalExprDXC_sound hw64 F M L mk _ _ rm hrm _ h2
      refine ⟨h3, fun ρ hρ => ?_⟩
      obtain ⟨wl, vl⟩ := sl ρ hρ
      have hloop : Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K (l.eval ρ)
          (fun x => dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths p) (.cons x ρ) +
            exprWork (pqAuthEMF w).opX mk (.cons x ρ)) ≤ K * (rp.1.add rm.1).eval F M L :=
        loopX_le_mul_mem K _ _ fun x hx => by
          have h1' := (sp (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).1
          have h2' := (sm (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).1
          rw [FuelPoly.eval_add]; omega
      have hm' := FuelPoly.mulTag_sound F M L hK hm
      refine ⟨by rw [FuelPoly.eval_add]; exact Nat.add_le_add wl (le_trans hloop hm'),
        fun y hy => ⟨trivial, fun z hz => ?_, fun hc0 => nomatch hc0⟩⟩
      simp only [canonAuTruncC, mapQueryComp, wireEval] at hy
      obtain ⟨x, hx, hzx⟩ := (gsupp_consumeFirstML_mem auSigDdhRawAns _ _ _ _ hy).2 z hz
      rcases hzx with rfl | rfl
      · exact CShp.join_ok_left _ _ _ _ (vl _ (List.mem_of_mem_take hx))
      · exact CShp.join_ok_right _ _ _ _ (sm (.cons x ρ) ⟨vl x (List.mem_of_mem_take hx), hρ⟩).2
  | foldM K l z f ih =>
      intro cs sh r h Ks hc
      simp only [evalCompDXC, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨pc, hpc, rl, hrl, rz, hrz, rf0, -, rf, hrf, _, hg, m, hm, rfl⟩ := h
      have hle := guardB_eq hg
      simp only [compLoopCaps, List.cons_append, List.append_assoc] at hc
      obtain ⟨hK, hc0⟩ := capsOK_cons F M hpc hc
      obtain ⟨h1, sl⟩ := evalExprDXC_sound hw64 F M L l _ sh rl hrl _ hc0
      obtain ⟨h2, sz⟩ := evalExprDXC_sound hw64 F M L z _ sh rz hrz _ h1
      obtain ⟨h3, sf⟩ := ih _ _ rf hrf _ h2
      refine ⟨h3, fun ρ hρ => ?_⟩
      obtain ⟨wl, vl⟩ := sl ρ hρ; obtain ⟨wz, vz⟩ := sz ρ hρ
      have hinv : ∀ k, ∀ acc ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
          (foldML (fun x acc => wireEval (canonAuTruncC tightWidths f) (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take k)), CShpOK L _ (CShp.join _ rz.2.1 rf0.2.1) acc :=
        fun k acc hacc =>
        gsupp_foldML_fits auSigDdhRawAns (fun _ b => CShpOK L _ (CShp.join _ rz.2.1 rf0.2.1) b)
          (fun x => x ∈ l.eval ρ) 0 _
          (fun _ x b hx hb b' hb' => CShp.le_ok _ _ _ _ hle
            ((sf (.cons x (.cons b ρ)) ⟨vl x hx, hb, hρ⟩).2 b' hb'))
          _ 0 _ (fun _ hx => List.mem_of_mem_take hx) (CShp.join_ok_left _ _ _ _ vz) acc hacc
      have hS : sSup {v | ∃ k < K, ∃ x ∈ (l.eval ρ).take K, ∃ acc ∈ gsupp pqAuthSigAndDdhIface
          auSigDdhRawAns (foldML (fun x acc => wireEval (canonAuTruncC tightWidths f)
            (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)),
            v = dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths f)
              (.cons x (.cons acc ρ))} ≤ rf.1.eval F M L :=
        csSup_le' (by
          rintro _ ⟨k, -, x, hx, acc, hacc, rfl⟩
          exact (sf (.cons x (.cons acc ρ)) ⟨vl x (List.mem_of_mem_take hx), hinv k acc hacc, hρ⟩).1)
      have hm' := FuelPoly.mulTag_sound F M L hK hm
      have hmul := Nat.mul_le_mul_left K hS
      exact ⟨by rw [FuelPoly.eval_add, FuelPoly.eval_add]
                exact Nat.add_le_add (Nat.add_le_add wl wz) (le_trans hmul hm'),
        fun y hy => hinv K y hy⟩

/-! ## §6. End-to-end `exactX` + `CShpOK` closer from an `evalCompDXC` certificate -/

theorem auSigDdh_exactX_and_shp_of_eval {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (F : AuthKindFuels) (M L : ℕ) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (hOps : CompOps (fun o => pqAuthMFOpB o = true)
      (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths c)))
    {cs : List LoopCapTag} {sh : EnvCShp Γ} {fp : FuelPoly} {sOut : CShp t} {rem : List LoopCapTag}
    (hEval : evalCompDXC cs sh c = some (fp, sOut, rem))
    (hCaps : CapsOK F M (compLoopCaps c) cs)
    {ρ : Env Γ} (hρ : EnvCShpOK L sh ρ) :
    exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
        (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths c)) ρ ≤ fp.eval F M L ∧
    ∀ y ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) (auTGdhAns w hw0)
        (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths c)) ρ),
      CShpOK L t sOut y := by
  have ⟨hx, hs⟩ := (evalCompDXC_sound hw64 hw192 F M L c cs sh _ hEval []
    (by simpa using hCaps)).2 ρ hρ
  refine ⟨(auSigDdh_exactX_le_dynX hw0 _ hOps ρ).trans ((dynX_reSampC_eq_sigDdh hw0 _ ρ).le.trans hx), ?_⟩
  intro y hy
  rw [gsupp_reSampC_sigDdh hw0] at hy
  exact hs y hy

end Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigGdhDX
