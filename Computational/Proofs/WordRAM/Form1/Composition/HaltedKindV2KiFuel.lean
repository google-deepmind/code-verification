/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK`, `kiQueryOkClampedE`, `isStruct`, `modelRawTbl` in exports)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`isStruct` in exported signature)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
-- proof-setup: allow-public-import (`kiQueryOkClampedE` in exported signature)
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
-- proof-setup: allow-public-import (`modelRawTbl` in exported signature)
public import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachCore
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# V2 `kiQueryOk` Decidable Certificate (`HaltedKindV2KiFuel`)

Untrusted, proofs only (`std3` axioms only, `0` option raises). Certifies `kiQueryOkClampedE`
by splitting `acceptOPK` vs non-`acceptOPK` (`kiQueryOk_kindOK_dec`), plus `pow8_isSome` and
`pow8_enc_len`, keeping compile time cleanly under 60s.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2KiFuel

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (HandshakeHdr KeyIndQuery PreKeyBundleInput QueryBudget Setup keyIndSpec)
open CryptoVerification.E2E.Costed (e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicE2EOps atomicPureOps atomicSig
  bits bits_mono keyIndQT keyIndQdec liftRen)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (bhDrvAcceptIkOkE bhDrvInitiateIkOkE
  bhNoOpkRespPromotedE bhOpkRespPromotedE drvInstMeta kqAcceptHdr? kqAsAcceptOPK?
  kqAsCorruptIK? kqAsInitiateNoOPK? kqAsInitiateOPK? kqR1 kqR2 kqR3 kqR4 kqR5
  optSumLeft? optSumRight? sumRight?)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy kiQueryOkClampedE liftE2EExpr)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy e2eMirrorBaseTy)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR guardQ liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra blobEqExtra_le_min)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.caseOptEq
  KEOK.iteEq KEOK.letEq KEOK.mono KEOK.struct isStruct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK KindOK.anyM
  KindOK.bind KindOK.conseq compOps_isPure_liftE_kind lowerKindE pureifyComp pureifyExpr
  pureifyExpr_eval rkPureOpW rkSiteD untabled_isPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KEOK.letE KEOK.pair
  KEOK.pure KEOK.tabledOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd (KEOK.and KEOK.not
  KEOK.vacuous)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base (compUnInl_renameM
  fits_of_lt64 inlR_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface e2eKeyIndTargetIfaceR
  hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compUnInl exprUnInl)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc bytes_encode_length)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_pbytes_length)

/-! ## §1. `kiQueryOk` Arm Certificates (`pow8`, `InitiateIk`, `AcceptIk`, `NoOpk`, `Opk`) -/

section KiArms

variable {S : Setup} {ℓ : ℕ} {Pt : Type}

theorem pow8_isSome (MP : ModelPrimArgs ℓ Pt) :
    (modelRawTbl ℓ Pt (keyIndSpec S) MP
      (.inr (.inr (.inr (.inr .pow8))) :
        (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)).isSome = true := rfl

theorem pow8_enc_len [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (x : List UInt8) :
    (BitCodec.encode (⟨.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩), x⟩ :
      Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
        ((compKindIface S ℓ Pt MP w hw).dom g').denote)).length ≤ 9 * x.length + 15 := by
  change (false :: false :: (BitCodec.encode (3 : ℕ) ++ BitCodec.encode x)).length ≤ _
  have h3 : (BitCodec.encode (3 : ℕ)).length ≤ 12 :=
    (Computational.Proofs.WordRAM.DslBitCodecProofs.encode_nat_length_le 3).trans (by
      show 2 * bits 3 + 2 ≤ 12; decide)
  rw [List.length_cons, List.length_cons, List.length_append, bytes_encode_length x]; omega

private theorem loopX_le_mul_mem {α : Type} (K c : ℕ) (xs : List α) {f : α → ℕ}
    (hf : ∀ x ∈ xs, f x ≤ c) : loopX K xs f ≤ K * c := by
  unfold loopX
  have h1 : ((xs.take K).map f).sum ≤ ((xs.take K).map f).length • c :=
    List.sum_le_length_nsmul _ c fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact hf x (List.mem_of_mem_take hx)
  rw [List.length_map, smul_eq_mul] at h1
  exact h1.trans (Nat.mul_le_mul_right c (List.length_take_le K xs))

private theorem pbytesEq_work_le {w : ℕ} (hw : 64 ≤ w) (a b : List UInt8) (ha : a.length ≤ 2 ^ 14) :
    blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length ≤ 29987 := by
  refine (blobEqExtra_le_min w _ _).trans ?_
  rw [bytes_encode_length a]
  have h1 : min (9 * a.length + 1) (BitCodec.encode b).length / w ≤ (9 * 2 ^ 14 + 1) / 64 :=
    Nat.div_le_div (by omega) hw (by norm_num)
  have h2 : (9 * 2 ^ 14 + 1) / 64 = 2304 := by norm_num
  omega

private theorem takeK_facts {w : ℕ} [BitCodec Pt] (hWin : RAMWordWindow w)
    {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ') (y : List UInt8)
    (hy : 9 * y.length + 1 ≤ 2 ^ 17) :
    exprFitsW w (aEnc ℓ Pt)
        (Expr.op (O := atomicPureOps ℓ Pt) (.pbytesTakeK 32 32) (.var .zero) :
          Expr (atomicPureOps ℓ Pt) (_root_.ReductionDsl.PB 32 :: Γ') (_root_.ReductionDsl.PB 32))
        (.cons y ρ) ∧
      exprWork (rkPureOpW ℓ Pt w)
        (Expr.op (O := atomicPureOps ℓ Pt) (.pbytesTakeK 32 32) (.var .zero) :
          Expr (atomicPureOps ℓ Pt) (_root_.ReductionDsl.PB 32 :: Γ') (_root_.ReductionDsl.PB 32))
        (.cons y ρ) ≤ 836800 := by
  have hyl : y.length ≤ 14563 := by omega
  have ht : (List.take 32 y).length ≤ 32 := List.length_take_le _ _
  have hio1 : (y.length + 31) / 32 ≤ 456 := by omega
  have hio2 : ((List.take 32 y).length + 31) / 32 ≤ 1 := by omega
  refine ⟨⟨trivial, ?_, ?_⟩, ?_⟩
  · show Fits w (aEnc ℓ Pt (.pbytes 32) (List.take 32 y)).length
    rw [aEnc_pbytes_length]; exact fits_of_lt64 hWin (by omega)
  · show Fits w (16 * w * (((y.length + 31) / 32 + 1) +
      (((List.take 32 y).length + 31) / 32 + 1) + 1))
    refine fits_of_lt64 hWin (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hWin.2)
      (show _ ≤ 460 by omega)) (by norm_num))
  · show 0 + (1600 * (32 + 32) + 1600 * (((y.length + 31) / 32 + 1) +
      (((List.take 32 y).length + 31) / 32 + 1))) ≤ 836800
    omega

private theorem eqOp_facts {w : ℕ} [BitCodec Pt] (hWin : RAMWordWindow w)
    {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ') (a b : List UInt8) (Lb : ℕ)
    (ha : a.length ≤ 2 ^ 14) (hb : b.length ≤ Lb)
    (hF : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (Lb + 31) / 32 + 5))) :
    exprFitsW w (aEnc ℓ Pt)
        (Expr.op (O := atomicPureOps ℓ Pt) (.pbytesEq 32 32) (.var .zero) :
          Expr (atomicPureOps ℓ Pt)
            ((_root_.ReductionDsl.PB 32).prod (_root_.ReductionDsl.PB 32) :: Γ') .bool)
        (.cons (a, b) ρ) ∧
      exprWork (rkPureOpW ℓ Pt w)
        (Expr.op (O := atomicPureOps ℓ Pt) (.pbytesEq 32 32) (.var .zero) :
          Expr (atomicPureOps ℓ Pt)
            ((_root_.ReductionDsl.PB 32).prod (_root_.ReductionDsl.PB 32) :: Γ') .bool)
        (.cons (a, b) ρ) ≤ 29987 := by
  refine ⟨⟨trivial, trivial, ?_⟩, ?_⟩
  · refine Nat.lt_of_le_of_lt ?_ hF
    show 16 * w * ((1 + ((a.length + 31) / 32 + 1) + ((b.length + 31) / 32 + 1)) + 1 + 1) ≤ _
    refine Nat.mul_le_mul_left _ ?_
    have h1 := Nat.div_le_div_right (c := 32) (Nat.add_le_add_right ha 31)
    have h2 := Nat.div_le_div_right (c := 32) (Nat.add_le_add_right hb 31)
    omega
  · simp only [exprWork, Nat.zero_add]; exact pbytesEq_work_le hWin.1 a b ha

private theorem pureifyComp_eq_of_eq {MP : ModelPrimArgs ℓ Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) I Γ t}
    (heq : c₁ = c₂) (h₁ : CompOps IsPureE2EOp c₁) (h₂ : CompOps IsPureE2EOp c₂) :
    pureifyComp c₁ h₁ = pureifyComp c₂ h₂ := by subst heq; rfl

private theorem compUnInl_eq_of_eq' {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀}
    {c₁ c₂ : Comp (Ops.sum O₁ O₂) I Γ t} (heq : c₁ = c₂)
    (h₁ : CompOps PureifyOps.IsInlOp c₁) (h₂ : CompOps PureifyOps.IsInlOp c₂) :
    compUnInl c₁ h₁ = compUnInl c₂ h₂ := by subst heq; rfl

private theorem pureifyComp_renameM {MP : ModelPrimArgs ℓ Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) I Γ t)
    (hc : CompOps IsPureE2EOp c) (hc' : CompOps IsPureE2EOp (c.renameM ξ)) :
    pureifyComp (c.renameM ξ) hc' = (pureifyComp c hc).renameM ξ := by
  dsimp only [pureifyComp]
  have hc1 := (PureifyOps.compOps_isInl_of_pure c hc).1
  have hc2 := PureifyOps.compOps_compUnInl c hc1 (PureifyOps.compOps_isInl_of_pure c hc).2
  have hm := (compOps_renameM (compUnInl c hc1) ξ).2 hc2
  exact (compUnInl_eq_of_eq' (compUnInl_renameM ξ c hc1 _) _ hm).trans
    (compUnInl_renameM ξ (compUnInl c hc1) hc2 hm)

private theorem lowerKindE_anyB_nq (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} (K : ℕ)
    (el : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list a))
    (ep : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) .bool)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.anyB K el ep) = false) :
    lowerKindE S ℓ MP w hw (.anyB K el ep) =
      .bind (lowerKindE S ℓ MP w hw el)
        (.anyM K (.var .zero)
          ((lowerKindE S ℓ MP w hw ep).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  have heq : Comp.inlR
      (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
        (.anyB K el ep)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ el))
      (.anyM K (.var .zero)
        ((Comp.inlR _ _ (liftE _ _ _ _ ep)).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
    dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Comp.inlR]; rw [inlR_renameM]
  dsimp only [lowerKindE]
  refine (pureifyComp_eq_of_eq heq _
    ⟨compOps_isPure_liftE_kind S ℓ MP w hw el, trivial,
     (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw ep)⟩).trans ?_
  dsimp only [pureifyComp, pureifyExpr, compUnInl, exprUnInl]
  refine congrArg (Comp.bind _) (congrArg (Comp.anyM K (.var .zero)) ?_)
  exact pureifyComp_renameM (MP := MP) (liftRen (fun ⦃_⦄ v => .succ v)) _
    (compOps_isPure_liftE_kind S ℓ MP w hw ep)
    ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw ep))

private theorem exprOps_op_var_of_untabled {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : modelRawTbl ℓ Pt (keyIndSpec S) MP o = none) :
    ExprOps IsPureE2EOp
      (Expr.op o (.var .zero) :
        Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o :: Γ)
          ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cod o)) :=
  ⟨untabled_isPureE2EOp ℓ Pt (keyIndSpec S) MP o ho, trivial⟩

private theorem lowerKindE_op_nq (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : modelRawTbl ℓ Pt (keyIndSpec S) MP o = none)
    (a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.op o a) = false) :
    lowerKindE S ℓ MP w hw (.op o a) =
      .bind (lowerKindE S ℓ MP w hw a)
        (.ret (pureifyExpr (.op o (.var .zero)) (exprOps_op_var_of_untabled (S := S) o ho))) := by
  have heq : Comp.inlR
      (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
        (.op o a)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ a)) (.ret (.op o (.var .zero))) := by
    dsimp only [liftE, guardQ]
    simp only [ho, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]; rfl
  dsimp only [lowerKindE]
  exact (pureifyComp_eq_of_eq heq _
    ⟨compOps_isPure_liftE_kind S ℓ MP w hw a, exprOps_op_var_of_untabled (S := S) o ho⟩).trans rfl

private theorem keok_anyB_nq {w cap : ℕ} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (K M : ℕ)
    {el : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list a)}
    {ep : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) .bool}
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.anyB K el ep) = false)
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ} (hK : Fits w K)
    (hl : KEOK S ℓ w cap MP hWin qc Q_dom P el
      (fun ρ l => (l.take K).length ≤ M ∧ ∀ x ∈ l.take K, ElemOK ρ x) Bl)
    (hp : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) ep (fun _ _ => True) Bp) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.anyB K el ep) (fun _ _ => True) (Bl + M * Bp) := by
  unfold KEOK
  rw [lowerKindE_anyB_nq S ℓ MP w (hwPos hWin) K el ep hq]
  have htail : KindOK w (aEnc ℓ Pt) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Q_dom
      (rkSiteD S ℓ Pt MP w (hwPos hWin) qc)
      (fun (ρ' : Env (.list a :: Γ)) => P (envTl ρ') ∧
        ((List.take K (envHd ρ')).length ≤ M ∧ ∀ x ∈ List.take K (envHd ρ'), ElemOK (envTl ρ') x))
      (.anyM K (.var .zero)
        ((lowerKindE S ℓ MP w (hwPos hWin) ep).renameM (liftRen (fun ⦃_⦄ v => .succ v))))
      (fun _ _ => True) (0 + M * Bp) :=
    KindOK.anyM (Bl := 0) (Bp := Bp) K M (.var .zero) _
      (ElemOK := fun ρ' x => ElemOK (envTl ρ') x) hK
      (fun ρ' ⟨_, hlen, hel⟩ _ => by
        rcases ρ' with _ | ⟨l, ρ⟩; exact ⟨trivial, le_rfl, hlen, hel⟩)
      (hp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) (fun ρ'' ⟨⟨hP, _⟩, hel⟩ hρ'' => by
        rcases ρ'' with _ | ⟨x, _ | ⟨l, ρ⟩⟩
        exact ⟨.cons x ρ, ⟨hP, hel⟩, ⟨hρ''.1, hρ''.2.2⟩,
          fun _ v => by cases v <;> rfl, fun _ h => h⟩))
  exact (hl.bind htail).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem keok_op_nq {w cap : ℕ} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : modelRawTbl ℓ Pt (keyIndSpec S) MP o = none)
    {a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o)}
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.op o a) = false)
    {P : Env Γ → Prop}
    {Qa : Env Γ → ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o).denote → Prop}
    {Q : Env Γ → ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cod o).denote → Prop}
    {Ba Bop : ℕ} (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a Qa Ba)
    (hop : ∀ ρ x, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Qa ρ x → ValFitsW w (aEnc ℓ Pt) _ x →
      let pe := pureifyExpr (.op o (.var .zero)) (exprOps_op_var_of_untabled (S := S) (Γ := Γ) o ho)
      exprFitsW w (aEnc ℓ Pt) pe (.cons x ρ) ∧
        Q ρ ((Expr.op o (.var .zero) :
          Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o :: Γ)
            _).eval (.cons x ρ)) ∧
        exprWork (rkPureOpW ℓ Pt w) pe (.cons x ρ) ≤ Bop) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.op o a) Q (Ba + Bop) := by
  unfold KEOK
  rw [lowerKindE_op_nq S ℓ MP w (hwPos hWin) o ho a hq]
  refine ha.bind (KindOK.ret _ _ _
    (fun ρ' ⟨hP, hqa⟩ hρ' => by
      rcases ρ' with _ | ⟨x, ρ⟩; exact (hop ρ x hP hρ'.2 hqa hρ'.1).1)
    (fun ρ' ⟨hP, hqa⟩ hρ' => by
      rcases ρ' with _ | ⟨x, ρ⟩; rw [HaltedKindSimBase.pureifyExpr_eval]
      exact (hop ρ x hP hρ'.2 hqa hρ'.1).2.1)
    (fun ρ' ⟨hP, hqa⟩ hρ' => by
      rcases ρ' with _ | ⟨x, ρ⟩; exact (hop ρ x hP hρ'.2 hqa hρ'.1).2.2))

private theorem bhDrvInitiateIkOkE_keok {cap w : ℕ} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γe : List (Ty (e2eSig ℓ))} {Γ : List (Ty (atomicSig ℓ Pt))} {A B : Ty (e2eSig ℓ)}
    (r : ∀ ⦃t⦄, Var (liftCtx (Pt := Pt)
      (A.prod (B.prod CryptoVerification.E2E.Costed.bundleT) ::
        (e2eMirrorBaseTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S) :: Γe)) t → Var Γ t)
    (nPrins Lk Bk Lb Bb : ℕ) {P : Env Γ → Prop}
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) (hK : Fits w nPrins)
    (hFop : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (Lb + 31) / 32 + 5)))
    (hqryB : ∀ x : List UInt8, x.length ≤ Lb →
      qc.XQ (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x + 6 ≤ Bb ∧
        Q_dom (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x)
    (hqryK : ∀ x : List UInt8, x.length ≤ Lk →
      qc.XQ (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x + 6 ≤ Bk ∧
        Q_dom (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x)
    (hP : ∀ ρ, P ρ →
      (∀ x ∈ (ρ.get (r (.succ .zero))).1.1,
        List.length (α := UInt8) x.2 ≤ 2 ^ 14 ∧ List.length (α := UInt8) x.2 ≤ Lk) ∧
      List.length (α := UInt8) (ρ.get (r .zero)).2.2.1 ≤ Lb) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (Expr.renameM r (liftE2EExpr (Pt := Pt)
        (bhDrvInitiateIkOkE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
          (encT := MP.sp.encT) nPrins (.fst (.var (.succ .zero))) (.snd (.snd (.var .zero))))))
      (fun _ _ => True) (nPrins * (Bk + 900000) + (Bb + 840000)) := by
  have hsh : Expr.renameM r (liftE2EExpr (Pt := Pt)
      (bhDrvInitiateIkOkE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) nPrins (.fst (.var (.succ .zero))) (.snd (.snd (.var .zero))))) =
    .letE (.pair (.fst (.fst (.var (r (.succ .zero)))))
        (.pair (.fst (.snd (.snd (.var (r .zero)))))
          (.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (.inr (.inr (.inr (.inr .pow8)))) (.fst (.snd (.snd (.var (r .zero))))))))
      (.not (.anyB nPrins (.fst (.var .zero))
        (.and
          (.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (.inl (.inl (.pbytesEq 32 32)))
            (.pair (.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
                (.inr (.inr (.inr (.inr .pow8)))) (.snd (.var .zero)))
              (.snd (.snd (.var (.succ .zero))))))
          (.not (.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (.inl (.inl (.pbytesEq 32 32)))
            (.pair (.snd (.var .zero)) (.fst (.snd (.var (.succ .zero)))))))))) := rfl
  rw [hsh]
  refine KindOK.conseq (P := P) (Q := fun _ _ => True)
    (B := (0 + (0 + (0 + Bb + 836800))) + (0 + nPrins * (Bk + 900000))) ?_
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine KEOK.letE (hWin := hWin) (Ba := 0 + (0 + (0 + Bb + 836800)))
    (Bb := 0 + nPrins * (Bk + 900000))
    (KEOK.pair (hWin := hWin) (Ba := 0) (Bb := 0 + (0 + Bb + 836800))
      (Qa := fun ρ l => l = (ρ.get (r (.succ .zero))).1.1)
      (KEOK.struct _ rfl (fun _ _ => rfl))
      (KEOK.pair (hWin := hWin) (Ba := 0) (Bb := 0 + Bb + 836800)
        (Qa := fun ρ b => b = (ρ.get (r .zero)).2.2.1)
        (Qb := fun _ y => List.length (α := UInt8) y ≤ 32)
        (KEOK.struct _ rfl (fun _ _ => rfl))
        (KEOK.tabledOp hWin hℓ hcap _ (pow8_isSome MP) rfl _
          (Qa := fun ρ b => b = (ρ.get (r .zero)).2.2.1) (Ba := 0)
          (KEOK.struct _ rfl (fun _ _ => rfl))
          (fun ρ x hp hx => by subst hx; exact hqryB _ (hP ρ hp).2)
          (fun ρ x y _ _ _ _ _ hsat => by
            have hy0 : 9 * List.length (α := UInt8) y + 1 ≤ 2 ^ 17 :=
              (aEnc_pbytes_length ℓ Pt 32 y).symm.trans_le hsat.2
            have hT := takeK_facts (ℓ := ℓ) hWin (.cons x ρ) y hy0
            exact ⟨hT.1, List.length_take_le _ _, hT.2⟩)))) ?_
  refine KEOK.not (Qa := fun _ _ => True) ?_ (fun _ _ _ _ => trivial)
  refine KindOK.conseq (P := _) (Q := fun _ _ => True) (B := 0 + nPrins * (Bk + 900000)) ?_
    (fun _ h => h) (fun _ _ _ h => h) le_rfl
  refine keok_anyB_nq (hWin := hWin) nPrins nPrins (Bl := 0) (Bp := Bk + 900000)
    (ElemOK := fun ρ' x => x ∈ ((envTl ρ').get (r (.succ .zero))).1.1) rfl hK
    (KEOK.struct _ rfl fun ρ' hp => by
      rcases ρ' with _ | ⟨⟨l, b, c⟩, ρ⟩; obtain ⟨-, hl, -, -⟩ := hp
      change l = (ρ.get (r (.succ .zero))).1.1 at hl; subst hl
      exact ⟨List.length_take_le _ _, fun x hx => List.mem_of_mem_take hx⟩) ?_
  refine KindOK.conseq (Q := fun _ _ => True)
    (B := 0 + Bk + 836800 + 0 + 29987 + 29987) ?_ (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine KEOK.and (hWin := hWin) (Qa := fun _ _ => True) (Qb := fun _ _ => True) ?_ ?_
    (fun _ _ _ _ _ _ => trivial)
  · refine keok_op_nq _ rfl rfl
      (KEOK.pair (hWin := hWin) (Ba := 0 + Bk + 836800) (Bb := 0)
        (Qa := fun _ y => List.length (α := UInt8) y ≤ 32)
        (Qb := fun _ y => List.length (α := UInt8) y ≤ 32)
        (KEOK.tabledOp hWin hℓ hcap _ (pow8_isSome MP) rfl (.snd (.var .zero))
          (Qa := fun _ b => List.length (α := UInt8) b ≤ Lk) (Ba := 0)
          (KEOK.struct _ rfl fun ρ' hp => by
            rcases ρ' with _ | ⟨e, _ | ⟨⟨l, b, c⟩, ρ⟩⟩; exact ((hP ρ hp.1.1).1 e hp.2).2)
          (fun _ _ _ hx => hqryK _ hx)
          (fun ρ x y _ _ _ _ _ hsat => by
            have hy0 : 9 * List.length (α := UInt8) y + 1 ≤ 2 ^ 17 :=
              (aEnc_pbytes_length ℓ Pt 32 y).symm.trans_le hsat.2
            have hT := takeK_facts (ℓ := ℓ) hWin (.cons x ρ) y hy0
            exact ⟨hT.1, List.length_take_le _ _, hT.2⟩))
        (KEOK.struct _ rfl fun ρ' hp => by
          rcases ρ' with _ | ⟨e, _ | ⟨⟨l, b, c⟩, ρ⟩⟩; exact hp.1.2.2.2))
      (fun ρ x _ _ hx _ => by
        obtain ⟨x1, x2⟩ := x
        have hF : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (32 + 31) / 32 + 5)) :=
          fits_of_lt64 hWin (lt_of_le_of_lt (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left 16 hWin.2)) (by norm_num))
        have hE := eqOp_facts (ℓ := ℓ) hWin ρ x1 x2 32 (hx.1.trans (by norm_num)) hx.2 hF
        exact ⟨hE.1, trivial, hE.2⟩)
  · refine KEOK.not (Qa := fun _ _ => True)
      (KEOK.pure _ (by simp [ExprOps, IsPureE2EOp]) ?_ (fun _ _ _ => trivial) ?_)
      (fun _ _ _ _ => trivial)
    · intro ρ' hp _
      rcases ρ' with _ | ⟨e, _ | ⟨⟨l, b, c⟩, ρ⟩⟩
      obtain ⟨⟨hPρ, -, hb, -⟩, he⟩ := hp
      change b = (ρ.get (r .zero)).2.2.1 at hb; subst hb
      exact ⟨⟨trivial, trivial⟩, (eqOp_facts (ℓ := ℓ) hWin ρ e.2 _ Lb
        ((hP ρ hPρ).1 e he).1 (hP ρ hPρ).2 hFop).1.2⟩
    · intro ρ' hp _
      rcases ρ' with _ | ⟨e, _ | ⟨⟨l, b, c⟩, ρ⟩⟩
      obtain ⟨⟨hPρ, -, hb, -⟩, he⟩ := hp
      change b = (ρ.get (r .zero)).2.2.1 at hb; subst hb
      have h := pbytesEq_work_le hWin.1 e.2 (ρ.get (r .zero)).2.2.1 ((hP ρ hPρ).1 e he).1
      show exprWork (rkPureOpW ℓ Pt w)
        (Expr.op (O := atomicPureOps ℓ Pt) (.pbytesEq 32 32)
          (.pair (.snd (.var .zero)) (.fst (.snd (.var (.succ .zero)))))) _ ≤ _
      simp only [exprWork, Nat.zero_add]; exact h

private theorem bhDrvAcceptIkOkE_keok {cap w : ℕ} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γe : List (Ty (e2eSig ℓ))} {Γ : List (Ty (atomicSig ℓ Pt))}
    (r : ∀ ⦃t⦄, Var (liftCtx (Pt := Pt)
      (CryptoVerification.E2E.Costed.hdrT ::
        (e2eMirrorBaseTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S) :: Γe)) t → Var Γ t)
    (nPrins Lh : ℕ) {P : Env Γ → Prop} (hK : Fits w nPrins)
    (hFop : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (Lh + 31) / 32 + 5)))
    (hP : ∀ ρ, P ρ →
      (∀ x ∈ (ρ.get (r (.succ .zero))).1.1, List.length (α := UInt8) x.2 ≤ 2 ^ 14) ∧
      List.length (α := UInt8) (ρ.get (r .zero)).1 ≤ Lh) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (Expr.renameM r (liftE2EExpr (Pt := Pt)
        (bhDrvAcceptIkOkE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
          (encT := MP.sp.encT) nPrins (.fst (.var (.succ .zero))) (.var .zero))))
      (fun _ _ => True) (30000 * nPrins) := by
  have hsh : Expr.renameM r (liftE2EExpr (Pt := Pt)
      (bhDrvAcceptIkOkE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) nPrins (.fst (.var (.succ .zero))) (.var .zero))) =
    .letE (.pair (.fst (.fst (.var (r (.succ .zero))))) (.fst (.var (r .zero))))
      (.anyB nPrins (.fst (.var .zero))
        (.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (.inl (.inl (.pbytesEq 32 32)))
          (.pair (.snd (.var .zero)) (.snd (.var (.succ .zero)))))) := rfl
  rw [hsh]
  refine KEOK.pure _ (by simp [ExprOps, IsPureE2EOp]) ?_ (fun _ _ _ => trivial) ?_
  · intro ρ hp _
    obtain ⟨hpr, hh⟩ := hP ρ hp
    refine ⟨⟨trivial, trivial⟩, hK, trivial, fun x hx => ⟨⟨trivial, trivial⟩, trivial, ?_⟩⟩
    exact (eqOp_facts (ℓ := ℓ) hWin ρ x.2 _ Lh (hpr x (List.mem_of_mem_take hx)) hh hFop).1.2.2
  · intro ρ hp _
    obtain ⟨hpr, -⟩ := hP ρ hp
    have hw := loopX_le_mul_mem nPrins 29987 (ρ.get (r (.succ .zero))).1.1
      (fun x hx => pbytesEq_work_le hWin.1 x.2 (ρ.get (r .zero)).1 (hpr x hx))
    simp only [pureifyExpr, exprUnInl, exprWork, Expr.eval, Env.get, Nat.zero_add]
    exact hw.trans (by omega)

private theorem bits_le32_div {m : ℕ} (hm : m ≤ 2 ^ 32) : bits m / 256 = 0 := by
  have h1 := bits_mono hm
  have h32 : bits (2 ^ 32) = 33 := by decide
  omega

private theorem finEq_ioW {N : ℕ} (hN : N ≤ 2 ^ 32) (a : Fin N × Fin N) :
    (atomicPureOps ℓ Pt).ioW (.finEq N) a = 4 := by
  obtain ⟨x, y⟩ := a
  change (1 + (bits x.val / 256 + 1) + (bits y.val / 256 + 1)) + 1 = 4
  rw [bits_le32_div (Nat.le_of_lt (lt_of_lt_of_le x.isLt hN)),
      bits_le32_div (Nat.le_of_lt (lt_of_lt_of_le y.isLt hN))]

private theorem finVal_ioW {N : ℕ} (hN : N ≤ 2 ^ 32) (a : Fin N) :
    (atomicPureOps ℓ Pt).ioW (.finVal N) a = 2 := by
  change (bits a.val / 256 + 1) + (bits a.val / 256 + 1) = 2
  rw [bits_le32_div (Nat.le_of_lt (lt_of_lt_of_le a.isLt hN))]

private theorem pu32ToNat_ioW (a : UInt32) :
    (atomicPureOps ℓ Pt).ioW .pu32ToNat a = 2 := by
  change 1 + (bits a.toNat / 256 + 1) = 2
  rw [bits_le32_div (Nat.le_of_lt a.toNat_lt)]

private theorem fits_io_le4 {w k : ℕ} (hWin : RAMWordWindow w) (hk : k ≤ 4) :
    Fits w (16 * w * (k + 1)) := by
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hWin.2) (Nat.add_le_add_right hk 1)
  exact fits_of_lt64 hWin (by omega)

private theorem bhNoOpkResp_keok {cap w : ℕ} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γe : List (Ty (e2eSig ℓ))} {Γ : List (Ty (atomicSig ℓ Pt))}
    (r : ∀ ⦃t⦄, Var (liftCtx (Pt := Pt)
      (CryptoVerification.E2E.Costed.FinT S.N_id ::
        (e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S) :: Γe)) t → Var Γ t)
    (nInst : ℕ) {P : Env Γ → Prop} (hK : Fits w nInst) (hN : S.N_id ≤ 2 ^ 32) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (Expr.renameM r (liftE2EExpr (Pt := Pt)
        (.not (bhNoOpkRespPromotedE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) nInst
          (drvInstMeta (.fst (.var (.succ .zero)))) (.var .zero)))))
      (fun _ _ => True) (9600 * nInst) := by
  have hsh : Expr.renameM r (liftE2EExpr (Pt := Pt)
      (.not (bhNoOpkRespPromotedE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) nInst
        (drvInstMeta (.fst (.var (.succ .zero)))) (.var .zero)))) =
    .not (.letE (.pair (.fst (.snd (.snd (.snd (.snd (.fst (.var (r (.succ .zero)))))))))
        (.var (r .zero)))
      (.anyB nInst (.fst (.var .zero))
        (.and (.caseOpt (.fst (.snd (.snd (.var .zero)))) (.bool false)
            (.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
              (.inl (.inl (.finEq S.N_id)))
              (.pair (.var .zero) (.snd (.var (.succ (.succ .zero)))))))
          (.caseOpt (.snd (.snd (.snd (.snd (.var .zero))))) (.bool true) (.bool false))))) := rfl
  rw [hsh]
  refine KEOK.pure _ (by simp [ExprOps, IsPureE2EOp]) ?_ (fun _ _ _ => trivial) ?_
  · intro ρ _ _
    simp only [pureifyExpr, exprUnInl, exprFitsW, Expr.eval, Env.get]
    refine ⟨⟨trivial, trivial⟩, hK, trivial, fun x _ => ⟨⟨trivial, ?_⟩, trivial, ?_⟩⟩
    · cases x.2.2.1 with
      | none => trivial
      | some v => exact ⟨⟨trivial, trivial⟩, trivial, by rw [finEq_ioW hN]; exact fits_io_le4 hWin le_rfl⟩
    · cases x.2.2.2.2 <;> trivial
  · intro ρ _ _
    simp only [pureifyExpr, exprUnInl, exprWork, Expr.eval, Env.get, Nat.zero_add, Nat.add_zero]
    refine (loopX_le_mul_mem nInst 9600 _ fun x _ => ?_).trans_eq (Nat.mul_comm _ _)
    have hB : Option.elim x.2.2.2.2 0 (fun _ => 0) = 0 := by cases x.2.2.2.2 <;> rfl
    rw [hB, Nat.add_zero]
    cases x.2.2.1 with
    | none => exact Nat.zero_le _
    | some v =>
        change 1600 * 2 + 1600 * (atomicPureOps ℓ Pt).ioW (.finEq S.N_id) _ ≤ 9600
        rw [finEq_ioW hN]

private theorem bhOpkResp_keok {cap w : ℕ} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γe : List (Ty (e2eSig ℓ))} {Γ : List (Ty (atomicSig ℓ Pt))}
    (r : ∀ ⦃t⦄, Var (liftCtx (Pt := Pt)
      ((CryptoVerification.E2E.Costed.FinT S.N_id).prod
        ((CryptoVerification.E2E.Costed.FinT S.N_recv).prod
          ((CryptoVerification.E2E.Costed.FinT S.N_opk).prod CryptoVerification.E2E.Costed.hdrT)) ::
        (e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S) :: Γe)) t → Var Γ t)
    (nInst : ℕ) {P : Env Γ → Prop} (hK : Fits w nInst)
    (hNid : S.N_id ≤ 2 ^ 32) (hNrecv : S.N_recv ≤ 2 ^ 32) (hNopk : S.N_opk ≤ 2 ^ 32) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (Expr.renameM r (liftE2EExpr (Pt := Pt)
        (.not (bhOpkRespPromotedE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) nInst
          (drvInstMeta (.fst (.var (.succ .zero))))
          (.fst (.var .zero)) (.fst (.snd (.var .zero))) (.fst (.snd (.snd (.var .zero))))))))
      (fun _ _ => True) (73600 * nInst + 4800) := by
  have hsh : Expr.renameM r (liftE2EExpr (Pt := Pt)
      (.not (bhOpkRespPromotedE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) nInst
        (drvInstMeta (.fst (.var (.succ .zero))))
        (.fst (.var .zero)) (.fst (.snd (.var .zero))) (.fst (.snd (.snd (.var .zero))))))) =
    .not (.letE
      (.pair (.fst (.snd (.snd (.snd (.snd (.fst (.var (r (.succ .zero)))))))))
        (.pair (.fst (.var (r .zero)))
          (.pair (.fst (.snd (.var (r .zero))))
            (.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
              (.inl (.inl (.finVal S.N_opk))) (.fst (.snd (.snd (.var (r .zero)))))))))
      (.anyB nInst (.fst (.var .zero))
        (.and
          (.and
            (.caseOpt (.fst (.snd (.snd (.var .zero)))) (.bool false)
              (.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
                (.inl (.inl (.finEq S.N_id)))
                (.pair (.var .zero) (.fst (.snd (.var (.succ (.succ .zero))))))))
            (.caseOpt (.fst (.snd (.snd (.snd (.var .zero))))) (.bool false)
              (.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
                (.inl (.inl (.finEq S.N_recv)))
                (.pair (.var .zero) (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))))
          (.caseOpt (.snd (.snd (.snd (.snd (.var .zero))))) (.bool false)
            (.eqN (.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
                (.inl (.inl .pu32ToNat)) (.var .zero))
              (.snd (.snd (.snd (.var (.succ (.succ .zero))))))))))) := rfl
  rw [hsh]
  refine KEOK.pure _ (by simp [ExprOps, IsPureE2EOp]) ?_ (fun _ _ _ => trivial) ?_
  · intro ρ _ _
    have hFinFit : ∀ a : Fin S.N_opk, Fits w a.val := fun a =>
      fits_of_lt64 hWin (lt_of_lt_of_le (lt_of_lt_of_le a.isLt hNopk) (by norm_num))
    have hU32Fit : ∀ a : UInt32, Fits w a.toNat := fun a =>
      fits_of_lt64 hWin (lt_of_lt_of_le a.toNat_lt (by norm_num))
    simp only [pureifyExpr, exprUnInl, exprFitsW, Expr.eval, Env.get]
    refine ⟨⟨trivial, trivial, trivial, trivial, hFinFit _, by rw [finVal_ioW hNopk]; exact fits_io_le4 hWin (by omega)⟩,
      hK, trivial, fun x _ => ⟨⟨⟨trivial, ?_⟩, trivial, ?_⟩, trivial, ?_⟩⟩
    · cases x.2.2.1 with
      | none => trivial
      | some v => exact ⟨⟨trivial, trivial⟩, trivial, by rw [finEq_ioW hNid]; exact fits_io_le4 hWin le_rfl⟩
    · cases x.2.2.2.1 with
      | none => trivial
      | some v => exact ⟨⟨trivial, trivial⟩, trivial, by rw [finEq_ioW hNrecv]; exact fits_io_le4 hWin le_rfl⟩
    · cases x.2.2.2.2 with
      | none => trivial
      | some v => exact ⟨⟨trivial, hU32Fit _, by rw [pu32ToNat_ioW]; exact fits_io_le4 hWin (by omega)⟩, trivial⟩
  · intro ρ _ _
    simp only [pureifyExpr, exprUnInl, exprWork, Expr.eval, Env.get, Nat.zero_add, Nat.add_zero]
    have hfv : rkPureOpW ℓ Pt w (.finVal S.N_opk) (ρ.get (r .zero)).2.2.1 = 4800 := by
      change 1600 * 1 + 1600 * (atomicPureOps ℓ Pt).ioW (.finVal S.N_opk) _ = 4800
      rw [finVal_ioW hNopk]
    have hloop := loopX_le_mul_mem nInst 73600 (ρ.get (r (.succ .zero))).1.2.2.2.2.1
      (f := fun x =>
        ((Option.elim x.2.2.1 0 fun v =>
            rkPureOpW ℓ Pt w (.finEq S.N_id) (v, (ρ.get (r .zero)).1)) +
          Option.elim x.2.2.2.1 0 fun v =>
            rkPureOpW ℓ Pt w (.finEq S.N_recv) (v, (ρ.get (r .zero)).2.1)) +
        Option.elim x.2.2.2.2 0 fun v => rkPureOpW ℓ Pt w .pu32ToNat v) fun x _ => by
      have h1 : Option.elim x.2.2.1 0 (fun v => rkPureOpW ℓ Pt w (.finEq S.N_id) (v, (ρ.get (r .zero)).1)) ≤ 9600 := by
        cases x.2.2.1 with
        | none => exact Nat.zero_le _
        | some v => change 1600 * 2 + 1600 * (atomicPureOps ℓ Pt).ioW (.finEq S.N_id) _ ≤ 9600; rw [finEq_ioW hNid]
      have h2 : Option.elim x.2.2.2.1 0 (fun v => rkPureOpW ℓ Pt w (.finEq S.N_recv) (v, (ρ.get (r .zero)).2.1)) ≤ 9600 := by
        cases x.2.2.2.1 with
        | none => exact Nat.zero_le _
        | some v => change 1600 * 2 + 1600 * (atomicPureOps ℓ Pt).ioW (.finEq S.N_recv) _ ≤ 9600; rw [finEq_ioW hNrecv]
      have h3 : Option.elim x.2.2.2.2 0 (fun v => rkPureOpW ℓ Pt w .pu32ToNat v) ≤ 54400 := by
        cases x.2.2.2.2 with
        | none => exact Nat.zero_le _
        | some v => change 1600 * 32 + 1600 * (atomicPureOps ℓ Pt).ioW .pu32ToNat _ ≤ 54400; rw [pu32ToNat_ioW]
      omega
    exact (Nat.add_le_add hfv.le hloop).trans (by omega)

end KiArms

/-! ## §2. `kiQueryOk_kindOK_dec` (Split `hAcc` / `hNotAcc`, Zero Heartbeat Raises) -/

section KiQueryOk

macro "kle" : tactic => `(tactic| ((try simp only [Nat.mul_add, Nat.add_mul]); omega))
macro "kstruct'" : tactic => `(tactic| (refine KEOK.struct _ ?_ ?_ <;>
  first | rfl | (intros; rfl) | (intros; trivial) | simp only [isStruct, Bool.and_self, *]))

private theorem acceptOPK_ikAPk_le {S : Setup} {N : ℕ} {k j o} {hdr : HandshakeHdr}
    (hN : (BitCodec.encode (KeyIndQuery.acceptOPK (S := S) k j o hdr)).length ≤ N) :
    hdr.ikAPk.length ≤ N := by
  have h' : (BitCodec.encode (6 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
      BitCodec.encode o ++ (BitCodec.encode hdr.ikAPk ++ BitCodec.encode hdr.ekAPk ++
        BitCodec.encode hdr.spkId ++ BitCodec.encode hdr.opkId? ++ BitCodec.encode hdr.pqspkId ++
        BitCodec.encode hdr.kemCt)).length ≤ N := hN
  simp only [List.length_append, bytes_encode_length hdr.ikAPk] at h'; omega

private theorem acceptNoOPK_ikAPk_le {S : Setup} {N : ℕ} {k j l} {hdr : HandshakeHdr}
    (hN : (BitCodec.encode (KeyIndQuery.acceptNoOPK (S := S) k j l hdr)).length ≤ N) :
    hdr.ikAPk.length ≤ N := by
  have h' : (BitCodec.encode (7 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
      BitCodec.encode l ++ (BitCodec.encode hdr.ikAPk ++ BitCodec.encode hdr.ekAPk ++
        BitCodec.encode hdr.spkId ++ BitCodec.encode hdr.opkId? ++ BitCodec.encode hdr.pqspkId ++
        BitCodec.encode hdr.kemCt)).length ≤ N := hN
  simp only [List.length_append, bytes_encode_length hdr.ikAPk] at h'; omega

private theorem initiateOPK_ikB_le' {S : Setup} {N : ℕ} {u i} {bnd : PreKeyBundleInput}
    (hN : (BitCodec.encode (KeyIndQuery.initiateOPK (S := S) u i bnd)).length ≤ N) :
    9 * bnd.ikB.length + 1 ≤ N := by
  have h' : (BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
      (BitCodec.encode bnd.ikB ++ BitCodec.encode bnd.spkId ++ BitCodec.encode bnd.spkB ++
        BitCodec.encode bnd.spkSig ++ BitCodec.encode bnd.opkB? ++ BitCodec.encode bnd.pqspkId ++
        BitCodec.encode bnd.pqspkB ++ BitCodec.encode bnd.pqspkSig)).length ≤ N := hN
  simp only [List.length_append, bytes_encode_length bnd.ikB] at h'; omega

private theorem initiateNoOPK_ikB_le' {S : Setup} {N : ℕ} {u i} {bnd : PreKeyBundleInput}
    (hN : (BitCodec.encode (KeyIndQuery.initiateNoOPK (S := S) u i bnd)).length ≤ N) :
    9 * bnd.ikB.length + 1 ≤ N := by
  have h' : (BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
      (BitCodec.encode bnd.ikB ++ BitCodec.encode bnd.spkId ++ BitCodec.encode bnd.spkB ++
        BitCodec.encode bnd.spkSig ++ BitCodec.encode bnd.opkB? ++ BitCodec.encode bnd.pqspkId ++
        BitCodec.encode bnd.pqspkB ++ BitCodec.encode bnd.pqspkSig)).length ≤ N := hN
  simp only [List.length_append, bytes_encode_length bnd.ikB] at h'; omega

private theorem ini_len {S : Setup} {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {a0 : Ty (e2eSig ℓ)} {N Nb : ℕ}
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (q : (liftTy (Pt := Pt) (a0.prod (CryptoVerification.E2E.Costed.keyIndQT S))).denote) {u : _}
    (hs : some u = (liftE2EExpr (Pt := Pt) (kqAsInitiateOPK? (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT)
      (Expr.var (Γ := a0.prod (CryptoVerification.E2E.Costed.keyIndQT S) :: Γ) .zero).snd)).eval (.cons q ρ))
    (hk : (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) q.2)).length ≤ N) (hNb : N ≤ 9 * Nb + 1) :
    List.length (α := UInt8) u.2.2.1 ≤ Nb := by
  rcases q with ⟨_, y⟩
  rcases y with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨a, i, bnd⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ |
    _ | _ | ⟨⟩ | _ | _ | _ | ⟨_, _⟩
  all_goals first
    | exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
    | (obtain rfl := Option.some.inj (hs.trans (show _ = some (a, (i, bnd)) from rfl))
       have h9 : 9 * List.length (α := UInt8) bnd.1 + 1 ≤ N := initiateOPK_ikB_le' hk
       dsimp only; omega)

private theorem ini2_len {S : Setup} {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {a0 : Ty (e2eSig ℓ)} {N Nb : ℕ}
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (q : (liftTy (Pt := Pt) (a0.prod (CryptoVerification.E2E.Costed.keyIndQT S))).denote) {u : _}
    (hs : some u = (liftE2EExpr (Pt := Pt) (kqAsInitiateNoOPK? (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT)
      (Expr.var (Γ := a0.prod (CryptoVerification.E2E.Costed.keyIndQT S) :: Γ) .zero).snd)).eval (.cons q ρ))
    (hk : (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) q.2)).length ≤ N) (hNb : N ≤ 9 * Nb + 1) :
    List.length (α := UInt8) u.2.2.1 ≤ Nb := by
  rcases q with ⟨_, y⟩
  rcases y with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨a, i, bnd⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ |
    _ | _ | ⟨⟩ | _ | _ | _ | ⟨_, _⟩
  all_goals first
    | exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
    | (obtain rfl := Option.some.inj (hs.trans (show _ = some (a, (i, bnd)) from rfl))
       have h9 : 9 * List.length (α := UInt8) bnd.1 + 1 ≤ N := initiateNoOPK_ikB_le' hk
       dsimp only; omega)

private theorem acc_len {S : Setup} {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {a0 : Ty (e2eSig ℓ)} {N : ℕ}
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (q : (liftTy (Pt := Pt) (a0.prod (CryptoVerification.E2E.Costed.keyIndQT S))).denote) {u : _}
    (hs : some u = (liftE2EExpr (Pt := Pt) (kqAcceptHdr? (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT)
      (Expr.var (Γ := a0.prod (CryptoVerification.E2E.Costed.keyIndQT S) :: Γ) .zero).snd)).eval (.cons q ρ))
    (hk : (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) q.2)).length ≤ N) :
    List.length (α := UInt8) u.1 ≤ N := by
  rcases q with ⟨_, y⟩
  rcases y with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩ |
    _ | _ | ⟨⟩ | _ | _ | _
  · exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
  · exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
  · exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
  · exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
  · exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
  · exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
  · obtain rfl := Option.some.inj (hs.trans (show _ = some hd from rfl)); exact acceptOPK_ikAPk_le hk
  · obtain rfl := Option.some.inj (hs.trans (show _ = some hd from rfl)); exact acceptNoOPK_ikAPk_le hk
  · exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
  · exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
  · exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
  · exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
  · exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
  · exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)

private theorem val_of_acceptOPK {S : Setup} {ℓ : ℕ} {Pt : Type}
    (x : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote) {u j o hdr}
    (h : keyIndQdec (ℓ := ℓ) (Pt := Pt) x = .acceptOPK u j o hdr) :
    x = .inr (.inr (.inr (.inr (.inr (.inr (.inl (u, (j, (o, _root_.ReductionDsl.hdrV hdr))))))))) := by
  rcases x with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ |
    _ | _ | ⟨⟩ | _ | _ | _ | ⟨_, _⟩
  all_goals first
    | (simp only [keyIndQdec, KeyIndQuery.acceptOPK.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
    | (simp [keyIndQdec] at h)

private theorem acceptOPK_of_some {S : Setup} {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {a0 : Ty (e2eSig ℓ)}
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (q : (liftTy (Pt := Pt) (a0.prod (CryptoVerification.E2E.Costed.keyIndQT S))).denote) {u : _}
    (hs : some u = (liftE2EExpr (Pt := Pt) (kqAsAcceptOPK? (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT)
      (Expr.var (Γ := a0.prod (CryptoVerification.E2E.Costed.keyIndQT S) :: Γ) .zero).snd)).eval (.cons q ρ)) :
    ∃ a j o hdr, keyIndQdec (ℓ := ℓ) (Pt := Pt) q.2 = .acceptOPK a j o hdr := by
  rcases q with ⟨_, y⟩
  rcases y with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨a, j, o, hd⟩ | ⟨_, _, _, _⟩ |
    _ | _ | ⟨⟩ | _ | _ | _ | ⟨_, _⟩
  all_goals first
    | exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
    | exact ⟨a, j, o, _root_.ReductionDsl.hdrOfV hd, rfl⟩

private theorem kiQueryOk_acc {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (b : QueryBudget) (qStart : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (hσ : isStruct σE = true) (hk : isStruct kqE = true)
    {P : Env Γ → Prop} (Lk Bk N Bb : ℕ)
    (hK : Fits w b.q_total) (hKi : Fits w (min qStart (min b.q_total S.N_send_tot)))
    (hNid : S.N_id ≤ 2 ^ 32) (hNrecv : S.N_recv ≤ 2 ^ 32) (hNopk : S.N_opk ≤ 2 ^ 32)
    (hFop : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (N + 31) / 32 + 5)))
    (hPk : ∀ ρ, P ρ → ∀ x ∈ (σE.eval ρ).1.1,
      List.length (α := UInt8) x.2 ≤ 2 ^ 14 ∧ List.length (α := UInt8) x.2 ≤ Lk)
    (hPq : ∀ ρ, P ρ → (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) (kqE.eval ρ))).length ≤ N) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ => P ρ ∧ ∃ a j o hdr, keyIndQdec (ℓ := ℓ) (Pt := Pt) (kqE.eval ρ) = .acceptOPK a j o hdr)
      (kiQueryOkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) b qStart σE kqE)
      (fun _ _ => True)
      (b.q_total * (Bk + 900000) + (Bb + 840000) +
        9600 * min qStart (min b.q_total S.N_send_tot)) := by
  have hmin_le : min qStart (min b.q_total S.N_send_tot) ≤ b.q_total :=
    le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  refine KEOK.mono (KEOK.letEq (Ba := 0)
    (Bb := 0 + (30000 * b.q_total + (73600 * min qStart (min b.q_total S.N_send_tot) + 4800)))
    (by kstruct') ?_) (by
      have h1 : 900000 * b.q_total ≤ b.q_total * (Bk + 900000) := by
        rw [Nat.mul_add, Nat.mul_comm 900000 b.q_total]; exact Nat.le_add_left _ _
      omega)
  refine KEOK.letEq (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0)
    (Bb := 30000 * b.q_total + (73600 * min qStart (min b.q_total S.N_send_tot) + 4800))
    (by kstruct') ?_
  refine KEOK.and (S := S) (Pt := Pt) (hWin := hWin) (Ba := 30000 * b.q_total)
    (Bb := 73600 * min qStart (min b.q_total S.N_send_tot) + 4800)
    (Qa := fun _ _ => True) (Qb := fun _ _ => True) ?_ ?_ (fun _ _ _ _ _ _ => trivial)
  · refine KEOK.mono (KEOK.letEq (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0)
      (Bb := 0 + 30000 * b.q_total) (by kstruct') ?_) (by kle)
    refine KEOK.mono (KEOK.iteEq (S := S) (Pt := Pt) (hWin := hWin) (Bc := 0)
      (Bbody := 30000 * b.q_total) rfl (by kstruct') (KEOK.mono (by kstruct') (Nat.zero_le _)) ?_) (by kle)
    refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
      (Bbody := 30000 * b.q_total) (by kstruct') ?_ ?_) (by kle)
    · refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
        (Bbody := 30000 * b.q_total) (by kstruct') ?_ ?_) (by kle)
      · refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
          (Bbody := 30000 * b.q_total) (by kstruct') (KEOK.mono (by kstruct') (Nat.zero_le _)) ?_) (by kle)
        try simp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v_def,
          Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_step_wk,
          Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_refl_wk]
        refine bhDrvAcceptIkOkE_keok (Γe := [(e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S),
          (e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)]) _ b.q_total N hK hFop ?_
        intro ρ' h
        rcases ρ' with _ | ⟨u, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
        simp only [envHd_cons, envTl_cons] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hP, _⟩, h1⟩, h2⟩, h3⟩, -⟩, -⟩, -⟩, hs⟩ := h
        have hq : dq.2 = kqE.eval ρ := by subst h3 h2 h1; rfl
        have hσ1 : dq.1.1 = (σE.eval ρ).1.1 := by subst h3 h2 h1; rfl
        refine ⟨by show ∀ y ∈ dq.1.1, _; rw [hσ1]; exact fun y hy => (hPk _ hP y hy).1, ?_⟩
        refine acc_len (Γ := [(e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S),
          (e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)])
          (.cons p (.cons x .nil)) dq (hs.trans (Expr.renameM_eval _ ?_)) (hq ▸ hPq _ hP)
        intro _ v; cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v
      · refine KEOK.vacuous _ _ _ fun ρ' h => ?_
        rcases ρ' with _ | ⟨u, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
        simp only [envHd_cons, envTl_cons] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨_, a, j, o, hdr, hacc⟩, h1⟩, h2⟩, h3⟩, -⟩, -⟩, hs⟩ := h
        subst h3 h2 h1; have hx := val_of_acceptOPK _ hacc
        simp only [kqAsInitiateNoOPK?, kqR5, kqR4, kqR3, kqR2, kqR1, optSumLeft?, optSumRight?,
          sumRight?, liftE2EExpr, Expr.renameM, Expr.eval, hx] at hs
        exact absurd hs (Option.some_ne_none _)
    · refine KEOK.vacuous _ _ _ fun ρ' h => ?_
      rcases ρ' with _ | ⟨u, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
      simp only [envHd_cons, envTl_cons] at h
      obtain ⟨⟨⟨⟨⟨⟨_, a, j, o, hdr, hacc⟩, h1⟩, h2⟩, h3⟩, -⟩, hs⟩ := h
      subst h3 h2 h1; have hx := val_of_acceptOPK _ hacc
      simp only [kqAsInitiateOPK?, kqR4, kqR3, kqR2, kqR1, optSumLeft?, optSumRight?, sumRight?,
        liftE2EExpr, Expr.renameM, Expr.eval, hx] at hs
      exact absurd hs (Option.some_ne_none _)
  · refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
      (Bbody := 73600 * min qStart (min b.q_total S.N_send_tot) + 4800) (by kstruct') ?_ ?_) (by kle)
    · refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
        (Bbody := 73600 * min qStart (min b.q_total S.N_send_tot) + 4800) (by kstruct')
        (KEOK.mono (by kstruct') (Nat.zero_le _)) ?_) (by kle)
      try simp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v_def,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_step_wk,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_refl_wk]
      exact bhOpkResp_keok (Γe := [(e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)])
        _ _ hKi hNid hNrecv hNopk
    · refine KEOK.vacuous _ _ _ fun ρ' h => ?_
      rcases ρ' with _ | ⟨u, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩
      simp only [envHd_cons, envTl_cons] at h
      obtain ⟨⟨⟨⟨_, a, j, o, hdr, hacc⟩, h1⟩, h2⟩, hs⟩ := h
      subst h2 h1; have hx := val_of_acceptOPK _ hacc
      simp only [kqAsCorruptIK?, kqR1, optSumLeft?, sumRight?, liftE2EExpr, Expr.renameM,
        Expr.eval, hx] at hs
      exact absurd hs (Option.some_ne_none _)

private theorem kiQueryOk_notAcc {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (b : QueryBudget) (qStart : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (hσ : isStruct σE = true) (hk : isStruct kqE = true)
    {P : Env Γ → Prop} (Lk Bk N Nb Bb : ℕ) (hNb : N ≤ 9 * Nb + 1) (hNbN : Nb ≤ N)
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) (hK : Fits w b.q_total)
    (hKi : Fits w (min qStart (min b.q_total S.N_send_tot))) (hNid : S.N_id ≤ 2 ^ 32)
    (hFop : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (N + 31) / 32 + 5)))
    (hqryB : ∀ x : List UInt8, x.length ≤ Nb →
      qc.XQ (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x + 6 ≤ Bb ∧
        Q_dom (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x)
    (hqryK : ∀ x : List UInt8, x.length ≤ Lk →
      qc.XQ (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x + 6 ≤ Bk ∧
        Q_dom (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x)
    (hPk : ∀ ρ, P ρ → ∀ x ∈ (σE.eval ρ).1.1,
      List.length (α := UInt8) x.2 ≤ 2 ^ 14 ∧ List.length (α := UInt8) x.2 ≤ Lk)
    (hPq : ∀ ρ, P ρ → (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) (kqE.eval ρ))).length ≤ N) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ => P ρ ∧ ¬ ∃ a j o hdr, keyIndQdec (ℓ := ℓ) (Pt := Pt) (kqE.eval ρ) = .acceptOPK a j o hdr)
      (kiQueryOkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) b qStart σE kqE)
      (fun _ _ => True)
      (b.q_total * (Bk + 900000) + (Bb + 840000) +
        9600 * min qStart (min b.q_total S.N_send_tot)) := by
  have hFopB : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (Nb + 31) / 32 + 5)) :=
    fits_mono hFop (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _) _))
  refine KEOK.mono (KEOK.letEq (Ba := 0)
    (Bb := 0 + ((b.q_total * (Bk + 900000) + (Bb + 840000)) +
      9600 * min qStart (min b.q_total S.N_send_tot))) (by kstruct') ?_) (by kle)
  refine KEOK.letEq (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0)
    (Bb := (b.q_total * (Bk + 900000) + (Bb + 840000)) +
      9600 * min qStart (min b.q_total S.N_send_tot)) (by kstruct') ?_
  refine KEOK.and (S := S) (Pt := Pt) (hWin := hWin)
    (Ba := b.q_total * (Bk + 900000) + (Bb + 840000))
    (Bb := 9600 * min qStart (min b.q_total S.N_send_tot))
    (Qa := fun _ _ => True) (Qb := fun _ _ => True) ?_ ?_ (fun _ _ _ _ _ _ => trivial)
  · refine KEOK.mono (KEOK.letEq (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0)
      (Bb := 0 + (b.q_total * (Bk + 900000) + (Bb + 840000))) (by kstruct') ?_) (by kle)
    refine KEOK.mono (KEOK.iteEq (S := S) (Pt := Pt) (hWin := hWin) (Bc := 0)
      (Bbody := b.q_total * (Bk + 900000) + (Bb + 840000)) rfl (by kstruct')
      (KEOK.mono (by kstruct') (Nat.zero_le _)) ?_) (by kle)
    refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
      (Bbody := b.q_total * (Bk + 900000) + (Bb + 840000)) (by kstruct') ?_ ?_) (by kle)
    · refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
        (Bbody := b.q_total * (Bk + 900000) + (Bb + 840000)) (by kstruct') ?_ ?_) (by kle)
      · refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
          (Bbody := 30000 * b.q_total) (by kstruct') (KEOK.mono (by kstruct') (Nat.zero_le _)) ?_) (by kle)
        try simp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v_def,
          Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_step_wk,
          Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_refl_wk]
        refine bhDrvAcceptIkOkE_keok (Γe := [(e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S),
          (e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)]) _ b.q_total N hK hFop ?_
        intro ρ' h
        rcases ρ' with _ | ⟨u, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
        simp only [envHd_cons, envTl_cons] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hP, _⟩, h1⟩, h2⟩, h3⟩, -⟩, -⟩, -⟩, hs⟩ := h
        have hq : dq.2 = kqE.eval ρ := by subst h3 h2 h1; rfl
        have hσ1 : dq.1.1 = (σE.eval ρ).1.1 := by subst h3 h2 h1; rfl
        refine ⟨by show ∀ y ∈ dq.1.1, _; rw [hσ1]; exact fun y hy => (hPk _ hP y hy).1, ?_⟩
        refine acc_len (Γ := [(e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S),
          (e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)])
          (.cons p (.cons x .nil)) dq (hs.trans (Expr.renameM_eval _ ?_)) (hq ▸ hPq _ hP)
        intro _ v; cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v
      · refine KEOK.mono (KEOK.and (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0)
          (Bb := b.q_total * (Bk + 900000) + (Bb + 840000))
          (Qa := fun _ _ => True) (Qb := fun _ _ => True) (by kstruct') ?_ (fun _ _ _ _ _ _ => trivial)) (by kle)
        try simp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v_def,
          Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_step_wk,
          Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_refl_wk]
        refine bhDrvInitiateIkOkE_keok (Γe := [(e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S),
          (e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)]) _ b.q_total Lk Bk Nb Bb
          hℓ hcap hK hFopB hqryB hqryK ?_
        intro ρ' h
        rcases ρ' with _ | ⟨u, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
        simp only [envHd_cons, envTl_cons] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨hP, _⟩, h1⟩, h2⟩, h3⟩, -⟩, -⟩, hs⟩ := h
        have hq : dq.2 = kqE.eval ρ := by subst h3 h2 h1; rfl
        have hσ1 : dq.1.1 = (σE.eval ρ).1.1 := by subst h3 h2 h1; rfl
        refine ⟨by show ∀ y ∈ dq.1.1, _; rw [hσ1]; exact hPk _ hP, ?_⟩
        refine ini2_len (Γ := [(e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S),
          (e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)])
          (.cons p (.cons x .nil)) dq (hs.trans (Expr.renameM_eval _ ?_)) (hq ▸ hPq _ hP) hNb
        intro _ v; cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v
    · refine KEOK.mono (KEOK.and (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0)
        (Bb := b.q_total * (Bk + 900000) + (Bb + 840000))
        (Qa := fun _ _ => True) (Qb := fun _ _ => True) (by kstruct') ?_ (fun _ _ _ _ _ _ => trivial)) (by kle)
      try simp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v_def,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_step_wk,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_refl_wk]
      refine bhDrvInitiateIkOkE_keok (Γe := [(e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S),
        (e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)]) _ b.q_total Lk Bk Nb Bb
        hℓ hcap hK hFopB hqryB hqryK ?_
      intro ρ' h
      rcases ρ' with _ | ⟨u, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
      simp only [envHd_cons, envTl_cons] at h
      obtain ⟨⟨⟨⟨⟨⟨hP, _⟩, h1⟩, h2⟩, h3⟩, -⟩, hs⟩ := h
      have hq : dq.2 = kqE.eval ρ := by subst h3 h2 h1; rfl
      have hσ1 : dq.1.1 = (σE.eval ρ).1.1 := by subst h3 h2 h1; rfl
      refine ⟨by show ∀ y ∈ dq.1.1, _; rw [hσ1]; exact hPk _ hP, ?_⟩
      refine ini_len (Γ := [(e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S),
        (e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)])
        (.cons p (.cons x .nil)) dq (hs.trans (Expr.renameM_eval _ ?_)) (hq ▸ hPq _ hP) hNb
      intro _ v; cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v
  · refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
      (Bbody := 9600 * min qStart (min b.q_total S.N_send_tot)) (by kstruct') ?_ ?_) (by kle)
    · refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
        (Bbody := 0) (by kstruct') (by kstruct') ?_) (Nat.zero_le _)
      refine KEOK.vacuous _ _ _ fun ρ' h => ?_
      rcases ρ' with _ | ⟨u, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩
      simp only [envHd_cons, envTl_cons] at h
      obtain ⟨⟨⟨⟨⟨_, hnot⟩, h1⟩, h2⟩, -⟩, hs⟩ := h
      have hq : p.2 = kqE.eval ρ := by subst h2 h1; rfl
      have hAcc := acceptOPK_of_some (Γ := [(e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)])
        (.cons x .nil) p (hs.trans (Expr.renameM_eval _ fun _ v => by
          cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v))
      rw [hq] at hAcc; exact hnot hAcc
    · try simp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v_def,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_step_wk,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_refl_wk]
      exact bhNoOpkResp_keok (Γe := [(e2eDrvStateTy S ℓ).prod (CryptoVerification.E2E.Costed.keyIndQT S)])
        _ _ hKi hNid

theorem kiQueryOk_kindOK_dec {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [Zero Pt] {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (b : QueryBudget) (qStart : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (hσ : isStruct σE = true) (hk : isStruct kqE = true)
    {P : Env Γ → Prop} (Lk Bk N Nb Bb : ℕ) (hNb : N ≤ 9 * Nb + 1) (hNbN : Nb ≤ N)
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) (hK : Fits w b.q_total)
    (hKi : Fits w (min qStart (min b.q_total S.N_send_tot))) (hNid : S.N_id ≤ 2 ^ 32)
    (hNrecv : S.N_recv ≤ 2 ^ 32) (hNopk : S.N_opk ≤ 2 ^ 32)
    (hFop : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (N + 31) / 32 + 5)))
    (hqryB : ∀ x : List UInt8, x.length ≤ Nb →
      qc.XQ (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x + 6 ≤ Bb ∧
        Q_dom (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x)
    (hqryK : ∀ x : List UInt8, x.length ≤ Lk →
      qc.XQ (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x + 6 ≤ Bk ∧
        Q_dom (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x)
    (hPk : ∀ ρ, P ρ → ∀ x ∈ (σE.eval ρ).1.1,
      List.length (α := UInt8) x.2 ≤ 2 ^ 14 ∧ List.length (α := UInt8) x.2 ≤ Lk)
    (hPq : ∀ ρ, P ρ → (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) (kqE.eval ρ))).length ≤ N) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (kiQueryOkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) b qStart σE kqE)
      (fun _ _ => True)
      (b.q_total * (Bk + 900000) + (Bb + 840000) +
        9600 * min qStart (min b.q_total S.N_send_tot)) :=
  let ht := kiQueryOk_acc (hWin := hWin) b qStart σE kqE hσ hk Lk Bk N Bb hK hKi hNid hNrecv hNopk hFop hPk hPq
  let hf := kiQueryOk_notAcc (hWin := hWin) b qStart σE kqE hσ hk Lk Bk N Nb Bb hNb hNbN hℓ hcap hK hKi hNid hFop
    hqryB hqryK hPk hPq
  ⟨⟨fun ρ hp hρ => Classical.byCases (fun hr => ht.sok.fits ρ ⟨hp, hr⟩ hρ) (fun hr => hf.sok.fits ρ ⟨hp, hr⟩ hρ),
    fun ρ hp hρ y hy => Classical.byCases (fun hr => ht.sok.post ρ ⟨hp, hr⟩ hρ y hy) (fun hr => hf.sok.post ρ ⟨hp, hr⟩ hρ y hy),
    fun ρ hp hρ => Classical.byCases (fun hr => ht.sok.dyn ρ ⟨hp, hr⟩ hρ) (fun hr => hf.sok.dyn ρ ⟨hp, hr⟩ hρ)⟩,
   fun ρ hp hρ => Classical.byCases (fun hr => ht.qfit ρ ⟨hp, hr⟩ hρ) (fun hr => hf.qfit ρ ⟨hp, hr⟩ hρ)⟩

end KiQueryOk


end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2KiFuel
