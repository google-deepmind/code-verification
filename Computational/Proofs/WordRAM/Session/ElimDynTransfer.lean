/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ElimDynTransferEval -- proof-setup: allow-public-import PureOpEmb, maxLIdsE, maxLIdsC appear in public signatures
public import Computational.Specifications.MainSecurity.RAMCore -- proof-setup: allow-public-import RAMWordWindow appears in public signatures
import Computational.Proofs.WordRAM.Session.FsSimLWireBase

/-!
# Dynamic `(idA, idB)` Compiler Transfer — `exprFitsW`, `compFitsW`, & `exactX` (`ElimDynTransfer`)

**Not trusted.** Barrel + final `exprFitsW_elimDynExpr`, `compFitsW_liftC_elimDynComp`, and
`exactX_liftC_elimDynComp_le` transfers shared across `#22` (`s3` and `s4`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes idsOf)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr GameCodec IdKey Iface Ops Sig
  TwoStageCostedReduction Ty Var atomicFig8Ops atomicFsOps atomicPureOps atomicSessionOps atomicSig
  fsaeadPubCodec fsaeadPubTargetIface fsaeadRatchetCodec get_liftRen liftRen slotOtccaCodec
  slotOtccaTargetIface wireOtccaTargetIface)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ SampQTbl
  TEmbed guardQ inlRed inlRed2 liftC liftE liftRed liftRed2 qFree withOpQ)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries compQFit)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra exprLen exprReq foldrX
  loopX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp opFitsK
  wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC queries_reSampC reSampC
  reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.DynIdBase (DynIdOp IdsT PureOpLift appendEnv botVar
  defaultIdKey dynExtOps dynInTy elimDynComp elimDynExpr elimDynRed elimDynRed2 instDynComp
  instDynExpr instDynExpr_cost instDynRed instDynRed2 noLIdsC noLIdsE pureOpLiftFig8 pureOpLiftFs
  pureOpLiftSession qFree_elimDynExpr_eq ren2 ren3 ren4 wkBotVar)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (bdd_fold_local compFitsW_lift1_wk1
  compFitsW_lift1_wk3 compFitsW_lift2_wk2 compFitsW_lift2_wk3 compFitsW_wk1 compFitsW_wk2
  cons_appendEnv env_get_succ env_get_zero exactX_le_of_compXB exactX_lift1_wk1 exactX_lift1_wk3
  exactX_lift2_wk2 exactX_lift2_wk3 exactX_wk1 exactX_wk2 exprExtra_renameM_eq loopX_le_add_const
  nat_sSup_le postE_exprExtra postE_exprFitsW wireEval_consume_mk_append wireEval_consume_p_append
  wireEval_lift1_wk1 wireEval_lift1_wk1_append wireEval_lift2_wk2_append wireEval_lift2_wk3_append
  wireEval_wk1 wireEval_wk2)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (PureOpEmb cast_op_eval
  cast_op_exprExtra cast_op_exprFitsW emb_qFree_pure lidsRhsExpr liftE_letE_rhs_qFree
  liftE_mkPure_not_qFree liftE_of_qFree maxLIdsC maxLIdsE qFree_lidsRhsExpr
  wireEval_liftC_elimDynComp_eq wireEval_liftE_elimDynExpr_eq)

namespace Computational.Proofs.WordRAM.Session.ElimDynTransfer

/-! ### `exprFitsW` / `compFitsW` and `exactX` Transfers -/

private theorem idKeySerialize_len33 {ℓ : ℕ} {Pt : Type} (ik : IdentityKey) :
    ((atomicPureOps ℓ Pt).eval .idKeySerialize ik).length = 33 := by
  change (0x05#8 :: ik.publicKey.bytes.toList).length = 33; simp [ik.publicKey.bytes.toList_length]

private theorem fits_opFitsK_le12 {w n : ℕ} (hWin : RAMWordWindow w) (hn : n ≤ 12) : Fits w (opFitsK * w * n) := by
  have h2w : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hWin.1
  have hw192 := hWin.2; change opFitsK * w * n < 2 ^ w; unfold opFitsK; nlinarith

section FitsTransfer

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)} {L : PureOpLift ℓ Pt O}

private theorem exprFitsW_mkPure (emb : PureOpEmb ℓ Pt O L) (p : AtomicPureOp)
    {Γ : List (Ty (atomicSig ℓ Pt))} (a : Expr O Γ (p.dom ℓ Pt)) (ρ : Env Γ) :
    exprFitsW w (aEnc ℓ Pt) (L.mkPure p a) ρ ↔
      exprFitsW w (aEnc ℓ Pt) a ρ ∧ ValFitsW w (aEnc ℓ Pt) (p.cod ℓ Pt) ((atomicPureOps ℓ Pt).eval p (a.eval ρ)) ∧
        Fits w (opFitsK * w * (((p.dom ℓ Pt).io (a.eval ρ) + (p.cod ℓ Pt).io ((atomicPureOps ℓ Pt).eval p (a.eval ρ))) + 1)) := by
  rw [emb.mkPure_eq p a, cast_op_exprFitsW w (aEnc ℓ Pt) _ (emb.hdom p) (emb.hcod p),
    ← cast_op_eval _ (emb.hdom p) (emb.hcod p), ← emb.mkPure_eq p a, L.eval_mkPure p a]

private theorem valFitsW_lids_rhs (emb : PureOpEmb ℓ Pt O L) (hWin : RAMWordWindow w) (idA idB : IdentityKey) (odd : Bool)
    {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ) :
    exprFitsW w (aEnc ℓ Pt) (lidsRhsExpr L odd Γ) (.cons () (appendEnv ρ (.cons (idA, idB) .nil))) := by
  have hbot : (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)).get (botVar Γ) = ((idA, idB) : (IdsT ℓ Pt).denote) :=
    DynIdBase.appendEnv_get_botVar (u := IdsT ℓ Pt) ρ (idA, idB)
  have hB33 : ∀ ik : IdentityKey, ValFitsW w (aEnc ℓ Pt) (ReductionDsl.B 33) ((atomicPureOps ℓ Pt).eval .idKeySerialize ik) :=
    fun ik => FsSimLWireBase.valFitsW_bytes_fixed hWin.1 _ (by rw [idKeySerialize_len33]; decide)
  have hB66 : ∀ k1 k2 : IdentityKey, ValFitsW w (aEnc ℓ Pt) (ReductionDsl.B 66)
      (((atomicPureOps ℓ Pt).eval .idKeySerialize k1) ++ ((atomicPureOps ℓ Pt).eval .idKeySerialize k2)) :=
    fun k1 k2 => FsSimLWireBase.valFitsW_bytes_fixed hWin.1 _ (by rw [List.length_append, idKeySerialize_len33, idKeySerialize_len33]; decide)
  have hIoSer : ∀ ik : IdentityKey, ((ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).io ik +
      (ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 33).io ((atomicPureOps ℓ Pt).eval .idKeySerialize ik)) + 1 ≤ 12 := fun ik => by
    change (2 + ((((atomicPureOps ℓ Pt).eval .idKeySerialize ik).length + 31) / 32 + 1)) + 1 ≤ 12; rw [idKeySerialize_len33]; decide
  have hIoCat : ∀ k1 k2 : IdentityKey,
      ((Ty.prod (ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 33) (ReductionDsl.B 33)).io (((atomicPureOps ℓ Pt).eval .idKeySerialize k1), ((atomicPureOps ℓ Pt).eval .idKeySerialize k2)) +
        (ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 66).io (((atomicPureOps ℓ Pt).eval .idKeySerialize k1) ++ ((atomicPureOps ℓ Pt).eval .idKeySerialize k2))) + 1 ≤ 12 := fun k1 k2 => by
    change ((1 + ((((atomicPureOps ℓ Pt).eval .idKeySerialize k1).length + 31) / 32 + 1) + ((((atomicPureOps ℓ Pt).eval .idKeySerialize k2).length + 31) / 32 + 1)) +
      (((((atomicPureOps ℓ Pt).eval .idKeySerialize k1) ++ ((atomicPureOps ℓ Pt).eval .idKeySerialize k2)).length + 31) / 32 + 1)) + 1 ≤ 12
    rw [List.length_append, idKeySerialize_len33, idKeySerialize_len33]
  cases odd <;>
  · unfold lidsRhsExpr; simp only [Bool.false_eq_true, ↓reduceIte]
    erw [exprFitsW_mkPure emb (.bytesCat 33 33)]; dsimp only [exprFitsW, Expr.eval, AtomicPureOp.eval]
    rw [exprFitsW_mkPure emb .idKeySerialize, exprFitsW_mkPure emb .idKeySerialize, L.eval_mkPure .idKeySerialize, L.eval_mkPure .idKeySerialize]
    simp only [exprFitsW, Expr.eval, env_get_succ, hbot]
    exact ⟨⟨⟨trivial, hB33 _, fits_opFitsK_le12 hWin (hIoSer _)⟩, ⟨trivial, hB33 _, fits_opFitsK_le12 hWin (hIoSer _)⟩⟩, hB66 _ _, fits_opFitsK_le12 hWin (hIoCat _ _)⟩

theorem exprFitsW_elimDynExpr (emb : PureOpEmb ℓ Pt O L) (hWin : RAMWordWindow w) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t) (ρ : Env Γ),
      exprFitsW w (aEnc ℓ Pt) (instDynExpr L idA idB e) ρ → exprFitsW w (aEnc ℓ Pt) (elimDynExpr L e) (appendEnv ρ (.cons (idA, idB) .nil)) := by
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact fun _ h => h
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact fun ρ h => ih ρ h
  | divK _ _ ih | modK _ _ ih => exact fun ρ h => ⟨h.1, ih ρ h.2⟩
  | mulK _ a ih => intro ρ h; simp only [instDynExpr, elimDynExpr, exprFitsW, DynIdBase.elimDynExpr_eval L idA idB a ρ] at h ⊢; exact ⟨h.1, ih ρ h.2.1, h.2.2⟩
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb => exact fun ρ h => ⟨iha ρ h.1, ihb ρ h.2⟩
  | add a b iha ihb | cons a b iha ihb =>
    intro ρ h; simp only [instDynExpr, elimDynExpr, exprFitsW, DynIdBase.elimDynExpr_eval L idA idB a ρ, DynIdBase.elimDynExpr_eval L idA idB b ρ] at h ⊢; exact ⟨iha ρ h.1, ihb ρ h.2.1, h.2.2⟩
  | appendL _ _ _ iha ihb => exact fun ρ h => ⟨h.1, iha ρ h.2.1, ihb ρ h.2.2⟩
  | letE a _ iha ihb => intro ρ h; simp only [instDynExpr, elimDynExpr, exprFitsW, DynIdBase.elimDynExpr_eval L idA idB a ρ] at h ⊢; exact ⟨iha ρ h.1, ihb (.cons _ ρ) h.2⟩
  | ite c _ _ ihc iha ihb =>
    intro ρ h; simp only [instDynExpr, elimDynExpr, exprFitsW, DynIdBase.elimDynExpr_eval L idA idB c ρ] at h ⊢; refine ⟨ihc ρ h.1, ?_⟩
    split_ifs with hb <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at h
    · exact iha ρ h.2
    · exact ihb ρ h.2
  | caseOpt c _ _ ihc iha ihb =>
    intro ρ h; simp only [instDynExpr, elimDynExpr, exprFitsW, DynIdBase.elimDynExpr_eval L idA idB c ρ] at h ⊢; refine ⟨ihc ρ h.1, ?_⟩
    cases hc : (instDynExpr L idA idB c).eval ρ with
    | none => simp only [hc] at h ⊢; exact iha ρ h.2
    | some xv => simp only [hc] at h ⊢; exact ihb (.cons xv ρ) h.2
  | caseSum c _ _ ihc iha ihb =>
    intro ρ h; simp only [instDynExpr, elimDynExpr, exprFitsW, DynIdBase.elimDynExpr_eval L idA idB c ρ] at h ⊢; refine ⟨ihc ρ h.1, ?_⟩
    cases hc : (instDynExpr L idA idB c).eval ρ with
    | inl xv => simp only [hc] at h ⊢; exact iha (.cons xv ρ) h.2
    | inr yv => simp only [hc] at h ⊢; exact ihb (.cons yv ρ) h.2
  | tset _ _ _ ihc iha ihb => exact fun ρ h => ⟨ihc ρ h.1, iha ρ h.2.1, ihb ρ h.2.2⟩
  | findB _ a _ iha ihb | anyB _ a _ iha ihb | mapB _ a _ iha ihb =>
    intro ρ h; simp only [instDynExpr, elimDynExpr, exprFitsW, DynIdBase.elimDynExpr_eval L idA idB a ρ] at h ⊢; exact ⟨h.1, iha ρ h.2.1, fun x hx => ihb (.cons x ρ) (h.2.2 x hx)⟩
  | foldrB _ a b c iha ihb ihc =>
    intro ρ h
    have hce : (fun x acc => (elimDynExpr L c).eval (.cons x (.cons acc (appendEnv ρ (.cons (idA, idB) .nil))))) =
        fun x acc => (instDynExpr L idA idB c).eval (.cons x (.cons acc ρ)) := funext fun x => funext fun acc => DynIdBase.elimDynExpr_eval L idA idB c (.cons x (.cons acc ρ))
    simp only [instDynExpr, elimDynExpr, exprFitsW, DynIdBase.elimDynExpr_eval L idA idB a ρ, DynIdBase.elimDynExpr_eval L idA idB b ρ, hce] at h ⊢
    exact ⟨h.1, iha ρ h.2.1, ihb ρ h.2.2.1, fun j x hx => ihc _ (h.2.2.2 j x hx)⟩
  | op o a iha =>
    intro ρ h; rcases o with o | (isB | odd)
    · simp only [instDynExpr, elimDynExpr, exprFitsW, DynIdBase.elimDynExpr_eval L idA idB a ρ] at h ⊢; exact ⟨iha ρ h.1, h.2⟩
    · dsimp only [instDynExpr] at h
      rw [emb.mkPure_eq .idKeyOfPbytes, cast_op_exprFitsW w (aEnc ℓ Pt) _ (emb.hdom _) (emb.hcod _),
          emb.mkPure_eq (.pbytesLit 32 _), cast_op_exprFitsW w (aEnc ℓ Pt) _ (emb.hdom _) (emb.hcod _)] at h
      dsimp only [elimDynExpr, exprFitsW]; exact ⟨iha ρ h.1.1, by cases isB <;> trivial⟩
    · dsimp only [dynExtOps] at a iha ⊢
      change exprFitsW w (aEnc ℓ Pt) (.letE (elimDynExpr L a) (lidsRhsExpr L odd _)) _
      dsimp only [instDynExpr] at h; rw [exprFitsW_mkPure emb (.bytesLit 66 _)] at h
      exact ⟨iha ρ h.1, valFitsW_lids_rhs emb hWin idA idB odd ρ⟩

private theorem compFitsW_liftE_of_qFree (emb : PureOpEmb ℓ Pt O L) (hWin : RAMWordWindow w)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (A : AnsPred (withOpQ I Emb tbl stbl)) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {e : Expr (dynExtOps O) Γ t}
    (ρ : Env Γ) (hq : qFree tbl (instDynExpr L idA idB e) = true)
    (h : compFitsW w (aEnc ℓ Pt) A (liftE I Emb tbl stbl (instDynExpr L idA idB e)) ρ) :
    compFitsW w (aEnc ℓ Pt) A (liftE I Emb tbl stbl (elimDynExpr L e)) (appendEnv ρ (.cons (idA, idB) .nil)) := by
  have hqE := (qFree_elimDynExpr_eq L tbl (emb_qFree_pure emb tbl hTbl) idA idB e).trans hq
  rw [liftE_of_qFree I Emb tbl stbl _ hqE]; rw [liftE_of_qFree I Emb tbl stbl _ hq] at h
  exact exprFitsW_elimDynExpr emb hWin idA idB e ρ h

theorem compFitsW_liftE_elimDynExpr (emb : PureOpEmb ℓ Pt O L) (hWin : RAMWordWindow w)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (A : AnsPred (withOpQ I Emb tbl stbl)) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t) (ρ : Env Γ),
      compFitsW w (aEnc ℓ Pt) A (liftE I Emb tbl stbl (instDynExpr L idA idB e)) ρ →
      compFitsW w (aEnc ℓ Pt) A (liftE I Emb tbl stbl (elimDynExpr L e)) (appendEnv ρ (.cons (idA, idB) .nil)) := by
  have hPure := emb_qFree_pure emb tbl hTbl
  have hWE := fun {Γ' t'} e' ρ' => wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB (Γ := Γ') (t := t') e' ρ'
  have hQF := fun {Γ' t'} e' => qFree_elimDynExpr_eq L tbl hPure idA idB (Γ := Γ') (t := t') e'
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact fun _ h => h
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | len a ih | tconst a ih =>
    intro ρ h; by_cases hq : qFree tbl (instDynExpr L idA idB a) = true
    · exact compFitsW_liftE_of_qFree emb hWin I Emb tbl stbl hTbl A idA idB ρ hq h
    · have hqF := Bool.eq_false_iff.mpr hq
      simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, (hQF a).trans hqF, hqF, Bool.false_eq_true, ↓reduceIte, compFitsW, hWE a ρ] at h ⊢
      exact ⟨ih ρ h.1, h.2⟩
  | letE a b iha ihb =>
    intro ρ h; by_cases hq : qFree tbl (instDynExpr L idA idB (.letE a b)) = true
    · exact compFitsW_liftE_of_qFree emb hWin I Emb tbl stbl hTbl A idA idB ρ hq h
    · have hqF := Bool.eq_false_iff.mpr hq
      dsimp only [elimDynExpr, instDynExpr, liftE] at h ⊢
      change compFitsW w (aEnc ℓ Pt) A (guardQ tbl (instDynExpr L idA idB (.letE a b)) _) ρ at h
      change compFitsW w (aEnc ℓ Pt) A (guardQ tbl (elimDynExpr L (.letE a b)) _) _
      simp only [guardQ, (hQF (.letE a b)).trans hqF, hqF, Bool.false_eq_true, ↓reduceIte, compFitsW, hWE a ρ] at h ⊢
      exact ⟨iha ρ h.1, fun x hx => ⟨(h.2 x hx).1, ihb (.cons x ρ) (h.2 x hx).2⟩⟩
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb | tget a b iha ihb =>
    intro ρ h; by_cases hq : (qFree tbl (instDynExpr L idA idB a) && qFree tbl (instDynExpr L idA idB b)) = true
    · exact compFitsW_liftE_of_qFree emb hWin I Emb tbl stbl hTbl A idA idB ρ hq h
    · have hqF := Bool.eq_false_iff.mpr hq
      have hqEF : (qFree tbl (elimDynExpr L a) && qFree tbl (elimDynExpr L b)) = false := by rwa [hQF a, hQF b]
      simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, hqEF, hqF, Bool.false_eq_true, ↓reduceIte, compFitsW, hWE a ρ] at h ⊢
      refine ⟨iha ρ h.1, fun x hx => ⟨(h.2 x hx).1, ?_⟩⟩
      have hx2 := (h.2 x hx).2; simp only [Comp.wk1, wireEval_wk1, compFitsW_wk1, hWE b ρ] at hx2 ⊢; exact ⟨ihb ρ hx2.1, hx2.2⟩
  | ite c a b ihc iha ihb =>
    intro ρ h; by_cases hq : (qFree tbl (instDynExpr L idA idB c) && qFree tbl (instDynExpr L idA idB a) && qFree tbl (instDynExpr L idA idB b)) = true
    · exact compFitsW_liftE_of_qFree emb hWin I Emb tbl stbl hTbl A idA idB ρ hq h
    · have hqF := Bool.eq_false_iff.mpr hq
      have hqEF : (qFree tbl (elimDynExpr L c) && qFree tbl (elimDynExpr L a) && qFree tbl (elimDynExpr L b)) = false := by rwa [hQF c, hQF a, hQF b]
      simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, hqEF, hqF, Bool.false_eq_true, ↓reduceIte, compFitsW, hWE c ρ] at h ⊢
      refine ⟨ihc ρ h.1, fun bv hbv => ⟨trivial, trivial, ?_⟩⟩
      have hbv2 := (h.2 bv hbv).2.2; dsimp only [Expr.eval, env_get_zero, env_get_succ, Comp.wk1] at hbv2 ⊢
      split_ifs with hb <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, compFitsW_wk1] at hbv2 ⊢
      · exact iha ρ hbv2
      · exact ihb ρ hbv2
  | caseOpt c a b ihc iha ihb =>
    intro ρ h; by_cases hq : (qFree tbl (instDynExpr L idA idB c) && qFree tbl (instDynExpr L idA idB a) && qFree tbl (instDynExpr L idA idB b)) = true
    · exact compFitsW_liftE_of_qFree emb hWin I Emb tbl stbl hTbl A idA idB ρ hq h
    · have hqF := Bool.eq_false_iff.mpr hq
      have hqEF : (qFree tbl (elimDynExpr L c) && qFree tbl (elimDynExpr L a) && qFree tbl (elimDynExpr L b)) = false := by rwa [hQF c, hQF a, hQF b]
      simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, hqEF, hqF, Bool.false_eq_true, ↓reduceIte, compFitsW, hWE c ρ] at h ⊢
      refine ⟨ihc ρ h.1, fun ov hov => ⟨(h.2 ov hov).1, trivial, ?_⟩⟩; have hov2 := (h.2 ov hov).2.2
      cases ov with
      | none => dsimp only [Expr.eval, env_get_zero, env_get_succ, Comp.wk1] at hov2 ⊢; rw [compFitsW_wk1] at hov2 ⊢; exact iha ρ hov2
      | some xv => dsimp only [Expr.eval, env_get_zero, env_get_succ] at hov2 ⊢; rw [compFitsW_lift1_wk1] at hov2 ⊢; exact ihb (.cons xv ρ) hov2
  | caseSum c a b ihc iha ihb =>
    intro ρ h; by_cases hq : (qFree tbl (instDynExpr L idA idB c) && qFree tbl (instDynExpr L idA idB a) && qFree tbl (instDynExpr L idA idB b)) = true
    · exact compFitsW_liftE_of_qFree emb hWin I Emb tbl stbl hTbl A idA idB ρ hq h
    · have hqF := Bool.eq_false_iff.mpr hq
      have hqEF : (qFree tbl (elimDynExpr L c) && qFree tbl (elimDynExpr L a) && qFree tbl (elimDynExpr L b)) = false := by rwa [hQF c, hQF a, hQF b]
      simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, hqEF, hqF, Bool.false_eq_true, ↓reduceIte, compFitsW, hWE c ρ] at h ⊢
      refine ⟨ihc ρ h.1, fun sv hsv => ⟨(h.2 sv hsv).1, trivial, ?_⟩⟩; have hsv2 := (h.2 sv hsv).2.2
      cases sv with
      | inl xv => dsimp only [Expr.eval, env_get_zero, env_get_succ] at hsv2 ⊢; rw [compFitsW_lift1_wk1] at hsv2 ⊢; exact iha (.cons xv ρ) hsv2
      | inr yv => dsimp only [Expr.eval, env_get_zero, env_get_succ] at hsv2 ⊢; rw [compFitsW_lift1_wk1] at hsv2 ⊢; exact ihb (.cons yv ρ) hsv2
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
    intro ρ h; by_cases hq : (qFree tbl (instDynExpr L idA idB a) && qFree tbl (instDynExpr L idA idB b)) = true
    · exact compFitsW_liftE_of_qFree emb hWin I Emb tbl stbl hTbl A idA idB ρ hq h
    · have hqF := Bool.eq_false_iff.mpr hq
      have hqEF : (qFree tbl (elimDynExpr L a) && qFree tbl (elimDynExpr L b)) = false := by rwa [hQF a, hQF b]
      simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, hqEF, hqF, Bool.false_eq_true, ↓reduceIte, compFitsW, hWE a ρ] at h ⊢
      refine ⟨iha ρ h.1, fun xs hxs => ⟨(h.2 xs hxs).1, (h.2 xs hxs).2.1, (h.2 xs hxs).2.2.1, fun x hx => ?_⟩⟩
      have hbx := (h.2 xs hxs).2.2.2 x hx; rw [compFitsW_lift1_wk1] at hbx ⊢; exact ihb (.cons x ρ) hbx
  | foldrB _ a b c iha ihb ihc =>
    intro ρ h; by_cases hq : (qFree tbl (instDynExpr L idA idB a) && qFree tbl (instDynExpr L idA idB b) && qFree tbl (instDynExpr L idA idB c)) = true
    · exact compFitsW_liftE_of_qFree emb hWin I Emb tbl stbl hTbl A idA idB ρ hq h
    · have hqF := Bool.eq_false_iff.mpr hq
      have hqEF : (qFree tbl (elimDynExpr L a) && qFree tbl (elimDynExpr L b) && qFree tbl (elimDynExpr L c)) = false := by rwa [hQF a, hQF b, hQF c]
      simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, hqEF, hqF, Bool.false_eq_true, ↓reduceIte, compFitsW, hWE a ρ] at h ⊢
      refine ⟨iha ρ h.1, fun xs hxs => ⟨(h.2 xs hxs).1, (h.2 xs hxs).2.1, fun rev hrev => ⟨(h.2 xs hxs).2.2 rev hrev |>.1, ?_⟩⟩⟩
      have hr2 := ((h.2 xs hxs).2.2 rev hrev).2; simp only [Comp.wk2, wireEval_wk2, compFitsW_wk2, hWE b ρ] at hr2 ⊢
      refine ⟨ihb ρ hr2.1, fun zv hzv => ⟨(hr2.2 zv hzv).1, ?_⟩⟩
      have hz2 := (hr2.2 zv hzv).2; dsimp only [Expr.eval, env_get_zero, env_get_succ] at hz2 ⊢
      rw [wireEval_lift2_wk3_append _ (liftE I Emb tbl stbl (instDynExpr L idA idB c)) zv rev xs ρ _ (fun x acc => hWE c (.cons x (.cons acc ρ)))]
      refine ⟨hz2.1, hz2.2.1, hz2.2.2.1, fun j hj x hx acc hacc => ?_⟩
      have hc2 := hz2.2.2.2 j hj x hx acc hacc; rw [compFitsW_lift2_wk3] at hc2 ⊢; exact ⟨hc2.1, ihc (.cons x (.cons acc ρ)) hc2.2⟩
  | tset c a b ihc iha ihb =>
    intro ρ h; by_cases hq : (qFree tbl (instDynExpr L idA idB c) && qFree tbl (instDynExpr L idA idB a) && qFree tbl (instDynExpr L idA idB b)) = true
    · exact compFitsW_liftE_of_qFree emb hWin I Emb tbl stbl hTbl A idA idB ρ hq h
    · have hqF := Bool.eq_false_iff.mpr hq
      have hqEF : (qFree tbl (elimDynExpr L c) && qFree tbl (elimDynExpr L a) && qFree tbl (elimDynExpr L b)) = false := by rwa [hQF c, hQF a, hQF b]
      simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, hqEF, hqF, Bool.false_eq_true, ↓reduceIte, compFitsW, hWE c ρ] at h ⊢
      refine ⟨ihc ρ h.1, fun cv hcv => ⟨(h.2 cv hcv).1, ?_⟩⟩
      have hc2 := (h.2 cv hcv).2; simp only [Comp.wk1, Comp.wk2, wireEval_wk1, compFitsW_wk1, hWE a ρ] at hc2 ⊢
      refine ⟨iha ρ hc2.1, fun iv hiv => ⟨(hc2.2 iv hiv).1, ?_⟩⟩
      have hi2 := (hc2.2 iv hiv).2; simp only [wireEval_wk2, compFitsW_wk2, hWE b ρ] at hi2 ⊢; exact ⟨ihb ρ hi2.1, hi2.2⟩
  | op o a iha =>
    intro ρ h; rcases o with o | (isB | odd)
    · dsimp only [dynExtOps] at a iha ⊢; dsimp only [elimDynExpr, instDynExpr, liftE] at h ⊢
      by_cases ho : (tbl o).isSome = true
      · simp only [ho, ↓reduceDIte] at h ⊢; dsimp only [compFitsW, exprFitsW, Expr.eval, env_get_zero] at h ⊢
        simp only [hWE a ρ] at h ⊢
        exact ⟨iha ρ h.1, fun xv hxv => ⟨(h.2 xv hxv).1, (h.2 xv hxv).2.1, fun rv hrv =>
          ⟨((h.2 xv hxv).2.2 rv hrv).1, (postE_exprFitsW w (aEnc ℓ Pt) _ rv xv _).mpr ((postE_exprFitsW w (aEnc ℓ Pt) _ rv xv _).mp ((h.2 xv hxv).2.2 rv hrv).2)⟩⟩⟩
      · simp only [ho, Bool.false_eq_true, ↓reduceDIte] at h ⊢
        by_cases hq : qFree tbl (instDynExpr L idA idB a) = true
        · simp only [guardQ, qFree, ho, (hQF a).trans hq, hq, Bool.not_false, Bool.true_and, ↓reduceIte] at h ⊢
          exact exprFitsW_elimDynExpr emb hWin idA idB (.op (Sum.inl o) a) ρ (show exprFitsW w (aEnc ℓ Pt) (instDynExpr L idA idB (.op (Sum.inl o) a)) ρ from h)
        · have hqF := Bool.eq_false_iff.mpr hq
          simp only [guardQ, qFree, ho, (hQF a).trans hqF, hqF, Bool.and_false, Bool.false_eq_true, ↓reduceIte, compFitsW, hWE a ρ] at h ⊢
          exact ⟨iha ρ h.1, h.2⟩
    · by_cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.idKey isB)) a)) = true
      · exact compFitsW_liftE_of_qFree emb hWin I Emb tbl stbl hTbl A idA idB ρ hq h
      · have hqF := Bool.eq_false_iff.mpr hq
        have haF : qFree tbl (instDynExpr L idA idB a) = false := by dsimp only [instDynExpr] at hqF; rwa [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure] at hqF
        dsimp only [elimDynExpr, instDynExpr] at h ⊢
        rw [liftE_letE_rhs_qFree I Emb tbl stbl _ _ ((hQF a).trans haF) (by cases isB <;> rfl)]
        rw [liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl .idKeyOfPbytes _ (by rwa [L.qFree_mkPure tbl hPure]),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF] at h
        exact ⟨iha ρ h.1.1, fun ⟨⟩ _ => ⟨trivial, by cases isB <;> trivial⟩⟩
    · by_cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.lIds66 odd)) a)) = true
      · exact compFitsW_liftE_of_qFree emb hWin I Emb tbl stbl hTbl A idA idB ρ hq h
      · have hqF := Bool.eq_false_iff.mpr hq
        have haF : qFree tbl (instDynExpr L idA idB a) = false := by dsimp only [instDynExpr] at hqF; rwa [L.qFree_mkPure tbl hPure] at hqF
        change compFitsW w (aEnc ℓ Pt) A (liftE I Emb tbl stbl (.letE (elimDynExpr L a) (lidsRhsExpr L odd _))) _
        dsimp only [instDynExpr] at h
        rw [liftE_letE_rhs_qFree I Emb tbl stbl _ _ ((hQF a).trans haF) (qFree_lidsRhsExpr L tbl hPure odd _)]
        rw [liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF] at h
        exact ⟨iha ρ h.1, fun ⟨⟩ _ => ⟨trivial, valFitsW_lids_rhs emb hWin idA idB odd ρ⟩⟩

theorem compFitsW_liftC_elimDynComp (emb : PureOpEmb ℓ Pt O L) (hWin : RAMWordWindow w)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (A : AnsPred (withOpQ I Emb tbl stbl)) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t) (ρ : Env Γ),
      compFitsW w (aEnc ℓ Pt) A (liftC I Emb tbl stbl (instDynComp L idA idB c)) ρ →
      compFitsW w (aEnc ℓ Pt) A (liftC I Emb tbl stbl (elimDynComp L c)) (appendEnv ρ (.cons (idA, idB) .nil)) := by
  have hPure := emb_qFree_pure emb tbl hTbl
  have hWE := fun {Γ' t'} e' ρ' => wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB (Γ := Γ') (t := t') e' ρ'
  have hWC := fun {Γ' t'} c' ρ' => wireEval_liftC_elimDynComp_eq emb I Emb tbl stbl hTbl idA idB (Γ := Γ') (t := t') c' ρ'
  have hFE := fun {Γ' t'} e' ρ' => compFitsW_liftE_elimDynExpr emb hWin I Emb tbl stbl hTbl A idA idB (Γ := Γ') (t := t') e' ρ'
  have hQF := fun {Γ' t'} e' => qFree_elimDynExpr_eq L tbl hPure idA idB (Γ := Γ') (t := t') e'
  intro Γ t c; induction c with
  | ret e => exact hFE e
  | bind c _ ihc ihk => intro ρ h; simp only [elimDynComp, instDynComp, liftC, compFitsW, hWC c ρ] at h ⊢; exact ⟨ihc ρ h.1, fun x hx => ⟨(h.2 x hx).1, ihk (.cons x ρ) (h.2 x hx).2⟩⟩
  | ite b _ _ ihc ihd =>
    intro ρ h; dsimp only [elimDynComp, instDynComp, liftC] at h ⊢; rw [hQF b]
    by_cases hq : qFree tbl (instDynExpr L idA idB b) = true
    · simp only [hq, ↓reduceIte, compFitsW, DynIdBase.elimDynExpr_eval L idA idB b ρ] at h ⊢; refine ⟨exprFitsW_elimDynExpr emb hWin idA idB b ρ h.1, ?_⟩
      split_ifs with hb <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at h
      · exact ihc ρ h.2
      · exact ihd ρ h.2
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compFitsW, hWE b ρ] at h ⊢; refine ⟨hFE b ρ h.1, fun bv hbv => ⟨trivial, trivial, ?_⟩⟩
      have hbv2 := (h.2 bv hbv).2.2; dsimp only [Expr.eval, env_get_zero, env_get_succ, Comp.wk1] at hbv2 ⊢
      split_ifs with hb <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, compFitsW_wk1] at hbv2 ⊢
      · exact ihc ρ hbv2
      · exact ihd ρ hbv2
  | caseOpt b _ _ ihc ihd =>
    intro ρ h; dsimp only [elimDynComp, instDynComp, liftC] at h ⊢; rw [hQF b]
    by_cases hq : qFree tbl (instDynExpr L idA idB b) = true
    · simp only [hq, ↓reduceIte, compFitsW, DynIdBase.elimDynExpr_eval L idA idB b ρ] at h ⊢; refine ⟨exprFitsW_elimDynExpr emb hWin idA idB b ρ h.1, ?_⟩
      cases hb : (instDynExpr L idA idB b).eval ρ with
      | none => simp only [hb] at h ⊢; exact ihc ρ h.2
      | some xv => simp only [hb] at h ⊢; exact ihd (.cons xv ρ) h.2
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compFitsW, hWE b ρ] at h ⊢; refine ⟨hFE b ρ h.1, fun ov hov => ⟨(h.2 ov hov).1, trivial, ?_⟩⟩
      have hov2 := (h.2 ov hov).2.2
      cases ov with
      | none => dsimp only [Expr.eval, env_get_zero, env_get_succ, Comp.wk1] at hov2 ⊢; rw [compFitsW_wk1] at hov2 ⊢; exact ihc ρ hov2
      | some xv => dsimp only [Expr.eval, env_get_zero, env_get_succ] at hov2 ⊢; rw [compFitsW_lift1_wk1] at hov2 ⊢; exact ihd (.cons xv ρ) hov2
  | caseSum b _ _ ihc ihd =>
    intro ρ h; dsimp only [elimDynComp, instDynComp, liftC] at h ⊢; rw [hQF b]
    by_cases hq : qFree tbl (instDynExpr L idA idB b) = true
    · simp only [hq, ↓reduceIte, compFitsW, DynIdBase.elimDynExpr_eval L idA idB b ρ] at h ⊢; refine ⟨exprFitsW_elimDynExpr emb hWin idA idB b ρ h.1, ?_⟩
      cases hb : (instDynExpr L idA idB b).eval ρ with
      | inl xv => simp only [hb] at h ⊢; exact ihc (.cons xv ρ) h.2
      | inr yv => simp only [hb] at h ⊢; exact ihd (.cons yv ρ) h.2
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compFitsW, hWE b ρ] at h ⊢; refine ⟨hFE b ρ h.1, fun sv hsv => ⟨(h.2 sv hsv).1, trivial, ?_⟩⟩
      have hsv2 := (h.2 sv hsv).2.2
      cases sv with
      | inl xv => dsimp only [Expr.eval, env_get_zero, env_get_succ] at hsv2 ⊢; rw [compFitsW_lift1_wk1] at hsv2 ⊢; exact ihc (.cons xv ρ) hsv2
      | inr yv => dsimp only [Expr.eval, env_get_zero, env_get_succ] at hsv2 ⊢; rw [compFitsW_lift1_wk1] at hsv2 ⊢; exact ihd (.cons yv ρ) hsv2
  | sample s e =>
    intro ρ h; dsimp only [elimDynComp, instDynComp, liftC] at h ⊢; rw [hQF e]
    by_cases hs : (stbl s).isSome = true <;> simp only [hs, Bool.false_eq_true, ↓reduceDIte] at h ⊢ <;> by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
    · simp only [hq, ↓reduceIte, compFitsW] at h ⊢; dsimp only [withOpQ, Sum.elim] at h ⊢; rw [DynIdBase.elimDynExpr_eval L idA idB e ρ]; exact ⟨exprFitsW_elimDynExpr emb hWin idA idB e ρ h.1, h.2⟩
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compFitsW, hWE e ρ] at h ⊢; exact ⟨hFE e ρ h.1, h.2⟩
    · simp only [hq, ↓reduceIte, compFitsW] at h ⊢; dsimp only [withOpQ, Sum.elim] at h ⊢; rw [DynIdBase.elimDynExpr_eval L idA idB e ρ]; exact ⟨exprFitsW_elimDynExpr emb hWin idA idB e ρ h.1, h.2⟩
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compFitsW, hWE e ρ] at h ⊢; exact ⟨hFE e ρ h.1, h.2⟩
  | query _ e =>
    intro ρ h; dsimp only [elimDynComp, instDynComp, liftC] at h ⊢; rw [hQF e]
    by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
    · simp only [hq, ↓reduceIte, compFitsW] at h ⊢; dsimp only [withOpQ, Sum.elim] at h ⊢; rw [DynIdBase.elimDynExpr_eval L idA idB e ρ]; exact ⟨exprFitsW_elimDynExpr emb hWin idA idB e ρ h.1, h.2⟩
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compFitsW, hWE e ρ] at h ⊢; exact ⟨hFE e ρ h.1, h.2⟩
  | iter _ e body ih =>
    intro ρ h; dsimp only [elimDynComp, instDynComp, liftC] at h ⊢; rw [hQF e]
    by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
    · have hbw : (fun a => wireEval (liftC I Emb tbl stbl (elimDynComp L body)) (.cons a (appendEnv ρ (.cons (idA, idB) .nil)))) =
          fun a => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB body)) (.cons a ρ) := funext fun a => hWC body (.cons a ρ)
      simp only [hq, ↓reduceIte, compFitsW, DynIdBase.elimDynExpr_eval L idA idB e ρ, hbw] at h ⊢
      exact ⟨h.1, exprFitsW_elimDynExpr emb hWin idA idB e ρ h.2.1, fun k hk a ha => ⟨(h.2.2 k hk a ha).1, ih (.cons a ρ) (h.2.2 k hk a ha).2⟩⟩
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compFitsW, hWE e ρ] at h ⊢
      refine ⟨hFE e ρ h.1, fun ev hev => ⟨(h.2 ev hev).1, ?_⟩⟩
      have he2 := (h.2 ev hev).2; dsimp only [Expr.eval, env_get_zero, env_get_succ] at he2 ⊢
      rw [wireEval_lift1_wk1_append _ (liftC I Emb tbl stbl (instDynComp L idA idB body)) ev ρ _ (fun a => hWC body (.cons a ρ))]
      refine ⟨he2.1, he2.2.1, fun k hk a ha => ?_⟩; have hb2 := he2.2.2 k hk a ha; rw [compFitsW_lift1_wk1] at hb2 ⊢; exact ⟨hb2.1, ih (.cons a ρ) hb2.2⟩
  | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih =>
    intro ρ h; dsimp only [elimDynComp, instDynComp, liftC] at h ⊢; rw [hQF l]
    by_cases hq : qFree tbl (instDynExpr L idA idB l) = true
    · simp only [hq, ↓reduceIte, compFitsW, DynIdBase.elimDynExpr_eval L idA idB l ρ] at h ⊢
      exact ⟨h.1, exprFitsW_elimDynExpr emb hWin idA idB l ρ h.2.1, fun x hx => ih (.cons x ρ) (h.2.2 x hx)⟩
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compFitsW, hWE l ρ] at h ⊢
      refine ⟨hFE l ρ h.1, fun xs hxs => ⟨(h.2 xs hxs).1, (h.2 xs hxs).2.1, (h.2 xs hxs).2.2.1, fun x hx => ?_⟩⟩
      have hb2 := (h.2 xs hxs).2.2.2 x hx; rw [compFitsW_lift1_wk1] at hb2 ⊢; exact ih (.cons x ρ) hb2
  | consumeFirstM _ l p mk ih =>
    intro ρ h; dsimp only [elimDynComp, instDynComp, liftC] at h ⊢; rw [hQF l, hQF mk]
    by_cases hq : (qFree tbl (instDynExpr L idA idB l) && qFree tbl (instDynExpr L idA idB mk)) = true
    · simp only [hq, ↓reduceIte, compFitsW, DynIdBase.elimDynExpr_eval L idA idB l ρ] at h ⊢
      exact ⟨h.1, exprFitsW_elimDynExpr emb hWin idA idB l ρ h.2.1, fun x hx => ⟨ih (.cons x ρ) (h.2.2 x hx).1, exprFitsW_elimDynExpr emb hWin idA idB mk (.cons x ρ) (h.2.2 x hx).2⟩⟩
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compFitsW, hWE l ρ] at h ⊢
      refine ⟨hFE l ρ h.1, fun xs hxs => ⟨(h.2 xs hxs).1, ?_⟩⟩
      have hl2 := (h.2 xs hxs).2; dsimp only [wireEval, Expr.eval, env_get_zero, env_get_succ] at hl2 ⊢
      rw [wireEval_consume_mk_append _ (liftE I Emb tbl stbl (instDynExpr L idA idB mk)) xs ρ _ (fun x => hWE mk (.cons x ρ))]
      refine ⟨⟨hl2.1.1, hl2.1.2.1, fun x hx => ?_⟩, fun prs hprs => ⟨(hl2.2 prs hprs).1, ?_⟩⟩
      · have hx2 := hl2.1.2.2 x hx; rw [compFitsW_lift1_wk1, wireEval_lift1_wk1] at hx2 ⊢; rw [cons_appendEnv, hWE mk (.cons x ρ)]; exact ⟨hFE mk (.cons x ρ) hx2.1, hx2.2⟩
      · have hp2 := (hl2.2 prs hprs).2; try dsimp only [wireEval, Expr.eval, env_get_zero, env_get_succ] at hp2 ⊢
        rw [wireEval_consume_p_append _ (liftC I Emb tbl stbl (instDynComp L idA idB p)) prs xs ρ _ (fun x => hWC p (.cons x ρ))]
        refine ⟨⟨hp2.1.1, hp2.1.2.1, fun pr hpr => ⟨⟨(hp2.1.2.2 pr hpr).1.1, fun x' hx' => ⟨((hp2.1.2.2 pr hpr).1.2 x' hx').1, ?_⟩⟩, (hp2.1.2.2 pr hpr).2⟩⟩, hp2.2⟩
        have hpr2 := ((hp2.1.2.2 pr hpr).1.2 x' hx').2; rw [compFitsW_lift1_wk3] at hpr2 ⊢; exact ih (.cons x' ρ) hpr2
  | foldM _ l z body ih =>
    intro ρ h; dsimp only [elimDynComp, instDynComp, liftC] at h ⊢; rw [hQF l, hQF z]
    by_cases hq : (qFree tbl (instDynExpr L idA idB l) && qFree tbl (instDynExpr L idA idB z)) = true
    · have hbw : (fun x acc => wireEval (liftC I Emb tbl stbl (elimDynComp L body)) (.cons x (.cons acc (appendEnv ρ (.cons (idA, idB) .nil))))) =
          fun x acc => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB body)) (.cons x (.cons acc ρ)) := funext fun x => funext fun acc => hWC body (.cons x (.cons acc ρ))
      simp only [hq, ↓reduceIte, compFitsW, DynIdBase.elimDynExpr_eval L idA idB l ρ, DynIdBase.elimDynExpr_eval L idA idB z ρ, hbw] at h ⊢
      exact ⟨h.1, exprFitsW_elimDynExpr emb hWin idA idB l ρ h.2.1, exprFitsW_elimDynExpr emb hWin idA idB z ρ h.2.2.1,
        fun j hj x hx acc hacc => ⟨(h.2.2.2 j hj x hx acc hacc).1, ih (.cons x (.cons acc ρ)) (h.2.2.2 j hj x hx acc hacc).2⟩⟩
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, compFitsW, hWE l ρ] at h ⊢
      refine ⟨hFE l ρ h.1, fun xs hxs => ⟨(h.2 xs hxs).1, ?_⟩⟩
      have hl2 := (h.2 xs hxs).2; simp only [Comp.wk1, wireEval_wk1, compFitsW_wk1, hWE z ρ] at hl2 ⊢
      refine ⟨hFE z ρ hl2.1, fun zv hzv => ⟨(hl2.2 zv hzv).1, ?_⟩⟩
      have hz2 := (hl2.2 zv hzv).2; dsimp only [Expr.eval, env_get_zero, env_get_succ] at hz2 ⊢
      rw [wireEval_lift2_wk2_append _ (liftC I Emb tbl stbl (instDynComp L idA idB body)) zv xs ρ _ (fun x acc => hWC body (.cons x (.cons acc ρ)))]
      refine ⟨hz2.1, hz2.2.1, hz2.2.2.1, fun j hj x hx acc hacc => ?_⟩
      have hb2 := hz2.2.2.2 j hj x hx acc hacc; rw [compFitsW_lift2_wk2] at hb2 ⊢; exact ⟨hb2.1, ih (.cons x (.cons acc ρ)) hb2.2⟩

end FitsTransfer

/-- Context-independent extra-time charge of `.lIds66` elimination at `(idA, idB)` under `E`. -/
@[expose] def lIdsRhsExtra {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) (E : ExtCode O) (idA idB : IdentityKey) : ℕ :=
  let e0 : Expr O [.unit, IdsT ℓ Pt] (ReductionDsl.B 66) :=
    L.mkPure (.bytesCat 33 33) (.pair (L.mkPure .idKeySerialize (.fst (.var (.succ .zero)))) (L.mkPure .idKeySerialize (.snd (.var (.succ .zero)))))
  let e1 : Expr O [.unit, IdsT ℓ Pt] (ReductionDsl.B 66) :=
    L.mkPure (.bytesCat 33 33) (.pair (L.mkPure .idKeySerialize (.snd (.var (.succ .zero)))) (L.mkPure .idKeySerialize (.fst (.var (.succ .zero)))))
  max (exprExtra E e0 (.cons () (.cons (idA, idB) .nil))) (exprExtra E e1 (.cons () (.cons (idA, idB) .nil)))

section ExtraTransfer

variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}

private theorem exprExtra_lids_rhs_le (L : PureOpLift ℓ Pt O) (E : ExtCode O) (idA idB : IdentityKey) (odd : Bool)
    {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ) :
    exprExtra E (lidsRhsExpr L odd Γ) (.cons () (appendEnv ρ (.cons (idA, idB) .nil))) ≤ lIdsRhsExtra L E idA idB := by
  let ξ : ∀ ⦃u⦄, Var [.unit, IdsT ℓ Pt] u → Var (.unit :: (Γ ++ [IdsT ℓ Pt])) u
    | _, .zero => .zero
    | _, .succ .zero => .succ (botVar Γ)
    | _, .succ (.succ v) => nomatch v
  have hξ : ∀ ⦃u⦄ (v : Var [.unit, IdsT ℓ Pt] u), (Env.cons () (appendEnv ρ (.cons (idA, idB) .nil))).get (ξ v) = (Env.cons () (.cons (idA, idB) .nil)).get v := fun _ v => by
    rcases v with _ | (_ | v) <;> first | rfl | exact DynIdBase.appendEnv_get_botVar (u := IdsT ℓ Pt) ρ (idA, idB) | exact nomatch v
  have hmk : ∀ (a b : Expr O [.unit, IdsT ℓ Pt] (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt))),
      L.mkPure (.bytesCat 33 33) (.pair (L.mkPure .idKeySerialize (a.renameM ξ)) (L.mkPure .idKeySerialize (b.renameM ξ))) =
        (L.mkPure (.bytesCat 33 33) (.pair (L.mkPure .idKeySerialize a) (L.mkPure .idKeySerialize b))).renameM ξ := fun a b => by
    erw [L.renameM_mkPure ξ (.bytesCat 33 33)]
    change L.mkPure (.bytesCat 33 33) (.pair _ _) = L.mkPure (.bytesCat 33 33) (.pair ((L.mkPure .idKeySerialize _).renameM ξ) ((L.mkPure .idKeySerialize _).renameM ξ))
    rw [L.renameM_mkPure ξ .idKeySerialize, L.renameM_mkPure ξ .idKeySerialize]
  cases odd
  · have hren : lidsRhsExpr L false Γ = (L.mkPure (.bytesCat 33 33) (.pair (L.mkPure .idKeySerialize (.snd (.var (.succ .zero)))) (L.mkPure .idKeySerialize (.fst (.var (.succ .zero))))) : Expr O [.unit, IdsT ℓ Pt] (ReductionDsl.B 66)).renameM ξ :=
      hmk (.snd (.var (.succ .zero))) (.fst (.var (.succ .zero)))
    rw [hren]; erw [exprExtra_renameM_eq E _ hξ]; exact le_max_right _ _
  · have hren : lidsRhsExpr L true Γ = (L.mkPure (.bytesCat 33 33) (.pair (L.mkPure .idKeySerialize (.fst (.var (.succ .zero)))) (L.mkPure .idKeySerialize (.snd (.var (.succ .zero))))) : Expr O [.unit, IdsT ℓ Pt] (ReductionDsl.B 66)).renameM ξ :=
      hmk (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))
    rw [hren]; erw [exprExtra_renameM_eq E _ hξ]; exact le_max_left _ _

theorem exprExtra_elimDynExpr_le {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) (E : ExtCode O) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t) (ρ : Env Γ),
      exprExtra E (elimDynExpr L e) (appendEnv ρ (.cons (idA, idB) .nil)) ≤ exprExtra E (instDynExpr L idA idB e) ρ + lIdsRhsExtra L E idA idB * maxLIdsE e := by
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; simp [elimDynExpr, instDynExpr, exprExtra, maxLIdsE]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    intro ρ; have := ih ρ; simp only [elimDynExpr, instDynExpr, exprExtra, maxLIdsE]; omega
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    intro ρ; have := iha ρ; have := ihb ρ; simp only [elimDynExpr, instDynExpr, exprExtra, maxLIdsE]; nlinarith
  | letE a _ iha ihb =>
    intro ρ; have := iha ρ; have := ihb (.cons ((instDynExpr L idA idB a).eval ρ) ρ)
    simp only [elimDynExpr, instDynExpr, exprExtra, DynIdBase.elimDynExpr_eval L idA idB a ρ, cons_appendEnv, maxLIdsE]; nlinarith
  | ite _ a b ihc iha ihb =>
    intro ρ; have := ihc ρ; have := iha ρ; have := ihb ρ
    have := Nat.mul_le_mul_left (lIdsRhsExtra L E idA idB) (le_max_left (maxLIdsE a) (maxLIdsE b))
    have := Nat.mul_le_mul_left (lIdsRhsExtra L E idA idB) (le_max_right (maxLIdsE a) (maxLIdsE b))
    simp only [elimDynExpr, instDynExpr, exprExtra, maxLIdsE]; rw [Nat.mul_add]; omega
  | caseOpt c a b ihc iha ihb =>
    intro ρ; have := ihc ρ; simp only [elimDynExpr, instDynExpr, exprExtra, DynIdBase.elimDynExpr_eval L idA idB c ρ, maxLIdsE]
    cases (instDynExpr L idA idB c).eval ρ with
    | none => have := iha ρ; have : maxLIdsE a ≤ max (maxLIdsE a) (maxLIdsE b) := le_max_left _ _; dsimp only [Option.elim_none]; nlinarith
    | some xv => have := ihb (.cons xv ρ); have : maxLIdsE b ≤ max (maxLIdsE a) (maxLIdsE b) := le_max_right _ _; dsimp only [Option.elim_some]; rw [cons_appendEnv]; nlinarith
  | caseSum c a b ihc iha ihb =>
    intro ρ; have := ihc ρ; simp only [elimDynExpr, instDynExpr, exprExtra, DynIdBase.elimDynExpr_eval L idA idB c ρ, maxLIdsE]
    cases (instDynExpr L idA idB c).eval ρ with
    | inl xv => have := iha (.cons xv ρ); have : maxLIdsE a ≤ max (maxLIdsE a) (maxLIdsE b) := le_max_left _ _; dsimp only [Sum.elim_inl]; rw [cons_appendEnv]; nlinarith
    | inr yv => have := ihb (.cons yv ρ); have : maxLIdsE b ≤ max (maxLIdsE a) (maxLIdsE b) := le_max_right _ _; dsimp only [Sum.elim_inr]; rw [cons_appendEnv]; nlinarith
  | tset _ _ _ ihc iha ihb => intro ρ; have := ihc ρ; have := iha ρ; have := ihb ρ; simp only [elimDynExpr, instDynExpr, exprExtra, maxLIdsE]; nlinarith
  | findB K a b iha ihb | anyB K a b iha ihb | mapB K a b iha ihb =>
    intro ρ; have := iha ρ
    have := loopX_le_add_const K ((instDynExpr L idA idB a).eval ρ)
      (fun x => exprExtra E (elimDynExpr L b) (.cons x (appendEnv ρ (.cons (idA, idB) .nil))))
      (fun x => exprExtra E (instDynExpr L idA idB b) (.cons x ρ)) (lIdsRhsExtra L E idA idB * maxLIdsE b) (fun x _ => by rw [cons_appendEnv]; exact ihb (.cons x ρ))
    simp only [elimDynExpr, instDynExpr, exprExtra, DynIdBase.elimDynExpr_eval L idA idB a ρ, maxLIdsE]; nlinarith
  | foldrB K a b c iha ihb ihc =>
    intro ρ; have := iha ρ; have := ihb ρ
    have hce : (fun x acc => (elimDynExpr L c).eval (.cons x (.cons acc (appendEnv ρ (.cons (idA, idB) .nil))))) =
        fun x acc => (instDynExpr L idA idB c).eval (.cons x (.cons acc ρ)) := funext fun x => funext fun acc => DynIdBase.elimDynExpr_eval L idA idB c (.cons x (.cons acc ρ))
    have hfr : ∀ (xs : List _) (z : _),
        foldrX (fun x acc => (instDynExpr L idA idB c).eval (.cons x (.cons acc ρ))) (fun x acc => exprExtra E (elimDynExpr L c) (.cons x (.cons acc (appendEnv ρ (.cons (idA, idB) .nil))))) xs z ≤
        foldrX (fun x acc => (instDynExpr L idA idB c).eval (.cons x (.cons acc ρ))) (fun x acc => exprExtra E (instDynExpr L idA idB c) (.cons x (.cons acc ρ))) xs z + xs.length * (lIdsRhsExtra L E idA idB * maxLIdsE c) := by
      intro xs z; induction xs with
      | nil => simp [foldrX]
      | cons x xs ihxs => simp only [foldrX, List.length_cons]; have := ihc (.cons x (.cons (xs.foldr (fun x acc => (instDynExpr L idA idB c).eval (.cons x (.cons acc ρ))) z) ρ)); rw [cons_appendEnv, cons_appendEnv]; nlinarith
    have := hfr (((instDynExpr L idA idB a).eval ρ).take K) ((instDynExpr L idA idB b).eval ρ)
    have := Nat.mul_le_mul_right (lIdsRhsExtra L E idA idB * maxLIdsE c) (List.length_take_le K ((instDynExpr L idA idB a).eval ρ))
    simp only [elimDynExpr, instDynExpr, exprExtra, DynIdBase.elimDynExpr_eval L idA idB a ρ, DynIdBase.elimDynExpr_eval L idA idB b ρ, hce, maxLIdsE]; nlinarith
  | op o a iha =>
    intro ρ; rcases o with o | (isB | odd)
    · have := iha ρ; simp only [elimDynExpr, instDynExpr, exprExtra, DynIdBase.elimDynExpr_eval L idA idB a ρ, maxLIdsE]; omega
    · have := iha ρ; dsimp only [elimDynExpr, instDynExpr]
      rw [emb.mkPure_eq .idKeyOfPbytes, cast_op_exprExtra E _ (emb.hdom _) (emb.hcod _), emb.mkPure_eq (.pbytesLit 32 _), cast_op_exprExtra E _ (emb.hdom _) (emb.hcod _)]
      cases isB <;> simp only [↓reduceIte, Bool.false_eq_true, exprExtra, maxLIdsE] <;> omega
    · dsimp only [dynExtOps] at a iha ⊢; have := iha ρ; change exprExtra E (.letE (elimDynExpr L a) (lidsRhsExpr L odd _)) _ ≤ _
      dsimp only [instDynExpr, maxLIdsE]; rw [emb.mkPure_eq (.bytesLit 66 _), cast_op_exprExtra E _ (emb.hdom _) (emb.hcod _)]
      have := exprExtra_lids_rhs_le L E idA idB odd ρ; dsimp only [exprExtra]
      have hunit : (elimDynExpr L a).eval (appendEnv ρ (.cons (idA, idB) .nil)) = () := Subsingleton.elim _ ()
      rw [hunit]; nlinarith

private theorem exactX_bind_le_add {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) (hfin : GsuppFiniteAll I A) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ₁ Γ₂ : List (Ty S)} {u v : Ty S} (c₁ : Comp O I Γ₁ u) (c₂ : Comp O I Γ₂ u) (k₁ : Comp O I (u :: Γ₁) v) (k₂ : Comp O I (u :: Γ₂) v)
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂) (C₁ C₂ C : ℕ) (hw : wireEval c₁ ρ₁ = wireEval c₂ ρ₂)
    (hc : exactX A E EC c₁ ρ₁ ≤ exactX A E EC c₂ ρ₂ + C₁) (hk : ∀ x ∈ gsupp I A (wireEval c₂ ρ₂), exactX A E EC k₁ (.cons x ρ₁) ≤ exactX A E EC k₂ (.cons x ρ₂) + C₂)
    (hC : C₁ + C₂ ≤ C) : exactX A E EC (.bind c₁ k₁) ρ₁ ≤ exactX A E EC (.bind c₂ k₂) ρ₂ + C := by
  dsimp only [exactX]; rw [hw]
  have hs : sSup ((fun x => exactX A E EC k₁ (.cons x ρ₁)) '' gsupp I A (wireEval c₂ ρ₂)) ≤
      sSup ((fun x => exactX A E EC k₂ (.cons x ρ₂)) '' gsupp I A (wireEval c₂ ρ₂)) + C₂ :=
    nat_sSup_le fun _ hv => by
      rcases hv with ⟨x, hx, rfl⟩
      exact (hk x hx).trans (Nat.add_le_add_right (le_csSup ((hfin _).image (fun x => exactX A E EC k₂ (.cons x ρ₂))).bddAbove ⟨x, hx, rfl⟩) C₂)
  omega

private theorem foldM_sSup_le_add {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) (hfin : GsuppFiniteAll I A) {α : Type} {u : Ty S} (K : ℕ) (xs : List α)
    (step : α → u.denote → OracleComp (unifSpec + wireSpec I) u.denote) (z0 : u.denote) (f₁ f₂ : α → u.denote → ℕ) (C : ℕ)
    (hf : ∀ x acc, f₁ x acc ≤ f₂ x acc + C) :
    sSup {v | ∃ k < K, ∃ x ∈ xs.take K, ∃ acc ∈ gsupp I A (_root_.ReductionDsl.foldML step z0 (xs.take k)), v = f₁ x acc} ≤
      sSup {v | ∃ k < K, ∃ x ∈ xs.take K, ∃ acc ∈ gsupp I A (_root_.ReductionDsl.foldML step z0 (xs.take k)), v = f₂ x acc} + C :=
  nat_sSup_le fun _ hv => by
    rcases hv with ⟨k, hk, x, hx, acc, hacc, rfl⟩
    exact (hf x acc).trans (Nat.add_le_add_right (le_csSup (bdd_fold_local K (xs.take K) (fun k => gsupp I A (_root_.ReductionDsl.foldML step z0 (xs.take k))) f₂ (fun _ => hfin _)) ⟨k, hk, x, hx, acc, hacc, rfl⟩) C)

private theorem iter_sSup_le_add {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) (hfin : GsuppFiniteAll I A) {u : Ty S} (n : ℕ) (x0 : u.denote)
    (step : u.denote → OracleComp (unifSpec + wireSpec I) u.denote) (f₁ f₂ : u.denote → ℕ) (C : ℕ) (hf : ∀ a, f₁ a ≤ f₂ a + C) :
    sSup {v | ∃ k < n, ∃ a ∈ gsupp I A (_root_.ReductionDsl.iterM step k x0), v = f₁ a} ≤
      sSup {v | ∃ k < n, ∃ a ∈ gsupp I A (_root_.ReductionDsl.iterM step k x0), v = f₂ a} + C := by
  have hbdd : BddAbove {v | ∃ k < n, ∃ a ∈ gsupp I A (_root_.ReductionDsl.iterM step k x0), v = f₂ a} :=
    Set.Finite.bddAbove ((Set.finite_Iio n).biUnion fun k _ => (hfin (_root_.ReductionDsl.iterM step k x0)).image f₂) |>.mono
      fun _ ⟨k, hk, a, ha, hv⟩ => hv ▸ Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩
  exact nat_sSup_le fun _ hv => by rcases hv with ⟨k, hk, a, ha, rfl⟩; exact (hf a).trans (Nat.add_le_add_right (le_csSup hbdd ⟨k, hk, a, ha, rfl⟩) C)

private theorem exactX_liftE_of_qFree {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (A : AnsPred (withOpQ I Emb tbl stbl)) (E : ExtCode O) (EC : ExtCodeC O (withOpQ I Emb tbl stbl)) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {e : Expr (dynExtOps O) Γ t} (ρ : Env Γ)
    (hq : qFree tbl (instDynExpr L idA idB e) = true) :
    exactX A E EC (liftE I Emb tbl stbl (elimDynExpr L e)) (appendEnv ρ (.cons (idA, idB) .nil)) ≤
      exactX A E EC (liftE I Emb tbl stbl (instDynExpr L idA idB e)) ρ + lIdsRhsExtra L E idA idB * maxLIdsE e := by
  rw [liftE_of_qFree I Emb tbl stbl _ ((qFree_elimDynExpr_eq L tbl (emb_qFree_pure emb tbl hTbl) idA idB e).trans hq), liftE_of_qFree I Emb tbl stbl _ hq]
  exact exprExtra_elimDynExpr_le emb E idA idB e ρ

theorem exactX_liftE_elimDynExpr_le {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (A : AnsPred (withOpQ I Emb tbl stbl)) (hfin : GsuppFiniteAll (withOpQ I Emb tbl stbl) A)
    (E : ExtCode O) (EC : ExtCodeC O (withOpQ I Emb tbl stbl)) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t) (ρ : Env Γ),
      exactX A E EC (liftE I Emb tbl stbl (elimDynExpr L e)) (appendEnv ρ (.cons (idA, idB) .nil)) ≤
        exactX A E EC (liftE I Emb tbl stbl (instDynExpr L idA idB e)) ρ + lIdsRhsExtra L E idA idB * maxLIdsE e := by
  have hPure := emb_qFree_pure emb tbl hTbl
  have hWE := fun {Γ' t'} e' ρ' => wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB (Γ := Γ') (t := t') e' ρ'
  have hQF := fun {Γ' t'} e' => qFree_elimDynExpr_eq L tbl hPure idA idB (Γ := Γ') (t := t') e'
  set K0 := lIdsRhsExtra L E idA idB
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; simp [elimDynExpr, instDynExpr, liftE, exactX, exprExtra, maxLIdsE]
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
    intro ρ; by_cases hq : qFree tbl (instDynExpr L idA idB a) = true
    · exact exactX_liftE_of_qFree emb I Emb tbl stbl hTbl A E EC idA idB ρ hq
    · have hqF := Bool.eq_false_iff.mpr hq
      simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, (hQF a).trans hqF, hqF, Bool.false_eq_true, ↓reduceIte, maxLIdsE]
      exact exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE a) 0 _ (hWE a ρ) (ih ρ) (fun _ _ => by simp [exactX, exprExtra]) (by omega)
  | letE a b iha ihb =>
    intro ρ; by_cases hq : qFree tbl (instDynExpr L idA idB (.letE a b)) = true
    · exact exactX_liftE_of_qFree emb I Emb tbl stbl hTbl A E EC idA idB ρ hq
    · have hqF := Bool.eq_false_iff.mpr hq; dsimp only [elimDynExpr, instDynExpr, liftE]
      change exactX A E EC (guardQ tbl (elimDynExpr L (.letE a b)) _) _ ≤ exactX A E EC (guardQ tbl (instDynExpr L idA idB (.letE a b)) _) _ + K0 * maxLIdsE (.letE a b)
      simp only [guardQ, (hQF (.letE a b)).trans hqF, hqF, Bool.false_eq_true, ↓reduceIte, maxLIdsE]
      exact exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE a) (K0 * maxLIdsE b) _ (hWE a ρ) (iha ρ) (fun x _ => ihb (.cons x ρ)) (by nlinarith)
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb | tget a b iha ihb =>
    intro ρ; by_cases hq : (qFree tbl (instDynExpr L idA idB a) && qFree tbl (instDynExpr L idA idB b)) = true
    · exact exactX_liftE_of_qFree emb I Emb tbl stbl hTbl A E EC idA idB ρ hq
    · have hqF := Bool.eq_false_iff.mpr hq
      have hqEF : (qFree tbl (elimDynExpr L a) && qFree tbl (elimDynExpr L b)) = false := by rwa [hQF a, hQF b]
      simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, hqEF, hqF, Bool.false_eq_true, ↓reduceIte, maxLIdsE]
      refine exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE a) (K0 * maxLIdsE b) _ (hWE a ρ) (iha ρ) (fun x _ => ?_) (by nlinarith)
      exact exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE b) 0 _
        (by dsimp only [Comp.wk1]; rw [wireEval_wk1, wireEval_wk1]; exact hWE b ρ) (by dsimp only [Comp.wk1]; rw [exactX_wk1, exactX_wk1]; exact ihb ρ) (fun _ _ => by simp [exactX, exprExtra]) (by omega)
  | ite c a b ihc iha ihb =>
    intro ρ; by_cases hq : (qFree tbl (instDynExpr L idA idB c) && qFree tbl (instDynExpr L idA idB a) && qFree tbl (instDynExpr L idA idB b)) = true
    · exact exactX_liftE_of_qFree emb I Emb tbl stbl hTbl A E EC idA idB ρ hq
    · have hqF := Bool.eq_false_iff.mpr hq
      have hqEF : (qFree tbl (elimDynExpr L c) && qFree tbl (elimDynExpr L a) && qFree tbl (elimDynExpr L b)) = false := by rwa [hQF c, hQF a, hQF b]
      simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, hqEF, hqF, Bool.false_eq_true, ↓reduceIte, maxLIdsE]
      refine exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE c) (K0 * max (maxLIdsE a) (maxLIdsE b)) _ (hWE c ρ) (ihc ρ) (fun bv _ => ?_) (by nlinarith)
      have : maxLIdsE a ≤ max (maxLIdsE a) (maxLIdsE b) := le_max_left _ _; have : maxLIdsE b ≤ max (maxLIdsE a) (maxLIdsE b) := le_max_right _ _
      cases bv with
      | false => simp only [exactX, exprExtra, Expr.eval, env_get_zero, Comp.wk1, Bool.false_eq_true, ↓reduceIte]; rw [exactX_wk1, exactX_wk1]; have := ihb ρ; dsimp only [K0] at *; nlinarith
      | true => simp only [exactX, exprExtra, Expr.eval, env_get_zero, Comp.wk1, ↓reduceIte]; rw [exactX_wk1, exactX_wk1]; have := iha ρ; dsimp only [K0] at *; nlinarith
  | caseOpt c a b ihc iha ihb =>
    intro ρ; by_cases hq : (qFree tbl (instDynExpr L idA idB c) && qFree tbl (instDynExpr L idA idB a) && qFree tbl (instDynExpr L idA idB b)) = true
    · exact exactX_liftE_of_qFree emb I Emb tbl stbl hTbl A E EC idA idB ρ hq
    · have hqF := Bool.eq_false_iff.mpr hq
      have hqEF : (qFree tbl (elimDynExpr L c) && qFree tbl (elimDynExpr L a) && qFree tbl (elimDynExpr L b)) = false := by rwa [hQF c, hQF a, hQF b]
      simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, hqEF, hqF, Bool.false_eq_true, ↓reduceIte, maxLIdsE]
      refine exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE c) (K0 * max (maxLIdsE a) (maxLIdsE b)) _ (hWE c ρ) (ihc ρ) (fun ov _ => ?_) (by nlinarith)
      have : maxLIdsE a ≤ max (maxLIdsE a) (maxLIdsE b) := le_max_left _ _; have : maxLIdsE b ≤ max (maxLIdsE a) (maxLIdsE b) := le_max_right _ _
      cases ov with
      | none => dsimp only [exactX, exprExtra, Expr.eval, env_get_zero, Option.elim_none, Comp.wk1]; rw [exactX_wk1, exactX_wk1]; have := iha ρ; dsimp only [K0] at *; nlinarith
      | some xv => dsimp only [exactX, exprExtra, Expr.eval, env_get_zero, Option.elim_some]; rw [exactX_lift1_wk1, exactX_lift1_wk1, cons_appendEnv]; have := ihb (.cons xv ρ); dsimp only [K0] at *; nlinarith
  | caseSum c a b ihc iha ihb =>
    intro ρ; by_cases hq : (qFree tbl (instDynExpr L idA idB c) && qFree tbl (instDynExpr L idA idB a) && qFree tbl (instDynExpr L idA idB b)) = true
    · exact exactX_liftE_of_qFree emb I Emb tbl stbl hTbl A E EC idA idB ρ hq
    · have hqF := Bool.eq_false_iff.mpr hq
      have hqEF : (qFree tbl (elimDynExpr L c) && qFree tbl (elimDynExpr L a) && qFree tbl (elimDynExpr L b)) = false := by rwa [hQF c, hQF a, hQF b]
      simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, hqEF, hqF, Bool.false_eq_true, ↓reduceIte, maxLIdsE]
      refine exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE c) (K0 * max (maxLIdsE a) (maxLIdsE b)) _ (hWE c ρ) (ihc ρ) (fun sv _ => ?_) (by nlinarith)
      have : maxLIdsE a ≤ max (maxLIdsE a) (maxLIdsE b) := le_max_left _ _; have : maxLIdsE b ≤ max (maxLIdsE a) (maxLIdsE b) := le_max_right _ _
      cases sv with
      | inl xv => dsimp only [exactX, exprExtra, Expr.eval, env_get_zero, Sum.elim_inl]; rw [exactX_lift1_wk1, exactX_lift1_wk1, cons_appendEnv]; have := iha (.cons xv ρ); dsimp only [K0] at *; nlinarith
      | inr yv => dsimp only [exactX, exprExtra, Expr.eval, env_get_zero, Sum.elim_inr]; rw [exactX_lift1_wk1, exactX_lift1_wk1, cons_appendEnv]; have := ihb (.cons yv ρ); dsimp only [K0] at *; nlinarith
  | findB K a b iha ihb | anyB K a b iha ihb | mapB K a b iha ihb =>
    intro ρ; by_cases hq : (qFree tbl (instDynExpr L idA idB a) && qFree tbl (instDynExpr L idA idB b)) = true
    · exact exactX_liftE_of_qFree emb I Emb tbl stbl hTbl A E EC idA idB ρ hq
    · have hqF := Bool.eq_false_iff.mpr hq
      have hqEF : (qFree tbl (elimDynExpr L a) && qFree tbl (elimDynExpr L b)) = false := by rwa [hQF a, hQF b]
      simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, hqEF, hqF, Bool.false_eq_true, ↓reduceIte, maxLIdsE]
      refine exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE a) (K0 * (K * maxLIdsE b)) _ (hWE a ρ) (iha ρ) (fun xs _ => ?_) (by nlinarith)
      dsimp only [exactX, exprExtra, Expr.eval, env_get_zero, env_get_succ]
      have hlp := loopX_le_add_const K xs
        (fun x => exactX A E EC ((liftE I Emb tbl stbl (elimDynExpr L b)).renameM (liftRen fun ⦃_⦄ v => .succ v)) (.cons x (.cons xs (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)))))
        (fun x => exactX A E EC ((liftE I Emb tbl stbl (instDynExpr L idA idB b)).renameM (liftRen fun ⦃_⦄ v => .succ v)) (.cons x (.cons xs ρ)))
        (K0 * maxLIdsE b) fun x _ => by rw [exactX_lift1_wk1, exactX_lift1_wk1, cons_appendEnv]; exact ihb (.cons x ρ)
      rw [Nat.zero_add, Nat.zero_add]; exact hlp.trans (Nat.add_le_add_left (by dsimp only [K0]; nlinarith) _)
  | foldrB K a b c iha ihb ihc =>
    intro ρ; by_cases hq : (qFree tbl (instDynExpr L idA idB a) && qFree tbl (instDynExpr L idA idB b) && qFree tbl (instDynExpr L idA idB c)) = true
    · exact exactX_liftE_of_qFree emb I Emb tbl stbl hTbl A E EC idA idB ρ hq
    · have hqF := Bool.eq_false_iff.mpr hq
      have hqEF : (qFree tbl (elimDynExpr L a) && qFree tbl (elimDynExpr L b) && qFree tbl (elimDynExpr L c)) = false := by rwa [hQF a, hQF b, hQF c]
      simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, hqEF, hqF, Bool.false_eq_true, ↓reduceIte, maxLIdsE]
      refine exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE a) (K0 * (maxLIdsE b + K * maxLIdsE c)) _ (hWE a ρ) (iha ρ) (fun xs _ => ?_) (by nlinarith)
      refine exactX_bind_le_add A hfin E EC _ _ _ _ _ _ 0 (K0 * (maxLIdsE b + K * maxLIdsE c)) _ rfl (by dsimp only [exactX, exprExtra, Expr.eval, env_get_zero, env_get_succ, wireEval]; exact le_rfl) (fun rev _ => ?_) (by omega)
      refine exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE b) (K0 * (K * maxLIdsE c)) _
        (by dsimp only [Comp.wk2]; rw [wireEval_wk2, wireEval_wk2]; exact hWE b ρ) (by dsimp only [Comp.wk2]; rw [exactX_wk2, exactX_wk2]; exact ihb ρ) (fun zv _ => ?_) (by nlinarith)
      dsimp only [exactX, exprExtra, Expr.eval, env_get_zero, env_get_succ]
      rw [wireEval_lift2_wk3_append _ (liftE I Emb tbl stbl (instDynExpr L idA idB c)) zv rev xs ρ _ (fun x acc => hWE c (.cons x (.cons acc ρ)))]
      have hmul := Nat.mul_le_mul_left K (foldM_sSup_le_add A hfin K rev
        (fun x acc => wireEval ((liftE I Emb tbl stbl (instDynExpr L idA idB c)).renameM (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ (.succ v))))) (.cons x (.cons acc (.cons zv (.cons rev (.cons xs ρ)))))) zv
        (fun x acc => exactX A E EC ((liftE I Emb tbl stbl (elimDynExpr L c)).renameM (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ (.succ v))))) (.cons x (.cons acc (.cons zv (.cons rev (.cons xs (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))))))))
        (fun x acc => exactX A E EC ((liftE I Emb tbl stbl (instDynExpr L idA idB c)).renameM (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ (.succ v))))) (.cons x (.cons acc (.cons zv (.cons rev (.cons xs ρ))))))
        (K0 * maxLIdsE c) fun x acc => by rw [exactX_lift2_wk3, exactX_lift2_wk3, cons_appendEnv, cons_appendEnv]; exact ihc (.cons x (.cons acc ρ)))
      simp only [Nat.zero_add]; exact hmul.trans (by rw [Nat.mul_add]; exact Nat.add_le_add_left (by dsimp only [K0]; nlinarith) _)
  | tset c a b ihc iha ihb =>
    intro ρ; by_cases hq : (qFree tbl (instDynExpr L idA idB c) && qFree tbl (instDynExpr L idA idB a) && qFree tbl (instDynExpr L idA idB b)) = true
    · exact exactX_liftE_of_qFree emb I Emb tbl stbl hTbl A E EC idA idB ρ hq
    · have hqF := Bool.eq_false_iff.mpr hq
      have hqEF : (qFree tbl (elimDynExpr L c) && qFree tbl (elimDynExpr L a) && qFree tbl (elimDynExpr L b)) = false := by rwa [hQF c, hQF a, hQF b]
      simp only [elimDynExpr, instDynExpr, liftE, guardQ, qFree, hqEF, hqF, Bool.false_eq_true, ↓reduceIte, maxLIdsE]
      refine exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE c) (K0 * (maxLIdsE a + maxLIdsE b)) _ (hWE c ρ) (ihc ρ) (fun cv _ => ?_) (by nlinarith)
      refine exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE a) (K0 * maxLIdsE b) _
        (by dsimp only [Comp.wk1]; rw [wireEval_wk1, wireEval_wk1]; exact hWE a ρ) (by dsimp only [Comp.wk1]; rw [exactX_wk1, exactX_wk1]; exact iha ρ) (fun iv _ => ?_) (by nlinarith)
      exact exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE b) 0 _
        (by dsimp only [Comp.wk2]; rw [wireEval_wk2, wireEval_wk2]; exact hWE b ρ) (by dsimp only [Comp.wk2]; rw [exactX_wk2, exactX_wk2]; exact ihb ρ) (fun _ _ => by simp [exactX, exprExtra]) (by omega)
  | @op Γ₀ o a iha =>
    intro ρ; rcases o with o | (isB | odd)
    · dsimp only [dynExtOps] at a iha ⊢; dsimp only [elimDynExpr, instDynExpr, liftE]
      by_cases ho : (tbl o).isSome = true
      · simp only [ho, ↓reduceDIte, maxLIdsE]
        refine exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE a) 0 _ (hWE a ρ) (iha ρ) (fun xv _ => ?_) (by omega)
        exact exactX_bind_le_add A hfin E EC _ _ _ _ _ _ 0 0 0 rfl (by dsimp only [exactX, exprExtra, Expr.eval, env_get_zero]; exact le_rfl)
          (fun rv _ => by dsimp only [exactX]; erw [postE_exprExtra, postE_exprExtra]; omega) le_rfl
      · simp only [ho, Bool.false_eq_true, ↓reduceDIte]
        by_cases hq : qFree tbl (instDynExpr L idA idB a) = true
        · simp only [guardQ, qFree, ho, (hQF a).trans hq, hq, Bool.not_false, Bool.true_and, ↓reduceIte, exactX]; exact exprExtra_elimDynExpr_le emb E idA idB (.op (Sum.inl o) a) ρ
        · have hqF := Bool.eq_false_iff.mpr hq
          simp only [guardQ, qFree, ho, (hQF a).trans hqF, hqF, Bool.and_false, Bool.false_eq_true, ↓reduceIte, maxLIdsE]
          exact exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE a) 0 _ (hWE a ρ) (iha ρ) (fun _ _ => by dsimp only [exactX, exprExtra, Expr.eval, env_get_zero]; exact le_rfl) (by omega)
    · by_cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.idKey isB)) a)) = true
      · rw [liftE_of_qFree I Emb tbl stbl (elimDynExpr L _) ((hQF (.op (Sum.inr (.idKey isB)) a)).trans hq), liftE_of_qFree I Emb tbl stbl (instDynExpr L idA idB _) hq]
        exact exprExtra_elimDynExpr_le emb E idA idB (.op (Sum.inr (.idKey isB)) a) ρ
      · have hqF := Bool.eq_false_iff.mpr hq
        have haF : qFree tbl (instDynExpr L idA idB a) = false := by dsimp only [instDynExpr] at hqF; rwa [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure] at hqF
        dsimp only [dynExtOps] at a iha ⊢; have h1 := iha ρ; dsimp only [elimDynExpr, instDynExpr, maxLIdsE]
        rw [liftE_letE_rhs_qFree I Emb tbl stbl _ _ ((hQF a).trans haF) (by cases isB <;> rfl),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl .idKeyOfPbytes _ (by rwa [L.qFree_mkPure tbl hPure]),
            liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF]
        dsimp only [exactX]
        exact (Nat.add_le_add h1 (nat_sSup_le (M := 0) fun _ hv => by rcases hv with ⟨⟨⟩, _, rfl⟩; cases isB <;> exact le_rfl)).trans (by dsimp only [K0]; omega)
    · by_cases hq : qFree tbl (instDynExpr L idA idB (.op (Sum.inr (.lIds66 odd)) a)) = true
      · rw [liftE_of_qFree I Emb tbl stbl (elimDynExpr L _) ((hQF (.op (Sum.inr (.lIds66 odd)) a)).trans hq), liftE_of_qFree I Emb tbl stbl (instDynExpr L idA idB _) hq]
        exact exprExtra_elimDynExpr_le emb E idA idB (.op (Sum.inr (.lIds66 odd)) a) ρ
      · have hqF := Bool.eq_false_iff.mpr hq
        have haF : qFree tbl (instDynExpr L idA idB a) = false := by dsimp only [instDynExpr] at hqF; rwa [L.qFree_mkPure tbl hPure] at hqF
        dsimp only [dynExtOps] at a iha ⊢; have h1 := iha ρ
        change exactX A E EC (liftE I Emb tbl stbl (.letE (elimDynExpr L a) (lidsRhsExpr L odd Γ₀))) _ ≤ _
        dsimp only [instDynExpr, maxLIdsE]
        rw [liftE_letE_rhs_qFree I Emb tbl stbl _ _ ((hQF a).trans haF) (qFree_lidsRhsExpr L tbl hPure odd Γ₀), liftE_mkPure_not_qFree emb I Emb tbl stbl hTbl _ _ haF]
        dsimp only [exactX]
        exact (Nat.add_le_add h1 (nat_sSup_le (M := lIdsRhsExtra L E idA idB) fun _ hv => by rcases hv with ⟨⟨⟩, _, rfl⟩; exact exprExtra_lids_rhs_le L E idA idB odd ρ)).trans (by dsimp only [K0]; nlinarith)

/-- **Standard `CompXBExact.exactX` transfer across `liftC ∘ elimDynComp`** (including `.iter`!),
so ANY static `CompXB` certificate transfers directly to a dynamic `CompXB` certificate via
`exactX_le_of_compXB` + `compXB_exactX` (`+ 0` whenever `noLIdsC c = true`)! -/
theorem exactX_liftC_elimDynComp_le {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (A : AnsPred (withOpQ I Emb tbl stbl)) (hfin : GsuppFiniteAll (withOpQ I Emb tbl stbl) A)
    (E : ExtCode O) (EC : ExtCodeC O (withOpQ I Emb tbl stbl)) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t) (ρ : Env Γ),
      exactX A E EC (liftC I Emb tbl stbl (elimDynComp L c)) (appendEnv ρ (.cons (idA, idB) .nil)) ≤
        exactX A E EC (liftC I Emb tbl stbl (instDynComp L idA idB c)) ρ + lIdsRhsExtra L E idA idB * maxLIdsC c := by
  have hPure := emb_qFree_pure emb tbl hTbl
  have hWE := fun {Γ' t'} e' ρ' => wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB (Γ := Γ') (t := t') e' ρ'
  have hWC := fun {Γ' t'} c' ρ' => wireEval_liftC_elimDynComp_eq emb I Emb tbl stbl hTbl idA idB (Γ := Γ') (t := t') c' ρ'
  have hXE := fun {Γ' t'} e' ρ' => exactX_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl A hfin E EC idA idB (Γ := Γ') (t := t') e' ρ'
  have hQF := fun {Γ' t'} e' => qFree_elimDynExpr_eq L tbl hPure idA idB (Γ := Γ') (t := t') e'
  set K0 := lIdsRhsExtra L E idA idB
  intro Γ t c; induction c with
  | ret e => exact hXE e
  | bind c k ihc ihk =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC, maxLIdsC]
    exact exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsC c) (K0 * maxLIdsC k) _ (hWC c ρ) (ihc ρ) (fun x _ => ihk (.cons x ρ)) (by nlinarith)
  | ite b c d ihc ihd =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC, maxLIdsC]; rw [hQF b]
    have : maxLIdsC c ≤ max (maxLIdsC c) (maxLIdsC d) := le_max_left _ _; have : maxLIdsC d ≤ max (maxLIdsC c) (maxLIdsC d) := le_max_right _ _
    by_cases hq : qFree tbl (instDynExpr L idA idB b) = true
    · simp only [hq, ↓reduceIte, exactX, DynIdBase.elimDynExpr_eval L idA idB b ρ]
      have := exprExtra_elimDynExpr_le emb E idA idB b ρ; have := ihc ρ; have := ihd ρ; dsimp only [K0] at *; split_ifs <;> nlinarith
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      refine exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE b) (K0 * max (maxLIdsC c) (maxLIdsC d)) _ (hWE b ρ) (hXE b ρ) (fun bv _ => ?_) (by nlinarith)
      cases bv with
      | false => simp only [exactX, exprExtra, Expr.eval, env_get_zero, Comp.wk1, Bool.false_eq_true, ↓reduceIte]; rw [exactX_wk1, exactX_wk1]; have := ihd ρ; dsimp only [K0] at *; nlinarith
      | true => simp only [exactX, exprExtra, Expr.eval, env_get_zero, Comp.wk1, ↓reduceIte]; rw [exactX_wk1, exactX_wk1]; have := ihc ρ; dsimp only [K0] at *; nlinarith
  | caseOpt b c d ihc ihd =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC, maxLIdsC]; rw [hQF b]
    have : maxLIdsC c ≤ max (maxLIdsC c) (maxLIdsC d) := le_max_left _ _; have : maxLIdsC d ≤ max (maxLIdsC c) (maxLIdsC d) := le_max_right _ _
    by_cases hq : qFree tbl (instDynExpr L idA idB b) = true
    · simp only [hq, ↓reduceIte, exactX, DynIdBase.elimDynExpr_eval L idA idB b ρ]; have := exprExtra_elimDynExpr_le emb E idA idB b ρ
      cases (instDynExpr L idA idB b).eval ρ with
      | none => have := ihc ρ; dsimp only [Option.elim_none, K0] at *; nlinarith
      | some xv => have := ihd (.cons xv ρ); dsimp only [Option.elim_some]; rw [cons_appendEnv]; dsimp only [K0] at *; nlinarith
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      refine exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE b) (K0 * max (maxLIdsC c) (maxLIdsC d)) _ (hWE b ρ) (hXE b ρ) (fun ov _ => ?_) (by nlinarith)
      cases ov with
      | none => dsimp only [exactX, exprExtra, Expr.eval, env_get_zero, Option.elim_none, Comp.wk1]; rw [exactX_wk1, exactX_wk1]; have := ihc ρ; dsimp only [K0] at *; nlinarith
      | some xv => dsimp only [exactX, exprExtra, Expr.eval, env_get_zero, Option.elim_some]; rw [exactX_lift1_wk1, exactX_lift1_wk1, cons_appendEnv]; have := ihd (.cons xv ρ); dsimp only [K0] at *; nlinarith
  | caseSum b c d ihc ihd =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC, maxLIdsC]; rw [hQF b]
    have : maxLIdsC c ≤ max (maxLIdsC c) (maxLIdsC d) := le_max_left _ _; have : maxLIdsC d ≤ max (maxLIdsC c) (maxLIdsC d) := le_max_right _ _
    by_cases hq : qFree tbl (instDynExpr L idA idB b) = true
    · simp only [hq, ↓reduceIte, exactX, DynIdBase.elimDynExpr_eval L idA idB b ρ]; have := exprExtra_elimDynExpr_le emb E idA idB b ρ
      cases (instDynExpr L idA idB b).eval ρ with
      | inl xv => have := ihc (.cons xv ρ); dsimp only [Sum.elim_inl]; rw [cons_appendEnv]; dsimp only [K0] at *; nlinarith
      | inr yv => have := ihd (.cons yv ρ); dsimp only [Sum.elim_inr]; rw [cons_appendEnv]; dsimp only [K0] at *; nlinarith
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      refine exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE b) (K0 * max (maxLIdsC c) (maxLIdsC d)) _ (hWE b ρ) (hXE b ρ) (fun sv _ => ?_) (by nlinarith)
      cases sv with
      | inl xv => dsimp only [exactX, exprExtra, Expr.eval, env_get_zero, Sum.elim_inl]; rw [exactX_lift1_wk1, exactX_lift1_wk1, cons_appendEnv]; have := ihc (.cons xv ρ); dsimp only [K0] at *; nlinarith
      | inr yv => dsimp only [exactX, exprExtra, Expr.eval, env_get_zero, Sum.elim_inr]; rw [exactX_lift1_wk1, exactX_lift1_wk1, cons_appendEnv]; have := ihd (.cons yv ρ); dsimp only [K0] at *; nlinarith
  | sample s e =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC, maxLIdsC]; rw [hQF e]
    by_cases hs : (stbl s).isSome = true <;> simp only [hs, Bool.false_eq_true, ↓reduceDIte] <;> by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
    · simp only [hq, ↓reduceIte, exactX]; dsimp only [withOpQ, Sum.elim]; rw [DynIdBase.elimDynExpr_eval L idA idB e ρ]; have := exprExtra_elimDynExpr_le emb E idA idB e ρ; dsimp only [K0] at *; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]; exact exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE e) 0 _ (hWE e ρ) (hXE e ρ) (fun _ _ => by dsimp only [exactX, exprExtra, Expr.eval, env_get_zero]; exact le_rfl) (by omega)
    · simp only [hq, ↓reduceIte, exactX]; dsimp only [withOpQ, Sum.elim]; rw [DynIdBase.elimDynExpr_eval L idA idB e ρ]; have := exprExtra_elimDynExpr_le emb E idA idB e ρ; dsimp only [K0] at *; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]; exact exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE e) 0 _ (hWE e ρ) (hXE e ρ) (fun _ _ => by dsimp only [exactX, exprExtra, Expr.eval, env_get_zero]; exact le_rfl) (by omega)
  | query _ e =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC, maxLIdsC]; rw [hQF e]
    by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
    · simp only [hq, ↓reduceIte, exactX]; dsimp only [withOpQ, Sum.elim]; rw [DynIdBase.elimDynExpr_eval L idA idB e ρ]; have := exprExtra_elimDynExpr_le emb E idA idB e ρ; dsimp only [K0] at *; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]; exact exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE e) 0 _ (hWE e ρ) (hXE e ρ) (fun _ _ => by dsimp only [exactX, exprExtra, Expr.eval, env_get_zero]; exact le_rfl) (by omega)
  | iter n e body ih =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC, maxLIdsC]; rw [hQF e]
    by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
    · have hbw : (fun a => wireEval (liftC I Emb tbl stbl (elimDynComp L body)) (.cons a (appendEnv ρ (.cons (idA, idB) .nil)))) =
          fun a => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB body)) (.cons a ρ) := funext fun a => hWC body (.cons a ρ)
      simp only [hq, ↓reduceIte, exactX, DynIdBase.elimDynExpr_eval L idA idB e ρ, hbw]
      have hmul := Nat.mul_le_mul_left n (iter_sSup_le_add A hfin n ((instDynExpr L idA idB e).eval ρ)
        (fun a => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB body)) (.cons a ρ))
        (fun a => exactX A E EC (liftC I Emb tbl stbl (elimDynComp L body)) (.cons a (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))))
        (fun a => exactX A E EC (liftC I Emb tbl stbl (instDynComp L idA idB body)) (.cons a ρ))
        (K0 * maxLIdsC body) (fun a => by rw [cons_appendEnv]; exact ih (.cons a ρ)))
      exact (Nat.add_le_add (exprExtra_elimDynExpr_le emb E idA idB e ρ) hmul).trans (by dsimp only [K0]; nlinarith)
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      refine exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE e) (K0 * (n * maxLIdsC body)) _ (hWE e ρ) (hXE e ρ) (fun ev _ => ?_) (by nlinarith)
      dsimp only [exactX, exprExtra, Expr.eval, env_get_zero, env_get_succ]
      rw [wireEval_lift1_wk1_append _ (liftC I Emb tbl stbl (instDynComp L idA idB body)) ev ρ _ (fun a => hWC body (.cons a ρ))]
      have hmul := Nat.mul_le_mul_left n (iter_sSup_le_add A hfin n ev
        (fun a => wireEval ((liftC I Emb tbl stbl (instDynComp L idA idB body)).renameM (liftRen fun ⦃_⦄ v => .succ v)) (.cons a (.cons ev ρ)))
        (fun a => exactX A E EC ((liftC I Emb tbl stbl (elimDynComp L body)).renameM (liftRen fun ⦃_⦄ v => .succ v)) (.cons a (.cons ev (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)))))
        (fun a => exactX A E EC ((liftC I Emb tbl stbl (instDynComp L idA idB body)).renameM (liftRen fun ⦃_⦄ v => .succ v)) (.cons a (.cons ev ρ)))
        (K0 * maxLIdsC body) fun a => by rw [exactX_lift1_wk1, exactX_lift1_wk1, cons_appendEnv]; exact ih (.cons a ρ))
      rw [Nat.zero_add, Nat.zero_add]; exact hmul.trans (by dsimp only [K0]; rw [Nat.mul_add]; exact Nat.add_le_add_left (by nlinarith) _)
  | findM K l body ih | anyM K l body ih | mapM K l body ih =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC, maxLIdsC]; rw [hQF l]
    by_cases hq : qFree tbl (instDynExpr L idA idB l) = true
    · simp only [hq, ↓reduceIte, exactX, DynIdBase.elimDynExpr_eval L idA idB l ρ]
      have hlp := loopX_le_add_const K ((instDynExpr L idA idB l).eval ρ)
        (fun x => exactX A E EC (liftC I Emb tbl stbl (elimDynComp L body)) (.cons x (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))))
        (fun x => exactX A E EC (liftC I Emb tbl stbl (instDynComp L idA idB body)) (.cons x ρ))
        (K0 * maxLIdsC body) (fun x _ => by rw [cons_appendEnv]; exact ih (.cons x ρ))
      exact (Nat.add_le_add (exprExtra_elimDynExpr_le emb E idA idB l ρ) hlp).trans (by dsimp only [K0]; nlinarith)
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      refine exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE l) (K0 * (K * maxLIdsC body)) _ (hWE l ρ) (hXE l ρ) (fun xs _ => ?_) (by nlinarith)
      dsimp only [exactX, exprExtra, Expr.eval, env_get_zero, env_get_succ]
      have hlp := loopX_le_add_const K xs
        (fun x => exactX A E EC ((liftC I Emb tbl stbl (elimDynComp L body)).renameM (liftRen fun ⦃_⦄ v => .succ v)) (.cons x (.cons xs (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)))))
        (fun x => exactX A E EC ((liftC I Emb tbl stbl (instDynComp L idA idB body)).renameM (liftRen fun ⦃_⦄ v => .succ v)) (.cons x (.cons xs ρ)))
        (K0 * maxLIdsC body) fun x _ => by rw [exactX_lift1_wk1, exactX_lift1_wk1, cons_appendEnv]; exact ih (.cons x ρ)
      rw [Nat.zero_add, Nat.zero_add]; exact hlp.trans (Nat.add_le_add_left (by dsimp only [K0]; nlinarith) _)
  | consumeFirstM K l p mk ih =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC, maxLIdsC]; rw [hQF l, hQF mk]
    by_cases hq : (qFree tbl (instDynExpr L idA idB l) && qFree tbl (instDynExpr L idA idB mk)) = true
    · simp only [hq, ↓reduceIte, exactX, DynIdBase.elimDynExpr_eval L idA idB l ρ]
      have hlp := loopX_le_add_const K ((instDynExpr L idA idB l).eval ρ)
        (fun x => exactX A E EC (liftC I Emb tbl stbl (elimDynComp L p)) (.cons x (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))) + exprExtra E (elimDynExpr L mk) (.cons x (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))))
        (fun x => exactX A E EC (liftC I Emb tbl stbl (instDynComp L idA idB p)) (.cons x ρ) + exprExtra E (instDynExpr L idA idB mk) (.cons x ρ))
        (K0 * (maxLIdsC p + maxLIdsE mk)) fun x _ => by rw [cons_appendEnv]; have := ih (.cons x ρ); have := exprExtra_elimDynExpr_le emb E idA idB mk (.cons x ρ); dsimp only [K0] at *; nlinarith
      exact (Nat.add_le_add (exprExtra_elimDynExpr_le emb E idA idB l ρ) hlp).trans (by dsimp only [K0]; nlinarith)
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      refine exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE l) (K0 * (K * (maxLIdsC p + maxLIdsE mk))) _ (hWE l ρ) (hXE l ρ) (fun xs _ => ?_) (by nlinarith)
      refine exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * (K * maxLIdsE mk)) (K0 * (K * maxLIdsC p)) _
        (by dsimp only [wireEval, Expr.eval, env_get_zero, env_get_succ]; rw [wireEval_consume_mk_append _ (liftE I Emb tbl stbl (instDynExpr L idA idB mk)) xs ρ _ (fun x => hWE mk (.cons x ρ))])
        (by have hlpMk := loopX_le_add_const K xs
              (fun x => exactX A E EC (.bind ((liftE I Emb tbl stbl (elimDynExpr L mk)).renameM (liftRen fun ⦃_⦄ v => .succ v)) (.ret (.pair (.var (.succ .zero)) (.var .zero)))) (.cons x (.cons xs (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)))))
              (fun x => exactX A E EC (.bind ((liftE I Emb tbl stbl (instDynExpr L idA idB mk)).renameM (liftRen fun ⦃_⦄ v => .succ v)) (.ret (.pair (.var (.succ .zero)) (.var .zero)))) (.cons x (.cons xs ρ)))
              (K0 * maxLIdsE mk) fun x _ => exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE mk) 0 (K0 * maxLIdsE mk)
                (by rw [wireEval_lift1_wk1, wireEval_lift1_wk1, cons_appendEnv]; exact hWE mk (.cons x ρ))
                (by rw [exactX_lift1_wk1, exactX_lift1_wk1, cons_appendEnv]; exact hXE mk (.cons x ρ)) (fun _ _ => by simp [exactX, exprExtra]) (by omega)
            dsimp only [exactX, exprExtra, Expr.eval, env_get_zero, env_get_succ] at hlpMk ⊢; simp only [Nat.add_zero, Nat.zero_add] at hlpMk ⊢
            exact hlpMk.trans (Nat.add_le_add_left (by dsimp only [K0]; nlinarith) _))
        (fun prs _ => ?_) (by nlinarith)
      exact exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * (K * maxLIdsC p)) 0 _
        (by dsimp only [wireEval, Expr.eval, env_get_zero, env_get_succ]; rw [wireEval_consume_p_append _ (liftC I Emb tbl stbl (instDynComp L idA idB p)) prs xs ρ _ (fun x => hWC p (.cons x ρ))])
        (by have hlpP := loopX_le_add_const K prs
              (fun pr => exactX A E EC (.bind (.ret (.fst (.var .zero))) ((liftC I Emb tbl stbl (elimDynComp L p)).renameM (liftRen fun ⦃_⦄ v => .succ (.succ (.succ v))))) (.cons pr (.cons prs (.cons xs (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))))))
              (fun pr => exactX A E EC (.bind (.ret (.fst (.var .zero))) ((liftC I Emb tbl stbl (instDynComp L idA idB p)).renameM (liftRen fun ⦃_⦄ v => .succ (.succ (.succ v))))) (.cons pr (.cons prs (.cons xs ρ))))
              (K0 * maxLIdsC p) fun pr _ => exactX_bind_le_add A hfin E EC _ _ _ _ _ _ 0 (K0 * maxLIdsC p) (K0 * maxLIdsC p)
                rfl (by dsimp only [exactX, exprExtra]; exact le_rfl) (fun x' _ => by rw [exactX_lift1_wk3, exactX_lift1_wk3, cons_appendEnv]; exact ih (.cons x' ρ)) (by omega)
            dsimp only [exactX, exprExtra, Expr.eval, env_get_zero, env_get_succ] at hlpP ⊢; simp only [Nat.add_zero, Nat.zero_add] at hlpP ⊢
            exact hlpP.trans (Nat.add_le_add_left (by dsimp only [K0]; nlinarith) _))
        (fun _ _ => by dsimp only [exactX, exprExtra, Expr.eval, env_get_zero, env_get_succ]; omega) (by omega)
  | foldM K l z body ih =>
    intro ρ; dsimp only [elimDynComp, instDynComp, liftC, maxLIdsC]; rw [hQF l, hQF z]
    by_cases hq : (qFree tbl (instDynExpr L idA idB l) && qFree tbl (instDynExpr L idA idB z)) = true
    · have hbw : (fun x acc => wireEval (liftC I Emb tbl stbl (elimDynComp L body)) (.cons x (.cons acc (appendEnv ρ (.cons (idA, idB) .nil))))) =
          fun x acc => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB body)) (.cons x (.cons acc ρ)) := funext fun x => funext fun acc => hWC body (.cons x (.cons acc ρ))
      simp only [hq, ↓reduceIte, exactX, DynIdBase.elimDynExpr_eval L idA idB l ρ, DynIdBase.elimDynExpr_eval L idA idB z ρ, hbw]
      have hmul := Nat.mul_le_mul_left K (foldM_sSup_le_add A hfin K ((instDynExpr L idA idB l).eval ρ)
        (fun x acc => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB body)) (.cons x (.cons acc ρ))) ((instDynExpr L idA idB z).eval ρ)
        (fun x acc => exactX A E EC (liftC I Emb tbl stbl (elimDynComp L body)) (.cons x (.cons acc (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)))))
        (fun x acc => exactX A E EC (liftC I Emb tbl stbl (instDynComp L idA idB body)) (.cons x (.cons acc ρ)))
        (K0 * maxLIdsC body) fun x acc => by rw [cons_appendEnv, cons_appendEnv]; exact ih (.cons x (.cons acc ρ)))
      exact (Nat.add_le_add (Nat.add_le_add (exprExtra_elimDynExpr_le emb E idA idB l ρ) (exprExtra_elimDynExpr_le emb E idA idB z ρ)) hmul).trans (by dsimp only [K0]; nlinarith)
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      refine exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE l) (K0 * (maxLIdsE z + K * maxLIdsC body)) _ (hWE l ρ) (hXE l ρ) (fun xs _ => ?_) (by nlinarith)
      refine exactX_bind_le_add A hfin E EC _ _ _ _ _ _ (K0 * maxLIdsE z) (K0 * (K * maxLIdsC body)) _
        (by dsimp only [Comp.wk1]; rw [wireEval_wk1, wireEval_wk1]; exact hWE z ρ) (by dsimp only [Comp.wk1]; rw [exactX_wk1, exactX_wk1]; exact hXE z ρ) (fun zv _ => ?_) (by nlinarith)
      dsimp only [exactX, exprExtra, Expr.eval, env_get_zero, env_get_succ]
      rw [wireEval_lift2_wk2_append _ (liftC I Emb tbl stbl (instDynComp L idA idB body)) zv xs ρ _ (fun x acc => hWC body (.cons x (.cons acc ρ)))]
      have hmul := Nat.mul_le_mul_left K (foldM_sSup_le_add A hfin K xs
        (fun x acc => wireEval ((liftC I Emb tbl stbl (instDynComp L idA idB body)).renameM (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ v)))) (.cons x (.cons acc (.cons zv (.cons xs ρ))))) zv
        (fun x acc => exactX A E EC ((liftC I Emb tbl stbl (elimDynComp L body)).renameM (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ v)))) (.cons x (.cons acc (.cons zv (.cons xs (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)))))))
        (fun x acc => exactX A E EC ((liftC I Emb tbl stbl (instDynComp L idA idB body)).renameM (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ v)))) (.cons x (.cons acc (.cons zv (.cons xs ρ)))))
        (K0 * maxLIdsC body) fun x acc => by rw [exactX_lift2_wk2, exactX_lift2_wk2, cons_appendEnv, cons_appendEnv]; exact ih (.cons x (.cons acc ρ)))
      simp only [Nat.zero_add]; exact hmul.trans (by dsimp only [K0]; rw [Nat.mul_add]; exact Nat.add_le_add_left (by nlinarith) _)

end ExtraTransfer

end Computational.Proofs.WordRAM.Session.ElimDynTransfer
