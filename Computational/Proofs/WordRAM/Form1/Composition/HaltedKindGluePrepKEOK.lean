/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`PrepFuel` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue
-- proof-setup: allow-public-import (`filterB` in exported `prepB` / `prepFuel`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepFilterKEOK
-- proof-setup: allow-public-import (`SetupFits32` in exported statements)
public import Computational.Specifications.Pqxdh.Security.AbstractInSec
-- proof-setup: allow-public-import (`isStruct` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Prep-walk glue fuel of the halted DR step (`HaltedKindGluePrepKEOK`, #67 H7 assembly)

Untrusted, proofs only. Proves the outer `prepLocalSmE2EE` `KEOK` walk, `prepOuterB_le_1000_prepCost`,
`noop_keok`, `qenc_idx_le`, and `prepFuel`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepKEOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup SetupFits32)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open CryptoVerification.E2E.Costed (FinT PB e2eOps e2eSig smQT)
open _root_.ReductionDsl (Env Expr Ops Sig Ty Var atomicSig atomicE2EOps atomicPureOps
  AtomicPureOp bits)
open WordRAM.Compile.ExtAssembleC (QueryCode)
open WordRAM.Compile.NatRange (Sat)
open WordRAM.Compile.CodeSizeDepth (ExprOps)
open WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open WordRAM.Compile.Interface (EnvFitsW exprFitsW opFitsK)
open WordRAM.Compile.Templates.BlobEqW (blobEqExtra_pbytes_le)
open WordRAM.Native.PqLay (aEnc)
open WordRAM.Session.SessLiftSOK (aEnc_pbytes_length)
open WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open ReductionDsl.CostAlg.Work (exprWork loopX foldrX_le_mul)
open PureifyOps (IsPureE2EOp exprUnInl)
open Inst1 (compKindIface hwPos)
open HaltedKindSimBase (pureifyExpr rkPureOpW)
open HaltedKindSimExpr (KEOK KEOK.caseOpt KEOK.letE KEOK.pair KEOK.pure)
open HaltedKindDrSimSOKD (KEOK.appLiftE KEOK.conseq KEOK.ite)
open HaltedKindKiQueryOkKEOKRo (KEOK.caseOptEq KEOK.letEq KEOK.mono KEOK.struct isStruct
  isStruct_fits isStruct_noOps)
open HaltedKindSimExprNqAnd (KEOK.and KEOK.not)
open HaltedKindPureSubprogsSOKDKi (exprFitsW_pureifyExpr exprOps_noOps_pureifyExpr
  exprWork_eq_zero_of_noOps)
open HaltedKindReachSplit (kindDrvShpK kindReach_iff)
open HaltedKindReachInst (kindQTot)
open HaltedCompNativeChain (mpArgsOfBundle)
open HaltedInst (e2eTargetGameCodecSat)
open HaltedKindGluePrepFilterKEOK (SmQCtLe filterB filterLocalSmQuery_lift_keok
  smQCtLe_of_qenc)
open HaltedKindStepWalk (KO nInstOf prepE stOps stepCtx topE topT)
open HaltedKindH7AsmGlue (Pre2 PrepFuel)
open E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget onlineClampedBudget_q_total_le)
open E2E.Dsl.HaltedDrSessionLifter (castExprTy liftE2EExpr liftE2EOp liftPureOp)
open E2E.Dsl.PqxdhSimTypes (eAny eCaseOpt eLet ext_refl_wk ext_step_wk orE v)
open E2E.Dsl.TablesHonest (e2ePureOp)
open E2E.Dsl.M2Interfaces (e2eGsTy)
open E2E.Dsl.M3Interfaces (e2eInstMetaTy e2eMirrorPrinEntryTy e2eModelInstTy respNotRevealedE)
open E2E.Dsl.LocalSessionStepAux (emptySmRespE filterLocalSmQueryE listGetOptE listSetE
  setInstMetaAcceptE)
open E2E.Dsl.LocalSessionStep (corrTblOfListE drvInstCleanDrvStateE
  instIkACorrListE instIkACorrTblE)
open E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open E2E.Dsl.HaltedDrSessionSimDispatch (prepLocalSmInTy prepLocalSmE2EE)
open Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar wk1Expr_eval)
open SpecLemmas.Reductions.E2E.CompositionCostedTables (sidT)

/-- Dynamic work of the outer `prepLocalSmE2EE` glue (all ops outside `filterLocalSmQueryE`). -/
@[expose] def prepOuterB (b : QueryBudget) : ℕ :=
  60800 * (onlineClampedBudget b).q_total + 4800

/-- Every iteration of `instIkACorrTblE`'s `.anyB` executes `.pbytesEq 32 32` (`cost = 64`), so
`prepOuterB b` is absorbed by `1000 * (prepLocalSmE2EE …).cost`. -/
theorem prepOuterB_le_1000_prepCost {S : Setup} {ℓ : ℕ}
    {P : SignalPqxdh.Primitives} {C : CryptoGames.LibsignalSession.Crypto}
    {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {Pt : Type} {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    (b : QueryBudget) (nInst : ℕ) :
    prepOuterB b ≤
      1000 * (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) nInst
        (onlineClampedBudget b).q_total (onlineClampedBudget b).q_total).cost := by
  let q := (onlineClampedBudget b).q_total
  let eIk := instIkACorrListE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
    (encT := encT) q q (Γ := [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ])
    (.fst .v1) (.fst (.fst (.snd .v1))) (.fst (.snd (.fst .v2))) (.fst (.fst (.fst .v2)))
  have hp64 : (e2eOps ℓ P C K decT encT).cost (.inl (.pbytesEq 32 32)) = 64 := rfl
  have hf1 : (e2eOps ℓ P C K decT encT).cost (.inl (.finVal S.N_id)) = 1 := rfl
  have hany : 64 * q + 5 ≤ eIk.cost := by
    dsimp only [eIk, instIkACorrListE, instIkACorrTblE, eLet, orE, eAny, e2ePureOp, v, Expr.v1,
      Expr.v2, Expr.cost]
    rw [hp64, hf1]; omega
  have hprep : eIk.cost ≤ (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) nInst q q).cost := by
    unfold prepLocalSmE2EE
    dsimp only [eIk, Expr.cost]
    omega
  unfold prepOuterB; change 60800 * q + 4800 ≤ 1000 * (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P)
    (C := C) (K := K) (decT := decT) (encT := encT) nInst q q).cost; omega

section Leaves

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
local notation "EE" => Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
set_option hygiene false in
local notation "KO" => KEOK S ℓ w cap MP hWin qc Q_dom

private theorem env_get_zero_a {S₀ : Sig} {Γ₀ : List (Ty S₀)} {t₀ : Ty S₀}
    (x : t₀.denote) (ρ : Env Γ₀) : (Env.cons x ρ).get .zero = x := rfl

private theorem env_get_succ_a {S₀ : Sig} {Γ₀ : List (Ty S₀)} {t₀ u₀ : Ty S₀}
    (x : u₀.denote) (ρ : Env Γ₀) (i : Var Γ₀ t₀) : (Env.cons x ρ).get (.succ i) = ρ.get i := rfl

omit [BitCodec Pt] in
private theorem fits_ioW (hWin : RAMWordWindow w) {X : ℕ} (hX : X ≤ 2 ^ 40) :
    Fits w (opFitsK * w * (X + 1)) := by
  have h1 : opFitsK * w * (X + 1) < 2 ^ 64 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left opFitsK hWin.2) (Nat.add_le_add_right hX 1)
    simp only [opFitsK] at this ⊢; omega
  exact h1.trans_le (Nat.pow_le_pow_right (by norm_num) hWin.1)

omit [BitCodec Pt] in
private theorem bits_fin_div {N : ℕ} (hN : N ≤ 2 ^ 32) (u : Fin N) : bits u.val / 256 = 0 := by
  have h1 : Nat.log 2 u.val ≤ Nat.log 2 (2 ^ 32) := Nat.log_mono_right (by omega)
  rw [Nat.log_pow (by norm_num)] at h1
  simp only [bits]
  omega

omit [BitCodec Pt] in
private theorem finVal_ioW {N : ℕ} (hN : N ≤ 2 ^ 32) (u : Fin N) :
    (atomicPureOps ℓ Pt).ioW (.finVal N) u = 2 := by
  change (bits u.val / 256 + 1) + (bits u.val / 256 + 1) = 2; rw [bits_fin_div hN u]

omit [BitCodec Pt] in
private theorem fits_finVal (hWin : RAMWordWindow w) {N : ℕ} (hN : N ≤ 2 ^ 32) (u : Fin N) :
    Fits w u.val ∧ Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.finVal N) u + 1)) :=
  ⟨(show u.val < 2 ^ 64 by have := u.isLt; omega).trans_le (Nat.pow_le_pow_right (by norm_num) hWin.1),
   by rw [finVal_ioW (ℓ := ℓ) (Pt := Pt) hN u]; exact fits_ioW hWin (by norm_num)⟩

private theorem finVal_work {N : ℕ} (hN : N ≤ 2 ^ 32) (u : Fin N) :
    rkPureOpW ℓ Pt w (.finVal N) u = 4800 := by
  change 1600 * 1 + 1600 * (atomicPureOps ℓ Pt).ioW (.finVal N) u = 4800
  rw [finVal_ioW (ℓ := ℓ) (Pt := Pt) hN u]

omit [BitCodec Pt] in
private theorem finEq_ioW {N : ℕ} (hN : N ≤ 2 ^ 32) (a : Fin N × Fin N) :
    (atomicPureOps ℓ Pt).ioW (.finEq N) a = 4 := by
  change (1 + (bits a.1.val / 256 + 1) + (bits a.2.val / 256 + 1)) + 1 = 4
  rw [bits_fin_div hN a.1, bits_fin_div hN a.2]

private theorem finEq_work {N : ℕ} (hN : N ≤ 2 ^ 32) (a : Fin N × Fin N) :
    rkPureOpW ℓ Pt w (.finEq N) a = 9600 := by
  change 1600 * 2 + 1600 * (atomicPureOps ℓ Pt).ioW (.finEq N) a = 9600
  rw [finEq_ioW (ℓ := ℓ) (Pt := Pt) hN a]

private theorem pbytesEq32_work_le (hWin : RAMWordWindow w) {pa pb : List UInt8}
    (hb : Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) pb) :
    rkPureOpW ℓ Pt w (.pbytesEq 32 32) (pa, pb) ≤ 32000 := by
  have hblen : (aEnc ℓ Pt (.pbytes 32) pb).length ≤ 2 ^ 17 := hb.2
  rw [aEnc_pbytes_length] at hblen
  have hmin : min pa.length pb.length ≤ 14563 := (Nat.min_le_right _ _).trans (by omega)
  have hdiv : min pa.length pb.length / w ≤ 14563 / 64 :=
    (Nat.div_le_div_left hWin.1 (by norm_num)).trans (Nat.div_le_div_right hmin)
  have := blobEqExtra_pbytes_le w pa pb
  dsimp only [rkPureOpW]; omega

/-- Generic op-free leaf (`B = 0` or any `B`). -/
theorem noop_keok {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : AE Γ t) (h0 : ExprOps (fun _ => False) e) {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hq : ∀ ρ, P ρ → Q ρ (e.eval ρ)) : KO P e Q B := by
  have hpure : ExprOps IsPureE2EOp e := ExprOps.mono (fun _ hf => hf.elim) e h0
  refine KEOK.pure e hpure (fun ρ hp hρ => (exprFitsW_pureifyExpr _ _ _).2 (hfits ρ hp hρ))
    (fun ρ hp _ => hq ρ hp) (fun ρ _ _ => ?_)
  rw [exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hpure h0)]; exact Nat.zero_le B

private theorem struct_keok {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : AE Γ t) (hc : isStruct e = true)
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (hq : ∀ ρ, P ρ → Q ρ (e.eval ρ)) : KO P e Q B :=
  KEOK.mono (KEOK.struct e hc hq) (Nat.zero_le B)

omit [BitCodec Pt] in
private theorem foldr_cnt_fst {α β : Type} (g : α → ℕ × β → β) (z : β) :
    ∀ l : List α, (l.foldr (fun y acc => (acc.1 + 1, g y acc)) (0, z)).1 = l.length
  | [] => rfl
  | _ :: l => by simp only [List.foldr_cons, foldr_cnt_fst g z l, List.length_cons]

omit [BitCodec Pt] in
private theorem foldr_cons_snd_len {α : Type} (f : α → ℕ × List α → α) :
    ∀ l : List α, (l.foldr (fun y acc => (acc.1 + 1, f y acc :: acc.2)) (0, [])).2.length = l.length
  | [] => rfl
  | _ :: l => by simp only [List.foldr_cons, List.length_cons, foldr_cons_snd_len f l]

omit [BitCodec Pt] in
private theorem foldr_opt_mem {α : Type} (p : α → ℕ × Option α → Bool) :
    ∀ (xs : List α) (y : α),
      (xs.foldr (fun x acc => (acc.1 + 1, if p x acc then some x else acc.2)) (0, none)).2 =
        some y → y ∈ xs
  | [], _, h => by simp at h
  | x :: xs, y, h => by
      rw [List.foldr_cons] at h
      dsimp only at h
      split at h
      · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (foldr_opt_mem p xs y h)

private theorem listGetOpt_lift_keok {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (K : ℕ) (lE : EE Γ (.list t)) (iE : EE Γ .nat)
    (hl : isStruct (liftE2EExpr (Pt := Pt) lE) = true)
    (hi : isStruct (liftE2EExpr (Pt := Pt) iE) = true)
    (hF : ∀ ρ, P ρ → Fits w (K + 1 + (liftE2EExpr (Pt := Pt) iE).eval ρ)) :
    KO P (liftE2EExpr (Pt := Pt) (listGetOptE K lE iE))
      (fun ρ y => y = (liftE2EExpr (Pt := Pt) (listGetOptE K lE iE)).eval ρ) 0 := by
  refine noop_keok _ ?_ (fun ρ hp _ => ?_) (fun _ _ => rfl)
  · simp only [listGetOptE, liftE2EExpr, ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3, and_true]
    exact ⟨isStruct_noOps _ hl, isStruct_noOps _ hi⟩
  · have hFle : ∀ m, m ≤ K + 1 + (liftE2EExpr (Pt := Pt) iE).eval ρ → Fits w m := fun m hm => by
      have := hF ρ hp
      unfold Fits at this ⊢
      omega
    simp only [listGetOptE, liftE2EExpr, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      Env.get, liftVar, isStruct_fits w (aEnc ℓ Pt) _ ρ hl, isStruct_fits w (aEnc ℓ Pt) _ ρ hi,
      foldr_cnt_fst, true_and, and_true, hFle K (by omega), hFle 0 (by omega), hFle 1 (by omega)]
    intro j _ _
    have := List.length_take_le K ((liftE2EExpr (Pt := Pt) lE).eval ρ)
    simp only [List.length_drop]
    exact ⟨hFle _ (by omega), ⟨hFle _ (by omega), hFle _ (by omega)⟩, by split <;> trivial⟩

omit [BitCodec Pt] in
private theorem loopX_le_mul_mem {α : Type} (K c : ℕ) (xs : List α) {f : α → ℕ}
    (hf : ∀ x ∈ xs, f x ≤ c) : loopX K xs f ≤ K * c := by
  unfold loopX
  have h1 : ((xs.take K).map f).sum ≤ ((xs.take K).map f).length • c :=
    List.sum_le_length_nsmul _ c fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact hf x (List.mem_of_mem_take hx)
  rw [List.length_map, smul_eq_mul] at h1
  exact h1.trans (Nat.mul_le_mul_right c (List.length_take_le K xs))

private theorem KEOK.letEval {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ea : AE Γ a} {eb : AE (a :: Γ) b} {Ba Bb : ℕ}
    (ha : KO P ea (fun ρ x => x = ea.eval ρ) Ba)
    (hb : KO (fun ρ' => P (envTl ρ') ∧ envHd ρ' = ea.eval (envTl ρ')) eb
      (fun ρ' y => y = eb.eval ρ') Bb) :
    KO P (.letE ea eb) (fun ρ y => y = (Expr.letE ea eb).eval ρ) (Ba + Bb) :=
  KEOK.letEq ha (KEOK.conseq hb (fun _ h _ => h) (fun ρ' _ hp' _ hy => by
    cases ρ'
    dsimp only [envHd_cons, envTl_cons, Expr.eval] at hp' hy ⊢
    exact hp'.2 ▸ hy) le_rfl)

private theorem KEOK.letPure0 {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ea : AE Γ a} {eb : AE (a :: Γ) b} {Bb : ℕ}
    (hc : isStruct ea = true)
    (hb : KO (fun ρ' => P (envTl ρ') ∧ envHd ρ' = ea.eval (envTl ρ')) eb
      (fun ρ' y => y = eb.eval ρ') Bb) :
    KO P (.letE ea eb) (fun ρ y => y = (Expr.letE ea eb).eval ρ) Bb :=
  Nat.zero_add Bb ▸ KEOK.letEval (Ba := 0) (struct_keok ea hc fun _ _ => rfl) hb

private theorem KEOK.caseOptEval {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ee : AE Γ (.opt a)} {en : AE Γ t} {es : AE (a :: Γ) t} {Be Bbody : ℕ}
    (he : KO P ee (fun ρ x => x = ee.eval ρ) Be)
    (hn : KO (fun ρ => P ρ ∧ none = ee.eval ρ) en (fun ρ y => y = en.eval ρ) Bbody)
    (hs : KO (fun ρ' => P (envTl ρ') ∧ some (envHd ρ') = ee.eval (envTl ρ')) es
      (fun ρ' y => y = es.eval ρ') Bbody) :
    KO P (.caseOpt ee en es) (fun ρ y => y = (Expr.caseOpt ee en es).eval ρ) (Be + Bbody) :=
  KEOK.caseOptEq he
    (KEOK.conseq hn (fun _ h _ => h) (fun _ _ hp _ hy => by
      dsimp only [Expr.eval]; exact hp.2 ▸ hy) le_rfl)
    (KEOK.conseq hs (fun _ h _ => h) (fun ρ' _ hp' _ hy => by
      cases ρ'
      dsimp only [envHd_cons, envTl_cons, Expr.eval] at hp' hy ⊢
      exact hp'.2 ▸ hy) le_rfl)

private theorem KEOK.caseOpt0 {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ee : AE Γ (.opt a)} {en : AE Γ t} {es : AE (a :: Γ) t} {Bbody : ℕ}
    (he : KO P ee (fun ρ x => x = ee.eval ρ) 0) (hn : isStruct en = true)
    (hs : KO (fun ρ' => P (envTl ρ') ∧ some (envHd ρ') = ee.eval (envTl ρ')) es
      (fun ρ' y => y = es.eval ρ') Bbody) :
    KO P (.caseOpt ee en es) (fun ρ y => y = (Expr.caseOpt ee en es).eval ρ) Bbody :=
  Nat.zero_add Bbody ▸ KEOK.caseOptEval he (struct_keok en hn fun _ _ => rfl) hs

private theorem KEOK.iteEval {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ec : AE Γ .bool} {ea eb : AE Γ t} {Bc Bbody : ℕ}
    (hc : KO P ec (fun ρ x => x = ec.eval ρ) Bc)
    (ha : KO P ea (fun ρ y => y = ea.eval ρ) Bbody)
    (hb : KO P eb (fun ρ y => y = eb.eval ρ) Bbody) :
    KO P (.ite ec ea eb) (fun ρ y => y = (Expr.ite ec ea eb).eval ρ) (Bc + Bbody) :=
  KEOK.ite hc ha hb fun ρ y _ =>
    ⟨fun hct hya => by change y = if ec.eval ρ = true then ea.eval ρ else eb.eval ρ; simp [← hct, hya],
     fun hcf hyb => by change y = if ec.eval ρ = true then ea.eval ρ else eb.eval ρ; simp [← hcf, hyb]⟩

private theorem respNotRevealed_lift_keok (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (nCorr : ℕ) (hFn : Fits w nCorr)
    (imE : EE Γ (e2eInstMetaTy S ℓ))
    (revE : EE Γ (.list (.prod (FinT S.N_id) (FinT S.N_recv))))
    (him : isStruct (liftE2EExpr (Pt := Pt) imE) = true)
    (hrev : isStruct (liftE2EExpr (Pt := Pt) revE) = true) :
    KO P (liftE2EExpr (Pt := Pt) (respNotRevealedE nCorr imE revE))
      (fun ρ y => y = (liftE2EExpr (Pt := Pt) (respNotRevealedE nCorr imE revE)).eval ρ)
      (19200 * nCorr) := by
  unfold respNotRevealedE eLet eCaseOpt eAny e2ePureOp
  dsimp only [v, ext_refl_wk, ext_step_wk, liftE2EExpr, castExprTy, liftE2EOp, liftPureOp]
  refine KEOK.letPure0 (by simp [isStruct, him, hrev]) ?_
  refine KEOK.pure _ (by simp [ExprOps, IsPureE2EOp]) (fun ρ _ _ => ?_) (fun _ _ _ => rfl)
    (fun ρ _ _ => ?_)
  · rcases ρ with _ | ⟨pVal, _⟩
    dsimp only [pureifyExpr, exprUnInl, exprFitsW, Expr.eval, liftVar, env_get_zero_a, env_get_succ_a]
    refine ⟨trivial, ?_⟩
    rcases pVal.1.2.2.1 with _ | _; · trivial
    dsimp only [liftVar, env_get_zero_a, env_get_succ_a]; refine ⟨trivial, ?_⟩
    rcases pVal.1.2.2.2.1 with _ | _; · trivial
    dsimp only [liftVar, env_get_zero_a, env_get_succ_a]; refine ⟨trivial, ?_⟩
    by_cases h1 : pVal.1.1 = true
    · simp only [h1, ↓reduceIte]
    · simp only [h1]
      refine ⟨hFn, trivial, fun _ _ => ⟨⟨⟨trivial, trivial⟩, trivial, ?_⟩,
        ⟨trivial, trivial⟩, trivial, ?_⟩⟩
      · rw [finEq_ioW (ℓ := ℓ) (Pt := Pt) hS.1]; exact fits_ioW hWin (by norm_num)
      · rw [finEq_ioW (ℓ := ℓ) (Pt := Pt) hS.2.1]; exact fits_ioW hWin (by norm_num)
  · rcases ρ with _ | ⟨pVal, _⟩
    dsimp only [pureifyExpr, exprUnInl, exprWork, Expr.eval, liftVar, env_get_zero_a, env_get_succ_a]
    rcases pVal.1.2.2.1 with _ | _
    · change 0 + 0 ≤ _; omega
    rcases pVal.1.2.2.2.1 with _ | _
    · change 0 + (0 + 0) ≤ _; omega
    dsimp only [Option.elim]; simp only [Nat.zero_add, Nat.max_eq_right (Nat.zero_le _)]
    exact (loopX_le_mul_mem nCorr 19200 pVal.2 fun _ _ => by
      rw [finEq_work (ℓ := ℓ) (Pt := Pt) (w := w) hS.1,
        finEq_work (ℓ := ℓ) (Pt := Pt) (w := w) hS.2.1]).trans (by omega)

private theorem drvInstClean_lift_keok (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (K nCorr : ℕ) (hFn : Fits w nCorr)
    (revE : EE Γ (.list (.prod (FinT S.N_id) (FinT S.N_recv))))
    (instsE : EE Γ (.list (e2eModelInstTy S ℓ)))
    (instMetaE : EE Γ (.list (e2eInstMetaTy S ℓ))) (ixE : EE Γ .nat)
    (hrev : isStruct (liftE2EExpr (Pt := Pt) revE) = true)
    (hinsts : isStruct (liftE2EExpr (Pt := Pt) instsE) = true)
    (hmetas : isStruct (liftE2EExpr (Pt := Pt) instMetaE) = true)
    (hix : isStruct (liftE2EExpr (Pt := Pt) ixE) = true)
    (hFK : ∀ ρ, P ρ → Fits w (K + 1 + (liftE2EExpr (Pt := Pt) ixE).eval ρ)) :
    KO P (liftE2EExpr (Pt := Pt) (drvInstCleanDrvStateE K nCorr revE instsE instMetaE ixE))
      (fun ρ y => y =
        (liftE2EExpr (Pt := Pt) (drvInstCleanDrvStateE K nCorr revE instsE instMetaE ixE)).eval ρ)
      (19200 * nCorr) := by
  unfold drvInstCleanDrvStateE eLet eCaseOpt
  dsimp only [v, ext_refl_wk, ext_step_wk, liftE2EExpr]
  refine KEOK.letPure0 (by simp [isStruct, hrev, hinsts, hmetas, hix]) ?_
  refine KEOK.caseOpt0 (listGetOpt_lift_keok K (.fst (.snd (.var .zero)))
    (.snd (.snd (.snd (.var .zero)))) rfl rfl fun ρ' hp' => by
      match ρ', hp' with
      | .cons _ ρ0, ⟨hP0, hx0⟩ =>
        dsimp only [envHd_cons, envTl_cons, Expr.eval] at hP0 hx0; exact hx0 ▸ hFK ρ0 hP0) rfl ?_
  refine KEOK.caseOpt0 (listGetOpt_lift_keok K (.fst (.snd (.snd (.var (.succ .zero)))))
    (.snd (.snd (.snd (.var (.succ .zero))))) rfl rfl fun ρ'' hp'' => by
      match ρ'', hp'' with
      | .cons _ (.cons _ ρ0), ⟨⟨hP0, hx0⟩, _⟩ =>
        dsimp only [envHd_cons, envTl_cons, Expr.eval] at hP0 hx0; exact hx0 ▸ hFK ρ0 hP0) rfl ?_
  exact Nat.zero_add (19200 * nCorr) ▸ KEOK.and (Ba := 0) (struct_keok _ rfl fun _ _ => rfl)
    (respNotRevealed_lift_keok hS nCorr hFn (.var .zero) (.fst (.var (.succ (.succ .zero)))) rfl rfl)
    (fun _ _ _ _ h1 h2 => by subst h1 h2; rfl)

private theorem corrTbl_lift_keok (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (nCorr : ℕ) (hFn : Fits w nCorr)
    (cpE : EE Γ (.list (FinT S.N_id)))
    (hcp : isStruct (liftE2EExpr (Pt := Pt) cpE) = true) :
    KO P (liftE2EExpr (Pt := Pt) (corrTblOfListE nCorr cpE))
      (fun ρ y => y = (liftE2EExpr (Pt := Pt) (corrTblOfListE nCorr cpE)).eval ρ)
      (4800 * nCorr) := by
  have hpure : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) (corrTblOfListE nCorr cpE)) :=
    ⟨ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ hcp),
      trivial, trivial, ⟨trivial, trivial⟩, trivial⟩
  refine KEOK.pure _ hpure (fun ρ _ _ => ?_) (fun _ _ _ => rfl) (fun ρ _ _ => ?_)
  · have hcpF : exprFitsW w (aEnc ℓ Pt) (pureifyExpr (liftE2EExpr (Pt := Pt) cpE) hpure.1) ρ := by
      rw [exprFitsW_pureifyExpr]; exact isStruct_fits w (aEnc ℓ Pt) _ ρ hcp
    exact ⟨hFn, hcpF, trivial, fun _ u _ => ⟨trivial, ⟨trivial, fits_finVal (ℓ := ℓ) (Pt := Pt) hWin hS.1 u⟩, trivial⟩⟩
  · have hcpW := exprWork_eq_zero_of_noOps (rkPureOpW ℓ Pt w) _ ρ
      (exprOps_noOps_pureifyExpr _ hpure.1 (isStruct_noOps _ hcp))
    change exprWork (rkPureOpW ℓ Pt w)
      (.foldrB nCorr (pureifyExpr (liftE2EExpr (Pt := Pt) cpE) hpure.1) (.tconst (.bool false))
        (.tset (.var (.succ .zero))
          (Expr.op (O := atomicPureOps ℓ Pt) (AtomicPureOp.finVal S.N_id) (.var .zero))
          (.bool true))) ρ ≤ _
    dsimp only [exprWork]; rw [hcpW, Nat.zero_add, Nat.mul_comm 4800 nCorr]
    apply foldrX_le_mul; intro x _
    dsimp only [Expr.eval, env_get_zero_a]
    have := finVal_work (ℓ := ℓ) (Pt := Pt) (w := w) hS.1 x; omega

private theorem instIkACorr_lift_keok (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (nCorr nPrins : ℕ) (hFc : Fits w nCorr)
    (hFp : Fits w nPrins) (sidE : EE Γ (sidT S)) (ikE : EE Γ (PB 32))
    (cpE : EE Γ (.list (FinT S.N_id))) (prE : EE Γ (.list (e2eMirrorPrinEntryTy S)))
    (hsid : isStruct (liftE2EExpr (Pt := Pt) sidE) = true)
    (hik : isStruct (liftE2EExpr (Pt := Pt) ikE) = true)
    (hcp : isStruct (liftE2EExpr (Pt := Pt) cpE) = true)
    (hpr : isStruct (liftE2EExpr (Pt := Pt) prE) = true)
    (hPre : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) ((liftE2EExpr (Pt := Pt) ikE).eval ρ) ∧
      ∀ pe ∈ (liftE2EExpr (Pt := Pt) prE).eval ρ,
        Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) pe.2) :
    KO P (liftE2EExpr (Pt := Pt) (instIkACorrListE nCorr nPrins sidE ikE cpE prE))
      (fun ρ y => y =
        (liftE2EExpr (Pt := Pt) (instIkACorrListE nCorr nPrins sidE ikE cpE prE)).eval ρ)
      (4800 * nCorr + (36800 * nPrins + 4800)) := by
  unfold instIkACorrListE instIkACorrTblE eLet orE eCaseOpt eAny e2ePureOp
  dsimp only [v, ext_refl_wk, ext_step_wk, liftE2EExpr, castExprTy, liftE2EOp, liftPureOp]
  refine KEOK.letEval (Ba := 4800 * nCorr) (Bb := 36800 * nPrins + 4800) ?_ ?_
  · refine KEOK.conseq
      (KEOK.pair (struct_keok _ hsid (B := 0) fun _ _ => rfl)
        (KEOK.pair (struct_keok _ hik (B := 0) fun _ _ => rfl)
          (KEOK.pair (corrTbl_lift_keok hS nCorr hFc cpE hcp)
            (struct_keok _ hpr (B := 0) fun _ _ => rfl))))
      (fun _ h _ => h) (fun _ _ _ _ ⟨ha, hb, hc, hd⟩ =>
        Prod.ext ha.symm (Prod.ext hb.symm (Prod.ext hc hd.symm))) (by omega)
  refine KEOK.letPure0 rfl (KEOK.letPure0 rfl (KEOK.letPure0 rfl (KEOK.letPure0 rfl ?_)))
  refine KEOK.mono (KEOK.not (KEOK.and (Ba := 4800) (Bb := 36800 * nPrins)
    (KEOK.not (KEOK.caseOpt0 (struct_keok _ rfl fun _ _ => rfl) rfl ?_)
      fun _ _ _ h => congrArg Bool.not h.symm)
    (KEOK.not ?_ fun _ _ _ h => congrArg Bool.not h)
    (fun _ _ _ _ h1 h2 => by subst h1 h2; rfl)) fun _ _ _ h => congrArg Bool.not h) (by omega)
  · refine KEOK.pure _ (by simp [ExprOps, IsPureE2EOp]) (fun ρ _ _ => ?_) (fun _ _ _ => rfl)
      (fun ρ _ _ => ?_)
    · rcases ρ with _ | ⟨u, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
      dsimp only [pureifyExpr, exprUnInl, exprFitsW, Expr.eval, liftVar, env_get_zero_a, env_get_succ_a]
      exact ⟨trivial, trivial, fits_finVal (ℓ := ℓ) (Pt := Pt) hWin hS.1 u⟩
    · rcases ρ with _ | ⟨u, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
      dsimp only [pureifyExpr, exprUnInl, exprWork, Expr.eval, liftVar, env_get_zero_a, env_get_succ_a]
      change 0 + (0 + rkPureOpW ℓ Pt w (.finVal S.N_id) u) ≤ 4800
      rw [finVal_work (ℓ := ℓ) (Pt := Pt) (w := w) hS.1 u]
  · refine KEOK.pure _ (by simp [ExprOps, IsPureE2EOp]) (fun ρ hp _ => ?_) (fun _ _ _ => rfl)
      (fun ρ hp _ => ?_)
    · rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ0⟩⟩⟩⟩⟩
      obtain ⟨⟨⟨⟨⟨hP0, hargs⟩, _⟩, hikV⟩, _⟩, hprV⟩ := hp
      dsimp only [envHd_cons, envTl_cons, Expr.eval, env_get_zero_a, env_get_succ_a,
        liftVar] at hP0 hargs hikV hprV
      subst hargs hikV hprV; obtain ⟨hikSat, hprSat⟩ := hPre ρ0 hP0
      dsimp only [pureifyExpr, exprUnInl, exprFitsW, Expr.eval, liftVar, env_get_zero_a, env_get_succ_a]
      refine ⟨hFp, trivial, fun pe hpe => ?_⟩
      have hpe1 : (pe.2.length + 31) / 32 ≤ 500 := (hprSat pe (List.mem_of_mem_take hpe)).1
      have hik1 : (((liftE2EExpr (Pt := Pt) ikE).eval ρ0).length + 31) / 32 ≤ 500 := hikSat.1
      exact ⟨⟨⟨trivial, trivial⟩, trivial, fits_ioW hWin (by
          show (1 + ((pe.2.length + 31) / 32 + 1) +
            ((((liftE2EExpr (Pt := Pt) ikE).eval ρ0).length + 31) / 32 + 1)) + 1 ≤ 2 ^ 40; omega)⟩,
        trivial, trivial, fits_finVal (ℓ := ℓ) (Pt := Pt) hWin hS.1 pe.1⟩
    · rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ0⟩⟩⟩⟩⟩
      obtain ⟨⟨⟨⟨⟨hP0, hargs⟩, _⟩, hikV⟩, _⟩, hprV⟩ := hp
      dsimp only [envHd_cons, envTl_cons, Expr.eval, env_get_zero_a, env_get_succ_a,
        liftVar] at hP0 hargs hikV hprV
      subst hargs hikV hprV; obtain ⟨hikSat, _⟩ := hPre ρ0 hP0
      dsimp only [pureifyExpr, exprUnInl, exprWork, Expr.eval, liftVar, env_get_zero_a, env_get_succ_a]
      rw [Nat.zero_add]
      exact (loopX_le_mul_mem nPrins 36800 _ fun pe _ => by
        have := pbytesEq32_work_le (ℓ := ℓ) (Pt := Pt) hWin hikSat (pa := pe.2)
        have := finVal_work (ℓ := ℓ) (Pt := Pt) (w := w) hS.1 pe.1
        change ((0 + 0) + rkPureOpW ℓ Pt w (.pbytesEq 32 32)
            (pe.2, (liftE2EExpr (Pt := Pt) ikE).eval ρ0)) +
          (0 + (0 + rkPureOpW ℓ Pt w (.finVal S.N_id) pe.1)) ≤ 36800
        omega).trans (by omega)

end Leaves

/-- `qenc t = .inr p` clamps the session index: `p.1 ≤ 2 ^ (w - 2)`. -/
theorem qenc_idx_le {S : Setup} {ℓ w : ℕ} {Pt : Type} {t : (BhG S ℓ).Domain}
    {p : (Ty.prod .nat (liftTy (Pt := Pt) (smQT (ℓ := ℓ)))).denote}
    (h : (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr p) : p.1 ≤ 2 ^ (w - 2) := by
  rcases t with a | ⟨_, _⟩
  · rcases a with _ | ⟨_⟩ <;> cases h
  · rw [← Sum.inr.inj h]; exact Nat.min_le_right _ _

/-- Total dynamic budget of `prepE` (`prepOuterB b + filterB nIO`). -/
@[expose] def prepB (b : QueryBudget) (nIO : ℕ) : ℕ :=
  prepOuterB b + filterB nIO

section Main

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (qc : QueryCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).dom g).denote → Prop)
  (G : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop)

set_option hygiene false in
local notation "MPA" => mpArgsOfBundle MP
set_option hygiene false in
local notation "MPO" => e2eOps ℓ (mpArgsOfBundle MP).P (mpArgsOfBundle MP).sp.C
  (mpArgsOfBundle MP).sp.K (mpArgsOfBundle MP).sp.decT (mpArgsOfBundle MP).sp.encT
set_option hygiene false in
local notation "MAO" => atomicE2EOps ℓ (mpArgsOfBundle MP).P (mpArgsOfBundle MP).sp.C
  (mpArgsOfBundle MP).sp.K (mpArgsOfBundle MP).sp.decT (mpArgsOfBundle MP).sp.encT
set_option hygiene false in
local notation "nIO" => sessionIOBound ℓ qep n
set_option hygiene false in
local notation "qOn" => (onlineClampedBudget b).q_total
set_option hygiene false in
local notation "nI" => nInstOf S (onlineClampedBudget b) qStart

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] qep w n hWin b
    qStart qs qc Q_dom G in
private theorem hdMem_of_getOpt {K : ℕ} {d : (liftTy (Pt := Pt) (e2eModelInstTy S ℓ)).denote}
    {inp : (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)).denote}
    (h : some d = (liftE2EExpr (Pt := Pt) (listGetOptE (O := MPO) (Γ := [prepLocalSmInTy S ℓ]) K
      (.fst (.snd (.snd (.snd (.fst .v0))))) (.fst (.snd .v0)))).eval (.cons inp .nil)) :
    d ∈ inp.1.2.2.2.1 := by
  dsimp only [listGetOptE, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Env.get, liftVar] at h
  exact List.mem_of_mem_take (foldr_opt_mem _ _ d h.symm)

private abbrev prepElseE {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ : ℕ)
    (MP : ModelPrimBundle ℓ Pt) :=
  Expr.caseOpt (O := MPO)
    (Γ := [.bool, e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ])
    (.snd (.snd (.snd (.snd (.snd .v2)))))
    (.inl (.pair emptySmRespE (.fst .v3)))
    (.caseOpt (filterLocalSmQueryE (.fst .v2) (.fst .v3) (.fst (.snd .v3)) (.snd (.snd .v4)))
      (.inl (.pair emptySmRespE (.fst .v4)))
      (.inr (.pair .v1 (.pair .v0 (.pair .v4 (.pair .v3 .v2))))))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] qs G in
private theorem prepLocalSm_else_keok (hS : SetupFits32 S) (k : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hℓ : ℓ < 10 ^ 6)
    (hFw : Fits w (16 * w * (nIO + 4 * ℓ + 2 ^ 23)))
    {P : Env (liftCtx (Pt := Pt)
      [.bool, e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ]) → Prop}
    (hP : ∀ ρ4, P ρ4 →
      match ρ4 with
      | .cons _ (.cons _ (.cons d (.cons inp _))) =>
        Sat (aEnc ℓ Pt) _ (kindDrvShpK S ℓ nIO k).2.2.2.1.2 d ∧ SmQCtLe ℓ Pt nIO inp.2.2) :
    KEOK S ℓ w (2 ^ 17) MPA hWin qc Q_dom P (liftE2EExpr (Pt := Pt) (prepElseE S ℓ MP))
      (fun ρ y => y = (liftE2EExpr (Pt := Pt) (prepElseE S ℓ MP)).eval ρ) (filterB nIO) := by
  dsimp only [prepElseE, liftE2EExpr]
  refine KEOK.caseOpt0 (struct_keok _ rfl fun _ _ => rfl) rfl ?_
  exact Nat.add_zero (filterB nIO) ▸ KEOK.caseOptEval (a := liftTy (Pt := Pt) smQT)
    (Be := filterB nIO) (Bbody := 0)
    (filterLocalSmQuery_lift_keok (MP := MPA)
      (Γ := [e2eGsTy ℓ, .bool, e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ])
      hWin hS hPt hℓ hFw (.fst .v2) (.fst .v3) (.fst (.snd .v3)) (.snd (.snd .v4))
      rfl rfl rfl rfl fun ρ5 hp5 => by
        match ρ5, hp5 with
        | .cons _ (.cons _ (.cons _ (.cons d (.cons inp _)))), ⟨h4, _⟩ =>
          obtain ⟨hdSat, hqSat⟩ := hP _ h4; exact ⟨hdSat.1, hdSat.2.1, hqSat⟩)
    (struct_keok _ rfl fun _ _ => rfl) (struct_keok _ rfl fun _ _ => rfl)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] qs G in
private theorem prepLocalSm_min_keok (hS : SetupFits32 S) (k : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hℓ : ℓ < 10 ^ 6)
    (hFqOn : Fits w qOn) (hFitIdx : ∀ idx : ℕ, idx ≤ 2 ^ (w - 2) → Fits w (nI + 1 + idx))
    (hFw : Fits w (16 * w * (nIO + 4 * ℓ + 2 ^ 23))) :
    KEOK S ℓ w (2 ^ 17) MPA hWin qc Q_dom
      (fun ρ1 : Env [liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)] =>
        Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (kindDrvShpK S ℓ nIO k) (envHd ρ1).1 ∧
        (envHd ρ1).2.1 ≤ 2 ^ (w - 2) ∧ SmQCtLe ℓ Pt nIO (envHd ρ1).2.2)
      (liftE2EExpr (Pt := Pt) (prepLocalSmE2EE (S := S) (P := (MPA).P) (C := (MPA).sp.C)
        (K := (MPA).sp.K) (decT := (MPA).sp.decT) (encT := (MPA).sp.encT) nI qOn qOn))
      (fun ρ1 y => y = (liftE2EExpr (Pt := Pt) (prepLocalSmE2EE (S := S) (P := (MPA).P)
        (C := (MPA).sp.C) (K := (MPA).sp.K) (decT := (MPA).sp.decT) (encT := (MPA).sp.encT)
        nI qOn qOn)).eval ρ1)
      (prepB b nIO) := by
  unfold prepLocalSmE2EE; dsimp only [liftE2EExpr]
  refine KEOK.mono (B := 19200 * qOn + (41600 * qOn + 4800 + filterB nIO))
    (KEOK.iteEval (KEOK.not (drvInstClean_lift_keok (Γ := [prepLocalSmInTy S ℓ]) hS nI qOn hFqOn
        _ _ _ _ rfl rfl rfl rfl fun ρ1 hp1 => by match ρ1 with | .cons _ _ => exact hFitIdx _ hp1.2.1)
        fun _ _ _ h => congrArg Bool.not h)
      (struct_keok _ rfl fun _ _ => rfl) ?_) (by unfold prepB prepOuterB; omega)
  refine KEOK.caseOpt0 (listGetOpt_lift_keok (Γ := [prepLocalSmInTy S ℓ]) nI _ _ rfl rfl
    fun ρ1 hp1 => by match ρ1 with | .cons _ _ => exact hFitIdx _ hp1.2.1) rfl ?_
  refine KEOK.caseOpt0 (listGetOpt_lift_keok (Γ := [e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ])
    nI _ _ rfl rfl fun ρ2 hp2 => by match ρ2 with | .cons _ (.cons _ _) => exact hFitIdx _ hp2.1.2.1)
    rfl ?_
  refine KEOK.mono (B := (4800 * qOn + (36800 * qOn + 4800)) + filterB nIO)
    (KEOK.letEval (instIkACorr_lift_keok
        (Γ := [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ])
        hS qOn qOn hFqOn hFqOn _ _ _ _ rfl rfl rfl rfl fun ρ3 hp3 => by
          match ρ3, hp3 with
          | .cons _ (.cons d (.cons inp .nil)), ⟨⟨hPin, hdGet⟩, _⟩ =>
            dsimp only [envHd_cons, envTl_cons] at hPin hdGet
            exact ⟨(hPin.1.2.2.2.1.2 d (hdMem_of_getOpt S ℓ MP hdGet)).2.1.1,
              fun pe hpe => (hPin.1.1.1.2 pe hpe).2⟩) ?_) (by omega)
  refine Nat.zero_add (filterB nIO) ▸ KEOK.iteEval (Bc := 0) (Bbody := filterB nIO)
    (struct_keok _ rfl fun _ _ => rfl) ?_
    (prepLocalSm_else_keok S ℓ MP qep w n hWin qc Q_dom hS k hPt hℓ hFw fun ρ4 hp4 => by
      match ρ4, hp4 with
      | .cons _ (.cons _ (.cons d (.cons inp .nil))), ⟨⟨⟨hPin, hdGet⟩, _⟩, _⟩ =>
        dsimp only [envHd_cons, envTl_cons] at hPin hdGet
        exact ⟨hPin.1.2.2.2.1.2 d (hdMem_of_getOpt S ℓ MP hdGet), hPin.2.2⟩)
  refine KEOK.mono (B := 0) (noop_keok _ ?_ (fun ρ4 hp4 _ => ?_) fun _ _ => rfl) (Nat.zero_le _)
  · simp [emptySmRespE, listSetE, setInstMetaAcceptE, liftE2EExpr, ExprOps,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  · match ρ4, hp4 with
    | .cons _ (.cons _ (.cons _ (.cons inp _))), ⟨⟨⟨hPin, _⟩, _⟩, _⟩ =>
      have hidx := hPin.2.1; dsimp only [envHd_cons, envTl_cons] at hidx
      have hFle : ∀ m0, m0 ≤ nI + 1 + inp.2.1 → Fits w m0 := fun m0 hm0 => by
        have := hFitIdx inp.2.1 hidx
        unfold Fits at this ⊢
        omega
      simp only [emptySmRespE, listSetE, setInstMetaAcceptE, liftE2EExpr, exprFitsW,
        Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get, liftVar, foldr_cnt_fst,
        foldr_cons_snd_len, true_and, and_true, hFle nI (by omega), hFle 0 (by omega),
        hFle 1 (by omega)]
      intro j _ _
      have := List.length_take_le nI inp.1.2.2.2.2.1
      simp only [List.length_drop]
      exact ⟨hFle _ (by omega), ⟨⟨hFle _ (by omega), hFle _ (by omega)⟩, by split <;> trivial⟩,
        hFle _ (by omega)⟩

attribute [local irreducible] prepLocalSmE2EE

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **(A2) Closed `PrepFuel` certificate** at `prepB b (sessionIOBound ℓ qep n)` under
`SetupFits32 S`. -/
theorem prepFuel (hS : SetupFits32 S) : PrepFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G
    (prepB b nIO) := by
  intro hG m Γ'; obtain ⟨hPt, hℓ, hFq, hFw⟩ := hG
  have hFqOn : Fits w qOn := by
    have := onlineClampedBudget_q_total_le b
    have : b.q_total ≤ kindQTot b qStart qs := by unfold kindQTot; omega
    unfold Fits at hFq ⊢; omega
  have hFitIdx : ∀ idx : ℕ, idx ≤ 2 ^ (w - 2) → Fits w (nI + 1 + idx) := fun idx hidx => by
    have : nI ≤ qStart := Nat.min_le_left _ _
    have : qStart ≤ kindQTot b qStart qs := by unfold kindQTot; omega
    have hw : 64 ≤ w := hWin.1
    have h4 : 2 ^ w = 2 ^ (w - 2) * 4 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
      congr 1
      omega
    unfold Fits at hFq ⊢; rw [h4] at hFq ⊢
    generalize 2 ^ (w - 2) = a at hidx hFq ⊢; omega
  have harg : KEOK S ℓ w (2 ^ 17) MPA hWin qc Q_dom (Pre2 S ℓ MP qep w n b qStart qs G m)
      (.pair (.fst (.fst .v0)) (.snd .v0) :
        Expr MAO (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
      (fun ρ x => x = ((envHd ρ).1.1, (envHd ρ).2) ∧
        Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (kindDrvShpK S ℓ nIO (kindQTot b qStart qs - (m + 1))) x.1 ∧
        x.2.1 ≤ 2 ^ (w - 2) ∧ SmQCtLe ℓ Pt nIO x.2.2) 0 := by
    refine KEOK.struct _ rfl fun ρ hp => ?_
    match ρ, hp with
    | .cons top (.cons _ (.cons sPair _)), ⟨⟨⟨_, hR, _, htLen, htEnc⟩, _⟩, htop⟩ =>
      dsimp only [envHd_cons, envTl_cons, topE, Expr.eval, Expr.v0, Expr.v1, Env.get] at hR htEnc htop ⊢
      subst htop
      exact ⟨rfl, ((kindReach_iff S ℓ nIO b qStart (kindQTot b qStart qs) (m + 1) sPair).1 hR).1.1,
        qenc_idx_le htEnc, smQCtLe_of_qenc htLen htEnc⟩
  refine Nat.zero_add (prepB b nIO) ▸ KEOK.appLiftE harg
    (KEOK.conseq (prepLocalSm_min_keok S ℓ MP qep w n hWin b qStart qc Q_dom hS
        (kindQTot b qStart qs - (m + 1)) hPt hℓ hFqOn hFitIdx hFw)
      (fun _ h _ => by rcases h with ⟨_, _, _, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩)
      (fun _ _ _ _ h => h) le_rfl)
    (fun ρ _ _ _ hQa hQb => by
      dsimp only [prepE, HaltedKindStepWalk.stOps,
        Computational.Proofs.E2E.Dsl.CompositionHaltedReds.haltedDrStepOps,
        Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.mkHaltedDrStepOps,
        Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.appLiftE, Expr.eval]
      rw [hQa.1] at hQb
      rw [wk1Expr_eval]
      cases ρ
      exact hQb)

end Main

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepKEOK
