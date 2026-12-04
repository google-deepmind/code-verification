/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight

/-!
# Soundness & Canonicalization Preservation for `evalExprShp` / `evalCompShp` (`PqCanonAuthIntReachSound`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (B Comp Env Expr Iface Ops PB Sig Ty Var foldML iterM pqAtomicOps
  pqAtomicSig sampleIndex)
open _root_.SignalPqxdh.Costed (pqPrfHmacIface)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (opCharge)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK exactX)
open Computational.Proofs.WordRAM.Compile.CompXBExactV (exactX_le_compSumR)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_consumeFirstML_mem
  gsupp_findML_mem gsupp_mapML_mem gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange CanonWidths PBT
  PrfHmacTagInRange canonAuthPTag canonAuthPTagQuery canonPrfHmacC canonPrfHmacQuery castPB
  mapQueryComp tightWidths widenAeadDom widenDmkDom widenPBE widenSigDom widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (AnsMode EnvShpOK EvalParams Lin10 VShp VShpOK botShp checkQueryArgShp compCapsOK cwTightB envShpOK_r01Free envShpOK_r1Free evalCompShp evalExprShp evalOpShp evalOpShpRaw evalOpShp_sound evalQueryAnsShp evalSampShp exprCapsOK isTightByteCap joinShp leShp leShp_join_left leShp_join_right mkShpOut promoteFold0Shp promoteFold1Shp refineFold0Shp refineFold1Shp shiftR0Shp shiftR1Shp shpFitsB varGet vshpOK_mono vshpOK_mono_r0 vshpOK_mono_r1 vshpOK_r01Free vshpOK_r1Free vshpOK_shiftR0_iff vshpOK_shiftR1_iff vshpOK_substR0 vshpOK_substR1 vshpOK_valFitsW wfShp wfShp_mapLin zipLinShp)

/-! ### Soundness of `evalExprShp` & `evalCompShp` -/

theorem mkShpOut_props {t : Ty pqAtomicSig} {B_byte L_list N_nat : Lin10} {ok : Bool} {s : VShp}
    (h : (mkShpOut t B_byte L_list N_nat ok s).1 = true) :
    ok = true ∧ wfShp t s = true ∧ shpFitsB B_byte L_list N_nat s = true := by
  simp only [mkShpOut, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem evalExprShp_wf_fits {depth : Bool} {B_byte L_list N_nat : Lin10}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {ctx : List VShp} {e : Expr pqAtomicOps Γ t}
    (h : (evalExprShp depth B_byte L_list N_nat ctx e).1 = true) :
    wfShp t (evalExprShp depth B_byte L_list N_nat ctx e).2 = true ∧
      shpFitsB B_byte L_list N_nat (evalExprShp depth B_byte L_list N_nat ctx e).2 = true := by
  cases e
  case foldrB =>
    simp only [evalExprShp] at h ⊢
    split at h <;> try exact absurd h Bool.false_ne_true
    cases depth <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    all_goals exact ⟨(mkShpOut_props h).2.1, (mkShpOut_props h).2.2⟩
  all_goals (
    simp only [evalExprShp] at h ⊢
    try (split at h)
    all_goals (try exact absurd h Bool.false_ne_true)
    all_goals exact ⟨(mkShpOut_props h).2.1, (mkShpOut_props h).2.2⟩)

theorem evalCompShp_wf_fits {depth : Bool} {mode : AnsMode}
    {B_byte B_mk B_dom B_ad B_arg L_list N_nat : Lin10}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {ctx : List VShp} {c : Comp pqAtomicOps pqPrfHmacIface Γ t}
    (h : (evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx c).1 = true) :
    wfShp t (evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx c).2 = true ∧
      shpFitsB B_byte L_list N_nat
        (evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx c).2 = true := by
  cases c
  case ret e => exact evalExprShp_wf_fits h
  case iter =>
    simp only [evalCompShp] at h ⊢
    cases depth <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    all_goals exact ⟨(mkShpOut_props h).2.1, (mkShpOut_props h).2.2⟩
  case foldM =>
    simp only [evalCompShp] at h ⊢
    split at h <;> try exact absurd h Bool.false_ne_true
    cases depth <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    all_goals exact ⟨(mkShpOut_props h).2.1, (mkShpOut_props h).2.2⟩
  all_goals (
    simp only [evalCompShp] at h ⊢
    try (split at h)
    all_goals (try exact absurd h Bool.false_ne_true)
    all_goals exact ⟨(mkShpOut_props h).2.1, (mkShpOut_props h).2.2⟩)

theorem varGet_sound {P : EvalParams} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (ρ : Env Γ) (ctx : List VShp) (v : Var Γ t),
      EnvShpOK P ρ ctx → (varGet ctx v).1 = true →
      VShpOK P t (ρ.get v) (varGet ctx v).2
  | _ :: _, _, .cons _ _, _ :: _, .zero, hρ, _ => hρ.1
  | _ :: _, _, .cons _ ρ, _ :: ss, .succ v, hρ, hok => varGet_sound ρ ss v hρ.2 hok
  | [], _, .nil, _, v, _, _ => nomatch v
  | _ :: _, _, .cons _ _, [], _, hρ, _ => False.elim hρ

@[expose] def ParamsFit (w K_max : Nat) (B_byte L_list N_nat : Lin10) (P : EvalParams) : Prop :=
  64 ≤ w ∧ w ≤ 192 ∧
  P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0 ∧
  Fits w K_max ∧
  (B_byte.m0 = 0 ∧ B_byte.m1 = 0) ∧
  Fits w (16 * w * (32 * (B_byte.eval P / 32 + 2) + 1) + 9 * B_byte.eval P + 1536) ∧
  400 ≤ K_max ∧ P.r0 ≤ K_max ∧ P.r1 ≤ K_max ∧
  (∀ r0' r1', r0' ≤ K_max → r1' ≤ K_max →
    Fits w (L_list.eval { P with r0 := r0', r1 := r1' }) ∧
    Fits w (N_nat.eval { P with r0 := r0', r1 := r1' }))

theorem ParamsFit.kmax_ge {w K_max : Nat} {B_byte L_list N_nat : Lin10} {P : EvalParams}
    (hP : ParamsFit w K_max B_byte L_list N_nat P) : 400 ≤ K_max :=
  hP.2.2.2.2.2.2.1

theorem ParamsFit.r0_le {w K_max : Nat} {B_byte L_list N_nat : Lin10} {P : EvalParams}
    (hP : ParamsFit w K_max B_byte L_list N_nat P) : P.r0 ≤ K_max :=
  hP.2.2.2.2.2.2.2.1

theorem ParamsFit.r1_le {w K_max : Nat} {B_byte L_list N_nat : Lin10} {P : EvalParams}
    (hP : ParamsFit w K_max B_byte L_list N_nat P) : P.r1 ≤ K_max :=
  hP.2.2.2.2.2.2.2.2.1

theorem ParamsFit.fitsL {w K_max : Nat} {B_byte L_list N_nat : Lin10} {P : EvalParams}
    (hP : ParamsFit w K_max B_byte L_list N_nat P) : Fits w (L_list.eval P) :=
  (hP.2.2.2.2.2.2.2.2.2 P.r0 P.r1 hP.r0_le hP.r1_le).1

theorem ParamsFit.fitsN {w K_max : Nat} {B_byte L_list N_nat : Lin10} {P : EvalParams}
    (hP : ParamsFit w K_max B_byte L_list N_nat P) : Fits w (N_nat.eval P) :=
  (hP.2.2.2.2.2.2.2.2.2 P.r0 P.r1 hP.r0_le hP.r1_le).2

theorem paramsFit_setR {w K_max : Nat} {B_byte L_list N_nat : Lin10} {P : EvalParams}
    (hP : ParamsFit w K_max B_byte L_list N_nat P) (r0' r1' : Nat)
    (hr0 : r0' ≤ K_max) (hr1 : r1' ≤ K_max) :
    ParamsFit w K_max B_byte L_list N_nat { P with r0 := r0', r1 := r1' } := by
  rcases hP with ⟨hw64, hw192, hW, hK, hBm, hBh, h400, _, _, hLN⟩
  have hBeq : B_byte.eval { P with r0 := r0', r1 := r1' } = B_byte.eval P := by
    simp [Lin10.eval, hBm.1, hBm.2]
  exact ⟨hw64, hw192, hW, hK, hBm, by rwa [hBeq], h400, hr0, hr1, fun a b ha hb => hLN a b ha hb⟩

private theorem loopX_le_mul' {α : Type} (K M : Nat) (xs : List α) (f : α → Nat)
    (hf : ∀ x ∈ xs.take K, f x ≤ M) :
    Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K xs f ≤ K * M := by
  have hsum : ∀ (ys : List α), (∀ x ∈ ys, f x ≤ M) → (ys.map f).sum ≤ ys.length * M := by
    intro ys hys
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have h1 := hys y (by simp)
      have h2 := ih fun x hx => hys x (by simp [hx])
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
  exact (hsum _ hf).trans (Nat.mul_le_mul_right M (List.length_take_le K xs))

private theorem foldrX_le_mul {α β : Type} (step : α → β → β) (g : α → β → Nat) (M : Nat) :
    ∀ (ys : List α) (z : β),
      (∀ (j : Nat) (x : α), ys[j]? = some x → g x ((ys.drop (j + 1)).foldr step z) ≤ M) →
      Computational.Proofs.WordRAM.Compile.ExprCompile.foldrX step g ys z ≤ ys.length * M
  | [], _, _ => by simp [Computational.Proofs.WordRAM.Compile.ExprCompile.foldrX]
  | y :: ys, z, h => by
    have h0 := h 0 y rfl
    simp only [List.drop_succ_cons, List.drop_zero] at h0
    have htail := foldrX_le_mul step g M ys z fun j x hj => by
      have hj' := h (j + 1) x (by simp [hj])
      simpa using hj'
    simp only [Computational.Proofs.WordRAM.Compile.ExprCompile.foldrX, List.length_cons,
      Nat.succ_mul]
    omega

private def setLoopP (depth : Bool) (P : EvalParams) (k : Nat) : EvalParams :=
  if !depth then { P with r0 := k, r1 := 0 } else { P with r1 := k }

private theorem paramsFit_setLoopP {w K_max : Nat} {B_byte L_list N_nat : Lin10} {P : EvalParams}
    (hP : ParamsFit w K_max B_byte L_list N_nat P) (depth : Bool) {k : Nat} (hk : k ≤ K_max) :
    ParamsFit w K_max B_byte L_list N_nat (setLoopP depth P k) := by
  cases depth
  · exact paramsFit_setR hP k 0 hk (Nat.zero_le _)
  · exact paramsFit_setR hP P.r0 k hP.r0_le hk

private theorem setLoopP_eval_free {B : Lin10} (hB : B.m0 = 0 ∧ B.m1 = 0)
    (depth : Bool) (P : EvalParams) (k : Nat) :
    B.eval (setLoopP depth P k) = B.eval P := by
  cases depth <;> simp [setLoopP, Lin10.eval, hB.1, hB.2]

private theorem vshpOK_mono_setLoopP {P : EvalParams} {k1 k2 : Nat} (hk : k1 ≤ k2)
    (depth : Bool) (t : Ty pqAtomicSig) (v : t.denote) (s : VShp)
    (hv : VShpOK (setLoopP depth P k1) t v s) : VShpOK (setLoopP depth P k2) t v s := by
  cases depth
  · exact vshpOK_mono_r0 (P := { P with r0 := k1, r1 := 0 }) hk t v s hv
  · exact vshpOK_mono_r1 (P := { P with r1 := k1 }) hk t v s hv

private theorem vshpOK_shiftLoop_iff (depth : Bool) (P : EvalParams) (k : Nat)
    (t : Ty pqAtomicSig) (v : t.denote) (s : VShp) :
    VShpOK (setLoopP depth P k) t v (if !depth then shiftR0Shp s else shiftR1Shp s) ↔
      VShpOK (setLoopP depth P (k + 1)) t v s := by
  cases depth
  · exact vshpOK_shiftR0_iff { P with r0 := k, r1 := 0 } t v s
  · exact vshpOK_shiftR1_iff { P with r1 := k } t v s

private theorem evalExprShp_foldr_loop {w K_max : Nat} {B_byte L_list N_nat : Lin10}
    {Γ : List (Ty pqAtomicSig)} {a t : Ty pqAtomicSig}
    (K : Nat) (l : Expr pqAtomicOps Γ (.list a)) (z : Expr pqAtomicOps Γ t)
    (f : Expr pqAtomicOps (a :: t :: Γ) t)
    (depth : Bool) (ctx : List VShp) (P : EvalParams) (ρ : Env Γ)
    (hP : ParamsFit w K_max B_byte L_list N_nat P) (hK : K ≤ K_max)
    (hcapF : exprCapsOK K_max f)
    {ll : Lin10} {sx sz inv : VShp}
    (vl : VShpOK P (.list a) (l.eval ρ) (.list ll sx)) (fl : exprFitsW w sEnc l ρ)
    (xl : exprExtra (pqAuthEMF w) l ρ ≤ opCharge (cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P)) l)
    (_vz : VShpOK P t (z.eval ρ) sz) (fz : exprFitsW w sEnc z ρ)
    (xz : exprExtra (pqAuthEMF w) z ρ ≤ opCharge (cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P)) z)
    (hfok : (evalExprShp true B_byte L_list N_nat (sx :: inv :: ctx) f).1 = true)
    (ihf : ∀ (P' : EvalParams) (ρ' : Env (a :: t :: Γ)),
      ParamsFit w K_max B_byte L_list N_nat P' → exprCapsOK K_max f →
      EnvShpOK P' ρ' (sx :: inv :: ctx) →
      (evalExprShp true B_byte L_list N_nat (sx :: inv :: ctx) f).1 = true →
      VShpOK P' t (f.eval ρ') (evalExprShp true B_byte L_list N_nat (sx :: inv :: ctx) f).2 ∧
        exprFitsW w sEnc f ρ' ∧
        exprExtra (pqAuthEMF w) f ρ' ≤ opCharge (cwTightB (isTightByteCap B_byte) P'.W0 (B_byte.eval P')) f)
    (hctxF : ∀ k, EnvShpOK (setLoopP depth P k) ρ ctx)
    (hsxF : ∀ k y, VShpOK P a y sx → VShpOK (setLoopP depth P k) a y sx)
    (hzF : VShpOK (setLoopP depth P 0) t (z.eval ρ) sz)
    (hwInv : wfShp t inv = true) (hleZ : leShp sz inv = true)
    (hleStep : leShp (evalExprShp true B_byte L_list N_nat (sx :: inv :: ctx) f).2
      (if !depth then shiftR0Shp inv else shiftR1Shp inv) = true) :
    VShpOK (setLoopP depth P (ll.eval P)) t ((Expr.foldrB K l z f).eval ρ) inv ∧
      exprFitsW w sEnc (.foldrB K l z f) ρ ∧
      exprExtra (pqAuthEMF w) (.foldrB K l z f) ρ ≤
        opCharge (cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P)) (.foldrB K l z f) := by
  have hStep : ∀ (ys : List _), ys.length ≤ K_max → (∀ y ∈ ys, VShpOK P _ y sx) →
      VShpOK (setLoopP depth P ys.length) _
        (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) inv := by
    intro ys hlen hys
    induction ys with
    | nil => exact vshpOK_mono (P := setLoopP depth P 0) (by cases depth <;> exact hP.2.2.1) _ _ hwInv hleZ hzF
    | cons y ys ihys =>
      have hlen' : ys.length ≤ K_max := by simp at hlen; omega
      have hacc := ihys hlen' fun y' hy' => hys y' (by simp [hy'])
      have hP0 := paramsFit_setLoopP hP depth hlen'
      obtain ⟨vf, _, _⟩ := ihf (setLoopP depth P ys.length)
        (.cons y (.cons (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) ρ))
        hP0 hcapF ⟨hsxF ys.length y (hys y (by simp)), hacc, hctxF ys.length⟩ hfok
      have hwSh : wfShp t (if !depth then shiftR0Shp inv else shiftR1Shp inv) = true := by
        cases depth <;> simp [shiftR0Shp, shiftR1Shp, wfShp_mapLin, hwInv]
      exact (vshpOK_shiftLoop_iff depth P ys.length _ _ inv).mp
        (vshpOK_mono (P := setLoopP depth P ys.length) hP0.2.2.1 _ _ hwSh hleStep vf)
  set ys0 := (l.eval ρ).take K
  have hys0 : ∀ y ∈ ys0, VShpOK P _ y sx := fun y hy => vl.2.2 y (List.mem_of_mem_take hy)
  have hv1 := vshpOK_mono_setLoopP (le_trans (List.length_take_le' _ _) vl.2.1) depth _ _ inv
    (hStep ys0 (le_trans (List.length_take_le K _) hK) hys0)
  have hBody : ∀ (j : Nat) (x : _), ys0[j]? = some x →
      exprFitsW w sEnc f (.cons x (.cons
        ((ys0.drop (j + 1)).foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) ρ)) ∧
      exprExtra (pqAuthEMF w) f (.cons x (.cons
        ((ys0.drop (j + 1)).foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) ρ)) ≤
        opCharge (cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P)) f := by
    intro j x hj
    set k := (ys0.drop (j + 1)).length
    have hk_le : k ≤ K_max := by
      have : ys0.length ≤ K_max := le_trans (List.length_take_le K _) hK; simp [k]; omega
    let acc := (ys0.drop (j + 1)).foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)
    have hacc : VShpOK (setLoopP depth P k) t acc inv :=
      hStep (ys0.drop (j + 1)) hk_le fun y hy => hys0 y (List.mem_of_mem_drop hy)
    have hPk := paramsFit_setLoopP hP depth hk_le
    obtain ⟨_, ff, xf⟩ := ihf (setLoopP depth P k) (.cons x (.cons acc ρ)) hPk hcapF
      ⟨hsxF k x (hys0 x (List.mem_of_getElem? hj)), hacc, hctxF k⟩ hfok
    have hW0 : (setLoopP depth P k).W0 = P.W0 := by cases depth <;> rfl
    rw [hW0, setLoopP_eval_free hP.2.2.2.2.1 depth P k] at xf
    exact ⟨ff, xf⟩
  refine ⟨hv1, ⟨fits_mono hK hP.2.2.2.1, fl, fz, fun j x hj => (hBody j x hj).1⟩, ?_⟩
  simp only [exprExtra, opCharge]
  have hfx := foldrX_le_mul (fun y acc => f.eval (.cons y (.cons acc ρ)))
    (fun y acc => exprExtra (pqAuthEMF w) f (.cons y (.cons acc ρ)))
    (opCharge (cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P)) f) ys0 (z.eval ρ)
    fun j x hj => (hBody j x hj).2
  have := le_trans hfx (Nat.mul_le_mul_right _ (List.length_take_le K (l.eval ρ)))
  dsimp only [ys0] at this; omega

theorem evalExprShp_sound {w K_max : Nat} {B_byte L_list N_nat : Lin10} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (e : Expr pqAtomicOps Γ t) (depth : Bool) (ctx : List VShp)
      (P : EvalParams) (ρ : Env Γ),
      ParamsFit w K_max B_byte L_list N_nat P →
      exprCapsOK K_max e →
      EnvShpOK P ρ ctx →
      (evalExprShp depth B_byte L_list N_nat ctx e).1 = true →
      VShpOK P t (e.eval ρ) (evalExprShp depth B_byte L_list N_nat ctx e).2 ∧
        exprFitsW w sEnc e ρ ∧
        exprExtra (pqAuthEMF w) e ρ ≤ opCharge (cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P)) e := by
  intro Γ t e
  induction e with
  | var v =>
    intro depth ctx P ρ _ _ hρ hok
    simp only [evalExprShp] at hok ⊢
    obtain ⟨hr, _, _⟩ := mkShpOut_props hok
    exact ⟨varGet_sound ρ ctx v hρ hr, trivial, Nat.zero_le _⟩
  | unit =>
    intro _ _ _ _ _ _ _ _
    exact ⟨trivial, trivial, Nat.zero_le _⟩
  | bool _ =>
    intro _ _ _ _ _ _ _ _
    exact ⟨trivial, trivial, Nat.zero_le _⟩
  | nat n =>
    intro depth ctx P ρ hP _ _ hok
    simp only [evalExprShp] at hok ⊢
    obtain ⟨_, _, hf⟩ := mkShpOut_props hok
    simp only [shpFitsB] at hf
    have hn : n ≤ N_nat.eval P := by
      simpa [Lin10.eval_const] using Lin10.eval_le_of_leB hP.2.2.1 hf
    exact ⟨by simp [mkShpOut, Expr.eval, VShpOK, Lin10.eval_const],
      fits_mono hn hP.fitsN, Nat.zero_le _⟩
  | add a b iha ihb =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i la lb haEq hbEq
    obtain ⟨hab, _, hfOut⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hab
    obtain ⟨va, fa, xa⟩ := iha depth ctx P ρ hP hcap.1 hρ hab.1
    obtain ⟨vb, fb, xb⟩ := ihb depth ctx P ρ hP hcap.2 hρ hab.2
    rw [haEq] at va; rw [hbEq] at vb
    simp only [VShpOK] at va vb
    have hsum : a.eval ρ + b.eval ρ ≤ (Lin10.add la lb).eval P := by
      rw [Lin10.eval_add]; exact Nat.add_le_add va vb
    simp only [shpFitsB] at hfOut
    have hfitSum := fits_mono (le_trans hsum (Lin10.eval_le_of_leB hP.2.2.1 hfOut))
      hP.fitsN
    simp only [mkShpOut, VShpOK, exprFitsW, exprExtra, opCharge]
    exact ⟨hsum, ⟨fa, fb, hfitSum⟩, Nat.add_le_add xa xb⟩
  | sub a b iha ihb =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    obtain ⟨hab, _, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hab
    obtain ⟨va, fa, xa⟩ := iha depth ctx P ρ hP hcap.1 hρ hab.1
    obtain ⟨_, fb, xb⟩ := ihb depth ctx P ρ hP hcap.2 hρ hab.2
    cases ha : (evalExprShp depth B_byte L_list N_nat ctx a).2 with
    | nat l =>
      rw [ha] at va
      dsimp only [VShpOK] at va
      refine ⟨?_, ⟨fa, fb⟩, Nat.add_le_add xa xb⟩
      dsimp only [mkShpOut, Expr.eval]
      try rw [ha]
      exact le_trans (Nat.sub_le _ _) va
    | _ => rw [ha] at va; exact False.elim va
  | mulK _ _ | divK _ _ | modK _ _ =>
    intro _ _ _ _ _ _ _ hok; simp [evalExprShp] at hok
  | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    obtain ⟨hab, _, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hab
    obtain ⟨_, fa, xa⟩ := iha depth ctx P ρ hP hcap.1 hρ hab.1
    obtain ⟨_, fb, xb⟩ := ihb depth ctx P ρ hP hcap.2 hρ hab.2
    exact ⟨trivial, ⟨fa, fb⟩, Nat.add_le_add xa xb⟩
  | not a iha =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    obtain ⟨ha, _, _⟩ := mkShpOut_props hok
    obtain ⟨_, fa, xa⟩ := iha depth ctx P ρ hP hcap hρ ha
    exact ⟨trivial, fa, xa⟩
  | ite c a b ihc iha ihb =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    obtain ⟨hcab, hwJ, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hcab
    obtain ⟨_, fc, xc⟩ := ihc depth ctx P ρ hP hcap.1 hρ hcab.1.1
    obtain ⟨va, fa, xa⟩ := iha depth ctx P ρ hP hcap.2.1 hρ hcab.1.2
    obtain ⟨vb, fb, xb⟩ := ihb depth ctx P ρ hP hcap.2.2 hρ hcab.2
    have hwa := (evalExprShp_wf_fits hcab.1.2).1
    have hwb := (evalExprShp_wf_fits hcab.2).1
    simp only [mkShpOut, Expr.eval, exprFitsW, exprExtra, opCharge]
    split
    · exact ⟨vshpOK_mono hP.2.2.1 _ _ hwJ (leShp_join_left _ hwa hwb) va, ⟨fc, fa⟩,
        Nat.add_le_add xc (max_le_max xa xb)⟩
    · exact ⟨vshpOK_mono hP.2.2.1 _ _ hwJ (leShp_join_right _ hwa hwb) vb, ⟨fc, fb⟩,
        Nat.add_le_add xc (max_le_max xa xb)⟩
  | pair a b iha ihb =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    obtain ⟨hab, _, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hab
    obtain ⟨va, fa, xa⟩ := iha depth ctx P ρ hP hcap.1 hρ hab.1
    obtain ⟨vb, fb, xb⟩ := ihb depth ctx P ρ hP hcap.2 hρ hab.2
    exact ⟨⟨va, vb⟩, ⟨fa, fb⟩, Nat.add_le_add xa xb⟩
  | fst a iha =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i s1 s2 heq
    obtain ⟨ha, _, _⟩ := mkShpOut_props hok
    obtain ⟨va, fa, xa⟩ := iha depth ctx P ρ hP hcap hρ ha
    rw [heq] at va
    simp only [mkShpOut]
    exact ⟨va.1, fa, xa⟩
  | snd a iha =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i s1 s2 heq
    obtain ⟨ha, _, _⟩ := mkShpOut_props hok
    obtain ⟨va, fa, xa⟩ := iha depth ctx P ρ hP hcap hρ ha
    rw [heq] at va
    simp only [mkShpOut]
    exact ⟨va.2, fa, xa⟩
  | inl a iha =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    obtain ⟨ha, hw, _⟩ := mkShpOut_props hok
    simp only [wfShp, Bool.and_eq_true] at hw
    obtain ⟨va, fa, xa⟩ := iha depth ctx P ρ hP hcap hρ ha
    exact ⟨⟨hw.1, hw.2, va⟩, fa, xa⟩
  | inr a iha =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    obtain ⟨ha, hw, _⟩ := mkShpOut_props hok
    simp only [wfShp, Bool.and_eq_true] at hw
    obtain ⟨va, fa, xa⟩ := iha depth ctx P ρ hP hcap hρ ha
    exact ⟨⟨hw.1, hw.2, va⟩, fa, xa⟩
  | none =>
    intro _ _ _ _ _ _ _ hok
    obtain ⟨_, hw, _⟩ := mkShpOut_props hok
    exact ⟨⟨hw, trivial⟩, trivial, Nat.zero_le _⟩
  | some a iha =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    obtain ⟨ha, hw, _⟩ := mkShpOut_props hok
    simp only [wfShp] at hw
    obtain ⟨va, fa, xa⟩ := iha depth ctx P ρ hP hcap hρ ha
    exact ⟨⟨hw, va⟩, fa, xa⟩
  | caseOpt e n s ihe ihn ihs =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i sx heq
    obtain ⟨hens, hwJ, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hens
    obtain ⟨ve, fe, xe⟩ := ihe depth ctx P ρ hP hcap.1 hρ hens.1.1
    rw [heq] at ve
    simp only [mkShpOut, Expr.eval, exprFitsW, exprExtra, opCharge]
    have hwn := (evalExprShp_wf_fits hens.1.2).1
    have hws := (evalExprShp_wf_fits hens.2).1
    cases hval : e.eval ρ with
    | none =>
      obtain ⟨vn, fn, xn⟩ := ihn depth ctx P ρ hP hcap.2.1 hρ hens.1.2
      exact ⟨vshpOK_mono hP.2.2.1 _ _ hwJ (leShp_join_left _ hwn hws) vn, ⟨fe, fn⟩,
        Nat.add_le_add xe (le_trans xn (le_max_left _ _))⟩
    | some x =>
      rw [hval] at ve
      obtain ⟨vs, fs, xs⟩ := ihs depth (sx :: ctx) P (.cons x ρ) hP hcap.2.2 ⟨ve.2, hρ⟩ hens.2
      exact ⟨vshpOK_mono hP.2.2.1 _ _ hwJ (leShp_join_right _ hwn hws) vs, ⟨fe, fs⟩,
        Nat.add_le_add xe (le_trans xs (le_max_right _ _))⟩
  | caseSum e l r ihe ihl ihr =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i sl sr heq
    obtain ⟨helr, hwJ, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at helr
    obtain ⟨ve, fe, xe⟩ := ihe depth ctx P ρ hP hcap.1 hρ helr.1.1
    rw [heq] at ve
    simp only [mkShpOut, Expr.eval, exprFitsW, exprExtra, opCharge]
    have hwl := (evalExprShp_wf_fits helr.1.2).1
    have hwr := (evalExprShp_wf_fits helr.2).1
    cases hval : e.eval ρ with
    | inl x =>
      rw [hval] at ve
      obtain ⟨vl, fl, xl⟩ := ihl depth (sl :: ctx) P (.cons x ρ) hP hcap.2.1 ⟨ve.2.2, hρ⟩ helr.1.2
      exact ⟨vshpOK_mono hP.2.2.1 _ _ hwJ (leShp_join_left _ hwl hwr) vl, ⟨fe, fl⟩,
        Nat.add_le_add xe (le_trans xl (le_max_left _ _))⟩
    | inr y =>
      rw [hval] at ve
      obtain ⟨vr, fr, xr⟩ := ihr depth (sr :: ctx) P (.cons y ρ) hP hcap.2.2 ⟨ve.2.2, hρ⟩ helr.2
      exact ⟨vshpOK_mono hP.2.2.1 _ _ hwJ (leShp_join_right _ hwl hwr) vr, ⟨fe, fr⟩,
        Nat.add_le_add xe (le_trans xr (le_max_right _ _))⟩
  | letE e b ihe ihb =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    obtain ⟨heb, _, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at heb
    obtain ⟨ve, fe, xe⟩ := ihe depth ctx P ρ hP hcap.1 hρ heb.1
    obtain ⟨vb, fb, xb⟩ := ihb depth (_ :: ctx) P (.cons (e.eval ρ) ρ) hP hcap.2 ⟨ve, hρ⟩ heb.2
    exact ⟨vb, ⟨fe, fb⟩, Nat.add_le_add xe xb⟩
  | op o a iha =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    obtain ⟨hao, _, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hao
    obtain ⟨va, fa, xa⟩ := iha depth ctx P ρ hP hcap hρ hao.1
    obtain ⟨vo, fval, fhead, xo⟩ := evalOpShp_sound hP.2.2.1 hP.1 hP.2.1
      hP.2.2.2.2.2.1 hP.fitsL hP.fitsN
      o _ (a.eval ρ) hao.2 va
    simp only [mkShpOut, Expr.eval, exprFitsW, exprExtra, opCharge]
    exact ⟨vo, ⟨fa, fval, fhead⟩, Nat.add_le_add xa xo⟩
  | nil =>
    intro _ _ _ _ _ _ _ hok
    obtain ⟨_, hw, _⟩ := mkShpOut_props hok
    exact ⟨⟨hw, Nat.zero_le _, fun _ hx => nomatch hx⟩, trivial, Nat.zero_le _⟩
  | cons x l ihx ihl =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i ll sl heq
    obtain ⟨hxl, hwOut, hfOut⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hxl
    obtain ⟨vx, fx, xx⟩ := ihx depth ctx P ρ hP hcap.1 hρ hxl.1
    obtain ⟨vl, fl, xl⟩ := ihl depth ctx P ρ hP hcap.2 hρ hxl.2
    rw [heq] at vl
    have hwx := (evalExprShp_wf_fits hxl.1).1
    simp only [wfShp] at hwOut
    simp only [shpFitsB, Bool.and_eq_true] at hfOut
    have hlen : (l.eval ρ).length + 1 ≤ (Lin10.add ll (Lin10.const 1)).eval P := by
      rw [Lin10.eval_add, Lin10.eval_const]; exact Nat.add_le_add_right vl.2.1 1
    have hfitLen := fits_mono (le_trans hlen (Lin10.eval_le_of_leB hP.2.2.1 hfOut.1))
      hP.fitsL
    simp only [mkShpOut, Expr.eval, exprFitsW, exprExtra, opCharge]
    refine ⟨⟨hwOut, hlen, ?_⟩, ⟨fx, fl, hfitLen⟩, Nat.add_le_add xx xl⟩
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact vshpOK_mono hP.2.2.1 _ _ hwOut (leShp_join_left _ hwx vl.1) vx
    · exact vshpOK_mono hP.2.2.1 _ _ hwOut (leShp_join_right _ hwx vl.1) (vl.2.2 y hy)
  | len l ihl =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i ll sl heq
    obtain ⟨hl, _, _⟩ := mkShpOut_props hok
    obtain ⟨vl, fl, xl⟩ := ihl depth ctx P ρ hP hcap hρ hl
    rw [heq] at vl
    simp only [mkShpOut]
    exact ⟨vl.2.1, fl, xl⟩
  | take n l ihn ihl =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    obtain ⟨hnl, _, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hnl
    obtain ⟨_, fn, xn⟩ := ihn depth ctx P ρ hP hcap.1 hρ hnl.1
    obtain ⟨vl, fl, xl⟩ := ihl depth ctx P ρ hP hcap.2 hρ hnl.2
    cases hlEq : (evalExprShp depth B_byte L_list N_nat ctx l).2 <;>
      (rw [hlEq] at vl; simp only [VShpOK] at vl; try exact False.elim vl)
    simp only [mkShpOut, Expr.eval, VShpOK, exprFitsW, exprExtra, opCharge]
    exact ⟨⟨vl.1, le_trans (List.length_take_le' _ _) vl.2.1,
      fun x hx => vl.2.2 x (List.mem_of_mem_take hx)⟩,
      ⟨fn, fl⟩, Nat.add_le_add xn xl⟩
  | appendL K a b iha ihb =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i la sa lb sb haEq hbEq
    obtain ⟨hab, hwOut, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hab
    obtain ⟨va, fa, xa⟩ := iha depth ctx P ρ hP hcap.2.1 hρ hab.1
    obtain ⟨vb, fb, xb⟩ := ihb depth ctx P ρ hP hcap.2.2 hρ hab.2
    rw [haEq] at va; rw [hbEq] at vb
    simp only [wfShp] at hwOut
    simp only [mkShpOut, Expr.eval, VShpOK, exprFitsW, exprExtra, opCharge]
    refine ⟨⟨hwOut, ?_, ?_⟩, ⟨fits_mono hcap.1 hP.2.2.2.1, fa, fb⟩, Nat.add_le_add xa xb⟩
    · exact le_trans (List.length_take_le' K _)
        (by rw [List.length_append, Lin10.eval_add]; exact Nat.add_le_add va.2.1 vb.2.1)
    · intro x hx
      rcases List.mem_append.mp (List.mem_of_mem_take hx) with hxa | hxb
      · exact vshpOK_mono hP.2.2.1 _ _ hwOut (leShp_join_left _ va.1 vb.1) (va.2.2 x hxa)
      · exact vshpOK_mono hP.2.2.1 _ _ hwOut (leShp_join_right _ va.1 vb.1) (vb.2.2 x hxb)
  | findB K l p ihl ihp =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i ll sx heq
    obtain ⟨hlp, _, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hlp
    obtain ⟨vl, fl, xl⟩ := ihl depth ctx P ρ hP hcap.2.1 hρ hlp.1
    rw [heq] at vl
    have hpAll : ∀ x ∈ (l.eval ρ).take K,
        exprFitsW w sEnc p (.cons x ρ) ∧
        exprExtra (pqAuthEMF w) p (.cons x ρ) ≤ opCharge (cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P)) p := by
      intro x hx
      have ⟨_, fp, xp⟩ := ihp depth (sx :: ctx) P (.cons x ρ) hP hcap.2.2
        ⟨vl.2.2 x (List.mem_of_mem_take hx), hρ⟩ hlp.2
      exact ⟨fp, xp⟩
    simp only [mkShpOut, Expr.eval, VShpOK, exprFitsW, exprExtra, opCharge]
    refine ⟨⟨vl.1, ?_⟩, ⟨fits_mono hcap.1 hP.2.2.2.1, fl, fun x hx => (hpAll x hx).1⟩,
      Nat.add_le_add xl (loopX_le_mul' K _ _ _ fun x hx => (hpAll x hx).2)⟩
    rcases hfind : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | x
    · trivial
    · exact vl.2.2 x (List.mem_of_mem_take (List.mem_of_find?_eq_some hfind))
  | anyB K l p ihl ihp =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i ll sx heq
    obtain ⟨hlp, _, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hlp
    obtain ⟨vl, fl, xl⟩ := ihl depth ctx P ρ hP hcap.2.1 hρ hlp.1
    rw [heq] at vl
    have hpAll : ∀ x ∈ (l.eval ρ).take K,
        exprFitsW w sEnc p (.cons x ρ) ∧
        exprExtra (pqAuthEMF w) p (.cons x ρ) ≤ opCharge (cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P)) p := by
      intro x hx
      have ⟨_, fp, xp⟩ := ihp depth (sx :: ctx) P (.cons x ρ) hP hcap.2.2
        ⟨vl.2.2 x (List.mem_of_mem_take hx), hρ⟩ hlp.2
      exact ⟨fp, xp⟩
    simp only [mkShpOut, Expr.eval, VShpOK, exprFitsW, exprExtra, opCharge]
    exact ⟨trivial, ⟨fits_mono hcap.1 hP.2.2.2.1, fl, fun x hx => (hpAll x hx).1⟩,
      Nat.add_le_add xl (loopX_le_mul' K _ _ _ fun x hx => (hpAll x hx).2)⟩
  | mapB K l f ihl ihf =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i ll sx heq
    obtain ⟨hlf, hwOut, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hlf
    simp only [wfShp] at hwOut
    obtain ⟨vl, fl, xl⟩ := ihl depth ctx P ρ hP hcap.2.1 hρ hlf.1
    rw [heq] at vl
    have hfAll : ∀ x ∈ (l.eval ρ).take K,
        VShpOK P _ (f.eval (.cons x ρ)) (evalExprShp depth B_byte L_list N_nat (sx :: ctx) f).2 ∧
        exprFitsW w sEnc f (.cons x ρ) ∧
        exprExtra (pqAuthEMF w) f (.cons x ρ) ≤ opCharge (cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P)) f :=
      fun x hx => ihf depth (sx :: ctx) P (.cons x ρ) hP hcap.2.2
        ⟨vl.2.2 x (List.mem_of_mem_take hx), hρ⟩ hlf.2
    simp only [mkShpOut, Expr.eval, VShpOK, exprFitsW, exprExtra, opCharge]
    refine ⟨⟨hwOut, by simp only [List.length_map]; exact le_trans (List.length_take_le' _ _) vl.2.1, ?_⟩,
      ⟨fits_mono hcap.1 hP.2.2.2.1, fl, fun x hx => (hfAll x hx).2.1⟩,
      Nat.add_le_add xl (loopX_le_mul' K _ _ _ fun x hx => (hfAll x hx).2.2)⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (hfAll x hx).1
  | foldrB K l z f ihl ihz ihf =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i ll sx heq
    cases depth
    · simp only [Bool.not_false, ↓reduceIte] at hok ⊢
      obtain ⟨hcond, _, _⟩ := mkShpOut_props hok
      simp only [Bool.and_eq_true, and_assoc] at hcond
      rcases hcond with ⟨hlok, hzok, _, hfok, hctxFree, hsxFree, hzFree, hll0, hll1,
        hinvFree, hwInv, _, hleZ, hleStep⟩
      obtain ⟨vl, fl, xl⟩ := ihl false ctx P ρ hP hcap.2.1 hρ hlok
      obtain ⟨vz, fz, xz⟩ := ihz false ctx P ρ hP hcap.2.2.1 hρ hzok
      rw [heq] at vl
      obtain ⟨hv1, fOut, xOut⟩ := evalExprShp_foldr_loop K l z f false ctx P ρ hP hcap.1 hcap.2.2.2
        vl fl xl vz fz xz hfok (fun P' ρ' => ihf true _ P' ρ')
        (fun k => envShpOK_r01Free P k 0 ρ hctxFree hρ)
        (fun k y hy => vshpOK_r01Free P k 0 _ y hsxFree hy)
        (vshpOK_r01Free P 0 0 _ _ hzFree vz) hwInv hleZ hleStep
      exact ⟨vshpOK_substR0 ⟨eq_of_beq hll0, eq_of_beq hll1⟩ P _ _ hinvFree hv1, fOut, xOut⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      obtain ⟨hcond, _, _⟩ := mkShpOut_props hok
      simp only [Bool.and_eq_true, and_assoc] at hcond
      rcases hcond with ⟨hlok, hzok, _, hfok, hctxFree, hsxFree, hzFree, hllFree,
        hwInv, _, hleZ, hleStep⟩
      obtain ⟨vl, fl, xl⟩ := ihl true ctx P ρ hP hcap.2.1 hρ hlok
      obtain ⟨vz, fz, xz⟩ := ihz true ctx P ρ hP hcap.2.2.1 hρ hzok
      rw [heq] at vl
      obtain ⟨hv1, fOut, xOut⟩ := evalExprShp_foldr_loop K l z f true ctx P ρ hP hcap.1 hcap.2.2.2
        vl fl xl vz fz xz hfok (fun P' ρ' => ihf true _ P' ρ')
        (fun k => envShpOK_r1Free P k ρ hctxFree hρ)
        (fun k y hy => vshpOK_r1Free P k _ y hsxFree hy)
        (vshpOK_r1Free P 0 _ _ hzFree vz) hwInv hleZ hleStep
      exact ⟨(vshpOK_substR1 (eq_of_beq hllFree) P _ _ _).mpr hv1, fOut, xOut⟩
  | tconst a iha =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    obtain ⟨ha, _, _⟩ := mkShpOut_props hok
    obtain ⟨va, fa, xa⟩ := iha depth ctx P ρ hP hcap hρ ha
    exact ⟨fun _ => va, fa, xa⟩
  | tget m i ihm ihi =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i sv heq
    obtain ⟨hmi, _, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hmi
    obtain ⟨vm, fm, xm⟩ := ihm depth ctx P ρ hP hcap.1 hρ hmi.1
    obtain ⟨_, fi, xi⟩ := ihi depth ctx P ρ hP hcap.2 hρ hmi.2
    rw [heq] at vm
    simp only [mkShpOut]
    exact ⟨vm (i.eval ρ), ⟨fm, fi⟩, Nat.add_le_add xm xi⟩
  | tset m i a ihm ihi iha =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalExprShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i sv heq
    obtain ⟨hmia, hwOut, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hmia
    simp only [wfShp] at hwOut
    obtain ⟨vm, fm, xm⟩ := ihm depth ctx P ρ hP hcap.1 hρ hmia.1.1
    obtain ⟨_, fi, xi⟩ := ihi depth ctx P ρ hP hcap.2.1 hρ hmia.1.2
    obtain ⟨va, fa, xa⟩ := iha depth ctx P ρ hP hcap.2.2 hρ hmia.2
    have hwm := (evalExprShp_wf_fits hmia.1.1).1
    rw [heq] at vm hwm
    simp only [wfShp] at hwm
    have hwa := (evalExprShp_wf_fits hmia.2).1
    simp only [mkShpOut, Expr.eval, VShpOK, exprFitsW, exprExtra, opCharge]
    refine ⟨fun j => ?_, ⟨fm, fi, fa⟩, by omega⟩
    split_ifs
    · exact vshpOK_mono hP.2.2.1 _ _ hwOut (leShp_join_right _ hwm hwa) va
    · exact vshpOK_mono hP.2.2.1 _ _ hwOut (leShp_join_left _ hwm hwa) (vm j)

/-- Concrete query-argument byte-length bounds extracted from `checkQueryArgShp`. -/
@[expose] def QueryArgOK (B_fix B_mk B_dom B_ad B_arg : Nat) :
    (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop
  | .inl (.inl (.sigSign _)), (sk, (m, r)) =>
      sk.length ≤ B_fix ∧ m.length ≤ B_fix ∧ m.length ≤ B_arg ∧ r.length ≤ B_fix
  | .inl (.inl (.sigVerify _)), (pk, (m, sig)) =>
      pk.length ≤ B_fix ∧ m.length ≤ B_fix ∧ m.length ≤ B_arg ∧ sig.length ≤ B_fix
  | .inl (.inl (.hkdfDerive96 _)), ikm =>
      ikm.length ≤ B_fix + 70000 ∧ ikm.length ≤ B_arg
  | .inl (.inl .x25519), (a, b) =>
      a.length ≤ 32 ∧ b.length ≤ B_fix
  | .inl (.inl .kemEncaps), (a, b) =>
      a.length ≤ B_fix ∧ b.length ≤ 32
  | .inl (.inl .kemDecaps), (a, b) =>
      a.length ≤ B_fix ∧ b.length ≤ B_fix
  | .inl (.inl .x25519Base), a
  | .inl (.inl .isCanonical), a
  | .inl (.inl .pow8), a
  | .inl (.inl .sigPkGen), a
  | .inl (.inl .kemKeyGen), a =>
      a.length ≤ B_fix
  | .inl (.inr (.spqrInitSend _ _)), (k, r) =>
      k.length ≤ 32 ∧ r.length ≤ 32
  | .inl (.inr (.spqrInitRecv _ _)), (k, m) =>
      k.length ≤ 32 ∧ m.length ≤ B_dom ∧ m.length ≤ B_arg
  | .inl (.inr (.deriveMsgKeys _)), (k, salt?) =>
      k.length ≤ B_fix ∧
        (match salt? with
         | none => True
         | some s => s.length ≤ max B_ad (B_fix + 935000) ∧ s.length ≤ B_arg)
  | .inl (.inr (.aeadEnc _ _ _)), ((ck, mk, iv), (ad, pt)) =>
      ck.length ≤ B_mk ∧ mk.length ≤ B_mk ∧ iv.length ≤ B_mk ∧
        ad.length ≤ B_ad ∧ ad.length ≤ B_arg ∧ pt.length ≤ B_dom ∧ pt.length ≤ B_arg
  | .inl (.inr (.aeadDec _ _ _)), ((ck, mk, iv), (ad, ct)) =>
      ck.length ≤ B_mk ∧ mk.length ≤ B_mk ∧ iv.length ≤ B_mk ∧
        ad.length ≤ B_ad ∧ ad.length ≤ B_arg ∧ ct.length ≤ B_dom ∧ ct.length ≤ B_arg
  | .inl (.inr .rootCreateChain), (a, b) =>
      a.length ≤ B_fix ∧ b.length ≤ B_fix
  | .inl (.inr .chainKdfSeed), a
  | .inl (.inr .chainKdfNext), a =>
      a.length ≤ 15000
  | .inr _, msg => msg.length ≤ B_arg

theorem checkQueryArgShp_sound {P : EvalParams} (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    (B_mk B_dom B_ad B_arg : Lin10) (g : pqPrfHmacIface.Tag) (sa : VShp)
    (x : (pqPrfHmacIface.dom g).denote)
    (hchk : checkQueryArgShp B_mk B_dom B_ad B_arg g sa = true)
    (hx : VShpOK P (pqPrfHmacIface.dom g) x sa) :
    QueryArgOK (B_dom.eval P + 30000) (B_mk.eval P) (B_dom.eval P)
      (B_ad.eval P) (B_arg.eval P) g x := by
  have hFixEq : (Lin10.add B_dom (Lin10.const 30000)).eval P = B_dom.eval P + 30000 := by
    rw [Lin10.eval_add, Lin10.eval_const]
  have hFix80Eq : (Lin10.add B_dom (Lin10.const 100000)).eval P = (B_dom.eval P + 30000) + 70000 := by
    rw [Lin10.eval_add, Lin10.eval_const, Nat.add_assoc]
  have hSaltEq : (Lin10.add B_dom (Lin10.const 965000)).eval P = (B_dom.eval P + 30000) + 935000 := by
    rw [Lin10.eval_add, Lin10.eval_const, Nat.add_assoc]
  have h32 : (Lin10.const 32).eval P = 32 := Lin10.eval_const P 32
  have h15000 : (Lin10.const 15000).eval P = 15000 := Lin10.eval_const P 15000
  have hle : ∀ {n : Nat} {l1 l2}, n ≤ l1.eval P → Lin10.leB l1 l2 = true → n ≤ l2.eval P :=
    fun h1 h2 => le_trans h1 (Lin10.eval_le_of_leB hW h2)
  revert x hx
  unfold checkQueryArgShp at hchk
  split at hchk <;> intro x hx
  · simp only [Bool.and_eq_true] at hchk; simp only [VShpOK] at hx
    exact ⟨hFixEq ▸ hle hx.1 hchk.1.1.1, hFixEq ▸ hle hx.2.1 hchk.1.1.2,
      hle hx.2.1 hchk.1.2, hFixEq ▸ hle hx.2.2 hchk.2⟩
  · simp only [Bool.and_eq_true] at hchk; simp only [VShpOK] at hx
    exact ⟨hFixEq ▸ hle hx.1 hchk.1.1.1, hFixEq ▸ hle hx.2.1 hchk.1.1.2,
      hle hx.2.1 hchk.1.2, hFixEq ▸ hle hx.2.2 hchk.2⟩
  · simp only [Bool.and_eq_true] at hchk; exact ⟨hFix80Eq ▸ hle hx hchk.1, hle hx hchk.2⟩
  · simp only [Bool.and_eq_true] at hchk; exact ⟨h32 ▸ hle hx.1 hchk.1, hFixEq ▸ hle hx.2 hchk.2⟩
  · simp only [Bool.and_eq_true] at hchk; exact ⟨hFixEq ▸ hle hx.1 hchk.1, h32 ▸ hle hx.2 hchk.2⟩
  · simp only [Bool.and_eq_true] at hchk; exact ⟨hFixEq ▸ hle hx.1 hchk.1, hFixEq ▸ hle hx.2 hchk.2⟩
  · exact hFixEq ▸ hle hx hchk
  · exact hFixEq ▸ hle hx hchk
  · exact hFixEq ▸ hle hx hchk
  · exact hFixEq ▸ hle hx hchk
  · exact hFixEq ▸ hle hx hchk
  · simp only [Bool.and_eq_true] at hchk; exact ⟨h32 ▸ hle hx.1 hchk.1, h32 ▸ hle hx.2 hchk.2⟩
  · simp only [Bool.and_eq_true] at hchk; exact ⟨h32 ▸ hle hx.1 hchk.1.1, hle hx.2 hchk.1.2, hle hx.2 hchk.2⟩
  · simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
    refine ⟨hFixEq ▸ hle hx.1 hchk.1.1, ?_⟩
    rcases hopt : x.2 with _ | s; · trivial
    simp only [VShpOK, hopt] at hx; refine ⟨?_, hle hx.2.2 hchk.2⟩
    rcases hchk.1.2 with had | hsalt
    · exact le_trans (hle hx.2.2 had) (le_max_left _ _)
    · exact le_trans (hSaltEq ▸ hle hx.2.2 hsalt) (le_max_right _ _)
  · simp only [Bool.and_eq_true] at hchk; simp only [VShpOK] at hx
    exact ⟨hle hx.1.1 hchk.1.1.1.1.1.1, hle hx.1.2.1 hchk.1.1.1.1.1.2, hle hx.1.2.2 hchk.1.1.1.1.2,
      hle hx.2.1 hchk.1.1.1.2, hle hx.2.1 hchk.1.1.2, hle hx.2.2 hchk.1.2, hle hx.2.2 hchk.2⟩
  · simp only [Bool.and_eq_true] at hchk; simp only [VShpOK] at hx
    exact ⟨hle hx.1.1 hchk.1.1.1.1.1.1, hle hx.1.2.1 hchk.1.1.1.1.1.2, hle hx.1.2.2 hchk.1.1.1.1.2,
      hle hx.2.1 hchk.1.1.1.2, hle hx.2.1 hchk.1.1.2, hle hx.2.2 hchk.1.2, hle hx.2.2 hchk.2⟩
  · simp only [Bool.and_eq_true] at hchk; exact ⟨hFixEq ▸ hle hx.1 hchk.1, hFixEq ▸ hle hx.2 hchk.2⟩
  · dsimp only [QueryArgOK]; exact h15000 ▸ hle hx hchk
  · dsimp only [QueryArgOK]; exact h15000 ▸ hle hx hchk
  · exact hle hx hchk
  · exact Bool.noConfusion hchk

/-- Slight strengthening of `compQFit` on `.foldM` quantifying over all `x ∈ (l.eval ρ).take K`
(matching `SitesOK` and `exactX` on `.foldM`), so both `compQFit` and `exactX_le_compSumR_qfit`
follow uniformly. -/
@[expose] def compQFitAll {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → Env Γ → Prop
  | _, _, .ret _, _ => True
  | _, _, .bind c k, ρ => compQFitAll A Q c ρ ∧
      ∀ x ∈ gsupp I A (wireEval c ρ), compQFitAll A Q k (.cons x ρ)
  | _, _, .ite b c d, ρ =>
      if b.eval ρ then compQFitAll A Q c ρ else compQFitAll A Q d ρ
  | _, _, .caseOpt e n s, ρ => match e.eval ρ with
    | Option.none => compQFitAll A Q n ρ
    | Option.some x => compQFitAll A Q s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => match e.eval ρ with
    | Sum.inl x => compQFitAll A Q l (.cons x ρ)
    | Sum.inr y => compQFitAll A Q r (.cons y ρ)
  | _, _, .sample _ _, _ => True
  | _, _, .query g e, ρ => Q g (e.eval ρ)
  | _, _, .iter n e body, ρ =>
      ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
        compQFitAll A Q body (.cons a ρ)
  | _, _, .findM K l p, ρ =>
      ∀ x ∈ (l.eval ρ).take K, compQFitAll A Q p (.cons x ρ)
  | _, _, .anyM K l p, ρ =>
      ∀ x ∈ (l.eval ρ).take K, compQFitAll A Q p (.cons x ρ)
  | _, _, .mapM K l f, ρ =>
      ∀ x ∈ (l.eval ρ).take K, compQFitAll A Q f (.cons x ρ)
  | _, _, .consumeFirstM K l p _, ρ =>
      ∀ x ∈ (l.eval ρ).take K, compQFitAll A Q p (.cons x ρ)
  | _, _, .foldM K l z f, ρ =>
      ∀ j < K, ∀ x ∈ (l.eval ρ).take K,
        ∀ acc ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)),
          compQFitAll A Q f (.cons x (.cons acc ρ))

theorem compQFit_of_compQFitAll {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Q' : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hQQ' : ∀ g x, Q g x → Q' g x) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      compQFitAll A Q cm ρ → compQFit A Q' cm ρ := by
  intro Γ₀ t₀ cm
  induction cm with
  | ret _ | sample _ _ => intro _ _; trivial
  | query g e => intro ρ h; exact hQQ' g (e.eval ρ) h
  | bind c k ihc ihk =>
    intro ρ h; exact ⟨ihc ρ h.1, fun x hx => ihk _ (h.2 x hx)⟩
  | ite b c d ihc ihd =>
    intro ρ h; dsimp only [compQFitAll, compQFit] at h ⊢
    split at h
    · next hb => simp only [hb]; exact ihc ρ h
    · next hb => simp only [hb]; exact ihd ρ h
  | caseOpt e n s ihn ihs =>
    intro ρ h; dsimp only [compQFitAll, compQFit] at h ⊢
    rcases hval : e.eval ρ with _ | x <;> simp only [hval] at h ⊢
    · exact ihn ρ h
    · exact ihs _ h
  | caseSum e l r ihl ihr =>
    intro ρ h; dsimp only [compQFitAll, compQFit] at h ⊢
    rcases hval : e.eval ρ with x | y <;> simp only [hval] at h ⊢
    · exact ihl _ h
    · exact ihr _ h
  | iter _ _ _ ih =>
    intro ρ h j hj a ha; exact ih _ (h j hj a ha)
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    intro ρ h x hx; exact ih _ (h x hx)
  | foldM K l _ _ ih =>
    intro ρ h j hj x hx acc hacc
    have hxtk : x ∈ (l.eval ρ).take K := by
      rw [List.mem_iff_getElem?]; exact ⟨j, by rw [List.getElem?_take_of_lt hj]; exact hx⟩
    exact ih _ (h j hj x hxtk acc hacc)

/-- Guard-and-`compQFitAll` bound on `exactX`: extends `CompXBExactV.exactX_le_compSumR` by also
forwarding `compQFitAll A Q_q cm ρ` to every `.query g e` site so `hqc` receives `Q_q g (e.eval ρ)`. -/
theorem exactX_le_compSumR_qfit {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I)
    (Q_q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O) (EC : ExtCodeC O I)
    (wt : SiteW O I)
    (R : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Expr O Γ t → Env Γ → Prop)
    (hec : ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ), R e ρ →
      exprExtra E e ρ ≤ wt.e e)
    (hsc : ∀ s {Γ : List (Ty S₀)} (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ), R e ρ →
      EC.sampX s (e.eval ρ) ≤ wt.s s)
    (hqc : ∀ g {Γ : List (Ty S₀)} (e : Expr O Γ (I.dom g)) (ρ : Env Γ),
      R e ρ → Q_q g (e.eval ρ) → EC.queryX g (e.eval ρ) ≤ wt.q g) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      SitesOK A R cm ρ → compQFitAll A Q_q cm ρ → exactX A E EC cm ρ ≤ compSum wt cm := by
  have hloop : ∀ {α : Type} (K M : Nat) (xs : List α) (f : α → Nat),
      (∀ x ∈ xs.take K, f x ≤ M) →
      Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K xs f ≤ K * M :=
    fun K M xs f hf => loopX_le_mul' K M xs f hf
  intro Γ₀ t₀ cm
  induction cm with
  | ret e =>
    intro ρ hR _; simp only [SitesOK] at hR; simp only [exactX, compSum]; exact hec e ρ hR
  | bind c k ihc ihk =>
    intro ρ hR hQ
    simp only [SitesOK, compQFitAll] at hR hQ
    simp only [exactX, compSum]
    refine Nat.add_le_add (ihc ρ hR.1 hQ.1) (csSup_le' ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact ihk _ (hR.2 x hx) (hQ.2 x hx)
  | ite b c d ihc ihd =>
    intro ρ hR hQ
    simp only [SitesOK, compQFitAll] at hR hQ
    simp only [exactX, compSum]
    have hb := hec b ρ hR.1
    have hmax1 := le_max_left (compSum wt c) (compSum wt d)
    have hmax2 := le_max_right (compSum wt c) (compSum wt d)
    by_cases hbt : b.eval ρ = true
    · simp only [hbt, ↓reduceIte] at hQ ⊢
      have := ihc ρ (hR.2.1 hbt) hQ; omega
    · have hbf : b.eval ρ = false := Bool.eq_false_iff.mpr hbt
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
      have := ihd ρ (hR.2.2 hbf) hQ; omega
  | caseOpt e n s ihn ihs =>
    intro ρ hR hQ
    simp only [SitesOK, compQFitAll] at hR hQ
    simp only [exactX, compSum]
    have he := hec e ρ hR.1
    have hmax1 := le_max_left (compSum wt n) (compSum wt s)
    have hmax2 := le_max_right (compSum wt n) (compSum wt s)
    rcases hval : e.eval ρ with _ | v
    · simp only [hval, Option.elim] at hR hQ ⊢
      have := ihn ρ hR.2 hQ; omega
    · simp only [hval, Option.elim] at hR hQ ⊢
      have := ihs (.cons v ρ) hR.2 hQ; omega
  | caseSum e l r ihl ihr =>
    intro ρ hR hQ
    simp only [SitesOK, compQFitAll] at hR hQ
    simp only [exactX, compSum]
    have he := hec e ρ hR.1
    have hmax1 := le_max_left (compSum wt l) (compSum wt r)
    have hmax2 := le_max_right (compSum wt l) (compSum wt r)
    rcases hval : e.eval ρ with a | b
    · simp only [hval, Sum.elim] at hR hQ ⊢
      have := ihl (.cons a ρ) hR.2 hQ; omega
    · simp only [hval, Sum.elim] at hR hQ ⊢
      have := ihr (.cons b ρ) hR.2 hQ; omega
  | sample s e =>
    intro ρ hR _
    simp only [SitesOK] at hR; simp only [exactX, compSum]
    exact Nat.add_le_add (hec e ρ hR) (hsc s e ρ hR)
  | query g e =>
    intro ρ hR hQ
    simp only [SitesOK, compQFitAll] at hR hQ; simp only [exactX, compSum]
    exact Nat.add_le_add (hec e ρ hR) (hqc g e ρ hR hQ)
  | iter n e body ih =>
    intro ρ hR hQ
    simp only [SitesOK, compQFitAll] at hR hQ
    simp only [exactX, compSum]
    refine Nat.add_le_add (hec e ρ hR.1) (Nat.mul_le_mul_left n (csSup_le' ?_))
    rintro _ ⟨k, hk, a, ha, rfl⟩
    exact ih _ (hR.2 k hk a ha) (hQ k hk a ha)
  | findM K l p ih | anyM K l p ih | mapM K l p ih =>
    intro ρ hR hQ
    simp only [SitesOK, compQFitAll] at hR hQ; simp only [exactX, compSum]
    exact Nat.add_le_add (hec l ρ hR.1) (hloop K _ _ _ fun x hx => ih _ (hR.2 x hx) (hQ x hx))
  | consumeFirstM K l p mk ih =>
    intro ρ hR hQ
    simp only [SitesOK, compQFitAll] at hR hQ; simp only [exactX, compSum]
    exact Nat.add_le_add (hec l ρ hR.1) (hloop K _ _ _ fun x hx =>
      Nat.add_le_add (ih _ (hR.2 x hx).1 (hQ x hx)) (hec mk _ (hR.2 x hx).2))
  | foldM K l z f ih =>
    intro ρ hR hQ
    simp only [SitesOK, compQFitAll] at hR hQ
    simp only [exactX, compSum]
    refine Nat.add_le_add (Nat.add_le_add (hec l ρ hR.1) (hec z ρ hR.2.1))
      (Nat.mul_le_mul_left K (csSup_le' ?_))
    rintro _ ⟨k, hk, x, hx, acc, ha, rfl⟩
    exact ih _ (hR.2.2 k hk x hx acc ha) (hQ k hk x hx acc ha)

@[expose] def CompParamsFit (w K_max : Nat)
    (B_byte B_mk B_dom B_ad B_arg L_list N_nat : Lin10) (P : EvalParams) : Prop :=
  ParamsFit w K_max B_byte L_list N_nat P ∧
  (B_mk.m0 = 0 ∧ B_mk.m1 = 0) ∧
  (B_dom.m0 = 0 ∧ B_dom.m1 = 0) ∧
  (B_ad.m0 = 0 ∧ B_ad.m1 = 0) ∧
  (B_arg.m0 = 0 ∧ B_arg.m1 = 0) ∧
  Fits w (2 * P.N0) ∧
  (∀ r0' r1', 2 * P.N0 ≤ N_nat.eval { P with r0 := r0', r1 := r1' })

theorem compParamsFit_setR {w K_max : Nat}
    {B_byte B_mk B_dom B_ad B_arg L_list N_nat : Lin10} {P : EvalParams}
    (hP : CompParamsFit w K_max B_byte B_mk B_dom B_ad B_arg L_list N_nat P) (r0' r1' : Nat)
    (hr0 : r0' ≤ K_max) (hr1 : r1' ≤ K_max) :
    CompParamsFit w K_max B_byte B_mk B_dom B_ad B_arg L_list N_nat
      { P with r0 := r0', r1 := r1' } :=
  ⟨paramsFit_setR hP.1 r0' r1' hr0 hr1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1,
    hP.2.2.2.2.2.1, fun a b => hP.2.2.2.2.2.2 a b⟩

private theorem mem_support_sampleIndex_le {M x : Nat} (hx : x ∈ support (sampleIndex M)) :
    x ≤ M := by
  unfold sampleIndex at hx
  split_ifs at hx with h0
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨y, -, rfl⟩
    exact le_of_lt y.isLt
  · simp only [support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact Nat.zero_le _

private theorem compParamsFit_setLoopP {w K_max : Nat}
    {B_byte B_mk B_dom B_ad B_arg L_list N_nat : Lin10} {P : EvalParams}
    (hP : CompParamsFit w K_max B_byte B_mk B_dom B_ad B_arg L_list N_nat P)
    (depth : Bool) {k : Nat} (hk : k ≤ K_max) :
    CompParamsFit w K_max B_byte B_mk B_dom B_ad B_arg L_list N_nat (setLoopP depth P k) := by
  cases depth
  · exact compParamsFit_setR hP k 0 hk (Nat.zero_le _)
  · exact compParamsFit_setR hP P.r0 k hP.1.r0_le hk

private theorem queryArgOK_setLoopP {w K_max : Nat}
    {B_byte B_mk B_dom B_ad B_arg L_list N_nat : Lin10} {P : EvalParams}
    (hP : CompParamsFit w K_max B_byte B_mk B_dom B_ad B_arg L_list N_nat P)
    (depth : Bool) (k : Nat) :
    QueryArgOK (B_dom.eval (setLoopP depth P k) + 30000) (B_mk.eval (setLoopP depth P k))
      (B_dom.eval (setLoopP depth P k)) (B_ad.eval (setLoopP depth P k))
      (B_arg.eval (setLoopP depth P k)) =
    QueryArgOK (B_dom.eval P + 30000) (B_mk.eval P) (B_dom.eval P)
      (B_ad.eval P) (B_arg.eval P) := by
  rw [setLoopP_eval_free hP.2.1, setLoopP_eval_free hP.2.2.1,
    setLoopP_eval_free hP.2.2.2.1, setLoopP_eval_free hP.2.2.2.2.1]

private theorem evalCompShp_iter_loop {w K_max : Nat} {mode : AnsMode}
    {B_byte B_mk B_dom B_ad B_arg L_list N_nat : Lin10} (A : AnsPred pqPrfHmacIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (n : Nat) (e : Expr pqAtomicOps Γ t) (body : Comp pqAtomicOps pqPrfHmacIface (t :: Γ) t)
    (depth : Bool) (ctx : List VShp) (P : EvalParams) (ρ : Env Γ)
    (hP : CompParamsFit w K_max B_byte B_mk B_dom B_ad B_arg L_list N_nat P)
    (hn400 : n ≤ 400) (hcapB : compCapsOK K_max P.N0 body)
    {se inv : VShp}
    (fe : exprFitsW w sEnc e ρ)
    (xe : exprExtra (pqAuthEMF w) e ρ ≤ opCharge (cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P)) e)
    (hbok : (evalCompShp true mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (inv :: ctx) body).1 = true)
    (ih : ∀ (P' : EvalParams) (ρ' : Env (t :: Γ)),
      CompParamsFit w K_max B_byte B_mk B_dom B_ad B_arg L_list N_nat P' →
      compCapsOK K_max P'.N0 body → EnvShpOK P' ρ' (inv :: ctx) →
      (evalCompShp true mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (inv :: ctx) body).1 = true →
      (∀ v ∈ gsupp pqPrfHmacIface A (wireEval body ρ'),
        VShpOK P' t v (evalCompShp true mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (inv :: ctx) body).2) ∧
      compFitsW w sEnc A body ρ' ∧
      compQFitAll A (QueryArgOK (B_dom.eval P' + 30000) (B_mk.eval P') (B_dom.eval P')
        (B_ad.eval P') (B_arg.eval P')) body ρ' ∧
      SitesOK A (fun e' ρ'' =>
        exprExtra (pqAuthEMF w) e' ρ'' ≤ opCharge (cwTightB (isTightByteCap B_byte) P'.W0 (B_byte.eval P')) e') body ρ')
    (hctxF : ∀ k, EnvShpOK (setLoopP depth P k) ρ ctx)
    (he0 : VShpOK (setLoopP depth P 0) t (e.eval ρ) se)
    (hwInv : wfShp t inv = true) (hfInv : shpFitsB B_byte L_list N_nat inv = true)
    (hleE : leShp se inv = true)
    (hleStep : leShp (evalCompShp true mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (inv :: ctx) body).2
      (if !depth then shiftR0Shp inv else shiftR1Shp inv) = true) :
    (∀ v ∈ gsupp pqPrfHmacIface A (wireEval (.iter n e body) ρ),
      VShpOK (setLoopP depth P ((Lin10.const 400).eval P)) t v inv) ∧
    compFitsW w sEnc A (.iter n e body) ρ ∧
    compQFitAll A (QueryArgOK (B_dom.eval P + 30000) (B_mk.eval P) (B_dom.eval P)
      (B_ad.eval P) (B_arg.eval P)) (.iter n e body) ρ ∧
    SitesOK A (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P)) e')
      (.iter n e body) ρ := by
  have hnFit : Fits w n :=
    fits_mono hn400 (lt_of_lt_of_le (by decide : 400 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hP.1.1))
  have hBfit : Fits w (9 * B_byte.eval P + 1536) := fits_mono (by omega) hP.1.2.2.2.2.2.1
  have hIter : ∀ j ≤ K_max, ∀ a ∈ gsupp pqPrfHmacIface A
      (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      VShpOK (setLoopP depth P j) _ a inv := by
    have hstep := Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_iterM_fits A
      (fun j a => j ≤ K_max → VShpOK (setLoopP depth P j) _ a inv) 1
      (fun a => wireEval body (.cons a ρ))
      (fun k a ha y hy hk1 => by
        have hk : k ≤ K_max := by omega
        have hPk := compParamsFit_setLoopP hP depth hk
        have hN0 : (setLoopP depth P k).N0 = P.N0 := by cases depth <;> rfl
        obtain ⟨vb, _, _, _⟩ := ih (setLoopP depth P k) (.cons a ρ) hPk (hN0 ▸ hcapB) ⟨ha hk, hctxF k⟩ hbok
        have hwSh : wfShp t (if !depth then shiftR0Shp inv else shiftR1Shp inv) = true := by
          cases depth <;> simp [shiftR0Shp, shiftR1Shp, wfShp_mapLin, hwInv]
        exact (vshpOK_shiftLoop_iff depth P k _ y inv).mp
          (vshpOK_mono (P := setLoopP depth P k) hPk.1.2.2.1 _ _ hwSh hleStep (vb y hy)))
    intro j hjK a ha
    have ve0 := vshpOK_mono (P := setLoopP depth P 0) (by cases depth <;> exact hP.1.2.2.1) _ _ hwInv hleE he0
    simpa using hstep j 0 (e.eval ρ) (fun _ => ve0) a ha (by simpa using hjK)
  have hStepAll : ∀ j < n, ∀ a ∈ gsupp pqPrfHmacIface A
      (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      ValFitsW w sEnc _ a ∧ compFitsW w sEnc A body (.cons a ρ) ∧
      compQFitAll A (QueryArgOK (B_dom.eval P + 30000) (B_mk.eval P) (B_dom.eval P)
        (B_ad.eval P) (B_arg.eval P)) body (.cons a ρ) ∧
      SitesOK A (fun e' ρ' =>
        exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P)) e')
        body (.cons a ρ) := by
    intro j hj a ha
    have hjK : j ≤ K_max := by have := hP.1.kmax_ge; omega
    have va := hIter j hjK a ha; have hPj := compParamsFit_setLoopP hP depth hjK
    have hBeq := setLoopP_eval_free hP.1.2.2.2.2.1 depth P j
    have hW0 : (setLoopP depth P j).W0 = P.W0 := by cases depth <;> rfl
    have hN0 : (setLoopP depth P j).N0 = P.N0 := by cases depth <;> rfl
    have vfit := vshpOK_valFitsW hPj.1.2.2.1 (by rwa [hBeq]) hPj.1.fitsL hPj.1.fitsN _ a hfInv va
    obtain ⟨_, fb, qb, sb⟩ := ih (setLoopP depth P j) (.cons a ρ) hPj (hN0 ▸ hcapB) ⟨va, hctxF j⟩ hbok
    rw [queryArgOK_setLoopP hP depth j] at qb; rw [hW0, hBeq] at sb
    exact ⟨vfit, fb, qb, sb⟩
  simp only [wireEval, compFitsW, compQFitAll, SitesOK]
  exact ⟨fun v hv => vshpOK_mono_setLoopP (by simpa [Lin10.eval, Lin10.const] using hn400) depth _ v inv
      (hIter n (le_trans hn400 hP.1.kmax_ge) v hv),
    ⟨hnFit, fe, fun j hj a ha => ⟨(hStepAll j hj a ha).1, (hStepAll j hj a ha).2.1⟩⟩,
    fun j hj a ha => (hStepAll j hj a ha).2.2.1,
    ⟨xe, fun j hj a ha => (hStepAll j hj a ha).2.2.2⟩⟩

private theorem evalCompShp_foldM_loop {w K_max : Nat} {mode : AnsMode}
    {B_byte B_mk B_dom B_ad B_arg L_list N_nat : Lin10} (A : AnsPred pqPrfHmacIface)
    {Γ : List (Ty pqAtomicSig)} {a t : Ty pqAtomicSig}
    (K : Nat) (l : Expr pqAtomicOps Γ (.list a)) (z : Expr pqAtomicOps Γ t)
    (f : Comp pqAtomicOps pqPrfHmacIface (a :: t :: Γ) t)
    (depth : Bool) (ctx : List VShp) (P : EvalParams) (ρ : Env Γ)
    (hP : CompParamsFit w K_max B_byte B_mk B_dom B_ad B_arg L_list N_nat P)
    (hK : K ≤ K_max) (hcapF : compCapsOK K_max P.N0 f)
    {ll : Lin10} {sx sz inv : VShp}
    (vl : VShpOK P (.list a) (l.eval ρ) (.list ll sx)) (fl : exprFitsW w sEnc l ρ)
    (xl : exprExtra (pqAuthEMF w) l ρ ≤ opCharge (cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P)) l)
    (fz : exprFitsW w sEnc z ρ)
    (xz : exprExtra (pqAuthEMF w) z ρ ≤ opCharge (cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P)) z)
    (hfok : (evalCompShp true mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (sx :: inv :: ctx) f).1 = true)
    (ih : ∀ (P' : EvalParams) (ρ' : Env (a :: t :: Γ)),
      CompParamsFit w K_max B_byte B_mk B_dom B_ad B_arg L_list N_nat P' →
      compCapsOK K_max P'.N0 f → EnvShpOK P' ρ' (sx :: inv :: ctx) →
      (evalCompShp true mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (sx :: inv :: ctx) f).1 = true →
      (∀ v ∈ gsupp pqPrfHmacIface A (wireEval f ρ'),
        VShpOK P' t v (evalCompShp true mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (sx :: inv :: ctx) f).2) ∧
      compFitsW w sEnc A f ρ' ∧
      compQFitAll A (QueryArgOK (B_dom.eval P' + 30000) (B_mk.eval P') (B_dom.eval P')
        (B_ad.eval P') (B_arg.eval P')) f ρ' ∧
      SitesOK A (fun e' ρ'' =>
        exprExtra (pqAuthEMF w) e' ρ'' ≤ opCharge (cwTightB (isTightByteCap B_byte) P'.W0 (B_byte.eval P')) e') f ρ')
    (hctxF : ∀ k, EnvShpOK (setLoopP depth P k) ρ ctx)
    (hsxF : ∀ k y, VShpOK P a y sx → VShpOK (setLoopP depth P k) a y sx)
    (hz0 : VShpOK (setLoopP depth P 0) t (z.eval ρ) sz)
    (hwInv : wfShp t inv = true) (hfInv : shpFitsB B_byte L_list N_nat inv = true)
    (hleZ : leShp sz inv = true)
    (hleStep : leShp (evalCompShp true mode B_byte B_mk B_dom B_ad B_arg L_list N_nat (sx :: inv :: ctx) f).2
      (if !depth then shiftR0Shp inv else shiftR1Shp inv) = true) :
    (∀ v ∈ gsupp pqPrfHmacIface A (wireEval (.foldM K l z f) ρ),
      VShpOK (setLoopP depth P (ll.eval P)) t v inv) ∧
    compFitsW w sEnc A (.foldM K l z f) ρ ∧
    compQFitAll A (QueryArgOK (B_dom.eval P + 30000) (B_mk.eval P) (B_dom.eval P)
      (B_ad.eval P) (B_arg.eval P)) (.foldM K l z f) ρ ∧
    SitesOK A (fun e' ρ' =>
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P)) e')
      (.foldM K l z f) ρ := by
  have hBfit : Fits w (9 * B_byte.eval P + 1536) := fits_mono (by omega) hP.1.2.2.2.2.2.1
  have hFold : ∀ (ys : List _), ys.length ≤ K_max → (∀ x ∈ ys, VShpOK P _ x sx) →
      ∀ acc ∈ gsupp pqPrfHmacIface A
        (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ys),
      VShpOK (setLoopP depth P ys.length) _ acc inv := by
    have hstep := Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_foldML_fits A
      (fun k acc => k ≤ K_max → VShpOK (setLoopP depth P k) _ acc inv)
      (fun x => VShpOK P _ x sx) 1 (fun x acc => wireEval f (.cons x (.cons acc ρ)))
      (fun k x acc hx hacc acc' hacc' hk1 => by
        have hk : k ≤ K_max := by omega
        have hPk := compParamsFit_setLoopP hP depth hk
        have hN0 : (setLoopP depth P k).N0 = P.N0 := by cases depth <;> rfl
        obtain ⟨vf, _, _, _⟩ := ih (setLoopP depth P k) (.cons x (.cons acc ρ)) hPk (hN0 ▸ hcapF)
          ⟨hsxF k x hx, hacc hk, hctxF k⟩ hfok
        have hwSh : wfShp t (if !depth then shiftR0Shp inv else shiftR1Shp inv) = true := by
          cases depth <;> simp [shiftR0Shp, shiftR1Shp, wfShp_mapLin, hwInv]
        exact (vshpOK_shiftLoop_iff depth P k _ acc' inv).mp
          (vshpOK_mono (P := setLoopP depth P k) hPk.1.2.2.1 _ _ hwSh hleStep (vf acc' hacc')))
    intro ys hlen hys acc hacc
    have vz0 := vshpOK_mono (P := setLoopP depth P 0) (by cases depth <;> exact hP.1.2.2.1) _ _ hwInv hleZ hz0
    simpa using hstep ys 0 (z.eval ρ) hys (fun _ => vz0) acc hacc (by simpa using hlen)
  have hStepAll : ∀ j < K, ∀ x ∈ (l.eval ρ).take K,
      ∀ acc ∈ gsupp pqPrfHmacIface A
        (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j)),
      ValFitsW w sEnc _ acc ∧ compFitsW w sEnc A f (.cons x (.cons acc ρ)) ∧
      compQFitAll A (QueryArgOK (B_dom.eval P + 30000) (B_mk.eval P) (B_dom.eval P)
        (B_ad.eval P) (B_arg.eval P)) f (.cons x (.cons acc ρ)) ∧
      SitesOK A (fun e' ρ' =>
        exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P)) e')
        f (.cons x (.cons acc ρ)) := by
    intro j hj x hxtk acc hacc
    set k := ((l.eval ρ).take j).length
    have hk_le : k ≤ K_max := by have := List.length_take_le j (l.eval ρ); omega
    have vacc := hFold ((l.eval ρ).take j) hk_le (fun y hy => vl.2.2 y (List.mem_of_mem_take hy)) acc hacc
    have hPk := compParamsFit_setLoopP hP depth hk_le
    have hBeq := setLoopP_eval_free hP.1.2.2.2.2.1 depth P k
    have hW0 : (setLoopP depth P k).W0 = P.W0 := by cases depth <;> rfl
    have hN0 : (setLoopP depth P k).N0 = P.N0 := by cases depth <;> rfl
    have vfit := vshpOK_valFitsW hPk.1.2.2.1 (by rwa [hBeq]) hPk.1.fitsL hPk.1.fitsN _ acc hfInv vacc
    obtain ⟨_, ff, qf, sf⟩ := ih (setLoopP depth P k) (.cons x (.cons acc ρ)) hPk (hN0 ▸ hcapF)
      ⟨hsxF k x (vl.2.2 x (List.mem_of_mem_take hxtk)), vacc, hctxF k⟩ hfok
    rw [queryArgOK_setLoopP hP depth k] at qf; rw [hW0, hBeq] at sf
    exact ⟨vfit, ff, qf, sf⟩
  simp only [wireEval, compFitsW, compQFitAll, SitesOK]
  exact ⟨fun v hv => vshpOK_mono_setLoopP (le_trans (List.length_take_le' _ _) vl.2.1) depth _ v inv
      (hFold ((l.eval ρ).take K) (le_trans (List.length_take_le K _) hK)
        (fun y hy => vl.2.2 y (List.mem_of_mem_take hy)) v hv),
    ⟨fits_mono hK hP.1.2.2.2.1, fl, fz, fun j hj x hx acc hacc =>
      have hxtk : x ∈ (l.eval ρ).take K := by
        rw [List.mem_iff_getElem?]; exact ⟨j, by rw [List.getElem?_take_of_lt hj]; exact hx⟩
      ⟨(hStepAll j hj x hxtk acc hacc).1, (hStepAll j hj x hxtk acc hacc).2.1⟩⟩,
    fun j hj x hxtk acc hacc => (hStepAll j hj x hxtk acc hacc).2.2.1,
    ⟨xl, xz, fun j hj x hxtk acc hacc => (hStepAll j hj x hxtk acc hacc).2.2.2⟩⟩

/-- Soundness of `evalCompShp`: proves `VShpOK` on `gsupp`, `compFitsW`, `compQFit` for
`QueryArgOK`, and `SitesOK` for `cwTight` simultaneously in a single pass. -/
theorem evalCompShp_sound {w K_max : Nat} {mode : AnsMode}
    {B_byte B_mk B_dom B_ad B_arg L_list N_nat : Lin10}
    (A : AnsPred pqPrfHmacIface)
    [BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote)]
    [BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
      (wireSpec pqPrfHmacIface).Range q)]
    (hAns : ∀ (P' : EvalParams), P'.w1 + P'.w2 + P'.w3 + P'.w4 ≤ P'.W0 →
      ∀ (g : pqPrfHmacIface.Tag) (sa : VShp) (x : (pqPrfHmacIface.dom g).denote)
        (y : (pqPrfHmacIface.cod g).denote),
        wfShp (pqPrfHmacIface.dom g) sa = true →
        VShpOK P' (pqPrfHmacIface.dom g) x sa →
        checkQueryArgShp B_mk B_dom B_ad B_arg g sa = true →
        A g x y →
        VShpOK P' (pqPrfHmacIface.cod g) y (evalQueryAnsShp mode g sa)) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrfHmacIface Γ t) (depth : Bool) (ctx : List VShp)
      (P : EvalParams) (ρ : Env Γ),
      CompParamsFit w K_max B_byte B_mk B_dom B_ad B_arg L_list N_nat P →
      compCapsOK K_max P.N0 c →
      EnvShpOK P ρ ctx →
      (evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx c).1 = true →
      (∀ v ∈ gsupp pqPrfHmacIface A (wireEval c ρ),
        VShpOK P t v
          (evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx c).2) ∧
      compFitsW w sEnc A c ρ ∧
      compQFitAll A (QueryArgOK (B_dom.eval P + 30000) (B_mk.eval P) (B_dom.eval P)
        (B_ad.eval P) (B_arg.eval P)) c ρ ∧
      SitesOK A (fun e' ρ' =>
        exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P)) e') c ρ := by
  intro Γ₀ t₀ c
  induction c with
  | ret e =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalCompShp] at hok ⊢
    obtain ⟨ve, fe, xe⟩ := evalExprShp_sound e depth ctx P ρ hP.1 hcap hρ hok
    refine ⟨fun v hv => ?_, fe, trivial, xe⟩
    rw [mem_gsupp_pure hv]; exact ve
  | bind c k ihc ihk =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalCompShp] at hok ⊢
    obtain ⟨hck, _, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hck
    obtain ⟨vc, fc, qc, sc⟩ := ihc depth ctx P ρ hP hcap.1 hρ hck.1
    have hfcFit := (evalCompShp_wf_fits hck.1).2
    have hBfit : Fits w (9 * B_byte.eval P + 1536) :=
      fits_mono (by omega) hP.1.2.2.2.2.2.1
    let rc := evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx c
    have hkAll : ∀ x ∈ gsupp pqPrfHmacIface A (wireEval c ρ),
        ValFitsW w sEnc _ x ∧
        (∀ y ∈ gsupp pqPrfHmacIface A (wireEval k (.cons x ρ)),
          VShpOK P _ y (evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat
            (rc.2 :: ctx) k).2) ∧
        compFitsW w sEnc A k (.cons x ρ) ∧
        compQFitAll A (QueryArgOK (B_dom.eval P + 30000) (B_mk.eval P) (B_dom.eval P)
          (B_ad.eval P) (B_arg.eval P)) k (.cons x ρ) ∧
        SitesOK A (fun e' ρ' =>
          exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P)) e') k (.cons x ρ) := by
      intro x hx
      have vx := vc x hx
      have vfit := vshpOK_valFitsW hP.1.2.2.1 hBfit hP.1.fitsL
        hP.1.fitsN _ x hfcFit vx
      obtain ⟨vk, fk, qk, sk⟩ := ihk depth (rc.2 :: ctx) P (.cons x ρ) hP hcap.2 ⟨vx, hρ⟩ hck.2
      exact ⟨vfit, vk, fk, qk, sk⟩
    simp only [mkShpOut, compFitsW, compQFitAll, SitesOK]
    refine ⟨?_, ⟨fc, fun x hx => ⟨(hkAll x hx).1, (hkAll x hx).2.2.1⟩⟩,
      ⟨qc, fun x hx => (hkAll x hx).2.2.2.1⟩, ⟨sc, fun x hx => (hkAll x hx).2.2.2.2⟩⟩
    intro y hy
    obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
    exact (hkAll x hx).2.1 y hyk
  | ite b c d ihc ihd =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalCompShp] at hok ⊢
    obtain ⟨hbcd, hwJ, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hbcd
    obtain ⟨_, fb, xb⟩ := evalExprShp_sound b depth ctx P ρ hP.1 hcap.1 hρ hbcd.1.1
    have hwc := (evalCompShp_wf_fits hbcd.1.2).1
    have hwd := (evalCompShp_wf_fits hbcd.2).1
    simp only [mkShpOut, wireEval, compFitsW, compQFitAll, SitesOK]
    by_cases hb : b.eval ρ = true
    · obtain ⟨vc, fc, qc, sc⟩ := ihc depth ctx P ρ hP hcap.2.1 hρ hbcd.1.2
      simp only [hb, ↓reduceIte]
      exact ⟨fun v hv => vshpOK_mono hP.1.2.2.1 _ _ hwJ (leShp_join_left _ hwc hwd) (vc v hv),
        ⟨fb, fc⟩, qc, ⟨xb, fun _ => sc, Bool.noConfusion⟩⟩
    · have hbf : b.eval ρ = false := Bool.eq_false_iff.mpr hb
      obtain ⟨vd, fd, qd, sd⟩ := ihd depth ctx P ρ hP hcap.2.2 hρ hbcd.2
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun v hv => vshpOK_mono hP.1.2.2.1 _ _ hwJ (leShp_join_right _ hwc hwd) (vd v hv),
        ⟨fb, fd⟩, qd, ⟨xb, False.elim, fun _ => sd⟩⟩
  | caseOpt e n s ihn ihs =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalCompShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i sx heq
    obtain ⟨hens, hwJ, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hens
    obtain ⟨ve, fe, xe⟩ := evalExprShp_sound e depth ctx P ρ hP.1 hcap.1 hρ hens.1.1
    rw [heq] at ve
    have hwn := (evalCompShp_wf_fits hens.1.2).1
    have hws := (evalCompShp_wf_fits hens.2).1
    simp only [mkShpOut, wireEval, compFitsW, compQFitAll, SitesOK]
    cases hval : e.eval ρ with
    | none =>
      obtain ⟨vn, fn, qn, sn⟩ := ihn depth ctx P ρ hP hcap.2.1 hρ hens.1.2
      simp only [Option.elim]
      exact ⟨fun v hv => vshpOK_mono hP.1.2.2.1 _ _ hwJ (leShp_join_left _ hwn hws) (vn v hv),
        ⟨fe, fn⟩, qn, ⟨xe, sn⟩⟩
    | some x =>
      rw [hval] at ve
      obtain ⟨vs, fs, qs, ss⟩ := ihs depth (sx :: ctx) P (.cons x ρ) hP hcap.2.2 ⟨ve.2, hρ⟩ hens.2
      simp only [Option.elim]
      exact ⟨fun v hv => vshpOK_mono hP.1.2.2.1 _ _ hwJ (leShp_join_right _ hwn hws) (vs v hv),
        ⟨fe, fs⟩, qs, ⟨xe, ss⟩⟩
  | caseSum e l r ihl ihr =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalCompShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i sl sr heq
    obtain ⟨helr, hwJ, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at helr
    obtain ⟨ve, fe, xe⟩ := evalExprShp_sound e depth ctx P ρ hP.1 hcap.1 hρ helr.1.1
    rw [heq] at ve
    have hwl := (evalCompShp_wf_fits helr.1.2).1
    have hwr := (evalCompShp_wf_fits helr.2).1
    simp only [mkShpOut, wireEval, compFitsW, compQFitAll, SitesOK]
    cases hval : e.eval ρ with
    | inl x =>
      rw [hval] at ve
      obtain ⟨vl, fl, ql, sl0⟩ := ihl depth (sl :: ctx) P (.cons x ρ) hP hcap.2.1
        ⟨ve.2.2, hρ⟩ helr.1.2
      simp only [Sum.elim]
      exact ⟨fun v hv => vshpOK_mono hP.1.2.2.1 _ _ hwJ (leShp_join_left _ hwl hwr) (vl v hv),
        ⟨fe, fl⟩, ql, ⟨xe, sl0⟩⟩
    | inr y =>
      rw [hval] at ve
      obtain ⟨vr, fr, qr, sr0⟩ := ihr depth (sr :: ctx) P (.cons y ρ) hP hcap.2.2
        ⟨ve.2.2, hρ⟩ helr.2
      simp only [Sum.elim]
      exact ⟨fun v hv => vshpOK_mono hP.1.2.2.1 _ _ hwJ (leShp_join_right _ hwl hwr) (vr v hv),
        ⟨fe, fr⟩, qr, ⟨xe, sr0⟩⟩
  | sample s e =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalCompShp] at hok ⊢
    obtain ⟨heok, _, hfOut⟩ := mkShpOut_props hok
    obtain ⟨_, fe, xe⟩ := evalExprShp_sound e depth ctx P ρ hP.1 hcap.2 hρ heok
    have hBfit : Fits w (9 * B_byte.eval P + 1536) :=
      fits_mono (by omega) hP.1.2.2.2.2.2.1
    have hsamp : ∀ v ∈ support (pqPrfHmacIface.smp.samp s (e.eval ρ)),
        VShpOK P (pqPrfHmacIface.smp.sTy s) v (evalSampShp s) := by
      intro v hv
      cases s with
      | bool => trivial
      | index M =>
        have hM : M ≤ 2 * P.N0 := hcap.1
        have hvM : v ≤ M := mem_support_sampleIndex_le hv
        show v ≤ (Lin10.ceilN 2).eval P
        have h2N : (Lin10.ceilN 2).eval P = 2 * P.N0 := by simp [Lin10.eval, Lin10.ceilN]
        rw [h2N]
        exact le_trans hvM hM
      | base b =>
        cases b <;> rfl
    simp only [mkShpOut, wireEval, compFitsW, compQFitAll, SitesOK]
    refine ⟨fun v hv => hsamp v (gsupp_coins_subset A _ hv), ⟨fe, fun v hv => ?_⟩, trivial, xe⟩
    exact vshpOK_valFitsW hP.1.2.2.1 hBfit hP.1.fitsL
      hP.1.fitsN _ v hfOut (hsamp v hv)
  | query g e =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalCompShp] at hok ⊢
    obtain ⟨heq, _, hfOut⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at heq
    obtain ⟨ve, fe, xe⟩ := evalExprShp_sound e depth ctx P ρ hP.1 hcap hρ heq.1
    have hwe := (evalExprShp_wf_fits heq.1).1
    have hqArg := checkQueryArgShp_sound hP.1.2.2.1 B_mk B_dom B_ad B_arg g _ (e.eval ρ) heq.2 ve
    have hBfit : Fits w (9 * B_byte.eval P + 1536) :=
      fits_mono (by omega) hP.1.2.2.2.2.2.1
    have hyAll : ∀ y, A g (e.eval ρ) y →
        VShpOK P (pqPrfHmacIface.cod g) y
          (evalQueryAnsShp mode g (evalExprShp depth B_byte L_list N_nat ctx e).2) ∧
        ValFitsW w sEnc (pqPrfHmacIface.cod g) y := by
      intro y hy
      have vy := hAns P hP.1.2.2.1 g _ (e.eval ρ) y hwe ve heq.2 hy
      exact ⟨vy, vshpOK_valFitsW hP.1.2.2.1 hBfit hP.1.fitsL
        hP.1.fitsN _ y hfOut vy⟩
    simp only [mkShpOut, wireEval, compFitsW, compQFitAll, SitesOK]
    exact ⟨fun y hy => (hyAll y (gsupp_query_inr_subset A g (e.eval ρ) hy)).1,
      ⟨fe, fun y hy => (hyAll y hy).2⟩, hqArg, xe⟩
  | iter n e body ih =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalCompShp] at hok ⊢
    cases depth
    · simp only [Bool.not_false, ↓reduceIte] at hok ⊢
      obtain ⟨hcond, _, _⟩ := mkShpOut_props hok
      simp only [Bool.and_eq_true, and_assoc] at hcond
      rcases hcond with ⟨heok, _, _, hbok, hctxFree, heFree, hinvFree, hwInv, hfInv, hleE, hleStep⟩
      obtain ⟨ve, fe, xe⟩ := evalExprShp_sound e false ctx P ρ hP.1 hcap.2.1 hρ heok
      obtain ⟨hv1, fOut, qOut, sOut⟩ := evalCompShp_iter_loop A n e body false ctx P ρ hP hcap.1 hcap.2.2
        fe xe hbok (fun P' ρ' => ih true _ P' ρ')
        (fun k => envShpOK_r01Free P k 0 ρ hctxFree hρ) (vshpOK_r01Free P 0 0 _ _ heFree ve)
        hwInv hfInv hleE hleStep
      exact ⟨fun v hv => vshpOK_substR0 ⟨rfl, rfl⟩ P _ v hinvFree (hv1 v hv), fOut, qOut, sOut⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      obtain ⟨hcond, _, _⟩ := mkShpOut_props hok
      simp only [Bool.and_eq_true, and_assoc] at hcond
      rcases hcond with ⟨heok, _, _, hbok, hctxFree, heFree, hwInv, hfInv, hleE, hleStep⟩
      obtain ⟨ve, fe, xe⟩ := evalExprShp_sound e true ctx P ρ hP.1 hcap.2.1 hρ heok
      obtain ⟨hv1, fOut, qOut, sOut⟩ := evalCompShp_iter_loop A n e body true ctx P ρ hP hcap.1 hcap.2.2
        fe xe hbok (fun P' ρ' => ih true _ P' ρ')
        (fun k => envShpOK_r1Free P k ρ hctxFree hρ) (vshpOK_r1Free P 0 _ _ heFree ve)
        hwInv hfInv hleE hleStep
      exact ⟨fun v hv => (vshpOK_substR1 rfl P _ v _).mpr (hv1 v hv), fOut, qOut, sOut⟩
  | findM K l p ih =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalCompShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i ll sx heq
    obtain ⟨hlp, _, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hlp
    obtain ⟨vl, fl, xl⟩ := evalExprShp_sound l depth ctx P ρ hP.1 hcap.2.1 hρ hlp.1
    rw [heq] at vl
    have hpAll : ∀ x ∈ (l.eval ρ).take K,
        compFitsW w sEnc A p (.cons x ρ) ∧
        compQFitAll A (QueryArgOK (B_dom.eval P + 30000) (B_mk.eval P) (B_dom.eval P)
          (B_ad.eval P) (B_arg.eval P)) p (.cons x ρ) ∧
        SitesOK A (fun e' ρ' =>
          exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P)) e')
          p (.cons x ρ) := by
      intro x hx
      obtain ⟨_, fp, qp, sp⟩ := ih depth (sx :: ctx) P (.cons x ρ) hP hcap.2.2
        ⟨vl.2.2 x (List.mem_of_mem_take hx), hρ⟩ hlp.2
      exact ⟨fp, qp, sp⟩
    simp only [mkShpOut, wireEval, compFitsW, compQFitAll, SitesOK]
    refine ⟨?_, ⟨fits_mono hcap.1 hP.1.2.2.2.1, fl, fun x hx => (hpAll x hx).1⟩,
      fun x hx => (hpAll x hx).2.1, ⟨xl, fun x hx => (hpAll x hx).2.2⟩⟩
    rintro (_ | v) hv
    · exact ⟨vl.1, trivial⟩
    · exact ⟨vl.1, vl.2.2 v (List.mem_of_mem_take (gsupp_findML_mem A _ _ v hv))⟩
  | anyM K l p ih =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalCompShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i ll sx heq
    obtain ⟨hlp, _, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hlp
    obtain ⟨vl, fl, xl⟩ := evalExprShp_sound l depth ctx P ρ hP.1 hcap.2.1 hρ hlp.1
    rw [heq] at vl
    have hpAll : ∀ x ∈ (l.eval ρ).take K,
        compFitsW w sEnc A p (.cons x ρ) ∧
        compQFitAll A (QueryArgOK (B_dom.eval P + 30000) (B_mk.eval P) (B_dom.eval P)
          (B_ad.eval P) (B_arg.eval P)) p (.cons x ρ) ∧
        SitesOK A (fun e' ρ' =>
          exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB (isTightByteCap B_byte) P.W0 (B_byte.eval P)) e')
          p (.cons x ρ) := by
      intro x hx
      obtain ⟨_, fp, qp, sp⟩ := ih depth (sx :: ctx) P (.cons x ρ) hP hcap.2.2
        ⟨vl.2.2 x (List.mem_of_mem_take hx), hρ⟩ hlp.2
      exact ⟨fp, qp, sp⟩
    simp only [mkShpOut, wireEval, compFitsW, compQFitAll, SitesOK]
    exact ⟨fun _ _ => trivial, ⟨fits_mono hcap.1 hP.1.2.2.2.1, fl, fun x hx => (hpAll x hx).1⟩,
      fun x hx => (hpAll x hx).2.1, ⟨xl, fun x hx => (hpAll x hx).2.2⟩⟩
  | mapM K l f ih =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalCompShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i ll sx heq
    obtain ⟨hlf, hwOut, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hlf
    simp only [wfShp] at hwOut
    obtain ⟨vl, fl, xl⟩ := evalExprShp_sound l depth ctx P ρ hP.1 hcap.2.1 hρ hlf.1
    rw [heq] at vl
    simp only [mkShpOut, wireEval, compFitsW, compQFitAll, SitesOK]
    refine ⟨?_, ⟨fits_mono hcap.1 hP.1.2.2.2.1, fl, fun x hx => (ih depth (sx :: ctx) P (.cons x ρ)
      hP hcap.2.2 ⟨vl.2.2 x (List.mem_of_mem_take hx), hρ⟩ hlf.2).2.1⟩,
      fun x hx => (ih depth (sx :: ctx) P (.cons x ρ) hP hcap.2.2
        ⟨vl.2.2 x (List.mem_of_mem_take hx), hρ⟩ hlf.2).2.2.1,
      ⟨xl, fun x hx => (ih depth (sx :: ctx) P (.cons x ρ) hP hcap.2.2
        ⟨vl.2.2 x (List.mem_of_mem_take hx), hρ⟩ hlf.2).2.2.2⟩⟩
    intro ys hys
    obtain ⟨hlen, hmem⟩ := gsupp_mapML_mem A _ _ ys hys
    refine ⟨hwOut, by rw [hlen]; exact le_trans (List.length_take_le' _ _) vl.2.1, ?_⟩
    intro y hy
    obtain ⟨x, hx, hyx⟩ := hmem y hy
    exact (ih depth (sx :: ctx) P (.cons x ρ) hP hcap.2.2
      ⟨vl.2.2 x (List.mem_of_mem_take hx), hρ⟩ hlf.2).1 y hyx
  | consumeFirstM K l p mk ih =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalCompShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i ll sx heq
    obtain ⟨hlpm, hwOut, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hlpm
    simp only [wfShp, Bool.and_eq_true] at hwOut
    obtain ⟨vl, fl, xl⟩ := evalExprShp_sound l depth ctx P ρ hP.1 hcap.2.1 hρ hlpm.1.1
    rw [heq] at vl
    have hwm := (evalExprShp_wf_fits hlpm.2).1
    simp only [mkShpOut, wireEval, compFitsW, compQFitAll, SitesOK]
    refine ⟨?_,
      ⟨fits_mono hcap.1 hP.1.2.2.2.1, fl, fun x hx =>
        ⟨(ih depth (sx :: ctx) P (.cons x ρ) hP hcap.2.2.1
            ⟨vl.2.2 x (List.mem_of_mem_take hx), hρ⟩ hlpm.1.2).2.1,
         (evalExprShp_sound mk depth (sx :: ctx) P (.cons x ρ) hP.1 hcap.2.2.2
            ⟨vl.2.2 x (List.mem_of_mem_take hx), hρ⟩ hlpm.2).2.1⟩⟩,
      fun x hx => (ih depth (sx :: ctx) P (.cons x ρ) hP hcap.2.2.1
        ⟨vl.2.2 x (List.mem_of_mem_take hx), hρ⟩ hlpm.1.2).2.2.1,
      ⟨xl, fun x hx =>
        ⟨(ih depth (sx :: ctx) P (.cons x ρ) hP hcap.2.2.1
            ⟨vl.2.2 x (List.mem_of_mem_take hx), hρ⟩ hlpm.1.2).2.2.2,
         (evalExprShp_sound mk depth (sx :: ctx) P (.cons x ρ) hP.1 hcap.2.2.2
            ⟨vl.2.2 x (List.mem_of_mem_take hx), hρ⟩ hlpm.2).2.2⟩⟩⟩
    intro r hr
    obtain ⟨hlen, hmem⟩ := gsupp_consumeFirstML_mem A _ _ _ r hr
    refine ⟨trivial, hwOut.2, by rw [hlen]; exact le_trans (List.length_take_le' _ _) vl.2.1, ?_⟩
    intro y hy
    rcases hmem y hy with ⟨x, hx, hyEq | hyEq⟩
    · subst hyEq
      exact vshpOK_mono hP.1.2.2.1 _ _ hwOut.2 (leShp_join_left _ vl.1 hwm)
        (vl.2.2 y (List.mem_of_mem_take hx))
    · subst hyEq
      have ⟨vmk, _, _⟩ := evalExprShp_sound mk depth (sx :: ctx) P (.cons x ρ) hP.1 hcap.2.2.2
        ⟨vl.2.2 x (List.mem_of_mem_take hx), hρ⟩ hlpm.2
      exact vshpOK_mono hP.1.2.2.1 _ _ hwOut.2 (leShp_join_right _ vl.1 hwm) vmk
  | foldM K l z f ih =>
    intro depth ctx P ρ hP hcap hρ hok
    simp only [evalCompShp] at hok ⊢
    split at hok <;> try simp at hok
    rename_i ll sx heq
    cases depth
    · simp only [Bool.not_false, ↓reduceIte] at hok ⊢
      obtain ⟨hcond, _, _⟩ := mkShpOut_props hok
      simp only [Bool.and_eq_true, and_assoc] at hcond
      rcases hcond with ⟨hlok, hzok, _, _, hfok, hctxFree, hsxFree, hzFree, hll0, hll1,
        hinvFree, hwInv, hfInv, hleZ, hleStep⟩
      obtain ⟨vl, fl, xl⟩ := evalExprShp_sound l false ctx P ρ hP.1 hcap.2.1 hρ hlok
      obtain ⟨vz, fz, xz⟩ := evalExprShp_sound z false ctx P ρ hP.1 hcap.2.2.1 hρ hzok
      rw [heq] at vl
      obtain ⟨hv1, fOut, qOut, sOut⟩ := evalCompShp_foldM_loop A K l z f false ctx P ρ hP hcap.1
        hcap.2.2.2 vl fl xl fz xz hfok (fun P' ρ' => ih true _ P' ρ')
        (fun k => envShpOK_r01Free P k 0 ρ hctxFree hρ)
        (fun k y hy => vshpOK_r01Free P k 0 _ y hsxFree hy)
        (vshpOK_r01Free P 0 0 _ _ hzFree vz) hwInv hfInv hleZ hleStep
      exact ⟨fun v hv => vshpOK_substR0 ⟨eq_of_beq hll0, eq_of_beq hll1⟩ P _ v hinvFree (hv1 v hv),
        fOut, qOut, sOut⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      obtain ⟨hcond, _, _⟩ := mkShpOut_props hok
      simp only [Bool.and_eq_true, and_assoc] at hcond
      rcases hcond with ⟨hlok, hzok, _, _, hfok, hctxFree, hsxFree, hzFree, hllFree,
        hwInv, hfInv, hleZ, hleStep⟩
      obtain ⟨vl, fl, xl⟩ := evalExprShp_sound l true ctx P ρ hP.1 hcap.2.1 hρ hlok
      obtain ⟨vz, fz, xz⟩ := evalExprShp_sound z true ctx P ρ hP.1 hcap.2.2.1 hρ hzok
      rw [heq] at vl
      obtain ⟨hv1, fOut, qOut, sOut⟩ := evalCompShp_foldM_loop A K l z f true ctx P ρ hP hcap.1
        hcap.2.2.2 vl fl xl fz xz hfok (fun P' ρ' => ih true _ P' ρ')
        (fun k => envShpOK_r1Free P k ρ hctxFree hρ)
        (fun k y hy => vshpOK_r1Free P k _ y hsxFree hy)
        (vshpOK_r1Free P 0 _ _ hzFree vz) hwInv hfInv hleZ hleStep
      exact ⟨fun v hv => (vshpOK_substR1 (eq_of_beq hllFree) P _ v _).mpr (hv1 v hv), fOut, qOut, sOut⟩

/-! ### Preservation of `compCapsOK` and `evalCompShp` across `canonPrfHmacC` -/

@[expose] def prfHmacTagInRangeB (W : CanonWidths) : pqPrfHmacIface.Tag → Bool
  | .inl (.inl .x25519) | .inl (.inl .x25519Base) | .inl (.inl .isCanonical)
  | .inl (.inl .pow8) | .inl (.inl .sigPkGen) | .inl (.inl .kemKeyGen)
  | .inl (.inl .kemEncaps) | .inl (.inl .kemDecaps) => true
  | .inl (.inl (.sigSign m)) => decide (m.val ≤ W.sig.val)
  | .inl (.inl (.sigVerify m)) => decide (m.val ≤ W.sig.val)
  | .inl (.inl (.hkdfDerive96 m)) => decide (m.val ≤ W.hkdf.val)
  | .inl (.inr .rootCreateChain) | .inl (.inr .chainKdfSeed) | .inl (.inr .chainKdfNext) => true
  | .inl (.inr (.spqrInitSend p c)) => decide (W.spqrP.val ≤ p.val ∧ W.spqrC.val ≤ c.val)
  | .inl (.inr (.spqrInitRecv p c)) => decide (W.spqrP.val ≤ p.val ∧ c.val ≤ W.spqrRecvC.val)
  | .inl (.inr (.deriveMsgKeys s)) => decide (s.val ≤ W.dmk.val)
  | .inl (.inr (.aeadEnc a m c)) =>
      decide (a.val ≤ W.encA.val ∧ m.val ≤ W.encM.val ∧ W.encC.val ≤ c.val)
  | .inl (.inr (.aeadDec a c m)) =>
      decide (a.val ≤ W.decA.val ∧ c.val ≤ W.decC.val ∧ W.decM.val ≤ m.val)
  | .inr m => decide (m.val ≤ W.hmac.val)

theorem prfHmacTagInRange_of_B {W : CanonWidths} {g : pqPrfHmacIface.Tag}
    (h : prfHmacTagInRangeB W g = true) : PrfHmacTagInRange W g := by
  rcases g with (t | t) | m
  · cases t <;> simp_all [prfHmacTagInRangeB, PrfHmacTagInRange, AuthPTagInRange]
  · cases t <;> simp_all [prfHmacTagInRangeB, PrfHmacTagInRange, AuthPTagInRange]
  · simp_all [prfHmacTagInRangeB, PrfHmacTagInRange]

@[expose] def queriesInTightB :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqPrfHmacIface Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => prfHmacTagInRangeB tightWidths g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      queriesInTightB c && queriesInTightB k
  | _, _, .iter _ _ body | _, _, .findM _ _ body | _, _, .anyM _ _ body
  | _, _, .mapM _ _ body | _, _, .consumeFirstM _ _ body _ | _, _, .foldM _ _ _ body =>
      queriesInTightB body

theorem queriesIn_of_queriesInTightB {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t)
    (h : queriesInTightB c = true) : QueriesIn (PrfHmacTagInRange tightWidths) c := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query g _ => exact prfHmacTagInRange_of_B h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [queriesInTightB, Bool.and_eq_true] at h
    exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    exact ih h

private theorem exprCapsOK_castPB {K_max : Nat} {Γ : List (Ty pqAtomicSig)} {a b : ℕ+}
    (h : a = b) (e : Expr pqAtomicOps Γ (PBT a)) :
    exprCapsOK K_max (castPB h e) ↔ exprCapsOK K_max e := by
  cases h; rfl

private theorem exprCapsOK_widenPBE {K_max : Nat} (k M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PBT k)) :
    exprCapsOK K_max (widenPBE k M e) ↔ exprCapsOK K_max e := by
  unfold widenPBE
  split_ifs with h hlt <;> simp [exprCapsOK_castPB, exprCapsOK]

private theorem exprCapsOK_widenSigDom {K_max : Nat} (m M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) :
    exprCapsOK K_max (widenSigDom m M e) ↔ exprCapsOK K_max e := by
  unfold widenSigDom
  split_ifs with h
  · cases h; rfl
  · simp [exprCapsOK, exprCapsOK_widenPBE]

private theorem exprCapsOK_widenSpqrRecvDom {K_max : Nat} (c M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) :
    exprCapsOK K_max (widenSpqrRecvDom c M e) ↔ exprCapsOK K_max e := by
  unfold widenSpqrRecvDom
  split_ifs with h
  · cases h; rfl
  · simp [exprCapsOK, exprCapsOK_widenPBE]

private theorem exprCapsOK_widenDmkDom {K_max : Nat} (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) :
    exprCapsOK K_max (widenDmkDom s M e) ↔ exprCapsOK K_max e := by
  unfold widenDmkDom
  split_ifs with h
  · cases h; rfl
  · simp [exprCapsOK, exprCapsOK_widenPBE]

private theorem exprCapsOK_widenAeadDom {K_max : Nat} (a b A B : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod _root_.SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b)))) :
    exprCapsOK K_max (widenAeadDom a b A B e) ↔ exprCapsOK K_max e := by
  unfold widenAeadDom
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp [exprCapsOK, exprCapsOK_widenPBE]

private theorem compCapsOK_canonPrfHmacQuery (W : CanonWidths) {K_max N0 : Nat}
    {Γ : List (Ty pqAtomicSig)} (g : pqPrfHmacIface.Tag)
    (e : Expr pqAtomicOps Γ (pqPrfHmacIface.dom g))
    (he : exprCapsOK K_max e) :
    compCapsOK K_max N0 (canonPrfHmacQuery W g e) := by
  rcases g with (t | t) | m
  · cases t <;>
      simp [canonPrfHmacQuery, canonAuthPTagQuery, compCapsOK,
        exprCapsOK_widenSigDom, exprCapsOK_widenPBE, he]
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext =>
      exact he
    | deriveMsgKeys s =>
      exact (exprCapsOK_widenDmkDom s W.dmk e).mpr he
    | spqrInitSend p c =>
      dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; exact he
      · simp [compCapsOK, exprCapsOK, exprCapsOK_widenPBE, he]
    | spqrInitRecv p c =>
      dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
      split_ifs with hp
      · subst hp; exact (exprCapsOK_widenSpqrRecvDom c W.spqrRecvC e).mpr he
      · simp [compCapsOK, exprCapsOK, exprCapsOK_widenPBE, exprCapsOK_widenSpqrRecvDom, he]
    | aeadEnc a m c =>
      dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
      split_ifs with hc
      · subst hc; exact (exprCapsOK_widenAeadDom a m W.encA W.encM e).mpr he
      · simp [compCapsOK, exprCapsOK, exprCapsOK_widenPBE, exprCapsOK_widenAeadDom, he]
    | aeadDec a c m =>
      dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
      split_ifs with hm
      · subst hm; exact (exprCapsOK_widenAeadDom a c W.decA W.decC e).mpr he
      · simp [compCapsOK, exprCapsOK, exprCapsOK_widenPBE, exprCapsOK_widenAeadDom, he]
  · exact (exprCapsOK_widenPBE m W.hmac e).mpr he

theorem compCapsOK_canonPrfHmacC (W : CanonWidths) {K_max N0 : Nat}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t)
    (hc : compCapsOK K_max N0 c) :
    compCapsOK K_max N0 (canonPrfHmacC W c) := by
  induction c with
  | ret _ | sample _ _ => exact hc
  | query g e => exact compCapsOK_canonPrfHmacQuery W g e hc
  | bind _ _ ih1 ih2 => exact ⟨ih1 hc.1, ih2 hc.2⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨hc.1, ih1 hc.2.1, ih2 hc.2.2⟩
  | iter _ _ _ ih => exact ⟨hc.1, hc.2.1, ih hc.2.2⟩
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    exact ⟨hc.1, hc.2.1, ih hc.2.2⟩
  | consumeFirstM _ _ _ _ ih =>
    exact ⟨hc.1, hc.2.1, ih hc.2.2.1, hc.2.2.2⟩
  | foldM _ _ _ _ ih =>
    exact ⟨hc.1, hc.2.1, hc.2.2.1, ih hc.2.2.2⟩

private theorem evalExprShp_castPB {depth : Bool} {B_byte L_list N_nat : Lin10}
    {Γ : List (Ty pqAtomicSig)} {a b : ℕ+} (h : a = b) (ctx : List VShp)
    (e : Expr pqAtomicOps Γ (PBT a)) :
    evalExprShp depth B_byte L_list N_nat ctx (castPB h e) =
      evalExprShp depth B_byte L_list N_nat ctx e := by
  cases h; rfl

private theorem evalExprShp_widenPBE {depth : Bool} {B_byte L_list N_nat : Lin10}
    {k M : ℕ+} (hk : k.val ≤ M.val) {Γ : List (Ty pqAtomicSig)} (ctx : List VShp)
    (e : Expr pqAtomicOps Γ (PBT k))
    (hok : (evalExprShp depth B_byte L_list N_nat ctx e).1 = true) :
    evalExprShp depth B_byte L_list N_nat ctx (widenPBE k M e) =
      evalExprShp depth B_byte L_list N_nat ctx e := by
  have hopB : ∀ d, pqAuthMFOpB (.pbytesWiden k d) = true := fun _ => rfl
  unfold widenPBE
  split_ifs with h hlt
  · exact evalExprShp_castPB h ctx e
  · rw [evalExprShp_castPB]
    obtain ⟨hw, hf⟩ := evalExprShp_wf_fits hok
    rcases hr : evalExprShp depth B_byte L_list N_nat ctx e with ⟨ok0, s0⟩
    have hok0 : ok0 = true := by rw [hr] at hok; exact hok
    subst hok0; rw [hr] at hw hf
    rcases s0 with l | _ | _ | _ | _ | _ | _ | _ <;> try exact Bool.noConfusion hw
    simp only [shpFitsB] at hf
    simp [evalExprShp, hr, evalOpShp, hopB, shpFitsB, evalOpShpRaw, wfShp, mkShpOut, hf]
  · exfalso
    have hne : k.val ≠ M.val := fun he => h (Subtype.ext he)
    omega

private theorem evalExprShp_widenSigDom {depth : Bool} {B_byte L_list N_nat : Lin10}
    {m M : ℕ+} (hm : m.val ≤ M.val) {Γ : List (Ty pqAtomicSig)} (ctx : List VShp)
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64))))
    (hok : (evalExprShp depth B_byte L_list N_nat ctx e).1 = true) :
    evalExprShp depth B_byte L_list N_nat ctx (widenSigDom m M e) =
      evalExprShp depth B_byte L_list N_nat ctx e := by
  unfold widenSigDom
  split_ifs with h
  · cases h; rfl
  · obtain ⟨hw, hf⟩ := evalExprShp_wf_fits hok
    rcases hr : evalExprShp depth B_byte L_list N_nat ctx e with ⟨ok0, s0⟩
    have hok0 : ok0 = true := by rw [hr] at hok; exact hok
    subst hok0; rw [hr] at hw hf
    rcases s0 with _ | _ | _ | _ | ⟨s1, s23⟩ | _ | _ | _ <;> try exact Bool.noConfusion hw
    simp only [wfShp, shpFitsB, Bool.and_eq_true] at hw hf
    rcases s1 with l1 | _ | _ | _ | _ | _ | _ | _ <;> try exact Bool.noConfusion hw.1
    rcases s23 with _ | _ | _ | _ | ⟨s2, s3⟩ | _ | _ | _ <;> try exact Bool.noConfusion hw.2
    simp only [wfShp, shpFitsB, Bool.and_eq_true] at hw hf
    rcases s2 with l2 | _ | _ | _ | _ | _ | _ | _ <;> try exact Bool.noConfusion hw.2.1
    rcases s3 with l3 | _ | _ | _ | _ | _ | _ | _ <;> try exact Bool.noConfusion hw.2.2
    simp only [shpFitsB] at hf
    let eMid : Expr pqAtomicOps (.prod (PBT 32) (.prod (PBT m) (PBT 64)) :: Γ) (PBT m) :=
      .fst (.snd (.var .zero))
    have hwMid :
        (evalExprShp depth B_byte L_list N_nat
          (.prod (.bytes l1) (.prod (.bytes l2) (.bytes l3)) :: ctx) eMid).1 = true := by
      simp [eMid, evalExprShp, varGet, mkShpOut, wfShp, shpFitsB, hf.1, hf.2.1, hf.2.2]
    have hEqMid := evalExprShp_widenPBE hm
      (.prod (.bytes l1) (.prod (.bytes l2) (.bytes l3)) :: ctx) eMid hwMid
    simp [eMid, evalExprShp, hr, hEqMid, varGet, mkShpOut, wfShp, shpFitsB, hf.1, hf.2.1, hf.2.2]

private theorem evalExprShp_widenSpqrRecvDom {depth : Bool} {B_byte L_list N_nat : Lin10}
    {c M : ℕ+} (hc : c.val ≤ M.val) {Γ : List (Ty pqAtomicSig)} (ctx : List VShp)
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c)))
    (hok : (evalExprShp depth B_byte L_list N_nat ctx e).1 = true) :
    evalExprShp depth B_byte L_list N_nat ctx (widenSpqrRecvDom c M e) =
      evalExprShp depth B_byte L_list N_nat ctx e := by
  unfold widenSpqrRecvDom
  split_ifs with h
  · cases h; rfl
  · obtain ⟨hw, hf⟩ := evalExprShp_wf_fits hok
    rcases hr : evalExprShp depth B_byte L_list N_nat ctx e with ⟨ok0, s0⟩
    have hok0 : ok0 = true := by rw [hr] at hok; exact hok
    subst hok0; rw [hr] at hw hf
    rcases s0 with _ | _ | _ | _ | ⟨s1, s2⟩ | _ | _ | _ <;> try exact Bool.noConfusion hw
    simp only [wfShp, shpFitsB, Bool.and_eq_true] at hw hf
    rcases s1 with l1 | _ | _ | _ | _ | _ | _ | _ <;> try exact Bool.noConfusion hw.1
    rcases s2 with l2 | _ | _ | _ | _ | _ | _ | _ <;> try exact Bool.noConfusion hw.2
    simp only [shpFitsB] at hf
    let eSnd : Expr pqAtomicOps (.prod (PBT 32) (PBT c) :: Γ) (PBT c) := .snd (.var .zero)
    have hwSnd :
        (evalExprShp depth B_byte L_list N_nat (.prod (.bytes l1) (.bytes l2) :: ctx)
          eSnd).1 = true := by
      simp [eSnd, evalExprShp, varGet, mkShpOut, wfShp, shpFitsB, hf.1, hf.2]
    have hEqSnd := evalExprShp_widenPBE hc (.prod (.bytes l1) (.bytes l2) :: ctx) eSnd hwSnd
    simp [eSnd, evalExprShp, hr, hEqSnd, varGet, mkShpOut, wfShp, shpFitsB, hf.1, hf.2]

private theorem evalExprShp_widenDmkDom {depth : Bool} {B_byte L_list N_nat : Lin10}
    {s M : ℕ+} (hs : s.val ≤ M.val) {Γ : List (Ty pqAtomicSig)} (ctx : List VShp)
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s))))
    (hok : (evalExprShp depth B_byte L_list N_nat ctx e).1 = true) :
    evalExprShp depth B_byte L_list N_nat ctx (widenDmkDom s M e) =
      evalExprShp depth B_byte L_list N_nat ctx e := by
  unfold widenDmkDom
  split_ifs with h
  · cases h; rfl
  · obtain ⟨hw, hf⟩ := evalExprShp_wf_fits hok
    rcases hr : evalExprShp depth B_byte L_list N_nat ctx e with ⟨ok0, s0⟩
    have hok0 : ok0 = true := by rw [hr] at hok; exact hok
    subst hok0; rw [hr] at hw hf
    rcases s0 with _ | _ | _ | _ | ⟨s1, s2⟩ | _ | _ | _ <;> try exact Bool.noConfusion hw
    simp only [wfShp, shpFitsB, Bool.and_eq_true] at hw hf
    rcases s1 with l1 | _ | _ | _ | _ | _ | _ | _ <;> try exact Bool.noConfusion hw.1
    rcases s2 with _ | _ | _ | s2' | _ | _ | _ | _ <;> try exact Bool.noConfusion hw.2
    simp only [wfShp, shpFitsB] at hw hf
    rcases s2' with l2 | _ | _ | _ | _ | _ | _ | _ <;> try exact Bool.noConfusion hw.2
    simp only [shpFitsB] at hf
    let eVar : Expr pqAtomicOps (PBT s :: .prod (PBT 32) (.opt (PBT s)) :: Γ) (PBT s) := .var .zero
    have hwVar :
        (evalExprShp depth B_byte L_list N_nat
          (.bytes l2 :: .prod (.bytes l1) (.opt (.bytes l2)) :: ctx) eVar).1 = true := by
      simp [eVar, evalExprShp, varGet, mkShpOut, wfShp, shpFitsB, hf.2]
    have hEqVar := evalExprShp_widenPBE hs
      (.bytes l2 :: .prod (VShp.bytes l1) (.opt (.bytes l2)) :: ctx) eVar hwVar
    simp [eVar, evalExprShp, hr, hEqVar, varGet, mkShpOut, wfShp, shpFitsB, botShp, joinShp,
      zipLinShp, Lin10.leB_zero_left, Lin10.join_zero_left, hf.1, hf.2]

private theorem evalExprShp_widenAeadDom {depth : Bool} {B_byte L_list N_nat : Lin10}
    {a b A B : ℕ+} (ha : a.val ≤ A.val) (hb : b.val ≤ B.val)
    {Γ : List (Ty pqAtomicSig)} (ctx : List VShp)
    (e : Expr pqAtomicOps Γ (.prod _root_.SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b))))
    (hok : (evalExprShp depth B_byte L_list N_nat ctx e).1 = true) :
    evalExprShp depth B_byte L_list N_nat ctx (widenAeadDom a b A B e) =
      evalExprShp depth B_byte L_list N_nat ctx e := by
  unfold widenAeadDom
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · obtain ⟨hw, hf⟩ := evalExprShp_wf_fits hok
    rcases hr : evalExprShp depth B_byte L_list N_nat ctx e with ⟨ok0, s0⟩
    have hok0 : ok0 = true := by rw [hr] at hok; exact hok
    subst hok0; rw [hr] at hw hf
    rcases s0 with _ | _ | _ | _ | ⟨smk, sab⟩ | _ | _ | _ <;> try exact Bool.noConfusion hw
    simp only [wfShp, shpFitsB, Bool.and_eq_true] at hw hf
    rcases sab with _ | _ | _ | _ | ⟨sa0, sb0⟩ | _ | _ | _ <;> try exact Bool.noConfusion hw.2
    simp only [wfShp, shpFitsB, Bool.and_eq_true] at hw hf
    rcases sa0 with la | _ | _ | _ | _ | _ | _ | _ <;> try exact Bool.noConfusion hw.2.1
    rcases sb0 with lb | _ | _ | _ | _ | _ | _ | _ <;> try exact Bool.noConfusion hw.2.2
    simp only [shpFitsB] at hf
    let ctx' := .prod smk (.prod (.bytes la) (.bytes lb)) :: ctx
    let Γ' := Ty.prod _root_.SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b)) :: Γ
    let eA : Expr pqAtomicOps Γ' (PBT a) := .fst (.snd (.var .zero))
    let eB : Expr pqAtomicOps Γ' (PBT b) := .snd (.snd (.var .zero))
    have hwA : (evalExprShp depth B_byte L_list N_nat ctx' eA).1 = true := by
      simp [eA, ctx', evalExprShp, varGet, mkShpOut, wfShp, shpFitsB, hw.1, hf.1, hf.2.1, hf.2.2]
    have hwB : (evalExprShp depth B_byte L_list N_nat ctx' eB).1 = true := by
      simp [eB, ctx', evalExprShp, varGet, mkShpOut, wfShp, shpFitsB, hw.1, hf.1, hf.2.1, hf.2.2]
    have hEqA := evalExprShp_widenPBE ha ctx' eA hwA
    have hEqB := evalExprShp_widenPBE hb ctx' eB hwB
    simp [eA, eB, evalExprShp, hr, ctx', hEqA, hEqB, varGet, mkShpOut, wfShp, shpFitsB,
      hw.1, hf.1, hf.2.1, hf.2.2]

private theorem checkQueryArgShp_canonTag (W : CanonWidths) (B_mk B_dom B_ad B_arg : Lin10)
    (g : pqPrfHmacIface.Tag) (sa : VShp) :
    checkQueryArgShp B_mk B_dom B_ad B_arg
      (match g with | .inl t => .inl (canonAuthPTag W t) | .inr _ => .inr W.hmac) sa =
    checkQueryArgShp B_mk B_dom B_ad B_arg g sa := by
  rcases g with (t | t) | m
  · cases t with
    | sigSign _ | sigVerify _ =>
      rcases sa with _ | _ | _ | _ | ⟨s1, s2⟩ | _ | _ | _ <;> try rfl
      cases s1 <;> try rfl
      rcases s2 with _ | _ | _ | _ | ⟨s2a, s2b⟩ | _ | _ | _ <;> try rfl
      cases s2a <;> try rfl
      cases s2b <;> rfl
    | hkdfDerive96 _ => cases sa <;> rfl
    | _ => rfl
  · cases t with
    | spqrInitSend _ _ | spqrInitRecv _ _ =>
      rcases sa with _ | _ | _ | _ | ⟨s1, s2⟩ | _ | _ | _ <;> try rfl
      cases s1 <;> try rfl
      cases s2 <;> rfl
    | deriveMsgKeys _ =>
      rcases sa with _ | _ | _ | _ | ⟨s1, s2⟩ | _ | _ | _ <;> try rfl
      cases s1 <;> try rfl
      rcases s2 with _ | _ | _ | s2' | _ | _ | _ | _ <;> try rfl
      cases s2' <;> rfl
    | aeadEnc _ _ _ | aeadDec _ _ _ =>
      rcases sa with _ | _ | _ | _ | ⟨smk, sab⟩ | _ | _ | _ <;> try rfl
      rcases smk with _ | _ | _ | _ | ⟨m1, m23⟩ | _ | _ | _ <;> try rfl
      cases m1 <;> try rfl
      rcases m23 with _ | _ | _ | _ | ⟨m2, m3⟩ | _ | _ | _ <;> try rfl
      cases m2 <;> try rfl
      cases m3 <;> try rfl
      rcases sab with _ | _ | _ | _ | ⟨sa1, sa2⟩ | _ | _ | _ <;> try rfl
      cases sa1 <;> try rfl
      cases sa2 <;> rfl
    | _ => rfl
  · cases sa <;> rfl

private theorem evalCompShp_canonPrfHmacQuery (W : CanonWidths)
    {depth : Bool} {mode : AnsMode} (hmode : mode = .worst ∨ mode = .short)
    {B_byte B_mk B_dom B_ad B_arg L_list N_nat : Lin10}
    {Γ : List (Ty pqAtomicSig)} (ctx : List VShp)
    (g : pqPrfHmacIface.Tag) (hg : PrfHmacTagInRange W g)
    (e : Expr pqAtomicOps Γ (pqPrfHmacIface.dom g))
    (hok : (evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx (.query g e)).1 = true) :
    evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx (canonPrfHmacQuery W g e) =
      evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx (.query g e) := by
  have ⟨hechk, _, hfRq⟩ := mkShpOut_props hok
  simp only [Bool.and_eq_true] at hechk
  rcases hechk with ⟨heOk, hchk⟩
  have hchkTag := checkQueryArgShp_canonTag W B_mk B_dom B_ad B_arg g
    (evalExprShp depth B_byte L_list N_nat ctx e).2
  rcases g with (t | t) | m
  · cases t with
    | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps => rfl
    | sigSign _ | sigVerify _ =>
      have hEqE := evalExprShp_widenSigDom hg ctx e heOk; dsimp only [canonAuthPTag] at hchkTag
      rcases hmode with rfl | rfl <;> (dsimp only [canonPrfHmacQuery, canonAuthPTagQuery, evalCompShp]; rw [hEqE, hchkTag]; rfl)
    | hkdfDerive96 _ =>
      have hEqE := evalExprShp_widenPBE hg ctx e heOk; dsimp only [canonAuthPTag] at hchkTag
      rcases hmode with rfl | rfl <;> (dsimp only [canonPrfHmacQuery, canonAuthPTagQuery, evalCompShp]; rw [hEqE, hchkTag]; rfl)
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext => rfl
    | deriveMsgKeys _ =>
      have hEqE := evalExprShp_widenDmkDom hg ctx e heOk; dsimp only [canonAuthPTag] at hchkTag
      rcases hmode with rfl | rfl <;> (dsimp only [canonPrfHmacQuery, canonAuthPTagQuery, evalCompShp]; rw [hEqE, hchkTag]; rfl)
    | spqrInitSend p c =>
      dsimp only [canonAuthPTag] at hchkTag; dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
      split_ifs with h; · obtain ⟨rfl, rfl⟩ := h; rfl
      have hsend : ∀ (m0 : AnsMode) (c0 : Nat),
          evalQueryAnsShp m0 (.inl (.inr (.spqrInitSend p c))) (evalExprShp depth B_byte L_list N_nat ctx e).2 =
            .opt (.prod (.bytes (Lin10.const c0)) (.prod (.opt (.bytes (Lin10.const c0))) (.bytes (Lin10.const c0)))) →
          evalQueryAnsShp m0 (.inl (.inr (.spqrInitSend W.spqrP W.spqrC))) (evalExprShp depth B_byte L_list N_nat ctx e).2 =
            .opt (.prod (.bytes (Lin10.const c0)) (.prod (.opt (.bytes (Lin10.const c0))) (.bytes (Lin10.const c0)))) →
          shpFitsB B_byte L_list N_nat
            (evalQueryAnsShp m0 (.inl (.inr (.spqrInitSend p c))) (evalExprShp depth B_byte L_list N_nat ctx e).2) = true →
          evalCompShp depth m0 B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx
            (.bind (.query (I := pqPrfHmacIface) (.inl (.inr (.spqrInitSend W.spqrP W.spqrC))) e)
              (.caseOpt (.var .zero) (.ret .none)
                (.ret (.some (.pair (widenPBE W.spqrP p (.fst (.var .zero)))
                  (.pair (.fst (.snd (.var .zero))) (widenPBE W.spqrC c (.snd (.snd (.var .zero)))))))))) =
          evalCompShp depth m0 B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx
            (.query (I := pqPrfHmacIface) (.inl (.inr (.spqrInitSend p c))) e) := by
        intro m0 c0 hrq1 hrq2 hfit
        rw [hrq1] at hfit; simp only [shpFitsB, Bool.and_eq_true] at hfit; have hbFit := hfit.1
        let ctxS := .prod (.bytes (Lin10.const c0)) (.prod (.opt (.bytes (Lin10.const c0))) (.bytes (Lin10.const c0))) ::
          .opt (.prod (.bytes (Lin10.const c0)) (.prod (.opt (.bytes (Lin10.const c0))) (.bytes (Lin10.const c0)))) :: ctx
        let tyS := Ty.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC))
        let eP : Expr pqAtomicOps (tyS :: .opt tyS :: Γ) (PBT W.spqrP) := .fst (.var .zero)
        let eC : Expr pqAtomicOps (tyS :: .opt tyS :: Γ) (PBT W.spqrC) := .snd (.snd (.var .zero))
        have hEqP := evalExprShp_widenPBE (depth := depth) (B_byte := B_byte) (L_list := L_list) (N_nat := N_nat) hg.1 ctxS eP (by simp [eP, ctxS, evalExprShp, varGet, mkShpOut, wfShp, shpFitsB, hbFit])
        have hEqC := evalExprShp_widenPBE (depth := depth) (B_byte := B_byte) (L_list := L_list) (N_nat := N_nat) hg.2 ctxS eC (by simp [eC, ctxS, evalExprShp, varGet, mkShpOut, wfShp, shpFitsB, hbFit])
        dsimp only [evalCompShp]; rw [hchkTag, hrq1, hrq2]
        simp [eP, eC, evalExprShp, ctxS, hEqP, hEqC, varGet, mkShpOut, wfShp, shpFitsB,
          botShp, joinShp, zipLinShp, Lin10.leB_zero_left, Lin10.join_zero_left, heOk, hchk, hbFit]
      rcases hmode with rfl | rfl
      · exact hsend .worst 932067 rfl rfl hfRq
      · exact hsend .short 29300 rfl rfl hfRq
    | spqrInitRecv p c =>
      have hEqE := evalExprShp_widenSpqrRecvDom hg.2 ctx e heOk
      dsimp only [canonAuthPTag] at hchkTag; dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
      split_ifs with hp
      · subst hp; rcases hmode with rfl | rfl <;> (dsimp only [evalCompShp]; rw [hEqE, hchkTag]; rfl)
      · have hrecv : ∀ (m0 : AnsMode) (c0 : ℕ),
            evalQueryAnsShp m0 (.inl (.inr (.spqrInitRecv p c))) (evalExprShp depth B_byte L_list N_nat ctx e).2 =
              .opt (.prod (.bytes (Lin10.const c0)) (.opt (.bytes (Lin10.const c0)))) →
            evalQueryAnsShp m0 (.inl (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))) (evalExprShp depth B_byte L_list N_nat ctx e).2 =
              .opt (.prod (.bytes (Lin10.const c0)) (.opt (.bytes (Lin10.const c0)))) →
            shpFitsB B_byte L_list N_nat
              (evalQueryAnsShp m0 (.inl (.inr (.spqrInitRecv p c))) (evalExprShp depth B_byte L_list N_nat ctx e).2) = true →
            evalCompShp depth m0 B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx
              (.bind (.query (I := pqPrfHmacIface) (.inl (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))) (widenSpqrRecvDom c W.spqrRecvC e))
                (.caseOpt (.var .zero) (.ret .none)
                  (.ret (.some (.pair (widenPBE W.spqrP p (.fst (.var .zero))) (.snd (.var .zero))))))) =
            evalCompShp depth m0 B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx
              (.query (I := pqPrfHmacIface) (.inl (.inr (.spqrInitRecv p c))) e) := by
          intro m0 c0 hrq1 hrq2 hfit
          rw [hrq1] at hfit; simp only [shpFitsB, Bool.and_eq_true] at hfit; have hbFit := hfit.1
          let ctxS := .prod (.bytes (Lin10.const c0)) (.opt (.bytes (Lin10.const c0))) ::
            .opt (.prod (.bytes (Lin10.const c0)) (.opt (.bytes (Lin10.const c0)))) :: ctx
          let tyS := Ty.prod (PBT W.spqrP) (.opt (PBT 32))
          let eP : Expr pqAtomicOps (tyS :: .opt tyS :: Γ) (PBT W.spqrP) := .fst (.var .zero)
          have hEqP := evalExprShp_widenPBE (depth := depth) (B_byte := B_byte) (L_list := L_list) (N_nat := N_nat) hg.1 ctxS eP (by simp [eP, ctxS, evalExprShp, varGet, mkShpOut, wfShp, shpFitsB, hbFit])
          dsimp only [evalCompShp]; rw [hEqE, hchkTag, hrq1, hrq2]
          simp [eP, evalExprShp, ctxS, hEqP, varGet, mkShpOut, wfShp, shpFitsB,
            botShp, joinShp, zipLinShp, Lin10.leB_zero_left, Lin10.join_zero_left, heOk, hchk, hbFit]
        rcases hmode with rfl | rfl
        · exact hrecv .worst 932067 rfl rfl hfRq
        · exact hrecv .short 932067 rfl rfl hfRq
    | aeadEnc a m c =>
      have hEqE := evalExprShp_widenAeadDom hg.1 hg.2.1 ctx e heOk
      dsimp only [canonAuthPTag] at hchkTag; dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
      split_ifs with hc
      · subst hc; rcases hmode with rfl | rfl <;> (dsimp only [evalCompShp]; rw [hEqE, hchkTag]; rfl)
      · have henc : ∀ (m0 : AnsMode) (c0 : ℕ),
            evalQueryAnsShp m0 (.inl (.inr (.aeadEnc a m c))) (evalExprShp depth B_byte L_list N_nat ctx e).2 =
              .bytes (Lin10.const c0) →
            evalQueryAnsShp m0 (.inl (.inr (.aeadEnc W.encA W.encM W.encC))) (evalExprShp depth B_byte L_list N_nat ctx e).2 =
              .bytes (Lin10.const c0) →
            shpFitsB B_byte L_list N_nat
              (evalQueryAnsShp m0 (.inl (.inr (.aeadEnc a m c))) (evalExprShp depth B_byte L_list N_nat ctx e).2) = true →
            evalCompShp depth m0 B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx
              (.bind (.query (I := pqPrfHmacIface) (.inl (.inr (.aeadEnc W.encA W.encM W.encC))) (widenAeadDom a m W.encA W.encM e))
                (.ret (widenPBE W.encC c (.var .zero)))) =
            evalCompShp depth m0 B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx
              (.query (I := pqPrfHmacIface) (.inl (.inr (.aeadEnc a m c))) e) := by
          intro m0 c0 hrq1 hrq2 hfit
          rw [hrq1] at hfit; simp only [shpFitsB] at hfit
          let ctxS := .bytes (Lin10.const c0) :: ctx
          let eC : Expr pqAtomicOps (PBT W.encC :: Γ) (PBT W.encC) := .var .zero
          have hEqC := evalExprShp_widenPBE (depth := depth) (B_byte := B_byte) (L_list := L_list) (N_nat := N_nat) hg.2.2 ctxS eC (by simp [eC, ctxS, evalExprShp, varGet, mkShpOut, wfShp, shpFitsB, hfit])
          dsimp only [evalCompShp]; rw [hEqE, hchkTag, hrq1, hrq2]
          simp [eC, evalExprShp, ctxS, hEqC, varGet, mkShpOut, wfShp, shpFitsB, heOk, hchk, hfit]
        rcases hmode with rfl | rfl
        · exact henc .worst 932067 rfl rfl hfRq
        · exact henc .short 932067 rfl rfl hfRq
    | aeadDec a c m =>
      have hEqE := evalExprShp_widenAeadDom hg.1 hg.2.1 ctx e heOk
      dsimp only [canonAuthPTag] at hchkTag; dsimp only [canonPrfHmacQuery, canonAuthPTagQuery]
      split_ifs with hm
      · subst hm; rcases hmode with rfl | rfl <;> (dsimp only [evalCompShp]; rw [hEqE, hchkTag]; rfl)
      · have hdec : ∀ (m0 : AnsMode) (c0 : ℕ),
            evalQueryAnsShp m0 (.inl (.inr (.aeadDec a c m))) (evalExprShp depth B_byte L_list N_nat ctx e).2 =
              .opt (.bytes (Lin10.const c0)) →
            evalQueryAnsShp m0 (.inl (.inr (.aeadDec W.decA W.decC W.decM))) (evalExprShp depth B_byte L_list N_nat ctx e).2 =
              .opt (.bytes (Lin10.const c0)) →
            shpFitsB B_byte L_list N_nat
              (evalQueryAnsShp m0 (.inl (.inr (.aeadDec a c m))) (evalExprShp depth B_byte L_list N_nat ctx e).2) = true →
            evalCompShp depth m0 B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx
              (.bind (.query (I := pqPrfHmacIface) (.inl (.inr (.aeadDec W.decA W.decC W.decM))) (widenAeadDom a c W.decA W.decC e))
                (.caseOpt (.var .zero) (.ret .none) (.ret (.some (widenPBE W.decM m (.var .zero)))))) =
            evalCompShp depth m0 B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx
              (.query (I := pqPrfHmacIface) (.inl (.inr (.aeadDec a c m))) e) := by
          intro m0 c0 hrq1 hrq2 hfit
          rw [hrq1] at hfit; simp only [shpFitsB] at hfit
          let ctxS := .bytes (Lin10.const c0) :: .opt (.bytes (Lin10.const c0)) :: ctx
          let eM : Expr pqAtomicOps (PBT W.decM :: .opt (PBT W.decM) :: Γ) (PBT W.decM) := .var .zero
          have hEqM := evalExprShp_widenPBE (depth := depth) (B_byte := B_byte) (L_list := L_list) (N_nat := N_nat) hg.2.2 ctxS eM (by simp [eM, ctxS, evalExprShp, varGet, mkShpOut, wfShp, shpFitsB, hfit])
          dsimp only [evalCompShp]; rw [hEqE, hchkTag, hrq1, hrq2]
          simp [eM, evalExprShp, ctxS, hEqM, varGet, mkShpOut, wfShp, shpFitsB,
            botShp, joinShp, zipLinShp, Lin10.leB_zero_left, Lin10.join_zero_left, heOk, hchk, hfit]
        rcases hmode with rfl | rfl
        · exact hdec .worst 932067 rfl rfl hfRq
        · exact hdec .short 932067 rfl rfl hfRq
  · let e' : Expr pqAtomicOps Γ (PBT m) := e
    have hEqE := evalExprShp_widenPBE hg ctx e' heOk
    have hcondEq : ((evalExprShp depth B_byte L_list N_nat ctx (widenPBE m W.hmac e')).1 &&
          checkQueryArgShp B_mk B_dom B_ad B_arg (.inr W.hmac) (evalExprShp depth B_byte L_list N_nat ctx (widenPBE m W.hmac e')).2) =
        ((evalExprShp depth B_byte L_list N_nat ctx e').1 &&
          checkQueryArgShp B_mk B_dom B_ad B_arg (.inr m) (evalExprShp depth B_byte L_list N_nat ctx e').2) := by
      rw [hEqE]; exact congrArg ((evalExprShp depth B_byte L_list N_nat ctx e').1 && ·) hchkTag
    rcases hmode with rfl | rfl <;>
      exact congrArg (fun b => mkShpOut (_root_.SignalPqxdh.Costed.PB 32) B_byte L_list N_nat b (.bytes (Lin10.const 14563))) hcondEq

private theorem evalCompShp_mapQueryComp_canon (W : CanonWidths)
    {mode : AnsMode} (hmode : mode = .worst ∨ mode = .short)
    {B_byte B_mk B_dom B_ad B_arg L_list N_nat : Lin10} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrfHmacIface Γ t) (depth : Bool) (ctx : List VShp),
      QueriesIn (PrfHmacTagInRange W) c →
      (evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx c).1 = true →
      evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx
        (mapQueryComp (fun {_} g e => canonPrfHmacQuery W g e) c) =
      evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx c := by
  intro Γ₀ t₀ c
  induction c with
  | ret _ | sample _ _ => intros; rfl
  | query g e =>
    intro depth ctx hg hok
    exact evalCompShp_canonPrfHmacQuery W hmode ctx g hg e hok
  | bind c k ihc ihk =>
    intro depth ctx hq hok
    simp only [mapQueryComp, evalCompShp] at hok ⊢
    obtain ⟨hck, _, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hck
    rw [ihc depth ctx hq.1 hck.1, ihk depth _ hq.2 hck.2]
  | ite b c d ihc ihd =>
    intro depth ctx hq hok
    simp only [mapQueryComp, evalCompShp] at hok ⊢
    obtain ⟨hbcd, _, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hbcd
    rw [ihc depth ctx hq.1 hbcd.1.2, ihd depth ctx hq.2 hbcd.2]
  | caseOpt e n s ihn ihs =>
    intro depth ctx hq hok
    simp only [mapQueryComp, evalCompShp] at hok ⊢
    split at hok <;> try exact Bool.noConfusion hok
    obtain ⟨hens, _, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hens
    rw [ihn depth ctx hq.1 hens.1.2, ihs depth _ hq.2 hens.2]
  | caseSum e l r ihl ihr =>
    intro depth ctx hq hok
    simp only [mapQueryComp, evalCompShp] at hok ⊢
    split at hok <;> try exact Bool.noConfusion hok
    obtain ⟨helr, _, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at helr
    rw [ihl depth _ hq.1 helr.1.2, ihr depth _ hq.2 helr.2]
  | iter n e body ih =>
    intro depth ctx hq hok
    simp only [mapQueryComp, evalCompShp] at hok ⊢
    cases depth <;> (
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      obtain ⟨hcond, _, _⟩ := mkShpOut_props hok
      simp only [Bool.and_eq_true, and_assoc] at hcond
      rcases hcond with ⟨_, hr1, hr2, hrb, _⟩
      have eq1 := ih true _ hq hr1; rw [eq1]
      have eq2 := ih true _ hq hr2; rw [eq2]
      rw [ih true _ hq hrb])
  | findM K l p ih | anyM K l p ih | mapM K l p ih =>
    intro depth ctx hq hok
    simp only [mapQueryComp, evalCompShp] at hok ⊢
    split at hok <;> try exact Bool.noConfusion hok
    rename_i ll sx heq; try simp only [heq]
    obtain ⟨hlp, _, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hlp
    rw [ih depth _ hq hlp.2]
  | consumeFirstM K l p mk ih =>
    intro depth ctx hq hok
    simp only [mapQueryComp, evalCompShp] at hok ⊢
    split at hok <;> try exact Bool.noConfusion hok
    rename_i ll sx heq; try simp only [heq]
    obtain ⟨hlpm, _, _⟩ := mkShpOut_props hok
    simp only [Bool.and_eq_true] at hlpm
    rw [ih depth _ hq hlpm.1.2]
  | foldM K l z f ih =>
    intro depth ctx hq hok
    simp only [mapQueryComp, evalCompShp] at hok ⊢
    split at hok <;> try exact Bool.noConfusion hok
    rename_i ll sx heq; try simp only [heq]
    cases depth <;> (
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      obtain ⟨hcond, _, _⟩ := mkShpOut_props hok
      simp only [Bool.and_eq_true, and_assoc] at hcond
      rcases hcond with ⟨_, _, hr1, hr2, hrf, _⟩
      have eq1 := ih true _ hq hr1; rw [eq1]
      have eq2 := ih true _ hq hr2; rw [eq2]
      rw [ih true _ hq hrf])

theorem evalCompShp_canonPrfHmacC (W : CanonWidths)
    {mode : AnsMode} (hmode : mode = .worst ∨ mode = .short)
    {B_byte B_mk B_dom B_ad B_arg L_list N_nat : Lin10}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t) (depth : Bool) (ctx : List VShp)
    (hq : QueriesIn (PrfHmacTagInRange W) c)
    (hok : (evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx c).1 = true) :
    evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx (canonPrfHmacC W c) =
      evalCompShp depth mode B_byte B_mk B_dom B_ad B_arg L_list N_nat ctx c :=
  evalCompShp_mapQueryComp_canon W hmode c depth ctx hq hok

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound
