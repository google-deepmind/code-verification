/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.Stdlib.Transducer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrInitEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom
import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# Shared KeyInd Equivalence, Query-Bound, and Coupling Combinators

Shared helper library factored out of `ShcrEquiv`, `SigQueryBounds`, `SigEquiv`,
`GdhQueryBounds`, and `GdhEquiv`:

1. Pure `Nat` / `List` / `Array` / `FProg` / `FgPoS` helpers (`isRoStep_le`, `list_*_stripProv*`,
   `foldl_max_*`, `codeFit_of_bounds`, `FgPosLen32`, `parseRoSecrets_len32`).
2. Finite-averaging, `EvalDistEq` coupling, and `support` elimination combinators
   (`evalDist_unifFin_bind_le_max`, `evalDistEq_bind_of_proj`, `mem_support_of_simulateQ*`).
3. Joint 3-counter `QB` query bounds over `unifSpec + SigDdhW`, `ddhPot` / `ddhQuad` potentials,
   and generic `transducer1` loop query-bound combinators (`transducer1_loop_qb_*`).
4. Shared deterministic simulation lemmas over `primBaseImpl` and parametric `unifSpec + SigDdhW`
   implementations (`simM_*`, `sim_primBase_*`).
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.KeyIndEquivLib

open scoped ENNReal
open OracleComp OracleSpec
open _root_.SignalPqxdh
  (Setup Bytes DRKey PrincipalEntry SpkBundleEntry OpkEntry PreKeyBundleInput
   SessionId KeyIndQuery KeyIndInitiatorEntry KeyIndRespEntry keyIndSpec KeyIndAdversary
   QueryBudget BoundedAdv isGameQuery isKeyIndRoQuery isKeyIndSendQuery isKeyIndRecvQuery
   isKeyIndOnlineQuery PrimQuery SigQuery DdhQuery primSpec Primitives PrimBaseSpec primImpl
   primBaseImpl CryptoWellFormedPrimitivesδ gdhQueryBudget sampleScalar32 encodeEC encodeKEM)
open _root_.SignalPqxdh.Security.FgGapDh
  (FgPoS FgPatchEntry parseRoSecrets primQ findMPrim anyMPrim findHonestPrincipalPrim
   isGameSpkPrim isGameOpkPrim isAdvRegisteredPows resolveSigPkPrim isHonestUncorruptedPeerPrim
   koskSenderOkPrim koskBundleOkPrim checkBundleProvenancePrim keyIndPartnerPrim)
open MainSecurity (Fits)
open Computational.Proofs.WordRAMVM.Stdlib.Transducer (transducer1Impl)
open Computational.Proofs.WordRAMVM.FunVM.Syntax
  (FStmt FProg FEnv FCost OracleHandler sampleBytes)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto
  (pow8EqSpec sampleDRKey96VM primQueryOp)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.BudgetDom
  (isQueryBoundP_queryBind_iff isQueryBoundP_min simulateQ_queryBind'
   sampleBytes32_length_of_mem_support)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib
  (SigDdhW primSigDdhOp sigSignOp ddhOp guardDdhSpec isValidDhTriple_eq_false_of_gt32_xy)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk sampleBoolVM)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers
  (sampleKemKeyGenSpec checkBundleSigsSpec findHonestPrinSpec anyPow8Spec
   isGameSpkSpec isGameOpkSpec isAdvRegSpec koskBundleOkSpec simulateQ_primQ)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers
  (PartnerFields sessionPartnerSpec findPartnerSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrInitEval (stripProv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (isRoQuery)

public section

/-! ## §1. Pure `Nat`, `List`, `Array`, `FProg`, and `FgPoS` Helpers -/

theorem isRoStepSum {S : Setup} (gq : KeyIndQuery S) (mOn mOff : Nat) :
    (if isRoQuery gq then mOn else mOn + 1) + (if isRoQuery gq then mOff + 1 else mOff) =
      mOn + mOff + 1 := by
  cases isRoQuery gq with
  | false => exact Nat.add_right_comm mOn 1 mOff
  | true => exact (Nat.add_assoc mOn mOff 1).symm

theorem isRoStep_le {S : Setup} (gq : KeyIndQuery S) {mOn mOff rem B : Nat}
    (hSum : mOn + mOff + rem ≤ B) (hPos : 0 < rem) :
    (if isRoQuery gq then mOn else mOn + 1) + (if isRoQuery gq then mOff + 1 else mOff) +
      (rem - 1) ≤ B := by
  rw [isRoStepSum, Nat.add_assoc, Nat.add_comm 1 (rem - 1), Nat.sub_add_cancel hPos]
  exact hSum

theorem list_isSome_find?_eq_any {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.find? p).isSome = xs.any p
  | [] => rfl
  | x :: tl => by
      simp only [List.find?_cons, List.any_cons]
      cases p x
      · exact list_isSome_find?_eq_any p tl
      · rfl

theorem list_map_key_congr {α β : Type} (key : α → β) (xs : List α) (f : α → α)
    (hf : ∀ x, key (f x) = key x) : (xs.map f).map key = xs.map key := by
  rw [List.map_map]
  exact List.map_congr_left fun x _ => hf x

theorem list_find?_map_stripProv {S : Setup} (sid : SessionId S) :
    ∀ xs : List (KeyIndInitiatorEntry S),
      (xs.map stripProv).find? (fun e => e.sid == sid) =
        (xs.find? fun e => e.sid == sid).map stripProv
  | [] => rfl
  | s :: tl => by
      simp only [List.map_cons, List.find?_cons]
      have hSid : (stripProv s).sid = s.sid := rfl
      rw [hSid]
      cases s.sid == sid
      · exact list_find?_map_stripProv sid tl
      · rfl

theorem list_map_stripProv_tested {S : Setup} (sid : SessionId S)
    (xs : List (KeyIndInitiatorEntry S)) :
    ((xs.map stripProv).map fun s => if s.sid == sid then { s with tested := true } else s) =
      (xs.map fun s => if s.sid == sid then { s with tested := true } else s).map stripProv := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left; intro s _
  dsimp only [Function.comp_apply]
  have hSid : (stripProv s).sid = s.sid := rfl
  rw [hSid]; cases s.sid == sid <;> rfl

theorem list_map_stripProv_revealed {S : Setup} (sid : SessionId S)
    (xs : List (KeyIndInitiatorEntry S)) :
    ((xs.map stripProv).map fun s => if s.sid == sid then { s with revealed := true } else s) =
      (xs.map fun s => if s.sid == sid then { s with revealed := true } else s).map stripProv := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left; intro s _
  dsimp only [Function.comp_apply]
  have hSid : (stripProv s).sid = s.sid := rfl
  rw [hSid]; cases s.sid == sid <;> rfl

theorem array_foldl_append3 {α β : Type} (f : β → α → β) (init : β) (a b c : Array α) :
    (a ++ b ++ c).foldl f init = c.foldl f (b.foldl f (a.foldl f init)) := by
  simp only [← Array.foldl_toList, Array.toList_append, List.foldl_append]

theorem foldl_max_list_le {α : Type} (f : α → Nat) (M : Nat) :
    ∀ (xs : List α) (acc : Nat), acc ≤ M → (∀ x ∈ xs, f x ≤ M) →
      xs.foldl (fun a x => max a (f x)) acc ≤ M
  | [], _, hA, _ => hA
  | x :: xs, acc, hA, hAll =>
      foldl_max_list_le f M xs (max acc (f x))
        (Nat.max_le.mpr ⟨hA, hAll x (List.mem_cons_self ..)⟩)
        (fun y hy => hAll y (List.mem_cons_of_mem _ hy))

theorem array_foldl_max_le {α : Type} (arr : Array α) (f : α → Nat) (M : Nat)
    (hAll : ∀ i (hi : i < arr.size), f arr[i] ≤ M) :
    arr.foldl (fun a x => max a (f x)) 0 ≤ M := by
  rw [← Array.foldl_toList]
  refine foldl_max_list_le f M arr.toList 0 (Nat.zero_le M) ?_
  intro x hx
  rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
  exact hAll i hi

theorem foldl_max_init_le {α : Type} (f : α → Nat) (M : Nat) :
    ∀ (xs : List α) (acc : Nat), acc ≤ M → xs.foldl (fun a x => max a (f x)) 0 ≤ M →
      xs.foldl (fun a x => max a (f x)) acc ≤ M
  | [], _, hA, _ => hA
  | x :: xs, acc, hA, h0 =>
      foldl_max_list_le f M (x :: xs) acc hA (fun y hy => by
        have hGe : ∀ (ys : List α) (c : Nat), c ≤ ys.foldl (fun a z => max a (f z)) c := by
          intro ys; induction ys with
          | nil => intro c; exact Nat.le_refl c
          | cons _ zs ih => intro c; exact Nat.le_trans (Nat.le_max_left c _) (ih _)
        have hMem : ∀ (ys : List α) (c : Nat),
            y ∈ ys → f y ≤ ys.foldl (fun a z => max a (f z)) c := by
          intro ys; induction ys with
          | nil => intro _ h; cases h
          | cons _ zs ih =>
              intro c h; cases h with
              | head => exact Nat.le_trans (Nat.le_max_right c (f y)) (hGe zs _)
              | tail _ ht => exact ih _ ht
        exact Nat.le_trans (hMem (x :: xs) 0 hy) h0)

theorem codeFit_of_bounds {w nL bS : Nat} (hw : 64 ≤ w) (hL : nL ≤ 29) (hS : bS ≤ 512) :
    Fits w (nL + 50 * bS + 1) := by
  have h16 : nL + 50 * bS + 1 < 2 ^ 16 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add hL (Nat.mul_le_mul_left 50 hS)) 1)
      (by decide : 29 + 50 * 512 + 1 < 2 ^ 16)
  exact Nat.lt_of_lt_of_le h16
    (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide : 16 ≤ 64) hw))

theorem sampleScalar32_len {bs : Bytes} (h : bs ∈ support sampleScalar32) : bs.length = 32 :=
  sampleBytes32_length_of_mem_support h

theorem parseRoSecrets_len32 {secrets d1 d2 d3 ss : Bytes} {d4? : Option Bytes}
    (hPse : parseRoSecrets secrets = some (d1, d2, d3, d4?, ss)) :
    d1.length ≤ 32 ∧ d2.length ≤ 32 ∧ d3.length ≤ 32 ∧
      ∀ d4, d4? = some d4 → d4.length ≤ 32 := by
  unfold parseRoSecrets at hPse
  split at hPse
  · exact nomatch hPse
  · split at hPse
    · simp only [Option.some.injEq, Prod.mk.injEq] at hPse
      rcases hPse with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨List.length_take_le _ _, List.length_take_le _ _, List.length_take_le _ _,
        fun _ h => nomatch h⟩
    · split at hPse
      · simp only [Option.some.injEq, Prod.mk.injEq] at hPse
        rcases hPse with ⟨rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨List.length_take_le _ _, List.length_take_le _ _, List.length_take_le _ _,
          fun _ h => by cases h; exact List.length_take_le _ _⟩
      · exact nomatch hPse

/-- Every `.secret z _` inside an `FgPoS` has `z.length ≤ 32`. -/
@[expose] def FgPosLen32 : FgPoS → Prop
  | .secret z _ => z.length ≤ 32
  | .pair .. => True

/-- Every `.secret z _` inside an `Option FgPoS` has `z.length ≤ 32`. -/
@[expose] def FgPosLen32Opt (o : Option FgPoS) : Prop :=
  ∀ p, o = some p → FgPosLen32 p

/-- Every `.secret z _` inside an `FgPatchEntry` has `z.length ≤ 32`. -/
@[expose] def FgEntryLen32 (e : FgPatchEntry) : Prop :=
  FgPosLen32 e.pos1 ∧ FgPosLen32 e.pos2 ∧ FgPosLen32 e.pos3 ∧ FgPosLen32Opt e.pos4?

/-- Every `.secret z _` in every entry of `fgL` has `z.length ≤ 32`. -/
@[expose] def FgListLen32 (fgL : List FgPatchEntry) : Prop :=
  ∀ e ∈ fgL, FgEntryLen32 e

theorem isValidDhTriple_guarded_eq {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (X Y Z : Bytes) (hZ : Z.length ≤ 32) :
    (if X.length ≤ 32 ∧ Y.length ≤ 32 ∧ Z.length ≤ 32 then P.isValidDhTriple X Y Z else false) =
      P.isValidDhTriple X Y Z := by
  split
  · rfl
  · rename_i hNot
    exact (isValidDhTriple_eq_false_of_gt32_xy hP fun ⟨hX, hY⟩ => hNot ⟨hX, hY, hZ⟩).symm

/-! ## §2. Finite Averaging, `EvalDistEq` Coupling, and `support` Combinators -/

theorem evalDist_unifFin_bind_le_max {N : Nat} [NeZero N] (g : Nat → ProbComp Bool)
    (kMax : Fin N) (hMax : ∀ k : Fin N, 𝒟[g k.val] {true} ≤ 𝒟[g kMax.val] {true}) :
    𝒟[($ᵗ Fin N) >>= fun k => g k.val] {true} ≤ 𝒟[g kMax.val] {true} := by
  rw [evalDist_bind_of_discrete,
    MeasureTheory.Measure.bind_apply (MeasurableSet.singleton true)
      Measurable.of_discrete.aemeasurable]
  calc ∫⁻ k : Fin N, 𝒟[g k.val] {true} ∂𝒟[($ᵗ Fin N : ProbComp (Fin N))]
      ≤ ∫⁻ _ : Fin N, 𝒟[g kMax.val] {true} ∂𝒟[($ᵗ Fin N : ProbComp (Fin N))] :=
        MeasureTheory.lintegral_mono fun k => hMax k
    _ = 𝒟[g kMax.val] {true} * 𝒟[($ᵗ Fin N : ProbComp (Fin N))] Set.univ :=
        MeasureTheory.lintegral_const _
    _ ≤ 𝒟[g kMax.val] {true} * 1 := by gcongr; exact MeasureTheory.prob_le_one
    _ = 𝒟[g kMax.val] {true} := mul_one _

theorem evalDistEq_of_eq {α : Type} {mx my : ProbComp α} (h : mx = my) :
    EvalDistEq mx my := h ▸ EvalDistEq.refl _

theorem bind_map_eq {α β γ : Type} (f : α → β) (mx : ProbComp α) (k : β → ProbComp γ) :
    (f <$> mx) >>= k = mx >>= fun a => k (f a) := by
  rw [map_eq_bind_pure_comp, bind_assoc]
  simp only [Function.comp_apply, pure_bind]

theorem evalDistEq_bind_of_proj {α β γ δ : Type}
    {mx : ProbComp α} {my : ProbComp β} (p : α → δ) (q : β → δ)
    {f : α → ProbComp γ} {g : β → ProbComp γ}
    (hProj : EvalDistEq (p <$> mx) (q <$> my))
    (hFg : ∀ a ∈ support mx, ∀ b ∈ support my, p a = q b → EvalDistEq (f a) (g b)) :
    EvalDistEq (mx >>= f) (my >>= g) := by
  classical
  have hSup : support (p <$> mx) = support (q <$> my) := OracleComp.support_eq_of_evalDistEq hProj
  have memMap : ∀ {ι₁ ι₂ : Type} (h : ι₁ → ι₂) (m : ProbComp ι₁) (y : ι₂),
      y ∈ support (h <$> m) ↔ ∃ x ∈ support m, h x = y := fun h m y => by
    rw [map_eq_bind_pure_comp]
    simp only [mem_support_bind_iff, Function.comp_apply, mem_support_pure_iff, eq_comm]
  have hNE : (support my).Nonempty := OracleComp.support_nonempty my
  let h : δ → ProbComp γ := fun d =>
    if hEx : ∃ b ∈ support my, q b = d then g hEx.choose else g hNE.choose
  have hF : ∀ a ∈ support mx, EvalDistEq (f a) (h (p a)) := fun a ha => by
    have hEx : ∃ b ∈ support my, q b = p a :=
      (memMap q my (p a)).mp (hSup ▸ (memMap p mx (p a)).mpr ⟨a, ha, rfl⟩)
    simp only [h, hEx, ↓reduceDIte]
    exact hFg a ha hEx.choose hEx.choose_spec.1 hEx.choose_spec.2.symm
  have hG : ∀ b ∈ support my, EvalDistEq (g b) (h (q b)) := fun b hb => by
    have hEx : ∃ b' ∈ support my, q b' = q b := ⟨b, hb, rfl⟩
    rcases (memMap p mx (q b)).mp (hSup.symm ▸ (memMap q my (q b)).mpr ⟨b, hb, rfl⟩) with ⟨a, ha, hap⟩
    simp only [h, hEx, ↓reduceDIte]
    exact (hFg a ha b hb hap).symm.trans
      (hFg a ha hEx.choose hEx.choose_spec.1 (hap.trans hEx.choose_spec.2.symm))
  have hL : EvalDistEq (mx >>= f) ((p <$> mx) >>= h) := by
    rw [map_eq_bind_pure_comp, bind_assoc]
    exact OracleComp.EvalDistEq.bind_congr_of_support mx fun a ha => by
      simpa only [Function.comp_apply, pure_bind] using hF a ha
  have hR : EvalDistEq (my >>= g) ((q <$> my) >>= h) := by
    rw [map_eq_bind_pure_comp, bind_assoc]
    exact OracleComp.EvalDistEq.bind_congr_of_support my fun b hb => by
      simpa only [Function.comp_apply, pure_bind] using hG b hb
  exact hL.trans ((hProj.bind_left h).trans hR.symm)

theorem evalDistEq_bind_support {α β : Type} {mx my : ProbComp α}
    {f g : α → ProbComp β} (hxy : EvalDistEq mx my)
    (hfg : ∀ a ∈ support my, EvalDistEq (f a) (g a)) :
    EvalDistEq (mx >>= f) (my >>= g) :=
  evalDistEq_bind_of_proj id id (by simpa using hxy) fun _ _ b hb hab => by
    rw [id_eq, id_eq] at hab; rw [hab]; exact hfg b hb

theorem evalDistEq_bind_of_support_l {α β : Type} {mx my : ProbComp α}
    (hEq : EvalDistEq mx my) {f g : α → ProbComp β}
    (hfg : ∀ a ∈ support mx, EvalDistEq (f a) (g a)) :
    EvalDistEq (mx >>= f) (my >>= g) :=
  (OracleComp.EvalDistEq.bind_congr_of_support mx hfg).trans (hEq.bind_left g)

theorem evalOk_support_exists {ι : Type} {W : OracleSpec ι} {α : Type}
    {oracleSem : OracleHandler W} {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv}
    {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (h : EvalOk oracleSem p fuel s env comp post) {a : α} (ha : a ∈ support comp) :
    ∃ e c, post a e c := by
  rcases h with ⟨m, hm1, hmPost, _⟩
  rw [← hm1, map_eq_bind_pure_comp, mem_support_bind_iff] at ha
  rcases ha with ⟨⟨a', e, c⟩, hmem, hEq⟩
  simp only [Function.comp_apply, mem_support_pure_iff] at hEq
  subst hEq
  exact ⟨e, c, hmPost _ hmem⟩

theorem mem_support_of_simulateQ {ι : Type} {spec : OracleSpec ι} {α : Type}
    (impl : QueryImpl spec ProbComp) :
    ∀ (mx : OracleComp spec α) {a : α}, a ∈ support (simulateQ impl mx) → a ∈ support mx
  | .pure x, _, h => by
      simp only [show PFunctor.FreeM.pure x = pure x from rfl, simulateQ_pure,
        mem_support_pure_iff] at h ⊢
      exact h
  | .queryBind q k, _, h => by
      rw [simulateQ_queryBind'] at h
      obtain ⟨r, _, hr⟩ := (mem_support_bind_iff _ _ _).mp h
      exact PFunctor.FreeM.mem_support_liftBind.mpr ⟨r, mem_support_of_simulateQ impl (k r) hr⟩

theorem mem_support_of_simulateQ_stateT {ι : Type} {spec : OracleSpec ι} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) :
    ∀ (mx : OracleComp spec α) (s : σ) (a : α) (s' : σ),
      (a, s') ∈ support ((simulateQ impl mx).run s) → a ∈ support mx := by
  intro mx
  induction mx using OracleComp.inductionOn with
  | pure a =>
      intro s a' s' h
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at h
      rw [h.1]; simp
  | query_bind q k ih =>
      intro s a' s' h
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h
      rcases h with ⟨⟨u, s1⟩, _, h2⟩
      exact (mem_support_bind_iff _ _ _).mpr ⟨u, by simp, ih u s1 a' s' h2⟩

theorem supp_pure_eq {ι : Type} {W : OracleSpec ι} {α : Type} {a x : α}
    (h : x ∈ support (pure a : OracleComp W α)) : x = a :=
  (mem_support_pure_iff _ _).mp h

theorem supp_pure_snd {ι : Type} {W : OracleSpec ι} {α β : Type} {a a' : α} {b b' : β}
    (h : (a', b') ∈ support (pure (a, b) : OracleComp W (α × β))) : b' = b :=
  congrArg Prod.snd (supp_pure_eq h)

theorem supp_bind_elim {ι : Type} {W : OracleSpec ι} {α β : Type}
    {mx : OracleComp W α} {k : α → OracleComp W β}
    {y : β} {Q : Prop} (h : y ∈ support (mx >>= k))
    (hk : ∀ a, y ∈ support (k a) → Q) : Q := by
  rw [mem_support_bind_iff] at h; rcases h with ⟨a, _, ha⟩; exact hk a ha

theorem mem_support_ite_bool {ι : Type} {W : OracleSpec ι} {α : Type}
    {c : Bool} {t e : OracleComp W α} {x : α}
    (h : x ∈ support (if c = true then t else e)) :
    (c = true ∧ x ∈ support t) ∨ (c = false ∧ x ∈ support e) := by
  cases c with
  | true => simp only [↓reduceIte] at h; exact Or.inl ⟨rfl, h⟩
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr ⟨rfl, h⟩

theorem mem_support_map_swap {ι : Type} {W : OracleSpec ι} {α β : Type}
    {mx : OracleComp W (α × β)} {p : β × α} (hp : p ∈ support (Prod.swap <$> mx)) :
    (p.2, p.1) ∈ support mx := by
  rw [map_eq_bind_pure_comp] at hp
  simp only [mem_support_bind_iff, Function.comp_apply, mem_support_pure_iff] at hp
  rcases hp with ⟨⟨v0, r0⟩, h0, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  exact h0

theorem simQ_query {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl spec m) (q : spec.Domain) :
    simulateQ impl (query q : OracleComp spec (spec.Range q)) = impl q := by simp

theorem stateT_run_liftM {σ α : Type} (mx : ProbComp α) (s : σ) :
    (liftM mx : StateT σ ProbComp α).run s = mx >>= fun a => pure (a, s) := rfl

theorem run_pure_mem_eq {ι : Type} {spec : OracleSpec ι} {σ α : Type}
    {impl : QueryImpl spec (StateT σ ProbComp)} {a x : α} {s s' : σ}
    (h : (x, s') ∈ support ((simulateQ impl (pure a)).run s)) : x = a := by
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at h
  exact h.1

theorem run_pure_mem_fst {ι : Type} {spec : OracleSpec ι} {σ α β : Type}
    {impl : QueryImpl spec (StateT σ ProbComp)} {a a' : α} {b b' : β} {s s' : σ}
    (h : ((a', b'), s') ∈ support ((simulateQ impl (pure (a, b))).run s)) : a' = a :=
  congrArg Prod.fst (run_pure_mem_eq h)

theorem run_bind_mem_elim {ι : Type} {spec : OracleSpec ι} {σ α β : Type}
    {impl : QueryImpl spec (StateT σ ProbComp)}
    {mx : OracleComp spec α} {k : α → OracleComp spec β}
    {s : σ} {y : β × σ} {Q : Prop}
    (h : y ∈ support ((simulateQ impl (mx >>= k)).run s))
    (hk : ∀ a s', (a, s') ∈ support ((simulateQ impl mx).run s) →
      y ∈ support ((simulateQ impl (k a)).run s') → Q) : Q := by
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h
  rcases h with ⟨⟨a, s'⟩, ha, hb⟩; exact hk a s' ha hb

theorem run_bind_val_elim {ι : Type} {spec : OracleSpec ι} {σ α β : Type}
    {impl : QueryImpl spec (StateT σ ProbComp)}
    {mx : OracleComp spec α} {v : α} {k : α → OracleComp spec β}
    {s : σ} {y : β × σ} {Q : Prop}
    (hv : simulateQ impl mx = pure v)
    (h : y ∈ support ((simulateQ impl (mx >>= k)).run s))
    (hk : y ∈ support ((simulateQ impl (k v)).run s) → Q) : Q := by
  rw [simulateQ_bind, hv, pure_bind] at h; exact hk h

theorem mem_support_run_ite_bool {ι : Type} {spec : OracleSpec ι} {σ α : Type}
    {impl : QueryImpl spec (StateT σ ProbComp)} {c : Bool} {t e : OracleComp spec α}
    {s : σ} {x : α × σ}
    (h : x ∈ support ((simulateQ impl (if c = true then t else e)).run s)) :
    (c = true ∧ x ∈ support ((simulateQ impl t).run s)) ∨
      (c = false ∧ x ∈ support ((simulateQ impl e).run s)) := by
  cases c with
  | true => simp only [↓reduceIte] at h; exact Or.inl ⟨rfl, h⟩
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr ⟨rfl, h⟩

/-! ## §3. Joint Query Bounds (`QB`) & Generic `transducer1` Loop Combinators -/

@[expose] def isPrimW : (unifSpec + SigDdhW).Domain → Bool | .inr (.inl _) => true | _ => false
@[expose] def isSigW : (unifSpec + SigDdhW).Domain → Bool | .inr (.inr (.inl _)) => true | _ => false
@[expose] def isDdhW : (unifSpec + SigDdhW).Domain → Bool | .inr (.inr (.inr _)) => true | _ => false

@[expose] def isSessQ {S : Setup} : KeyIndQuery S → Bool
  | .initiateOPK _ _ _ | .initiateNoOPK _ _ _ | .acceptOPK _ _ _ _ | .acceptNoOPK _ _ _ _ => true
  | _ => false

@[expose] def isSessQDom {S : Setup} : (unifSpec + keyIndSpec S).Domain → Bool
  | .inr gq => isSessQ gq
  | .inl _ => false

private theorem isQB_queryBind_true {ι : Type} {spec : OracleSpec ι} {α : Type} {p : ι → Prop}
    [DecidablePred p] {q : spec.Domain} {k : spec.Range q → OracleComp spec α} {n : Nat}
    (h : (OracleComp.queryBind q k).IsQueryBoundP p n) (hq : p q) :
    0 < n ∧ ∀ r, (k r).IsQueryBoundP p (n - 1) := by
  rw [isQueryBoundP_queryBind_iff] at h
  exact ⟨h.1.elim (fun hN => absurd hq hN) id, fun r => by simpa only [hq, ↓reduceIte] using h.2 r⟩

private theorem isQB_queryBind_false {ι : Type} {spec : OracleSpec ι} {α : Type} {p : ι → Prop}
    [DecidablePred p] {q : spec.Domain} {k : spec.Range q → OracleComp spec α} {n : Nat}
    (h : (OracleComp.queryBind q k).IsQueryBoundP p n) (hq : ¬ p q) :
    ∀ r, (k r).IsQueryBoundP p n := by
  rw [isQueryBoundP_queryBind_iff] at h
  exact fun r => by simpa only [hq, ↓reduceIte] using h.2 r

private theorem isQB_query_true {ι : Type} {spec : OracleSpec.{0, 0} ι} {p : ι → Prop} [DecidablePred p]
    {q : spec.Domain} (hq : p q) :
    (OracleComp.queryBind q pure : OracleComp spec (spec.Range q)).IsQueryBoundP p 1 := by
  rw [isQueryBoundP_queryBind_iff]
  exact ⟨Or.inr (by decide), fun _ => by simp only [hq, ↓reduceIte, Nat.sub_self, OracleComp.isQueryBoundP_pure]⟩

private theorem isQB_query_false {ι : Type} {spec : OracleSpec.{0, 0} ι} {p : ι → Prop} [DecidablePred p]
    {q : spec.Domain} (hq : ¬ p q) :
    (OracleComp.queryBind q pure : OracleComp spec (spec.Range q)).IsQueryBoundP p 0 := by
  rw [isQueryBoundP_queryBind_iff]
  exact ⟨Or.inl hq, fun _ => by simp only [hq, ↓reduceIte, OracleComp.isQueryBoundP_pure]⟩

theorem isQB_queryBind_game_inl {S : Setup} {rem : Nat}
    (u : unifSpec.Domain)
    (k : (unifSpec + keyIndSpec S).Range (.inl u) → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hQB : (OracleComp.queryBind (spec := unifSpec + keyIndSpec S) (.inl u) k).IsQueryBoundP
      (fun q => isGameQuery q = true) rem) :
    ∀ v, (k v).IsQueryBoundP (fun q => isGameQuery q = true) rem :=
  isQB_queryBind_false hQB (fun h => Bool.noConfusion h)

theorem isQB_queryBind_game_inr {S : Setup} {rem : Nat}
    (gq : (keyIndSpec S).Domain)
    (k : (unifSpec + keyIndSpec S).Range (.inr gq) → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hQB : (OracleComp.queryBind (spec := unifSpec + keyIndSpec S) (.inr gq) k).IsQueryBoundP
      (fun q => isGameQuery q = true) rem) :
    0 < rem ∧ ∀ resp, (k resp).IsQueryBoundP (fun q => isGameQuery q = true) (rem - 1) :=
  isQB_queryBind_true hQB rfl

private theorem keyInd_ro_bound {S : Setup} {b : QueryBudget} (A : BoundedAdv (KeyIndAdversary S) b) :
    A.1.run.IsQueryBoundP isKeyIndRoQuery (min b.q_ro b.q_total) :=
  isQueryBoundP_min A.2.1 (A.2.2.2.2.1.of_imp fun q hq => by
    cases q with | inl _ => exact False.elim hq | inr _ => rfl)

theorem keyInd_sess_bound {S : Setup} {b : QueryBudget} (A : BoundedAdv (KeyIndAdversary S) b) :
    A.1.run.IsQueryBoundP (fun q => isSessQDom q = true) (min (min b.q_on b.q_total) S.N_sess_tot) := by
  have hOn : A.1.run.IsQueryBoundP (fun q => isSessQDom q = true) b.q_on :=
    A.2.2.2.2.2.of_imp fun q hq => by
      cases q with
      | inl _ => exact Bool.noConfusion hq
      | inr gq => cases gq <;> simp [isSessQDom, isSessQ, isKeyIndOnlineQuery] at hq ⊢
  have hTot : A.1.run.IsQueryBoundP (fun q => isSessQDom q = true) b.q_total :=
    A.2.2.2.2.1.of_imp fun q hq => by
      cases q with | inl _ => exact Bool.noConfusion hq | inr _ => rfl
  have hSess : A.1.run.IsQueryBoundP (fun q => isSessQDom q = true) S.N_sess_tot :=
    (A.2.2.1.or A.2.2.2.1).of_imp fun q hq => by
      cases q with
      | inl _ => exact Bool.noConfusion hq
      | inr gq => cases gq <;> simp [isSessQDom, isSessQ, isKeyIndSendQuery, isKeyIndRecvQuery] at hq ⊢
  exact isQueryBoundP_min (isQueryBoundP_min hOn hTot) hSess

theorem isQB_sigDdh_right {α : Type} {mx : OracleComp (unifSpec + SigDdhW) α} {nS nD nP : Nat}
    (hS : mx.IsQueryBoundP (fun q => isSigW q = true) nS)
    (hD : mx.IsQueryBoundP (fun q => isDdhW q = true) nD)
    (hP : mx.IsQueryBoundP (fun q => isPrimW q = true) nP) :
    mx.IsQueryBoundP (fun q => q.isRight = true) (nS + nD + nP) :=
  ((hS.or hD).or hP).of_imp fun q hq => by
    cases q with
    | inl _ => exact Bool.noConfusion hq
    | inr w =>
        cases w with
        | inl _ => exact Or.inr rfl
        | inr sd => cases sd with | inl _ => exact Or.inl (Or.inl rfl) | inr _ => exact Or.inl (Or.inr rfl)

/-- Joint `(prim, sig, ddh)` query bound + support postcondition over `unifSpec + SigDdhW`. -/
@[expose] def QB {α : Type} (mx : OracleComp (unifSpec + SigDdhW) α) (nP nS nD : Nat)
    (P : α → Prop := fun _ => True) : Prop :=
  mx.IsQueryBoundP (fun x => isPrimW x = true) nP ∧
  mx.IsQueryBoundP (fun x => isSigW x = true) nS ∧
  mx.IsQueryBoundP (fun x => isDdhW x = true) nD ∧
  ∀ a ∈ support mx, P a

theorem QB.pureP {α : Type} {a : α} {P : α → Prop} (hPa : P a) :
    QB (Pure.pure a) 0 0 0 P :=
  ⟨by simp only [OracleComp.isQueryBoundP_pure], by simp only [OracleComp.isQueryBoundP_pure],
   by simp only [OracleComp.isQueryBoundP_pure],
   fun _ hm => by simp only [mem_support_pure_iff] at hm; exact hm ▸ hPa⟩

theorem QB.pure {α : Type} {a : α} : QB (Pure.pure a) 0 0 0 :=
  QB.pureP trivial

theorem QB.retP {α : Type} {a : α} {nP nS nD : Nat} {P : α → Prop} (hPa : P a) :
    QB (Pure.pure a) nP nS nD P :=
  ⟨by simp only [OracleComp.isQueryBoundP_pure], by simp only [OracleComp.isQueryBoundP_pure],
   by simp only [OracleComp.isQueryBoundP_pure],
   fun _ hm => by simp only [mem_support_pure_iff] at hm; exact hm ▸ hPa⟩

theorem QB.ret {α : Type} {a : α} {nP nS nD : Nat} : QB (Pure.pure a) nP nS nD :=
  QB.retP trivial

theorem QB.mono {α : Type} {mx : OracleComp (unifSpec + SigDdhW) α}
    {nP nS nD nP' nS' nD' : Nat} {P : α → Prop} (h : QB mx nP nS nD P)
    (hP : nP ≤ nP') (hS : nS ≤ nS') (hD : nD ≤ nD') :
    QB mx nP' nS' nD' P :=
  ⟨h.1.mono hP, h.2.1.mono hS, h.2.2.1.mono hD, h.2.2.2⟩

theorem QB.weaken {α : Type} {mx : OracleComp (unifSpec + SigDdhW) α}
    {nP nS nD : Nat} {P Q : α → Prop} (h : QB mx nP nS nD P) (hPQ : ∀ a, P a → Q a) :
    QB mx nP nS nD Q :=
  ⟨h.1, h.2.1, h.2.2.1, fun a ha => hPQ a (h.2.2.2 a ha)⟩

theorem QB.bind {α β : Type} {mx : OracleComp (unifSpec + SigDdhW) α}
    {my : α → OracleComp (unifSpec + SigDdhW) β}
    {nP1 nS1 nD1 nP2 nS2 nD2 : Nat} {P : α → Prop} {Q : β → Prop}
    (h1 : QB mx nP1 nS1 nD1 P) (h2 : ∀ a, P a → QB (my a) nP2 nS2 nD2 Q) :
    QB (mx >>= my) (nP1 + nP2) (nS1 + nS2) (nD1 + nD2) Q :=
  ⟨OracleComp.isQueryBoundP_bind h1.1 (fun a ha => (h2 a (h1.2.2.2 a ha)).1),
   OracleComp.isQueryBoundP_bind h1.2.1 (fun a ha => (h2 a (h1.2.2.2 a ha)).2.1),
   OracleComp.isQueryBoundP_bind h1.2.2.1 (fun a ha => (h2 a (h1.2.2.2 a ha)).2.2.1),
   fun b hb => by
     simp only [mem_support_bind_iff] at hb; rcases hb with ⟨a, ha, hb⟩
     exact (h2 a (h1.2.2.2 a ha)).2.2.2 b hb⟩

theorem QB.bind0 {α β : Type} {mx : OracleComp (unifSpec + SigDdhW) α}
    {my : α → OracleComp (unifSpec + SigDdhW) β}
    {nP nS nD : Nat} {P : α → Prop} {Q : β → Prop}
    (h1 : QB mx 0 0 0 P) (h2 : ∀ a, P a → QB (my a) nP nS nD Q) :
    QB (mx >>= my) nP nS nD Q :=
  (QB.bind h1 h2).mono (by rw [Nat.zero_add]) (by rw [Nat.zero_add]) (by rw [Nat.zero_add])

theorem QB.bindP {α β : Type} {mx : OracleComp (unifSpec + SigDdhW) α}
    {my : α → OracleComp (unifSpec + SigDdhW) β}
    {nP1 nP2 nS nD : Nat} {P : α → Prop} {Q : β → Prop}
    (h1 : QB mx nP1 0 0 P) (h2 : ∀ a, P a → QB (my a) nP2 nS nD Q) :
    QB (mx >>= my) (nP1 + nP2) nS nD Q :=
  (QB.bind h1 h2).mono (Nat.le_refl _) (by rw [Nat.zero_add]) (by rw [Nat.zero_add])

theorem QB.bindD {α β : Type} {mx : OracleComp (unifSpec + SigDdhW) α}
    {my : α → OracleComp (unifSpec + SigDdhW) β}
    {nP nS nD1 nD2 : Nat} {P : α → Prop} {Q : β → Prop}
    (h1 : QB mx 0 0 nD1 P) (h2 : ∀ a, P a → QB (my a) nP nS nD2 Q) :
    QB (mx >>= my) nP nS (nD1 + nD2) Q :=
  (QB.bind h1 h2).mono (by rw [Nat.zero_add]) (by rw [Nat.zero_add]) (Nat.le_refl _)

theorem QB.bindS {α β : Type} {mx : OracleComp (unifSpec + SigDdhW) α}
    {my : α → OracleComp (unifSpec + SigDdhW) β}
    {nP nS1 nS2 nD : Nat} {P : α → Prop} {Q : β → Prop}
    (h1 : QB mx 0 nS1 0 P) (h2 : ∀ a, P a → QB (my a) nP nS2 nD Q) :
    QB (mx >>= my) nP (nS1 + nS2) nD Q :=
  (QB.bind h1 h2).mono (by rw [Nat.zero_add]) (Nat.le_refl _) (by rw [Nat.zero_add])

theorem QB.map {α β : Type} (f : α → β) {mx : OracleComp (unifSpec + SigDdhW) α}
    {nP nS nD : Nat} {P : α → Prop} (h : QB mx nP nS nD P) :
    QB (f <$> mx) nP nS nD (fun b => ∃ a, P a ∧ f a = b) :=
  ⟨(OracleComp.isQueryBoundP_map_iff ..).mpr h.1,
   (OracleComp.isQueryBoundP_map_iff ..).mpr h.2.1,
   (OracleComp.isQueryBoundP_map_iff ..).mpr h.2.2.1,
   fun b hb => by
     rw [map_eq_bind_pure_comp, mem_support_bind_iff] at hb
     rcases hb with ⟨a, ha, hEq⟩
     simp only [Function.comp_apply, mem_support_pure_iff] at hEq
     exact ⟨a, h.2.2.2 a ha, hEq.symm⟩⟩

theorem qb_unif (n : Nat) :
    QB (OracleComp.queryBind (.inl n) pure : OracleComp (unifSpec + SigDdhW) (Fin (n + 1))) 0 0 0 :=
  ⟨isQB_query_false (fun h => by cases h), isQB_query_false (fun h => by cases h),
   isQB_query_false (fun h => by cases h), fun _ _ => trivial⟩

theorem qb_sampleBytes : ∀ n : Nat, QB (sampleBytes (W := SigDdhW) n) 0 0 0
  | 0 => QB.pure
  | n + 1 => QB.bind (qb_unif _) (fun _ _ => QB.bind (qb_sampleBytes n) (fun _ _ => QB.pure))

theorem qb_sampleDRKey96 : QB (sampleDRKey96VM (W := SigDdhW)) 0 0 0 :=
  QB.bind (qb_sampleBytes 32) (fun _ _ =>
    QB.bind (qb_sampleBytes 32) (fun _ _ =>
      QB.bind (qb_sampleBytes 32) (fun _ _ => QB.pure)))

theorem qb_sampleBool : QB (sampleBoolVM (W := SigDdhW)) 0 0 0 :=
  QB.bind (qb_unif _) (fun _ _ => QB.pure)

theorem qb_prim (q : PrimQuery) : QB (primSigDdhOp q) 1 0 0 :=
  ⟨isQB_query_true rfl, isQB_query_false (fun h => by cases h),
   isQB_query_false (fun h => by cases h), fun _ _ => trivial⟩

theorem qb_sig (q : SigQuery) : QB (sigSignOp q) 0 1 0 :=
  ⟨isQB_query_false (fun h => by cases h), isQB_query_true rfl,
   isQB_query_false (fun h => by cases h), fun _ _ => trivial⟩

private theorem qb_ddh (q : DdhQuery) : QB (ddhOp q) 0 0 1 :=
  ⟨isQB_query_false (fun h => by cases h), isQB_query_false (fun h => by cases h),
   isQB_query_true rfl, fun _ _ => trivial⟩

theorem qb_guardDdh (X Y Z : Bytes) : QB (guardDdhSpec ddhOp X Y Z) 0 0 1 := by
  dsimp only [guardDdhSpec]; split <;> [exact qb_ddh _; exact QB.ret]

theorem qb_pow8Eq (a b : Bytes) : QB (pow8EqSpec primSigDdhOp a b) 2 0 0 :=
  QB.bind (qb_prim _) (fun _ _ => QB.bind (qb_prim _) (fun _ _ => QB.pure))

theorem qb_sampleKemKeyGen : QB (sampleKemKeyGenSpec primSigDdhOp) 1 0 0 := by
  dsimp only [sampleKemKeyGenSpec]
  exact QB.bind0 (qb_sampleBytes 64) (fun _ _ => qb_prim _)

theorem qb_checkBundleSigs (a b c d e : Bytes) :
    QB (checkBundleSigsSpec primSigDdhOp a b c d e) 2 0 0 :=
  QB.bind (qb_prim _) (fun _ _ => QB.bind (qb_prim _) (fun _ _ => QB.pure))

theorem qb_findHonestPrin (ikB : Bytes) :
    ∀ ps : List (Nat × PrincipalEntry),
      QB (findHonestPrinSpec primSigDdhOp ps ikB) (2 * ps.length) 0 0
  | [] => QB.ret
  | _ :: rest =>
      (QB.bind (qb_pow8Eq _ _) (fun b _ => by
        cases b with | false => exact qb_findHonestPrin ikB rest | true => exact QB.ret)).mono
        (by rw [List.length_cons, Nat.mul_succ, Nat.add_comm]) (Nat.le_refl _) (Nat.le_refl _)

theorem qb_anyPow8 {α : Type} (keyOf : α → Bytes) (pk : Bytes) :
    ∀ xs : List α, QB (anyPow8Spec primSigDdhOp keyOf xs pk) (2 * xs.length) 0 0
  | [] => QB.ret
  | _ :: rest =>
      (QB.bind (qb_pow8Eq _ _) (fun b _ => by
        cases b with | false => exact qb_anyPow8 keyOf pk rest | true => exact QB.ret)).mono
        (by rw [List.length_cons, Nat.mul_succ, Nat.add_comm]) (Nat.le_refl _) (Nat.le_refl _)

theorem qb_isAdvReg (advKeys : List (Bytes × Bytes)) (pk : Bytes) :
    QB (isAdvRegSpec primSigDdhOp advKeys pk) 1 0 0 :=
  QB.bind (qb_prim _) (fun _ _ => QB.pure)

theorem qb_koskBundleOk (ps : List (Nat × PrincipalEntry))
    (spks : List ((Nat × Nat) × SpkBundleEntry))
    (opks : List ((Nat × Nat × Nat) × OpkEntry))
    (advKeys : List (Bytes × Bytes)) (bundle : PreKeyBundleInput) :
    QB (koskBundleOkSpec primSigDdhOp ps spks opks advKeys bundle)
      (2 * ps.length + 2 * spks.length + 2 * opks.length + 3) 0 0 := by
  dsimp only [koskBundleOkSpec, isGameSpkSpec, isGameOpkSpec]
  have hOpk : QB (match bundle.opkB? with
      | none => pure true
      | some (_, opkPk) => do
          let opkG ← anyPow8Spec primSigDdhOp (fun e => e.2.opkPk) opks opkPk
          if opkG then pure true else isAdvRegSpec primSigDdhOp advKeys opkPk)
      (2 * opks.length + 1) 0 0 := by
    cases bundle.opkB? with
    | none => exact QB.ret
    | some p =>
        refine QB.bindP (nP2 := 1) (qb_anyPow8 _ p.2 opks) fun b _ => ?_
        cases b <;> [exact qb_isAdvReg advKeys p.2; exact QB.ret]
  have hSpk : QB (do
      let spkG ← anyPow8Spec primSigDdhOp (fun e => e.2.spkPk) spks bundle.spkB
      let spkOk ← if spkG then pure true else isAdvRegSpec primSigDdhOp advKeys bundle.spkB
      if !spkOk then pure false
      else match bundle.opkB? with
        | none => pure true
        | some (_, opkPk) => do
            let opkG ← anyPow8Spec primSigDdhOp (fun e => e.2.opkPk) opks opkPk
            if opkG then pure true else isAdvRegSpec primSigDdhOp advKeys opkPk)
      (2 * spks.length + (1 + (2 * opks.length + 1))) 0 0 := by
    refine QB.bindP (nP2 := 1 + (2 * opks.length + 1)) (qb_anyPow8 _ bundle.spkB spks) fun spkG _ => ?_
    cases spkG with
    | true =>
        simp only [↓reduceIte, pure_bind, Bool.not_true, Bool.false_eq_true]
        exact hOpk.mono (Nat.le_add_left _ 1) (Nat.le_refl _) (Nat.le_refl _)
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine QB.bindP (nP2 := 2 * opks.length + 1) (qb_isAdvReg advKeys bundle.spkB) fun spkOk _ => ?_
        cases spkOk <;> [exact QB.ret; exact hOpk]
  refine (QB.bindP (nP2 := 1 + (2 * spks.length + (1 + (2 * opks.length + 1))))
      (qb_findHonestPrin bundle.ikB ps) fun p? _ => ?_).mono ?_ (Nat.le_refl _) (Nat.le_refl _)
  · cases p?.isSome with
    | true =>
        simp only [↓reduceIte, pure_bind, Bool.not_true, Bool.false_eq_true]
        exact hSpk.mono (Nat.le_add_left _ 1) (Nat.le_refl _) (Nat.le_refl _)
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine QB.bindP (nP2 := 2 * spks.length + (1 + (2 * opks.length + 1)))
          (qb_isAdvReg advKeys bundle.ikB) fun idOk _ => ?_
        cases idOk <;> [exact QB.ret; exact hSpk]
  · exact Nat.le_of_eq (by rw [show (3 : Nat) = 1 + (1 + 1) from rfl]; simp only [Nat.add_assoc]; ac_rfl)

theorem qb_sessionPartner (a b : PartnerFields) :
    QB (sessionPartnerSpec primSigDdhOp a b) 8 0 0 := by
  dsimp only [sessionPartnerSpec]
  repeat (split; · exact QB.ret)
  refine QB.bindP (nP2 := 6) (qb_pow8Eq _ _) fun b1 _ => ?_
  cases b1 with
  | false => exact QB.ret
  | true =>
      refine QB.bindP (nP2 := 4) (qb_pow8Eq _ _) fun b2 _ => ?_
      cases b2 with
      | false => exact QB.ret
      | true =>
          refine QB.bindP (nP2 := 2) (qb_pow8Eq _ _) fun b3 _ => ?_
          cases b3 with
          | false => exact QB.ret
          | true =>
              cases a.opkB? <;> cases b.opkB? <;> first | exact QB.ret | exact qb_pow8Eq _ _

theorem qb_findPartner {α : Type} (pfOf : α → PartnerFields) (tgt : PartnerFields) :
    ∀ xs : List α, QB (findPartnerSpec primSigDdhOp pfOf xs tgt) (8 * xs.length) 0 0
  | [] => QB.ret
  | _ :: rest =>
      (QB.bindP (qb_sessionPartner _ _) fun b _ => by
        cases b with | false => exact qb_findPartner pfOf tgt rest | true => exact QB.ret).mono
        (by rw [List.length_cons, Nat.mul_succ, Nat.add_comm]) (Nat.le_refl _) (Nat.le_refl _)

/-! ### §3.1. DDH Potentials & Generic `transducer1` Loop Combinators -/

private theorem two_mul_pred_add_four (k : Nat) :
    2 * k * (k - 1) + 4 * k = 2 * (k + 1) * k := by
  cases k with
  | zero => rfl
  | succ m =>
      simp only [Nat.add_sub_cancel]
      have h4 : 4 * (m + 1) = 2 * (m + 1) * 2 := by
        rw [Nat.mul_assoc, Nat.mul_comm (m + 1) 2, ← Nat.mul_assoc]
      rw [h4, ← Nat.mul_add, Nat.add_comm m 2, Nat.mul_assoc, Nat.mul_comm (m + 1) (2 + m),
        ← Nat.mul_assoc, Nat.add_comm 2 m]

private def ddhPot (nRo nSess rRo rSess : Nat) : Nat :=
  4 * rRo * nSess + 4 * nRo * rSess + 4 * rRo * rSess + 4 * nSess * rSess +
    2 * rSess * (rSess - 1)

private def ddhQuad (t rTot : Nat) : Nat :=
  4 * t * rTot + 2 * rTot * (rTot - 1)

private theorem ddhPot_step_ro (nRo nSess rRo rSess : Nat) :
    4 * nSess + ddhPot (nRo + 1) nSess rRo rSess = ddhPot nRo nSess (rRo + 1) rSess := by
  simp only [ddhPot, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.add_assoc]; ac_rfl

private theorem ddhPot_step_sess (nRo nSess rRo rSess : Nat) :
    4 * (nRo + nSess) + ddhPot nRo (nSess + 1) rRo rSess = ddhPot nRo nSess rRo (rSess + 1) := by
  unfold ddhPot
  rw [Nat.add_sub_cancel, ← two_mul_pred_add_four rSess]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.add_assoc]; ac_rfl

private theorem ddhPot_zero (rRo rSess : Nat) :
    ddhPot 0 0 rRo rSess = 4 * rRo * rSess + 2 * rSess * (rSess - 1) := by
  simp [ddhPot]

private theorem ddhQuad_step (t rTot : Nat) :
    4 * t + ddhQuad (t + 1) rTot = ddhQuad t (rTot + 1) := by
  unfold ddhQuad
  rw [Nat.add_sub_cancel, ← two_mul_pred_add_four rTot]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.add_assoc]; ac_rfl

private theorem ddhQuad_zero_le (q : Nat) : ddhQuad 0 q ≤ 4 * q ^ 2 := by
  unfold ddhQuad
  rw [Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.pow_two, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right q (by decide : 2 ≤ 4)) (Nat.sub_le q 1)

private theorem min_add_right (x y z : Nat) : min (x + z) (y + z) = min x y + z := by
  cases Nat.le_total x y with
  | inl h => rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.add_le_add_right h z)]
  | inr h => rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.add_le_add_right h z)]

private theorem sim_transducer1_inl {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW} {OutA St Out : Type}
    (handle : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St))
    (fin : OutA × St → OracleComp (unifSpec + W) Out)
    (u : Nat) (k : Fin (u + 1) → OracleComp (unifSpec + G) OutA) (s : St) :
    ((simulateQ (transducer1Impl handle) (OracleComp.queryBind (spec := unifSpec + G) (.inl u) k)).run s >>= fin) =
      OracleComp.queryBind (spec := unifSpec + W) (.inl u)
        (fun v => (simulateQ (transducer1Impl handle) (k v)).run s >>= fin) := by
  rw [simulateQ_queryBind']
  simp only [transducer1Impl, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  rfl

private theorem sim_transducer1_inr {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW} {OutA St Out : Type}
    (handle : St → (q : G.Domain) → OracleComp (unifSpec + W) (G.Range q × St))
    (fin : OutA × St → OracleComp (unifSpec + W) Out)
    (q : G.Domain) (k : G.Range q → OracleComp (unifSpec + G) OutA) (s : St) :
    ((simulateQ (transducer1Impl handle) (OracleComp.queryBind (spec := unifSpec + G) (.inr q) k)).run s >>= fin) =
      (handle s q >>= fun p => (simulateQ (transducer1Impl handle) (k p.1)).run p.2 >>= fin) := by
  rw [simulateQ_queryBind']
  simp only [transducer1Impl, StateT.run_bind, bind_assoc]
  rfl

/-- Generic state-potential loop query bound (used for `qSig` in `SigQueryBounds` & `GdhQueryBounds`). -/
theorem transducer1_loop_qb_budget {S : Setup} {St Out : Type}
    {P : (unifSpec + SigDdhW).Domain → Prop} [DecidablePred P] (hU : ∀ u, ¬ P (.inl u))
    (Inv : Nat → Nat → St → Prop) (B : St → Nat)
    (handle : St → (gq : KeyIndQuery S) → OracleComp (unifSpec + SigDdhW) ((keyIndSpec S).Range gq × St))
    (fin : Bool × St → OracleComp (unifSpec + SigDdhW) Out)
    (hFin : ∀ mOn mOff st aOut, Inv mOn mOff st → (fin (aOut, st)).IsQueryBoundP P 0)
    (hStep : ∀ mOn mOff st gq, Inv mOn mOff st →
      ∀ (k : (keyIndSpec S).Range gq × St → OracleComp (unifSpec + SigDdhW) Out),
        (∀ res ∈ support (handle st gq),
          Inv (if isRoQuery gq then mOn else mOn + 1) (if isRoQuery gq then mOff + 1 else mOff) res.2 →
          (k res).IsQueryBoundP P (B res.2)) →
        (handle st gq >>= k).IsQueryBoundP P (B st))
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ {mOn mOff : Nat} (st : St), Inv mOn mOff st →
      ((simulateQ (transducer1Impl handle) oa).run st >>= fin).IsQueryBoundP P (B st) := by
  induction oa with
  | pure aOut =>
      intro mOn mOff st hI
      simp only [show PFunctor.FreeM.pure aOut = pure aOut from rfl, simulateQ_pure,
        StateT.run_pure, pure_bind]
      exact (hFin mOn mOff st aOut hI).mono (Nat.zero_le _)
  | queryBind q k ih =>
      intro mOn mOff st hI
      cases q with
      | inl u =>
          rw [sim_transducer1_inl, isQueryBoundP_queryBind_iff]
          exact ⟨Or.inl (hU u), fun v => by simp only [hU u, ↓reduceIte]; exact ih v st hI⟩
      | inr gq =>
          rw [sim_transducer1_inr]
          exact hStep mOn mOff st gq hI _ fun res hm hI' => ih res.1 res.2 hI'

/-- Generic `ddhPot` split loop bound (used for `qDdh` split in `SigQueryBounds` & `GdhQueryBounds`). -/
private theorem transducer1_loop_qb_ddh_pot {S : Setup} {St Out : Type}
    (Inv : Nat → Nat → Nat → Nat → St → Prop) (maxR finB : Nat)
    (handle : St → (gq : KeyIndQuery S) → OracleComp (unifSpec + SigDdhW) ((keyIndSpec S).Range gq × St))
    (fin : Bool × St → OracleComp (unifSpec + SigDdhW) Out)
    (hFin : ∀ mOn mOff r s st aOut, Inv mOn mOff r s st → r ≤ maxR →
      (fin (aOut, st)).IsQueryBoundP (fun x => isDdhW x = true) finB)
    (hStep : ∀ mOn mOff r s st gq, Inv mOn mOff r s st →
      (handle st gq).IsQueryBoundP (fun x => isDdhW x = true)
        (if isRoQuery gq then 4 * s else if isSessQ gq then 4 * (r + s) else 0))
    (hInv : ∀ mOn mOff r s st gq, Inv mOn mOff r s st →
      ∀ res ∈ support (handle st gq),
        Inv (if isRoQuery gq then mOn else mOn + 1) (if isRoQuery gq then mOff + 1 else mOff)
          (if isRoQuery gq then r + 1 else r) (if isSessQ gq then s + 1 else s) res.2)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ {mOn mOff r s rRo rSess : Nat} (st : St), Inv mOn mOff r s st →
      r + rRo ≤ maxR →
      oa.IsQueryBoundP isKeyIndRoQuery rRo →
      oa.IsQueryBoundP (fun q => isSessQDom q = true) rSess →
      ((simulateQ (transducer1Impl handle) oa).run st >>= fin).IsQueryBoundP
        (fun x => isDdhW x = true) (ddhPot r s rRo rSess + finB) := by
  induction oa with
  | pure aOut =>
      intro mOn mOff r s rRo _ st hI hRMax _ _
      simp only [show PFunctor.FreeM.pure aOut = pure aOut from rfl, simulateQ_pure,
        StateT.run_pure, pure_bind]
      exact (hFin mOn mOff r s st aOut hI (Nat.le_trans (Nat.le_add_right r rRo) hRMax)).mono
        (Nat.le_add_left _ _)
  | queryBind q k ih =>
      intro mOn mOff r s rRo rSess st hI hRMax hRo hSess
      cases q with
      | inl u =>
          rw [sim_transducer1_inl, isQueryBoundP_queryBind_iff]
          exact ⟨Or.inl (fun h => by cases h), fun v => by
            simp only [isDdhW, Bool.false_eq_true, ↓reduceIte]
            exact ih v st hI hRMax (isQB_queryBind_false hRo (fun h => by cases h) v)
              (isQB_queryBind_false hSess (fun h => by cases h) v)⟩
      | inr gq =>
          rw [sim_transducer1_inr]
          have hQ := hStep mOn mOff r s st gq hI
          cases hIsRo : isRoQuery gq with
          | true =>
              have hRoT : isKeyIndRoQuery (.inr gq) := by
                cases gq <;> simp [isRoQuery, isKeyIndRoQuery] at hIsRo ⊢
              have hSessF : isSessQ gq = false := by
                cases gq <;> simp [isRoQuery, isSessQ] at hIsRo ⊢
              rcases isQB_queryBind_true hRo hRoT with ⟨hPos, hRoK⟩
              have hSessK := isQB_queryBind_false hSess (by simp [isSessQDom, hSessF])
              obtain ⟨rR, rfl⟩ : ∃ rR, rRo = rR + 1 := ⟨rRo - 1, (Nat.sub_add_cancel hPos).symm⟩
              simp only [hIsRo, ↓reduceIte] at hQ
              refine (OracleComp.isQueryBoundP_bind (m := ddhPot (r + 1) s rR rSess + finB) hQ fun res hm => ?_).mono ?_
              · have hI' := hInv mOn mOff r s st gq hI res hm
                simp only [hIsRo, hSessF, Bool.false_eq_true, ↓reduceIte] at hI'
                have hRMax' : r + 1 + rR ≤ maxR := (show r + 1 + rR = r + (rR + 1) by ac_rfl) ▸ hRMax
                exact ih res.1 res.2 hI' hRMax' (by simpa only [Nat.add_sub_cancel] using hRoK res.1) (hSessK res.1)
              · rw [← Nat.add_assoc, ddhPot_step_ro]
          | false =>
              have hRoK := isQB_queryBind_false hRo (by cases gq <;> simp [isRoQuery, isKeyIndRoQuery] at hIsRo ⊢)
              cases hIsS : isSessQ gq with
              | true =>
                  rcases isQB_queryBind_true hSess (by simp [isSessQDom, hIsS]) with ⟨hPos, hSessK⟩
                  obtain ⟨rS, rfl⟩ : ∃ rS, rSess = rS + 1 := ⟨rSess - 1, (Nat.sub_add_cancel hPos).symm⟩
                  simp only [hIsRo, hIsS, Bool.false_eq_true, ↓reduceIte] at hQ
                  refine (OracleComp.isQueryBoundP_bind (m := ddhPot r (s + 1) rRo rS + finB) hQ fun res hm => ?_).mono ?_
                  · have hI' := hInv mOn mOff r s st gq hI res hm
                    simp only [hIsRo, hIsS, Bool.false_eq_true, ↓reduceIte] at hI'
                    exact ih res.1 res.2 hI' hRMax (hRoK res.1) (by simpa only [Nat.add_sub_cancel] using hSessK res.1)
                  · rw [← Nat.add_assoc, ddhPot_step_sess]
              | false =>
                  have hSessK := isQB_queryBind_false hSess (by simp [isSessQDom, hIsS])
                  simp only [hIsRo, hIsS, Bool.false_eq_true, ↓reduceIte] at hQ
                  refine (OracleComp.isQueryBoundP_bind hQ fun res hm => ?_).mono (Nat.le_of_eq (Nat.zero_add _))
                  have hI' := hInv mOn mOff r s st gq hI res hm
                  simp only [hIsRo, hIsS, Bool.false_eq_true, ↓reduceIte] at hI'
                  exact ih res.1 res.2 hI' hRMax (hRoK res.1) (hSessK res.1)

/-- Generic `ddhQuad` loop bound (used for `qDdh` quadratic in `SigQueryBounds` & `GdhQueryBounds`). -/
private theorem transducer1_loop_qb_ddh_quad {S : Setup} {St Out : Type}
    (Inv : Nat → Nat → Nat → Nat → St → Prop) (maxR finB : Nat)
    (handle : St → (gq : KeyIndQuery S) → OracleComp (unifSpec + SigDdhW) ((keyIndSpec S).Range gq × St))
    (fin : Bool × St → OracleComp (unifSpec + SigDdhW) Out)
    (hFin : ∀ mOn mOff r s st aOut, Inv mOn mOff r s st → r ≤ maxR →
      (fin (aOut, st)).IsQueryBoundP (fun x => isDdhW x = true) finB)
    (hStep : ∀ mOn mOff r s st gq, Inv mOn mOff r s st →
      (handle st gq).IsQueryBoundP (fun x => isDdhW x = true)
        (if isRoQuery gq then 4 * s else if isSessQ gq then 4 * (r + s) else 0))
    (hInv : ∀ mOn mOff r s st gq, Inv mOn mOff r s st →
      ∀ res ∈ support (handle st gq),
        Inv (if isRoQuery gq then mOn else mOn + 1) (if isRoQuery gq then mOff + 1 else mOff)
          (if isRoQuery gq then r + 1 else r) (if isSessQ gq then s + 1 else s) res.2)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ {mOn mOff r s t rTot : Nat} (st : St), Inv mOn mOff r s st →
      r + s ≤ t → t + rTot ≤ maxR →
      oa.IsQueryBoundP (fun q => isGameQuery q = true) rTot →
      ((simulateQ (transducer1Impl handle) oa).run st >>= fin).IsQueryBoundP
        (fun x => isDdhW x = true) (ddhQuad t rTot + finB) := by
  induction oa with
  | pure aOut =>
      intro mOn mOff r s t rTot st hI hT hTMax _
      simp only [show PFunctor.FreeM.pure aOut = pure aOut from rfl, simulateQ_pure,
        StateT.run_pure, pure_bind]
      have hRLe : r ≤ maxR :=
        Nat.le_trans (Nat.le_add_right r s) (Nat.le_trans hT (Nat.le_trans (Nat.le_add_right t rTot) hTMax))
      exact (hFin mOn mOff r s st aOut hI hRLe).mono (Nat.le_add_left _ _)
  | queryBind q k ih =>
      intro mOn mOff r s t rTot st hI hT hTMax hTot
      cases q with
      | inl u =>
          rw [sim_transducer1_inl, isQueryBoundP_queryBind_iff]
          exact ⟨Or.inl (fun h => by cases h), fun v => by
            simp only [isDdhW, Bool.false_eq_true, ↓reduceIte]
            exact ih v st hI hT hTMax (isQB_queryBind_false hTot (fun h => by cases h) v)⟩
      | inr gq =>
          rcases isQB_queryBind_true hTot rfl with ⟨hPos, hTotK⟩
          obtain ⟨rT, rfl⟩ : ∃ rT, rTot = rT + 1 := ⟨rTot - 1, (Nat.sub_add_cancel hPos).symm⟩
          rw [sim_transducer1_inr]
          have hStepLe : (if isRoQuery gq then 4 * s else if isSessQ gq then 4 * (r + s) else 0) ≤ 4 * t := by
            split
            · exact Nat.mul_le_mul_left 4 (Nat.le_trans (Nat.le_add_left s r) hT)
            · split
              · exact Nat.mul_le_mul_left 4 hT
              · exact Nat.zero_le _
          have hQ := (hStep mOn mOff r s st gq hI).mono hStepLe
          refine (OracleComp.isQueryBoundP_bind (m := ddhQuad (t + 1) rT + finB) hQ fun res hm => ?_).mono ?_
          · have hI' := hInv mOn mOff r s st gq hI res hm
            have hT' : (if isRoQuery gq then r + 1 else r) + (if isSessQ gq then s + 1 else s) ≤ t + 1 := by
              cases gq <;> simp only [isRoQuery, isSessQ, Bool.false_eq_true, ↓reduceIte]
              all_goals
                first
                | exact Nat.le_succ_of_le hT
                | exact Nat.add_le_add_right hT 1
                | (rw [Nat.add_right_comm]; exact Nat.add_le_add_right hT 1)
            have hTMax' : t + 1 + rT ≤ maxR := (show t + 1 + rT = t + (rT + 1) by ac_rfl) ▸ hTMax
            exact ih res.1 res.2 hI' hT' hTMax' (by simpa only [Nat.add_sub_cancel] using hTotK res.1)
          · rw [← Nat.add_assoc, ddhQuad_step]

/-- Combines quadratic and split DDH loop bounds into `gdhQueryBudget S b`. -/
theorem transducer1_qb_ddh_budget {S : Setup} {b : QueryBudget} {St Out : Type}
    (Inv : Nat → Nat → Nat → Nat → St → Prop) (finB : Nat)
    (hFinB : finB ≤ b.q_total + S.N_dh + S.N_sess_tot)
    (handle : St → (gq : KeyIndQuery S) → OracleComp (unifSpec + SigDdhW) ((keyIndSpec S).Range gq × St))
    (fin : Bool × St → OracleComp (unifSpec + SigDdhW) Out)
    (hFin : ∀ mOn mOff r s st aOut, Inv mOn mOff r s st → r ≤ b.q_total →
      (fin (aOut, st)).IsQueryBoundP (fun x => isDdhW x = true) finB)
    (hStep : ∀ mOn mOff r s st gq, Inv mOn mOff r s st →
      (handle st gq).IsQueryBoundP (fun x => isDdhW x = true)
        (if isRoQuery gq then 4 * s else if isSessQ gq then 4 * (r + s) else 0))
    (hInv : ∀ mOn mOff r s st gq, Inv mOn mOff r s st →
      ∀ res ∈ support (handle st gq),
        Inv (if isRoQuery gq then mOn else mOn + 1) (if isRoQuery gq then mOff + 1 else mOff)
          (if isRoQuery gq then r + 1 else r) (if isSessQ gq then s + 1 else s) res.2)
    (A : BoundedAdv (KeyIndAdversary S) b) (st0 : St) (hI0 : Inv 0 0 0 0 st0) :
    ((simulateQ (transducer1Impl handle) A.1.run).run st0 >>= fin).IsQueryBoundP
      (fun x => isDdhW x = true) (gdhQueryBudget S b) := by
  have hQuad := (transducer1_loop_qb_ddh_quad Inv b.q_total finB handle fin hFin hStep hInv A.1.run
    st0 hI0 (Nat.le_refl 0) (Nat.le_of_eq (Nat.zero_add _)) A.2.2.2.2.1).mono
    (Nat.add_le_add (ddhQuad_zero_le b.q_total) hFinB)
  have hSplit := (transducer1_loop_qb_ddh_pot Inv b.q_total finB handle fin hFin hStep hInv A.1.run
    st0 hI0 (by rw [Nat.zero_add]; exact Nat.min_le_right _ _) (keyInd_ro_bound A) (keyInd_sess_bound A)).mono
    (Nat.add_le_add (Nat.le_of_eq (ddhPot_zero _ _)) hFinB)
  have hMin := isQueryBoundP_min hQuad hSplit
  rw [min_add_right] at hMin
  exact hMin.mono (Nat.le_of_eq (by unfold gdhQueryBudget; simp only [Nat.add_assoc]))

/-- Generic primitive-query loop bound (`32 * (rTot - rSess) + C * rSess + finB`). -/
theorem transducer1_loop_qb_prim {S : Setup} {St Out : Type}
    (Inv : Nat → Nat → St → Prop) (C finB : Nat) (h32C : 32 ≤ C)
    (handle : St → (gq : KeyIndQuery S) → OracleComp (unifSpec + SigDdhW) ((keyIndSpec S).Range gq × St))
    (fin : Bool × St → OracleComp (unifSpec + SigDdhW) Out)
    (hFin : ∀ mOn mOff st aOut, Inv mOn mOff st → (fin (aOut, st)).IsQueryBoundP (fun x => isPrimW x = true) finB)
    (hStep : ∀ mOn mOff st gq, Inv mOn mOff st →
      (handle st gq).IsQueryBoundP (fun x => isPrimW x = true) (if isSessQ gq then C else 32))
    (hInv : ∀ mOn mOff st gq, Inv mOn mOff st →
      ∀ res ∈ support (handle st gq),
        Inv (if isRoQuery gq then mOn else mOn + 1) (if isRoQuery gq then mOff + 1 else mOff) res.2)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ {mOn mOff rTot rSess : Nat} (st : St), Inv mOn mOff st →
      oa.IsQueryBoundP (fun q => isGameQuery q = true) rTot →
      oa.IsQueryBoundP (fun q => isSessQDom q = true) rSess →
      rSess ≤ rTot →
      ((simulateQ (transducer1Impl handle) oa).run st >>= fin).IsQueryBoundP
        (fun x => isPrimW x = true) (32 * (rTot - rSess) + C * rSess + finB) := by
  induction oa with
  | pure aOut =>
      intro mOn mOff _ _ st hI _ _ _
      simp only [show PFunctor.FreeM.pure aOut = pure aOut from rfl, simulateQ_pure,
        StateT.run_pure, pure_bind]
      exact (hFin mOn mOff st aOut hI).mono (Nat.le_add_left _ _)
  | queryBind q k ih =>
      intro mOn mOff rTot rSess st hI hTot hSess hLe
      cases q with
      | inl u =>
          rw [sim_transducer1_inl, isQueryBoundP_queryBind_iff]
          exact ⟨Or.inl (fun h => by cases h), fun v => by
            simp only [isPrimW, Bool.false_eq_true, ↓reduceIte]
            exact ih v st hI (isQB_queryBind_false hTot (fun h => by cases h) v)
              (isQB_queryBind_false hSess (fun h => by cases h) v) hLe⟩
      | inr gq =>
          rcases isQB_queryBind_true hTot rfl with ⟨hTotPos, hTotK⟩
          obtain ⟨rT, rfl⟩ : ∃ rT, rTot = rT + 1 := ⟨rTot - 1, (Nat.sub_add_cancel hTotPos).symm⟩
          have hTot' : ∀ r, (k r).IsQueryBoundP (fun q => isGameQuery q = true) rT := fun r => by
            simpa only [Nat.add_sub_cancel] using hTotK r
          rw [sim_transducer1_inr]
          have hQ := hStep mOn mOff st gq hI
          cases hSq : isSessQ gq with
          | true =>
              rcases isQB_queryBind_true hSess (by simp [isSessQDom, hSq]) with ⟨hSPos, hSessK⟩
              obtain ⟨rS, rfl⟩ : ∃ rS, rSess = rS + 1 := ⟨rSess - 1, (Nat.sub_add_cancel hSPos).symm⟩
              simp only [hSq, ↓reduceIte] at hQ
              refine (OracleComp.isQueryBoundP_bind (m := 32 * (rT - rS) + C * rS + finB) hQ fun res hm => ?_).mono ?_
              · exact ih res.1 res.2 (hInv mOn mOff st gq hI res hm) (hTot' res.1)
                  (by simpa only [Nat.add_sub_cancel] using hSessK res.1) (Nat.le_of_succ_le_succ hLe)
              · exact Nat.le_of_eq (by rw [Nat.succ_sub_succ, Nat.mul_succ C rS]; ac_rfl)
          | false =>
              have hSessK := isQB_queryBind_false hSess (by simp [isSessQDom, hSq])
              simp only [hSq, Bool.false_eq_true, ↓reduceIte] at hQ
              have hSess' : ∀ r, (k r).IsQueryBoundP (fun q => isSessQDom q = true) (min rSess rT) := fun r =>
                isQueryBoundP_min (hSessK r) ((hTot' r).of_imp fun q hq => by
                  cases q with | inl _ => cases hq | inr _ => rfl)
              refine (OracleComp.isQueryBoundP_bind (m := 32 * (rT - min rSess rT) + C * min rSess rT + finB)
                hQ fun res hm => ?_).mono ?_
              · exact ih res.1 res.2 (hInv mOn mOff st gq hI res hm) (hTot' res.1) (hSess' res.1) (Nat.min_le_right _ _)
              · by_cases hSL : rSess ≤ rT
                · rw [Nat.min_eq_left hSL, Nat.succ_sub hSL, Nat.mul_succ 32]
                  exact Nat.le_of_eq (by ac_rfl)
                · have hEq : rSess = rT + 1 := Nat.le_antisymm hLe (Nat.lt_of_not_ge hSL)
                  subst hEq
                  rw [Nat.min_eq_right (Nat.le_succ rT), Nat.sub_self, Nat.sub_self,
                    Nat.mul_zero, Nat.zero_add, Nat.zero_add, Nat.mul_succ C rT]
                  calc 32 + (C * rT + finB)
                      ≤ C + (C * rT + finB) := Nat.add_le_add_right h32C _
                    _ = C * rT + C + finB := by ac_rfl

/-! ## §4. Shared Deterministic Simulation Lemmas (`primBaseImpl` & Parametric `SigDdhW`) -/

theorem sim_primBase_primQ (P : Primitives) (q : PrimQuery) :
    simulateQ (primBaseImpl P) (primQ q) = primImpl P q := by
  simp [primQ, primBaseImpl]

theorem sim_primBase_primQ_val (P : Primitives) {q : PrimQuery}
    {v : primSpec.Range q} (hv : primImpl P q = pure v) :
    simulateQ (primBaseImpl P) (primQ q) = pure v := by
  rw [sim_primBase_primQ, hv]

theorem sim_primBase_sec_val (P : Primitives) {q : PrimQuery}
    {v : primSpec.Range q} (hv : primImpl P q = pure v) :
    simulateQ (primBaseImpl P) (_root_.SignalPqxdh.Security.primQ q) = pure v := by
  rw [simulateQ_primQ, hv]

theorem sim_primBase_findMPrim {α : Type} (P : Primitives)
    (p : α → OracleComp PrimBaseSpec Bool) (f : α → Bool)
    (hp : ∀ x, simulateQ (primBaseImpl P) (p x) = pure (f x)) :
    ∀ xs : List α, simulateQ (primBaseImpl P) (findMPrim p xs) = pure (xs.find? f)
  | [] => by simp [findMPrim]
  | x :: rest => by
      simp only [findMPrim, simulateQ_bind, hp, pure_bind, List.find?_cons]
      cases f x <;> simp [sim_primBase_findMPrim P p f hp rest]

theorem sim_primBase_anyMPrim {α : Type} (P : Primitives)
    (p : α → OracleComp PrimBaseSpec Bool) (f : α → Bool)
    (hp : ∀ x, simulateQ (primBaseImpl P) (p x) = pure (f x)) :
    ∀ xs : List α, simulateQ (primBaseImpl P) (anyMPrim p xs) = pure (xs.any f)
  | [] => by simp [anyMPrim]
  | x :: rest => by
      simp only [anyMPrim, simulateQ_bind, hp, pure_bind, List.any_cons]
      cases f x <;> simp [sim_primBase_anyMPrim P p f hp rest]

private theorem sim_primBase_secFindMPrim {α : Type} (P : Primitives)
    (p : α → OracleComp PrimBaseSpec Bool) (f : α → Bool)
    (hp : ∀ x, simulateQ (primBaseImpl P) (p x) = pure (f x)) :
    ∀ xs : List α, simulateQ (primBaseImpl P) (_root_.SignalPqxdh.Security.findMPrim p xs) = pure (xs.find? f)
  | [] => by simp [_root_.SignalPqxdh.Security.findMPrim]
  | x :: rest => by
      simp only [_root_.SignalPqxdh.Security.findMPrim, simulateQ_bind, hp, pure_bind, List.find?_cons]
      cases f x <;> simp [sim_primBase_secFindMPrim P p f hp rest]

theorem sim_primBase_secAnyMPrim {α : Type} (P : Primitives)
    (p : α → OracleComp PrimBaseSpec Bool) (f : α → Bool)
    (hp : ∀ x, simulateQ (primBaseImpl P) (p x) = pure (f x)) :
    ∀ xs : List α, simulateQ (primBaseImpl P) (_root_.SignalPqxdh.Security.anyMPrim p xs) = pure (xs.any f)
  | [] => by simp [_root_.SignalPqxdh.Security.anyMPrim]
  | x :: rest => by
      simp only [_root_.SignalPqxdh.Security.anyMPrim, simulateQ_bind, hp, pure_bind, List.any_cons]
      cases f x <;> simp [sim_primBase_secAnyMPrim P p f hp rest]

theorem sim_primBase_findHonestPrincipal (P : Primitives) (S : Setup)
    (ps : List (Nat × PrincipalEntry)) (ikB : Bytes) (hLen : ps.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P) (findHonestPrincipalPrim S ps ikB) =
      pure (ps.find? fun e => P.pow8 ikB == P.pow8 e.2.ikAPk) := by
  simp only [findHonestPrincipalPrim, List.take_of_length_le hLen]
  exact sim_primBase_findMPrim P _ _
    (fun _ => by simp only [simulateQ_bind, sim_primBase_primQ_val P (q := .pow8 _) rfl, pure_bind, simulateQ_pure]) ps

theorem sim_primBase_secFindHonestPrincipal (P : Primitives) (S : Setup)
    (ps : List (Nat × PrincipalEntry)) (ikB : Bytes) (hLen : ps.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P) (_root_.SignalPqxdh.Security.findHonestPrincipalPrim S ps ikB) =
      pure (ps.find? fun e => P.pow8 ikB == P.pow8 e.2.ikAPk) := by
  simp only [_root_.SignalPqxdh.Security.findHonestPrincipalPrim, List.take_of_length_le hLen]
  exact sim_primBase_secFindMPrim P _ _
    (fun _ => by simp only [simulateQ_bind, sim_primBase_sec_val P (q := .pow8 _) rfl, pure_bind, simulateQ_pure]) ps

private theorem sim_primBase_isGameSpk (P : Primitives) (S : Setup)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (pk : Bytes) (hLen : spks.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P) (isGameSpkPrim S spks pk) =
      pure (spks.any fun e => P.pow8 e.2.spkPk == P.pow8 pk) := by
  simp only [isGameSpkPrim, List.take_of_length_le hLen]
  exact sim_primBase_anyMPrim P _ _
    (fun _ => by simp only [simulateQ_bind, sim_primBase_primQ_val P (q := .pow8 _) rfl, pure_bind, simulateQ_pure]) spks

private theorem sim_primBase_isGameOpk (P : Primitives) (S : Setup)
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (pk : Bytes) (hLen : opks.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P) (isGameOpkPrim S opks pk) =
      pure (opks.any fun e => P.pow8 e.2.opkPk == P.pow8 pk) := by
  simp only [isGameOpkPrim, List.take_of_length_le hLen]
  exact sim_primBase_anyMPrim P _ _
    (fun _ => by simp only [simulateQ_bind, sim_primBase_primQ_val P (q := .pow8 _) rfl, pure_bind, simulateQ_pure]) opks

theorem sim_primBase_resolveSigPk (P : Primitives) (S : Setup)
    (ps : List (Nat × PrincipalEntry)) (ikB : Bytes) (hLen : ps.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P) (resolveSigPkPrim S ps ikB) =
      pure (match ps.find? fun e => P.pow8 ikB == P.pow8 e.2.ikAPk with
        | some (_, pe) => pe.ikSignPk | none => ikB) := by
  simp only [resolveSigPkPrim, simulateQ_bind, sim_primBase_findHonestPrincipal P S ps ikB hLen, pure_bind]
  cases ps.find? fun e => P.pow8 ikB == P.pow8 e.2.ikAPk <;> rfl

theorem sim_primBase_isHonestUncorruptedPeer (P : Primitives) (S : Setup)
    (ps : List (Nat × PrincipalEntry)) (ikB : Bytes) (hLen : ps.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P) (isHonestUncorruptedPeerPrim S ps ikB) =
      pure (match ps.find? fun e => P.pow8 ikB == P.pow8 e.2.ikAPk with
        | some (k, e) => if !e.corrupted then some k else none | none => none) := by
  simp only [isHonestUncorruptedPeerPrim, simulateQ_bind,
    sim_primBase_findHonestPrincipal P S ps ikB hLen, pure_bind]
  cases ps.find? fun e => P.pow8 ikB == P.pow8 e.2.ikAPk with
  | none => rfl
  | some p => cases hc : p.2.corrupted <;> simp [hc]

theorem sim_primBase_koskSenderOk (P : Primitives) (S : Setup)
    (ps : List (Nat × PrincipalEntry)) (advKeyPows : List (Bytes × Bytes))
    (ikAPk : Bytes) (hLen : ps.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P) (koskSenderOkPrim S ps advKeyPows ikAPk) =
      pure ((ps.find? fun e => P.pow8 ikAPk == P.pow8 e.2.ikAPk).isSome ||
        isAdvRegisteredPows advKeyPows (P.pow8 ikAPk)) := by
  simp only [koskSenderOkPrim, simulateQ_bind, sim_primBase_findHonestPrincipal P S ps ikAPk hLen,
    sim_primBase_primQ_val P (q := .pow8 _) rfl, pure_bind, simulateQ_pure]

theorem sim_primBase_checkBundleProvenance (P : Primitives) (S : Setup)
    (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (bundle : PreKeyBundleInput)
    (hP : ps.length ≤ S.N_dh) :
    ∃ t : Bool × Bool × Bool,
      simulateQ (primBaseImpl P) (checkBundleProvenancePrim S ps spks opks bundle) = pure t := by
  simp only [checkBundleProvenancePrim, simulateQ_bind,
    sim_primBase_findHonestPrincipal P S ps bundle.ikB hP, pure_bind]
  cases ps.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk with
  | none => exact ⟨(false, false, false), rfl⟩
  | some p =>
      rcases p with ⟨k, _⟩
      have h1 := sim_primBase_anyMPrim P (fun e : (Nat × Nat) × SpkBundleEntry => do
          let p1 ← primQ (.pow8 e.2.spkPk); let p2 ← primQ (.pow8 bundle.spkB)
          pure (e.1.1 == k && p1 == p2))
        (fun e => e.1.1 == k && P.pow8 e.2.spkPk == P.pow8 bundle.spkB)
        (fun _ => by simp only [simulateQ_bind, sim_primBase_primQ_val P (q := .pow8 _) rfl, pure_bind, simulateQ_pure])
        (spks.take S.N_dh)
      cases bundle.opkB? with
      | none =>
          dsimp only
          simp only [simulateQ_bind, h1, pure_bind, simulateQ_pure]
          exact ⟨_, rfl⟩
      | some op =>
          dsimp only
          have h2 := sim_primBase_anyMPrim P (fun e : (Nat × Nat × Nat) × OpkEntry => do
              let p1 ← primQ (.pow8 e.2.opkPk); let p2 ← primQ (.pow8 op.2)
              pure (e.1.1 == k && p1 == p2))
            (fun e => e.1.1 == k && P.pow8 e.2.opkPk == P.pow8 op.2)
            (fun _ => by simp only [simulateQ_bind, sim_primBase_primQ_val P (q := .pow8 _) rfl, pure_bind, simulateQ_pure])
            (opks.take S.N_dh)
          simp only [simulateQ_bind, h1, h2, pure_bind, simulateQ_pure]
          exact ⟨_, rfl⟩

theorem sim_primBase_secIsHonestUncorruptedPeer (P : Primitives) (S : Setup)
    (ps : List (Nat × PrincipalEntry)) (ikB : Bytes) (hLen : ps.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P) (_root_.SignalPqxdh.Security.isHonestUncorruptedPeerPrim S ps ikB) =
      pure ((ps.find? fun e => P.pow8 ikB == P.pow8 e.2.ikAPk).bind fun (k, e) =>
        if !e.corrupted then some k else none) := by
  simp only [_root_.SignalPqxdh.Security.isHonestUncorruptedPeerPrim, simulateQ_bind,
    sim_primBase_secFindHonestPrincipal P S ps ikB hLen, pure_bind]
  cases ps.find? fun e => P.pow8 ikB == P.pow8 e.2.ikAPk with
  | none => rfl
  | some p => cases p.2.corrupted <;> simp

theorem sim_primBase_partner_sec_eq_fg {S : Setup} (P : Primitives)
    (s : KeyIndInitiatorEntry S) (r : KeyIndRespEntry S) :
    simulateQ (primBaseImpl P) (_root_.SignalPqxdh.Security.keyIndPartnerPrim s r) =
      simulateQ (primBaseImpl P) (keyIndPartnerPrim s r) := rfl

theorem sim_primBase_findMPrim_sec_eq_fg {α : Type} (P : Primitives)
    (p1 p2 : α → OracleComp PrimBaseSpec Bool)
    (hp : ∀ x, simulateQ (primBaseImpl P) (p1 x) = simulateQ (primBaseImpl P) (p2 x)) :
    ∀ xs : List α,
      simulateQ (primBaseImpl P) (_root_.SignalPqxdh.Security.findMPrim p1 xs) =
        simulateQ (primBaseImpl P) (findMPrim p2 xs)
  | [] => rfl
  | x :: tl => by
      simp only [_root_.SignalPqxdh.Security.findMPrim, findMPrim, simulateQ_bind, hp x]
      refine congrArg _ (funext fun b => ?_)
      cases b <;> [exact sim_primBase_findMPrim_sec_eq_fg P p1 p2 hp tl; rfl]

theorem PartnerFields_ofInit_stripProv {S : Setup} (s : KeyIndInitiatorEntry S) :
    PartnerFields.ofInit (stripProv s) = PartnerFields.ofInit s := rfl

theorem keyIndPartnerPrim_stripProv {S : Setup} (s : KeyIndInitiatorEntry S)
    (r : KeyIndRespEntry S) :
    _root_.SignalPqxdh.Security.keyIndPartnerPrim (stripProv s) r =
      _root_.SignalPqxdh.Security.keyIndPartnerPrim s r := rfl

theorem sim_primBase_findPartner_map_stripProv {S : Setup} (P : Primitives)
    (r : KeyIndRespEntry S) :
    ∀ xs : List (KeyIndInitiatorEntry S),
      simulateQ (primBaseImpl P) (_root_.SignalPqxdh.Security.findMPrim
          (fun s => _root_.SignalPqxdh.Security.keyIndPartnerPrim s r) (xs.map stripProv)) =
        Option.map stripProv <$>
          simulateQ (primBaseImpl P) (findMPrim (fun s => keyIndPartnerPrim s r) xs)
  | [] => by simp [_root_.SignalPqxdh.Security.findMPrim, findMPrim]
  | hd :: tl => by
      simp only [List.map_cons, _root_.SignalPqxdh.Security.findMPrim, findMPrim, simulateQ_bind,
        keyIndPartnerPrim_stripProv, sim_primBase_partner_sec_eq_fg, map_bind]
      refine congrArg _ (funext fun b => ?_)
      cases b <;> simp [sim_primBase_findPartner_map_stripProv P r tl]

/-- Lift `PrimBaseSpec` (`unifSpec + primSpec`) into `unifSpec + SigDdhW`. -/
@[expose] def liftPrimToSigDdh : QueryImpl PrimBaseSpec (OracleComp (unifSpec + SigDdhW)) where
  toFun
  | .inl u => query (spec := unifSpec + SigDdhW) (.inl u)
  | .inr q => primSigDdhOp q

private theorem lift_sessionPartnerSpec (p1 p2 : PartnerFields) :
    simulateQ liftPrimToSigDdh (sessionPartnerSpec primQueryOp p1 p2) =
      sessionPartnerSpec primSigDdhOp p1 p2 := by
  have hP : ∀ q, simulateQ liftPrimToSigDdh (primQueryOp q) = primSigDdhOp q := fun q => by
    simp [primQueryOp, liftPrimToSigDdh]
  have hP8 : ∀ a b, simulateQ liftPrimToSigDdh (pow8EqSpec primQueryOp a b) =
      pow8EqSpec primSigDdhOp a b := fun a b => by
    simp only [pow8EqSpec, simulateQ_bind, hP, simulateQ_pure]
  unfold sessionPartnerSpec
  repeat (split; · simp)
  simp only [simulateQ_bind, hP8]
  refine congrArg _ (funext fun b1 => ?_); cases b1
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, hP8]
    refine congrArg _ (funext fun b2 => ?_); cases b2
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, hP8]
      refine congrArg _ (funext fun b3 => ?_); cases b3
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases p1.opkB? <;> cases p2.opkB? <;> simp [hP8]

theorem lift_findPartnerSpec {α : Type} (pfOf : α → PartnerFields) (xs : List α)
    (t : PartnerFields) :
    simulateQ liftPrimToSigDdh (findPartnerSpec primQueryOp pfOf xs t) =
      findPartnerSpec primSigDdhOp pfOf xs t := by
  induction xs with
  | nil => simp [findPartnerSpec]
  | cons hd tl ih =>
      simp only [findPartnerSpec, simulateQ_bind, lift_sessionPartnerSpec]
      refine congrArg _ (funext fun b => ?_)
      cases b <;> simp [ih]

/-- Pure evaluation of `koskBundleOkSpec` / `koskBundleOkPrim` under `P`. -/
@[expose] def koskBundleOkPure (P : Primitives)
    (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (advKeyPows : List (Bytes × Bytes))
    (bundle : PreKeyBundleInput) : Bool :=
  (((ps.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk).isSome ||
      isAdvRegisteredPows advKeyPows (P.pow8 bundle.ikB)) &&
    ((spks.any fun e => P.pow8 e.2.spkPk == P.pow8 bundle.spkB) ||
      isAdvRegisteredPows advKeyPows (P.pow8 bundle.spkB))) &&
    (match bundle.opkB? with
      | none => true
      | some (_, opkPk) =>
          (opks.any fun e => P.pow8 e.2.opkPk == P.pow8 opkPk) ||
            isAdvRegisteredPows advKeyPows (P.pow8 opkPk))

theorem sim_primBase_koskBundleOk (P : Primitives) (S : Setup)
    (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (advKeyPows : List (Bytes × Bytes))
    (bundle : PreKeyBundleInput)
    (hP : ps.length ≤ S.N_dh) (hS : spks.length ≤ S.N_dh) (hO : opks.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P) (koskBundleOkPrim S ps spks opks advKeyPows bundle) =
      pure (koskBundleOkPure P ps spks opks advKeyPows bundle) := by
  simp only [koskBundleOkPrim, koskBundleOkPure, simulateQ_bind,
    sim_primBase_findHonestPrincipal P S ps bundle.ikB hP,
    sim_primBase_isGameSpk P S spks bundle.spkB hS,
    sim_primBase_primQ_val P (q := .pow8 _) rfl, pure_bind]
  cases bundle.opkB? with
  | none => simp
  | some p =>
      simp only [simulateQ_bind, sim_primBase_isGameOpk P S opks p.2 hO,
        sim_primBase_primQ_val P (q := .pow8 _) rfl, pure_bind, simulateQ_pure]

private theorem simM_pow8EqSpec {m : Type → Type} [Monad m] [LawfulMonad m]
    (P : Primitives) (impl : QueryImpl (unifSpec + SigDdhW) m)
    (hPrim : ∀ (q : PrimQuery) (v : primSpec.Range q), primImpl P q = pure v →
      simulateQ impl (primSigDdhOp q) = pure v)
    (a b : Bytes) :
    simulateQ impl (pow8EqSpec primSigDdhOp a b) = pure (P.pow8 a == P.pow8 b) := by
  simp only [pow8EqSpec, simulateQ_bind, hPrim (.pow8 _) _ rfl, pure_bind, simulateQ_pure]
  congr 1; by_cases h : P.pow8 a = P.pow8 b <;> simp [h]

theorem simM_findHonestPrinSpec {m : Type → Type} [Monad m] [LawfulMonad m]
    (P : Primitives) (impl : QueryImpl (unifSpec + SigDdhW) m)
    (hPrim : ∀ (q : PrimQuery) (v : primSpec.Range q), primImpl P q = pure v →
      simulateQ impl (primSigDdhOp q) = pure v)
    (ps : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    simulateQ impl (findHonestPrinSpec primSigDdhOp ps ikB) =
      pure (ps.find? fun e => P.pow8 ikB == P.pow8 e.2.ikAPk) := by
  induction ps with
  | nil => simp [findHonestPrinSpec]
  | cons p tl ih =>
      simp only [findHonestPrinSpec, simulateQ_bind, simM_pow8EqSpec P impl hPrim, pure_bind, List.find?_cons]
      cases P.pow8 ikB == P.pow8 p.2.ikAPk <;> simp [ih]

theorem simM_anyPow8Spec {α : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (P : Primitives) (impl : QueryImpl (unifSpec + SigDdhW) m)
    (hPrim : ∀ (q : PrimQuery) (v : primSpec.Range q), primImpl P q = pure v →
      simulateQ impl (primSigDdhOp q) = pure v)
    (keyOf : α → Bytes) (xs : List α) (pk : Bytes) :
    simulateQ impl (anyPow8Spec primSigDdhOp keyOf xs pk) =
      pure (xs.any fun x => P.pow8 (keyOf x) == P.pow8 pk) := by
  induction xs with
  | nil => simp [anyPow8Spec]
  | cons x tl ih =>
      simp only [anyPow8Spec, simulateQ_bind, simM_pow8EqSpec P impl hPrim, pure_bind, List.any_cons]
      cases P.pow8 (keyOf x) == P.pow8 pk <;> simp [ih]

theorem simM_isAdvRegSpec {m : Type → Type} [Monad m] [LawfulMonad m]
    (P : Primitives) (impl : QueryImpl (unifSpec + SigDdhW) m)
    (hPrim : ∀ (q : PrimQuery) (v : primSpec.Range q), primImpl P q = pure v →
      simulateQ impl (primSigDdhOp q) = pure v)
    (advKeyPows : List (Bytes × Bytes)) (pk : Bytes) :
    simulateQ impl (isAdvRegSpec primSigDdhOp (advKeyPows.map fun p => (p.2, p.1)) pk) =
      pure (isAdvRegisteredPows advKeyPows (P.pow8 pk)) := by
  simp only [isAdvRegSpec, simulateQ_bind, hPrim (.pow8 pk) _ rfl, pure_bind,
    simulateQ_pure, isAdvRegisteredPows]
  congr 1
  induction advKeyPows with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.map_cons, List.mem_cons, List.any_cons]
      by_cases h : P.pow8 pk = hd.2
      · simp [h]
      · have h' : hd.2 ≠ P.pow8 pk := fun e => h e.symm
        simp [h, h', ih]

theorem simM_koskBundleOkSpec {m : Type → Type} [Monad m] [LawfulMonad m]
    (P : Primitives) (impl : QueryImpl (unifSpec + SigDdhW) m)
    (hPrim : ∀ (q : PrimQuery) (v : primSpec.Range q), primImpl P q = pure v →
      simulateQ impl (primSigDdhOp q) = pure v)
    (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (advKeyPows : List (Bytes × Bytes))
    (bundle : PreKeyBundleInput) :
    simulateQ impl (koskBundleOkSpec primSigDdhOp ps spks opks
        (advKeyPows.map fun p => (p.2, p.1)) bundle) =
      pure (koskBundleOkPure P ps spks opks advKeyPows bundle) := by
  have hOpk : ∀ o : Option (UInt32 × Bytes),
      simulateQ impl (match o with
        | none => pure true
        | some (_, opkPk) => do
            let opkG ← anyPow8Spec primSigDdhOp (fun e => e.2.opkPk) opks opkPk
            if opkG then pure true else isAdvRegSpec primSigDdhOp (advKeyPows.map fun p => (p.2, p.1)) opkPk) =
      pure (match o with
        | none => true
        | some (_, opkPk) =>
            (opks.any fun e => P.pow8 e.2.opkPk == P.pow8 opkPk) ||
              isAdvRegisteredPows advKeyPows (P.pow8 opkPk)) := fun o => by
    cases o with
    | none => simp
    | some p =>
        simp only [simulateQ_bind, simM_anyPow8Spec P impl hPrim, pure_bind]
        cases opks.any fun e => P.pow8 e.2.opkPk == P.pow8 p.2 <;>
          simp [simM_isAdvRegSpec P impl hPrim]
  have hSpk : simulateQ impl (do
      let spkG ← anyPow8Spec primSigDdhOp (fun e => e.2.spkPk) spks bundle.spkB
      let spkOk ← if spkG then pure true
        else isAdvRegSpec primSigDdhOp (advKeyPows.map fun p => (p.2, p.1)) bundle.spkB
      if !spkOk then pure false
      else match bundle.opkB? with
        | none => pure true
        | some (_, opkPk) => do
            let opkG ← anyPow8Spec primSigDdhOp (fun e => e.2.opkPk) opks opkPk
            if opkG then pure true
            else isAdvRegSpec primSigDdhOp (advKeyPows.map fun p => (p.2, p.1)) opkPk) =
      pure (((spks.any fun e => P.pow8 e.2.spkPk == P.pow8 bundle.spkB) ||
          isAdvRegisteredPows advKeyPows (P.pow8 bundle.spkB)) &&
        match bundle.opkB? with
        | none => true
        | some (_, opkPk) =>
            (opks.any fun e => P.pow8 e.2.opkPk == P.pow8 opkPk) ||
              isAdvRegisteredPows advKeyPows (P.pow8 opkPk)) := by
    simp only [simulateQ_bind, simM_anyPow8Spec P impl hPrim, pure_bind]
    cases spks.any fun e => P.pow8 e.2.spkPk == P.pow8 bundle.spkB
    · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
        simM_isAdvRegSpec P impl hPrim, pure_bind]
      cases isAdvRegisteredPows advKeyPows (P.pow8 bundle.spkB)
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]; exact hOpk bundle.opkB?
    · simp only [Bool.true_or, Bool.true_and, ↓reduceIte, Bool.not_true,
        Bool.false_eq_true]
      exact hOpk bundle.opkB?
  simp only [koskBundleOkSpec, isGameSpkSpec, isGameOpkSpec, koskBundleOkPure,
    simulateQ_bind, simM_findHonestPrinSpec P impl hPrim, pure_bind]
  cases (ps.find? fun e => P.pow8 bundle.ikB == P.pow8 e.2.ikAPk).isSome
  · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
      simM_isAdvRegSpec P impl hPrim, pure_bind]
    cases isAdvRegisteredPows advKeyPows (P.pow8 bundle.ikB)
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]; exact hSpk
  · simp only [Bool.true_or, Bool.true_and, ↓reduceIte, Bool.not_true,
      Bool.false_eq_true]
    exact hSpk

theorem simM_checkBundleSigsSpec {m : Type → Type} [Monad m] [LawfulMonad m]
    (P : Primitives) (impl : QueryImpl (unifSpec + SigDdhW) m)
    (hPrim : ∀ (q : PrimQuery) (v : primSpec.Range q), primImpl P q = pure v →
      simulateQ impl (primSigDdhOp q) = pure v)
    (sigPkB spkB spkSig pqspkB pqspkSig : Bytes) :
    simulateQ impl (checkBundleSigsSpec primSigDdhOp sigPkB spkB spkSig pqspkB pqspkSig) =
      pure (P.sigVerify sigPkB (encodeEC spkB) spkSig && P.sigVerify sigPkB (encodeKEM pqspkB) pqspkSig) := by
  simp only [checkBundleSigsSpec, simulateQ_bind, hPrim (.sigVerify ..) _ rfl, pure_bind, simulateQ_pure]

theorem simM_guardDdhSpec {m : Type → Type} [Monad m] [LawfulMonad m]
    (P : Primitives) (impl : QueryImpl (unifSpec + SigDdhW) m)
    (hDdh : ∀ X Y Z, simulateQ impl (ddhOp (X, Y, Z)) = pure (P.isValidDhTriple X Y Z))
    (X Y Z : Bytes) :
    simulateQ impl (guardDdhSpec ddhOp X Y Z) =
      pure (if X.length ≤ 32 ∧ Y.length ≤ 32 ∧ Z.length ≤ 32 then P.isValidDhTriple X Y Z else false) := by
  dsimp only [guardDdhSpec]; split <;> [exact hDdh X Y Z; exact simulateQ_pure impl false]

end
end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.KeyIndEquivLib
