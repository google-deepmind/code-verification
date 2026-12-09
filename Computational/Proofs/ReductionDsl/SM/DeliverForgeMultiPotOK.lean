/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.DeliverForge -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SM.PotOKEngine
import Computational.Proofs.ReductionDsl.Notation
import VCVio.EvalDist.EvalDistEq
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
import VCVio.ProgramLogic.Unary.HoareTriple

/-!
# Per-session `min (2 * q) (q + 2)` FS-AEAD query bounds for multi-session `DeliverForge`

Proves per-session `IsQueryBoundP ... (min (2 * q) (q + 2))` on `redFSAuthDFMultiProg.eval` and
`redFSAuthDFMultiBucketProg.eval`, discharging the `hQ` hypothesis of
`BundlesMultiFs.compileFsMultiDFAtomic_makesAtMostQueries`.-/

namespace Computational.Proofs.ReductionDsl.SM.DeliverForgeMultiPotOK

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl
  (Ty Env Expr Comp CostedReduction GameCodec isGameQuery)
open _root_.CryptoGames.CKA (CKAOp ckaSMQDF ckaHdrTy ckaHdrCtTy)
open _root_.CryptoGames.PRFPRNG (prngSig prngOps)
open _root_.CryptoGames.SM (pGet otherE)
open _root_.CryptoGames.SM.Engine
  (HooksC ConfigEC Policy modeCfgEC cGsTy cRecTy esTy
   esG esH esMk esSetG esSetH
   cGsSt deliverEC injectEC deliverForgeEC implEC implECDF
   vSendC eval_bind eval_bind_ret)
open _root_.CryptoGames.SM.Construction
  (Header PartyState Mode fsaeadMultiHeaderAdDFIface
   fsMultiDFHsTy fsMultiDFVpTy fsMultiDFEsTy fsMultiDFSessBookTy
   fsMultiDFBucketHsTy fsMultiDFBucketEsTy
   fsMultiDFHsBook fsMultiDFHsMk
   fsMultiDFHsGetBookAt fsMultiDFHsSetBookAt fsMultiDFHsSetCache fsMultiDFHsSetTable
   fsMultiDFHsSetSessions fsMultiDFHsSetLfWin
   lookupMultiDFFC regSessMultiDFE regSessOptMultiDFE rootFSMultiDFC
   fsMultiDFStartSendC fsMultiDFStartRecvC
   fsMultiDFFsSendC fsMultiDFFsRecvC fsMultiDFCommitC fsMultiDFRevealC
   hooksFSMultiDFC initFSMultiDFEStateC_queries
   redFSAuthDFMultiProg redFSAuthDFMultiProg_totalQueries rangeListC_multiDF_queries
   fsMultiDFBucketHsBook fsMultiDFBucketHsMk
   fsMultiDFBucketHsGetBookAt fsMultiDFBucketHsSetBookAt fsMultiDFBucketHsSetCache
   fsMultiDFBucketHsSetTableAt fsMultiDFBucketHsSetSessionsAt fsMultiDFBucketHsSetLfWin
   lookupMultiDFBucketFC regSessMultiDFBucketE regSessOptMultiDFBucketE rootFSMultiDFBucketC
   fsMultiDFBucketStartSendC fsMultiDFBucketStartRecvC
   fsMultiDFBucketFsSendC fsMultiDFBucketFsRecvC fsMultiDFBucketCommitC fsMultiDFBucketRevealC
   hooksFSMultiDFBucketC initFSMultiDFBucketEStateC_queries
   redFSAuthDFMultiBucketProg redFSAuthDFMultiBucketProg_totalQueries)
open Computational.Proofs.ReductionDsl.SM.PotOKEngine
  (PotOKInv potInv_ret potInv_ite potInv_caseOpt potInv_caseSum potInv_comp_const
   isQueryBoundP_min fwdU_inl_zero costedReduction_potOKInv_isQueryBoundP
   esHPot HooksTrivHPotSpec vSendC_triv_potOKInv commitEC_hPot_potOKInv
   deliverEC_hPot_potOKInv injectEC_hPot_potOKInv implEC_hPot_potOKInv)

section MultiDFPotOK

variable
  {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local syntax:max "cka!" ident : term
local syntax:max "ckas!" ident : term
local macro_rules
  | `(cka! $f) => `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE))
  | `(ckas! $f) => `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK))

local notation "SP" => prngSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "IIM" =>
  fsaeadMultiHeaderAdDFIface KC Γ CCoins T I KR RSt K SS RS M E
    sampKR sampKC sampCCoins sampI sampK
local notation "mVpTy" => fsMultiDFVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mHsTy" => fsMultiDFHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mBookTy" => fsMultiDFSessBookTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mbHsTy" => fsMultiDFBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E

private abbrev sessPred (j : ℕ) :
    (unifSpec + OracleSpec.sigma
      (fun _ : ℕ => CryptoGames.FSAEAD.spec SS RS (Header T) M E)).Domain → Prop :=
  fun t => (match t with | .inl _ => false | .inr ⟨s, _⟩ => decide (s = j)) = true

private theorem multiIface_fwdU_zero (j n : ℕ) :
    ((IIM).fwdU n).IsQueryBoundP (sessPred (SS := SS) (RS := RS) (T := T) (M := M) (E := E) j) 0 :=
  fwdU_inl_zero (fun _ => by simp [sessPred]) n

private theorem potInvMultiFS_zero {Γ' : List (Ty SP)} {τ : Ty SP}
    (j : ℕ) (c : Comp OO IIM Γ' τ) (ρ : Env Γ') {B : τ.denote → ℕ} (n : ℕ)
    (hB : ∀ a, B a ≤ n) (hq : c.queries (fun _ => 1) (fun _ => 0) = 0) :
    PotOKInv (sessPred j) (fun _ => True) B (c.eval ρ) n :=
  potInv_comp_const (multiIface_fwdU_zero j) c ρ n n hB (by omega)

private theorem potInvMultiFS_query (j : ℕ) (g : (IIM).Tag) {Γ' : List (Ty SP)}
    (argE : Expr OO Γ' ((IIM).dom g)) (ρ : Env Γ') (r n : ℕ)
    (hn : (if (argE.eval ρ).1 = j then 1 else 0) + r ≤ n) :
    PotOKInv (sessPred j) (fun _ => True) (fun _ => r)
      ((Comp.query (I := IIM) g argE).eval ρ) n := by
  refine ⟨fun k hk => ?_⟩
  have hQ : ((Comp.query (I := IIM) g argE).eval ρ).IsQueryBoundP (sessPred j)
      (if (argE.eval ρ).1 = j then 1 else 0) := by
    simp only [Comp.eval, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    cases g <;> by_cases h : (argE.eval ρ).1 = j <;> simp [sessPred, h]
  exact (isQueryBoundP_bind hQ (fun a _ => hk a trivial)).mono hn

private theorem deliverForgeEC_gen_potOKInv {j : ℕ} {hsT : Ty SP}
    {H : HooksC OO IIM (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    {hPot : hsT.denote → ℕ} (hH : HooksTrivHPotSpec (sessPred j) H hPot)
    (L Δ qep : ℕ) (cfg : ConfigEC OO) {Γ' : List (Ty SP)}
    (esE : Expr OO Γ' (esTy mVpTy hsT))
    (argE : Expr OO Γ' (.prod .bool (.prod hdrCtTy hdrCtTy))) (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun x => m + esHPot hPot x.2)
      ((deliverForgeEC H L Δ qep cfg esE argE).eval ρ) (1 + m + esHPot hPot (esE.eval ρ)) := by
  unfold deliverForgeEC; rw [eval_bind_ret]
  refine potInv_ite (fun _ => potInv_ret trivial (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega)) (fun _ => ?_)
  refine potInv_caseOpt (fun _ => potInv_ret trivial (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega)) (fun r1 _ => ?_)
  refine potInv_ite (fun _ => potInv_ret trivial (by simp only [Expr.eval, Expr.v1, Env.get_cons_succ, Env.get_cons_zero]; omega)) (fun _ => ?_)
  rw [eval_bind]
  have hRecv := hH.toEngine.vRecvC_pot (esH (.fst (Expr.v1 (O := OO)))) (esG (.fst .v1))
    (.fst (.snd .v1)) (pGet (cGsSt (esG (.fst .v1))) (.fst (.snd .v1))) (.snd (.snd (.snd .v1))) .none
    (.cons r1 (.cons (esE.eval ρ, argE.eval ρ) ρ)) m trivial
  simp only [esH, Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hRecv
  refine PotOKInv.bindPot hRecv (fun recvOut _ => ?_)
  refine potInv_caseOpt
    (fun _ => potInv_ret trivial (by simp [esHPot, esMk, Expr.eval, Expr.v0]))
    (fun resIn _ => potInv_caseOpt
      (fun _ => potInv_ret trivial (by simp [esHPot, esSetH, esMk, Expr.eval, Expr.v0, Expr.v1]))
      (fun tup _ => potInv_ite
        (fun _ => potInv_ret trivial (by simp [esHPot, esSetH, esMk, Expr.eval, Expr.v0, Expr.v2]))
        (fun _ => potInv_ite (fun _ => ?_)
          (fun _ => potInv_ret trivial (by simp [esHPot, esSetG, esSetH, esMk, esH, Expr.eval, Expr.v0, Expr.v2])))))
  rw [eval_bind]
  have hCom := commitEC_hPot_potOKInv hH.toEngine L (esSetH (.fst (Expr.v4 (O := OO))) (.snd .v2))
    (esG (.fst .v4)) (.fst (.snd .v4)) (pGet (cGsSt (esG (.fst .v4))) (.fst (.snd .v4)))
    (.fst .v0) (.pair (otherE (.fst (.snd .v4))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
    (.cons tup (.cons resIn (.cons recvOut (.cons r1 (.cons (esE.eval ρ, argE.eval ρ) ρ))))) m
    ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ trivial
  simp only [esHPot, esSetH, esMk, Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ] at hCom
  refine PotOKInv.bindPot hCom (fun _ _ => ?_)
  exact potInv_caseOpt
    (fun _ => potInv_ret trivial (by simp [esHPot, Expr.eval, Expr.v0]))
    (fun _ _ => potInv_ret trivial (by simp [esHPot, esSetG, esMk, esH, Expr.eval, Expr.v0, Expr.v1]))

private theorem implECDF_gen_potOKInv {j : ℕ} {hsT : Ty SP}
    {H : HooksC OO IIM (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    {hPot : hsT.denote → ℕ} (hH : HooksTrivHPotSpec (sessPred j) H hPot)
    (L Δ qep maxSkip : ℕ) (cfg : ConfigEC OO) (π : Policy) {Γ' : List (Ty SP)}
    (esE : Expr OO Γ' (esTy mVpTy hsT))
    (qE : Expr OO Γ' (ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E)) (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun x => m + esHPot hPot x.2)
      ((implECDF H L Δ qep maxSkip cfg π esE qE).eval ρ) (1 + m + esHPot hPot (esE.eval ρ)) := by
  unfold implECDF; rw [eval_bind_ret]
  refine potInv_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
  · rw [eval_bind]; exact PotOKInv.bindPot
      ((implEC_hPot_potOKInv hH.toEngine L Δ qep maxSkip cfg π (.fst (Expr.v1 (O := OO))) .v0 _ m ⟨trivial, trivial⟩).imp
        (fun _ _ => trivial) (fun _ _ => le_rfl))
      (fun _ _ => potInv_ret trivial (by simp [Expr.eval, Expr.v0]))
  · rw [eval_bind]; exact PotOKInv.bindPot
      (deliverForgeEC_gen_potOKInv hH L Δ qep cfg (.fst (Expr.v1 (O := OO))) .v0 _ m)
      (fun _ _ => potInv_ret trivial (by simp [Expr.eval, Expr.v0]))

private theorem costedReduction_multi_isQueryBoundP
    {κ : Type} {G : OracleSpec.{0, 0} κ} {C : GameCodec SP G}
    (j : ℕ) (R : CostedReduction OO IIM G C .unit .unit .bool .bool)
    (pot : R.σ.denote → ℕ) (q : ℕ) (A : OracleComp (unifSpec + G) Bool)
    (hA' : A.IsQueryBoundP (isGameQuery (G := G)) q)
    (hTot : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ q * 2)
    (hInit : PotOKInv (sessPred j) (fun _ : (Ty.prod .unit R.σ : Ty SP).denote => True)
      (fun as : (Ty.prod .unit R.σ : Ty SP).denote => q + pot as.2)
      (R.init.eval (Env.cons (t := .unit) () .nil)) (q + 2))
    (hStep : ∀ (m : ℕ) qv sv, PotOKInv (sessPred j) (fun _ => True) (fun x => m + pot x.2)
      (R.handle.eval (.cons sv (.cons qv .nil))) (1 + m + pot sv))
    (hFin : R.finish.queries (fun _ => 1) (fun _ => 0) = 0) :
    (R.eval (fun _ => A) ()).IsQueryBoundP (sessPred j) (min (2 * q) (q + 2)) :=
  isQueryBoundP_min
    ((CostedReduction.queryBound_eval R (sessPred j) (fun _ => 1) (fun _ => 0)
      (fun _ _ _ => Nat.le_refl 1) (multiIface_fwdU_zero j) (fun _ => A) q (fun _ => hA') ()).mono (by omega))
    (costedReduction_potOKInv_isQueryBoundP (multiIface_fwdU_zero j) R (fun _ => True) pot q 2 A hA'
      hInit (fun m qv sv _ => hStep m qv sv) hFin)

private def bkPot (j : ℕ) (bk : ℕ → Option ((mBookTy).denote)) : ℕ :=
  match bk j with | none => 1 | some b => if b.1 then 0 else 1

private abbrev mHPot (j : ℕ) (h : (mHsTy).denote) : ℕ := bkPot j h.2.2.2.1
private abbrev mbHPot (j : ℕ) (h : (mbHsTy).denote) : ℕ := bkPot j h.2.2.2.1

private theorem bkPot_le_one (j : ℕ) (bk : ℕ → Option ((mBookTy).denote)) : bkPot j bk ≤ 1 := by
  unfold bkPot; cases bk j with | none => exact Nat.le_refl 1 | some b => dsimp only; cases b.1 <;> decide

private theorem bkPot_eq_one_of_get_false (j : ℕ) (bk : ℕ → Option ((mBookTy).denote))
    (hf : ((match bk j with | none => (false, (0, [])) | some b => b : (mBookTy).denote)).1 = false) :
    bkPot j bk = 1 := by
  unfold bkPot; cases h : bk j with | none => rfl | some b => simp [h] at hf; simp [hf]

private theorem ite_eq_proj_book {α β γ δ ε ζ : Type} {c : Prop} [Decidable c]
    (x y : α × β × γ × δ × ε × ζ) {z : ε} (hx : x.2.2.2.2.1 = z) (hy : y.2.2.2.2.1 = z) :
    (if c then x else y).2.2.2.2.1 = z := by
  by_cases hc : c <;> simp [hc, hx, hy]

private theorem regSessMultiDFE_book (L : ℕ) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mHsTy) (ikE : Expr OO Γ' (.base .i)) (ρ : Env Γ') :
    ((cka! regSessMultiDFE L hE ikE).eval ρ).2.2.2.2.1 = (hE.eval ρ).2.2.2.1 := by
  simp only [regSessMultiDFE, fsMultiDFHsSetSessions, fsMultiDFHsMk, fsMultiDFHsBook,
    Expr.eval, Expr.v0, Env.get_cons_zero]
  exact ite_eq_proj_book _ _ rfl rfl

private theorem regSessOptMultiDFE_book (L : ℕ) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mHsTy) (sidE : Expr OO Γ' (.opt (.base .i))) (ρ : Env Γ') :
    ((cka! regSessOptMultiDFE L hE sidE).eval ρ).2.2.2.2.1 = (hE.eval ρ).2.2.2.1 := by
  simp only [regSessOptMultiDFE, Expr.eval, Expr.v0, Env.get_cons_zero]
  cases h : sidE.eval ρ with
  | none => rfl
  | some ik =>
    have hSub := regSessMultiDFE_book L (.fst (Expr.v1 (O := OO))) .v0 (.cons ik (.cons ((hE.pair sidE).eval ρ) ρ))
    simpa [Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, h] using hSub

private theorem lookupMultiDFFC_potOKInv (j L : ℕ) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mHsTy) (ikE : Expr OO Γ' (.base .i)) (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun res => m + mHPot j res.2)
      ((ckas! lookupMultiDFFC L hE ikE).eval ρ) (m + mHPot j (hE.eval ρ)) := by
  unfold lookupMultiDFFC; rw [eval_bind_ret]
  refine potInv_caseOpt (fun _ => ?_) (fun _ _ => potInv_ret trivial (by simp [mHPot, Expr.eval, Expr.v1]))
  rw [eval_bind]
  exact PotOKInv.bindPot (potInvMultiFS_zero j _ _ (m + mHPot j (hE.eval ρ)) (fun _ => Nat.le_refl _) rfl)
    (fun _ _ => potInv_ret trivial (by simp [mHPot, fsMultiDFHsSetTable, fsMultiDFHsMk, fsMultiDFHsBook, Expr.eval, Expr.v1]))

private theorem rootFSMultiDFC_potOKInv (j L : ℕ) (mo : Mode) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mHsTy) (tE : Expr OO Γ' .nat)
    (ikE : Expr OO Γ' (.base .i)) (σE : Expr OO Γ' (.base .sig)) (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun res => m + mHPot j res.2)
      ((ckas! rootFSMultiDFC L mo hE tE ikE σE).eval ρ) (m + mHPot j (hE.eval ρ)) := by
  unfold rootFSMultiDFC; rw [eval_bind_ret]
  refine potInv_ite (fun _ => potInv_ret trivial (by simp [mHPot, Expr.eval, Expr.v0]))
    (fun _ => potInv_ite (fun _ => potInv_ite (fun _ => ?_) (fun _ => ?_))
      (fun _ => potInv_ite (fun _ => ?_) (fun _ => potInv_ret trivial (by simp [mHPot, Expr.eval, Expr.v0]))))
  · rw [eval_bind]
    refine PotOKInv.bindPot (potInvMultiFS_zero j _ _ (m + mHPot j (hE.eval ρ)) (fun _ => Nat.le_refl _) rfl) (fun _ _ => ?_)
    rw [eval_bind]
    exact PotOKInv.bindPot (potInvMultiFS_zero j _ _ (m + mHPot j (hE.eval ρ)) (fun _ => Nat.le_refl _) rfl)
      (fun _ _ => potInv_ret trivial (by simp [mHPot, Expr.eval, Expr.v2]))
  · rw [eval_bind]
    have hL := ckas! lookupMultiDFFC_potOKInv j L (.fst (Expr.v0 (O := OO))) (.fst (.snd (.snd .v0)))
      (.cons ((hE.pair (tE.pair (ikE.pair σE))).eval ρ) ρ) m
    simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hL
    exact PotOKInv.bindPot hL (fun _ _ => potInv_ret trivial (by simp [mHPot, Expr.eval, Expr.v0]))
  · rw [eval_bind]
    exact PotOKInv.bindPot (potInvMultiFS_zero j _ _ (m + mHPot j (hE.eval ρ)) (fun _ => Nat.le_refl _) rfl)
      (fun _ _ => potInv_ret trivial (by simp [mHPot, Expr.eval, Expr.v1]))

private theorem fsMultiDFFsSendC_potOKInv (j Δcka : ℕ) (la : Bool) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mHsTy) (ctxE : Expr OO Γ' (cGsTy mVpTy)) (pE : Expr OO Γ' .bool)
    (tE : Expr OO Γ' .nat) (ssvE : Expr OO Γ' (.sum (.base .ss) .nat)) (hdrE : Expr OO Γ' hdrTy)
    (mE : Expr OO Γ' (.base .msg)) (pairE : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun res => m + mHPot j res.2)
      ((ckas! fsMultiDFFsSendC Δcka la hE ctxE pE tE ssvE hdrE mE pairE).eval ρ)
      (1 + m + mHPot j (hE.eval ρ)) := by
  unfold fsMultiDFFsSendC; rw [eval_bind_ret]
  refine potInv_caseSum
    (fun _ _ => potInv_ret trivial (by simp only [mHPot, Expr.eval, Expr.v1, Env.get_cons_succ, Env.get_cons_zero]; omega))
    (fun sIdx _ => ?_)
  rw [eval_bind]
  refine PotOKInv.bindPot (Inv₁ := fun _ => True)
    (B₁ := fun oh => (if oh.1 then 1 else 0) + m + mHPot j oh.2) ?_ (fun oh _ => ?_)
  · refine potInv_ite (fun hCond => potInv_ite (fun _ => potInv_ret trivial (by simp [mHPot, Expr.eval, Expr.v1])) (fun _ => ?_))
      (fun _ => potInv_ret trivial (by simp [mHPot, Expr.eval, Expr.v1]))
    rw [eval_bind]
    have hCorrF : ((match (hE.eval ρ).2.2.2.1 sIdx with | none => (false, (0, [])) | some b => b : (mBookTy).denote)).1 = false := by
      simp only [fsMultiDFHsGetBookAt, fsMultiDFHsBook, Expr.eval, Expr.v0, Expr.v1,
        Env.get_cons_zero, Env.get_cons_succ, Bool.and_eq_true, Bool.not_eq_true'] at hCond
      cases hB : (hE.eval ρ).2.2.2.1 sIdx <;> simp [hB] at hCond ⊢; exact hCond.2
    refine PotOKInv.bindPot
      (potInvMultiFS_query j _ _ _ ((if sIdx = j then 0 else 1) + m + mHPot j (hE.eval ρ))
        (1 + m + mHPot j (hE.eval ρ)) (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; split <;> omega))
      (fun _ _ => potInv_caseOpt (fun _ => potInv_ret trivial (by simp [mHPot, Expr.eval, Expr.v2])) (fun _ _ => ?_))
    refine potInv_ret trivial ?_
    simp only [mHPot, fsMultiDFHsSetBookAt, fsMultiDFHsMk, fsMultiDFHsBook, fsMultiDFHsGetBookAt,
      Expr.eval, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]
    by_cases hsj : sIdx = j
    · subst hsj; rw [bkPot_eq_one_of_get_false sIdx _ hCorrF]; unfold bkPot; simp; omega
    · have hjs : j ≠ sIdx := Ne.symm hsj; unfold bkPot; simp [hsj, hjs]
  · refine potInv_ite
      (fun hNotOk => potInv_ret trivial (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hNotOk ⊢; cases oh.1 <;> simp_all))
      (fun hOk => ?_)
    have hOkT : oh.1 = true := by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hOk; cases h : oh.1 <;> simp_all
    simp only [hOkT, ↓reduceIte]; rw [eval_bind]
    refine PotOKInv.bindPot (Inv₁ := fun _ => True) (B₁ := fun _ => m + mHPot j oh.2)
      (potInv_caseOpt (fun _ => ckas! potInvMultiFS_query j .tr _ _ _ _ (by split <;> omega))
        (fun _ _ => ckas! potInvMultiFS_query j .ch _ _ _ _ (by split <;> omega)))
      (fun _ _ => potInv_caseOpt (fun _ => potInv_ret trivial (by simp [mHPot, Expr.eval, Expr.v1])) (fun _ _ => ?_))
    refine potInv_ret trivial ?_
    simp only [mHPot, fsMultiDFHsSetBookAt, fsMultiDFHsMk, fsMultiDFHsBook, fsMultiDFHsGetBookAt,
      Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]
    unfold bkPot; dsimp only; by_cases hsj : j = sIdx
    · subst hsj; cases oh.2.2.2.2.1 j <;> simp
    · simp [hsj]

private theorem fsMultiDFFsRecvC_potOKInv (j L B : ℕ) (la : Bool) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mHsTy) (ctxE : Expr OO Γ' (cGsTy mVpTy)) (pE : Expr OO Γ' .bool)
    (tE : Expr OO Γ' .nat) (rsvE : Expr OO Γ' (.sum (.base .rs) .nat))
    (hdrE : Expr OO Γ' hdrTy) (eE : Expr OO Γ' (.base .ct)) (recE : Expr OO Γ' (.opt cRecTy))
    (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun res => m + mHPot j res.2)
      ((ckas! fsMultiDFFsRecvC L B la hE ctxE pE tE rsvE hdrE eE recE).eval ρ)
      (1 + m + mHPot j (hE.eval ρ)) := by
  unfold fsMultiDFFsRecvC; rw [eval_bind_ret]
  refine potInv_caseSum
    (fun _ _ => potInv_caseOpt
      (fun _ => potInv_ret trivial (by simp only [mHPot, Expr.eval, Expr.v1, Env.get_cons_succ, Env.get_cons_zero]; omega))
      (fun _ _ => potInv_ret trivial (by simp only [mHPot, Expr.eval, Expr.v2, Env.get_cons_succ, Env.get_cons_zero]; omega)))
    (fun sIdx _ => ?_)
  rw [eval_bind]
  refine PotOKInv.bindPot (Inv₁ := fun _ => True) (B₁ := fun _ => m + mHPot j (hE.eval ρ))
    (potInv_caseOpt (fun _ => potInvMultiFS_query j _ _ _ _ _ (by split <;> omega))
      (fun _ _ => ckas! potInvMultiFS_query j .dl _ _ _ _ (by split <;> omega)))
    (fun _ _ => potInv_caseOpt (fun _ => potInv_ret trivial (by simp [mHPot, Expr.eval, Expr.v2]))
      (fun _ _ => potInv_caseSum (fun _ _ => potInv_ret trivial (by simp [mHPot, Expr.eval, Expr.v4]))
        (fun _ _ => potInv_ite
          (fun _ => potInv_ret trivial (by simp [mHPot, fsMultiDFHsSetLfWin, fsMultiDFHsMk, fsMultiDFHsBook, Expr.eval, Expr.v4]))
          (fun _ => ?_))))
  refine potInv_ret trivial ?_
  simp only [mHPot, fsMultiDFHsSetBookAt, fsMultiDFHsMk, fsMultiDFHsBook, fsMultiDFHsGetBookAt,
    Expr.eval, Expr.v0, Expr.v3, Expr.v4, Env.get_cons_zero, Env.get_cons_succ]
  unfold bkPot; dsimp only; by_cases hsj : j = sIdx
  · subst hsj; cases (hE.eval ρ).2.2.2.1 j <;> simp
  · simp [hsj]

private theorem fsMultiDFRevealC_potOKInv (j L : ℕ) (mo : Mode) (la : Bool) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mHsTy) (ctxE : Expr OO Γ' (cGsTy mVpTy))
    (pE : Expr OO Γ' .bool) (vpE : Expr OO Γ' mVpTy) (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun res => m + mHPot j res.2)
      ((ckas! fsMultiDFRevealC L mo la hE ctxE pE vpE).eval ρ) (1 + m + mHPot j (hE.eval ρ)) := by
  unfold fsMultiDFRevealC; rw [eval_bind_ret, eval_bind]
  refine PotOKInv.bindPot (Inv₁ := fun _ => True) (B₁ := fun sh => m + mHPot j sh.2) ?_ (fun sh _ => ?_)
  · refine potInv_caseOpt
      (fun _ => potInv_ret trivial (by simp only [mHPot, Expr.eval, Expr.v0, Env.get_cons_zero]; omega))
      (fun _ _ => potInv_caseSum
        (fun _ _ => potInv_ret trivial (by simp only [mHPot, Expr.eval, Expr.v2, Env.get_cons_succ, Env.get_cons_zero]; omega))
        (fun sIdx _ => potInv_ite
          (fun _ => potInv_ret trivial (by simp only [mHPot, Expr.eval, Expr.v2, Env.get_cons_succ, Env.get_cons_zero]; omega))
          (fun _ => ?_)))
    rw [eval_bind]
    refine PotOKInv.bindPot (potInvMultiFS_query j _ _ _ (m + mHPot j (hE.eval ρ)) (1 + m + mHPot j (hE.eval ρ)) (by split <;> omega))
      (fun _ _ => potInv_caseOpt (fun _ => potInv_ret trivial (by simp [mHPot, Expr.eval, Expr.v3])) (fun _ _ => ?_))
    refine potInv_ret trivial ?_
    simp only [mHPot, fsMultiDFHsSetBookAt, fsMultiDFHsMk, fsMultiDFHsBook, Expr.eval, Expr.v2, Expr.v4, Env.get_cons_zero, Env.get_cons_succ]
    unfold bkPot; dsimp only; by_cases hsj : j = sIdx <;> simp [hsj]
  · refine potInv_caseOpt (fun _ => potInv_ret trivial (by simp [mHPot, Expr.eval, Expr.v0]))
      (fun _ _ => potInv_ite (fun _ => potInv_ret trivial (by simp [mHPot, Expr.eval, Expr.v1])) (fun _ => ?_))
    rw [eval_bind]
    exact PotOKInv.bindPot
      (potInvMultiFS_zero j _ _ (m + mHPot j sh.2) (fun _ => Nat.le_refl _) (rangeListC_multiDF_queries L (fun _ => 1)))
      (fun _ _ => potInv_ret trivial (by simp [mHPot, Expr.eval, Expr.v2]))

private theorem hooksFSMultiDFC_potSpec (j L B Δcka : ℕ) (mo : Mode) (la : Bool) :
    HooksTrivHPotSpec (sessPred j) (ckas! hooksFSMultiDFC L B Δcka mo la) (mHPot j) where
  startSend hE _ _ tE γE σE rE ρ m := by
    unfold hooksFSMultiDFC fsMultiDFStartSendC; dsimp only; rw [eval_bind_ret, eval_bind]
    refine PotOKInv.bindPot
      (potInv_caseOpt (fun _ => potInvMultiFS_zero j _ _ (m + mHPot j (hE.eval ρ)) (fun _ => Nat.le_refl _) rfl)
        (fun _ _ => potInv_ret trivial (Nat.le_refl _))) (fun coins _ => ?_)
    rw [eval_bind]
    have hR := ckas! rootFSMultiDFC_potOKInv j L mo (.fst (Expr.v1 (O := OO))) (.fst (.snd .v1))
      (.snd (.snd (Expr.op (O := OO) CKAOp.ckaSend (.pair (.fst (.snd (.snd .v1))) .v0))))
      (.fst (.snd (.snd (.snd .v1)))) (.cons coins (.cons ((hE.pair (tE.pair (γE.pair (σE.pair rE)))).eval ρ) ρ)) m
    simp only [Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hR
    refine PotOKInv.bindPot hR (fun rOut _ => potInv_ret trivial ?_)
    have hReg := regSessOptMultiDFE_book L (.snd (Expr.v0 (O := OO))) (.snd (.snd (.fst .v0)))
      (.cons rOut (.cons coins (.cons ((hE.pair (tE.pair (γE.pair (σE.pair rE)))).eval ρ) ρ)))
    dsimp only [mHPot, fsMultiDFHsSetCache, fsMultiDFHsMk, fsMultiDFHsBook, Expr.eval, Expr.v0, Env.get_cons_zero] at hReg ⊢
    rw [hReg]
  startRecv hE _ _ tE γE σE tnE ρ m := by
    unfold hooksFSMultiDFC fsMultiDFStartRecvC; dsimp only; rw [eval_bind_ret]
    refine potInv_caseOpt
      (fun _ => potInv_ite (fun _ => potInv_ite (fun _ => potInv_ret trivial (by simp [mHPot, Expr.eval, Expr.v0])) (fun _ => ?_))
        (fun _ => potInv_ret trivial (by simp [mHPot, Expr.eval, Expr.v0])))
      (fun _ _ => potInv_ret trivial (by simp [mHPot, Expr.eval, Expr.v1]))
    rw [eval_bind]
    have hL := ckas! lookupMultiDFFC_potOKInv j L (.fst (Expr.v0 (O := OO)))
      (.snd (Expr.op (O := OO) CKAOp.ckaReceive (.pair (.fst (.snd (.snd .v0))) (.snd (.snd (.snd (.snd .v0)))))))
      (.cons ((hE.pair (tE.pair (γE.pair (σE.pair tnE)))).eval ρ) ρ) m
    simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hL
    refine PotOKInv.bindPot hL (fun lOut _ => potInv_ret trivial ?_)
    have hReg := regSessMultiDFE_book L (.snd (Expr.v0 (O := OO)))
      (.snd (Expr.op (O := OO) CKAOp.ckaReceive (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1)))))))
      (.cons lOut (.cons ((hE.pair (tE.pair (γE.pair (σE.pair tnE)))).eval ρ) ρ))
    dsimp only [mHPot, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hReg ⊢
    rw [hReg]
  fsSend := fsMultiDFFsSendC_potOKInv j Δcka la
  fsRecv := fsMultiDFFsRecvC_potOKInv j L B la
  commit _ _ _ _ _ _ _ := by unfold hooksFSMultiDFC fsMultiDFCommitC; dsimp only; exact potInv_ret trivial (Nat.le_refl _)
  reveal := fsMultiDFRevealC_potOKInv j L mo la

/-- Per-session `min (2 * q) (q + 2)` FS-AEAD query bound for `redFSAuthDFMultiProg`. -/
theorem redFSAuthDFMultiProg_sess_isQueryBoundP
    (L B Δcka qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (t j q : ℕ)
    (A : OracleComp (unifSpec + _root_.CryptoGames.SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)) Bool)
    (hA : A.IsQueryBoundP (· matches .inr _) q) :
    ((ckas! redFSAuthDFMultiProg L B Δcka qep maxSkip la tL t).eval (fun _ => A) ()).IsQueryBoundP
      (fun x => (match x with | .inl _ => false | .inr ⟨s, _⟩ => decide (s = j)) = true)
      (min (2 * q) (q + 2)) := by
  refine costedReduction_multi_isQueryBoundP j _ (esHPot (mHPot j)) q A
    (hA.of_imp (fun x hx => by cases x <;> [cases hx; rfl]))
    (redFSAuthDFMultiProg_totalQueries L B Δcka qep maxSkip la tL t q) ?_ ?_
    (by simp [redFSAuthDFMultiProg, Comp.queries])
  · refine potInvMultiFS_zero j _ _ (q + 2) (fun as => ?_)
      (by simp [redFSAuthDFMultiProg, Comp.queries, initFSMultiDFEStateC_queries])
    have h1 := bkPot_le_one j as.2.2.1.2.2.2.1; dsimp only [esHPot, mHPot]; omega
  · intro m qv sv
    exact implECDF_gen_potOKInv (hooksFSMultiDFC_potSpec j L B Δcka ⟨true, tL, t⟩ la)
      L (2 + Δcka) qep maxSkip (modeCfgEC OO ⟨true, tL, t⟩) (⟨true, tL, t⟩ : Mode).policy
      .v0 .v1 (.cons sv (.cons qv .nil)) m

private theorem regSessMultiDFBucketE_book (L : ℕ) (tL : Option ℕ) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mbHsTy) (tE : Expr OO Γ' .nat) (ikE : Expr OO Γ' (.base .i)) (ρ : Env Γ') :
    ((cka! regSessMultiDFBucketE L tL hE tE ikE).eval ρ).2.2.2.2.1 = (hE.eval ρ).2.2.2.1 := by
  simp only [regSessMultiDFBucketE, fsMultiDFBucketHsSetSessionsAt, fsMultiDFBucketHsMk,
    fsMultiDFBucketHsBook, Expr.eval, Expr.v0, Env.get_cons_zero]
  exact ite_eq_proj_book _ _ rfl rfl

private theorem regSessOptMultiDFBucketE_book (L : ℕ) (tL : Option ℕ) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mbHsTy) (tE : Expr OO Γ' .nat) (sidE : Expr OO Γ' (.opt (.base .i))) (ρ : Env Γ') :
    ((cka! regSessOptMultiDFBucketE L tL hE tE sidE).eval ρ).2.2.2.2.1 = (hE.eval ρ).2.2.2.1 := by
  simp only [regSessOptMultiDFBucketE, Expr.eval, Expr.v0, Env.get_cons_zero]
  cases h : sidE.eval ρ with
  | none => rfl
  | some ik =>
    have hSub := regSessMultiDFBucketE_book L tL (.fst (Expr.v1 (O := OO))) (.fst (.snd .v1)) .v0
      (.cons ik (.cons ((hE.pair (tE.pair sidE)).eval ρ) ρ))
    simpa [Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, h] using hSub

private theorem lookupMultiDFBucketFC_potOKInv (j L : ℕ) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mbHsTy) (tE : Expr OO Γ' .nat) (ikE : Expr OO Γ' (.base .i)) (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun res => m + mbHPot j res.2)
      ((ckas! lookupMultiDFBucketFC L hE tE ikE).eval ρ) (m + mbHPot j (hE.eval ρ)) := by
  unfold lookupMultiDFBucketFC; rw [eval_bind_ret]
  refine potInv_caseOpt (fun _ => ?_) (fun _ _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v1]))
  rw [eval_bind]
  exact PotOKInv.bindPot (potInvMultiFS_zero j _ _ (m + mbHPot j (hE.eval ρ)) (fun _ => Nat.le_refl _) rfl)
    (fun _ _ => potInv_ret trivial (by simp [mbHPot, fsMultiDFBucketHsSetTableAt, fsMultiDFBucketHsMk, fsMultiDFBucketHsBook, Expr.eval, Expr.v1]))

private theorem rootFSMultiDFBucketC_potOKInv (j L Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    {Γ' : List (Ty SP)} (hE : Expr OO Γ' mbHsTy) (tE : Expr OO Γ' .nat)
    (ikE : Expr OO Γ' (.base .i)) (σE : Expr OO Γ' (.base .sig)) (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun res => m + mbHPot j res.2)
      ((ckas! rootFSMultiDFBucketC L Δbucket qep tL par hE tE ikE σE).eval ρ) (m + mbHPot j (hE.eval ρ)) := by
  unfold rootFSMultiDFBucketC; rw [eval_bind_ret]
  refine potInv_ite (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v0]))
    (fun _ => potInv_ite (fun _ => potInv_ite (fun _ => ?_) (fun _ => ?_))
      (fun _ => potInv_ite (fun _ => ?_)
        (fun _ => potInv_ite (fun _ => ?_) (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v0])))))
  · rw [eval_bind]
    refine PotOKInv.bindPot (potInvMultiFS_zero j _ _ (m + mbHPot j (hE.eval ρ)) (fun _ => Nat.le_refl _) rfl) (fun _ _ => ?_)
    rw [eval_bind]
    exact PotOKInv.bindPot (potInvMultiFS_zero j _ _ (m + mbHPot j (hE.eval ρ)) (fun _ => Nat.le_refl _) rfl)
      (fun _ _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v2]))
  · rw [eval_bind]
    have hL := ckas! lookupMultiDFBucketFC_potOKInv j L (.fst (Expr.v0 (O := OO))) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
      (.cons ((hE.pair (tE.pair (ikE.pair σE))).eval ρ) ρ) m
    simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hL
    exact PotOKInv.bindPot hL (fun _ _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v0]))
  · rw [eval_bind]
    refine PotOKInv.bindPot (potInvMultiFS_zero j _ _ (m + mbHPot j (hE.eval ρ)) (fun _ => Nat.le_refl _) rfl) (fun _ _ => ?_)
    rw [eval_bind]
    exact PotOKInv.bindPot (potInvMultiFS_zero j _ _ (m + mbHPot j (hE.eval ρ)) (fun _ => Nat.le_refl _) rfl)
      (fun _ _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v2]))
  · rw [eval_bind]
    have hL := ckas! lookupMultiDFBucketFC_potOKInv j L (.fst (Expr.v0 (O := OO))) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
      (.cons ((hE.pair (tE.pair (ikE.pair σE))).eval ρ) ρ) m
    simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hL
    exact PotOKInv.bindPot hL (fun _ _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v0]))

private theorem fsMultiDFBucketFsSendC_potOKInv (j Δcka : ℕ) (la : Bool) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mbHsTy) (ctxE : Expr OO Γ' (cGsTy mVpTy)) (pE : Expr OO Γ' .bool)
    (tE : Expr OO Γ' .nat) (ssvE : Expr OO Γ' (.sum (.base .ss) .nat)) (hdrE : Expr OO Γ' hdrTy)
    (mE : Expr OO Γ' (.base .msg)) (pairE : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun res => m + mbHPot j res.2)
      ((ckas! fsMultiDFBucketFsSendC Δcka la hE ctxE pE tE ssvE hdrE mE pairE).eval ρ)
      (1 + m + mbHPot j (hE.eval ρ)) := by
  unfold fsMultiDFBucketFsSendC; rw [eval_bind_ret]
  refine potInv_caseSum
    (fun _ _ => potInv_ret trivial (by simp only [mbHPot, Expr.eval, Expr.v1, Env.get_cons_succ, Env.get_cons_zero]; omega))
    (fun sIdx _ => ?_)
  rw [eval_bind]
  refine PotOKInv.bindPot (Inv₁ := fun _ => True)
    (B₁ := fun oh => (if oh.1 then 1 else 0) + m + mbHPot j oh.2) ?_ (fun oh _ => ?_)
  · refine potInv_ite (fun hCond => ?_) (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v1]))
    rw [eval_bind]
    have hCorrF : ((match (hE.eval ρ).2.2.2.1 sIdx with | none => (false, (0, [])) | some b => b : (mBookTy).denote)).1 = false := by
      simp only [fsMultiDFBucketHsGetBookAt, fsMultiDFBucketHsBook, Expr.eval, Expr.v0, Expr.v1,
        Env.get_cons_zero, Env.get_cons_succ, Bool.and_eq_true, Bool.not_eq_true'] at hCond
      cases hB : (hE.eval ρ).2.2.2.1 sIdx <;> simp [hB] at hCond ⊢; exact hCond.2
    refine PotOKInv.bindPot
      (potInvMultiFS_query j _ _ _ ((if sIdx = j then 0 else 1) + m + mbHPot j (hE.eval ρ))
        (1 + m + mbHPot j (hE.eval ρ)) (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; split <;> omega))
      (fun _ _ => potInv_caseOpt (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v2])) (fun _ _ => ?_))
    refine potInv_ret trivial ?_
    simp only [mbHPot, fsMultiDFBucketHsSetBookAt, fsMultiDFBucketHsMk, fsMultiDFBucketHsBook,
      fsMultiDFBucketHsGetBookAt, Expr.eval, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]
    by_cases hsj : sIdx = j
    · subst hsj; rw [bkPot_eq_one_of_get_false sIdx _ hCorrF]; unfold bkPot; simp; omega
    · have hjs : j ≠ sIdx := Ne.symm hsj; unfold bkPot; simp [hsj, hjs]
  · refine potInv_ite
      (fun hNotOk => potInv_ret trivial (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hNotOk ⊢; cases oh.1 <;> simp_all))
      (fun hOk => ?_)
    have hOkT : oh.1 = true := by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hOk; cases h : oh.1 <;> simp_all
    simp only [hOkT, ↓reduceIte]; rw [eval_bind]
    refine PotOKInv.bindPot (Inv₁ := fun _ => True) (B₁ := fun _ => m + mbHPot j oh.2)
      (potInv_caseOpt (fun _ => ckas! potInvMultiFS_query j .tr _ _ _ _ (by split <;> omega))
        (fun _ _ => ckas! potInvMultiFS_query j .ch _ _ _ _ (by split <;> omega)))
      (fun _ _ => potInv_caseOpt (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v1])) (fun _ _ => ?_))
    refine potInv_ret trivial ?_
    simp only [mbHPot, fsMultiDFBucketHsSetBookAt, fsMultiDFBucketHsMk, fsMultiDFBucketHsBook,
      fsMultiDFBucketHsGetBookAt, Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]
    unfold bkPot; dsimp only; by_cases hsj : j = sIdx
    · subst hsj; cases oh.2.2.2.2.1 j <;> simp
    · simp [hsj]

private theorem fsMultiDFBucketFsRecvC_potOKInv (j L B : ℕ) (la : Bool) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mbHsTy) (ctxE : Expr OO Γ' (cGsTy mVpTy)) (pE : Expr OO Γ' .bool)
    (tE : Expr OO Γ' .nat) (rsvE : Expr OO Γ' (.sum (.base .rs) .nat))
    (hdrE : Expr OO Γ' hdrTy) (eE : Expr OO Γ' (.base .ct)) (recE : Expr OO Γ' (.opt cRecTy))
    (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun res => m + mbHPot j res.2)
      ((ckas! fsMultiDFBucketFsRecvC L B la hE ctxE pE tE rsvE hdrE eE recE).eval ρ)
      (1 + m + mbHPot j (hE.eval ρ)) := by
  unfold fsMultiDFBucketFsRecvC; rw [eval_bind_ret]
  refine potInv_caseSum
    (fun _ _ => potInv_caseOpt
      (fun _ => potInv_ret trivial (by simp only [mbHPot, Expr.eval, Expr.v1, Env.get_cons_succ, Env.get_cons_zero]; omega))
      (fun _ _ => potInv_ret trivial (by simp only [mbHPot, Expr.eval, Expr.v2, Env.get_cons_succ, Env.get_cons_zero]; omega)))
    (fun sIdx _ => ?_)
  rw [eval_bind]
  refine PotOKInv.bindPot (Inv₁ := fun _ => True) (B₁ := fun _ => m + mbHPot j (hE.eval ρ))
    (potInv_caseOpt (fun _ => potInvMultiFS_query j _ _ _ _ _ (by split <;> omega))
      (fun _ _ => ckas! potInvMultiFS_query j .dl _ _ _ _ (by split <;> omega)))
    (fun _ _ => potInv_caseOpt (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v2]))
      (fun _ _ => potInv_caseSum (fun _ _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v4]))
        (fun _ _ => potInv_ite
          (fun _ => potInv_ret trivial (by simp [mbHPot, fsMultiDFBucketHsSetLfWin, fsMultiDFBucketHsMk, fsMultiDFBucketHsBook, Expr.eval, Expr.v4]))
          (fun _ => ?_))))
  refine potInv_ret trivial ?_
  simp only [mbHPot, fsMultiDFBucketHsSetBookAt, fsMultiDFBucketHsMk, fsMultiDFBucketHsBook,
    fsMultiDFBucketHsGetBookAt, Expr.eval, Expr.v0, Expr.v3, Expr.v4, Env.get_cons_zero, Env.get_cons_succ]
  unfold bkPot; dsimp only; by_cases hsj : j = sIdx
  · subst hsj; cases (hE.eval ρ).2.2.2.1 j <;> simp
  · simp [hsj]

private theorem fsMultiDFBucketRevealC_potOKInv (j L : ℕ) (la : Bool) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mbHsTy) (ctxE : Expr OO Γ' (cGsTy mVpTy))
    (pE : Expr OO Γ' .bool) (vpE : Expr OO Γ' mVpTy) (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun res => m + mbHPot j res.2)
      ((ckas! fsMultiDFBucketRevealC L la hE ctxE pE vpE).eval ρ) (1 + m + mbHPot j (hE.eval ρ)) := by
  unfold fsMultiDFBucketRevealC; rw [eval_bind_ret, eval_bind]
  refine PotOKInv.bindPot (Inv₁ := fun _ => True) (B₁ := fun sh => m + mbHPot j sh.2) ?_ (fun sh _ => ?_)
  · refine potInv_caseOpt
      (fun _ => potInv_ret trivial (by simp only [mbHPot, Expr.eval, Expr.v0, Env.get_cons_zero]; omega))
      (fun _ _ => potInv_caseSum
        (fun _ _ => potInv_ret trivial (by simp only [mbHPot, Expr.eval, Expr.v2, Env.get_cons_succ, Env.get_cons_zero]; omega))
        (fun sIdx _ => ?_))
    rw [eval_bind]
    refine PotOKInv.bindPot (potInvMultiFS_query j _ _ _ (m + mbHPot j (hE.eval ρ)) (1 + m + mbHPot j (hE.eval ρ)) (by split <;> omega))
      (fun _ _ => potInv_caseOpt (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v3])) (fun _ _ => ?_))
    refine potInv_ret trivial ?_
    simp only [mbHPot, fsMultiDFBucketHsSetBookAt, fsMultiDFBucketHsMk, fsMultiDFBucketHsBook, Expr.eval, Expr.v2, Expr.v4, Env.get_cons_zero, Env.get_cons_succ]
    unfold bkPot; dsimp only; by_cases hsj : j = sIdx <;> simp [hsj]
  · refine potInv_caseOpt (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v0])) (fun _ _ => ?_)
    rw [eval_bind]
    exact PotOKInv.bindPot
      (potInvMultiFS_zero j _ _ (m + mbHPot j sh.2) (fun _ => Nat.le_refl _) (rangeListC_multiDF_queries L (fun _ => 1)))
      (fun _ _ => potInv_ite (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v2]))
        (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v2])))

private theorem hooksFSMultiDFBucketC_potSpec (j L B Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par la : Bool) :
    HooksTrivHPotSpec (sessPred j) (ckas! hooksFSMultiDFBucketC L B Δcka Δbucket qep tL par la) (mbHPot j) where
  startSend hE _ _ tE γE σE rE ρ m := by
    unfold hooksFSMultiDFBucketC fsMultiDFBucketStartSendC; dsimp only; rw [eval_bind_ret, eval_bind]
    refine PotOKInv.bindPot
      (potInv_caseOpt (fun _ => potInvMultiFS_zero j _ _ (m + mbHPot j (hE.eval ρ)) (fun _ => Nat.le_refl _) rfl)
        (fun _ _ => potInv_ret trivial (Nat.le_refl _))) (fun coins _ => ?_)
    rw [eval_bind]
    have hR := ckas! rootFSMultiDFBucketC_potOKInv j L Δbucket qep tL par (.fst (Expr.v1 (O := OO))) (.fst (.snd .v1))
      (.snd (.snd (Expr.op (O := OO) CKAOp.ckaSend (.pair (.fst (.snd (.snd .v1))) .v0))))
      (.fst (.snd (.snd (.snd .v1)))) (.cons coins (.cons ((hE.pair (tE.pair (γE.pair (σE.pair rE)))).eval ρ) ρ)) m
    simp only [Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hR
    refine PotOKInv.bindPot hR (fun rOut _ => potInv_ret trivial ?_)
    have hReg := regSessOptMultiDFBucketE_book L tL (.snd (Expr.v0 (O := OO))) (.fst (.snd .v2)) (.snd (.snd (.fst .v0)))
      (.cons rOut (.cons coins (.cons ((hE.pair (tE.pair (γE.pair (σE.pair rE)))).eval ρ) ρ)))
    dsimp only [mbHPot, fsMultiDFBucketHsSetCache, fsMultiDFBucketHsMk, fsMultiDFBucketHsBook,
      Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ] at hReg ⊢; rw [hReg]
  startRecv hE _ _ tE γE σE tnE ρ m := by
    unfold hooksFSMultiDFBucketC fsMultiDFBucketStartRecvC; dsimp only; rw [eval_bind_ret]
    refine potInv_caseOpt
      (fun _ => potInv_ite (fun _ => potInv_ite (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v0])) (fun _ => ?_))
        (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v0])))
      (fun _ _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v1]))
    rw [eval_bind]
    have hL := ckas! lookupMultiDFBucketFC_potOKInv j L (.fst (Expr.v0 (O := OO))) (.fst (.snd .v0))
      (.snd (Expr.op (O := OO) CKAOp.ckaReceive (.pair (.fst (.snd (.snd .v0))) (.snd (.snd (.snd (.snd .v0)))))))
      (.cons ((hE.pair (tE.pair (γE.pair (σE.pair tnE)))).eval ρ) ρ) m
    simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hL
    refine PotOKInv.bindPot hL (fun lOut _ => potInv_ret trivial ?_)
    have hReg := regSessMultiDFBucketE_book L tL (.snd (Expr.v0 (O := OO))) (.fst (.snd .v1))
      (.snd (Expr.op (O := OO) CKAOp.ckaReceive (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1)))))))
      (.cons lOut (.cons ((hE.pair (tE.pair (γE.pair (σE.pair tnE)))).eval ρ) ρ))
    dsimp only [mbHPot, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hReg ⊢; rw [hReg]
  fsSend := fsMultiDFBucketFsSendC_potOKInv j Δcka la
  fsRecv := fsMultiDFBucketFsRecvC_potOKInv j L B la
  commit _ _ _ _ _ _ _ := by unfold hooksFSMultiDFBucketC fsMultiDFBucketCommitC; dsimp only; exact potInv_ret trivial (Nat.le_refl _)
  reveal := fsMultiDFBucketRevealC_potOKInv j L la

/-- Per-session `min (2 * q) (q + 2)` FS-AEAD query bound for `redFSAuthDFMultiBucketProg`. -/
theorem redFSAuthDFMultiBucketProg_sess_isQueryBoundP
    (L B Δcka Δbucket qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool) (j q : ℕ)
    (A : OracleComp (unifSpec + _root_.CryptoGames.SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)) Bool)
    (hA : A.IsQueryBoundP (· matches .inr _) q) :
    ((ckas! redFSAuthDFMultiBucketProg L B Δcka Δbucket qep maxSkip la tL par).eval (fun _ => A) ()).IsQueryBoundP
      (fun x => (match x with | .inl _ => false | .inr ⟨s, _⟩ => decide (s = j)) = true)
      (min (2 * q) (q + 2)) := by
  let R := ckas! redFSAuthDFMultiBucketProg L B Δcka Δbucket qep maxSkip la tL par
  have hSpec := ckas! hooksFSMultiDFBucketC_potSpec j L B Δcka Δbucket qep tL par la
  refine costedReduction_multi_isQueryBoundP j R (fun st => esHPot (mbHPot j) st.1) q A
    (hA.of_imp (fun x hx => by cases x <;> [cases hx; rfl]))
    (redFSAuthDFMultiBucketProg_totalQueries L B Δcka Δbucket qep maxSkip la tL par q) ?_ ?_
    (by simp [R, redFSAuthDFMultiBucketProg, Comp.queries])
  · refine potInvMultiFS_zero j _ _ (q + 2) (fun as => ?_)
      (by simp [R, redFSAuthDFMultiBucketProg, Comp.queries, initFSMultiDFBucketEStateC_queries])
    have h1 := bkPot_le_one j as.2.1.2.1.2.2.2.1; dsimp only [esHPot, mbHPot]; omega
  · intro m qv sv
    dsimp only [R, redFSAuthDFMultiBucketProg] at sv qv ⊢; rw [eval_bind_ret]
    refine potInv_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
    · refine potInv_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
      · refine potInv_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
        · refine potInv_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
          · refine potInv_caseSum (fun _ _ => ?_)
              (fun _ _ => potInv_ret trivial (by simp only [esHPot, Expr.eval, Expr.v0, Expr.v5, Env.get_cons_succ, Env.get_cons_zero]; omega))
            rw [eval_bind_ret]
            refine potInv_ite
              (fun _ => potInv_ret trivial (by simp only [esHPot, Expr.eval, Expr.v0, Expr.v6, Env.get_cons_succ, Env.get_cons_zero]; omega))
              (fun _ => potInv_caseOpt
                (fun _ => potInv_ret trivial (by simp only [esHPot, Expr.eval, Expr.v0, Expr.v6, Env.get_cons_succ, Env.get_cons_zero]; omega))
                (fun _ _ => by
                  rw [eval_bind]
                  refine PotOKInv.bindPot (vSendC_triv_potOKInv hSpec _ _ _ _ _ _ _ _ m) (fun _ _ => ?_)
                  exact potInv_caseOpt
                    (fun _ => potInv_ret trivial (by simp [esHPot, esMk, Expr.eval, Expr.v0]))
                    (fun _ _ => potInv_ret trivial (by simp [esHPot, esMk, Expr.eval, Expr.v1]))))
          · rw [eval_bind]
            exact PotOKInv.bindPot
              ((deliverEC_hPot_potOKInv hSpec.toEngine L maxSkip _ _ _ _ m ⟨trivial, trivial⟩).imp (fun _ _ => trivial) (fun _ _ => le_rfl))
              (fun _ _ => potInv_ret trivial (by simp [Expr.eval, Expr.v0]))
        · rw [eval_bind]
          exact PotOKInv.bindPot
            ((injectEC_hPot_potOKInv hSpec.toEngine L (2 + Δcka) qep _ _ _ _ m ⟨trivial, trivial⟩).imp (fun _ _ => trivial) (fun _ _ => le_rfl))
            (fun _ _ => potInv_ret trivial (by simp [Expr.eval, Expr.v0]))
      · refine potInv_ite
          (fun _ => potInv_ret trivial (by simp only [esHPot, Expr.eval, Expr.v0, Expr.v2, Env.get_cons_succ, Env.get_cons_zero]; omega))
          (fun _ => by
            rw [eval_bind]
            refine PotOKInv.bindPot (fsMultiDFBucketRevealC_potOKInv j L la _ _ _ _ _ m) (fun _ _ => ?_)
            exact potInv_caseOpt
              (fun _ => potInv_ret trivial (by simp [esHPot, esMk, Expr.eval, Expr.v0]))
              (fun _ _ => potInv_ret trivial (by simp [esHPot, esMk, Expr.eval, Expr.v1])))
    · rw [eval_bind]
      exact PotOKInv.bindPot (deliverForgeEC_gen_potOKInv hSpec L (2 + Δcka) qep _ _ _ _ m)
        (fun _ _ => potInv_ret trivial (by simp [Expr.eval, Expr.v0]))

end MultiDFPotOK

end

end Computational.Proofs.ReductionDsl.SM.DeliverForgeMultiPotOK
