/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.RedFSPotOKHooks -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Notation
import Computational.Proofs.SpecLemmas.Reductions.ReductionDsl.Core

/-!
# Potential-based FS-AEAD query bounds

Proves `MakesAtMostQueries _ (min (2 * q) (q + 2))` and `MakesAtMostDecQueries _ q` for the
FS-AEAD reductions in `RedFS` by instantiating `PotOKEngine.EngineHPotSpec`.
-/

namespace Computational.Proofs.ReductionDsl.SM.RedFSPotOK

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl
  (Sig Ty Ops Iface Env Expr Comp GameCodec CostedReduction isGameQuery)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CKA (CKAOp ckaSMQ ckaHdrCtTy)
open _root_.CryptoGames.PRFPRNG (prngSig prngOps fsaeadHeaderAdIface)
open _root_.CryptoGames.SM
  (Adversary MakesAtMostQueries posTy partyDec_partyEnc)
open _root_.CryptoGames.SM.Engine
  (ConfigEC Policy modeCfgEC cGsTy esMk cGsMk cGsInitE mkPartiesE
   vpMk vSendC vSendStep1C vRecvC vRecvStep1C
   commitEC transmitEC challEC deliverEC injectEC corrEC implEC
   eval_bind eval_bind_ret)
open _root_.CryptoGames.SM.Construction
  (Header PartyState Mode
   fsVpTy fsEsTy fsHsEmptyE extOfE hooksFSC initFSEStateC fsHdrDecWt
   redFSAuthProg redFSAuthProg_totalQueries
   redFSPrivProg redFSPrivProg_totalQueries
   redFSPrivCoinProg redFSPrivCoinProg_totalQueries
   redFsPolUni implUniEC
   redFSPrivUniProg redFSPrivUniCoinProg)
open Computational.Proofs.ReductionDsl.SM.PotOKEngine
  (PotOKInv fwdU_inl_zero costedReduction_potOKInv_isQueryBoundP
   EngineHPotSpec
   commitEC_hPot_potOKInv transmitEC_hPot_potOKInv challEC_hPot_potOKInv
   deliverEC_hPot_potOKInv injectEC_hPot_potOKInv corrEC_hPot_potOKInv implEC_hPot_potOKInv)
open Computational.Proofs.ReductionDsl.SM.RedFSPotOKHooks
  (fsVpInv fsEsInv fsHPot fsPot
   fsHPot_extOfE extOfE_none_fst
   isQueryBoundP_min_fs fsIface_fwdU_zero
   PotOKInvFS potInvFS_ret potInvFS_comp_const
   rootFSC_potOKInv fsCommitC_potOKInv fsRevealC_potOKInv
   vSendC_hooksFSC_potOKInv vRecvC_hooksFSC_potOKInv)

section FsPotOK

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

local notation "S" => prngSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "vpTyFS" => fsVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "esTyFS" => fsEsTy KC Γ CCoins T I KR RSt K SS RS M E

local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE

local notation "II" =>
  fsaeadHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK

local notation "P_fs" => isGameQuery (G := CryptoGames.FSAEAD.spec SS RS (Header T) M E)

local syntax:max "ckas!" ident : term
local macro_rules
  | `(ckas! $f) =>
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK))

theorem fsEsInv_of_st_eq {t : ℕ} {es : (esTyFS).denote} {st : ((vpTyFS).prod vpTyFS : Ty S).denote}
    (h : es.1.1 = st) (hSt : fsVpInv t st.1 ∧ fsVpInv t st.2) : fsEsInv t es := by
  unfold fsEsInv; rwa [h]

private theorem hooksFSC_hPotSpec (L B Δcka : ℕ) (mo : Mode) (j : ℕ) :
    EngineHPotSpec P_fs (ckas! hooksFSC L B Δcka mo j)
      (fsVpInv (KC := KC) (CCoins := CCoins) (I := I) (KR := KR) (K := K) (M := M) (E := E) mo.tStar)
      (fsHPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M)) where
  vSendC_pot hE ctxE pE sE mE pairE rE ρ m hs :=
    vSendC_hooksFSC_potOKInv L B Δcka mo j hE ctxE pE sE mE pairE rE ρ m hs
  vRecvC_pot hE ctxE pE sE cE recE ρ m hs :=
    vRecvC_hooksFSC_potOKInv L B Δcka mo j hE ctxE pE sE cE recE ρ m hs
  commit_pot hE ctxE pE oldE newE ρ m hNew :=
    (fsCommitC_potOKInv (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) hE ctxE pE oldE newE ρ m).imp
      (fun _ hres new' h => by rw [hres] at h; injection h with h; exact h ▸ hNew) (fun _ _ => le_rfl)
  reveal_pot hE ctxE pE vpE ρ m hVp :=
    fsRevealC_potOKInv (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L mo hE ctxE pE vpE ρ m hVp

theorem commitEC_hooksFSC_potOKInv (L B Δcka : ℕ) (mo : Mode) (j : ℕ)
    {Γ' : List (Ty S)} (esE : Expr OO Γ' esTyFS)
    (sE : Expr OO Γ' (cGsTy vpTyFS)) (pE : Expr OO Γ' .bool)
    (oldE newE : Expr OO Γ' vpTyFS) (posE : Expr OO Γ' posTy)
    (ρ : Env Γ') (m : ℕ)
    (hEs : fsEsInv mo.tStar (esE.eval ρ))
    (hS : fsVpInv mo.tStar (sE.eval ρ).1.1 ∧ fsVpInv mo.tStar (sE.eval ρ).1.2)
    (hNew : fsVpInv mo.tStar (newE.eval ρ)) :
    PotOKInvFS P_fs
      (fun res => fsEsInv mo.tStar res.2 ∧
        ∀ s_acc, res.1 = some s_acc → fsVpInv mo.tStar s_acc.1.1 ∧ fsVpInv mo.tStar s_acc.1.2)
      (fun res => m + fsPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) res.2)
      ((commitEC (hooksFSC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
          (sampI := sampI) (sampK := sampK) L B Δcka mo j) L esE sE pE oldE newE posE).eval ρ)
      (m + fsPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) (esE.eval ρ)) :=
  commitEC_hPot_potOKInv (hooksFSC_hPotSpec L B Δcka mo j) L esE sE pE oldE newE posE ρ m hEs hS hNew

theorem transmitEC_hooksFSC_potOKInv (L B Δcka qep : ℕ) (mo : Mode) (j : ℕ) (π : Policy)
    {Γ' : List (Ty S)} (esE : Expr OO Γ' esTyFS)
    (argE : Expr OO Γ' (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))))
    (ρ : Env Γ') (m : ℕ) (hInv : fsEsInv mo.tStar (esE.eval ρ)) :
    PotOKInvFS P_fs (fun x => fsEsInv mo.tStar x.2)
      (fun x => m + fsPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) x.2)
      ((transmitEC (hooksFSC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
          (sampI := sampI) (sampK := sampK) L B Δcka mo j) L (2 + Δcka) qep π esE argE).eval ρ)
      (1 + m + fsPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) (esE.eval ρ)) :=
  transmitEC_hPot_potOKInv (hooksFSC_hPotSpec L B Δcka mo j) L (2 + Δcka) qep π esE argE ρ m hInv

theorem challEC_hooksFSC_potOKInv (L B Δcka qep : ℕ) (mo : Mode) (j : ℕ)
    (cfg : ConfigEC OO) (π : Policy) {Γ' : List (Ty S)} (esE : Expr OO Γ' esTyFS)
    (argE : Expr OO Γ' (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))))
    (ρ : Env Γ') (m : ℕ) (hInv : fsEsInv mo.tStar (esE.eval ρ)) :
    PotOKInvFS P_fs (fun x => fsEsInv mo.tStar x.2)
      (fun x => m + fsPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) x.2)
      ((challEC (hooksFSC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
          (sampI := sampI) (sampK := sampK) L B Δcka mo j) L (2 + Δcka) qep cfg π esE argE).eval ρ)
      (1 + m + fsPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) (esE.eval ρ)) :=
  challEC_hPot_potOKInv (hooksFSC_hPotSpec L B Δcka mo j) L (2 + Δcka) qep cfg π esE argE ρ m hInv

theorem deliverEC_hooksFSC_potOKInv (L B Δcka maxSkip : ℕ) (mo : Mode) (j : ℕ) (cfg : ConfigEC OO)
    {Γ' : List (Ty S)} (esE : Expr OO Γ' esTyFS)
    (argE : Expr OO Γ' (.prod .bool hdrCtTy))
    (ρ : Env Γ') (m : ℕ) (hInv : fsEsInv mo.tStar (esE.eval ρ)) :
    PotOKInvFS P_fs (fun x => fsEsInv mo.tStar x.2)
      (fun x => m + fsPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) x.2)
      ((deliverEC (hooksFSC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
          (sampI := sampI) (sampK := sampK) L B Δcka mo j) L maxSkip cfg esE argE).eval ρ)
      (1 + m + fsPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) (esE.eval ρ)) :=
  deliverEC_hPot_potOKInv (hooksFSC_hPotSpec L B Δcka mo j) L maxSkip cfg esE argE ρ m hInv

theorem injectEC_hooksFSC_potOKInv (L B Δcka qep : ℕ) (mo : Mode) (j : ℕ) (cfg : ConfigEC OO)
    {Γ' : List (Ty S)} (esE : Expr OO Γ' esTyFS)
    (argE : Expr OO Γ' (.prod .bool hdrCtTy))
    (ρ : Env Γ') (m : ℕ) (hInv : fsEsInv mo.tStar (esE.eval ρ)) :
    PotOKInvFS P_fs (fun x => fsEsInv mo.tStar x.2)
      (fun x => m + fsPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) x.2)
      ((injectEC (hooksFSC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
          (sampI := sampI) (sampK := sampK) L B Δcka mo j) L (2 + Δcka) qep cfg esE argE).eval ρ)
      (1 + m + fsPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) (esE.eval ρ)) :=
  injectEC_hPot_potOKInv (hooksFSC_hPotSpec L B Δcka mo j) L (2 + Δcka) qep cfg esE argE ρ m hInv

theorem corrEC_hooksFSC_potOKInv (L B Δcka : ℕ) (mo : Mode) (j : ℕ) (π : Policy)
    {Γ' : List (Ty S)} (esE : Expr OO Γ' esTyFS)
    (pE : Expr OO Γ' .bool) (ρ : Env Γ') (m : ℕ) (hInv : fsEsInv mo.tStar (esE.eval ρ)) :
    PotOKInvFS P_fs (fun x => fsEsInv mo.tStar x.2)
      (fun x => m + fsPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) x.2)
      ((corrEC (hooksFSC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
          (sampI := sampI) (sampK := sampK) L B Δcka mo j) L π esE pE).eval ρ)
      (1 + m + fsPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) (esE.eval ρ)) :=
  corrEC_hPot_potOKInv (hooksFSC_hPotSpec L B Δcka mo j) L π esE pE ρ m hInv

theorem implEC_hooksFSC_potOKInv (L B Δcka qep maxSkip : ℕ) (mo : Mode) (j : ℕ)
    (cfg : ConfigEC OO) (π : Policy) {Γ' : List (Ty S)} (esE : Expr OO Γ' esTyFS)
    (qE : Expr OO Γ' (ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E))
    (ρ : Env Γ') (m : ℕ) (hInv : fsEsInv mo.tStar (esE.eval ρ)) :
    PotOKInvFS P_fs (fun x => fsEsInv mo.tStar x.2)
      (fun x => m + fsPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) x.2)
      ((implEC (hooksFSC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
          (sampI := sampI) (sampK := sampK) L B Δcka mo j) L (2 + Δcka) qep maxSkip cfg π esE qE).eval ρ)
      (1 + m + fsPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) (esE.eval ρ)) :=
  implEC_hPot_potOKInv (hooksFSC_hPotSpec L B Δcka mo j) L (2 + Δcka) qep maxSkip cfg π esE qE ρ m hInv

theorem implUniEC_potOKInv (L B Δcka qep maxSkip t : ℕ)
    {Γ' : List (Ty S)} (esE : Expr OO Γ' esTyFS)
    (qE : Expr OO Γ' (ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E))
    (ρ : Env Γ') (m : ℕ) (hInv : fsEsInv t (esE.eval ρ)) :
    PotOKInvFS P_fs (fun x => fsEsInv t x.2)
      (fun x => m + fsPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) x.2)
      ((implUniEC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
          (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip t esE qE).eval ρ)
      (1 + m + fsPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) (esE.eval ρ)) :=
  implEC_hooksFSC_potOKInv L B Δcka qep maxSkip ⟨false, none, t⟩ 0
    (modeCfgEC OO ⟨false, none, t⟩) (redFsPolUni Δcka t) esE qE ρ m hInv

theorem initFSEStateC_potOKInv (L : ℕ) (mo : Mode) (j : ℕ) {Γ' : List (Ty S)}
    (bE : Expr OO Γ' .bool) (ρ : Env Γ') (m : ℕ) :
    PotOKInvFS P_fs (fun es => fsEsInv mo.tStar es)
      (fun es => m + fsPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) es)
      ((initFSEStateC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L mo j bE).eval ρ) (m + 1) := by
  unfold initFSEStateC; rw [eval_bind_ret, eval_bind]
  refine PotOKInvFS.bindPot
    (potInvFS_comp_const _ _ (m + 1) (m + 1) (fun _ => Nat.le_refl _) (by simp [Comp.queries])) (fun kr _ => ?_)
  rw [eval_bind]
  refine PotOKInvFS.bindPot
    (potInvFS_comp_const _ _ (m + 1) (m + 1) (fun _ => Nat.le_refl _) (by simp [Comp.queries])) (fun kc _ => ?_)
  rw [eval_bind]
  set ρ₁ := Env.cons kc (Env.cons kr (Env.cons (bE.eval ρ) ρ))
  have hRoot := rootFSC_potOKInv (sampKR := sampKR) (sampKC := sampKC)
    (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
    L mo fsHsEmptyE (.nat 0) (Expr.op (O := OO) CKAOp.lamI .unit)
    (Expr.op (O := OO) CKAOp.prngInit .v1) ρ₁ m
  change PotOKInvFS _ _ _ _ (m + 1) at hRoot
  refine PotOKInvFS.bindPot hRoot (fun rootOut hRootInv => ?_)
  refine potInvFS_ret ?_ (by simp [fsPot, esMk, fsHPot_extOfE, Expr.eval, Expr.v0])
  simp only [fsEsInv, fsVpInv, esMk, cGsInitE, cGsMk, mkPartiesE, vpMk,
    Expr.eval, Expr.v0, Expr.v1, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]
  refine ⟨⟨fun h => (by cases h), fun hvr => ?_⟩, ⟨fun hvS => ?_, fun h => (by cases h)⟩⟩
  · by_cases ht0 : mo.tStar = 0
    · rw [ht0]; simp [partyDec_partyEnc, Party.sendsIn]
    · simp [ht0] at hvr
  · simp only [Option.some.injEq] at hvS
    have hSidNe : rootOut.1.2.2 ≠ none := by
      intro hNone
      have hExtF := extOfE_none_fst L j (.snd (Expr.v0 (O := OO))) (.snd (.snd (.fst .v0)))
        (.cons rootOut ρ₁) (by simpa [Expr.eval, Expr.v0, Env.get_cons_zero] using hNone)
      dsimp only [Expr.v0] at hExtF; simp [hExtF] at hvS
    rw [← hRootInv hSidNe]; simp [partyDec_partyEnc, Party.sendsIn, Expr.eval]

/-- Generic `min (2 * q) (q + 2)` FS-AEAD query-bound combinator for any `CostedReduction` over
`prngOps` and `fsaeadHeaderAdIface`. -/
theorem costedReduction_makesAtMostQueries_fs
    {κ : Type} {G : OracleSpec.{0, 0} κ} {C : GameCodec S G}
    (R : CostedReduction OO II G C .unit .unit .bool .bool)
    (inv : R.σ.denote → Prop) (pot : R.σ.denote → ℕ) (q : ℕ)
    (A : OracleComp (unifSpec + G) Bool)
    (hA' : A.IsQueryBoundP (isGameQuery (G := G)) q)
    (hTot : R.totalQueries (fun _ => 1) (fun _ => 0) q = q * 2)
    (hInit : PotOKInvFS P_fs (fun as : (Ty.prod .unit R.σ : Ty S).denote => inv as.2)
      (fun as : (Ty.prod .unit R.σ : Ty S).denote => q + pot as.2)
      (R.init.eval (Env.cons (t := .unit) () .nil)) (q + 2))
    (hStep : ∀ (m : ℕ) qv sv, inv sv →
      PotOKInvFS P_fs (fun x => inv x.2) (fun x => m + pot x.2)
        (R.handle.eval (.cons sv (.cons qv .nil))) (1 + m + pot sv))
    (hFin : R.finish.queries (fun _ => 1) (fun _ => 0) = 0) :
    CryptoGames.FSAEAD.MakesAtMostQueries (R.eval (fun _ => A) ()) (min (2 * q) (q + 2)) := by
  have h2q : (R.eval (fun _ => A) ()).IsQueryBoundP P_fs (2 * q) := by
    have hSyn := CostedReduction.queryBound_eval R P_fs (fun _ => 1) (fun _ => 0)
      (fun _ _ _ => Nat.le_refl 1) fsIface_fwdU_zero (fun _ => A) q (fun _ => hA') ()
    rwa [hTot, Nat.mul_comm] at hSyn
  have hq2 := costedReduction_potOKInv_isQueryBoundP fsIface_fwdU_zero R inv pot q 2 A hA' hInit hStep hFin
  refine (isQueryBoundP_min_fs h2q hq2).of_imp (fun x hx => ?_)
  rcases x with _ | _ <;> simp_all [isGameQuery]

theorem costedReduction_makesAtMostDecQueries_fs
    {κ : Type} {G : OracleSpec.{0, 0} κ} {C : GameCodec S G}
    (R : CostedReduction OO II G C .unit .unit .bool .bool) (q : ℕ)
    (A : OracleComp (unifSpec + G) Bool)
    (hA' : A.IsQueryBoundP (isGameQuery (G := G)) q)
    (hTotDec : R.totalQueries fsHdrDecWt (fun _ => 0) q = q) :
    CryptoGames.FSAEAD.MakesAtMostDecQueries (R.eval (fun _ => A) ()) q := by
  have h := CostedReduction.queryBound_eval R
    (fun t => CryptoGames.FSAEAD.isDecQuery (SS := SS) (RS := RS) (AD := Header T) (Msg := M) (C := E) t = true)
    fsHdrDecWt (fun _ => 0)
    (fun g x hg => by cases g <;> simp_all [CryptoGames.FSAEAD.isDecQuery, fsHdrDecWt, fsaeadHeaderAdIface])
    (fwdU_inl_zero (fun _ => by simp [CryptoGames.FSAEAD.isDecQuery]))
    (fun _ => A) q (fun _ => hA') ()
  rwa [hTotDec] at h

@[local simp] private theorem implUniEC_queries (L B Δcka qep maxSkip t : ℕ)
    {Γ' : List (Ty S)} (es : Expr OO Γ' esTyFS)
    (q : Expr OO Γ' (ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E)) :
    (ckas! implUniEC L B Δcka qep maxSkip t es q).queries (fun _ => 1) (fun _ => 0) = 2 := by
  simp [implUniEC, implEC, transmitEC, challEC, deliverEC, injectEC, corrEC,
    vSendC, vSendStep1C, vRecvC, vRecvStep1C, commitEC, hooksFSC, Comp.queries]

@[local simp] private theorem implUniEC_decQueries (L B Δcka qep maxSkip t : ℕ)
    {Γ' : List (Ty S)} (es : Expr OO Γ' esTyFS)
    (q : Expr OO Γ' (ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E)) :
    (ckas! implUniEC L B Δcka qep maxSkip t es q).queries fsHdrDecWt (fun _ => 0) = 1 := by
  simp [implUniEC, implEC, transmitEC, challEC, deliverEC, injectEC, corrEC,
    vSendC, vSendStep1C, vRecvC, vRecvStep1C, commitEC, hooksFSC, Comp.queries]

private theorem initFSEStateC_pair_potOKInv (L : ℕ) (mo : Mode) (j q : ℕ) :
    PotOKInvFS P_fs (fun as : (Ty.prod .unit esTyFS : Ty S).denote => fsEsInv mo.tStar as.2)
      (fun as : (Ty.prod .unit esTyFS : Ty S).denote =>
        q + fsPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M) as.2)
      ((Comp.bind (ckas! initFSEStateC L mo j (Γ' := [.unit]) (.bool false))
        (Comp.ret (.pair .unit .v0))).eval (.cons () .nil)) (q + 2) := by
  rw [eval_bind]
  exact (PotOKInvFS.bindPot (initFSEStateC_potOKInv L mo j (.bool false) _ q)
    (fun _ hes => potInvFS_ret (by simpa [Expr.eval, Expr.v0] using hes)
      (by simp [Expr.eval, Expr.v0]))).mono (by omega)

theorem redFSAuthProg_makesAtMostQueries (L B Δcka qep maxSkip : ℕ) (j : ℕ)
    (tL : Option ℕ) (t q : ℕ)
    (A : _root_.CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
    (hA : MakesAtMostQueries A q) :
    CryptoGames.FSAEAD.MakesAtMostQueries
      ((ckas! redFSAuthProg L B Δcka qep maxSkip j tL t).eval (fun _ => A) ()) (min (2 * q) (q + 2)) :=
  costedReduction_makesAtMostQueries_fs (ckas! redFSAuthProg L B Δcka qep maxSkip j tL t) (fsEsInv t) fsPot q A
    (hA.of_imp (fun x hx => by cases x <;> [cases hx; rfl]))
    (redFSAuthProg_totalQueries L B Δcka qep maxSkip j tL t q)
    (initFSEStateC_pair_potOKInv L ⟨true, tL, t⟩ j q)
    (fun m qv sv hsv => implEC_hooksFSC_potOKInv L B Δcka qep maxSkip ⟨true, tL, t⟩ j
      (modeCfgEC OO ⟨true, tL, t⟩) (⟨true, tL, t⟩ : Mode).policy .v0 .v1 (.cons sv (.cons qv .nil)) m hsv)
    (by simp [redFSAuthProg, Comp.queries])

theorem redFSPrivProg_makesAtMostQueries (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t q : ℕ)
    (A : _root_.CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
    (hA : MakesAtMostQueries A q) :
    CryptoGames.FSAEAD.MakesAtMostQueries
      ((ckas! redFSPrivProg L B Δcka qep maxSkip tL t).eval (fun _ => A) ()) (min (2 * q) (q + 2)) :=
  costedReduction_makesAtMostQueries_fs (ckas! redFSPrivProg L B Δcka qep maxSkip tL t) (fsEsInv t) fsPot q A
    (hA.of_imp (fun x hx => by cases x <;> [cases hx; rfl]))
    (redFSPrivProg_totalQueries L B Δcka qep maxSkip tL t q)
    (initFSEStateC_pair_potOKInv L ⟨false, tL, t⟩ 0 q)
    (fun m qv sv hsv => implEC_hooksFSC_potOKInv L B Δcka qep maxSkip ⟨false, tL, t⟩ 0
      (modeCfgEC OO ⟨false, tL, t⟩) (⟨false, tL, t⟩ : Mode).policy .v0 .v1 (.cons sv (.cons qv .nil)) m hsv)
    (by simp [redFSPrivProg, Comp.queries])

theorem redFSPrivCoinProg_makesAtMostQueries (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t q : ℕ)
    (A : _root_.CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
    (hA : MakesAtMostQueries A q) :
    CryptoGames.FSAEAD.MakesAtMostQueries
      ((ckas! redFSPrivCoinProg L B Δcka qep maxSkip tL t).eval (fun _ => A) ()) (min (2 * q) (q + 2)) :=
  costedReduction_makesAtMostQueries_fs (ckas! redFSPrivCoinProg L B Δcka qep maxSkip tL t) (fsEsInv t) fsPot q A
    (hA.of_imp (fun x hx => by cases x <;> [cases hx; rfl]))
    (redFSPrivCoinProg_totalQueries L B Δcka qep maxSkip tL t q)
    (initFSEStateC_pair_potOKInv L ⟨false, tL, t⟩ 0 q)
    (fun m qv sv hsv => implEC_hooksFSC_potOKInv L B Δcka qep maxSkip ⟨false, tL, t⟩ 0
      (modeCfgEC OO ⟨false, tL, t⟩) (⟨false, tL, t⟩ : Mode).policy .v0 .v1 (.cons sv (.cons qv .nil)) m hsv)
    (by simp [redFSPrivCoinProg, Comp.queries])

theorem redFSPrivUniProg_makesAtMostQueries (L B Δcka qep maxSkip t q : ℕ)
    (A : _root_.CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
    (hA : MakesAtMostQueries A q) :
    CryptoGames.FSAEAD.MakesAtMostQueries
      ((ckas! redFSPrivUniProg L B Δcka qep maxSkip t).eval (fun _ => A) ()) (min (2 * q) (q + 2)) :=
  costedReduction_makesAtMostQueries_fs (ckas! redFSPrivUniProg L B Δcka qep maxSkip t) (fsEsInv t) fsPot q A
    (hA.of_imp (fun x hx => by cases x <;> [cases hx; rfl]))
    (by simp [CostedReduction.totalQueries, redFSPrivUniProg, Comp.queries])
    (initFSEStateC_pair_potOKInv L ⟨false, none, t⟩ 0 q)
    (fun m qv sv hsv => implUniEC_potOKInv L B Δcka qep maxSkip t .v0 .v1 (.cons sv (.cons qv .nil)) m hsv)
    (by simp [redFSPrivUniProg, Comp.queries])

theorem redFSPrivUniCoinProg_makesAtMostQueries (L B Δcka qep maxSkip t q : ℕ)
    (A : _root_.CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
    (hA : MakesAtMostQueries A q) :
    CryptoGames.FSAEAD.MakesAtMostQueries
      ((ckas! redFSPrivUniCoinProg L B Δcka qep maxSkip t).eval (fun _ => A) ()) (min (2 * q) (q + 2)) :=
  costedReduction_makesAtMostQueries_fs (ckas! redFSPrivUniCoinProg L B Δcka qep maxSkip t) (fsEsInv t) fsPot q A
    (hA.of_imp (fun x hx => by cases x <;> [cases hx; rfl]))
    (by simp [CostedReduction.totalQueries, redFSPrivUniCoinProg, Comp.queries])
    (initFSEStateC_pair_potOKInv L ⟨false, none, t⟩ 0 q)
    (fun m qv sv hsv => implUniEC_potOKInv L B Δcka qep maxSkip t .v0 .v1 (.cons sv (.cons qv .nil)) m hsv)
    (by simp [redFSPrivUniCoinProg, Comp.queries])

theorem redFSAuthProg_makesAtMostDecQueries (L B Δcka qep maxSkip : ℕ) (j : ℕ)
    (tL : Option ℕ) (t q : ℕ)
    (A : _root_.CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
    (hA : MakesAtMostQueries A q) :
    CryptoGames.FSAEAD.MakesAtMostDecQueries
      ((ckas! redFSAuthProg L B Δcka qep maxSkip j tL t).eval (fun _ => A) ()) q :=
  costedReduction_makesAtMostDecQueries_fs _ q A
    (hA.of_imp (fun x hx => by cases x <;> [cases hx; rfl]))
    (by simp [CostedReduction.totalQueries, redFSAuthProg, Comp.queries])

theorem redFSPrivProg_makesAtMostDecQueries (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t q : ℕ)
    (A : _root_.CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
    (hA : MakesAtMostQueries A q) :
    CryptoGames.FSAEAD.MakesAtMostDecQueries
      ((ckas! redFSPrivProg L B Δcka qep maxSkip tL t).eval (fun _ => A) ()) q :=
  costedReduction_makesAtMostDecQueries_fs _ q A
    (hA.of_imp (fun x hx => by cases x <;> [cases hx; rfl]))
    (by simp [CostedReduction.totalQueries, redFSPrivProg, Comp.queries])

theorem redFSPrivCoinProg_makesAtMostDecQueries (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t q : ℕ)
    (A : _root_.CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
    (hA : MakesAtMostQueries A q) :
    CryptoGames.FSAEAD.MakesAtMostDecQueries
      ((ckas! redFSPrivCoinProg L B Δcka qep maxSkip tL t).eval (fun _ => A) ()) q :=
  costedReduction_makesAtMostDecQueries_fs _ q A
    (hA.of_imp (fun x hx => by cases x <;> [cases hx; rfl]))
    (by simp [CostedReduction.totalQueries, redFSPrivCoinProg, Comp.queries])

theorem redFSPrivUniProg_makesAtMostDecQueries (L B Δcka qep maxSkip t q : ℕ)
    (A : _root_.CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
    (hA : MakesAtMostQueries A q) :
    CryptoGames.FSAEAD.MakesAtMostDecQueries
      ((ckas! redFSPrivUniProg L B Δcka qep maxSkip t).eval (fun _ => A) ()) q :=
  costedReduction_makesAtMostDecQueries_fs _ q A
    (hA.of_imp (fun x hx => by cases x <;> [cases hx; rfl]))
    (by simp [CostedReduction.totalQueries, redFSPrivUniProg, Comp.queries])

theorem redFSPrivUniCoinProg_makesAtMostDecQueries (L B Δcka qep maxSkip t q : ℕ)
    (A : _root_.CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
    (hA : MakesAtMostQueries A q) :
    CryptoGames.FSAEAD.MakesAtMostDecQueries
      ((ckas! redFSPrivUniCoinProg L B Δcka qep maxSkip t).eval (fun _ => A) ()) q :=
  costedReduction_makesAtMostDecQueries_fs _ q A
    (hA.of_imp (fun x hx => by cases x <;> [cases hx; rfl]))
    (by simp [CostedReduction.totalQueries, redFSPrivUniCoinProg, Comp.queries])

end FsPotOK

end

end Computational.Proofs.ReductionDsl.SM.RedFSPotOK
