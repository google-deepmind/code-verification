/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs  -- proof-setup: allow-public-import redPRNGAuthDFPaperBucketSplitProgGen appears in exported theorems
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds  -- proof-setup: allow-public-import redCKAAuthDFShiftedPaperGenProg and redPRNGAuthDFShiftedPaperGenProg appear in exported theorems
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2  -- proof-setup: allow-public-import redFSAuthDFShiftedPaperMultiGenProg appears in exported theorems
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS  -- proof-setup: allow-public-import redFSAuthDFPaperMultiProg and redFSAuthDFPaperMultiBucketModeProgGen appear in exported theorems
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA  -- proof-setup: allow-public-import redCKAAuthDFPaperProg and redCKAAuthDFPaperBucketProgGen appear in exported theorems
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperPRNG  -- proof-setup: allow-public-import redPRNGAuthDFPaperProg appears in exported theorems
public import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds  -- proof-setup: allow-public-import dummyPrngDFShallowProg appears in exported theorems
public import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs  -- proof-setup: allow-public-import ckaCoinBranchDFRed appears in exported theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceSitesFig8Core  -- proof-setup: allow-public-import compQCount, ckaOpQ, ckaSampQ, and routerQCap appear in exported theorems
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Sharp Query-Site Counts (`compQCount`) for All 10 `OuterDF` Shallow Reductions (`TightAdviceSitesOdfEngine`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Discharges all 10 exported `*_qCount_le` / `*_qCount_eq_zero` theorems directly via
`Auto.AstMetric` + `Auto.AstTactic.auto_ast` in O(|DAG|).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open ReductionDsl (Sig Ty Ops Iface Expr Comp)
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM.Construction (Header)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astExprM astCompM)
open Computational.Proofs.WordRAM.Session.TightAdviceSitesFig8Core (ckaOpQ ckaSampQ compQCount
  exprQCount routerQCap)

namespace Computational.Proofs.WordRAM.Session.TightAdviceSitesOdfEngine

private def qCountSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opQ : O.Op → ℕ) (sQ : I.smp.Samp → ℕ) (qQ : I.Tag → ℕ) : AstCostSpec S O I where
  cOp := opQ
  cSample := sQ
  cQuery := qQ

private theorem exprQCount_eq_ast {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opQ : O.Op → ℕ) (sQ : I.smp.Samp → ℕ) (qQ : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      exprQCount opQ e = astExprM (qCountSpec I opQ sQ qQ) e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ ih => dsimp only [exprQCount, astExprM, qCountSpec]; rw [ih]; rfl
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih =>
      dsimp only [exprQCount, astExprM, qCountSpec]; rw [ih]; exact (Nat.zero_add _).symm
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2
  | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
      dsimp only [exprQCount, astExprM, qCountSpec]; rw [ih1, ih2]; simp only [Nat.zero_add]; rfl
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 =>
      dsimp only [exprQCount, astExprM, qCountSpec]; rw [ih1, ih2, ih3]; simp only [Nat.zero_add]; rfl

private theorem compQCount_eq_ast {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opQ : O.Op → ℕ) (sQ : I.smp.Samp → ℕ) (qQ : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compQCount opQ sQ qQ c = astCompM (qCountSpec I opQ sQ qQ) c := by
  intro Γ t c
  induction c with
  | ret e =>
      dsimp only [compQCount, astCompM, qCountSpec]; rw [exprQCount_eq_ast I opQ sQ qQ e]
      exact (Nat.zero_add _).symm
  | sample _ e | query _ e =>
      dsimp only [compQCount, astCompM, qCountSpec]; rw [exprQCount_eq_ast I opQ sQ qQ e]; rfl
  | bind _ _ ih1 ih2 =>
      dsimp only [compQCount, astCompM, qCountSpec]; rw [ih1, ih2]; simp only [Nat.zero_add]; rfl
  | ite e _ _ ih1 ih2 | caseOpt e _ _ ih1 ih2 | caseSum e _ _ ih1 ih2 =>
      dsimp only [compQCount, astCompM, qCountSpec]
      rw [exprQCount_eq_ast I opQ sQ qQ e, ih1, ih2]; simp only [Nat.zero_add]; rfl
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      dsimp only [compQCount, astCompM, qCountSpec]
      rw [exprQCount_eq_ast I opQ sQ qQ e, ih]; simp only [Nat.zero_add]; rfl
  | consumeFirstM _ l _ mk ih =>
      dsimp only [compQCount, astCompM, qCountSpec]
      rw [exprQCount_eq_ast I opQ sQ qQ l, ih, exprQCount_eq_ast I opQ sQ qQ mk]
      simp only [Nat.zero_add]; rfl
  | foldM _ l z _ ih =>
      dsimp only [compQCount, astCompM, qCountSpec]
      rw [exprQCount_eq_ast I opQ sQ qQ l, exprQCount_eq_ast I opQ sQ qQ z, ih]
      simp only [Nat.zero_add]; rfl

section EngineQCount

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS} {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem redCKAAuthDFPaperProg_qCount_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    let P := CryptoGames.SM.Construction.redCKAAuthDFPaperProg
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip tL t
    compQCount ckaOpQ ckaSampQ (fun _ => 1) P.init +
      compQCount ckaOpQ ckaSampQ (fun _ => 1) P.handle +
      compQCount ckaOpQ ckaSampQ (fun _ => 1) P.finish ≤ 305 := by
  intro P; dsimp only [P]; simp only [compQCount_eq_ast]; auto_ast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem redCKAAuthDFShiftedPaperGenProg_qCount_le (L B Δcka qep maxSkip l tStarH tStar : ℕ) :
    let P := CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip l tStarH tStar
    compQCount ckaOpQ ckaSampQ (fun _ => 1) P.init +
      compQCount ckaOpQ ckaSampQ (fun _ => 1) P.handle +
      compQCount ckaOpQ ckaSampQ (fun _ => 1) P.finish ≤ 340 := by
  intro P; dsimp only [P]; simp only [compQCount_eq_ast]; auto_ast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem redCKAAuthDFPaperBucketProgGen_qCount_le (L B Δcka Δbucket qep maxSkip : ℕ)
    (tL : Option ℕ) (par : Bool) :
    let P := CryptoGames.SM.Construction.redCKAAuthDFPaperBucketProgGen
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka Δbucket qep maxSkip tL par
    compQCount ckaOpQ ckaSampQ (fun _ => 1) P.init +
      compQCount ckaOpQ ckaSampQ (fun _ => 1) P.handle +
      compQCount ckaOpQ ckaSampQ (fun _ => 1) P.finish ≤ 235 := by
  intro P; dsimp only [P]; simp only [compQCount_eq_ast]; auto_ast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem redPRNGAuthDFPaperProg_qCount_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    let P := CryptoGames.SM.Construction.redPRNGAuthDFPaperProg
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip tL t
    compQCount ckaOpQ ckaSampQ (fun _ => 1) P.init +
      compQCount ckaOpQ ckaSampQ (fun _ => 1) P.handle +
      compQCount ckaOpQ ckaSampQ (fun _ => 1) P.finish ≤ 255 := by
  intro P; dsimp only [P]; simp only [compQCount_eq_ast]; auto_ast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem redPRNGAuthDFShiftedPaperGenProg_qCount_le (L B Δcka qep maxSkip l tStar : ℕ)
    (authH : Bool) :
    let P := CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip l tStar authH
    compQCount ckaOpQ ckaSampQ (fun _ => 1) P.init +
      compQCount ckaOpQ ckaSampQ (fun _ => 1) P.handle +
      compQCount ckaOpQ ckaSampQ (fun _ => 1) P.finish ≤ 255 := by
  intro P; dsimp only [P]; simp only [compQCount_eq_ast]; auto_ast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem redPRNGAuthDFPaperBucketSplitProgGen_qCount_le (L B Δcka Δbucket qep maxSkip : ℕ)
    (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) :
    let P := CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProgGen
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka Δbucket qep maxSkip tL par gMain t0
    compQCount ckaOpQ ckaSampQ (fun _ => 1) P.init +
      compQCount ckaOpQ ckaSampQ (fun _ => 1) P.handle +
      compQCount ckaOpQ ckaSampQ (fun _ => 1) P.finish ≤ 300 := by
  intro P; dsimp only [P]; simp only [compQCount_eq_ast]; auto_ast

theorem dummyPrngDFShallowProg_qCount_eq_zero {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) :
    let P := Computational.Proofs.SessionCostedFig8.DFProgBucketBounds.dummyPrngDFShallowProg
      (Pt := Pt) Dh encPt C ℓ encT idOf lam
    compQCount ckaOpQ ckaSampQ (fun _ => 1) P.init +
      compQCount ckaOpQ ckaSampQ (fun _ => 1) P.handle +
      compQCount ckaOpQ ckaSampQ (fun _ => 1) P.finish = 0 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem redFSAuthDFPaperMultiProg_qCount_le (L B Δcka qep maxSkip : ℕ) (la : Bool)
    (tL : Option ℕ) (t : ℕ) :
    let P := CryptoGames.SM.Construction.redFSAuthDFPaperMultiProg
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip la tL t
    compQCount ckaOpQ ckaSampQ routerQCap P.init +
      compQCount ckaOpQ ckaSampQ routerQCap P.handle +
      compQCount ckaOpQ ckaSampQ routerQCap P.finish ≤ 2000 := by
  intro P; dsimp only [P]; simp only [compQCount_eq_ast]; auto_ast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem redFSAuthDFShiftedPaperMultiGenProg_qCount_le (L B Δcka qep maxSkip l tStar : ℕ)
    (authH la : Bool) :
    let P := Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiGenProg
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip l tStar authH la
    compQCount ckaOpQ ckaSampQ routerQCap P.init +
      compQCount ckaOpQ ckaSampQ routerQCap P.handle +
      compQCount ckaOpQ ckaSampQ routerQCap P.finish ≤ 2000 := by
  intro P; dsimp only [P]; simp only [compQCount_eq_ast]; auto_ast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem redFSAuthDFPaperMultiBucketCoin_qCount_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (L B Δcka Δbucket qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool) :
    let R := Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs.ckaCoinBranchDFRed
      ℓ Pt C Dh encPt encT idOf lam B
      (CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg L B Δcka Δbucket qep
        maxSkip true la tL par)
      (CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg L B Δcka Δbucket qep
        maxSkip false la tL par)
    compQCount ckaOpQ ckaSampQ routerQCap R.init +
      compQCount ckaOpQ ckaSampQ routerQCap R.handle +
      compQCount ckaOpQ ckaSampQ routerQCap R.finish ≤ 3250 := by
  intro R; dsimp only [R]; simp only [compQCount_eq_ast]; auto_ast

end EngineQCount

end Computational.Proofs.WordRAM.Session.TightAdviceSitesOdfEngine
