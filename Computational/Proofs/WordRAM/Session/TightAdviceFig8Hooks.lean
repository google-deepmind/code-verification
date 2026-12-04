/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds  -- proof-setup: allow-public-import shifted DF shallow programs appear in exported theorem signatures
public import Computational.Proofs.ReductionDsl.SM.RedCKA  -- proof-setup: allow-public-import redCKAPriv* appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.RedFS  -- proof-setup: allow-public-import redFSPrivUni* appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.RedPRNG  -- proof-setup: allow-public-import redPRNGPriv* appear in exported signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros  -- proof-setup: allow-public-import ckaOpL/ckaOpW/ckaSampL appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceWeight  -- proof-setup: allow-public-import cWeight appears in exported theorem signatures
import Computational.Proofs.WordRAM.Session.TightAdviceAstBridge

/-!
# Sharp `cWeight` Bounds for the 9 Non-Bucket `Fig8` / `OuterDF` Shallow Reductions (`Session/TightAdviceFig8Hooks`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Discharges all 9 exported `*_cw_le` bounds directly via `Auto.AstMetric` + `Auto.AstTactic.auto_ast`
in O(|DAG|), superseding `TightAdviceFig8Engine`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.SM.Construction (Header)
open Computational.Proofs.WordRAM.Session.TightAdviceWeight (cWeight)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros (ckaOpL ckaOpW ckaSampL)
open Computational.Proofs.WordRAM.Session.TightAdviceAstBridge (cWeightForm_eq_ast)

namespace Computational.Proofs.WordRAM.Session.TightAdviceFig8Hooks

section HooksAndInits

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
theorem redCKAPrivProg_cw_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    let P := CryptoGames.SM.Construction.redCKAPrivProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip tL t
    cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.init +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.handle +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.finish ≤ 370000000 := by
  intro P; dsimp only [P, cWeight]; simp only [cWeightForm_eq_ast]; auto_ast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem redCKAPrivUProg_cw_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (i : ℕ) :
    let P := CryptoGames.SM.Construction.redCKAPrivUProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip tL i
    cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.init +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.handle +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.finish ≤ 370000000 := by
  intro P; dsimp only [P, cWeight]; simp only [cWeightForm_eq_ast]; auto_ast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem redPRNGPrivProg_cw_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    let P := CryptoGames.SM.Construction.redPRNGPrivProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip tL t
    cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.init +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.handle +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.finish ≤ 350000000 := by
  intro P; dsimp only [P, cWeight]; simp only [cWeightForm_eq_ast]; auto_ast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem redFSPrivUniProg_cw_le (L B Δcka qep maxSkip t : ℕ) :
    let P := CryptoGames.SM.Construction.redFSPrivUniProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip t
    cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.init +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.handle +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.finish ≤ 610000000 := by
  intro P; dsimp only [P, cWeight]; simp only [cWeightForm_eq_ast]; auto_ast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem redFSPrivUniCoinProg_cw_le (L B Δcka qep maxSkip t : ℕ) :
    let P := CryptoGames.SM.Construction.redFSPrivUniCoinProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip t
    cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.init +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.handle +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.finish ≤ 610000000 := by
  intro P; dsimp only [P, cWeight]; simp only [cWeightForm_eq_ast]; auto_ast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem redCKAAuthDFPaperProg_cw_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    let P := CryptoGames.SM.Construction.redCKAAuthDFPaperProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip tL t
    cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.init +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.handle +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.finish ≤ 445000000 := by
  intro P; dsimp only [P, cWeight]; simp only [cWeightForm_eq_ast]; auto_ast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem redCKAAuthDFShiftedPaperGenProg_cw_le (L B Δcka qep maxSkip l tStarH tStar : ℕ) :
    let P := CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
      (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
      (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
      (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI)
      (sampK := sampK) L B Δcka qep maxSkip l tStarH tStar
    cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.init +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.handle +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.finish ≤ 515000000 := by
  intro P; dsimp only [P, cWeight]; simp only [cWeightForm_eq_ast]; auto_ast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem redPRNGAuthDFPaperProg_cw_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    let P := CryptoGames.SM.Construction.redPRNGAuthDFPaperProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip tL t
    cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.init +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.handle +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.finish ≤ 415000000 := by
  intro P; dsimp only [P, cWeight]; simp only [cWeightForm_eq_ast]; auto_ast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem redPRNGAuthDFShiftedPaperGenProg_cw_le (L B Δcka qep maxSkip l tStar : ℕ) (authH : Bool) :
    let P := CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
      (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
      (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
      (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI)
      (sampK := sampK) L B Δcka qep maxSkip l tStar authH
    cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.init +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.handle +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.finish ≤ 455000000 := by
  intro P; dsimp only [P, cWeight]; simp only [cWeightForm_eq_ast]; auto_ast

end HooksAndInits

end Computational.Proofs.WordRAM.Session.TightAdviceFig8Hooks
