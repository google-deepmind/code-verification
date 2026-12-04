/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs  -- proof-setup: allow-public-import redPRNGAuthDFPaperBucketSplitProgGen appears in exported theorem
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA  -- proof-setup: allow-public-import redCKAAuthDFPaperBucketProgGen appears in exported theorem
public import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds  -- proof-setup: allow-public-import dummyPrngDFShallowProg appears in exported theorem
public import Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros  -- proof-setup: allow-public-import ckaOpL / ckaOpW / ckaSampL appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceWeight  -- proof-setup: allow-public-import cWeight appears in exported theorem signatures
import Computational.Proofs.WordRAM.Session.TightAdviceAstBridge

/-!
# Sharp `cWeight` Bounds for Bucket `OuterDF` Reductions `B_cka_u` & `B_prng_u` (`TightAdviceOuterDFBucketEngine`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Discharges `redCKAAuthDFPaperBucketProgGen_cw_le`, `redPRNGAuthDFPaperBucketSplitProgGen_cw_le`,
and `dummyPrngDFShallowProg_cw_le` directly via `Auto.AstMetric` + `Auto.AstTactic.auto_ast`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM.Construction (Header)
open Computational.Proofs.WordRAM.Session.TightAdviceWeight (cWeight)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros (ckaOpL ckaOpW ckaSampL)
open Computational.Proofs.WordRAM.Session.TightAdviceAstBridge (cWeightForm_eq_ast)

namespace Computational.Proofs.WordRAM.Session.TightAdviceOuterDFBucketEngine

section BucketShallowCW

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
theorem redCKAAuthDFPaperBucketProgGen_cw_le (L B Δcka Δbucket qep maxSkip : ℕ)
    (tL : Option ℕ) (par : Bool) :
    let P := CryptoGames.SM.Construction.redCKAAuthDFPaperBucketProgGen
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
      (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
      (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
      (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka Δbucket qep maxSkip tL par
    cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.init +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.handle +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.finish ≤ 360000000 := by
  intro P; dsimp only [P, cWeight]; simp only [cWeightForm_eq_ast]; auto_ast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem redPRNGAuthDFPaperBucketSplitProgGen_cw_le (L B Δcka Δbucket qep maxSkip : ℕ)
    (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) :
    let P := CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProgGen
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive)
      (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender)
      (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive)
      (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka Δbucket qep maxSkip tL par gMain t0
    cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.init +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.handle +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.finish ≤ 470000000 := by
  intro P; dsimp only [P, cWeight]; simp only [cWeightForm_eq_ast]; auto_ast

end BucketShallowCW

section DummyPrng

theorem dummyPrngDFShallowProg_cw_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) :
    let P := Computational.Proofs.SessionCostedFig8.DFProgBucketBounds.dummyPrngDFShallowProg
      (Pt := Pt) Dh encPt C ℓ encT idOf lam
    cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.init +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.handle +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.finish ≤ 600000 := by
  intro P; dsimp only [P, cWeight]; simp only [cWeightForm_eq_ast]; auto_ast

end DummyPrng

end Computational.Proofs.WordRAM.Session.TightAdviceOuterDFBucketEngine
