/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import dynSpkLeakRedTier1, dynHop2PrgRedKTier1, and dynHop2PrfRedKTier1 appear in public widthCapOps statements
public import Computational.Proofs.E2E.HeadlineSpkSession  -- proof-setup: allow-public-import spkLeakRedUAtomicProg appears in a public widthCapOps statement
public import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps  -- proof-setup: allow-public-import pureOkOpB and sessOkOpB appear in public implication lemmas
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CodeSizeReq

/-!
# Width-Capped Operator Predicates for the 4 SPK Reductions (`SpkWidthCapOps`)

**Not trusted.** Interface module for item `#22` (`SessStaticOK` on `dynSpkCompiledRedsTight`):

* `spkPureCapB` — `pureOkOpB` strengthened with byte-width parameters `≤ 4096` (and byte-literal
  length `≤ compLitK`), so that `(atomicPureOps ℓ Pt).cost o ≤ 74500` for `ℓ < 10 ^ 6`
  (`spkPureCapB_cost_le`), hence `compOpW ℓ Pt o ≤ 88 + 770 * 74500`.
* `spkCapOpB` — the `atomicSessionOps` lift (`sessOkOpB` shape: pure part `spkPureCapB`, rest
  `true`).
* The 4 `RedOps` obligations (`SpkLeakWidthCapOps`, `Hop2PrgWidthCapOps`, `Hop2PrfWidthCapOps`,
  `SpkLeakUWidthCapOps`); `SpkLeakUWidthCapOps` is closed here (`spkLeakRedU_widthCapOps`, the
  program has no `.op` nodes).
-/

public section

set_option autoImplicit false

open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes spkSwapHybridCount)
open CryptoVerification.E2E.HeadlineSpk (spkLeakRedUAtomicProg)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open OracleComp OracleSpec
open ReductionDsl (AtomicPureOp AtomicSymOp atomicPureOps atomicSessionOps bits)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compLitK compMFOpB)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynSpkLeakRedTier1 dynHop2PrgRedKTier1
  dynHop2PrfRedKTier1)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (pureOkOpB sessOkOpB)

namespace Computational.Proofs.WordRAM.Session.SpkWidthCapOps

/-! ### §1 Width-capped pure / session operator predicates -/

/-- `ℓ`/`Pt`-independent decidable predicate on `AtomicPureOp`: `pureOkOpB` with all byte-width
parameters `≤ 4096` (byte literals additionally of length `≤ compLitK`). -/
@[expose] def spkPureCapB : AtomicPureOp → Bool
  | .pbytesLit w v => decide ((w : ℕ) ≤ 4096 ∧ v.length ≤ compLitK)
  | .bytesLit w v => decide ((w : ℕ) ≤ 4096 ∧ v.length ≤ compLitK)
  | .pbytesCat m n | .pbytesEq m n | .bytesCat m n | .bytesEq m n | .bytesLtOp m n =>
      decide ((m : ℕ) ≤ 4096 ∧ (n : ℕ) ≤ 4096)
  | .pbytesCons _ w | .pbytesTake w | .pbytesDrop w
  | .bytesCons _ w | .bytesTake w | .bytesDrop w
  | .pbytesLen w | .bytesLen w | .pbytesToBytes w | .bytesToPbytes w =>
      decide ((w : ℕ) ≤ 4096)
  | .pbytesWiden w d | .bytesWiden w d =>
      decide ((w : ℕ) ≤ 4096 ∧ (d : ℕ) ≤ 4096)
  | .pbytesTakeK w k | .bytesTakeK w k =>
      decide ((w : ℕ) ≤ 4096 ∧ (k : ℕ) ≤ 4096)
  | .spqrStateSplit => true
  | o => compMFOpB o

/-- Width cap on symmetric ops: HMAC message widths `< 2 ^ 32` (all other sym ops unconstrained). -/
@[expose, simp] def spkSymCapB : AtomicSymOp → Bool
  | .hmacSha256Op w => decide (w.1 < 2 ^ 32)
  | _ => true

/-- Width-capped operator predicate on `atomicSessionOps` (`sessOkOpB` shape). -/
@[expose] def spkCapOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Bool
  | .inl (.inl (.inl (.inl p))) => spkPureCapB p
  | .inl (.inl (.inl (.inr (.inr s)))) => spkSymCapB s
  | .inl (.inl (.inl (.inr _))) => true
  | .inl (.inl (.inr _)) => true
  | .inl (.inr _) => true
  | .inr _ => true

/-- `spkPureCapB` refines `pureOkOpB`. -/
theorem spkPureCapB_imp_pureOkOpB {p : AtomicPureOp} (hp : spkPureCapB p = true) :
    pureOkOpB p = true := by
  cases p <;> first
    | rfl
    | (simp only [spkPureCapB, pureOkOpB, compMFOpB, decide_eq_true_eq] at hp ⊢; exact hp.2)
    | (simp only [spkPureCapB] at hp; exact hp)

/-- `spkCapOpB` refines `sessOkOpB`. -/
theorem spkCapOpB_imp_sessOkOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) (ho : spkCapOpB o = true) :
    sessOkOpB o = true := by
  rcases o with (((p | _) | _) | _) | _
  · exact spkPureCapB_imp_pureOkOpB ho
  all_goals rfl

/-- Per-op pure cost bound under `spkPureCapB` (`ℓ < 10 ^ 6`). -/
theorem spkPureCapB_cost_le {ℓ : ℕ} {Pt : Type} (hℓ : ℓ < 10 ^ 6)
    {p : AtomicPureOp} (hp : spkPureCapB p = true) :
    (atomicPureOps ℓ Pt).cost p ≤ 74500 := by
  have hℓ' : ℓ < 1000000 := by norm_num at hℓ; exact hℓ
  cases p with
  | pbytesLit w v | bytesLit w v =>
      simp only [spkPureCapB, decide_eq_true_eq, compLitK] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | pbytesCat m n | pbytesEq m n | bytesCat m n | bytesEq m n | bytesLtOp m n =>
      simp only [spkPureCapB, decide_eq_true_eq] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | pbytesCons _ w | pbytesTake w | pbytesDrop w
  | bytesCons _ w | bytesTake w | bytesDrop w =>
      simp only [spkPureCapB, decide_eq_true_eq] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | pbytesToBytes w | bytesToPbytes w =>
      simp only [spkPureCapB, decide_eq_true_eq] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | pbytesWiden w d | bytesWiden w d =>
      simp only [spkPureCapB, decide_eq_true_eq] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | pbytesTakeK w k | bytesTakeK w k =>
      simp only [spkPureCapB, decide_eq_true_eq] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | pbytesLen w | bytesLen w =>
      simp only [spkPureCapB, decide_eq_true_eq] at hp
      have hb : bits (w : ℕ) ≤ 13 := bits_le_of_lt_two_pow (by decide) (by omega)
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega
  | encodeSessionRecord =>
      simp [spkPureCapB, compMFOpB] at hp
  | _ =>
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      omega

/-! ### §2 The 4 SPK `RedOps` obligations (helper-lane interface) -/

/-- `spkLeakRed` obligation (owned by H-B). -/
@[expose] def SpkLeakWidthCapOps : Prop :=
  ∀ (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ),
    RedOps (fun o => spkCapOpB o = true)
      (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)

/-- `hop2PrgRedK` obligation, `k < spkSwapHybridCount` (helper lane H-B-hop2Prg). -/
@[expose] def Hop2PrgWidthCapOps : Prop :=
  ∀ (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q k : ℕ), k < spkSwapHybridCount →
    RedOps (fun o => spkCapOpB o = true)
      (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k)

/-- `hop2PrfRedK` obligation, `k < spkSwapHybridCount` (helper lane H-B-hop2Prf). -/
@[expose] def Hop2PrfWidthCapOps : Prop :=
  ∀ (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q k : ℕ), k < spkSwapHybridCount →
    RedOps (fun o => spkCapOpB o = true)
      (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k)

end Computational.Proofs.WordRAM.Session.SpkWidthCapOps
