/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMinEq  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqQueryTight  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.MacroOpSlope

/-!
# Run-local PQ site weights (`PqDynSites`, E8.4 option (c), generic part)

Untrusted, proof-side only. The PQ instance of `DynSites` for the length-first base code `pqEMin`
and the tight query code `pqECT`:

* `pqSz w o x`: the size measure. `bytesEq` / `pbytesEq` on `(x, y)`: `min |x| |y| / w + 1`; every
  other op: the actual I/O words `pqAtomicOps.ioW o x`;
* `pqEMin_opTableOKSize`: `OpTableOKSize (pqEMin w hw).opX opLinB 1377 1377 (pqSz w)`;
* `pqQW I w B g x := (w + 16) * |wordEnc w x| + w + B + 9 * (B / w) + 702` (the tight query extra
  on the actual operand; `B` is the static answer buffer) and `pqECT_queryX_le_pqQW`;
* `pqSD I w B := SiteD.ofSize 1377 1377 (pqSz w) (fun _ _ => 6) (pqQW I w B)`;
* `PqPe e rho`: the per-site guard, only "every charged call is `opLinB`";
* **`pq_xVD`** (the `pq_xV'` copy): `exactX` for `(pqEMin, pqECT)` is a `CompXB` bound, and under
  `SitesOK PqPe` it is at most the run-local sum `dynX (fsWordA w B_A I) (pqSD I w B_A)`;
* `pq_genTMin`: `RedGenOK1` (`B = 35`) for `(pqEMin, pqECT)` (the `pq_genT` analogue).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqDynSites

open OracleSpec
open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface CostedReduction GameCodec AtomicPureOp
  pqAtomicSig pqAtomicOps atomicBaseSamplers wordSigmaCodec wordAnsCodec)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyNodes)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX SitesOK compXB_exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn gen_of_asmOn)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize SiteD dynX exactX_le_dynX_size)
open Computational.Proofs.WordRAM.Compile.PqSitesBudget (opLinB)
open Computational.Proofs.WordRAM.Compile.PqMinEq (pqEMin pqEMin_extOK pqEMin_bytesEq_le
  pqEMin_pbytesEq_le pqEMin_opX_other)
open Computational.Proofs.WordRAM.Compile.PqSingleStage (pqE pqM pqLawful pqSampImpl)
open Computational.Proofs.WordRAM.Compile.PqQueryTight (pqECT pqECT_queryX pqQueryTagCodeT
  queryCodeOKOn_ofTagCode_tight pqQueryTagOKTight_wire)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode PqShape tyFlat_of_pbTy
  noNatTbl_of_pbTy)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (TagSmall capTag pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (fsWordA wfin_of_wfit)
open Computational.Proofs.WordRAM.Compile.UnifSamp (atomicSampCode atomicSampCode_ok35')
open Computational.Proofs.WordRAM.Compile.PqOpCode (pqSampId)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteCompMapCfmCode
  concreteCompMapCfmCode_ok)

/-! ## 1. Size measure and the size-cost op table -/

/-- **PQ size measure.** Length-first blob equality is charged at the shorter operand
(`min |x| |y| / w + 1`); every other op at its actual I/O words. -/
@[expose] def pqSz (w : Nat) : (o : AtomicPureOp) → (pqAtomicOps.dom o).denote → Nat
  | .bytesEq _ _, (x, y) => min (List.length x) (List.length y) / w + 1
  | .pbytesEq _ _, (x, y) => min (List.length x) (List.length y) / w + 1
  | o, x => pqAtomicOps.ioW o x

private theorem other_case (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp) (ho : opLinB o = true)
    (x : (pqAtomicOps.dom o).denote)
    (hn : Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.atomicPureBlobEq? 0 Empty o = none)
    (s : Nat) (hs : s = pqAtomicOps.ioW o x) :
    (pqEMin w hw).opX o x ≤ 1377 * pqAtomicOps.cost o + 1377 * s := by
  rw [pqEMin_opX_other w hw o hn x, hs]
  have h := Computational.Proofs.WordRAM.Compile.MacroOpSlope.pqE_opTableOKHonestOn_lin w hw o ho x
  simp only [_root_.ReductionDsl.Ops.honestCost] at h
  rw [Nat.mul_add] at h
  exact h

private theorem eq_bytes (w : Nat) (hw : 64 ≤ w) (m n : ℕ+)
    (x : (pqAtomicOps.dom (AtomicPureOp.bytesEq m n)).denote) :
    (pqEMin w hw).opX (AtomicPureOp.bytesEq m n) x ≤
      1377 * pqAtomicOps.cost (AtomicPureOp.bytesEq m n) +
        1377 * pqSz w (AtomicPureOp.bytesEq m n) x := by
  obtain ⟨a, b⟩ := x
  have h := pqEMin_bytesEq_le w hw m n a b
  show _ ≤ _ + 1377 * (min a.length b.length / w + 1)
  generalize min a.length b.length / w + 1 = X at *
  omega

private theorem eq_pbytes (w : Nat) (hw : 64 ≤ w) (m n : ℕ+)
    (x : (pqAtomicOps.dom (AtomicPureOp.pbytesEq m n)).denote) :
    (pqEMin w hw).opX (AtomicPureOp.pbytesEq m n) x ≤
      1377 * pqAtomicOps.cost (AtomicPureOp.pbytesEq m n) +
        1377 * pqSz w (AtomicPureOp.pbytesEq m n) x := by
  obtain ⟨a, b⟩ := x
  have h := pqEMin_pbytesEq_le w hw m n a b
  show _ ≤ _ + 1377 * (min a.length b.length / w + 1)
  generalize min a.length b.length / w + 1 = X at *
  omega

/-- **Size-cost op table for `pqEMin`** on `opLinB` at `(1377, 1377)`: length-first `eqB` at the
shorter operand, every other op at its actual I/O words. -/
theorem pqEMin_opTableOKSize (w : Nat) (hw : 64 ≤ w) :
    OpTableOKSize (pqEMin w hw).opX (fun o => opLinB o = true) 1377 1377 (pqSz w) := by
  intro o ho x
  unfold pqSz
  split
  · exact eq_bytes w hw _ _ _
  · exact eq_pbytes w hw _ _ _
  · rename_i h1 h2
    have hn : Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.atomicPureBlobEq? 0 Empty o =
        none := by
      unfold Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.atomicPureBlobEq?
      split
      · exact (h2 _ _ x.1 x.2 rfl HEq.rfl).elim
      · exact (h1 _ _ x.1 x.2 rfl HEq.rfl).elim
      · rfl
    exact other_case w hw o ho x hn _ rfl

/-! ## 2. Query and sampler weights -/

variable {ι : Type} {T : OracleSpec ι}

/-- **Run-local query weight** (actual operand; `B` is the static answer buffer). -/
@[expose] def pqQW (I : Iface pqAtomicSig T) (w B : Nat) (g : I.Tag) (x : (I.dom g).denote) : Nat :=
  (w + 16) * ((I.dom g).wordEnc w x).length + w + B + 9 * (B / w) + 702

/-- The tight query extra on the actual operand. -/
theorem pqECT_queryX_le_pqQW {I : Iface pqAtomicSig T} (hS : PqShape I)
    (hI : I.smp = atomicBaseSamplers 0 Empty) (tc : TagCode I.Tag) {w : Nat} (hw : 64 ≤ w)
    (B : Nat) (g : I.Tag) (x : (I.dom g).denote) :
    (pqECT I hI tc w B).queryX g x ≤ pqQW I w B g x := by
  rw [pqECT_queryX]
  have h := Computational.Proofs.WordRAM.Compile.QueryTight.valFlatQueryXQ_le_tight I
    (w := w) (by omega) (capTag w tc.enc) g (tyFlat_of_pbTy _ (hS.dom g))
    (noNatTbl_of_pbTy _ (hS.dom g)) (pqLenGuardBlk B) 5
    (tG := fun _ => 4) (cG := 4) (fun _ => le_rfl) B x
  have h1 : tyNodes (I.dom g) * (2 * tyNodes (I.dom g) + 8) ≤ 9 * (2 * 9 + 8) :=
    Nat.mul_le_mul (hS.nd g) (by have := hS.nd g; omega)
  have h2 : tyNodes (I.cod g) * (2 * tyNodes (I.cod g) + 28) ≤ 9 * (2 * 9 + 28) :=
    Nat.mul_le_mul (hS.nc g) (by have := hS.nc g; omega)
  change (pqQueryTagCodeT I w B tc.enc g).tS x + (pqQueryTagCodeT I w B tc.enc g).L x +
      2 * ((pqQueryTagCodeT I w B tc.enc g).L x / w) +
      (pqQueryTagCodeT I w B tc.enc g).tG ((pqQueryTagCodeT I w B tc.enc g).L x) +
      (pqQueryTagCodeT I w B tc.enc g).tD ((pqQueryTagCodeT I w B tc.enc g).L x) + 14 + 6 ≤ _
  simp only [pqQueryTagCodeT] at ⊢
  unfold pqQW
  generalize ((I.dom g).wordEnc w x).length = E at *
  have e4 : (1 + E) * w = w + w * E := by ring
  have e5 : (w + 16) * E = w * E + 16 * E := by ring
  rw [e4] at h
  rw [e5]
  omega

/-- The PQ run-local site weights. -/
@[expose] def pqSD (I : Iface pqAtomicSig T) (w B : Nat) : SiteD pqAtomicOps I :=
  SiteD.ofSize 1377 1377 (pqSz w) (fun _ _ => 6) (pqQW I w B)

/-- **The per-site guard**: every charged operator call is `opLinB`. -/
@[expose] def PqPe {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ρ : Env Γ) : Prop :=
  ExprCalls (fun o _ => opLinB o = true) e ρ

/-! ## 3. The run-local fuel bound -/

variable {I : Iface pqAtomicSig T}

/-- **Run-local fuel bound for `(pqEMin, pqECT)`** (the `pq_xV'` copy). `exactX` is a `CompXB`
bound, and at every environment whose charged sites satisfy `PqPe` it is at most the run-local site
sum at `pqSD`. -/
theorem pq_xVD (hS : PqShape I) (hI : I.smp = atomicBaseSamplers 0 Empty) (tc : TagCode I.Tag)
    (w : Nat) (hw : 64 ≤ w) (B_A : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) :
    ∃ X', CompXB (fsWordA w B_A I) (pqEMin w hw) (pqECT I hI tc w B_A) cm X' ∧
      ∀ ρ, SitesOK (fsWordA w B_A I) (fun e ρ => PqPe e ρ) cm ρ →
        X' ρ ≤ dynX (fsWordA w B_A I) (pqSD I w B_A) cm ρ := by
  have hfin : Computational.Proofs.WordRAM.Compile.GsuppFiniteA.GsuppFiniteAll I
      (fsWordA w B_A I) :=
    Computational.Proofs.WordRAM.Compile.GsuppFiniteA.gsuppFiniteAll_fsWordA
      pqLawful w B_A I (fun g => wfin_of_wfit _
        (Computational.Proofs.WordRAM.Compile.PqSingleStage.wfit_of_pbTy _ (hS.cod g)))
  refine ⟨_, compXB_exactX _ _ _ hfin cm, fun ρ hR => ?_⟩
  refine exactX_le_dynX_size _ _ _ hfin (pqEMin_opTableOKSize w hw) _ _
    (fun e ρ => PqPe e ρ) (fun e ρ h => h) ?_ ?_ cm ρ hR
  · intro s Γ' e ρ' _
    have hX : (pqECT I hI tc w B_A).sampX s (e.eval ρ') = 6 := by
      show (atomicSampCode w pqSampId hI).XS s _ + 6 = 6
      rw [Computational.Proofs.WordRAM.Compile.UnifSamp.atomicSampCode_XS]
    rw [hX]
  · intro g Γ' e ρ' _
    exact pqECT_queryX_le_pqQW hS hI tc hw B_A g _

/-! ## 4. `RedGenOK1` for `(pqEMin, pqECT)` -/

variable {κ' : Type} {G : OracleSpec κ'} {Cd : GameCodec pqAtomicSig G}
  {rIn aIn aOut out : Ty pqAtomicSig}

/-- **Codec-side `RedGenOK1`** (`B = 35`) for `(pqEMin, pqECT)` (`pq_genT` with `pqEMin`). -/
theorem pq_genTMin (hS : PqShape I) (hI : I.smp = atomicBaseSamplers 0 Empty) (tc : TagCode I.Tag)
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (w : Nat) (hw : 64 ≤ w)
    (hw' : w ≤ 192) (B_A : Nat) (hB : Fits w B_A) (hU : RedQueriesIn (TagSmall w tc.enc) R) :
    letI := wordSigmaCodec w I.dom tc.enc tc.dec
    letI : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
      wordAnsCodec w I.dom I.cod tc.enc tc.dec
    RedGenOK1 35 w (pqM w) sEnc (fsWordA w B_A I) (pqEMin w hw) (pqECT I hI tc w B_A) R :=
  letI := wordSigmaCodec w I.dom tc.enc tc.dec
  letI : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
    wordAnsCodec w I.dom I.cod tc.enc tc.dec
  gen_of_asmOn (pqEMin w hw) (atomicSampCode w pqSampId hI)
    (Computational.Proofs.WordRAM.Compile.QueryTight.QueryCode.ofTagCodeTight w
      (pqQueryTagCodeT I w B_A tc.enc))
    concreteCompMapCfmCode (TagSmall w tc.enc) R (pqEMin_extOK w hw)
    (atomicSampCode_ok35' (pqSampImpl w) _ (by omega) hI)
    (queryCodeOKOn_ofTagCode_tight (by omega) _
      (fun g hg => pqQueryTagOKTight_wire (by omega) pqLawful tc.enc tc.dec g (tc.dec_enc g) hg
        (tyFlat_of_pbTy _ (hS.dom g)) (noNatTbl_of_pbTy _ (hS.dom g))
        (tyFlat_of_pbTy _ (hS.cod g)) (noNatTbl_of_pbTy _ (hS.cod g)) hB))
    (concreteCompMapCfmCode_ok le_rfl) hU (by omega) (by omega)

end Computational.Proofs.WordRAM.Compile.PqDynSites
