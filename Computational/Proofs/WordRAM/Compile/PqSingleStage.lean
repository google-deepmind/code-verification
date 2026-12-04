/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqQueryInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSimOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWordSpecSum  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWordAtomic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.LoopBaseExt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.UnifSamp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqOpCode  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.AtomicTablesHonest -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.IoCapTables -- proof-setup: allow-public-import

/-!
# Single-stage PQXDH codec-side wiring (`PqSingleStage`)

Untrusted, proof-side only. Fixes the concrete PQXDH compilation components

* macro table `pqM w := opSampMacros w pqAtomicOps pqAtomicSamplers pqOpEnc pqOpDec`,
* base `ExtCode` `pqE w hw := macroExtCode (loopBase pqAtomicOps) (wordMacroSpecSum …)`,
* control-hole `ExtCodeC` `pqEC I hI tc w B := concreteTagExtCodeC (atomicSampCode w pqSampId hI)
  (pqQueryTagCode I w B tc.enc)`,

and proves, for every `PqShape` interface `I` over `pqAtomicSamplers`, every tag code `tc` and every
single-stage reduction `R` with `RedQueriesIn (TagSmall w tc.enc) R`:

* `pq_extOK`: `ExtOK w (pqM w) sEnc 35 (pqE w hw)`;
* `pq_gen`: `RedGenOK1 35 w (pqM w) sEnc (fsWordA w B_A I) (pqE w hw) (pqEC …) R` under the word
  codecs `wordSigmaCodec w I.dom tc.enc tc.dec` / `wordAnsCodec …` (`64 ≤ w ≤ 192`, `Fits w B_A`);
* `pq_hsc` / `pq_hqc'`: the sampler / query time premises of `g5_e2eSum`;
* `pq_g5`: the `g5_e2eSum` conclusion for `(pqE w hw, pqEC …)`;
* `pq_codecSide`: `pq_gen ∧ pq_g5` in one statement.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqSingleStage

open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum SiteW)
open Computational.Proofs.ReductionDsl.CostAlg.RedHonest (runWidth)

open OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros Fits)
open _root_.ReductionDsl (Sig Ty Ops Iface SigCodec Env GameCodec CostedReduction pqAtomicSig
  pqAtomicOps pqAtomicSamplers atomicBaseSamplers AtomicBaseUnif opSampMacros wordSigmaCodec
  wordAnsCodec)
open Computational.Proofs.WordRAM.DslBitCodecProofs (atomicSig_lawful lawfulBitCodec_empty)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode ExtOK)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC CompXB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode concreteTagExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1 compileRed35 ramTime)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn gen_of_extOKC1_on)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC)
open Computational.Proofs.WordRAM.Compile.MacroExt (macroW0 macroExtCode)
open Computational.Proofs.WordRAM.Compile.MacroWordSpecSum (wordMacroSpecSum g5_e2eSum)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (atomicLeafIO_empty pqAtomicOps_shape)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase macroLoopExtOK)
open Computational.Proofs.WordRAM.Compile.UnifSamp (UnifBaseSampImpl atomicSampCode
  atomicSampCode_ok35' atomicSampCode_XS)
open Computational.Proofs.WordRAM.Compile.PqOpCode (pqOpEnc pqOpDec pqOpDec_enc' pqSampId
  pqOpDec_sampId)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqQueryTagCode TagSmall
  pqQueryTagOKLoose_wire)
open Computational.Proofs.WordRAM.Compile.PqHqc (pbTy encode_uint8_list_length)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode PqShape tyFlat_of_pbTy
  noNatTbl_of_pbTy)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (fsWordA wfin wfit wfin_of_wfit)
open Computational.Proofs.WordRAM.Compile.MacroE2E (kappa54)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec)

/-! ## 1. Fixed components -/

theorem pqLawful : Computational.Proofs.WordRAM.DslBitCodecProofs.SigCodec.Lawful pqAtomicSig :=
  atomicSig_lawful 0 Empty lawfulBitCodec_empty

/-- The PQXDH macro table: atomic pure ops and base samplers under `pqOpEnc` / `pqOpDec`. -/
abbrev pqM (w : Nat) : RAMMacros := opSampMacros w pqAtomicOps pqAtomicSamplers pqOpEnc pqOpDec

/-- The PQXDH base `ExtCode` (loop templates plus word op macros). -/
@[expose] def pqE (w : Nat) (hw : 64 ≤ w) : ExtCode pqAtomicOps :=
  macroExtCode (loopBase pqAtomicOps)
    (wordMacroSpecSum (X := pqAtomicSamplers) w (show macroW0 ≤ w from hw) pqLawful (atomicLeafIO_empty 0) pqOpEnc
      pqOpDec pqOpDec_enc' pqAtomicOps_shape.noTbl)

/-- Base-sampler macro contract of `pqM w`. -/
@[expose] def pqSampImpl (w : Nat) :
    UnifBaseSampImpl (S := pqAtomicSig) AtomicBaseUnif.sort AtomicBaseUnif.cost w (pqM w) :=
  UnifBaseSampImpl.ofOpSampMacros w pqAtomicOps pqSampId pqOpEnc pqOpDec pqOpDec_sampId

variable {ι : Type} {T : OracleSpec ι}

/-- The PQXDH control-hole `ExtCodeC` on interface `I` with tag code `tc` and answer bound `B`. -/
@[expose] def pqEC (I : Iface pqAtomicSig T) (hI : I.smp = atomicBaseSamplers 0 Empty) (tc : TagCode I.Tag)
    (w B : Nat) : ExtCodeC pqAtomicOps I :=
  concreteTagExtCodeC (atomicSampCode w pqSampId hI) (pqQueryTagCode I w B tc.enc)

/-! ## 2. Generic facts -/

theorem pq_extOK (w : Nat) (hw : 64 ≤ w) : ExtOK w (pqM w) sEnc 35 (pqE w hw) :=
  macroLoopExtOK (B := 35) _ (by omega)

theorem wfit_pbytes (n : ℕ+) : wfit (Ty.base (S := pqAtomicSig) (.pbytes n)) := by
  intro x
  show (x.length + n - 1) / n ≤
    (@BitCodec.encode _ (MainSecurity.instBitCodecList (α := UInt8)) x).length
  rw [encode_uint8_list_length]
  apply Nat.div_le_of_le_mul
  have hn : 1 ≤ (n : Nat) := n.pos
  have : (n : Nat) * (9 * x.length + 1) = 9 * ((n : Nat) * x.length) + n := by ring
  rw [this]
  have : x.length ≤ (n : Nat) * x.length := Nat.le_mul_of_pos_left _ hn
  omega

theorem wfit_of_pbTy : ∀ (t : Ty pqAtomicSig), pbTy t = true → wfit t
  | .base b, h => by
    cases b with
    | pbytes n => exact wfit_pbytes n
    | _ => simp [pbTy] at h
  | .unit, _ => trivial
  | .bool, _ => trivial
  | .opt t, h => wfit_of_pbTy t (by simpa [pbTy] using h)
  | .prod t u, h => by
    simp only [pbTy, Bool.and_eq_true] at h
    exact ⟨wfit_of_pbTy t h.1, wfit_of_pbTy u h.2⟩
  | .nat, h | .sum _ _, h | .list _, h | .tbl _, h => by simp [pbTy] at h

variable {I : Iface pqAtomicSig T}

/-- **`hsc`** for `pqEC`: every sampler site costs `6 ≤ κ · sCost`. -/
theorem pq_hsc (hI : I.smp = atomicBaseSamplers 0 Empty) (tc : TagCode I.Tag) (w B B_A c q : Nat) :
    ∀ s x, (I.smp.sDom s).Fits (runWidth c q (2 * B_A + 1)) x →
      (pqEC I hI tc w B).sampX s x ≤
        (SiteW.honest (O := pqAtomicOps) (I := I) kappa54 (runWidth c q (2 * B_A + 1))).s s := by
  intro s x _
  have hX : (pqEC I hI tc w B).sampX s x = 6 := by
    show (atomicSampCode w pqSampId hI).XS s x + 6 = 6
    rw [atomicSampCode_XS]
  rw [hX]
  have key : ∀ (X : ReductionDsl.Samplers pqAtomicSig), X = atomicBaseSamplers 0 Empty →
      ∀ s : X.Samp, 1 ≤ X.sCost s := by
    rintro X rfl s
    rcases s with _ | _ | b
    · exact le_rfl
    · exact Nat.le_add_left _ _
    · cases b <;> decide
  have hc := key _ hI s
  simp only [SiteW.honest, SiteW.smul, SiteW.add, SiteW.costSites, SiteW.ioSites, kappa54]
  omega

/-- **`hqc`** for `pqEC` on a `PqShape` interface (`0 < w ≤ 192`, all tags). -/
theorem pq_hqc' (hS : PqShape I) (hI : I.smp = atomicBaseSamplers 0 Empty) (tc : TagCode I.Tag)
    {w : Nat} (hw0 : 0 < w) (hw : w ≤ 192) (B c q : Nat) :
    ∀ g x, (I.dom g).Fits (runWidth c q (2 * B + 1)) x →
      (pqEC I hI tc w B).queryX g x ≤
        (SiteW.honest (O := pqAtomicOps) (I := I) kappa54 (runWidth c q (2 * B + 1))).q g :=
  hS.hqc pqAtomicOps hw0 hw B tc _ c q

/-! ## 3. `RedGenOK1` -/

variable {κ' : Type} {G : OracleSpec κ'} {Cd : GameCodec pqAtomicSig G}
  {rIn aIn aOut out : Ty pqAtomicSig}

/-- **Codec-side `RedGenOK1`** (`B = 35`) for a single-stage PQ reduction on a `PqShape`
interface, given `RedQueriesIn (TagSmall w tc.enc) R`. -/
theorem pq_gen (hS : PqShape I) (hI : I.smp = atomicBaseSamplers 0 Empty) (tc : TagCode I.Tag)
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (w : Nat) (hw : 64 ≤ w)
    (hw' : w ≤ 192) (B_A : Nat) (hB : Fits w B_A) (hU : RedQueriesIn (TagSmall w tc.enc) R) :
    letI := wordSigmaCodec w I.dom tc.enc tc.dec
    letI : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
      wordAnsCodec w I.dom I.cod tc.enc tc.dec
    RedGenOK1 35 w (pqM w) sEnc (fsWordA w B_A I) (pqE w hw) (pqEC I hI tc w B_A) R :=
  letI := wordSigmaCodec w I.dom tc.enc tc.dec
  letI : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
    wordAnsCodec w I.dom I.cod tc.enc tc.dec
  gen_of_extOKC1_on (pqE w hw) (atomicSampCode w pqSampId hI)
    (pqQueryTagCode I w B_A tc.enc) (TagSmall w tc.enc) R (by omega) (pq_extOK w hw)
    (atomicSampCode_ok35' (pqSampImpl w) _ (by omega) hI)
    (fun g hg => pqQueryTagOKLoose_wire (by omega) pqLawful tc.enc tc.dec g (tc.dec_enc g) hg
      (tyFlat_of_pbTy _ (hS.dom g)) (noNatTbl_of_pbTy _ (hS.dom g))
      (tyFlat_of_pbTy _ (hS.cod g)) (noNatTbl_of_pbTy _ (hS.cod g)) hB)
    hU le_rfl (by omega)

/-! ## 4. `g5_e2eSum` instance -/

/-- **`g5_e2eSum` for the concrete PQ components** (`pqE`, `pqEC`) on a `PqShape` interface. -/
theorem pq_g5 (hS : PqShape I) (hI : I.smp = atomicBaseSamplers 0 Empty) (tc : TagCode I.Tag)
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (w : Nat) (hw : 64 ≤ w)
    (hw' : w ≤ 192) (B_A c q : Nat)
    (hcI : R.init.cost ≤ c ∧ R.init.nq ≤ c) (hcS : R.handle.cost ≤ c ∧ R.handle.nq ≤ c)
    (hcF : R.finish.cost ≤ c ∧ R.finish.nq ≤ c) :
    let E := pqE w hw
    let EC := pqEC I hI tc w B_A
    let A := fsWordA w B_A I
    let W₂ := runWidth c q (2 * B_A + 1)
    let xI := compSum (SiteW.honest (O := pqAtomicOps) (I := I) kappa54 W₂) R.init
    let xS := compSum (SiteW.honest (O := pqAtomicOps) (I := I) kappa54 W₂) R.handle
    let xF := compSum (SiteW.honest (O := pqAtomicOps) (I := I) kappa54 W₂) R.finish
    let costBudget := kappa54 * (R.totalCost q + R.ioTotal q W₂)
    (∃ X', CompXB A E EC R.init X' ∧
      ∀ W0, W0 ≤ runWidth c q B_A → ∀ ρ, Env.Fits W0 ρ → X' ρ ≤ xI) ∧
    (∃ X', CompXB A E EC R.handle X' ∧
      ∀ W0, W0 ≤ runWidth c q B_A → ∀ ρ, Env.Fits W0 ρ → X' ρ ≤ xS) ∧
    (∃ X', CompXB A E EC R.finish X' ∧
      ∀ W0, W0 ≤ runWidth c q B_A → ∀ ρ, Env.Fits W0 ρ → X' ρ ≤ xF) ∧
    xI + q * xS + xF ≤ costBudget ∧
    ∀ (cc : CodecCode pqAtomicSig) (FB HB dst cC cC0 n : Nat), cc.tD + cc.tS ≤ cC * (n + 1) + cC0 →
      let P := compileRed35 w E EC R (codecRC w E EC R cc FB HB dst xI xS xF)
      P.tInit + q * P.tStep + P.tFin ≤
          36 * costBudget + (2 * cC + 2 * cC0 + 18) * (q + 1) * (n + 1) + 15 ∧
        (2 * cC + 2 * cC0 + 18 ≤ 1024 → P.tInit + q * P.tStep + P.tFin ≤ ramTime costBudget q n) :=
  g5_e2eSum (X := pqAtomicSamplers) pqAtomicOps_shape pqLawful (atomicLeafIO_empty 0) pqOpEnc
    pqOpDec pqOpDec_enc' (loopBase pqAtomicOps) (pqEC I hI tc w B_A)
    (_root_.ReductionDsl.atomicSig_ioCapSound 0 Empty)
    (_root_.ReductionDsl.atomicPureOps_sizeHonest 0 Empty)
    (hI ▸ _root_.ReductionDsl.atomicBaseSamplers_sizeHonest 0 Empty) B_A
    (fun g => wfin_of_wfit _ (wfit_of_pbTy _ (hS.cod g))) (fun g => wfit_of_pbTy _ (hS.cod g))
    R c q hcI hcS hcF (pq_hsc hI tc w B_A B_A c q)
    (pq_hqc' hS hI tc (by omega) hw' B_A c q) w hw

/-! ## 5. The single-stage codec-side closed lemma -/

/-- **Single-stage codec-side closed lemma.** For a `PqShape` interface over `pqAtomicSamplers`,
an injective tag code `tc`, and a single-stage reduction `R` all of whose static query tags are
word-sized (`RedQueriesIn (TagSmall w tc.enc) R`): `RedGenOK1` (`B = 35`) for the concrete PQ
components under the word codecs, and the `g5_e2eSum` conclusion. Open only: `Fits w B_A` and the
cost bounds `c` (and the fits/reach fields consumed downstream). -/
theorem pq_codecSide (hS : PqShape I) (hI : I.smp = atomicBaseSamplers 0 Empty)
    (tc : TagCode I.Tag) (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (w : Nat)
    (hw : 64 ≤ w) (hw' : w ≤ 192) (B_A : Nat) (hB : Fits w B_A)
    (hU : RedQueriesIn (TagSmall w tc.enc) R) (c q : Nat)
    (hcI : R.init.cost ≤ c ∧ R.init.nq ≤ c) (hcS : R.handle.cost ≤ c ∧ R.handle.nq ≤ c)
    (hcF : R.finish.cost ≤ c ∧ R.finish.nq ≤ c) :
    (letI := wordSigmaCodec w I.dom tc.enc tc.dec
     letI : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
       wordAnsCodec w I.dom I.cod tc.enc tc.dec
     RedGenOK1 35 w (pqM w) sEnc (fsWordA w B_A I) (pqE w hw) (pqEC I hI tc w B_A) R) ∧
    ExtOK w (pqM w) sEnc 35 (pqE w hw) ∧
    (∃ X', CompXB (fsWordA w B_A I) (pqE w hw) (pqEC I hI tc w B_A) R.init X' ∧
      ∀ W0, W0 ≤ runWidth c q B_A → ∀ ρ, Env.Fits W0 ρ → X' ρ ≤
        compSum (SiteW.honest (O := pqAtomicOps) (I := I) kappa54 (runWidth c q (2 * B_A + 1)))
          R.init) ∧
    (∃ X', CompXB (fsWordA w B_A I) (pqE w hw) (pqEC I hI tc w B_A) R.handle X' ∧
      ∀ W0, W0 ≤ runWidth c q B_A → ∀ ρ, Env.Fits W0 ρ → X' ρ ≤
        compSum (SiteW.honest (O := pqAtomicOps) (I := I) kappa54 (runWidth c q (2 * B_A + 1)))
          R.handle) ∧
    (∃ X', CompXB (fsWordA w B_A I) (pqE w hw) (pqEC I hI tc w B_A) R.finish X' ∧
      ∀ W0, W0 ≤ runWidth c q B_A → ∀ ρ, Env.Fits W0 ρ → X' ρ ≤
        compSum (SiteW.honest (O := pqAtomicOps) (I := I) kappa54 (runWidth c q (2 * B_A + 1)))
          R.finish) ∧
    ∀ (cc : CodecCode pqAtomicSig) (FB HB dst cC cC0 n : Nat), cc.tD + cc.tS ≤ cC * (n + 1) + cC0 →
      let W₂ := runWidth c q (2 * B_A + 1)
      let xI := compSum (SiteW.honest (O := pqAtomicOps) (I := I) kappa54 W₂) R.init
      let xS := compSum (SiteW.honest (O := pqAtomicOps) (I := I) kappa54 W₂) R.handle
      let xF := compSum (SiteW.honest (O := pqAtomicOps) (I := I) kappa54 W₂) R.finish
      let costBudget := kappa54 * (R.totalCost q + R.ioTotal q W₂)
      let P := compileRed35 w (pqE w hw) (pqEC I hI tc w B_A) R
        (codecRC w (pqE w hw) (pqEC I hI tc w B_A) R cc FB HB dst xI xS xF)
      P.tInit + q * P.tStep + P.tFin ≤
          36 * costBudget + (2 * cC + 2 * cC0 + 18) * (q + 1) * (n + 1) + 15 ∧
        (2 * cC + 2 * cC0 + 18 ≤ 1024 → P.tInit + q * P.tStep + P.tFin ≤ ramTime costBudget q n) := by
  obtain ⟨h1, h2, h3, _, h5⟩ := pq_g5 hS hI tc R w hw hw' B_A c q hcI hcS hcF
  exact ⟨pq_gen hS hI tc R w hw hw' B_A hB hU, pq_extOK w hw, h1, h2, h3, h5⟩

end Computational.Proofs.WordRAM.Compile.PqSingleStage
