/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqTagCap  -- proof-setup: allow-public-import

/-!
# Macro-free PQ control-hole code on the re-sampled interface (lane L1b, sampler twins)

Untrusted. Twins of `PqQueryTight.pqECT` / `Form1.PqTagCap.pqECTg` whose sampler code is the
macro-free `UnifSampRandAtomic.atomicSampCodeR` (word-by-word `rand`, no `.macro`), stated on an
interface whose samplers are the re-implemented `pqSampR w hw` (S1: `reSampI` of
`atomicBaseSamplers 0 Empty`, equal in distribution by `UnifSampRandAtomic.atomicSampR_deq`).

* `pqSampR w hw := unifSamplersR AtomicBaseUnif.cost (atomicBaseRand 0 Empty w hw)`.
* `atomicSampCodeR_L64`: `SampL C` for `47 ≤ C` at `64 ≤ w` (base blocks `9 + 4 ⌈k/w⌉ ≤ 41`).
* `pqECTgR` / `pqECTR` (`pqECTgR_const`), `pqECTgR_sampX` (`= 6`, i.e. `XS = 0`),
  `pqECTgR_queryX` (same query code as `pqECTg`), `pqECTgR_queryX_le_pqQWg`,
  `pqECTgR_extRC` (`ExtRC 7`), `pqMinGR_compReq_le_size`.
* `pq_xVDgR` (run-local fuel at `pqSDg`, unchanged weights) and `pq_genTMingR` (`RedGenOK1`, `B = 35`,
  sampler `SampCodeOK` for every macro table).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqSampR

open OracleSpec
open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (Ty Iface Samplers GameCodec CostedReduction pqAtomicSig
  pqAtomicOps atomicSig AtomicBaseUnif wordSigmaCodec wordAnsCodec)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn gen_of_asmOn)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqQueryTight (pqQueryTagCodeT
  queryCodeOKOn_ofTagCode_tight)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode PqShape tyFlat_of_pbTy
  noNatTbl_of_pbTy)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (TagSmall)
open Computational.Proofs.WordRAM.Compile.PqSingleStage (pqM pqLawful)
open Computational.Proofs.WordRAM.Compile.PqMinEq (pqEMin pqEMin_extOK)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampL concreteExtCodeC
  concreteCompMapCfmCode concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSamplersR unifSampCodeR_L)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR
  atomicSampCodeR_ok35' atomicCaps_length_le)
open Computational.Proofs.WordRAM.Form1.PqTagCap (fsWordAg pqQueryTagOKTight_wireG)

/-! ## 1. The re-implemented PQ samplers and the `64 ≤ w` length bound -/

/-- The re-implemented (word-by-word) PQ samplers: the `reSampI` of `atomicBaseSamplers 0 Empty`. -/
abbrev pqSampR (w : Nat) (hw : 0 < w) : Samplers pqAtomicSig :=
  unifSamplersR AtomicBaseUnif.cost (atomicBaseRand 0 Empty w hw)

section L64

variable {ℓ : Nat} {Pt : Type} [BitCodec Pt] {ι : Type} {T : OracleSpec ι}

/-- **`SampL C` for `atomicSampCodeR` at `64 ≤ w`, `47 ≤ C`** (a base value is at most `8` words,
so every block has `lS ≤ 9 + 4 · 8 = 41`). -/
theorem atomicSampCodeR_L64 {I : Iface (atomicSig ℓ Pt) T} {C w : Nat} (hw : 64 ≤ w) (hC : 47 ≤ C)
    (hI : I.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)) := by rfl) :
    SampL C (atomicSampCodeR w (by omega) hI) :=
  unifSampCodeR_L _ (by omega)
    (fun b => by
      have := atomicCaps_length_le (w := w) (k := 8) (by omega) (by omega) b
      show 4 * (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicCaps w b).length + 15
        ≤ C
      omega) hI

end L64

/-! ## 2. The control-hole code twin & `RedGenOK1` -/

variable {ι : Type} {T : OracleSpec ι}

/-- **Per-tag tight PQ control-hole `ExtCodeC`, macro-free sampler** (twin of `pqECTg`). -/
@[expose] def pqECTgR (I : Iface pqAtomicSig T) (w : Nat) (hw : 0 < w) (hI : I.smp = pqSampR w hw)
    (tc : TagCode I.Tag) (Bg : I.Tag → Nat) : ExtCodeC pqAtomicOps I :=
  concreteExtCodeC (atomicSampCodeR w hw hI)
    (Computational.Proofs.WordRAM.Compile.QueryTight.QueryCode.ofTagCodeTight w
      (fun g => pqQueryTagCodeT I w (Bg g) tc.enc g))

section Sites

variable {I : Iface pqAtomicSig T}
variable {κ' : Type} {G : OracleSpec κ'} {Cd : GameCodec pqAtomicSig G}
  {rIn aIn aOut out : Ty pqAtomicSig}

/-- **Codec-side `RedGenOK1`** (`B = 35`) for `(pqEMin, pqECTgR)` (twin of `pq_genTMing`). The
sampler half is `atomicSampCodeR_ok35'`, which holds for every macro table. -/
theorem pq_genTMingR (hS : PqShape I) (tc : TagCode I.Tag)
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (w : Nat) (hw : 64 ≤ w)
    (hw' : w ≤ 192) (hI : I.smp = pqSampR w (by omega)) (Bg : I.Tag → Nat)
    (hB : ∀ g, Fits w (Bg g)) (hU : RedQueriesIn (TagSmall w tc.enc) R) :
    letI := wordSigmaCodec w I.dom tc.enc tc.dec
    letI : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
      wordAnsCodec w I.dom I.cod tc.enc tc.dec
    RedGenOK1 35 w (pqM w) sEnc (fsWordAg w I Bg) (pqEMin w hw)
      (pqECTgR I w (by omega) hI tc Bg) R :=
  letI := wordSigmaCodec w I.dom tc.enc tc.dec
  letI : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
    wordAnsCodec w I.dom I.cod tc.enc tc.dec
  gen_of_asmOn (pqEMin w hw) (atomicSampCodeR w (by omega) hI)
    (Computational.Proofs.WordRAM.Compile.QueryTight.QueryCode.ofTagCodeTight w
      (fun g => pqQueryTagCodeT I w (Bg g) tc.enc g))
    concreteCompMapCfmCode (TagSmall w tc.enc) R (pqEMin_extOK w hw)
    (atomicSampCodeR_ok35' _ hw hI)
    (queryCodeOKOn_ofTagCode_tight (by omega) (fun g => pqQueryTagCodeT I w (Bg g) tc.enc g)
      (fun g hg => pqQueryTagOKTight_wireG (by omega) pqLawful tc.enc tc.dec g (tc.dec_enc g) hg
        (tyFlat_of_pbTy _ (hS.dom g)) (noNatTbl_of_pbTy _ (hS.dom g))
        (tyFlat_of_pbTy _ (hS.cod g)) (noNatTbl_of_pbTy _ (hS.cod g)) (hB g)))
    (concreteCompMapCfmCode_ok le_rfl) hU (by omega) (by omega)

end Sites

end Computational.Proofs.WordRAM.Compile.PqSampR
