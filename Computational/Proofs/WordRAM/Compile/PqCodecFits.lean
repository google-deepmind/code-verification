/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWordListCodec  -- proof-setup: allow-public-import
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs
public import Computational.Proofs.WordRAM.Compile.PqSingleStage  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# `Ty.Fits`-based codec fuel for the PQXDH headline (`PqCodecFits`)

**Not trusted.** Supplies the concrete codec `listPhaseCodec` (flat deserializer, list-capable
`serCodeL` serializer) and its phase-level contracts with fuel caps in terms of the trusted
value-size bound `Ty.Fits B` (not the heap window):

* `listPhaseCodec_desOK_fits`: `DesOK` for flat inputs fitting `B`, fuel `pqTD ndD k B`;
* `listPhaseCodec_serOKP_fits`: `SerOKP` for list-flat outputs with `ListsLe L` and `Fits B`,
  fuel `pqTS ndS k L B`;
* `pqFuel_eq`: `pqTD ndD kD B + pqTS ndS kS L B = pqCC ndD ndS kD kS L * (B + 1) + pqCC0 ndD ndS L`;
* `pq_handleR_fits`: every handle response in the answer-guarded support fits the doubled run
  width (from `Comp.fits_gsupp`, no new G4 field);
* `tyAllBase_of_tyKOk`: the per-sort length hypothesis `tyAllBase (SortLenLe K)` for
  `pqAtomicSig` types, decided by the Boolean check `tyKOk K`.

`k` is word-exact: a leaf of sort `s` takes `≤ 1 + ⌈atomicK s · (sz + 1) / w⌉` words, so any
`k` with `K ≤ k · w` works (`K = 73730 = 9 · 8192 + 2`, `k = 1153` for `64 ≤ w`; serializer side
`K = 74864 = 9 · 8318 + 2`, `k = 1170`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqCodecFits

open Computational.Proofs.ReductionDsl.CostAlg.RedHonest (phaseWidth_le runWidth)

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram)
open _root_.ReductionDsl (Sig Ty SigCodec AtomicSort pqAtomicSig)
open OracleSpec
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes tyAllBase SortLenLe
  atomicK atomicFixedWidth atomicSortLenLe)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs ValFitsW)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.Des (desCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComp (desSz desCode_length)
open Computational.Proofs.WordRAM.Compile.QueryCodec (desValFlat valFlat_of_tyFlat)
open Computational.Proofs.WordRAM.Compile.MacroWordCodecIface (desPhaseWrap serPhaseWrap
  desPhaseWrap_length serPhaseWrap_length DesIP.toDesOK InWord inWord_loose OutWord)
open Computational.Proofs.WordRAM.Compile.MacroWordFlatCodec (flatFitsTD flatReprTS
  desAlloc_le_fits desTime_le_fits)
open Computational.Proofs.WordRAM.Compile.MacroWordListCodec (tyLF serCodeL serSzL
  serCodeL_length ListsLe serPhaseWrap_serOKP_list_fits)

/-! ## 1. Per-sort length constants of `pqAtomicSig` -/

/-- Boolean per-sort check: fixed-width and `atomicK s ≤ K`. -/
@[expose] def sortKOk (K : Nat) : AtomicSort → Bool
  | .ghostSt | .binSt | .pt => false
  | s => decide (atomicK s ≤ K)

/-- Boolean per-type check: every leaf sort passes `sortKOk K`. -/
@[expose] def tyKOk (K : Nat) : Ty pqAtomicSig → Bool
  | .base b => sortKOk K b
  | .unit | .bool | .nat => true
  | .opt t | .list t | .tbl t => tyKOk K t
  | .prod t u | .sum t u => tyKOk K t && tyKOk K u

theorem sortLenLe_of_sortKOk {K : Nat} (s : AtomicSort) (h : sortKOk K s = true) :
    SortLenLe (S := pqAtomicSig) K s := by
  have hfw : atomicFixedWidth s := by
    cases s <;> simp_all [sortKOk, atomicFixedWidth]
  have hK : atomicK s ≤ K := by
    cases s <;> simp_all [sortKOk]
  exact (atomicSortLenLe 0 Empty s hfw).mono hK

theorem tyAllBase_of_tyKOk {K : Nat} :
    ∀ t : Ty pqAtomicSig, tyKOk K t = true → tyAllBase (SortLenLe K) t
  | .base b, h => sortLenLe_of_sortKOk b h
  | .unit, _ | .bool, _ | .nat, _ => trivial
  | .opt t, h | .list t, h | .tbl t, h => tyAllBase_of_tyKOk t h
  | .prod t u, h | .sum t u, h => by
      simp only [tyKOk, Bool.and_eq_true] at h
      exact ⟨tyAllBase_of_tyKOk t h.1, tyAllBase_of_tyKOk u h.2⟩

/-- The word-exact leaf constant: `73730 ≤ 1153 · w` for every `64 ≤ w`. -/
theorem pqK_le {w : Nat} (hw : 64 ≤ w) : 73730 ≤ 1153 * w := by omega

/-! ## 2. The concrete codec -/

variable {S : Sig}

/-- **List phase codec**: flat `desCode` deserializer, list-capable `serCodeL` serializer. -/
@[expose] def listPhaseCodec (w tD tS : Nat) : CodecCode S where
  des t o := desPhaseWrap w (fun o' => desCode t o' [] false) o
  ser t o := serPhaseWrap w (fun o' => serCodeL t o' []) o
  desLen t := desSz t [] false + 7
  serLen t := serSzL t [] + 5
  tD := tD
  tS := tS
  des_length t o := desPhaseWrap_length (fun o' => desCode_length t o' [] false) o
  ser_length t o := serPhaseWrap_length (fun o' => serCodeL_length t o' []) o

/-- Deserializer fuel for inputs with `≤ ndD` nodes fitting `B`. -/
@[expose] def pqTD (ndD k B : Nat) : Nat := flatFitsTD ndD (k * (B + 1)) + 7

/-- Serializer fuel for outputs with `≤ ndS` nodes, lists of length `≤ L`, fitting `B`. -/
@[expose] def pqTS (ndS k L B : Nat) : Nat := 2 * ((1 + L) * flatReprTS ndS (k * (B + 1)) + 5)

/-- Linear coefficient of the codec fuel (`kD`/`kS`: leaf words per block, des/ser side). -/
@[expose] def pqCC (ndD ndS kD kS L : Nat) : Nat := 7 * (kD * ndD + 2 * (1 + L) * (kS * ndS))

/-- Constant part of the codec fuel. -/
@[expose] def pqCC0 (ndD ndS L : Nat) : Nat :=
  ndD * (2 * ndD + 28) + 2 * (1 + L) * (ndS * (2 * ndS + 22)) + 17

theorem pqFuel_eq (ndD ndS kD kS L B : Nat) :
    pqTD ndD kD B + pqTS ndS kS L B = pqCC ndD ndS kD kS L * (B + 1) + pqCC0 ndD ndS L := by
  unfold pqTD pqTS pqCC pqCC0 flatFitsTD flatReprTS
  ring

/-- **Codec fuel bound** in the `CodecFuelOK` shape (`B := 2 * W`). -/
theorem listPhaseCodec_fuel (w ndD ndS kD kS L W : Nat) :
    (listPhaseCodec (S := S) w (pqTD ndD kD (2 * W)) (pqTS ndS kS L (2 * W))).tD +
        (listPhaseCodec (S := S) w (pqTD ndD kD (2 * W)) (pqTS ndS kS L (2 * W))).tS ≤
      pqCC ndD ndS kD kS L * (2 * W + 1) + pqCC0 ndD ndS L :=
  le_of_eq (pqFuel_eq ndD ndS kD kS L (2 * W))

/-- **PQXDH numerals.** Deserialized types (`rIn`, `C.Q`, `aOut`, `rIn2`, `.prod aOut rIn2`) are
flat with `≤ 147` nodes and leaf constant `≤ 73730` (`pbytes 8192`), so `kD = 1153`; serialized types
(`aIn`, `C.R`, `out`, `ch`, `.sum C.R ch`) have `≤ 120` nodes (`114 + 5 + 1`) and leaf constant
`≤ 74864` (`pbytes 8318`), so `kS = 1170`. The transcript `π` and state `σ` never pass through the
codec. -/
theorem pqK_le_ser {w : Nat} (hw : 64 ≤ w) : 74864 ≤ 1170 * w := by omega

theorem pqCC_num (L : Nat) : pqCC 147 120 1153 1170 L = 1186437 + 1965600 * (1 + L) := by
  unfold pqCC; ring

theorem pqCC0_num (L : Nat) : pqCC0 147 120 L = 47351 + 62880 * (1 + L) := by
  unfold pqCC0; ring

/-! ## 3. Phase contracts with `Ty.Fits` guards -/

section Contracts

variable [SigCodec S] {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- **Deserializer contract** (`Phase.DesOK`) for flat inputs fitting `B`. -/
theorem listPhaseCodec_desOK_fits {w tD tS ndD K k B : Nat} (hw : 0 < w) (hk : K ≤ k * w)
    {t : Ty S} (hf : tyFlat t) (hno : t.NoTbl) (hK : tyAllBase (SortLenLe K) t)
    (hnd : tyNodes t ≤ ndD) (htD : pqTD ndD k B ≤ tD)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB : Nat)
    (hblk : BlockAt p o ((listPhaseCodec (S := S) w tD tS).des t o)) :
    DesOK (spec := spec) w M sEnc p o ((listPhaseCodec (S := S) w tD tS).desLen t) HB tD t
      (fun bs v => InWord w t (fun _ => True) bs v ∧ t.Fits B v) := by
  refine DesIP.toDesOK (desValFlat w hw t) M p o HB tD hblk _ (fun bs v ⟨hin, hfv⟩ => ?_)
  obtain ⟨he, hvf0, _⟩ := hin
  obtain ⟨hvflat, hvf, hl⟩ :=
    inWord_loose hw hno (P := Computational.Proofs.WordRAM.Compile.QueryCodec.ValFlat t)
      ⟨he, hvf0, valFlat_of_tyFlat t hf v⟩
  have halloc := desAlloc_le_fits hw hk t v hK hfv
  have htime := desTime_le_fits hw hk t hK v hfv hnd
  have h4 : tyNodes t * (2 + k * (B + 1)) ≤ ndD * (2 + k * (B + 1)) :=
    Nat.mul_le_mul_right _ hnd
  unfold pqTD flatFitsTD at htD
  unfold flatFitsTD at htime
  refine ⟨hvflat, hvf, hl, ?_, ?_⟩ <;> (dsimp only [desValFlat]; omega)

/-- **Serializer contract** (`SerOKP`) for list-flat outputs with lists of length `≤ L` and
leaves fitting `B`. -/
theorem listPhaseCodec_serOKP_fits {w tD tS ndS K k L B : Nat} (hw : 0 < w) (hk : K ≤ k * w)
    {t : Ty S} (htl : tyLF t) (hK : tyAllBase (SortLenLe K) t) (hnd : tyNodes t ≤ ndS)
    (htS : pqTS ndS k L B ≤ tS)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : Nat)
    (hblk : BlockAt p o ((listPhaseCodec (S := S) w tD tS).ser t o)) :
    CompileSim.SerOKP (spec := spec) w M sEnc p o ((listPhaseCodec (S := S) w tD tS).serLen t)
      HB Hmax tS t (fun v => ListsLe L t v ∧ t.Fits B v)
      (fun bs v => OutWord w t bs v ∧ ValFitsW w sEnc t v) :=
  serPhaseWrap_serOKP_list_fits hw hk t htl hK M p o HB Hmax tS hnd htS hblk

end Contracts

/-! ## 4. Response sizes from the boundary width (`Comp.fits_gsupp`) -/

section RFits

open _root_.ReductionDsl (Env GameCodec CostedReduction pqAtomicOps atomicBaseSamplers Iface)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.GsuppFits (Comp.fits_gsupp)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (fsWordA fsWordA_fits)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (PqShape)
open Computational.Proofs.WordRAM.Compile.PqSingleStage (wfit_of_pbTy)

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {κ : Type} {G : OracleSpec κ}
  {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}

/-- **Handle responses fit the doubled run width.** If the handle environment fits the boundary
width `W0 ≤ runWidth c q B_A`, every response in the `fsWordA`-guarded support fits
`runWidth c q (2 * B_A + 1)`. -/
theorem pq_handleR_fits (hS : PqShape I) (hI : I.smp = atomicBaseSamplers 0 Empty)
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) {w B_A c q W0 : Nat}
    (hcS : R.handle.cost ≤ c ∧ R.handle.nq ≤ c) (hW0 : W0 ≤ runWidth c q B_A)
    (ρ : Env [R.σ, Cd.Q]) (hρ : Env.Fits W0 ρ) :
    ∀ v ∈ gsupp I (fsWordA w B_A I) (wireEval R.handle ρ),
      Cd.R.Fits (runWidth c q (2 * B_A + 1)) v.1 := by
  intro v hv
  have h := Comp.fits_gsupp (_root_.ReductionDsl.atomicPureOps_sizeHonest 0 Empty)
    (hI ▸ _root_.ReductionDsl.atomicBaseSamplers_sizeHonest 0 Empty) (fsWordA w B_A I) B_A
    (fun g x y hy => fsWordA_fits w B_A I (fun g => wfit_of_pbTy _ (hS.cod g)) g x y hy)
    R.handle W0 ρ hρ v hv
  exact Ty.fits_mono (phaseWidth_le hW0 hcS.1 hcS.2) _ _ h.1

end RFits

end Computational.Proofs.WordRAM.Compile.PqCodecFits
