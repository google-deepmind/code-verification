/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble  -- proof-setup: allow-public-import CodecSmall and wideSum appear in public signatures
public import Computational.Proofs.WordRAM.Session.SpkSessCodec  -- proof-setup: allow-public-import sessGameCodecCode, nativeRC, and CodecCode appear in public signatures
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs

/-!
# Phase-code caps for the unified `SessG ℓ` codec (`Session/SpkSessPcCaps`)

**Not trusted.** Discharges the codec-level static code-size premises of
`compileRedB_sessStaticOK_of` for every `SessG ℓ` reduction compiled with
`sessGameCodecCode` (`spkLeakRed`, `hop2PrgRedK`, `hop2PrfRedK`, `epoch0Red`, `uniformStartRed`):

1. `sessGameCodecCode_small`: `CodecSmall N` (`w ≤ N`, `512 ≤ N`, `ptBitsOf Pt ≤ N`,
   `8 * ℓ ≤ N`, `FB + 1 ≤ N`).
2. Exact codec lengths: `smQDesLen = 754`, `smRSerLen = 752`, `.bool` des `30`, `.unit` ser `10`,
   `.bool` ser `23`, `BV256` des `46`.
3. `spkSess_nativeRC_pcCaps`: the `nativeRC_pcCaps` conclusion at `cP = 1600` for any
   `CostedReduction … (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool` whose input deserializer has
   length `≤ 1500` and whose three compiled phase bodies satisfy `compLen + 1600 ≤ N`.
-/

public section

open OracleSpec
open MainSecurity (BitCodec)
open ReductionDsl (B BV256 CostedReduction GameCodec GhostStT Iface Ops Sig Ty atomicSig
  e2eSessionCodec recvResultT)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC)
open Computational.Proofs.WordRAM.Compile.Phase (regX)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nwSerCode nwSerPost nwSerPre)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPtDesLen)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer tyFlat)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (flatSerLen flatSer_len_eq navLen
  navStepsLen nativeRC_pcCaps sLayPtDesLen_eq sLayPtPlainLen aSortDesLen sp_flatSer
  sp_phaseDesCode sp_sLayPtDesCode)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC regLen_ge13 sLayPtPhaseDesCode
  sLayPtPhaseDesLen)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (flatPtCodecCode)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (assoc5Code assocSumCode assocSumInlArm
  assocSumInlInrArm assocSumInrArm sessGameCodecCode serSumStepCode smQDesCode smQDesLen smQL
  smQL_noTbl smRArm0Code smRArm0Len smRArm1Code smRArm1Len smRArm2Code smRArm2Len smRBodyCode
  smRBodyLen smRSerCode smRSerLen)

namespace Computational.Proofs.WordRAM.Session.SpkSessPcCaps

/-! ## §1 `SmallP` building blocks (local copies of the private `Fig8PhaseCodecs` helpers) -/

private theorem sp_iteC' {N o lE lT : Nat} {cnd : MainSecurity.RAMCond numRegs}
    {E T : Nat → List (MainSecurity.RAMInstr numRegs)}
    (hEl : (E (o + 1)).length = lE) (hTl : (T (o + lE + 2)).length = lT)
    (ho : o + (lE + 2 + lT) ≤ N)
    (hE : SmallP N (E (o + 1))) (hT : SmallP N (T (o + lE + 2))) :
    SmallP N (iteC cnd o E T) := by
  change SmallP N (.branch cnd (o + (E (o + 1)).length + 2) :: (E (o + 1) ++
    .jump (o + ((E (o + 1)).length + 2 + (T (o + (E (o + 1)).length + 2)).length)) ::
    T (o + (E (o + 1)).length + 2)))
  rw [hEl, hTl]
  refine ⟨by simp [SmallF]; omega, ?_⟩
  rw [smallP_append]
  exact ⟨hE, by simp [SmallF]; omega, hT⟩

private theorem sp_nwSerCode' {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} (S0 : NSerI w enc lenR t []) (src : Fin numRegs) (o : Nat)
    (h1 : 1 ≤ N) (hw : w ≤ N) (_ho : o + (5 + S0.len + 5) ≤ N)
    (hS : SmallP N (S0.code (o + 5))) :
    SmallP N (nwSerCode S0 src o) := by
  unfold nwSerCode
  simp only [smallP_append]
  refine ⟨?_, hS, by simp [nwSerPost, SmallP, SmallF]⟩
  simp only [nwSerPre, SmallP, SmallF, true_and, and_true]
  omega

private theorem sp_assocSumCode' {N o : Nat} (h1 : 1 ≤ N) (ho : o + 26 ≤ N) :
    SmallP N (assocSumCode o) := by
  unfold assocSumCode
  rw [smallP_append]
  refine ⟨by simp [SmallP, SmallF]; omega, ?_⟩
  refine sp_iteC' (lE := 5) (lT := 16) rfl (by simp [assocSumInlArm, assocSumInlInrArm, iteC])
    (by omega) (by simp [assocSumInrArm, SmallP, SmallF]) ?_
  unfold assocSumInlArm
  rw [smallP_append]
  refine ⟨by simp [SmallP, SmallF], ?_⟩
  exact sp_iteC' (lE := 11) (lT := 0) rfl rfl (by omega)
    (by simp [assocSumInlInrArm, SmallP, SmallF]) trivial

private theorem sp_assoc5Code' {N o : Nat} (h1 : 1 ≤ N) (ho : o + 78 ≤ N) :
    SmallP N (assoc5Code o) := by
  unfold assoc5Code
  simp only [smallP_append]
  exact ⟨sp_assocSumCode' h1 (by omega), sp_assocSumCode' h1 (by omega),
    sp_assocSumCode' h1 (by omega)⟩

/-- `serSumStepCode` is `SmallP N` once both arms are. -/
private theorem sp_serSumStepCode {N lA lB : Nat} {serA serB : Nat → List (MainSecurity.RAMInstr numRegs)}
    (hAl : ∀ o, (serA o).length = lA) (hBl : ∀ o, (serB o).length = lB)
    (hA : ∀ o, o + lA ≤ N → SmallP N (serA o)) (hB : ∀ o, o + lB ≤ N → SmallP N (serB o))
    (h1 : 1 ≤ N) (o : Nat) (ho : o + (7 + lA + lB) ≤ N) :
    SmallP N (serSumStepCode serA serB o) := by
  unfold serSumStepCode
  rw [smallP_append]
  refine ⟨by simp [SmallP, SmallF]; omega, ?_⟩
  refine sp_iteC' (lE := 2 + lB) (lT := lA)
    (by simp only [List.length_append, List.length_cons, List.length_nil, hBl])
    (hAl _) (by omega) ?_ (hA _ (by omega))
  rw [smallP_append]
  exact ⟨by simp [SmallP, SmallF], hB _ (by omega)⟩

private theorem sp_smRArm0 {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (h1 : 1 ≤ N) (hwN : w ≤ N)
    (o : Nat) (ho : o + smRArm0Len ℓ Pt w ≤ N) : SmallP N (smRArm0Code ℓ Pt w o) := by
  unfold smRArm0Code
  rw [smallP_append]
  unfold smRArm0Len at ho
  exact ⟨by simp [SmallP, SmallF], sp_nwSerCode' _ regX (o + 1) h1 hwN (by omega)
    (sp_flatSer regLen_ge13 _ rfl [] _ (by omega))⟩

private theorem sp_smRArm1 {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (h1 : 1 ≤ N) (hwN : w ≤ N)
    (o : Nat) (ho : o + smRArm1Len ℓ Pt w ≤ N) : SmallP N (smRArm1Code ℓ Pt w o) := by
  unfold smRArm1Code
  rw [smallP_append]
  unfold smRArm1Len at ho
  exact ⟨by simp [SmallP, SmallF]; omega, sp_nwSerCode' _ regX (o + 4) h1 hwN (by omega)
    (sp_flatSer regLen_ge13 _ rfl [] _ (by omega))⟩

private theorem sp_smRArm2 {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (h1 : 1 ≤ N) (hwN : w ≤ N)
    (o : Nat) (ho : o + smRArm2Len ℓ Pt w ≤ N) : SmallP N (smRArm2Code ℓ Pt w o) := by
  unfold smRArm2Code
  rw [smallP_append]
  unfold smRArm2Len at ho
  exact ⟨by simp [SmallP, SmallF]; omega, sp_nwSerCode' _ regX (o + 5) h1 hwN (by omega)
    (sp_flatSer regLen_ge13 _ rfl [] _ (by omega))⟩

private theorem sp_smRBodyCode {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (h1 : 1 ≤ N) (hwN : w ≤ N)
    (o : Nat) (ho : o + smRBodyLen ℓ Pt w ≤ N) : SmallP N (smRBodyCode ℓ Pt w o) := by
  have a0 := sp_smRArm0 (ℓ := ℓ) (Pt := Pt) h1 hwN
  have a1 := sp_smRArm1 (ℓ := ℓ) (Pt := Pt) h1 hwN
  have a2 := sp_smRArm2 (ℓ := ℓ) (Pt := Pt) h1 hwN
  have l0 := Computational.Proofs.WordRAM.Session.SpkSessCodec.smRArm0Code_length ℓ Pt w
  have l1 := Computational.Proofs.WordRAM.Session.SpkSessCodec.smRArm1Code_length ℓ Pt w
  have l2 := Computational.Proofs.WordRAM.Session.SpkSessCodec.smRArm2Code_length ℓ Pt w
  have s3 := sp_serSumStepCode l1 l2 a1 a2 h1
  have l3 := Computational.Proofs.WordRAM.Session.SpkSessCodec.serSumStepCode_length _ _ _ _ l1 l2
  have s2 := sp_serSumStepCode l1 l3 a1 (fun o ho => s3 o ho) h1
  have l4 := Computational.Proofs.WordRAM.Session.SpkSessCodec.serSumStepCode_length _ _ _ _ l1 l3
  have s1 := sp_serSumStepCode l0 l4 a0 (fun o ho => s2 o ho) h1
  have l5 := Computational.Proofs.WordRAM.Session.SpkSessCodec.serSumStepCode_length _ _ _ _ l0 l4
  have s0 := sp_serSumStepCode l0 l5 a0 (fun o ho => s1 o ho) h1
  unfold smRBodyCode
  unfold smRBodyLen at ho
  exact s0 o (by omega)

/-! ## §2 `CodecSmall N` for `sessGameCodecCode` -/

private theorem sp_flatPtDes {ℓ w tD tS N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (t : Ty (atomicSig ℓ Pt)) (o : Nat)
    (ho : o + (flatPtCodecCode ℓ Pt w hw0 tD tS).desLen t ≤ N) :
    SmallP N ((flatPtCodecCode ℓ Pt w hw0 tD tS).des t o) := by
  dsimp only [flatPtCodecCode] at ho ⊢
  by_cases h : adm ℓ Pt t = true
  · simp only [h, ↓reduceDIte] at ho ⊢
    unfold sLayPtPhaseDesLen at ho
    exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN t (adm_noTbl t h) o
      (by simp only [Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesLen]; omega)
  · simp only [h]; trivial

private theorem sp_flatPtSer {ℓ w tD tS N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (h1 : 1 ≤ N) (hwN : w ≤ N) (t : Ty (atomicSig ℓ Pt)) (o : Nat)
    (ho : o + (flatPtCodecCode ℓ Pt w hw0 tD tS).serLen t ≤ N) :
    SmallP N ((flatPtCodecCode ℓ Pt w hw0 tD tS).ser t o) := by
  dsimp only [flatPtCodecCode] at ho ⊢
  by_cases h : tyFlat t = true
  · simp only [h, ↓reduceDIte] at ho ⊢
    exact sp_nwSerCode' _ regX o h1 hwN ho (sp_flatSer regLen_ge13 _ h [] _ (by omega))
  · simp only [h]; trivial

private theorem sp_smQDesCode {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w)
    (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) (o : Nat)
    (ho : o + smQDesLen ℓ Pt w hw0 ≤ N) : SmallP N (smQDesCode ℓ Pt w hw0 o) := by
  unfold smQDesCode
  unfold smQDesLen at ho
  simp only [smallP_append]
  exact ⟨by simp [Computational.Proofs.WordRAM.Compile.Codec.desPrologue, SmallP, SmallF]; omega,
    by simp [SmallP, SmallF],
    sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ (o + 4) (by omega),
    sp_assoc5Code' (by omega) (by omega)⟩

private theorem sp_smRSerCode {ℓ FB w N : ℕ} {Pt : Type} [BitCodec Pt] (hFB : FB + 1 ≤ N)
    (h1 : 1 ≤ N) (hwN : w ≤ N) (o : Nat) (ho : o + smRSerLen ℓ Pt w ≤ N) :
    SmallP N (smRSerCode ℓ Pt FB w o) := by
  unfold smRSerCode
  unfold smRSerLen at ho
  rw [smallP_append]
  exact ⟨by simp [SmallP, SmallF]; omega, sp_smRBodyCode h1 hwN (o + 2) (by omega)⟩

/-- **`CodecSmall N` for `sessGameCodecCode`**. -/
theorem sessGameCodecCode_small {ℓ FB w tD tS N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (hFB : FB + 1 ≤ N) :
    CodecSmall (sessGameCodecCode ℓ Pt FB w hw0 tD tS) N := by
  have h1 : 1 ≤ N := by omega
  refine ⟨fun t o ho => ?_, fun t o ho => ?_⟩
  · cases t with
    | sum a b => exact sp_smQDesCode hw0 hwN h512 hPtN hℓN o ho
    | unit => exact sp_flatPtDes (tD := tD) (tS := tS) hw0 hwN h512 hPtN hℓN .unit o ho
    | bool => exact sp_flatPtDes (tD := tD) (tS := tS) hw0 hwN h512 hPtN hℓN .bool o ho
    | nat => exact sp_flatPtDes (tD := tD) (tS := tS) hw0 hwN h512 hPtN hℓN .nat o ho
    | base x => exact sp_flatPtDes (tD := tD) (tS := tS) hw0 hwN h512 hPtN hℓN (.base x) o ho
    | opt x => exact sp_flatPtDes (tD := tD) (tS := tS) hw0 hwN h512 hPtN hℓN (.opt x) o ho
    | prod x y => exact sp_flatPtDes (tD := tD) (tS := tS) hw0 hwN h512 hPtN hℓN (.prod x y) o ho
    | list x => exact sp_flatPtDes (tD := tD) (tS := tS) hw0 hwN h512 hPtN hℓN (.list x) o ho
    | tbl x => exact sp_flatPtDes (tD := tD) (tS := tS) hw0 hwN h512 hPtN hℓN (.tbl x) o ho
  · cases t with
    | prod a b => exact sp_smRSerCode hFB h1 hwN o ho
    | unit => exact sp_flatPtSer (ℓ := ℓ) (Pt := Pt) (tD := tD) (tS := tS) hw0 h1 hwN .unit o ho
    | bool => exact sp_flatPtSer (ℓ := ℓ) (Pt := Pt) (tD := tD) (tS := tS) hw0 h1 hwN .bool o ho
    | nat => exact sp_flatPtSer (ℓ := ℓ) (Pt := Pt) (tD := tD) (tS := tS) hw0 h1 hwN .nat o ho
    | base x => exact sp_flatPtSer (ℓ := ℓ) (Pt := Pt) (tD := tD) (tS := tS) hw0 h1 hwN (.base x) o ho
    | opt x => exact sp_flatPtSer (ℓ := ℓ) (Pt := Pt) (tD := tD) (tS := tS) hw0 h1 hwN (.opt x) o ho
    | sum x y => exact sp_flatPtSer (ℓ := ℓ) (Pt := Pt) (tD := tD) (tS := tS) hw0 h1 hwN (.sum x y) o ho
    | list x => exact sp_flatPtSer (ℓ := ℓ) (Pt := Pt) (tD := tD) (tS := tS) hw0 h1 hwN (.list x) o ho
    | tbl x => exact sp_flatPtSer (ℓ := ℓ) (Pt := Pt) (tD := tD) (tS := tS) hw0 h1 hwN (.tbl x) o ho

/-! ## §3 Exact codec lengths -/

theorem sessGameCodecCode_desLen_Q {ℓ FB w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) :
    (sessGameCodecCode ℓ Pt FB w hw0 tD tS).desLen (e2eSessionCodec ℓ Pt).Q = 754 := by
  change smQDesLen ℓ Pt w hw0 = 754
  simp only [smQDesLen, sLayPtDesLen_eq, smQL, sLayPtPlainLen, aSortDesLen,
    Computational.Proofs.WordRAM.Session.SpkSessCodec.smQ0,
    Computational.Proofs.WordRAM.Session.SpkSessCodec.smQ1,
    Computational.Proofs.WordRAM.Session.SpkSessCodec.smQ23,
    Computational.Proofs.WordRAM.Session.SpkSessCodec.sumL5]

theorem sessGameCodecCode_serLen_R {ℓ FB w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) :
    (sessGameCodecCode ℓ Pt FB w hw0 tD tS).serLen (e2eSessionCodec ℓ Pt).R = 752 := by
  change smRSerLen ℓ Pt w = 752
  have h0 : (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) rfl []).len = 57 := by
    exact (flatSer_len_eq regLen_ge13 _ _ []).trans rfl
  have h1 : (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13
      (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) rfl []).len = 243 := by
    exact (flatSer_len_eq regLen_ge13 _ _ []).trans rfl
  have h2 : (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13
      (.opt (GhostStT (ℓ := ℓ) (Pt := Pt))) rfl []).len = 57 := by
    exact (flatSer_len_eq regLen_ge13 _ _ []).trans rfl
  simp only [smRSerLen, smRBodyLen, smRArm0Len, smRArm1Len, smRArm2Len]
  omega

theorem sessGameCodecCode_desLen_bool {ℓ FB w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) : (sessGameCodecCode ℓ Pt FB w hw0 tD tS).desLen .bool = 30 := by
  change (flatPtCodecCode ℓ Pt w hw0 tD tS).desLen .bool = 30
  have hb : adm ℓ Pt Ty.bool = true := rfl
  dsimp only [flatPtCodecCode]
  simp only [hb, ↓reduceDIte]
  simp only [sLayPtPhaseDesLen, sLayPtDesLen_eq, sLayPtPlainLen]

theorem sessGameCodecCode_serLen_unit {ℓ FB w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) : (sessGameCodecCode ℓ Pt FB w hw0 tD tS).serLen .unit = 10 := by
  change (flatPtCodecCode ℓ Pt w hw0 tD tS).serLen .unit = 10
  have hb : tyFlat (Ty.unit (S := atomicSig ℓ Pt)) = true := rfl
  dsimp only [flatPtCodecCode]
  simp only [hb, ↓reduceDIte]
  simp only [flatSer_len_eq, flatSerLen]

theorem sessGameCodecCode_serLen_bool {ℓ FB w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) : (sessGameCodecCode ℓ Pt FB w hw0 tD tS).serLen .bool = 23 := by
  change (flatPtCodecCode ℓ Pt w hw0 tD tS).serLen .bool = 23
  have hb : tyFlat (Ty.bool (S := atomicSig ℓ Pt)) = true := rfl
  dsimp only [flatPtCodecCode]
  simp only [hb, ↓reduceDIte]
  simp only [flatSer_len_eq, flatSerLen, navLen, navStepsLen]

/-! ## §4 `nativeRC_pcCaps` at `cP = 1600` -/

/-- **Phase-code caps for any `SessG ℓ` reduction compiled with `sessGameCodecCode`**
(`cP = 1600`; the `compileRedB_sessStaticOK_of` `hpc` premise). -/
theorem spkSess_nativeRC_pcCaps {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn : Ty (atomicSig ℓ Pt)} {N FB w tD tS HB dst xI xS xF : ℕ}
    (hw0 : 0 < w) (hN15 : 15 ≤ N) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N)
    (hℓN : 8 * ℓ ≤ N) (hFB : FB + 1 ≤ N) (hHB : HB ≤ N) (hdst : dst ≤ N)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I _ (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hrIn : (sessGameCodecCode ℓ Pt FB w hw0 tD tS).desLen rIn ≤ 1500)
    (hLI : compLen E EC R.init + 1600 ≤ N) (hLS : compLen E EC R.handle + 1600 ≤ N)
    (hLF : compLen E EC R.finish + 1600 ≤ N) :
    let rc := nativeRC E EC R (sessGameCodecCode ℓ Pt FB w hw0 tD tS) FB HB dst xI xS xF
    ∀ pc ∈ [rc.init, rc.step, rc.fin],
      pc.pre.length + pc.suf.length ≤ 1600 ∧ wideSum N pc.pre + wideSum N pc.suf ≤ 0 ∧
        ∀ k ∈ pc.offs, k ≤ N := by
  have dQ := sessGameCodecCode_desLen_Q (ℓ := ℓ) (Pt := Pt) (FB := FB) (tD := tD) (tS := tS) hw0
  have sR := sessGameCodecCode_serLen_R (ℓ := ℓ) (Pt := Pt) (FB := FB) (tD := tD) (tS := tS) hw0
  have dB := sessGameCodecCode_desLen_bool (ℓ := ℓ) (Pt := Pt) (FB := FB) (tD := tD) (tS := tS) hw0
  have sU := sessGameCodecCode_serLen_unit (ℓ := ℓ) (Pt := Pt) (FB := FB) (tD := tD) (tS := tS) hw0
  have sB := sessGameCodecCode_serLen_bool (ℓ := ℓ) (Pt := Pt) (FB := FB) (tD := tD) (tS := tS) hw0
  exact nativeRC_pcCaps (cP := 1600) (FB := FB) (HB := HB) (dst := dst) (xI := xI) (xS := xS)
    (xF := xF) hN15 E EC R _ (sessGameCodecCode_small hw0 hwN h512 hPtN hℓN hFB)
    (by omega) hHB hdst (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end Computational.Proofs.WordRAM.Session.SpkSessPcCaps
