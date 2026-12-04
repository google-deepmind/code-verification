/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble  -- proof-setup: allow-public-import CodecSmall appears in exported dynSessPhaseCodecCode_small
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported dynSessPhaseCodecCode_small
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynSessPhaseCodecCode appears in exported code-cap theorems
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase

/-!
# `CodecSmall` and static length caps for `dynSessPhaseCodecCode` (`Session/DynSessPhaseCodecCaps`)

**Not trusted.** `DynIdsTransducers.dynSessPhaseCodecCode` dispatches `dynInTy .unit` to
`Fig8PhaseCodecs.phaseDesCode` and everything else to `OuterDFNativeKitPhase.sessPhaseCodecCode`
(`.unit` / `.bool` / `smQT` deserializers; `.unit` / `.bool` / `smRT` serializers). This module
proves `CodecSmall N` for it (all literal constants and jump targets `≤ N`), plus uniform static
caps `desLen ≤ 1200` and `serLen ≤ 1200`.
-/

public section

namespace Computational.Proofs.WordRAM.Session.DynSessPhaseCodecCaps

open _root_.MainSecurity (BitCodec RAMCond RAMInstr)
open _root_.ReductionDsl (B GhostStT Ty atomicSig recvResultT)
open Computational.Proofs.WordRAM.Compile.Codec (desPrologue)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC iteC_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (frameMax layFrameMax
  ndesStaticLen ntagStaticLen ntag_len_eq_static sp_ntag_all tagFrameMax)
open Computational.Proofs.WordRAM.Native.Code (cpFrameLen)
open Computational.Proofs.WordRAM.Native.DesFOKN (nwP)
open Computational.Proofs.WordRAM.Native.PqQuerySer (sp_iteC sp_nwSerCode sp_rdFix)
open Computational.Proofs.WordRAM.Native.SessLayPt (aFramePt ptBitsOf sLayPt sLayPtDesLen)
open Computational.Proofs.WordRAM.Native.SerI (nwSerCode nwSerCode_length)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer tyFlat)
open Computational.Proofs.WordRAM.Session.DynIdBase (dynInTy)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynSessPhaseCodecCode isDynInUnitTy)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen flatSerLen flatSer_len_eq
  navLen navStepsLen phaseDesLen sLayPtDesLen_eq sLayPtPlainLen sp_flatSer sp_phaseDesCode
  sp_sLayPtDesCode)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (boolPhaseDesCode boolPhaseDesLen
  boolPhaseSerCode boolPhaseSerLen heapSumIdx heapSumIdxLen heapSumIdx_length leftTagPhaseDesCode
  leftTagPhaseDesLen ndesLeftTagCode ndesLeftTagLen rdLeftTag rdLeftTagLen rdLeftTag_length
  sessPhaseCodecCode smQTPhaseDesCode smQTPhaseDesLen smQTagLay smQTagLay_depth smRTSerCode smRTSerLen
  unitPhaseDesCode unitPhaseDesLen unitPhaseSerCode unitPhaseSerLen)
open Computational.Proofs.WordRAM.Session.SpkExtCode (regLen_ge13 sLayPtPhaseDesCode sLayPtPhaseDesLen)

/-! ## 1. `SmallP N` for the `sessPhaseCodecCode` building blocks -/

private theorem sp_sLayPtPhaseDesCode {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : ℕ)
    (ho : o + sLayPtPhaseDesLen ℓ Pt w hw t h ≤ N) :
    SmallP N (sLayPtPhaseDesCode ℓ Pt w hw t h o) := by
  unfold sLayPtPhaseDesCode
  simp only [sLayPtPhaseDesLen] at ho
  simp only [smallP_append]
  exact ⟨by simp [desPrologue, SmallP, SmallF]; omega,
    by simp [SmallP, SmallF],
    sp_sLayPtDesCode hw hwN h512 hPtN hℓN t h (o + 4) (by omega)⟩

private theorem sp_rdLeftTag {N : ℕ} (h1 : 1 ≤ N) :
    ∀ (K o : ℕ), K ≤ N → o + rdLeftTagLen K ≤ N → SmallP N (rdLeftTag K o)
  | 0, _, _, _ => by simp [rdLeftTag, SmallP, SmallF]
  | K + 1, o, hK, ho => by
      simp only [rdLeftTagLen] at ho
      simp only [rdLeftTag, smallP_append]
      refine ⟨sp_rdFix h1 (by omega), ?_⟩
      refine sp_iteC (lE := 1) (lT := rdLeftTagLen K) rfl (rdLeftTag_length K _) (by omega)
        (by simp [SmallP, SmallF]; omega) ?_
      exact sp_rdLeftTag h1 K _ (by omega) (by omega)

private theorem smQTagLay_frameMax_le {ℓ N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (h512 : 512 ≤ N) (hℓN : 8 * ℓ ≤ N) :
    tagFrameMax (smQTagLay ℓ Pt) ≤ N := by
  simp only [smQTagLay, tagFrameMax, layFrameMax, sLayPt, aFramePt, Option.getD_some, frameMax]
  omega

private theorem smQTagLay_staticLen (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] :
    ntagStaticLen (smQTagLay ℓ Pt) ≤ 900 := by
  simp only [smQTagLay, ntagStaticLen, ndesStaticLen, sLayPt, aFramePt, Option.getD_some,
    cpFrameLen]
  omega

private theorem sp_smQTPhaseDesCode {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hℓN : 8 * ℓ ≤ N) (o : ℕ)
    (ho : o + smQTPhaseDesLen ℓ Pt w hw ≤ N) :
    SmallP N (smQTPhaseDesCode ℓ Pt w hw o) := by
  unfold smQTPhaseDesCode leftTagPhaseDesCode ndesLeftTagCode
  simp only [smQTPhaseDesLen, leftTagPhaseDesLen, ndesLeftTagLen] at ho
  simp only [smallP_append]
  refine ⟨by simp [desPrologue, SmallP, SmallF]; omega, by simp [SmallP, SmallF],
    by simp [nwP, SmallP, SmallF]; omega, ⟨?_, ?_⟩, trivial, trivial⟩
  · exact sp_rdLeftTag (by omega) _ _ (by rw [smQTagLay_depth]; omega) (by omega)
  · refine sp_ntag_all _ hw _ _ _ (smQTagLay_frameMax_le h512 hℓN) ?_
    omega

private theorem sp_heapSumIdx {N : ℕ} :
    ∀ (K o : ℕ), o + heapSumIdxLen K ≤ N → SmallP N (heapSumIdx K o)
  | 0, _, _ => by simp [heapSumIdx, SmallP, SmallF]
  | K + 1, o, ho => by
      simp only [heapSumIdxLen] at ho
      simp only [heapSumIdx]
      refine ⟨trivial, ?_⟩
      refine sp_iteC (lE := 2 + (heapSumIdxLen K + 1)) (lT := 1)
        (by simp [heapSumIdx_length]; omega) rfl (by omega) ?_ (by simp [SmallP, SmallF])
      simp only [smallP_append]
      exact ⟨by simp [SmallP, SmallF], sp_heapSumIdx K _ (by omega), by simp [SmallP, SmallF]⟩

private theorem sp_flatNwSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (h1 : 1 ≤ N) (hwN : w ≤ N) (t : Ty (atomicSig ℓ Pt))
    (ht : tyFlat t = true) (src : Fin _) (o : ℕ)
    (ho : o + (5 + (flatSer (S := atomicSig ℓ Pt) (w := w)
      regLen_ge13 t ht []).len + 5) ≤ N) :
    SmallP N (nwSerCode
      (flatSer (S := atomicSig ℓ Pt) (w := w)
        regLen_ge13 t ht []) src o) :=
  sp_nwSerCode _ src o h1 hwN ho (sp_flatSer _ t ht [] _ (by omega))

private theorem sp_smRTSerCode {ℓ w FB N : ℕ} {Pt : Type} [BitCodec Pt]
    (h512 : 512 ≤ N) (hwN : w ≤ N) (hFB : FB + 1 ≤ N) (o : ℕ)
    (ho : o + smRTSerLen ℓ Pt w ≤ N) :
    SmallP N (smRTSerCode ℓ Pt w FB o) := by
  unfold smRTSerCode
  simp only [smRTSerLen] at ho
  dsimp only
  refine smallP_append.2 ⟨smallP_append.2 ⟨by simp [SmallP, SmallF]; omega,
    smallP_append.2 ⟨sp_heapSumIdx 4 _ (by simp [heapSumIdxLen]; omega),
      by simp [SmallP, SmallF]; omega⟩⟩, ?_⟩
  refine sp_iteC rfl rfl ?_ ?_ ?_
  · simp only [iteC_length, List.length_append, List.length_cons, List.length_nil,
      nwSerCode_length]
    omega
  · refine sp_iteC rfl rfl ?_ ?_ ?_
    · simp only [List.length_append, List.length_cons, List.length_nil, nwSerCode_length]
      omega
    · refine smallP_append.2 ⟨by simp [SmallP, SmallF], sp_flatNwSer (by omega) hwN _ _ _ _ ?_⟩
      omega
    · refine smallP_append.2 ⟨by simp [SmallP, SmallF], sp_flatNwSer (by omega) hwN _ _ _ _ ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil, nwSerCode_length]
      omega
  · refine smallP_append.2 ⟨by simp [SmallP, SmallF], sp_flatNwSer (by omega) hwN _ _ _ _ ?_⟩
    simp only [iteC_length, List.length_append, List.length_cons, List.length_nil,
      nwSerCode_length]
    omega

private theorem sp_sessDes {ℓ w FB tD tS N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (t : Ty (atomicSig ℓ Pt)) (o : ℕ)
    (ho : o + (sessPhaseCodecCode ℓ Pt w hw0 FB tD tS).desLen t ≤ N) :
    SmallP N ((sessPhaseCodecCode ℓ Pt w hw0 FB tD tS).des t o) := by
  cases t with
  | unit => exact sp_sLayPtPhaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial o ho
  | bool => exact sp_sLayPtPhaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial o ho
  | sum a b => exact sp_smQTPhaseDesCode hw0 hwN h512 hℓN o ho
  | _ => exact trivial

private theorem sp_sessSer {ℓ w FB tD tS N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hFB : FB + 1 ≤ N)
    (t : Ty (atomicSig ℓ Pt)) (o : ℕ)
    (ho : o + (sessPhaseCodecCode ℓ Pt w hw0 FB tD tS).serLen t ≤ N) :
    SmallP N ((sessPhaseCodecCode ℓ Pt w hw0 FB tD tS).ser t o) := by
  cases t with
  | unit => exact sp_flatNwSer (by omega) hwN _ _ _ o ho
  | bool => exact sp_flatNwSer (by omega) hwN _ _ _ o ho
  | prod a b => exact sp_smRTSerCode h512 hwN hFB o ho
  | _ => exact trivial

/-! ## 2. `CodecSmall N` and static caps for `dynSessPhaseCodecCode` -/

theorem dynSessPhaseCodecCode_small {ℓ w FB tD tS N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (hFB : FB + 1 ≤ N) :
    CodecSmall (dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 FB tD tS) N := by
  refine ⟨fun t o ho => ?_, fun t o ho => sp_sessSer (tD := tD) (tS := tS) hw0 hwN h512 hFB t o ho⟩
  dsimp only [dynSessPhaseCodecCode] at ho ⊢
  split_ifs at ho ⊢ with hu
  · exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ o ho
  · exact sp_sessDes (tD := tD) (tS := tS) hw0 hwN h512 hPtN hℓN t o ho

theorem dynSessPhaseCodecCode_desLen_le {ℓ w FB tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    (dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 FB tD tS).desLen t ≤ 1200 := by
  dsimp only [dynSessPhaseCodecCode]
  split_ifs with hu
  · refine ((congrArg (4 + ·)
      (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 (dynInTy .unit)
        ⟨⟨trivial, trivial⟩, trivial⟩)).le.trans ?_)
    dsimp only [dynInTy, Computational.Proofs.WordRAM.Session.DynIdBase.IdsT, _root_.ReductionDsl.IdKey,
      sLayPtPlainLen, aSortDesLen]
    omega
  · cases t with
    | unit =>
        have h := sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 .unit trivial
        dsimp only [sLayPtPlainLen] at h
        change sLayPtPhaseDesLen ℓ Pt w hw0 .unit trivial ≤ 1200
        unfold sLayPtPhaseDesLen
        omega
    | bool =>
        have h := sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 .bool trivial
        dsimp only [sLayPtPlainLen] at h
        change sLayPtPhaseDesLen ℓ Pt w hw0 .bool trivial ≤ 1200
        unfold sLayPtPhaseDesLen
        omega
    | sum a b =>
        show smQTPhaseDesLen ℓ Pt w hw0 ≤ 1200
        simp only [smQTPhaseDesLen, leftTagPhaseDesLen, ndesLeftTagLen, ntag_len_eq_static,
          smQTagLay_depth, rdLeftTagLen]
        have := smQTagLay_staticLen ℓ Pt
        omega
    | _ => exact Nat.zero_le _

theorem dynSessPhaseCodecCode_serLen_le {ℓ w FB tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    (dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 FB tD tS).serLen t ≤ 1200 := by
  cases t with
  | unit =>
      show 10 ≤ 1200
      omega
  | bool =>
      show 23 ≤ 1200
      omega
  | prod a b =>
      show smRTSerLen ℓ Pt w ≤ 1200
      have h0 := flatSer_len_eq (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) rfl []
      have h1 := flatSer_len_eq (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt recvResultT) rfl []
      have h2 := flatSer_len_eq (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt GhostStT) rfl []
      have e0 : flatSerLen (S := atomicSig ℓ Pt) (.opt (B 32)) [] = 57 := rfl
      have e1 : flatSerLen (S := atomicSig ℓ Pt) (.opt recvResultT) [] = 243 := rfl
      have e2 : flatSerLen (S := atomicSig ℓ Pt) (.opt GhostStT) [] = 57 := rfl
      dsimp only [smRTSerLen]
      omega
  | _ => exact Nat.zero_le _

end Computational.Proofs.WordRAM.Session.DynSessPhaseCodecCaps
