/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqHeadlineT1Codec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec2PP  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.SharpCodec  -- proof-setup: allow-public-import

/-!
# Size-proportional PQXDH codec (`PqCodecSz`)

**Not trusted.** `pqCodecSz w kD kS` is `pqCodec`'s code (`SameCode`, so the same compiled program
and `descBits`) with fuel proportional to a word bound: `kD` on the deserialized value, `kS` on the
serialized value.

* `tD = szAD + szβD · kD + 7 = 64 + 48 · kD`;
* `tS = szAT + szAL + (szβS + szβL) · kS + 5 = 5 + 33 · kS`.

There is no list bound `L` and no node-count factor. The constants are the maxima, over the
codec types of the ten T1 reductions, of the `SharpCodec` recursions `dA 48 t 0` (`≤ 57`),
`sAL 32 t 0` (`≤ 0`), `lAL 1 t` (`≤ 0`), and `lOK 32 1 t`. They are checked by the kernel in
`PqCodecSzChk`.

* `DesSzTy` / `SerSzTy` and their Boolean checkers `desSzB` / `serSzB`;
* `pqCodecSz_desOK` (guard `|wordEnc| ≤ kD`), `pqCodecSz_desOK_bits` (guard `|bs| ≤ K`,
  `kD = K / w`);
* `pqCodecSz_serOKP` (generic guard `P` with `P v → |wordEnc| ≤ kS`; the E8.1 `P_out` hook),
  `pqCodecSz_serOKP_bits` (guard `|encode v| ≤ K`, `kS = K / w`);
* `pqCodecSz_sameCode_pqCodecAt`, `pqCodec_sameCode_pqCodecSz`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqCodecSz

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram)
open _root_.ReductionDsl (Ty Iface GameCodec CostedReduction TwoStageCostedReduction pqAtomicSig
  pqAtomicOps)
open OracleSpec
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyFlat_noTbl)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs ValFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (SerOKP)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWordCodecIface (InWord OutWord)
open Computational.Proofs.WordRAM.Compile.MacroWordListCodec (tyLF)
open Computational.Proofs.WordRAM.Compile.PqCodecFits (listPhaseCodec)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Codec (flB lfB flB_sound lfB_sound)
open Computational.Proofs.WordRAM.Compile.SharpCodec (dA sAL lAL lOK szTD szTS
  listPhaseCodec_desOK_sz listPhaseCodec_desOK_bits listPhaseCodec_serOKP_sz
  listPhaseCodec_serOKP_bits)

/-! ## 1. Constants and the codec -/

/-- Deserializer per-word slope. -/
abbrev szβD : Nat := 48
/-- Deserializer static constant (`≥ dA szβD t 0` on every T1 deserialized type). -/
abbrev szAD : Nat := 57
/-- Serializer per-word time slope. -/
abbrev szβS : Nat := 32
/-- Serializer per-word length slope. -/
abbrev szβL : Nat := 1
/-- Serializer static time constant (`≥ sAL szβS t 0`). -/
abbrev szAT : Nat := 0
/-- Serializer static length constant (`≥ lAL szβL t`). -/
abbrev szAL : Nat := 0

/-- **Size-proportional PQXDH codec**: `pqCodec`'s code with fuel at word bounds `kD`
(deserialized value) and `kS` (serialized value). -/
abbrev pqCodecSz (w kD kS : Nat) : CodecCode pqAtomicSig :=
  listPhaseCodec w (szTD szAD szβD kD) (szTS szAT szAL szβS szβL kS)

theorem pqCodecSz_tD (w kD kS : Nat) : (pqCodecSz w kD kS).tD = 64 + 48 * kD := by
  show szTD 57 48 kD = _; unfold szTD; omega

theorem pqCodecSz_tS (w kD kS : Nat) : (pqCodecSz w kD kS).tS = 5 + 33 * kS := by
  show szTS 0 0 32 1 kS = _; unfold szTS; omega

/-! ## 2. Type side conditions -/

/-- Deserializer side conditions at the `pqCodecSz` constants. -/
structure DesSzTy (t : Ty pqAtomicSig) : Prop where
  flat : tyFlat t
  dA_le : dA (szβD : Int) t 0 ≤ (szAD : Int)

/-- Serializer side conditions at the `pqCodecSz` constants. -/
structure SerSzTy (t : Ty pqAtomicSig) : Prop where
  lf : tyLF t
  ok : lOK (szβS : Int) (szβL : Int) t = true
  sAL_le : sAL (szβS : Int) t 0 ≤ (szAT : Int)
  lAL_le : lAL (szβL : Int) t ≤ (szAL : Int)

/-- Boolean `DesSzTy`. -/
@[expose] def desSzB (t : Ty pqAtomicSig) : Bool :=
  flB t && decide (dA (szβD : Int) t 0 ≤ (szAD : Int))

/-- Boolean `SerSzTy`. -/
@[expose] def serSzB (t : Ty pqAtomicSig) : Bool :=
  lfB t && lOK (szβS : Int) (szβL : Int) t && decide (sAL (szβS : Int) t 0 ≤ (szAT : Int)) &&
    decide (lAL (szβL : Int) t ≤ (szAL : Int))

theorem desSzB_sound {t : Ty pqAtomicSig} (h : desSzB t = true) : DesSzTy t := by
  simp only [desSzB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨flB_sound t h.1, h.2⟩

theorem serSzB_sound {t : Ty pqAtomicSig} (h : serSzB t = true) : SerSzTy t := by
  simp only [serSzB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨lfB_sound t h.1.1.1, h.1.1.2, h.1.2, h.2⟩

section Tys

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {κ : Type}
  {G : OracleSpec κ} {C : GameCodec pqAtomicSig G}

/-- Single-stage: deserialized `rIn`, `C.Q`, `aOut`; serialized `aIn`, `C.R`, `out`. -/
@[expose] def CodecSzTys1 {rIn aIn aOut out : Ty pqAtomicSig}
    (_R : CostedReduction pqAtomicOps I G C rIn aIn aOut out) : Prop :=
  DesSzTy rIn ∧ DesSzTy C.Q ∧ DesSzTy aOut ∧ SerSzTy aIn ∧ SerSzTy C.R ∧ SerSzTy out

/-- Two-stage: as `PqHeadlineT1Codec.CodecTys2`. -/
@[expose] def CodecSzTys2 {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (_R : TwoStageCostedReduction pqAtomicOps I G C rIn aIn aOut ch rIn2 out) : Prop :=
  DesSzTy rIn ∧ DesSzTy C.Q ∧ DesSzTy aOut ∧ DesSzTy rIn2 ∧ DesSzTy (.prod aOut rIn2) ∧
    SerSzTy aIn ∧ SerSzTy C.R ∧ SerSzTy out ∧ SerSzTy ch ∧ SerSzTy (.sum C.R ch)

/-- Boolean `CodecSzTys1`. -/
@[expose] def chkSz1 {rIn aIn aOut out : Ty pqAtomicSig}
    (_R : CostedReduction pqAtomicOps I G C rIn aIn aOut out) : Bool :=
  desSzB rIn && desSzB C.Q && desSzB aOut && serSzB aIn && serSzB C.R && serSzB out

/-- Boolean `CodecSzTys2`. -/
@[expose] def chkSz2 {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (_R : TwoStageCostedReduction pqAtomicOps I G C rIn aIn aOut ch rIn2 out) : Bool :=
  desSzB rIn && desSzB C.Q && desSzB aOut && desSzB rIn2 && desSzB (.prod aOut rIn2) &&
    serSzB aIn && serSzB C.R && serSzB out && serSzB ch && serSzB (.sum C.R ch)

theorem codecSzTys1_of {rIn aIn aOut out : Ty pqAtomicSig}
    {R : CostedReduction pqAtomicOps I G C rIn aIn aOut out} (h : chkSz1 R = true) :
    CodecSzTys1 R := by
  simp only [chkSz1, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨desSzB_sound h1, desSzB_sound h2, desSzB_sound h3, serSzB_sound h4, serSzB_sound h5,
    serSzB_sound h6⟩

theorem codecSzTys2_of {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {R : TwoStageCostedReduction pqAtomicOps I G C rIn aIn aOut ch rIn2 out}
    (h : chkSz2 R = true) : CodecSzTys2 R := by
  simp only [chkSz2, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨desSzB_sound h1, desSzB_sound h2, desSzB_sound h3, desSzB_sound h4, desSzB_sound h5,
    serSzB_sound h6, serSzB_sound h7, serSzB_sound h8, serSzB_sound h9, serSzB_sound h10⟩

end Tys

/-! ## 3. Phase contracts -/

section Contracts

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- **Deserializer contract of `pqCodecSz`**, guard `|wordEnc w v| ≤ kD`. -/
theorem pqCodecSz_desOK {w kD kS : Nat} (hw : 0 < w) {t : Ty pqAtomicSig} (ht : DesSzTy t)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB : Nat)
    (hblk : BlockAt p o ((pqCodecSz w kD kS).des t o)) :
    DesOK (spec := spec) w M sEnc p o ((pqCodecSz w kD kS).desLen t) HB (pqCodecSz w kD kS).tD t
      (fun bs v => InWord w t (fun _ => True) bs v ∧ (t.wordEnc w v).length ≤ kD) :=
  listPhaseCodec_desOK_sz hw ht.flat (tyFlat_noTbl t ht.flat) (by decide) ht.dA_le le_rfl
    M p o HB hblk

/-- **Deserializer contract of `pqCodecSz`**, guard on the input bit length `|bs| ≤ K`, at
`kD = K / w`. -/
theorem pqCodecSz_desOK_bits {w K kS : Nat} (hw : 0 < w) {t : Ty pqAtomicSig} (ht : DesSzTy t)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB : Nat)
    (hblk : BlockAt p o ((pqCodecSz w (K / w) kS).des t o)) :
    DesOK (spec := spec) w M sEnc p o ((pqCodecSz w (K / w) kS).desLen t) HB
      (pqCodecSz w (K / w) kS).tD t
      (fun bs v => InWord w t (fun _ => True) bs v ∧ bs.length ≤ K) :=
  listPhaseCodec_desOK_bits hw ht.flat (tyFlat_noTbl t ht.flat) (by decide) ht.dA_le le_rfl
    M p o HB hblk

/-- **Serializer contract of `pqCodecSz`**, generic guard `P` with `P v → |wordEnc w v| ≤ kS`
(the `P_out` hook of `CompileCodec3` / `CompileCodec2PP`). -/
theorem pqCodecSz_serOKP {w kD kS : Nat} (hw : 0 < w) {t : Ty pqAtomicSig} (ht : SerSzTy t)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : Nat) (P : t.denote → Prop)
    (hk : ∀ v, P v → (t.wordEnc w v).length ≤ kS)
    (hblk : BlockAt p o ((pqCodecSz w kD kS).ser t o)) :
    SerOKP (spec := spec) w M sEnc p o ((pqCodecSz w kD kS).serLen t) HB Hmax
      (pqCodecSz w kD kS).tS t P (fun bs v => OutWord w t bs v ∧ ValFitsW w sEnc t v) :=
  listPhaseCodec_serOKP_sz hw ht.lf (by decide) (by decide) ht.ok ht.sAL_le ht.lAL_le le_rfl
    M p o HB Hmax P hk hblk

/-- **Serializer contract of `pqCodecSz`**, guard on the output bit length `|encode v| ≤ K`, at
`kS = K / w`. -/
theorem pqCodecSz_serOKP_bits {w kD K : Nat} (hw : 0 < w) {t : Ty pqAtomicSig} (ht : SerSzTy t)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : Nat)
    (hblk : BlockAt p o ((pqCodecSz w kD (K / w)).ser t o)) :
    SerOKP (spec := spec) w M sEnc p o ((pqCodecSz w kD (K / w)).serLen t) HB Hmax
      (pqCodecSz w kD (K / w)).tS t
      (fun v => (@BitCodec.encode _ (t.wordCodec w) v).length ≤ K)
      (fun bs v => OutWord w t bs v ∧ ValFitsW w sEnc t v) :=
  listPhaseCodec_serOKP_bits hw ht.lf (by decide) (by decide) ht.ok ht.sAL_le ht.lAL_le le_rfl
    M p o HB Hmax hblk

end Contracts

end Computational.Proofs.WordRAM.Compile.PqCodecSz
