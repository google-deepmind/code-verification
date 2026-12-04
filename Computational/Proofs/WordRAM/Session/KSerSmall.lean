/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


module

public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr  -- proof-setup: allow-public-import KSerI / spqrChainAddEpochDomSer appear in exported smallness lemmas
public import Computational.Proofs.WordRAM.Native.PqQuerySer  -- proof-setup: allow-public-import SmallP appears in exported smallness lemmas

/-!
# `SmallP` for the constant-free `KSerI` serializers (#22)

**Not trusted.** Proof-side only.

`KSmall N A` says every placement `A.code o` with `o + A.len ≤ N` is `SmallP N`, i.e. all its
constants, jump/branch targets, and macro ids are `≤ N`. We prove closure of `KSmall N` under
every `KSerI` combinator in `OuterDFNativeKitSpqr` (assuming `w ≤ N` and `16 ≤ N`), then derive
`sp_spqrChainAddEpochDomSer`. That lemma is the only non-flat `SessOp` query serializer, and the
`QueryW N` of the tight all-tag query codes needs it.
-/

public section

set_option autoImplicit false

open MainSecurity (RAMCond RAMInstr)
open ReductionDsl (B BV256 Sig Ty U32 U64 spqrChainT spqrDirT spqrEpochLinkT spqrParamsT
  spqrPrevEntryT)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rC rD rI rN rONE rR rSB rT rWR rX rZ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC)
open Computational.Proofs.WordRAM.Native.Code (loopC)
open Computational.Proofs.WordRAM.Native.PqQuerySer (sp_iteC sp_loopC)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)
open Computational.Proofs.WordRAM.Native.SessQuerySer (tyFlat)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (KSerI blobBodyK blobLenK kFlatSer
  kserBase kserBool kserListInner kserListOuter kserNat kserOpt kserPrefixed kserProd kserSum
  kserUnit listBodyK listBodyK_length listCodeK natBodyK natBodyK_length navCodeK preK putBitK
  putBitK_length rdBitK spqrChainAddEpochDomSer spqrChainKSer spqrDirKSer spqrEpochLinkKSer tailK
  wrBlobK wrConstK wrConstK_length wrConstSeqK wrNatK zeroArmK)

namespace Computational.Proofs.WordRAM.Session.KSerSmall

/-! ### §1 Primitive constant-free writers -/

theorem sp_putBitK {N w o : Nat} (hw : w ≤ N) (lenR : Fin numRegs) (ho : o + 19 ≤ N) :
    SmallP N (putBitK w lenR o) := by
  rw [putBitK, smallP_append, smallP_append]
  exact ⟨by simp [preK, SmallP, SmallF]; omega,
    sp_iteC (lE := 0) (lT := 5) rfl rfl (by omega) trivial
      (by simp [zeroArmK, SmallP, SmallF]; omega),
    by simp [tailK, SmallP, SmallF]; omega⟩

theorem sp_wrConstK {N w o : Nat} (hw : w ≤ N) (lenR : Fin numRegs) (b : Bool)
    (ho : o + 20 ≤ N) : SmallP N (wrConstK w lenR b o) :=
  ⟨show (if b then 1 else 0) ≤ N by split <;> omega, sp_putBitK hw lenR (by omega)⟩

theorem sp_wrConstSeqK {N w : Nat} (hw : w ≤ N) (lenR : Fin numRegs) :
    ∀ (bs : List Bool) (o : Nat), o + 20 * bs.length ≤ N → SmallP N (wrConstSeqK w lenR bs o)
  | [], _, _ => trivial
  | b :: bs, o, ho => by
      simp only [List.length_cons] at ho
      simp only [wrConstSeqK, smallP_append]
      exact ⟨sp_wrConstK hw lenR b (by omega), sp_wrConstSeqK hw lenR bs (o + 20) (by omega)⟩

theorem sp_navCodeK {N : Nat} (h1 : 1 ≤ N) (π : List Bool) : SmallP N (navCodeK π) := by
  refine ⟨trivial, ?_⟩
  induction π with
  | nil => trivial
  | cons b π ih =>
      rw [List.flatMap_cons, smallP_append]
      refine ⟨?_, ih⟩
      cases b
      · exact ⟨trivial, trivial⟩
      · exact ⟨h1, trivial, trivial, trivial⟩

theorem sp_wrNatK {N w o : Nat} (hw : w ≤ N) (lenR : Fin numRegs) (ho : o + 86 ≤ N) :
    SmallP N (wrNatK w lenR o) := by
  refine ⟨by simp [SmallF], ?_⟩
  rw [smallP_append, smallP_append]
  refine ⟨sp_loopC (natBodyK_length w lenR _) (by omega) ?_,
    sp_wrConstK hw lenR false (by omega), sp_wrConstK hw lenR false (by omega)⟩
  simp only [natBodyK, smallP_append]
  exact ⟨sp_wrConstK hw lenR true (by omega), by simp [SmallP, SmallF]; omega,
    sp_putBitK hw lenR (by omega), by simp [SmallP, SmallF]; omega⟩

theorem sp_wrBlobK {N w o : Nat} (hw : w ≤ N) (lenR : Fin numRegs) (ho : o + 40 ≤ N) :
    SmallP N (wrBlobK w lenR o) := by
  have hb : ∀ o', (blobBodyK w lenR o').length = 32 := fun o' => by
    simp [blobBodyK, rdBitK, blobLenK, putBitK_length]
  rw [wrBlobK, smallP_append]
  refine ⟨by simp [blobLenK, SmallP, SmallF]; omega, sp_loopC (hb _) (by omega) ?_⟩
  simp only [blobBodyK, smallP_append]
  exact ⟨by simp [rdBitK, SmallP, SmallF]; omega, sp_putBitK hw lenR (by omega),
    by simp [blobLenK, SmallP, SmallF]; omega⟩

/-! ### §2 `KSmall` and its closure under the `KSerI` combinators -/

section Closure

variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

/-- Every in-range placement of `A`'s code is `SmallP N`. -/
@[expose] def KSmall {lvl : Nat} {t : Ty S} {π : List Bool} (N : Nat)
    (A : KSerI lvl w enc lenR t π) : Prop :=
  ∀ o, o + A.len ≤ N → SmallP N (A.code o)

theorem kSmall_liftLvl {N l1 l2 : Nat} (hl : l1 ≤ l2) {t : Ty S} {π : List Bool}
    {A : KSerI l1 w enc lenR t π} (hA : KSmall N A) : KSmall N (A.liftLvl hl) := hA

theorem kSmall_prefixed {N lvl : Nat} (hw : w ≤ N) {t : Ty S} {π : List Bool}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) {A : KSerI lvl w enc lenR t π}
    (hA : KSmall N A) : KSmall N (kserPrefixed h13 pre A) := by
  intro o ho
  change o + (20 * pre.length + A.len) ≤ N at ho
  change SmallP N (wrConstSeqK w lenR pre o ++ A.code (o + 20 * pre.length))
  rw [smallP_append]
  exact ⟨sp_wrConstSeqK hw lenR pre o (by omega), hA _ (by omega)⟩

theorem kSmall_unit {N : Nat} (π : List Bool) :
    KSmall N (kserUnit (S := S) (w := w) (enc := enc) (lenR := lenR) π) :=
  fun _ _ => trivial

theorem kSmall_bool {N : Nat} (hw : w ≤ N) (h13 : 13 ≤ lenR.val) (π : List Bool) :
    KSmall N (kserBool (S := S) (w := w) (enc := enc) h13 π) := by
  intro o ho
  change o + ((navCodeK π).length + 20) ≤ N at ho
  change SmallP N (navCodeK π ++ (.copy rT rX :: putBitK w lenR (o + (navCodeK π).length + 1)))
  rw [smallP_append]
  exact ⟨sp_navCodeK (by omega) π, trivial, sp_putBitK hw lenR (by omega)⟩

theorem kSmall_nat {N : Nat} (hw : w ≤ N) (h13 : 13 ≤ lenR.val) (π : List Bool) :
    KSmall N (kserNat (S := S) (w := w) (enc := enc) h13 π) := by
  intro o ho
  change o + ((navCodeK π).length + 87) ≤ N at ho
  change SmallP N (navCodeK π ++ (.copy rN rX :: wrNatK w lenR (o + (navCodeK π).length + 1)))
  rw [smallP_append]
  exact ⟨sp_navCodeK (by omega) π, trivial, sp_wrNatK hw lenR (by omega)⟩

theorem kSmall_base {N : Nat} (hw : w ≤ N) (h13 : 13 ≤ lenR.val) (b : S.Base) (π : List Bool) :
    KSmall N (kserBase (S := S) (w := w) (enc := enc) h13 b π) := by
  intro o ho
  change o + ((navCodeK π).length + 41) ≤ N at ho
  change SmallP N (navCodeK π ++ (.copy rN rX :: wrBlobK w lenR (o + (navCodeK π).length + 1)))
  rw [smallP_append]
  exact ⟨sp_navCodeK (by omega) π, trivial, sp_wrBlobK hw lenR (by omega)⟩

theorem kSmall_prod {N lvl : Nat} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : KSerI lvl w enc lenR t (π ++ [false])} {B : KSerI lvl w enc lenR u (π ++ [true])}
    (hA : KSmall N A) (hB : KSmall N B) : KSmall N (kserProd h13 A B) := by
  intro o ho
  change o + (A.len + B.len) ≤ N at ho
  change SmallP N (A.code o ++ B.code (o + A.len))
  rw [smallP_append]
  exact ⟨hA o (by omega), hB _ (by omega)⟩

theorem kSmall_opt {N lvl : Nat} (hw : w ≤ N) {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : KSerI lvl w enc lenR t (π ++ [false])} (hA : KSmall N A) :
    KSmall N (kserOpt h13 A) := by
  intro o ho
  change o + ((navCodeK π).length + (1 + ((20 + A.len) + 2 + 20))) ≤ N at ho
  change SmallP N (navCodeK π ++ (.const rD 0 :: iteC (.eq rX rD) (o + (navCodeK π).length + 1)
      (fun o' => wrConstK w lenR true o' ++ A.code (o' + 20))
      (fun o' => wrConstK w lenR false o')))
  rw [smallP_append]
  refine ⟨sp_navCodeK (by omega) π, by simp [SmallF], ?_⟩
  refine sp_iteC (lE := 20 + A.len) (lT := 20) (by simp [wrConstK_length, A.code_length])
    (wrConstK_length _ _ _ _) (by omega) ?_ (sp_wrConstK hw lenR false (by omega))
  rw [smallP_append]
  exact ⟨sp_wrConstK hw lenR true (by omega), hA _ (by omega)⟩

theorem kSmall_sum {N lvl : Nat} (hw : w ≤ N) {t u : Ty S} {π : List Bool}
    (h13 : 13 ≤ lenR.val) {A : KSerI lvl w enc lenR t (π ++ [true])}
    {B : KSerI lvl w enc lenR u (π ++ [true])} (hA : KSmall N A) (hB : KSmall N B) :
    KSmall N (kserSum h13 A B) := by
  intro o ho
  change o + ((navCodeK π).length + (2 + ((20 + B.len) + 2 + (20 + A.len)))) ≤ N at ho
  change SmallP N (navCodeK π ++ ([.load rT rX, .const rD 0] ++
      iteC (.eq rT rD) (o + (navCodeK π).length + 2)
        (fun o' => wrConstK w lenR true o' ++ B.code (o' + 20))
        (fun o' => wrConstK w lenR false o' ++ A.code (o' + 20))))
  rw [smallP_append, smallP_append]
  refine ⟨sp_navCodeK (by omega) π, by simp [SmallP, SmallF], ?_⟩
  refine sp_iteC (lE := 20 + B.len) (lT := 20 + A.len)
    (by simp [wrConstK_length, B.code_length]) (by simp [wrConstK_length, A.code_length])
    (by omega) ?_ ?_
  · rw [smallP_append]
    exact ⟨sp_wrConstK hw lenR true (by omega), hB _ (by omega)⟩
  · rw [smallP_append]
    exact ⟨sp_wrConstK hw lenR false (by omega), hA _ (by omega)⟩

theorem sp_listCodeK {N lvlIn : Nat} (hw : w ≤ N) {t : Ty S} (sR sRem : Fin numRegs)
    {E : KSerI lvlIn w enc lenR t [false]} (hE : KSmall N E) (π : List Bool) (o : Nat)
    (ho : o + ((navCodeK π).length + E.len + 54) ≤ N) :
    SmallP N (listCodeK w lenR sR sRem E π o) := by
  simp only [listCodeK, smallP_append]
  refine ⟨sp_navCodeK (by omega) π, by simp [SmallP, SmallF]; omega,
    sp_loopC (listBodyK_length w lenR sRem E _) (by omega) ?_,
    sp_wrConstK hw lenR false (by omega), trivial, trivial⟩
  simp only [listBodyK, smallP_append]
  exact ⟨sp_wrConstK hw lenR true (by omega), hE _ (by omega), by simp [SmallP, SmallF]; omega⟩

theorem kSmall_listInner {N : Nat} (hw : w ≤ N) (h13 : 13 ≤ lenR.val) {t : Ty S}
    {E : KSerI 0 w enc lenR t [false]} (hE : KSmall N E) (π : List Bool) :
    KSmall N (kserListInner h13 E π) :=
  fun o ho => sp_listCodeK hw rWR rI hE π o ho

theorem kSmall_listOuter {N : Nat} (hw : w ≤ N) (h13 : 13 ≤ lenR.val) {t : Ty S}
    {E : KSerI 1 w enc lenR t [false]} (hE : KSmall N E) (π : List Bool) :
    KSmall N (kserListOuter h13 E π) :=
  fun o ho => sp_listCodeK hw rONE rZ hE π o ho

theorem kSmall_flat {N : Nat} (hw : w ≤ N) (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t = true) (π : List Bool),
      KSmall N (kFlatSer (w := w) (enc := enc) h13 t h π)
  | .base b, _, π => kSmall_base hw h13 b π
  | .unit, _, π => kSmall_unit π
  | .bool, _, π => kSmall_bool hw h13 π
  | .nat, _, π => kSmall_nat hw h13 π
  | .opt t, h, π => kSmall_opt hw h13 (kSmall_flat hw h13 t h (π ++ [false]))
  | .prod t u, h, π =>
      kSmall_prod h13 (kSmall_flat hw h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [false]))
        (kSmall_flat hw h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]))
  | .sum t u, h, π =>
      kSmall_sum hw h13 (kSmall_flat hw h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [true]))
        (kSmall_flat hw h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]))
  | .list _, h, _ => Bool.noConfusion h
  | .tbl _, h, _ => Bool.noConfusion h

theorem sp_toNSerI {N lvl : Nat} (hw : w ≤ N) (h1 : 1 ≤ N) (hl : lvl ≤ 2) {t : Ty S}
    {π : List Bool} (h13 : 13 ≤ lenR.val) {A : KSerI lvl w enc lenR t π} (hA : KSmall N A)
    (o : Nat) (ho : o + (A.toNSerI hl h13).len ≤ N) :
    SmallP N ((A.toNSerI hl h13).code o) := by
  change o + (A.len + 3) ≤ N at ho
  change SmallP N (A.code o ++ [.const rONE 1, .const rZ 0, .const rWR w])
  rw [smallP_append]
  exact ⟨hA o (by omega), by simp [SmallP, SmallF]; omega⟩

end Closure

/-! ### §3 The `.spqrChainAddEpoch` query serializer -/

section SpqrChainAddEpoch

variable {ℓ : ℕ} {Pt : Type} [MainSecurity.BitCodec Pt]

theorem kSmall_spqrDirKSer {N w : Nat} (hw : w ≤ N) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (π : List Bool) : KSmall N (spqrDirKSer (ℓ := ℓ) (Pt := Pt) w h13 π) :=
  kSmall_prod h13 (kSmall_liftLvl _ (kSmall_flat hw h13 _ _ _))
    (kSmall_prod h13 (kSmall_liftLvl _ (kSmall_flat hw h13 _ _ _))
      (kSmall_prod h13 (kSmall_listInner hw h13 (kSmall_flat hw h13 _ _ _) _)
        (kSmall_liftLvl _ (kSmall_flat hw h13 _ _ _))))

theorem kSmall_spqrEpochLinkKSer {N w : Nat} (hw : w ≤ N) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (π : List Bool) :
    KSmall N (spqrEpochLinkKSer (ℓ := ℓ) (Pt := Pt) w h13 π) :=
  kSmall_prod h13 (kSmall_opt hw h13 (kSmall_spqrDirKSer hw h13 _))
    (kSmall_opt hw h13 (kSmall_spqrDirKSer hw h13 _))

theorem kSmall_spqrChainKSer {N w : Nat} (hw : w ≤ N) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (π : List Bool) :
    KSmall N (spqrChainKSer (ℓ := ℓ) (Pt := Pt) w h13 π) :=
  kSmall_prod h13 (kSmall_liftLvl _ (kSmall_flat hw h13 _ _ _))
    (kSmall_prod h13 (kSmall_liftLvl _ (kSmall_flat hw h13 _ _ _))
      (kSmall_prod h13 (kSmall_listOuter hw h13 (kSmall_spqrEpochLinkKSer hw h13 _) _)
        (kSmall_liftLvl _ (kSmall_flat hw h13 _ _ _))))

/-- **`SmallP N` for the `.spqrChainAddEpoch` query serializer** (`w ≤ N`, `1 ≤ N`). -/
theorem sp_spqrChainAddEpochDomSer {N w : Nat} (hw : w ≤ N) (h1 : 1 ≤ N) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : Nat)
    (ho : o + (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).len ≤ N) :
    SmallP N ((spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).code o) :=
  sp_toNSerI hw h1 le_rfl h13
    (kSmall_prefixed hw h13 _
      (kSmall_prod h13 (kSmall_spqrChainKSer hw h13 _)
        (kSmall_liftLvl _ (kSmall_flat hw h13 _ _ _)))) o ho

end SpqrChainAddEpoch

end Computational.Proofs.WordRAM.Session.KSerSmall
