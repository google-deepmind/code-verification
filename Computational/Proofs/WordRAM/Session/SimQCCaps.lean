/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets  -- proof-setup: allow-public-import Fig8BaseQCCaps, fig8AnsCap, fig8DFAnsCap appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import f8SessQueryCodeAll_opCap / dfSessQueryCodeAll_opCap / sessOpAnsCap appear in exported theorems
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst

/-!
# Query-code caps for the all-tag sim query codes (`Session/SimQCCaps`)

**Not trusted.** Proves `Fig8BaseQCCaps` (`QueryW (2^192)`, `QueryL 4225` on the
`sessSmallTag`-clamped code, `QueryR 32`) for `f8SessQueryCodeAll_opCap` and
`dfSessQueryCodeAll_opCap`, the query codes used by the simulators in `dynOuterDFCompiled`.
These differ from the `OfChal` codes handled in `OuterDFBankedCodeCaps` only in the extra
non-flat `.spqr .spqrChainAddEpoch` tag (served by `spqrChainAddEpochDomSer`), whose
`PrimW` / length facts are established here.
-/

public section

open _root_.MainSecurity (RAMInstr BitCodec)
open _root_.ReductionDsl (Sig Ty)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Native.PqQuerySer (sp_iteC sp_loopC)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC)
open Computational.Proofs.WordRAM.Native.Code (loopC)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rC rD rI rN rONE rR rSB rT rWR rX rZ)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (putBitK putBitK_length preK zeroArmK
  tailK wrConstK wrConstK_length wrConstSeqK wrConstSeqK_length natBodyK natBodyK_length wrNatK
  rdBitK blobLenK blobBodyK wrBlobK navStepK navCodeK KSerI KSerI.liftLvl KSerI.toNSerI kserPrefixed
  kserUnit kserBool kserNat kserBase kserProd kserOpt kserSum listBodyK listBodyK_length listCodeK
  kserListGen kserListInner kserListOuter kFlatSer spqrDirKSer spqrEpochLinkKSer spqrChainKSer
  spqrChainAddEpochDomSer)

namespace Computational.Proofs.WordRAM.Session.SimQCCaps

private theorem sp_putBitK {N w o : Nat} (lenR : Fin numRegs) (hw : w ≤ N) (h1 : 1 ≤ N) (ho : o + 19 ≤ N) :
    SmallP N (putBitK w lenR o) := by
  simp [putBitK, preK, zeroArmK, tailK, iteC, SmallP, SmallF]
  omega

private theorem sp_wrConstK {N w o : Nat} (lenR : Fin numRegs) (b : Bool) (hw : w ≤ N) (h1 : 1 ≤ N) (ho : o + 20 ≤ N) :
    SmallP N (wrConstK w lenR b o) :=
  ⟨by simp only [SmallF]; split <;> omega, sp_putBitK lenR hw h1 (by omega)⟩

private theorem sp_wrConstSeqK {N w : Nat} (lenR : Fin numRegs) (hw : w ≤ N) (h1 : 1 ≤ N) :
    ∀ (bs : List Bool) (o : Nat), o + 20 * bs.length ≤ N → SmallP N (wrConstSeqK w lenR bs o)
  | [], _, _ => trivial
  | b :: bs, o, ho => by
      simp only [List.length_cons] at ho
      simp only [wrConstSeqK, smallP_append]
      exact ⟨sp_wrConstK lenR b hw h1 (by omega), sp_wrConstSeqK lenR hw h1 bs (o + 20) (by omega)⟩

private theorem sp_wrNatK {N w o : Nat} (lenR : Fin numRegs) (hw : w ≤ N) (h1 : 1 ≤ N) (ho : o + 86 ≤ N) :
    SmallP N (wrNatK w lenR o) := by
  unfold wrNatK
  refine ⟨by simp [SmallF], ?_⟩
  simp only [smallP_append]
  refine ⟨?_, sp_wrConstK lenR false hw h1 (by omega), sp_wrConstK lenR false hw h1 (by omega)⟩
  refine sp_loopC (lB := 43) (natBodyK_length w lenR _) (by omega) ?_
  simp only [natBodyK, smallP_append]
  refine ⟨sp_wrConstK lenR true hw h1 (by omega), by simp [SmallP, SmallF, h1], sp_putBitK lenR hw h1 (by omega),
    by simp [SmallP, SmallF, h1]⟩

private theorem sp_wrBlobK {N w o : Nat} (lenR : Fin numRegs) (hw : w ≤ N) (h1 : 1 ≤ N) (ho : o + 40 ≤ N) :
    SmallP N (wrBlobK w lenR o) := by
  unfold wrBlobK
  simp only [smallP_append]
  refine ⟨⟨by simp [SmallP, SmallF, h1], by simp [blobLenK, SmallP, SmallF, h1]⟩, ?_⟩
  refine sp_loopC (lB := 32) (by simp [blobBodyK, rdBitK, blobLenK, putBitK_length]) (by omega) ?_
  simp only [blobBodyK, smallP_append]
  exact ⟨by simp [rdBitK, SmallP, SmallF]; omega, sp_putBitK lenR hw h1 (by omega),
    by simp [blobLenK, SmallP, SmallF, h1]⟩

private theorem sp_navStepsK {N : Nat} (h1 : 1 ≤ N) : ∀ π : List Bool, SmallP N (π.flatMap navStepK)
  | [] => trivial
  | b :: π => by
      rw [List.flatMap_cons, smallP_append]
      exact ⟨by cases b <;> simp [navStepK, SmallP, SmallF, h1], sp_navStepsK h1 π⟩

private theorem sp_navCodeK {N : Nat} (h1 : 1 ≤ N) (π : List Bool) : SmallP N (navCodeK π) :=
  ⟨trivial, sp_navStepsK h1 π⟩

/-- `SmallP` predicate for a `KSerI`. -/
private def KSP {S : Sig} {lvl w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    {t : Ty S} {π : List Bool} (N : Nat) (A : KSerI lvl w enc lenR t π) : Prop :=
  ∀ o, o + A.len ≤ N → SmallP N (A.code o)

section
variable {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

private theorem ksp_liftLvl {l1 l2 : Nat} (hl : l1 ≤ l2) {t : Ty S} {π : List Bool}
    {A : KSerI l1 w enc lenR t π} (hA : KSP N A) : KSP N (A.liftLvl hl) := hA

private theorem ksp_prefixed {lvl : Nat} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (hw : w ≤ N) (h1 : 1 ≤ N)
    (pre : List Bool) {A : KSerI lvl w enc lenR t π} (hA : KSP N A) :
    KSP N (kserPrefixed h13 pre A) := by
  intro o ho
  change o + (20 * pre.length + A.len) ≤ N at ho
  exact smallP_append.2 ⟨sp_wrConstSeqK lenR hw h1 pre o (by omega), hA _ (by omega)⟩

private theorem ksp_unit (π : List Bool) : KSP N (kserUnit (S := S) (w := w) (enc := enc) (lenR := lenR) π) :=
  fun _ _ => trivial

private theorem ksp_bool (h13 : 13 ≤ lenR.val) (hw : w ≤ N) (h1 : 1 ≤ N) (π : List Bool) :
    KSP N (kserBool (S := S) (enc := enc) (w := w) h13 π) := by
  intro o ho
  change o + ((navCodeK π).length + 20) ≤ N at ho
  exact smallP_append.2 ⟨sp_navCodeK h1 π, trivial, sp_putBitK lenR hw h1 (by omega)⟩

private theorem ksp_nat (h13 : 13 ≤ lenR.val) (hw : w ≤ N) (h1 : 1 ≤ N) (π : List Bool) :
    KSP N (kserNat (S := S) (enc := enc) (w := w) h13 π) := by
  intro o ho
  change o + ((navCodeK π).length + 87) ≤ N at ho
  exact smallP_append.2 ⟨sp_navCodeK h1 π, trivial, sp_wrNatK lenR hw h1 (by omega)⟩

private theorem ksp_base (h13 : 13 ≤ lenR.val) (hw : w ≤ N) (h1 : 1 ≤ N) (b : S.Base) (π : List Bool) :
    KSP N (kserBase (S := S) (enc := enc) (w := w) h13 b π) := by
  intro o ho
  change o + ((navCodeK π).length + 41) ≤ N at ho
  exact smallP_append.2 ⟨sp_navCodeK h1 π, trivial, sp_wrBlobK lenR hw h1 (by omega)⟩

private theorem ksp_prod {lvl : Nat} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : KSerI lvl w enc lenR t (π ++ [false])} {B : KSerI lvl w enc lenR u (π ++ [true])}
    (hA : KSP N A) (hB : KSP N B) : KSP N (kserProd h13 A B) := by
  intro o ho
  change o + (A.len + B.len) ≤ N at ho
  exact smallP_append.2 ⟨hA o (by omega), hB _ (by omega)⟩

private theorem ksp_opt {lvl : Nat} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (hw : w ≤ N) (h1 : 1 ≤ N)
    {A : KSerI lvl w enc lenR t (π ++ [false])} (hA : KSP N A) : KSP N (kserOpt h13 A) := by
  intro o ho
  change o + ((navCodeK π).length + (1 + ((20 + A.len) + 2 + 20))) ≤ N at ho
  refine smallP_append.2 ⟨sp_navCodeK h1 π, Nat.zero_le _, ?_⟩
  refine sp_iteC (lE := 20 + A.len) (lT := 20) (by simp [wrConstK_length, A.code_length])
    (wrConstK_length _ _ _ _) (by omega) ?_ (sp_wrConstK lenR false hw h1 (by omega))
  exact smallP_append.2 ⟨sp_wrConstK lenR true hw h1 (by omega), hA _ (by omega)⟩

private theorem ksp_sum {lvl : Nat} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (hw : w ≤ N) (h1 : 1 ≤ N)
    {A : KSerI lvl w enc lenR t (π ++ [true])} {B : KSerI lvl w enc lenR u (π ++ [true])}
    (hA : KSP N A) (hB : KSP N B) : KSP N (kserSum h13 A B) := by
  intro o ho
  change o + ((navCodeK π).length + (2 + ((20 + B.len) + 2 + (20 + A.len)))) ≤ N at ho
  refine smallP_append.2 ⟨sp_navCodeK h1 π, smallP_append.2 ⟨by simp [SmallP, SmallF], ?_⟩⟩
  refine sp_iteC (lE := 20 + B.len) (lT := 20 + A.len) (by simp [wrConstK_length, B.code_length])
    (by simp [wrConstK_length, A.code_length]) (by omega) ?_ ?_
  · exact smallP_append.2 ⟨sp_wrConstK lenR true hw h1 (by omega), hB _ (by omega)⟩
  · exact smallP_append.2 ⟨sp_wrConstK lenR false hw h1 (by omega), hA _ (by omega)⟩

private theorem sp_listCodeK {lvlIn : Nat} {t : Ty S} (hw : w ≤ N) (h1 : 1 ≤ N) (sR sRem : Fin numRegs)
    {E : KSerI lvlIn w enc lenR t [false]} (hE : KSP N E) (π : List Bool) (o : Nat)
    (ho : o + ((navCodeK π).length + E.len + 54) ≤ N) :
    SmallP N (listCodeK w lenR sR sRem E π o) := by
  unfold listCodeK
  dsimp only
  simp only [smallP_append]
  refine ⟨sp_navCodeK h1 π, by simp [SmallP, SmallF, h1], ?_, sp_wrConstK lenR false hw h1 (by omega),
    by simp [SmallP, SmallF]⟩
  refine sp_loopC (lB := E.len + 25) (listBodyK_length w lenR sRem E _) (by omega) ?_
  simp only [listBodyK, smallP_append]
  exact ⟨sp_wrConstK lenR true hw h1 (by omega), hE _ (by omega), by simp [SmallP, SmallF, h1]⟩

private theorem ksp_listInner (h13 : 13 ≤ lenR.val) (hw : w ≤ N) (h1 : 1 ≤ N) {t : Ty S}
    {E : KSerI 0 w enc lenR t [false]} (hE : KSP N E) (π : List Bool) :
    KSP N (kserListInner h13 E π) :=
  fun o ho => sp_listCodeK hw h1 _ _ hE π o ho

private theorem ksp_listOuter (h13 : 13 ≤ lenR.val) (hw : w ≤ N) (h1 : 1 ≤ N) {t : Ty S}
    {E : KSerI 1 w enc lenR t [false]} (hE : KSP N E) (π : List Bool) :
    KSP N (kserListOuter h13 E π) :=
  fun o ho => sp_listCodeK hw h1 _ _ hE π o ho

private theorem ksp_kFlatSer (h13 : 13 ≤ lenR.val) (hw : w ≤ N) (h1 : 1 ≤ N) :
    ∀ (t : Ty S) (h : _) (π : List Bool), KSP N (kFlatSer (w := w) (enc := enc) h13 t h π)
  | .base b, _, π => ksp_base h13 hw h1 b π
  | .unit, _, π => ksp_unit π
  | .bool, _, π => ksp_bool h13 hw h1 π
  | .nat, _, π => ksp_nat h13 hw h1 π
  | .opt t, h, π => ksp_opt h13 hw h1 (ksp_kFlatSer h13 hw h1 t h (π ++ [false]))
  | .prod t u, h, π =>
      ksp_prod h13 (ksp_kFlatSer h13 hw h1 t (Bool.and_eq_true_iff.1 h).1 (π ++ [false]))
        (ksp_kFlatSer h13 hw h1 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]))
  | .sum t u, h, π =>
      ksp_sum h13 hw h1 (ksp_kFlatSer h13 hw h1 t (Bool.and_eq_true_iff.1 h).1 (π ++ [true]))
        (ksp_kFlatSer h13 hw h1 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]))
  | .list _, h, _ => Bool.noConfusion h
  | .tbl _, h, _ => Bool.noConfusion h

private theorem sp_toNSerI {lvl : Nat} (hl : lvl ≤ 2) {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (hw : w ≤ N) (h1 : 1 ≤ N) {A : KSerI lvl w enc lenR t π} (hA : KSP N A) (o : Nat)
    (ho : o + (A.toNSerI hl h13).len ≤ N) : SmallP N ((A.toNSerI hl h13).code o) := by
  change o + (A.len + 3) ≤ N at ho
  exact smallP_append.2 ⟨hA o (by omega), by simp [SmallP, SmallF, h1, hw]⟩

end

section Chain

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w N : ℕ} {lenR : Fin numRegs}

private theorem ksp_spqrDirKSer (h13 : 13 ≤ lenR.val) (hw : w ≤ N) (h1 : 1 ≤ N) (π : List Bool) :
    KSP N (spqrDirKSer (ℓ := ℓ) (Pt := Pt) w h13 π) := by
  unfold spqrDirKSer
  exact ksp_prod h13 (ksp_liftLvl _ (ksp_kFlatSer h13 hw h1 _ _ _))
    (ksp_prod h13 (ksp_liftLvl _ (ksp_kFlatSer h13 hw h1 _ _ _))
      (ksp_prod h13 (ksp_listInner h13 hw h1 (ksp_kFlatSer h13 hw h1 _ _ _) _)
        (ksp_liftLvl _ (ksp_kFlatSer h13 hw h1 _ _ _))))

private theorem ksp_spqrEpochLinkKSer (h13 : 13 ≤ lenR.val) (hw : w ≤ N) (h1 : 1 ≤ N) (π : List Bool) :
    KSP N (spqrEpochLinkKSer (ℓ := ℓ) (Pt := Pt) w h13 π) := by
  unfold spqrEpochLinkKSer
  exact ksp_prod h13 (ksp_opt h13 hw h1 (ksp_spqrDirKSer h13 hw h1 _))
    (ksp_opt h13 hw h1 (ksp_spqrDirKSer h13 hw h1 _))

private theorem ksp_spqrChainKSer (h13 : 13 ≤ lenR.val) (hw : w ≤ N) (h1 : 1 ≤ N) (π : List Bool) :
    KSP N (spqrChainKSer (ℓ := ℓ) (Pt := Pt) w h13 π) := by
  unfold spqrChainKSer
  exact ksp_prod h13 (ksp_liftLvl _ (ksp_kFlatSer h13 hw h1 _ _ _))
    (ksp_prod h13 (ksp_liftLvl _ (ksp_kFlatSer h13 hw h1 _ _ _))
      (ksp_prod h13 (ksp_listOuter h13 hw h1 (ksp_spqrEpochLinkKSer h13 hw h1 _) _)
        (ksp_liftLvl _ (ksp_kFlatSer h13 hw h1 _ _ _))))

private theorem sp_spqrChainAddEpochDomSer (h13 : 13 ≤ lenR.val) (hw : w ≤ N) (h1 : 1 ≤ N)
    (pre : List Bool) (o : Nat)
    (ho : o + (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).len ≤ N) :
    SmallP N ((spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).code o) := by
  unfold spqrChainAddEpochDomSer at ho ⊢
  exact sp_toNSerI _ h13 hw h1 (ksp_prefixed h13 hw h1 _
    (ksp_prod h13 (ksp_spqrChainKSer h13 hw h1 _) (ksp_liftLvl _ (ksp_kFlatSer h13 hw h1 _ _ _)))) o ho

private theorem spqrChainAddEpochDomSer_len (h13 : 13 ≤ lenR.val) :
    (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 [false]).len ≤ 1800 := by
  have ht : (Computational.Proofs.WordRAM.Native.SessQuerySer.sessOpTagBits
      (.spqr .spqrChainAddEpoch)).length ≤ 24 := by decide +kernel
  simp only [spqrChainAddEpochDomSer, KSerI.toNSerI, kserPrefixed, kserProd, spqrChainKSer,
    spqrEpochLinkKSer, spqrDirKSer, kserOpt, KSerI.liftLvl, kserListOuter, kserListInner,
    kserListGen, kFlatSer, kserBase, List.length_append]
  simp [navCodeK, navStepK]
  omega

end Chain

open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open _root_.CryptoVerification.E2E (Bytes)
open _root_.CryptoVerification.E2E.RAM (Fig8DFG Fig8G sessionRAMTimeMax)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open _root_.ReductionDsl (atomicSig)
open _root_.SessionPrim (SessOp)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (sp_pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqQuerySer (sp_nwSerCode)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nwSerCode_length)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPtDesCode_length)
open Computational.Proofs.WordRAM.Native.SessQuerySer (regQ_ge13)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (dfChalQC dfSessQueryCode fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (mkSessQueryCodeOfChal reSampQC)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen clampQueryCode
  dfSessQueryCode_queryL dfSessQueryCode_queryW primW_codeQueryN sLayPtDesLen_eq sLayPtPlainLen
  sessSmallTag sp_sLayPtDesCode)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8Delta fig8FB fig8HB fig8TS
  fig8_hWidth)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (fig8StepTS)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (f8SessQueryCode_tight
  f8SessQueryCode_tight_queryL f8SessQueryCode_tight_queryW)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets (Fig8BaseQCCaps)
open _root_.ReductionDsl (SMTagDF fig8SmIface fig8SmIfaceDF)
open _root_.CryptoVerification.E2E.RAM (fsQ)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalQC_tight f8ChalQC_tight35)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmWireBij fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (mkSessPrimTagCodePt
  mkSessQueryCodeAll)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (dfSessQueryCodeAll_opCap_queryR
  f8SessQueryCodeAll_opCap_queryR outerDFDelta outerDFTD outerDFTS outerDF_hWidth outerFB outerHB
  outerPhaseCostCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfSessQueryCodeAll_opCap
  f8SessQueryCodeAll_opCap mkSessQueryCodeAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap
  sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (mkSessQueryCodeAll_cap)

private theorem primW_mkSessPrimTagCodePt {ℓ w cap N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) (hcap : cap ≤ N)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : ReductionDsl.Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag}
    (S0 : NSerI w (aEnc ℓ Pt) regQ ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hS0 : ∀ o, o + S0.len ≤ N → SmallP N (S0.code o))
    (hcod : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).NoTbl) :
    let e := mkSessPrimTagCodePt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI w hw0 cap (g := g) S0 hcod
    PrimW N e.1 e.2.1 e.2.2.1 :=
  primW_codeQueryN
    (fun o ho => ⟨nwSerCode_length _ regX o,
      sp_nwSerCode _ regX o (by omega) hwN ho (hS0 (o + 5) (by omega))⟩)
    (fun _ ho => sp_pqLenGuardBlk hcap ho)
    (fun o ho => ⟨sLayPtDesCode_length w hw0 _ hcod o,
      sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ hcod o ho⟩)

private theorem mkSessPrimTagCodePt_len_eq {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : ReductionDsl.Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag}
    (S0 : NSerI w (aEnc ℓ Pt) regQ ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hcod : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).NoTbl) :
    (mkSessPrimTagCodePt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI w hw0 cap (g := g) S0 hcod).2.1 =
      (5 + S0.len + 5) +
      5 + (8 + sLayPtPlainLen ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) + 1) +
        12 := by
  dsimp only [mkSessPrimTagCodePt]
  rw [sLayPtDesLen_eq]

private theorem chainCod_plainLen_le {ℓ : ℕ} {Pt : Type} :
    sLayPtPlainLen (ReductionDsl.AtomicSpqrKemOp.cod ℓ Pt .spqrChainAddEpoch) ≤ 1300 := by
  dsimp only [ReductionDsl.AtomicSpqrKemOp.cod, ReductionDsl.spqrChainT,
    ReductionDsl.spqrEpochLinkT, ReductionDsl.spqrDirT, ReductionDsl.spqrPrevEntryT,
    ReductionDsl.spqrParamsT, ReductionDsl.B, ReductionDsl.U32, ReductionDsl.U64, ReductionDsl.BV256,
    sLayPtPlainLen, aSortDesLen]
  omega

private theorem sessOpAnsCap_le_192 {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (o : SessOp) :
    sessOpAnsCap ℓ o ≤ 2 ^ 192 := by
  have h1 := sessOpAnsCap_le_primCap ℓ o
  have h2 : 18 * 10 ^ 6 + 2 ^ 23 ≤ 2 ^ 192 := by norm_num
  omega

private theorem chain_primW {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    {capOp : SessOp → ℕ} (hcap : capOp (.spqr .spqrChainAddEpoch) ≤ N)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : ReductionDsl.Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (chalQC : QueryCode I) (h) :
    let qc := mkSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI w hw0 capOp chalQC
    PrimW N (qc.gQ (.inl ⟨.inr .spqrChainAddEpoch, h⟩)) (qc.lQ (.inl ⟨.inr .spqrChainAddEpoch, h⟩))
      (qc.rQ (.inl ⟨.inr .spqrChainAddEpoch, h⟩)) := by
  dsimp only [mkSessQueryCodeAll_opCap, mkSessQueryCodeAll_cap, mkSessQueryCodeAll]
  split_ifs with ho
  · exact absurd ho (by decide)
  · exact primW_mkSessPrimTagCodePt hw0 hwN h512 hPtN hℓN hcap hI _
      (fun o' ho' => sp_spqrChainAddEpochDomSer regQ_ge13 hwN (by omega) [false] o' ho') _

private theorem chain_lQ {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) {capOp : SessOp → ℕ}
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : ReductionDsl.Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (chalQC : QueryCode I) (h) :
    (mkSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI w hw0 capOp chalQC).lQ
        (.inl ⟨.inr .spqrChainAddEpoch, h⟩) + 6 ≤ 4225 := by
  have hlen := spqrChainAddEpochDomSer_len (ℓ := ℓ) (Pt := Pt) (w := w) regQ_ge13
  have hcod : sLayPtPlainLen ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod
      (.inl ⟨.inr .spqrChainAddEpoch, h⟩)) ≤ 1300 := chainCod_plainLen_le (ℓ := ℓ) (Pt := Pt)
  dsimp only [mkSessQueryCodeAll_opCap, mkSessQueryCodeAll_cap, mkSessQueryCodeAll]
  split_ifs with ho
  · exact absurd ho (by decide)
  · erw [mkSessPrimTagCodePt_len_eq]
    omega

private theorem f8AnsCap_le_192 {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    ∀ g₀, fig8AnsCap ℓ q n g₀ ≤ 2 ^ 192 := by
  have hfit : Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8TS ℓ w n q < 2 ^ w :=
    fig8_hWidth hWin hℓ hW
  have hw2 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have htot : Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8TS ℓ w n q ≤ 2 ^ 192 :=
    (Nat.lt_of_lt_of_le hfit hw2).le
  have hHB_hmax : fig8HB ℓ n ≤ Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q := by
    unfold Hmax; exact Nat.le_add_right _ _
  have hQM : sessQueryMaxF8 ℓ n ≤ fig8HB ℓ n := by
    dsimp only [fig8HB, fig8FB]
    exact (Nat.le_add_right _ 64).trans (Nat.le_add_right _ _)
  have hTS : 48 * ℓ + 2 ^ 28 * (q + 2) ≤ fig8TS ℓ w n q := by
    dsimp only [fig8TS, fig8StepTS]
    have hk : 0 < 2 * (9 * w + 160) :=
      Nat.mul_pos (by decide) (Nat.add_pos_right (9 * w) (by decide))
    exact (Nat.le_mul_of_pos_left (48 * ℓ + 2 ^ 28 * (q + 2)) hk).trans
      ((Nat.le_add_left _ (192 * n)).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 2048)))
  have hBound : sessQueryMaxF8 ℓ n + (48 * ℓ + 2 ^ 28 * (q + 2)) ≤ 2 ^ 192 :=
    (Nat.add_le_add hQM hTS).trans ((Nat.add_le_add_right hHB_hmax _).trans htot)
  intro g₀
  refine le_trans ?_ hBound
  clear hWin hW hfit hw2 htot hHB_hmax hQM hTS hBound
  cases g₀ <;> dsimp only [fig8AnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega

private theorem dfAnsCap_le_192 {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    ∀ g₀, fig8DFAnsCap ℓ q n g₀ ≤ 2 ^ 192 := by
  have hfit := outerDF_hWidth (qep := qep) hWin hℓ hW
  have hw2 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have htot : Hmax (outerHB ℓ n) (outerDFDelta ℓ n q) q + outerDFTS ℓ n q ≤ 2 ^ 192 :=
    (Nat.lt_of_lt_of_le hfit hw2).le
  have hD : outerDFDelta ℓ n q ≤ (q + 2) * outerDFDelta ℓ n q :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hHD : outerHB ℓ n + outerDFDelta ℓ n q ≤ 2 ^ 192 := by
    unfold Hmax at htot; omega
  have hDl : 4096 * ℓ + 35 * (2 ^ 40 * (q + 2)) ≤ outerDFDelta ℓ n q := by
    dsimp only [outerDFDelta, outerDFTD, outerPhaseCostCap]; omega
  intro g₀
  have hBound : sessQueryMaxF8 ℓ n + (4096 * ℓ + 35 * (2 ^ 40 * (q + 2))) ≤ 2 ^ 192 := by
    have h1 : sessQueryMaxF8 ℓ n ≤ outerHB ℓ n := by dsimp only [outerHB, outerFB]; omega
    exact (Nat.add_le_add h1 hDl).trans hHD
  refine le_trans ?_ hBound
  clear hWin hW hfit hw2 htot hD hHD hDl hBound
  cases g₀ <;> dsimp only [fig8DFAnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega

theorem qcSimF8_caps {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (f8SessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := by omega
  have hf8Cap : fig8CapNat ≤ 2 ^ 192 := by dsimp only [fig8CapNat]; norm_num
  have hf8Ans := f8AnsCap_le_192 hWin hℓ hW
  let capAt (g : (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt)).Tag) : ℕ :=
    match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  have hcapAt : ∀ g, capAt g ≤ 2 ^ 192 := by
    intro g
    dsimp only [capAt]
    cases sessOpOfBaseTag g with
    | none => exact Nat.zero_le _
    | some o => exact sessOpAnsCap_le_192 hℓ o
  have hEq : ∀ g, (∃ h, g = .inl ⟨.inr .spqrChainAddEpoch, h⟩) ∨
      ((f8SessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          w hw0 (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat).gQ g =
        (f8SessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capAt g) (fig8AnsCap ℓ q n) fig8CapNat).gQ g ∧
      (f8SessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          w hw0 (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat).lQ g =
        (f8SessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capAt g) (fig8AnsCap ℓ q n) fig8CapNat).lQ g ∧
      (f8SessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          w hw0 (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat).rQ g =
        (f8SessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capAt g) (fig8AnsCap ℓ q n) fig8CapNat).rQ g) := by
    rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g₀))
    · exact nomatch hh
    · exact .inr ⟨rfl, rfl, rfl⟩
    · cases o <;> exact .inr ⟨rfl, rfl, rfl⟩
    · cases o <;> exact .inr ⟨rfl, rfl, rfl⟩
    · exact .inr ⟨rfl, rfl, rfl⟩
    · cases o <;> exact .inr ⟨rfl, rfl, rfl⟩
    · cases o <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨rfl, rfl, rfl⟩
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact .inr ⟨rfl, rfl, rfl⟩
    · exact .inr ⟨rfl, rfl, rfl⟩
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩,
    f8SessQueryCodeAll_opCap_queryR hw0 (by decide) _ _⟩
  · rcases hEq g with ⟨h, rfl⟩ | ⟨hg, hl, hr⟩
    · have hc := chain_primW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (capOp := sessOpAnsCap ℓ) hw0 hwN h512 hPtN hℓN
        (sessOpAnsCap_le_192 hℓ _) (fig8SmWireBij ℓ Pt)
        (f8ChalQC_tight35 w hw0 (fig8AnsCap ℓ q n) fig8CapNat) h
      dsimp only [reSampQC, f8SessQueryCodeAll_opCap]
      exact hc
    · have hBase := (f8SessQueryCode_tight_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        hw0 hwN h512 hPtN hℓN (hcapAt g) hf8Ans hf8Cap).primW g
      dsimp only [reSampQC] at hBase ⊢
      rw [hg, hl, hr]
      exact hBase
  · rcases hEq g with ⟨h, rfl⟩ | ⟨_, hl, _⟩
    · dsimp only [reSampQC, clampQueryCode, sessSmallTag]
      exact chain_lQ (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (capOp := sessOpAnsCap ℓ) hw0 (fig8SmWireBij ℓ Pt)
        (f8ChalQC_tight35 w hw0 (fig8AnsCap ℓ q n) fig8CapNat) h
    · have hBase := (f8SessQueryCode_tight_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        (capPrim := capAt g) (capTag := fig8AnsCap ℓ q n) (capNat := fig8CapNat) hw0 le_rfl).len_le g
      dsimp only [reSampQC, clampQueryCode] at hBase ⊢
      rw [hl]
      exact hBase

private theorem dfChalQC_tight_fields {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) (capTag : SMTagDF → ℕ) (capNat : ℕ) (g₀ : SMTagDF) :
    (dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).gQ g₀ =
        (dfChalQC (ℓ := ℓ) (Pt := Pt) w hw0 (capTag g₀) capNat).gQ g₀ ∧
      (dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).lQ g₀ =
        (dfChalQC (ℓ := ℓ) (Pt := Pt) w hw0 (capTag g₀) capNat).lQ g₀ ∧
      (dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).rQ g₀ =
        (dfChalQC (ℓ := ℓ) (Pt := Pt) w hw0 (capTag g₀) capNat).rQ g₀ := by
  cases g₀ <;> exact ⟨rfl, rfl, rfl⟩

theorem qcSimDF_caps {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (dfSessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := by omega
  have hf8Cap : fig8CapNat ≤ 2 ^ 192 := by dsimp only [fig8CapNat]; norm_num
  have hdfAns := dfAnsCap_le_192 hWin hℓ hW
  let capAt (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)).Tag) : ℕ :=
    match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  let capFor (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)).Tag) : ℕ :=
    match g with
    | .inr (.inr g₀) => fig8DFAnsCap ℓ q n g₀
    | _ => capAt g
  have hcapAt : ∀ g, capAt g ≤ 2 ^ 192 := by
    intro g
    dsimp only [capAt]
    cases sessOpOfBaseTag g with
    | none => exact Nat.zero_le _
    | some o => exact sessOpAnsCap_le_192 hℓ o
  have hcapFor : ∀ g, capFor g ≤ 2 ^ 192 := by
    intro g
    rcases g with g₁ | (g₂ | g₀)
    · exact hcapAt (.inl g₁)
    · exact hcapAt (.inr (.inl g₂))
    · exact hdfAns g₀
  have hEq : ∀ g, (∃ h, g = .inl ⟨.inr .spqrChainAddEpoch, h⟩) ∨
      ((dfSessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat).gQ g =
        (dfSessQueryCode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (capFor g) fig8CapNat).gQ g ∧
      (dfSessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat).lQ g =
        (dfSessQueryCode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (capFor g) fig8CapNat).lQ g ∧
      (dfSessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat).rQ g =
        (dfSessQueryCode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (capFor g) fig8CapNat).rQ g) := by
    rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g₀))
    · exact nomatch hh
    · exact .inr ⟨rfl, rfl, rfl⟩
    · cases o <;> exact .inr ⟨rfl, rfl, rfl⟩
    · cases o <;> exact .inr ⟨rfl, rfl, rfl⟩
    · exact .inr ⟨rfl, rfl, rfl⟩
    · cases o <;> exact .inr ⟨rfl, rfl, rfl⟩
    · cases o <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨rfl, rfl, rfl⟩
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact .inr ⟨rfl, rfl, rfl⟩
    · have hc := dfChalQC_tight_fields (ℓ := ℓ) (Pt := Pt) hw0 (fig8DFAnsCap ℓ q n)
        fig8CapNat g₀
      refine .inr ?_
      dsimp only [dfSessQueryCodeAll_opCap, mkSessQueryCodeAll_opCap, mkSessQueryCodeAll_cap,
        mkSessQueryCodeAll, dfSessQueryCode, mkSessQueryCodeOfChal]
      exact hc
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩,
    dfSessQueryCodeAll_opCap_queryR hw0 (by decide) _ _⟩
  · rcases hEq g with ⟨h, rfl⟩ | ⟨hg, hl, hr⟩
    · have hc := chain_primW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (capOp := sessOpAnsCap ℓ) hw0 hwN h512 hPtN hℓN
        (sessOpAnsCap_le_192 hℓ _) (fig8SmDFWireBij ℓ Pt)
        (dfChalQC_tight w hw0 (fig8DFAnsCap ℓ q n) fig8CapNat) h
      dsimp only [reSampQC, dfSessQueryCodeAll_opCap]
      exact hc
    · have hBase := (dfSessQueryCode_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        hw0 hwN h512 hPtN hℓN (hcapFor g) hf8Cap).primW g
      dsimp only [reSampQC] at hBase ⊢
      rw [hg, hl, hr]
      exact hBase
  · rcases hEq g with ⟨h, rfl⟩ | ⟨_, hl, _⟩
    · dsimp only [reSampQC, clampQueryCode, sessSmallTag]
      exact chain_lQ (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (capOp := sessOpAnsCap ℓ) hw0 (fig8SmDFWireBij ℓ Pt)
        (dfChalQC_tight w hw0 (fig8DFAnsCap ℓ q n) fig8CapNat) h
    · have hBase := (dfSessQueryCode_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (cap := capFor g) (capNat := fig8CapNat)
        hw0 le_rfl).len_le g
      dsimp only [reSampQC, clampQueryCode] at hBase ⊢
      rw [hl]
      exact hBase

end Computational.Proofs.WordRAM.Session.SimQCCaps
