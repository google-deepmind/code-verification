/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.TransducerLink2  -- proof-setup: allow-public-import advQuerySitesAux appears in OuterDFTransducerCodeCaps
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported code-cap theorems
public import Computational.Proofs.WordRAM.Session.BankedCodeCapsBase
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import compileDynFig8Red, dynFig8CompiledReds, and dynSessionRAMReds appear in exported signatures
public import Computational.Proofs.WordRAM.Session.PrependConstIds  -- proof-setup: allow-public-import prependDescBitsCap appears in OuterDFTransducerCodeCaps.descBits_prepend_lt
public import Computational.Proofs.WordRAM.Session.Fig8RedNodes  -- proof-setup: allow-public-import fig8SrcNodes appears in exported code-cap theorems
public import Computational.Proofs.WordRAM.Session.OuterDFRedNodes  -- proof-setup: allow-public-import SrcNodesLe bounds appear in exported code-cap theorems
public import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps  -- proof-setup: allow-public-import pureCodeCapB, fsCodeCapOpB, and fig8CodeCapOpB appear in exported theorems
import Computational.Proofs.LibsignalCli.HeadlineSession
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.SessOpAnsCap

/-!
# `OuterDF` (DeliverForge) Transducer Code Caps (`Session/OuterDFBankedCodeCaps`)

**Not trusted.** Structural code-size, `descBits`, register, and query-site caps for the
seven compiled dynamic `OuterDF` reduction families (`#53–#59`) of `dynOuterDFCompiled`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.RAM (Fig8DFG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSession (GRedBounded ratchetCostBudget)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec OracleRAMTransducer RAMInstr RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp Comp CostedReduction Expr GameCodec IdKey Iface Ops Sig Ty Var
  atomicCurveCheckOps atomicFig8Ops atomicPtDecOps atomicPureOps atomicSessionOps atomicSig
  atomicSpqrKemOps bits ckaTargetIface fig8SmCodecDF fig8SmIfaceDF fsaeadHeaderIface
  prngTargetIface)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps

export Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (pureCodeCapB fsCodeCapOpB
  fig8CodeCapOpB)
export Computational.Proofs.WordRAM.Session.BankedCodeCapsBase (Fig8BaseQCCaps sessPureOpWK)

open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.BankedCodeCapsBase (ckaOpCapQC_caps
  compileDynFig8Base_staticCaps dynFig8SingleRed_lifted_sums elimDynRed_lifted_sums fsQC_caps
  mkOpCapQCCaps prngQC_caps qc_width_bounds redOps_fig8Cap_elimDynRed_of_inst)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT defaultIdKey dynExtOps dynInTy
  elimDynRed instDynRed pureOpLiftFig8)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynBCka dynBCkaU dynBPrng dynBPrngU
  dynChallSimDF redOps_dynFig8SingleRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynBFs dynBFsExt_inst dynBFsU
  dynBFsUExt_inst)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynOuterDFRed
  dynFig8SmDFCodecCode dynOuterDFCompiled)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (dfChalQC fig8CapNat fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed sessBaseIface
  sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen dfSessQueryCode_queryL
  dfSessQueryCode_queryW fig8SmDFCodecCode_small fig8SmDFDesLen_le fig8SmSerLen_le sLayPtDesLen_eq
  sLayPtPlainLen sp_fig8SmDFQDesCode sp_phaseDesCode)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (fig8SrcNodes)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap fsAnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (
  v1SessionRedsHaltedClamped_B_cka_capOps v1SessionRedsHaltedClamped_B_cka_u_capOps
  v1SessionRedsHaltedClamped_B_fs_capOps v1SessionRedsHaltedClamped_B_fs_u_capOps
  v1SessionRedsHaltedClamped_B_prng_capOps v1SessionRedsHaltedClamped_B_prng_u_capOps
  v1SessionRedsHaltedClamped_challSimDF_capOps)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (dfSessQueryCode_opCap_queryR
  outerDFDelta outerDFTD outerDFTS outerDFXF outerDFXI outerDFXS outerDF_hWidth outerDst outerFB
  outerHB outerPhaseCostCap)
open Computational.Proofs.WordRAM.Session.PrependConstIds (prependDescBitsCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap ckaSessQueryCode_opCap
  dfSessQueryCode_opCap fsSessQueryCode_opCap prngSessQueryCode_opCap sessOpAnsCap)

/-! ## §1. Transducer Code-Size, `descBits`, & Query-Site Caps -/

/-- Complete structural `SessAdv1Spec` code-size, description-bit, register, and
query-site caps for a compiled dynamic `Fig8` `OracleRAMTransducer`. -/
structure OuterDFTransducerCodeCaps (T : OracleRAMTransducer) : Prop where
  r_eq : T.r = 16
  r_bounds : 6 ≤ T.r ∧ T.r ≤ 256
  progLen_le : T.initP.length + T.handleP.length + T.finishP.length ≤ 2 ^ 42
  descBits_le : T.descBits ≤ 2 ^ 55
  descBits_lt_dComp : T.descBits < 2 ^ 58
  descBits_prepend_lt : 6 * T.descBits + prependDescBitsCap < 2 ^ 64
  querySites_lt :
    (advQuerySitesAux 0 T.initP).length < 2 ^ 64 ∧
    (advQuerySitesAux 0 T.handleP).length < 2 ^ 64 ∧
    (advQuerySitesAux 0 T.finishP).length < 2 ^ 64

/-- Build `OuterDFTransducerCodeCaps` from the four primitive caps. -/
theorem OuterDFTransducerCodeCaps.mk' {T : OracleRAMTransducer} (hr : T.r = 16)
    (hp : T.initP.length + T.handleP.length + T.finishP.length ≤ 2 ^ 42)
    (hd : T.descBits ≤ 2 ^ 55)
    (hq : (advQuerySitesAux 0 T.initP).length < 2 ^ 64 ∧
      (advQuerySitesAux 0 T.handleP).length < 2 ^ 64 ∧
      (advQuerySitesAux 0 T.finishP).length < 2 ^ 64) : OuterDFTransducerCodeCaps T := by
  have hpc : prependDescBitsCap = 65536 := rfl
  exact ⟨hr, ⟨by omega, by omega⟩, hp, hd, by omega, by rw [hpc]; omega, hq⟩

/-- `advQuerySitesAux` never exceeds the instruction count of `xs`. -/
theorem advQuerySitesAux_length_le {r : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r)), (advQuerySitesAux pc xs).length ≤ xs.length :=
  BankedCodeCapsBase.advQuerySitesAux_length_le

/-! ### §1.1 `CodecSmall`, `desLen ≤ 3600`, & `dfQC_caps` -/

private theorem dynFig8SmDFCodecCode_small {ℓ w tD tS N : ℕ} {Pt : Type} [BitCodec Pt]
    [Zero Pt] (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N)
    (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS) N := by
  refine ⟨fun t o ho => ?_, (fig8SmDFCodecCode_small (tD := tD) (tS := tS) hw0 hwN h512 hPtN hℓN).2⟩
  dsimp only [dynFig8SmDFCodecCode] at ho ⊢; split
  · exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial o ho
  · exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial o ho
  · exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ o ho
  · split at ho <;> first | contradiction | exact sp_fig8SmDFQDesCode hw0 hwN h512 hPtN hℓN o ho

private theorem dynFig8SmDFCodecCode_desLen_le {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt]
    [Zero Pt] (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS).desLen t ≤ 3600 := by
  dsimp only [dynFig8SmDFCodecCode]; split
  · exact (congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 .unit trivial)).le.trans
      (by dsimp only [sLayPtPlainLen]; omega)
  · exact (congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 .bool trivial)).le.trans
      (by dsimp only [sLayPtPlainLen]; omega)
  · exact (congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 (dynInTy .unit)
      ⟨⟨trivial, trivial⟩, trivial⟩)).le.trans
      (by dsimp only [dynInTy, IdsT, IdKey, sLayPtPlainLen, aSortDesLen]; omega)
  · exact fig8SmDFDesLen_le (ℓ := ℓ) (Pt := Pt) hw0 (.sum .unit .unit)

private theorem outerDF_hWidth_consequences {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    outerFB ℓ n ≤ 2 ^ 192 ∧ outerHB ℓ n ≤ 2 ^ 192 ∧ (∀ g₀, fig8DFAnsCap ℓ q n g₀ ≤ 2 ^ 192) := by
  have htot : Hmax (outerHB ℓ n) (outerDFDelta ℓ n q) q + outerDFTS ℓ n q ≤ 2 ^ 192 :=
    (Nat.lt_of_lt_of_le (outerDF_hWidth (qep := qep) hWin hℓ hW) (Nat.pow_le_pow_right (by decide) hWin.2)).le
  have hD : outerDFDelta ℓ n q ≤ (q + 2) * outerDFDelta ℓ n q := Nat.le_mul_of_pos_left _ (by omega)
  have hHD : outerHB ℓ n + outerDFDelta ℓ n q ≤ 2 ^ 192 := by unfold Hmax at htot; omega
  have hDl : 4096 * ℓ + 35 * (2 ^ 40 * (q + 2)) ≤ outerDFDelta ℓ n q := by
    dsimp only [outerDFDelta, outerDFTD, outerPhaseCostCap]; omega
  have hHB : outerHB ℓ n ≤ 2 ^ 192 := le_trans (Nat.le_add_right _ _) hHD
  refine ⟨le_trans (by dsimp only [outerHB]; omega) hHB, hHB, fun g₀ => ?_⟩
  have hBound : sessQueryMaxF8 ℓ n + (4096 * ℓ + 35 * (2 ^ 40 * (q + 2))) ≤ 2 ^ 192 :=
    (Nat.add_le_add (by dsimp only [outerHB, outerFB]; omega) hDl).trans hHD
  refine le_trans ?_ hBound; clear hWin hW htot hD hHD hDl hHB hBound
  cases g₀ <;> dsimp only [fig8DFAnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega

section QCCaps
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512) (C : Crypto) (K : MlKem)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
  (decT : PublicKey → Option Pt) (lam : Pt)

include hℓ hPt in
private theorem dfQC_caps [Inhabited Pt] {n qep q : ℕ} (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin)
        (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat) := by
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := qc_width_bounds hWin hℓ hPt
  have hf8Cap : fig8CapNat ≤ 2 ^ 192 := by dsimp only [fig8CapNat]; norm_num
  obtain ⟨_, _, hdfAns⟩ := outerDF_hWidth_consequences (qep := qep) hWin hℓ hW
  exact mkOpCapQCCaps hWin hℓ C K Dh encPt encT decT lam (fig8SmDFWireBij ℓ Pt)
    (fig8DFAnsCap ℓ q n) hdfAns
    (Computational.Proofs.WordRAM.Session.SessOpAnsCap.dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 (fig8DFAnsCap ℓ q n) fig8CapNat)
    (fun cap => dfChalQC (ℓ := ℓ) (Pt := Pt) w hw0 cap fig8CapNat) (fun g₀ => by cases g₀ <;> exact ⟨rfl, rfl, rfl⟩)
    (fun _ hc => dfSessQueryCode_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hwN h512 hPtN hℓN hc hf8Cap)
    (fun c => dfSessQueryCode_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (cap := c) (capNat := fig8CapNat) hw0 le_rfl)
    (dfSessQueryCode_opCap_queryR hw0 le_rfl _ _)

end QCCaps

/-! ### §1.2 Master Generic `compileDynOuterDFRed_codeCaps` -/

/-- **Generic `OuterDFTransducerCodeCaps` theorem for `compileDynOuterDFRed`**
(`cP = 5700`, `dynFig8SmDFCodecCode`, frozen `outerFB`/`outerHB`/`outerDst`). -/
theorem compileDynOuterDFRed_codeCaps {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hOps : RedOps (fun o => fig8CodeCapOpB o = true) R₀)
    (hSums : let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
      compNodes R_re.init + compNodes R_re.handle + compNodes R_re.finish ≤ 32 * (fig8SrcNodes + 9) ∧
      compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤ 12 * fig8SrcNodes) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc →
    OuterDFTransducerCodeCaps (compileDynOuterDFRed C K Dh encPt encT decT lam I w
      (pos_of_ramWordWindow hWin) n_red q qc R₀) := by
  intro hQC
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hwN, hN512, hPtN, hℓN⟩ := qc_width_bounds hWin hℓ hPt
  obtain ⟨hFB, hHB, _⟩ := outerDF_hWidth_consequences hWin hℓ hW
  obtain ⟨hR, hLen, hDesc, hqI, hqS, hqF⟩ := compileDynFig8Base_staticCaps hWin hℓ hPt
    C K Dh encPt encT decT lam I qc
    (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n_red) (outerDFTS ℓ n_red q))
    (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n_red q) outerDFXF
    (dynFig8SmDFCodecCode_small hw0 hwN hN512 hPtN hℓN)
    (fun t => dynFig8SmDFCodecCode_desLen_le hw0 t)
    (fun t => fig8SmSerLen_le (ℓ := ℓ) (Pt := Pt) (w := w) t)
    hFB hHB rfl R₀ hOps hSums hQC
  exact OuterDFTransducerCodeCaps.mk' hR hLen hDesc ⟨hqI, hqS, hqF⟩

/-! ## §2. Concrete `OuterDFTransducerCodeCaps` & `DynOuterDFCodeCapsPkg` -/

/-- Admissible `(tL, t)` index pairs of `B_cka` / `B_prng` / `B_fs`. -/
@[expose] def DFBankIdx (qep : ℕ) (tL : Option ℕ) (t : ℕ) : Prop :=
  (t ∈ Finset.Ico 2 ((qep + 1) + 2) ∧ tL = some (t - 2)) ∨
    (t ∈ Finset.Ico 3 ((qep + 1) + 2) ∧ tL = some (t - 3))

section ConcreteDynOuterDF
variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
  [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPt : ptBitsOf Pt ≤ 512)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

include hℓ hW hPt

local notation "v1Def" =>
  v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
local notation "v1DefB" =>
  v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
local notation "ckaQCOp" =>
  ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "prngQCOp" =>
  prngSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "fsQCOp" =>
  fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin)
    (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red) fsCapNat
local notation "dfQCOp" =>
  dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin)
    (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n_red) fig8CapNat

/-- **`challSimDF` `OuterDFTransducerCodeCaps`** (`dynOuterDFCompiled.challSimDF`). -/
theorem dynChallSimDF_codeCaps :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps (compileDynOuterDFRed C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      w hw0 n_red q dfQCOp (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)) :=
  compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (redOps_dynFig8SingleRed (v1SessionRedsHaltedClamped_challSimDF_capOps C K defaultIdKey
      defaultIdKey Dh encPt encT decT lam qep q))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW (v1DefB).2.2.2.2.2.2.2.1)
    (dfQC_caps hWin hℓ hPt C K Dh encPt encT decT lam hW)

/-- **`B_cka tL t` `OuterDFTransducerCodeCaps`** (`DFBankIdx qep tL t`). -/
theorem dynBCka_codeCaps (tL : Option ℕ) (t : ℕ) (hidx : DFBankIdx qep tL t) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps (compileDynOuterDFRed C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      w hw0 n_red q ckaQCOp (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t)) :=
  compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (redOps_dynFig8SingleRed (v1SessionRedsHaltedClamped_B_cka_capOps C K defaultIdKey
      defaultIdKey Dh encPt encT decT lam qep q tL t))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW (by
      rcases hidx with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
      · exact ((v1DefB).2.2.2.2.2.2.2.2.1 t ht).1
      · exact ((v1DefB).2.2.2.2.2.2.2.2.2.1 t ht).1))
    (ckaOpCapQC_caps hWin hℓ hPt C K Dh encPt encT decT lam)

/-- **`B_prng tL t` `OuterDFTransducerCodeCaps`** (`DFBankIdx qep tL t`). -/
theorem dynBPrng_codeCaps (tL : Option ℕ) (t : ℕ) (hidx : DFBankIdx qep tL t) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps (compileDynOuterDFRed C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      w hw0 n_red q prngQCOp (dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t)) :=
  compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (redOps_dynFig8SingleRed (v1SessionRedsHaltedClamped_B_prng_capOps C K defaultIdKey
      defaultIdKey Dh encPt encT decT lam qep q tL t))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW (by
      rcases hidx with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
      · exact ((v1DefB).2.2.2.2.2.2.2.2.1 t ht).2.1
      · exact ((v1DefB).2.2.2.2.2.2.2.2.2.1 t ht).2.1))
    (prngQC_caps hWin hℓ hPt C K Dh encPt encT decT lam)

private theorem dynFsExt_codeCaps
    {R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool}
    {R_stat : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool}
    (hInst : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext =
      R_stat)
    (hCap : RedOps (fun o => fig8CodeCapOpB o = true) R_stat)
    (hB : GRedBounded R_stat (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q (qep + 1))) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps (compileDynOuterDFRed C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 n_red q fsQCOp
      (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)) :=
  compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (redOps_fig8Cap_elimDynRed_of_inst (hInst ▸ hCap))
    (elimDynRed_lifted_sums le_rfl hWin hW defaultIdKey defaultIdKey (hInst ▸ hB))
    (fsQC_caps hWin hℓ hPt C K Dh encPt encT decT lam hW)

/-- **`B_fs stage la j tL t` `OuterDFTransducerCodeCaps`** (`DFBankIdx`, `j < q`). -/
theorem dynBFs_codeCaps (stage la : Bool) (j : ℕ) (hj : j < q) (tL : Option ℕ) (t : ℕ)
    (hidx : DFBankIdx qep tL t) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps (compileDynOuterDFRed C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      w hw0 n_red q fsQCOp (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)) :=
  dynFsExt_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam
    (dynBFsExt_inst ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL t)
    (v1SessionRedsHaltedClamped_B_fs_capOps C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q stage la j tL t)
    (by rcases hidx with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
        · exact ((v1DefB).2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la
        · exact ((v1DefB).2.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la)

/-- **`B_cka_u tL par` `OuterDFTransducerCodeCaps`**. -/
theorem dynBCkaU_codeCaps (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1))
    (par : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps (compileDynOuterDFRed C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      w hw0 n_red q ckaQCOp (dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par)) :=
  compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (redOps_dynFig8SingleRed (v1SessionRedsHaltedClamped_B_cka_u_capOps C K defaultIdKey
      defaultIdKey Dh encPt encT decT lam qep q tL par))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW ((v1DefB).2.2.2.2.2.2.2.2.2.2.1 tL htL par).1)
    (ckaOpCapQC_caps hWin hℓ hPt C K Dh encPt encT decT lam)

/-- **`B_prng_u tL par t` `OuterDFTransducerCodeCaps`**. -/
theorem dynBPrngU_codeCaps (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1))
    (par : Bool) (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2)) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps (compileDynOuterDFRed C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      w hw0 n_red q prngQCOp (dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t)) :=
  compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (redOps_dynFig8SingleRed (v1SessionRedsHaltedClamped_B_prng_u_capOps C K defaultIdKey
      defaultIdKey Dh encPt encT decT lam qep q tL par t))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW (((v1DefB).2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).1)
    (prngQC_caps hWin hℓ hPt C K Dh encPt encT decT lam)

/-- **`B_fs_u stage la j tL par t` `OuterDFTransducerCodeCaps`**. -/
theorem dynBFsU_codeCaps (stage la : Bool) (j : ℕ) (hj : j < q) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1)) (par : Bool) (t : ℕ)
    (ht : t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2)) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps (compileDynOuterDFRed C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      w hw0 n_red q fsQCOp (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t)) :=
  dynFsExt_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam
    (dynBFsUExt_inst ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL par t)
    (v1SessionRedsHaltedClamped_B_fs_u_capOps C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q stage la j tL par t)
    ((((v1DefB).2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).2 j hj stage la)

end ConcreteDynOuterDF

/-- **Code caps for all 7 compiled dynamic OuterDF fields of `dynOuterDFCompiled`**. -/
structure DynOuterDFCodeCapsPkg (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ) : Prop where
  challSimDF : OuterDFTransducerCodeCaps
    (dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).challSimDF
  B_cka : ∀ tL t, DFBankIdx qep tL t → OuterDFTransducerCodeCaps
    ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).B_cka tL t)
  B_prng : ∀ tL t, DFBankIdx qep tL t → OuterDFTransducerCodeCaps
    ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).B_prng tL t)
  B_fs : ∀ stage la j tL t, j < q → DFBankIdx qep tL t → OuterDFTransducerCodeCaps
    ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).B_fs stage la j tL t)
  B_cka_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par, OuterDFTransducerCodeCaps
    ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).B_cka_u tL par)
  B_prng_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), OuterDFTransducerCodeCaps
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).B_prng_u tL par t)
  B_fs_u : ∀ stage la j, j < q → ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), OuterDFTransducerCodeCaps
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).B_fs_u stage la j tL par t)

/-- **`DynOuterDFCodeCapsPkg` from the session width premises**. -/
theorem dynOuterDFCodeCapsPkg {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    DynOuterDFCodeCapsPkg ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n qep q where
  challSimDF := dynChallSimDF_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam
  B_cka tL t h := dynBCka_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam tL t h
  B_prng tL t h := dynBPrng_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam tL t h
  B_fs stage la j tL t hj h := dynBFs_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam stage la j hj tL t h
  B_cka_u tL htL par := dynBCkaU_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam tL htL par
  B_prng_u tL htL par t ht := dynBPrngU_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam tL htL par t ht
  B_fs_u stage la j hj tL htL par t ht := dynBFsU_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam stage la j hj tL htL par t ht

end Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps
