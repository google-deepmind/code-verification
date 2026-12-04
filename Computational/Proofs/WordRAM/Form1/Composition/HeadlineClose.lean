/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompiledHaltedAssembly -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.ModelAdvKLink -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.MapsCongr

/-!
# Top-Level Abstract Word-RAM Composition Closer (`HeadlineClose`, SC5 / D1 / L3)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Connects the compiled `redsHalted` native transducer interfaces (`HaltedCompPureKit` +
`InlineSpqrStateSplit` + `CompiledHaltedAssembly`), `ModelAdvKLink`, `ModelSessLeafLink` +
`TrackHaltedHonestAns.gameRTrackHaltedHonestAns_holds`,
`UnboundedAssembly.Form1KeyIndForAbstract`, and `KeyIndMPrimTransducerLinksSlack`
into `AbstractBridge.modelSecureAbstract_of_form1_directLinksBound` to close Lemma 3
(`ModelSecureAbstract S ℓ`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HeadlineClose

open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec OracleRAMTransducer RAMCfg RAMMacros RAMProgram
  RAMSnapshot RAMWidthOK RAMWordWindow)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded keyIndAdviceBudget)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (ModelPrimBundle ModelSecureAbstract SessionGroupAndKemOK
  modelAdviceBudget sessionAdviceBudget sessionIOBound)
open CryptoVerification.E2E.RAM (SessionRAMFamily modelRAMTime modelRAMTimeByKind modelWireMin
  sessionWireMin)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (spqrStateSplitOp
  spqrStateSplitOp_OK spqrStateSplitOp_genW_193 spqrStateSplitOp_len_le spqrStateSplitOp_req_le)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AdvKMPrimLinkBSlack
  KeyIndMPrimTransducerLinksSlack NestedModelSecureAbstract SessLeafMPrimBoundB
  modelSecureAbstract_of_form1_directLinksBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (ramPhaseHaltsStepAt_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (HaltedKindRedCodeResidualWide
  HaltedPrefixRedCodeResidualWide compTwoOpsInst compiledHaltedKindForNative_of_wideRedCode
  compiledHaltedPrefixForNative_of_wideRedCode)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (SpqrSplitInlineOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (compKindQueryCodecSpecInst
  prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (PrefixSessMPrimLinker
  SessionPrefixChainInLeafClasses sessLeafMPrimBoundB_of_components)
open Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
  (gameRTrackHaltedHonestAns_holds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Form1KeyIndForAbstract
  UnboundedSide)
open Computational.Proofs.WordRAM.Session.LinkSlices (SessionRAMLinkWAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (Classes WFits)

/-! ## §1. Structural Bridge `HaltedCompNativeChain` → `ModelAdvKLink` & `COMP-SPQR-1` Closure -/

section KindChainBridge

/-- Unconditional `.spqrStateSplit` inline operator bundle from `InlineSpqrStateSplit`
(discharges `COMP-SPQR-1` across all `w ∈ [64, 192]`). -/
@[expose] def spqrSplitInlineOpInst (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (hWin : RAMWordWindow w) :
    SpqrSplitInlineOp ℓ Pt w where
  opSpqrSplit := spqrStateSplitOp ℓ Pt w
  okSpqrSplit := spqrStateSplitOp_OK ℓ Pt w 35 hWin.1
  reqSpqrSplit := spqrStateSplitOp_req_le ℓ Pt w
  lenSpqrSplit := spqrStateSplitOp_len_le ℓ Pt w
  wSpqrSplit := spqrStateSplitOp_genW_193 ℓ Pt hWin.1 hWin.2

theorem ramMPrimCountAt_to_modelAdvKLink {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w : ℕ} {p : RAMProgram r} {maxTime : ℕ} {ansBudget : spec.Domain → ℕ} :
    ∀ {fuel c_rem : ℕ} {c : RAMCfg r},
      HaltedCompNativeChain.ramMPrimCountAt spec w p maxTime ansBudget fuel c_rem c →
      ModelAdvKLink.ramMPrimCountAt spec w p maxTime ansBudget fuel c_rem c
  | 0, _, _, _ => trivial
  | fuel + 1, c_rem, c, h => by
      intro st hst
      have hst' := h st hst
      cases st with
      | fault => trivial
      | halt _ _ => trivial
      | next c' =>
          cases hp : p[c.pc]? with
          | none =>
              rw [hp] at hst'
              exact ramMPrimCountAt_to_modelAdvKLink hst'
          | some instr =>
              rw [hp] at hst'
              cases instr with
              | query ptr len outR outLen =>
                  dsimp only at hst' ⊢
                  split_ifs at hst' ⊢ with hHead
                  · exact ⟨hst'.1, ramMPrimCountAt_to_modelAdvKLink hst'.2⟩
                  · exact ramMPrimCountAt_to_modelAdvKLink hst'
              | _ => exact ramMPrimCountAt_to_modelAdvKLink hst'

theorem ramPhaseMPrimCountAt_to_modelAdvKLink {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w : ℕ} {p : RAMProgram r} {T c_mp : ℕ} {ansBudget : spec.Domain → ℕ}
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : HaltedCompNativeChain.RAMPhaseMPrimCountAt spec w p T c_mp ansBudget snap bs) :
    ModelAdvKLink.RAMPhaseMPrimCountAt spec w p T c_mp ansBudget snap bs :=
  fun c₀ hLoad => ramMPrimCountAt_to_modelAdvKLink (h c₀ hLoad)

theorem kindLoopWithin_to_modelAdvKLink {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO S_R : ℕ} {R : OracleRAMTransducer} :
    ∀ {fuel c0 c1 T_rem c_rem W_rem : ℕ} {snap : RAMSnapshot R.r},
      HaltedCompNativeChain.KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R fuel c0 c1 T_rem c_rem W_rem
        snap →
      ModelAdvKLink.KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R fuel c0 c1 T_rem c_rem W_rem snap
  | 0, _, _, _, _, _, _, h => by
      intro b_out
      obtain ⟨tF, cF, wF, ht1, ht2, hc, hw, hHalt, hCan, hCnt, hWds⟩ := h b_out
      exact ⟨tF, cF, wF, ht1, ht2, hc, hw, hHalt, hCan,
        ramPhaseMPrimCountAt_to_modelAdvKLink hCnt, hWds⟩
  | fuel + 1, c0, c1, T_rem, c_rem, W_rem, snap, ⟨hFin, hStep⟩ => by
      refine ⟨fun b_out => ?_, fun gq hFit hKind => ?_⟩
      · obtain ⟨tF, cF, wF, ht1, ht2, hc, hw, hHalt, hCan, hCnt, hWds⟩ := hFin b_out
        exact ⟨tF, cF, wF, ht1, ht2, hc, hw, hHalt, hCan,
          ramPhaseMPrimCountAt_to_modelAdvKLink hCnt, hWds⟩
      · obtain ⟨tH, cH, wH, ht1, ht2, hc, hw, hHalt, hCan, hCnt, hWds⟩ := hStep gq hFit hKind
        refine ⟨tH, cH, wH, ht1, ht2, hc, hw, ?_, hCan,
          ramPhaseMPrimCountAt_to_modelAdvKLink hCnt, hWds⟩
        exact ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ hs => hs)
          (fun outBits snap' hPost hne => by
            obtain ⟨h1, h2, h3, h4⟩ := hPost hne
            exact ⟨h1, h2, h3, kindLoopWithin_to_modelAdvKLink h4⟩)
          hHalt

theorem kindChainWithin_to_modelAdvKLink {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO qFuel cnt0 cnt1 S_R T_R c_R W_R : ℕ} {R : OracleRAMTransducer}
    (h : HaltedCompNativeChain.KindChainWithin (Pt := Pt) S ℓ w nIO qFuel cnt0 cnt1 S_R T_R c_R W_R
      R) :
    ModelAdvKLink.KindChainWithin (Pt := Pt) S ℓ w nIO qFuel cnt0 cnt1 S_R T_R c_R W_R R := by
  obtain ⟨tI, cI, wI, ht1, ht2, hc, hw, hHalt, hCan, hCnt, hWds⟩ := h
  refine ⟨tI, cI, wI, ht1, ht2, hc, hw, ?_, hCan,
    ramPhaseMPrimCountAt_to_modelAdvKLink hCnt, hWds⟩
  exact ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ hs => hs)
    (fun _ _ hPost => kindLoopWithin_to_modelAdvKLink hPost) hHalt

theorem kindObsLoop_to_modelAdvKLink {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimBundle ℓ Pt} {w nIO : ℕ} {R : OracleRAMTransducer} :
    ∀ {fuel c0 c1 : ℕ} {snap : RAMSnapshot R.r},
      HaltedCompNativeChain.KindObsLoop S ℓ MP w nIO R fuel c0 c1 snap →
      ModelAdvKLink.KindObsLoop S ℓ MP w nIO R fuel c0 c1 snap
  | 0, _, _, _, _ => trivial
  | fuel + 1, _, _, _, h => fun gq hFit hKind p hp => by
      obtain ⟨hne, hAns, hLen, hWF, hNext⟩ := h gq hFit hKind p hp
      exact ⟨hne, hAns, hLen, hWF, kindObsLoop_to_modelAdvKLink hNext⟩

theorem kindObsChain_to_modelAdvKLink {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimBundle ℓ Pt} {w nIO qFuel cnt0 cnt1 : ℕ}
    {R : OracleRAMTransducer}
    (h : HaltedCompNativeChain.KindObsChain S ℓ MP w nIO qFuel cnt0 cnt1 R) :
    ModelAdvKLink.KindObsChain S ℓ MP w nIO qFuel cnt0 cnt1 R :=
  fun p hp => kindObsLoop_to_modelAdvKLink (h p hp)

/-- Transport `CompiledHaltedAssembly.CompiledHaltedKindForNative` directly to
`ModelAdvKLink.CompiledHaltedKindForNative`. -/
theorem compiledHaltedKindForNative_to_modelAdvKLink {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (h : CompiledHaltedAssembly.CompiledHaltedKindForNative (Pt := Pt) S ℓ) :
    ModelAdvKLink.CompiledHaltedKindForNative (Pt := Pt) S ℓ := by
  intro hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess b qStart qs hqs
    w n hWin hnMin nIO hW qDR qInst qTot cnt c_min MP b_ki Re
  obtain ⟨R_kind, S_R, T_R_exec, c_R_exec, W_R_exec, hrLe, hDesc50, hSR, hcExec, hBudExec,
      hChain, hObs, hB⟩ :=
    h hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess b qStart qs hqs
      w n hWin hnMin hW
  exact ⟨R_kind, S_R, T_R_exec, c_R_exec, W_R_exec, hrLe, hDesc50, hSR, hcExec, hBudExec,
    kindChainWithin_to_modelAdvKLink hChain, kindObsChain_to_modelAdvKLink hObs, hB⟩

/-- Assemble `ModelAdvKLink.CompiledHaltedKindForNative S ℓ` directly from the satisfiable
`HaltedCompPureKit.HaltedKindRedCodeResidualWide`, with `COMP-SPQR-1` (`compTwoOpsInst`),
`InlineEncodeSessionRecord`, and `CompQuerySer` discharged unconditionally. -/
theorem compiledHaltedKindForNative_of_holes_modelAdvKLink {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hKindHoles :
      ∀ (hLaw : LawfulBitCodec Pt)
        (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k),
        SetupFits32 S →
      ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
        (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
        CryptoWellFormedPrimitivesδ P →
        SpqrOutBounded P →
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
        (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w),
        modelWireMin ≤ n →
        RAMWidthOK w
          (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
            modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
          (sessionIOBound ℓ qep n) →
        HaltedKindRedCodeResidualWide S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin
          b qStart qs (compTwoOpsInst ℓ Pt w hWin)
          (compKindQueryCodecSpecInst S ℓ qep w n ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ hWin
            hLaw hPtW)) :
    ModelAdvKLink.CompiledHaltedKindForNative (Pt := Pt) S ℓ :=
  compiledHaltedKindForNative_to_modelAdvKLink S ℓ
    (compiledHaltedKindForNative_of_wideRedCode S ℓ hKindHoles)

end KindChainBridge

/-! ## §2. `SessLeafMPrimBoundB` & Top-Level `ModelSecureAbstract` Assembly -/

section TopLevelClose

/-- **`SessLeafMPrimBoundB` directly from `CompiledHaltedPrefixForNative`, `PrefixSessMPrimLinker`,
and Session RAM Leaf Family:** discharges `GameRTrackHaltedHonestAns` unconditionally via
`TrackHaltedHonestAns.gameRTrackHaltedHonestAns_holds`. -/
theorem sessLeafMPrimBoundB_of_compiled {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hPrefComp : ModelSessLeafLink.CompiledHaltedPrefixForNative (Pt := Pt)
      (2 ^ 58) S ℓ)
    (hLink3 : PrefixSessMPrimLinker (Pt := Pt) (2 ^ 58) S ℓ)
    (hSessFam :
      ℓ < 10 ^ 6 →
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∃ (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
        (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt)
        (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ),
        (∀ (w n : ℕ) (hWin : RAMWordWindow w),
          sessionWireMin ≤ n → SessionRAMLinkWAbs ℓ w n (WF w n) (D w n hWin) (Kc w n)) ∧
        SessionPrefixChainInLeafClasses (2 ^ 60) ℓ D) :
    SessLeafMPrimBoundB (Pt := Pt) (2 ^ 58) (2 ^ 60) S ℓ :=
  sessLeafMPrimBoundB_of_components (2 ^ 58) (2 ^ 60) S ℓ
    hPrefComp
    hLink3
    (gameRTrackHaltedHonestAns_holds ℓ)
    hSessFam

/-- **`SessLeafMPrimBoundB` from the satisfiable `HaltedCompPureKit.HaltedPrefixRedCodeResidualWide`,
`PrefixSessMPrimLinker`, and Session RAM Leaf Family:** discharges `COMP-SPQR-1`
(`compTwoOpsInst`), `InlineEncodeSessionRecord`, `CompQuerySer`, and
`GameRTrackHaltedHonestAns` unconditionally. -/
theorem sessLeafMPrimBoundB_of_holes {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hPrefHoles :
      ∀ (hLaw : LawfulBitCodec Pt)
        (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k),
        SetupFits32 S →
      ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
        (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
        (hP : CryptoWellFormedPrimitivesδ P)
        (hSpqr : SpqrOutBounded P),
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
        (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w),
        modelWireMin ≤ n →
        RAMWidthOK w
          (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
            modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
          (sessionIOBound ℓ qep n) →
      ∀ k < qStart,
        HaltedPrefixRedCodeResidualWide S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin
          b qStart qs k (compTwoOpsInst ℓ Pt w hWin)
          (prefixLiftQueryCodecSpecInst ℓ qep w n ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ hWin
            hLaw hPtW hP hSpqr))
    (hLink3 : PrefixSessMPrimLinker (Pt := Pt) (2 ^ 58) S ℓ)
    (hSessFam :
      ℓ < 10 ^ 6 →
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∃ (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
        (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt)
        (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ),
        (∀ (w n : ℕ) (hWin : RAMWordWindow w),
          sessionWireMin ≤ n → SessionRAMLinkWAbs ℓ w n (WF w n) (D w n hWin) (Kc w n)) ∧
        SessionPrefixChainInLeafClasses (2 ^ 60) ℓ D) :
    SessLeafMPrimBoundB (Pt := Pt) (2 ^ 58) (2 ^ 60) S ℓ :=
  sessLeafMPrimBoundB_of_compiled S ℓ
    (compiledHaltedPrefixForNative_of_wideRedCode S ℓ hPrefHoles)
    hLink3
    hSessFam

/-- Legacy nested Lemma 3 closer from compiled native transducer bundles at `(2 ^ 58, 2 ^ 35, 2 ^ 60)`
(`modelSecureAbstract_of_compiled`). -/
theorem modelSecureAbstract_of_compiled {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hKindComp : ModelAdvKLink.CompiledHaltedKindForNative (Pt := Pt) S ℓ)
    (hAdvKLink :
      ModelAdvKLink.CompiledHaltedKindForNative (Pt := Pt) S ℓ →
      AdvKMPrimLinkBSlack (Pt := Pt) (2 ^ 58) S ℓ)
    (hPrefComp : ModelSessLeafLink.CompiledHaltedPrefixForNative (Pt := Pt)
      (2 ^ 58) S ℓ)
    (hLink3 : PrefixSessMPrimLinker (Pt := Pt) (2 ^ 58) S ℓ)
    (hSessFam :
      ℓ < 10 ^ 6 →
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∃ (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
        (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt)
        (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ),
        (∀ (w n : ℕ) (hWin : RAMWordWindow w),
          sessionWireMin ≤ n → SessionRAMLinkWAbs ℓ w n (WF w n) (D w n hWin) (Kc w n)) ∧
        SessionPrefixChainInLeafClasses (2 ^ 60) ℓ D)
    (hForm1 : Form1KeyIndForAbstract (2 ^ 35) S)
    (hKiTrans : KeyIndMPrimTransducerLinksSlack (Pt := Pt) (2 ^ 35) S ℓ) :
    NestedModelSecureAbstract (Pt := Pt) S ℓ :=
  modelSecureAbstract_of_form1_directLinksBound S ℓ
    (hAdvKLink hKindComp)
    (sessLeafMPrimBoundB_of_compiled S ℓ hPrefComp hLink3 hSessFam)
    hForm1
    hKiTrans

/-- Legacy nested Lemma 3 closer (`modelSecureAbstract_of_holes`) at `(2 ^ 58, 2 ^ 35, 2 ^ 60)`. -/
theorem modelSecureAbstract_of_holes {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hKindHoles :
      ∀ (hLaw : LawfulBitCodec Pt)
        (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k),
        SetupFits32 S →
      ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
        (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
        CryptoWellFormedPrimitivesδ P →
        SpqrOutBounded P →
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
        (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w),
        modelWireMin ≤ n →
        RAMWidthOK w
          (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
            modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
          (sessionIOBound ℓ qep n) →
        HaltedKindRedCodeResidualWide S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin
          b qStart qs (compTwoOpsInst ℓ Pt w hWin)
          (compKindQueryCodecSpecInst S ℓ qep w n ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ hWin
            hLaw hPtW))
    (hAdvKLink :
      ModelAdvKLink.CompiledHaltedKindForNative (Pt := Pt) S ℓ →
      AdvKMPrimLinkBSlack (Pt := Pt) (2 ^ 58) S ℓ)
    (hPrefHoles :
      ∀ (hLaw : LawfulBitCodec Pt)
        (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k),
        SetupFits32 S →
      ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
        (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
        (hP : CryptoWellFormedPrimitivesδ P)
        (hSpqr : SpqrOutBounded P),
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
        (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w),
        modelWireMin ≤ n →
        RAMWidthOK w
          (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
            modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
          (sessionIOBound ℓ qep n) →
      ∀ k < qStart,
        HaltedPrefixRedCodeResidualWide S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin
          b qStart qs k (compTwoOpsInst ℓ Pt w hWin)
          (prefixLiftQueryCodecSpecInst ℓ qep w n ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ hWin
            hLaw hPtW hP hSpqr))
    (hLink3 : PrefixSessMPrimLinker (Pt := Pt) (2 ^ 58) S ℓ)
    (hSessFam :
      ℓ < 10 ^ 6 →
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∃ (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
        (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt)
        (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ),
        (∀ (w n : ℕ) (hWin : RAMWordWindow w),
          sessionWireMin ≤ n → SessionRAMLinkWAbs ℓ w n (WF w n) (D w n hWin) (Kc w n)) ∧
        SessionPrefixChainInLeafClasses (2 ^ 60) ℓ D)
    (hForm1 : Form1KeyIndForAbstract (2 ^ 35) S)
    (hKiTrans : KeyIndMPrimTransducerLinksSlack (Pt := Pt) (2 ^ 35) S ℓ) :
    NestedModelSecureAbstract (Pt := Pt) S ℓ :=
  modelSecureAbstract_of_compiled S ℓ
    (compiledHaltedKindForNative_of_holes_modelAdvKLink S ℓ hKindHoles)
    hAdvKLink
    (compiledHaltedPrefixForNative_of_wideRedCode S ℓ hPrefHoles)
    hLink3
    hSessFam
    hForm1
    hKiTrans

/-- Check-9 Regime A (`w = 64, n = 2 ^ 20`) non-vacuity and budget satisfiability witness for
`modelSecureAbstract_of_holes`: `UnboundedSide` (hypothesis of `Form1KeyIndForAbstract`),
`RAMWordWindow 64`, `modelWireMin ≤ 2 ^ 20`, `RAMWidthOK 64` on the composition step time, and
the `HaltedKindRedCodeResidualWide` + `HaltedPrefixRedCodeResidualWide` step-cost budgets (`B_orig`
covering `.spqrStateSplit`'s `1600×` slope with `> 3×` slack) all hold simultaneously. -/
theorem headlineClose_wide_regimeA_w64_n20_witness :
    let S0 : Setup :=
      { N_id := 1, N_recv := 1, N_opk := 1, N_no_opk := 1, N_send_opk := 1, N_send_no_opk := 1 }
    let b0 : QueryBudget := { q_ro := 1, q_roRoot := 0, q_total := 1, q_on := 1 }
    let w := 64
    let n := 2 ^ 20
    let nIO := sessionIOBound 32 10 n
    let B_orig_kind := 16000
    let B_orig_pref := 12000
    let cXF := 16
    UnboundedSide S0 b0 w n ∧
    RAMWordWindow w ∧
    modelWireMin ≤ n ∧
    RAMWidthOK w
      (2 * (modelRAMTime S0 32 10 b0 0 (fun _ => 0) nIO +
        modelRAMTimeByKind S0 32 10 b0 0 (fun _ => 0) nIO)) nIO ∧
    35 * 122 + B_orig_kind + cXF ≤ 65536 ∧
    35 * 244 + 2 * B_orig_pref + cXF ≤ 65536 ∧
    4 * 1600 ≤ B_orig_kind ∧ 4 * 1600 ≤ B_orig_pref := by
  dsimp only
  refine ⟨?_, ⟨by decide, by decide⟩, by unfold modelWireMin; decide,
    by unfold RAMWidthOK; decide, by decide, by decide, by decide, by decide⟩
  unfold UnboundedSide _root_.SignalPqxdh.SetupFits32 RAMWordWindow RAMWidthOK
  decide

/-- Check-9 Regime B (`w = 192, n = 2 ^ 130` for Clause 1 / `Halted{Kind,Prefix}RedCodeResidualWide`,
and `w = 192, n = 2 ^ 20 ≤ ramWireMax` for Clause 2 `UnboundedSide`) non-vacuity and budget
satisfiability witness for `modelSecureAbstract_of_holes`. -/
theorem headlineClose_wide_regimeB_w192_n130_witness :
    let S0 : Setup :=
      { N_id := 1, N_recv := 1, N_opk := 1, N_no_opk := 1, N_send_opk := 1, N_send_no_opk := 1 }
    let b0 : QueryBudget := { q_ro := 1, q_roRoot := 0, q_total := 2 ^ 40, q_on := 1 }
    let w := 192
    let n := 2 ^ 130
    let nIO := sessionIOBound 32 10 n
    let B_orig_kind := 16000
    let B_orig_pref := 12000
    let cXF := 16
    UnboundedSide S0 b0 w (2 ^ 20) ∧
    RAMWordWindow w ∧
    modelWireMin ≤ n ∧
    RAMWidthOK w
      (2 * (modelRAMTime S0 32 10 b0 0 (fun _ => 0) nIO +
        modelRAMTimeByKind S0 32 10 b0 0 (fun _ => 0) nIO)) nIO ∧
    35 * 122 + B_orig_kind + cXF ≤ 65536 ∧
    35 * 244 + 2 * B_orig_pref + cXF ≤ 65536 ∧
    4 * 1600 ≤ B_orig_kind ∧ 4 * 1600 ≤ B_orig_pref := by
  dsimp only
  refine ⟨?_, ⟨by decide, by decide⟩, by unfold modelWireMin; decide,
    by unfold RAMWidthOK; decide, by decide, by decide, by decide, by decide⟩
  unfold UnboundedSide _root_.SignalPqxdh.SetupFits32 RAMWordWindow RAMWidthOK
  decide

end TopLevelClose

end Computational.Proofs.WordRAM.Form1.Composition.HeadlineClose
