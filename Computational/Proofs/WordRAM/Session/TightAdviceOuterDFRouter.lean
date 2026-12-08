/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import compileFsMultiDFAtomicExt appears in exported theorem
public import Computational.Proofs.WordRAM.Session.TightAdviceFig8Core  -- proof-setup: allow-public-import qfCompLen / compSmallCtrlNodes / compLoopCtrlNodes appear in exported theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros  -- proof-setup: allow-public-import ckaQOp / ckaTOpL / ckaOpL / ckaOpW / ckaVarC appear in exported theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceMacro  -- proof-setup: allow-public-import compQWeight / compSQWeight / compVarCount appear in MultiFsSrcBoundsSharp
public import Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros  -- proof-setup: allow-public-import routerQOpWCap / MultiFsSrcBounds / elimDynRed_compileFsMultiDFAtomicExt_tight_le
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceSharp

/-!
# Sharp `qFree`-Aware Multi-FS Router Transfer (`TightAdviceOuterDFRouter`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Refines `TightAdviceRouterMacros` for `B_fs` (`tierM2_L = 2.60M`) and `B_fs_u` (`tierL_L = 3.25M`)
by delegating to the unified sharp `qFree`-aware multi-FS DF transfer core in
`TightAdviceRouterMacros`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM.Construction (fsaeadMultiHeaderAdIface)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (Comp CostedReduction GameCodec Iface Ops Sig fsaeadHeaderIface)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.TightAdviceOuterDFRouter

open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8CkaOpsShallow)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps compOpW)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdOf elimDynRed pureOpLiftFig8)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (compileFsMultiDFAtomicExt)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps ptStbl withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmallHmacOpB)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (liftCompLen sessOpLenTight
  sessOpWTight)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (compQWeight compSQWeight compVarCount)
open Computational.Proofs.WordRAM.Session.TightAdviceSharp (sessBaseTagLenSharp)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Core (compLoopCtrlNodes
  compSmallCtrlNodes qfCompLen)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros (ckaOpL ckaOpW ckaQOp ckaTOpL
  ckaVarC)
open Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros (MultiFsSrcBounds
  elimDynRed_compileFsMultiDFAtomicExt_sharp_core routerQLenCap routerQLenCapSharpVal routerQOpWCap)

/-- Sharp `qFree`-aware per-tag lifted-length cap for `routerQueryMacroExt`
(at `sL = 200`, `chalLen = 1100`). -/
@[expose] def routerQLenCapSharp : FSHdrTag → ℕ
  | .tr => 92000
  | .ch => 94000
  | .cs => 17000
  | .cr => 5000
  | .dl => 125000
  | .ij => 122000

theorem routerQLenCap_le_two_sharp (g : FSHdrTag) :
    routerQLenCap g ≤ 2 * routerQLenCapSharp g := by
  cases g <;> decide

section SharpMultiFsTransfer

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Sharp 8-tuple of source bounds on a multi-session FS-AEAD shallow reduction `R₀`,
using `routerQLenCapSharp` and exact `compSQWeight 1 1` accounting. -/
structure MultiFsSrcBoundsSharp {κ : Type} {G : OracleSpec κ} {CG : GameCodec _ G}
    (B0 L W QL QW V SC SQ LC : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      G CG .unit .unit .bool .bool) : Prop where
  qfLen :
    qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.handle +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.finish ≤ L
  opW :
    compOpW ckaOpW R₀.init + compOpW ckaOpW R₀.handle + compOpW ckaOpW R₀.finish ≤ W
  qLen :
    compQWeight routerQLenCapSharp R₀.init + compQWeight routerQLenCapSharp R₀.handle +
      compQWeight routerQLenCapSharp R₀.finish ≤ QL
  qOpW :
    compQWeight routerQOpWCap R₀.init + compQWeight routerQOpWCap R₀.handle +
      compQWeight routerQOpWCap R₀.finish ≤ QW
  varC :
    (compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init) +
      (compVarCount R₀.handle + compOpW ckaVarC R₀.handle + compQWeight (fun _ : FSHdrTag => 1) R₀.handle) +
      (compVarCount R₀.finish + compOpW ckaVarC R₀.finish + compQWeight (fun _ : FSHdrTag => 1) R₀.finish) ≤ V
  smallCtrl :
    2 * compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle + compSmallCtrlNodes R₀.finish ≤ SC
  sqCount :
    2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.init +
      compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.handle +
      compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.finish ≤ SQ
  loopCtrl :
    compLoopCtrlNodes R₀.init + compLoopCtrlNodes R₀.handle + compLoopCtrlNodes R₀.finish ≤ LC

private theorem compQWeight_le_two {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T} {w₁ w₂ : I.Tag → ℕ}
    (hw : ∀ g, w₁ g ≤ 2 * w₂ g) :
    ∀ {Γ t} (c : Comp O I Γ t), compQWeight w₁ c ≤ 2 * compQWeight w₂ c
  | _, _, .ret _ | _, _, .sample _ _ => Nat.zero_le _
  | _, _, .query g _ => hw g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      have hc := compQWeight_le_two hw c; have hk := compQWeight_le_two hw k
      dsimp only [compQWeight]; omega
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQWeight_le_two hw b

omit [Zero Pt] in
theorem MultiFsSrcBoundsSharp.toCoarse {κ : Type} {G : OracleSpec κ} {CG : GameCodec _ G}
    {B0 L W QL QW V SC SQ LC : ℕ}
    {R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      G CG .unit .unit .bool .bool}
    (h : MultiFsSrcBoundsSharp B0 L W QL QW V SC SQ LC R₀) :
    MultiFsSrcBounds B0 L W (2 * QL) QW V SC LC R₀ where
  qfLen := h.qfLen
  opW := h.opW
  qLen := by
    have hI := compQWeight_le_two routerQLenCap_le_two_sharp R₀.init
    have hH := compQWeight_le_two routerQLenCap_le_two_sharp R₀.handle
    have hF := compQWeight_le_two routerQLenCap_le_two_sharp R₀.finish
    have := h.qLen; omega
  qOpW := h.qOpW
  varC := h.varC
  smallCtrl := by have := h.smallCtrl; omega
  loopCtrl := h.loopCtrl

/-- Unconditional sharp `qFree`-aware multi-FS DF transfer for `B_fs` (`M2`) and `B_fs_u` (`L`)
(requires no `qep < 2 ^ 60` or `B0 < 2 ^ 60` assumption). -/
theorem elimDynRed_compileFsMultiDFAtomicExt_sharp_le (hℓ : ℓ < 10 ^ 6) (stage la : Bool)
    (j qep qR B0 : ℕ)
    {L W QL QW V SC SQ LC : ℕ}
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (CryptoVerification.E2E.RAM.Fig8DFG Pt ℓ)
      (CryptoGames.PRFPRNG.prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (hB : MultiFsSrcBoundsSharp B0 L W QL QW V SC SQ LC R₀) :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀)
    let RS := fig8ToSessOps K decT R
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish ≤
      L + QL + 9 * V + 105 * SC + 210 * SQ + 1000 * LC + 15000 ∧
    compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish ≤ W + QW ∧
    RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true) R := by
  have hCapEq : routerQLenCapSharp = routerQLenCapSharpVal := funext fun g => by cases g <;> rfl
  exact elimDynRed_compileFsMultiDFAtomicExt_sharp_core hℓ stage la j qep qR B0 R₀
    hB.qfLen hB.opW (by rw [← hCapEq]; exact hB.qLen) hB.qOpW hB.varC hB.smallCtrl hB.sqCount hB.loopCtrl

end SharpMultiFsTransfer

end Computational.Proofs.WordRAM.Session.TightAdviceOuterDFRouter
