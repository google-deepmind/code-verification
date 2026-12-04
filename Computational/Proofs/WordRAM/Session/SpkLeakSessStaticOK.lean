/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkHop2PrfSessStaticOK  -- proof-setup: allow-public-import SessStaticOK, clampQueryCode, sessGameCodecCode, spkCapOpB, and mkSpkSessBaseParamsTight appear in exported theorems
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.OuterDFSimBridge
import Computational.Proofs.WordRAM.Session.SessCoinCapsLib
import Computational.Proofs.WordRAM.Session.SessCoinQueryClamp
import Computational.Proofs.WordRAM.Session.SessPtPrfQueryCaps
import Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCaps
import Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCapsK
import Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst
import Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# `SessStaticOK` for the SPK leak reduction (`Session/SpkLeakSessStaticOK`)

**Not trusted.** Static code caps (`Σ ramProgramBits ≤ 2 ^ 55`, `Σ length ≤ 2 ^ 42`) for

  `compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w (mkSpkSessBaseParamsTight … R) R`,
  `R = dynSpkLeakRedTier1 …` (`#22`, `#27`),

via `SessStaticOKGeneric.compileRedB_sessStaticOK_of` at `N = 2 ^ 192 + 2 ^ 37`, `C = 4225`,
`cP = 1600`, `D = 2`, `Qr = 16`, `Wop = 155922` (`sessSpqrOpWK`), `Nn = 64 · 7759816`,
`Lw = 12 · 7759816` (the same constants as `SpkHop2PrfSessStaticOK`; here the ext code is the
plain split-table `sessSpqrExtCode`, with no `.ptEq` unquery).

* `dynSpkLeakRedTier1_size_le_tight`: `size ≤ 1900000`;
* `spkLeakPt_sessStaticOK_of`: the generic statement for any PtPrf-base reduction `R` with
  `RedOps spkCapOpB R`, `R.size ≤ 7759816`, and input deserializer length `≤ 1500`, given
  `QueryW` / `QueryL` of the `ptSmallTag`-clamped tight PtPrf query code;
* `spkLeak_sessStaticOK`: the closed `dynSpkLeakRedTier1` instance, discharging those premises
  with `SessPtPrfQueryCaps.sessBasePtPrfQueryCodeTight_clamp_queryW` / `_clamp_queryL_4225`.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.SM (boolEq orE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (PtPrfG SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open OracleComp OracleSpec
open ReductionDsl (BV256 Comp CostedReduction Expr Ty atomicSessionOps atomicSig bits
  e2eSessionCodec extractPtPrfBaseIface)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedHaltedTier1
  spkLeakRedRInProgHaltedReal spkLeakRedRInProgHaltedReal_handle_size
  spkLeakRedRInProgHaltedReal_init_size)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep (spkStepHaltedC_size_le)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub (spkHaltedStTy
  spkInitHaltedC_size_le)
open Computational.Proofs.SessionCostedHalt (qepClamp)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (wire_lt_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryL QueryW asmExtCodeC asmExtLC
  asmExtRC asmExtWC concreteCompMapCfmCode concreteCompMapCfmCode_L concreteCompMapCfmCode_R
  concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L atomicSampCodeR_W)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynSpkLeakRedTier1)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (compNodes_reSampC_eq)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (clampQueryCode)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (compileRedB_reSampR liftSessBaseRed
  reSampEC sessBaseIface sessBaseReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (sessSpqrExtCode_extR_split)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.SessCoinCapsLib (compLitW_le_four_size)
open Computational.Proofs.WordRAM.Session.SessCoinQueryCaps (ptSmallTag)
open Computational.Proofs.WordRAM.Session.SessCoinQueryClamp (compReq_reSampAsm_clamp_eq
  compileComp_reSampAsm_clamp_eq compileRedB_reSampAsm_clamp_eq)
open Computational.Proofs.WordRAM.Session.SessPtPrfQueryCaps
  (sessBasePtPrfQueryCodeTight_clamp_queryL_4225 sessBasePtPrfQueryCodeTight_clamp_queryW)
open Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCaps (sessSpqrSplit_extL)
open Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCapsK (sessSpqrOpWK
  sessSpqrSplit_extWOp_K)
open Computational.Proofs.WordRAM.Session.SessStaticOKGeneric (SessStaticOK
  compileRedB_sessStaticOK_of)
open Computational.Proofs.WordRAM.Session.SpkCompile (compileSessBaseAdv extractPtPrfBaseWireBij)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC preReSampAtomicSampCode
  reSampEC_sessBase_eq)
open Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst (dynPatchInitOnlyRed_size_le)
open Computational.Proofs.WordRAM.Session.SpkHop2PrfSessStaticOK (hop2Prf_desLen_rIn_le
  preReSampAtomicSampCodePt_R16 sessBasePtPrfQueryCodeTight_R16')
open Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps (spkLeak_widthCapOps)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (session_q_and_bits_bounds)
open Computational.Proofs.WordRAM.Session.SpkPtPrfLiftCaps (compLitW_liftSessBasePt_le
  compNodes_liftSessBasePt_le reSamp_liftSessBaseRedPt_opWK
  reSamp_liftSessBaseRedPt_queriesIn_small)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (sessGameCodecCode)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (mkSpkSessBaseParamsTight
  sessBasePtPrfQueryCodeTight)
open Computational.Proofs.WordRAM.Session.SpkSessPcCaps (spkSess_nativeRC_pcCaps)
open Computational.Proofs.WordRAM.Session.SpkWidthCapOps (spkCapOpB)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_le_size compReq_reSampC
  nativeRC_reSampR_eq spkSessDst spkSessFB spkSessHB spkSessTD spkSessTS spkSessXF spkSessXI
  spkSessXS)

namespace Computational.Proofs.WordRAM.Session.SpkLeakSessStaticOK

/-! ## §1. Frame-window bound for the split-table `sessSpqrExtCode` -/

/-- `ExtR 16` for the split-table `sessSpqrExtCode` (weakening of `ExtR 7`). -/
theorem sessSpqrSplit_extR16 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw64 : 64 ≤ w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ExtR 16 (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) :=
  have h := sessSpqrExtCode_extR_split hw64 C K Dh encPt encT decT lam
  { findB := fun K ra rb => (h.findB K ra rb).trans (by omega)
    anyB := fun K ra rb => (h.anyB K ra rb).trans (by omega)
    mapB := fun K ra rb => (h.mapB K ra rb).trans (by omega)
    foldrB := fun K ra rb rc => (h.foldrB K ra rb rc).trans (by omega)
    op := fun o ra => (h.op o ra).trans (by omega) }

/-- Per-comp `compReq ≤ 16 · compNodes` for the reSamp'd PtPrf-base comps under the split-table
`sessSpqrExtCode`. -/
theorem spkLeakPt_compReq_le_nodes {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
      Γ t) :
    compReq (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
      (reSampEC (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w hw0)
        (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
          (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
          concreteCompMapCfmCode))
      (reSampC (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w hw0) cm) ≤
      16 * compNodes (reSampC (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w hw0) cm) := by
  rw [compReq_reSampC, compNodes_reSampC_eq]
  exact compReq_le_nodes _ _ (by decide : 4 ≤ 16)
    (sessSpqrSplit_extR16 hw64 C K Dh encPt encT decT lam)
    (asmExtRC _ _ concreteCompMapCfmCode (by decide) (preReSampAtomicSampCodePt_R16 w hw0)
      (sessBasePtPrfQueryCodeTight_R16' ℓ Pt C K Dh encPt encT decT lam w hw0)
      (concreteCompMapCfmCode_R (by decide : 7 ≤ 16)))
    _

/-! ## §2. Tight size -/

/-- `size ≤ 1900000` for `dynSpkLeakRedTier1` (`ℓ < 10 ^ 6`). -/
theorem dynSpkLeakRedTier1_size_le_tight {ℓ w n qep q : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).size ≤ 1900000 := by
  obtain ⟨_, hbq, hbq1, hbc, hbc1⟩ := session_q_and_bits_bounds hWin hW
  let R₀ := spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
    lam ℓ q (qepClamp qep q)
  have hEqT : R₀ = spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey
      defaultIdKey lam ℓ q (qepClamp qep q) := by
    dsimp only [R₀]; unfold spkLeakRedHaltedTier1; simp only [hℓ, ↓reduceIte]
  obtain ⟨hSz, -, -⟩ := dynPatchInitOnlyRed_size_le
    (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
  have hI : R₀.init.size ≤ 6000 := by
    rw [hEqT, spkLeakRedRInProgHaltedReal_init_size]
    exact spkInitHaltedC_size_le C K Dh encPt encT decT defaultIdKey defaultIdKey lam
  have hH : R₀.handle.size ≤ 1730000 + 130 * 76 + 76 + 18 * 76 + 9 * 76 := by
    rw [hEqT, spkLeakRedRInProgHaltedReal_handle_size]
    have := spkStepHaltedC_size_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q
      (qepClamp qep q)
    omega
  have hF : R₀.finish.size ≤ 100 := by
    rw [hEqT]
    change (Comp.ret (orE (boolEq (.fst (.snd (.snd (.fst .v0)))) .v1)
      (.fst (.snd (.snd (.snd (.fst .v0))))) :
      Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [spkHaltedStTy ℓ Pt, .bool]
        .bool)).size ≤ 100
    dsimp only [orE, boolEq, Comp.size, Expr.size, Expr.v0, Expr.v1]; decide
  have hR₀ : R₀.size = R₀.init.size + R₀.handle.size + R₀.finish.size := rfl
  dsimp only [dynSpkLeakRedTier1]
  dsimp only [R₀] at hSz hI hH hF hR₀
  omega

/-! ## §3. Generic PtPrf-base `mkSpkSessBaseParamsTight` reduction `SessStaticOK` -/

/-- **`SessStaticOK` for any `mkSpkSessBaseParamsTight` PtPrf-base reduction** with `spkCapOpB`
ops, `size ≤ 7759816`, and input deserializer length `≤ 1500`, given `QueryW` / `QueryL` of the
`ptSmallTag`-clamped tight PtPrf query code. -/
theorem spkLeakPt_sessStaticOK_of {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hn : n < 2 ^ 192) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hRO : RedOps (fun o => spkCapOpB o = true) R) (hSz : R.size ≤ 7759816)
    (hrIn : (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn ≤
      1500)
    (hQW : QueryW (2 ^ 192 + 2 ^ 37) (clampQueryCode ptSmallTag
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)))
    (hQL : QueryL 4225 (clampQueryCode ptSmallTag
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0))) :
    SessStaticOK (compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R) := by
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hP192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hwN : w ≤ 2 ^ 192 + 2 ^ 37 := by
    have : w < 2 ^ w := Nat.lt_two_pow_self; omega
  have hcap : wordCap w ≤ 2 ^ 192 + 2 ^ 37 := by unfold wordCap; omega
  -- abbreviations
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) w hw0
  let qc := sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0
  let sc := preReSampAtomicSampCode
    (J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
    rfl w hw0
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) sc qc
    concreteCompMapCfmCode
  let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
  let Rb := liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) R
  let Rl := reSampR f Rb
  have hU := reSamp_liftSessBaseRedPt_queriesIn_small f hRO
  -- ops
  have hOpsL := reSamp_liftSessBaseRedPt_opWK hℓ f hRO
  have hOps : CompOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 155922) Rl.init ∧
      CompOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 155922) Rl.handle ∧
      CompOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 155922) Rl.finish :=
    ⟨hOpsL.1, hOpsL.2.1, hOpsL.2.2⟩
  -- nodes
  have hSzE : R.size = R.init.size + R.handle.size + R.finish.size := rfl
  have lI : compNodes Rl.init ≤ 32 * compNodes R.init := (compNodes_liftSessBasePt_le f R).1
  have lS : compNodes Rl.handle ≤ 32 * compNodes R.handle := (compNodes_liftSessBasePt_le f R).2.1
  have lF : compNodes Rl.finish ≤ 32 * compNodes R.finish := (compNodes_liftSessBasePt_le f R).2.2
  have sI := compNodes_le_size R.init
  have sS := compNodes_le_size R.handle
  have sF := compNodes_le_size R.finish
  have hNodes : compNodes Rl.init + compNodes Rl.handle + compNodes Rl.finish ≤ 496628224 := by
    omega
  -- literal widths
  have wI : compLitW Rl.init ≤ 3 * compLitW R.init := (compLitW_liftSessBasePt_le f R).1
  have wS : compLitW Rl.handle ≤ 3 * compLitW R.handle := (compLitW_liftSessBasePt_le f R).2.1
  have wF : compLitW Rl.finish ≤ 3 * compLitW R.finish := (compLitW_liftSessBasePt_le f R).2.2
  have zI := compLitW_le_four_size R.init
  have zS := compLitW_le_four_size R.handle
  have zF := compLitW_le_four_size R.finish
  have hLit : compLitW Rl.init + compLitW Rl.handle + compLitW Rl.finish ≤ 93117792 := by
    omega
  -- `ExtWC` / `ExtLC` of the clamped `ExtCodeC`
  have hECW : Computational.Proofs.WordRAM.Compile.CodeSizeComp.ExtWC (2 ^ 192 + 2 ^ 37)
      (reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
        (asmExtCodeC sc (clampQueryCode ptSmallTag qc) concreteCompMapCfmCode)) := by
    rw [reSampEC_sessBase_eq w hw0 (clampQueryCode ptSmallTag qc)]
    exact asmExtWC _ _ _ (by omega) (atomicSampCodeR_W hw0 (by omega) hcap (by omega))
      ⟨hQW.primW⟩ (concreteCompMapCfmCode_W (by omega))
  have hECL : Computational.Proofs.WordRAM.Compile.CodeSizeComp.ExtLC 4225
      (reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
        (asmExtCodeC sc (clampQueryCode ptSmallTag qc) concreteCompMapCfmCode)) := by
    rw [reSampEC_sessBase_eq w hw0 (clampQueryCode ptSmallTag qc)]
    exact asmExtLC _ _ _ (by decide) (atomicSampCodeR_L (by omega) (by decide))
      ⟨hQL.len_le⟩ (concreteCompMapCfmCode_L (by decide))
  have hEL : Computational.Proofs.WordRAM.Compile.CodeSizeCompile.ExtL 4225 E :=
    sessSpqrSplit_extL (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw64 le_rfl
  -- `compLen` of the unclamped phases (for the `nativeRC` pc caps)
  have cI := (compileComp_reSampAsm_clamp_eq w f ptSmallTag sc qc concreteCompMapCfmCode E
    Rl.init hU.init).1
  have cS := (compileComp_reSampAsm_clamp_eq w f ptSmallTag sc qc concreteCompMapCfmCode E
    Rl.handle hU.handle).1
  have cF := (compileComp_reSampAsm_clamp_eq w f ptSmallTag sc qc concreteCompMapCfmCode E
    Rl.finish hU.finish).1
  have kI := compLen_le_nodes E _ (by decide) hEL hECL Rl.init
  have kS := compLen_le_nodes E _ (by decide) hEL hECL Rl.handle
  have kF := compLen_le_nodes E _ (by decide) hEL hECL Rl.finish
  have hpc := spkSess_nativeRC_pcCaps (N := 2 ^ 192 + 2 ^ 37) (HB := spkSessHB n)
    (dst := spkSessDst) (xI := spkSessXI ℓ q n) (xS := spkSessXS ℓ q n) (xF := spkSessXF ℓ q n)
    hw0 (by omega) hwN (by omega) (by omega) (by omega)
    (by unfold spkSessFB; omega)
    (by unfold spkSessHB; omega)
    (by unfold spkSessDst; omega)
    E (reSampEC f EC₀) Rl hrIn
    (by rw [cI]; omega) (by rw [cS]; omega) (by rw [cF]; omega)
  -- `compReq` (clamp-invariant)
  have qI := spkLeakPt_compReq_le_nodes hw64 hw0 Rb.init
  have qS := spkLeakPt_compReq_le_nodes hw64 hw0 Rb.handle
  have qF := spkLeakPt_compReq_le_nodes hw64 hw0 Rb.finish
  -- compiled transducer onto the reSamp'd reduction
  have hEq : compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R =
      compileRedB 35 w E (reSampEC f EC₀) (reSampR f Rb)
        (nativeRC E (reSampEC f EC₀) (reSampR f Rb) cc spkSessFB (spkSessHB n) spkSessDst
          (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)) := by
    rw [compileRedB_reSampR f 35 w E EC₀ Rb, nativeRC_reSampR_eq f E EC₀ Rb]
    rfl
  rw [hEq]
  rw [compileRedB_reSampAsm_clamp_eq 35 w f ptSmallTag sc qc concreteCompMapCfmCode E Rl _ hU]
  refine compileRedB_sessStaticOK_of (C := 4225) (cP := 1600) (D := 2) (Qr := 16)
    (Nn := 496628224) (Lw := 93117792) (Wop := 155922) (opW := sessSpqrOpWK ℓ Pt)
    E _ Rl _ (by omega) (by omega) hwN (by decide)
    (sessSpqrSplit_extWOp_K C K Dh encPt encT decT lam hw64 (by omega) hwN) hECW hEL hECL
    hpc ⟨le_refl _, le_refl _, le_refl _⟩ ?_ hOps hNodes hLit (by omega) (by omega)
    (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [← compReq_reSampAsm_clamp_eq]; exact qI
  · rw [← compReq_reSampAsm_clamp_eq]; exact qS
  · rw [← compReq_reSampAsm_clamp_eq]; exact qF

/-! ## §4. The `dynSpkLeakRedTier1` instance -/

/-- **`SessStaticOK` for the SPK leak reduction** (`#27`), closed: the clamped
`QueryW (2 ^ 192 + 2 ^ 37)` / `QueryL 4225` premises are `SessPtPrfQueryCaps`'s. -/
theorem spkLeak_sessStaticOK {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    SessStaticOK (compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q
        (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q))
      (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)) := by
  have hn : n < 2 ^ 192 :=
    (wire_lt_two_pow_of_ramWidthOK hW).trans_le (Nat.pow_le_pow_right (by decide) hWin.2)
  have hw192 : w ≤ 192 := hWin.2
  have hwN : w ≤ 2 ^ 192 + 2 ^ 37 := by
    have : w < 2 ^ w := Nat.lt_two_pow_self
    have : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
    omega
  exact spkLeakPt_sessStaticOK_of hWin hn hℓ hPt hw0 _
    (spkLeak_widthCapOps ℓ Pt C K Dh encPt encT decT lam qep q)
    ((dynSpkLeakRedTier1_size_le_tight hWin hW hℓ C K Dh encPt encT decT lam).trans
      (by norm_num))
    (hop2Prf_desLen_rIn_le hw0)
    (sessBasePtPrfQueryCodeTight_clamp_queryW hw0 hwN (by omega) (by omega) (by omega) (by omega))
    (sessBasePtPrfQueryCodeTight_clamp_queryL_4225 hw0)

end Computational.Proofs.WordRAM.Session.SpkLeakSessStaticOK
