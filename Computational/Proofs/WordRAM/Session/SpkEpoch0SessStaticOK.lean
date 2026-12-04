/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessStaticOKGeneric  -- proof-setup: allow-public-import SessStaticOK appears in exported theorems
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynOuterCoinCompiledTight appears in exported theorems
public import Computational.Proofs.WordRAM.Session.SessCoinQueryClamp  -- proof-setup: allow-public-import coinSmallTag, clampQueryCode, liftSessCoinBaseRed, and spkCapOpB appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkSessPcCaps  -- proof-setup: allow-public-import sessGameCodecCode appears in exported theorems
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.SessCoinCapsLib
import Computational.Proofs.WordRAM.Session.SessCoinCapsOps
import Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCaps
import Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCapsK
import Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst
import Computational.Proofs.WordRAM.Session.SpkHop2PrgSessStaticOK
import Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# `SessStaticOK` for the outer-coin epoch-0 reduction (`Session/SpkEpoch0SessStaticOK`)

**Not trusted.** Proof-side only. Static code caps (`Σ ramProgramBits ≤ 2 ^ 55`,
`Σ length ≤ 2 ^ 42`) for

  `(dynOuterCoinCompiledTight … w hw0 n qep q).epoch0Red`
  `= compileSessCoinBase w (mkSpkSessCoinParamsTight … (dynEpoch0Red …)) (dynEpoch0Red …)` (`#22`),

via `SessStaticOKGeneric.compileRedB_sessStaticOK_of` at `N = 2 ^ 192 + 2 ^ 37`, `C = 4225`,
`cP = 1600`, `D = 2`, `Qr = 16`, `Wop = 155922` (`sessSpqrOpWK`), `Nn = 32 · 7758016`,
`Lw = 12 · 7758016`.

* `spkCoin_sessStaticOK_of`: generic statement for any `mkSpkSessCoinParamsTight` coin reduction
  `R` with `RedOps spkCapOpB R`, `R.size ≤ 7758016`, and input deserializer length `≤ 1500`
  (also applies to `dynUniformStartRed` given its size bound);
* `dynEpoch0Red_size_le_tight`: `(dynEpoch0Red …).size ≤ 7758016`;
* `dynEpoch0Red_sessStaticOK`: the unconditional `epoch0Red` instance.

Unlike Hop-2 there is no `.ptEq` unquery: the compiled transducer is rewritten onto the reSamp'd
form (`compileRedB_reSampR`, `nativeRC_reSampR_eq`) and then onto the `coinSmallTag`-clamped
`ExtCodeC` (`SessCoinQueryClamp.compileRedB_reSampAsm_clamp_eq`).
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open OracleComp OracleSpec
open ReductionDsl (BV256 Comp CostedReduction Ty atomicSessionOps atomicSig coinOnlyIface
  e2eSessionCodec)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog (epoch0DistinguisherProgHalted
  epoch0DistinguisherProgHaltedReal epoch0DistinguisherProgHalted_size_raw_le
  initEpoch0GsTrackC_size_le)
open Computational.Proofs.SessionCostedHalt (qepClamp)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (wire_lt_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryL QueryW asmExtCodeC asmExtLC asmExtRC
  asmExtWC concreteCompMapCfmCode concreteCompMapCfmCode_L concreteCompMapCfmCode_R
  concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.ReSamp (queriesIn_reSampC reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L atomicSampCodeR_W)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey dynInTy pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynEpoch0Red dynPatchInitOnlyRed)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynOuterCoinCompiledTight)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (compNodes_reSampC_eq)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (clampQueryCode sLayPtDesLen_eq
  sLayPtPlainLen aSortDesLen)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (compileRedB_reSampR
  liftSessCoinBaseRed reSampEC sessCoinBaseIface sessCoinBaseReSampFn)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.SessCoinCapsLib (compLitW_le_four_size
  compLitW_liftSessCoinBase_finish_le compLitW_liftSessCoinBase_handle_le
  compLitW_liftSessCoinBase_init_le compNodes_liftSessCoinBase_finish_le
  compNodes_liftSessCoinBase_handle_le compNodes_liftSessCoinBase_init_le)
open Computational.Proofs.WordRAM.Session.SessCoinCapsOps (redOps_sessSmallHmacOpB_of_spkCapOpB
  reSamp_liftSessCoinBaseRed_opWK)
open Computational.Proofs.WordRAM.Session.SessCoinQueryCaps (coinSmallTag
  sessCoinBaseQueryCodeTight_clamp_queryL sessCoinBaseQueryCodeTight_clamp_queryW)
open Computational.Proofs.WordRAM.Session.SessCoinQueryClamp (compReq_reSampAsm_clamp_eq
  compileComp_reSampAsm_clamp_eq compileRedB_reSampAsm_clamp_eq
  liftSessCoinBaseRed_queriesIn_small)
open Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCaps (sessSpqrSplit_extL
  sessSpqrSplit_extR)
open Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCapsK (sessSpqrOpWK
  sessSpqrSplit_extWOp_K)
open Computational.Proofs.WordRAM.Session.SessStaticOKGeneric (SessStaticOK
  compileRedB_sessStaticOK_of)
open Computational.Proofs.WordRAM.Session.SpkCompile (compileSessCoinBase)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC preReSampAtomicSampCode
  reSampEC_sessCoinBase_eq sLayPtPhaseDesLen v1SessionRedsHaltedClamped_epoch0Red)
open Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst (dynPatchInitOnlyRed_size_le)
open Computational.Proofs.WordRAM.Session.SpkHop2PrgSessStaticOK (preReSampAtomicSampCode_R16'
  sessCoinBaseQueryCodeTight_R16')
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (flatPtCodecCode)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps (dynEpoch0Red_capOps)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (session_q_and_bits_bounds)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (sessGameCodecCode)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (mkSpkSessCoinParamsTight
  sessCoinBaseQueryCodeTight)
open Computational.Proofs.WordRAM.Session.SpkSessPcCaps (spkSess_nativeRC_pcCaps)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_le_size compReq_reSampC
  nativeRC_reSampR_eq spkSessDst spkSessFB spkSessHB spkSessTD spkSessTS spkSessXF spkSessXI
  spkSessXS)
open Computational.Proofs.WordRAM.Session.SpkWidthCapOps (spkCapOpB)

namespace Computational.Proofs.WordRAM.Session.SpkEpoch0SessStaticOK

/-! ## §1. Frame-window bound for the split-table `sessSpqrExtCode` -/

private theorem extR_mono_local {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} {C₁ C₂ : ℕ}
    {E : ExtCode O} (h : ExtR C₁ E) (hle : C₁ ≤ C₂) : ExtR C₂ E where
  findB K ra rb := (h.findB K ra rb).trans (by omega)
  anyB K ra rb := (h.anyB K ra rb).trans (by omega)
  mapB K ra rb := (h.mapB K ra rb).trans (by omega)
  foldrB K ra rb rc := (h.foldrB K ra rb rc).trans (by omega)
  op o ra := (h.op o ra).trans (by omega)

/-- Per-comp `compReq ≤ 16 · compNodes` for the reSamp'd lifted coin comps under the split-table
`sessSpqrExtCode`. -/
theorem spkCoin_compReq_le_nodes {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) Γ t) :
    compReq (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
      (reSampEC (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)
        (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
          (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
          concreteCompMapCfmCode))
      (reSampC (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0) cm) ≤
      16 * compNodes (reSampC (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0) cm) := by
  rw [compReq_reSampC, compNodes_reSampC_eq]
  exact compReq_le_nodes _ _ (by decide : 4 ≤ 16)
    (extR_mono_local (sessSpqrSplit_extR C K Dh encPt encT decT lam hw64) (by decide))
    (asmExtRC _ _ concreteCompMapCfmCode (by decide) (preReSampAtomicSampCode_R16' w hw0)
      (sessCoinBaseQueryCodeTight_R16' ℓ Pt C K Dh encPt encT decT lam w hw0)
      (concreteCompMapCfmCode_R (by decide : 7 ≤ 16)))
    _

/-! ## §2. Input deserializer length -/

/-- The epoch-0 dynamic input `(idA, idB, (r, c))` deserializes in `≤ 1500` instructions. -/
theorem epoch0_desLen_rIn_le {ℓ FB w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) :
    (sessGameCodecCode ℓ Pt FB w hw0 tD tS).desLen (dynInTy (.prod BV256 BV256)) ≤ 1500 := by
  change (flatPtCodecCode ℓ Pt w hw0 tD tS).desLen (dynInTy (.prod BV256 BV256)) ≤ 1500
  have hb : adm ℓ Pt (dynInTy (.prod BV256 BV256)) = true := rfl
  dsimp only [flatPtCodecCode]
  simp only [hb, ↓reduceDIte]
  simp only [sLayPtPhaseDesLen, sLayPtDesLen_eq, sLayPtPlainLen, BV256, aSortDesLen]
  norm_num

/-! ## §3. reSamp form of the compiled coin transducer -/

/-- `compileSessCoinBase` at `mkSpkSessCoinParamsTight` in reSamp form. -/
theorem compileSessCoinBase_spk_eq {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool) :
    let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (preReSampAtomicSampCode rfl w hw0)
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
      concreteCompMapCfmCode
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
    let Rl := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
    compileSessCoinBase w
        (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R =
      compileRedB 35 w E (reSampEC f EC₀) Rl
        (nativeRC E (reSampEC f EC₀) Rl cc spkSessFB (spkSessHB n) spkSessDst
          (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)) := by
  intro E EC₀ f cc Rl
  rw [nativeRC_reSampR_eq, compileRedB_reSampR]
  rfl

/-! ## §4. Generic coin-reduction `SessStaticOK` -/

/-- **`SessStaticOK` for any `mkSpkSessCoinParamsTight` coin reduction** with `spkCapOpB` ops,
`size ≤ 7758016`, and input deserializer length `≤ 1500`. -/
theorem spkCoin_sessStaticOK_of {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hn : n < 2 ^ 192) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hRO : RedOps (fun o => spkCapOpB o = true) R) (hSz : R.size ≤ 7758016)
    (hrIn : (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn ≤
      1500)
    (hQW : QueryW (2 ^ 192 + 2 ^ 37) (clampQueryCode coinSmallTag
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)))
    (hQL : QueryL 4225 (clampQueryCode coinSmallTag
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0))) :
    SessStaticOK (compileSessCoinBase w
      (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R) := by
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hP192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hwN : w ≤ 2 ^ 192 + 2 ^ 37 := by
    have : w < 2 ^ w := Nat.lt_two_pow_self; omega
  have hcap : wordCap w ≤ 2 ^ 192 + 2 ^ 37 := by unfold wordCap; omega
  -- abbreviations
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  let qc := sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0
  let sc := preReSampAtomicSampCode (J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
    rfl w hw0
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  let Rl := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
  have hb := liftSessCoinBaseRed_queriesIn_small (redOps_sessSmallHmacOpB_of_spkCapOpB hRO)
  have hU : Computational.Proofs.WordRAM.Compile.CompileSimOn.RedQueriesIn
      (I := Computational.Proofs.WordRAM.Compile.ReSamp.reSampI
        (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f)
      (fun g => coinSmallTag g = true) Rl :=
    ⟨(queriesIn_reSampC f _ _).mpr hb.init, (queriesIn_reSampC f _ _).mpr hb.handle,
      (queriesIn_reSampC f _ _).mpr hb.finish⟩
  -- ops
  have hOps := reSamp_liftSessCoinBaseRed_opWK hℓ f hRO
  -- nodes
  have hSzE : R.size = R.init.size + R.handle.size + R.finish.size := rfl
  have lI : compNodes Rl.init ≤ 32 * compNodes R.init := compNodes_liftSessCoinBase_init_le f R
  have lS : compNodes Rl.handle ≤ 32 * compNodes R.handle :=
    compNodes_liftSessCoinBase_handle_le f R
  have lF : compNodes Rl.finish ≤ 32 * compNodes R.finish :=
    compNodes_liftSessCoinBase_finish_le f R
  have sI := compNodes_le_size R.init
  have sS := compNodes_le_size R.handle
  have sF := compNodes_le_size R.finish
  have hNodes : compNodes Rl.init + compNodes Rl.handle + compNodes Rl.finish ≤ 248256512 := by
    omega
  -- literal widths
  have wI : compLitW Rl.init ≤ 3 * compLitW R.init := compLitW_liftSessCoinBase_init_le f R
  have wS : compLitW Rl.handle ≤ 3 * compLitW R.handle := compLitW_liftSessCoinBase_handle_le f R
  have wF : compLitW Rl.finish ≤ 3 * compLitW R.finish := compLitW_liftSessCoinBase_finish_le f R
  have zI := compLitW_le_four_size R.init
  have zS := compLitW_le_four_size R.handle
  have zF := compLitW_le_four_size R.finish
  have hLit : compLitW Rl.init + compLitW Rl.handle + compLitW Rl.finish ≤ 93096192 := by
    omega
  -- `ExtWC` / `ExtLC` of the clamped `ExtCodeC`
  have hECW : Computational.Proofs.WordRAM.Compile.CodeSizeComp.ExtWC (2 ^ 192 + 2 ^ 37)
      (reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
        (asmExtCodeC sc (clampQueryCode coinSmallTag qc) concreteCompMapCfmCode)) := by
    rw [reSampEC_sessCoinBase_eq w hw0 (clampQueryCode coinSmallTag qc)]
    exact asmExtWC _ _ _ (by omega) (atomicSampCodeR_W hw0 (by omega) hcap (by omega))
      ⟨hQW.primW⟩ (concreteCompMapCfmCode_W (by omega))
  have hECL : Computational.Proofs.WordRAM.Compile.CodeSizeComp.ExtLC 4225
      (reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
        (asmExtCodeC sc (clampQueryCode coinSmallTag qc) concreteCompMapCfmCode)) := by
    rw [reSampEC_sessCoinBase_eq w hw0 (clampQueryCode coinSmallTag qc)]
    exact asmExtLC _ _ _ (by decide) (atomicSampCodeR_L (by omega) (by decide))
      ⟨hQL.len_le⟩ (concreteCompMapCfmCode_L (by decide))
  have hEL : Computational.Proofs.WordRAM.Compile.CodeSizeCompile.ExtL 4225 E :=
    sessSpqrSplit_extL C K Dh encPt encT decT lam hw64 le_rfl
  -- `compLen` of the unclamped phases (for the `nativeRC` pc caps)
  have cI := (compileComp_reSampAsm_clamp_eq w f coinSmallTag sc qc concreteCompMapCfmCode E
    Rl.init hU.init).1
  have cS := (compileComp_reSampAsm_clamp_eq w f coinSmallTag sc qc concreteCompMapCfmCode E
    Rl.handle hU.handle).1
  have cF := (compileComp_reSampAsm_clamp_eq w f coinSmallTag sc qc concreteCompMapCfmCode E
    Rl.finish hU.finish).1
  have kI := compLen_le_nodes E _ (by decide) hEL hECL Rl.init
  have kS := compLen_le_nodes E _ (by decide) hEL hECL Rl.handle
  have kF := compLen_le_nodes E _ (by decide) hEL hECL Rl.finish
  have hpc := spkSess_nativeRC_pcCaps (N := 2 ^ 192 + 2 ^ 37) (HB := spkSessHB n)
    (dst := spkSessDst) (xI := spkSessXI ℓ q n) (xS := spkSessXS ℓ q n) (xF := spkSessXF ℓ q n)
    hw0 (by omega) hwN (by omega) (by omega) (by omega)
    (by unfold spkSessFB; omega) (by unfold spkSessHB; omega) (by unfold spkSessDst; omega)
    E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Rl hrIn
    (by rw [cI]; omega) (by rw [cS]; omega) (by rw [cF]; omega)
  -- `compReq` (clamp-invariant)
  have qI := spkCoin_compReq_le_nodes hw64 hw0
    (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).init
  have qS := spkCoin_compReq_le_nodes hw64 hw0
    (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).handle
  have qF := spkCoin_compReq_le_nodes hw64 hw0
    (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).finish
  rw [compileSessCoinBase_spk_eq hw0 R]
  rw [compileRedB_reSampAsm_clamp_eq 35 w f coinSmallTag sc qc concreteCompMapCfmCode E Rl _ hU]
  refine compileRedB_sessStaticOK_of (C := 4225) (cP := 1600) (D := 2) (Qr := 16)
    (Nn := 248256512) (Lw := 93096192) (Wop := 155922) (opW := sessSpqrOpWK ℓ Pt)
    E _ Rl _ (by omega) (by omega) hwN (by decide)
    (sessSpqrSplit_extWOp_K C K Dh encPt encT decT lam hw64 (by omega) hwN) hECW hEL hECL
    hpc ⟨le_refl _, le_refl _, le_refl _⟩ ?_ hOps hNodes hLit (by omega) (by omega)
    (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [← compReq_reSampAsm_clamp_eq]; exact qI
  · rw [← compReq_reSampAsm_clamp_eq]; exact qS
  · rw [← compReq_reSampAsm_clamp_eq]; exact qF

/-! ## §5. The `dynEpoch0Red` instance -/

/-- `(dynEpoch0Red …).size ≤ 7758016` (in fact `≤ 1856568 + 18 · 5200 + 16`). -/
theorem dynEpoch0Red_size_le_tight {ℓ w n qep q : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).size ≤ 7758016 := by
  obtain ⟨_, hbq, hbq1, hbc, hbc1⟩ := session_q_and_bits_bounds hWin hW
  let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).epoch0Red
  have hEq : R₀ = epoch0DistinguisherProgHalted (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) :=
    v1SessionRedsHaltedClamped_epoch0Red ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q
  have hEqR : R₀ = epoch0DistinguisherProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) := by
    rw [hEq]; unfold epoch0DistinguisherProgHalted; simp only [hℓ, ↓reduceIte]
  have hraw := epoch0DistinguisherProgHalted_size_raw_le (Pt := Pt)
    C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q)
  rw [← hEq] at hraw
  have hInit : R₀.init.size ≤ 5200 := by
    rw [hEqR]
    exact initEpoch0GsTrackC_size_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey
  obtain ⟨hSz, -, -⟩ := dynPatchInitOnlyRed_size_le
    (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
  change (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀).size ≤ _
  omega

/-- **`SessStaticOK` for the outer-coin epoch-0 reduction**
`(dynOuterCoinCompiledTight …).epoch0Red` (unconditional; `QueryW` / `QueryL` discharged by
`SessCoinQueryCaps`). -/
theorem dynEpoch0Red_sessStaticOK {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    SessStaticOK
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).epoch0Red := by
  have hn : n < 2 ^ 192 :=
    (wire_lt_two_pow_of_ramWidthOK hW).trans_le (Nat.pow_le_pow_right (by decide) hWin.2)
  exact spkCoin_sessStaticOK_of hWin hn hℓ hPt hw0 _
    (dynEpoch0Red_capOps C K Dh encPt encT decT lam qep q)
    (dynEpoch0Red_size_le_tight hWin hW hℓ C K Dh encPt encT decT lam)
    (epoch0_desLen_rIn_le hw0)
    (sessCoinBaseQueryCodeTight_clamp_queryW hw0 (by have := hWin.2; omega) (by omega)
      (by omega) (by omega) (by omega))
    (sessCoinBaseQueryCodeTight_clamp_queryL hw0 le_rfl)

end Computational.Proofs.WordRAM.Session.SpkEpoch0SessStaticOK
