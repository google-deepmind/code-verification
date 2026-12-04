/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped reduction projections appear in public theorem signatures
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf, sLayPt, sLayPtDesCode, and sLayPtDesLen appear in public codec/query code definitions
public import Computational.Proofs.WordRAM.Session.FsExtCode  -- proof-setup: allow-public-import ExtCode.sumInl, RedQueriesIn, and QueryCodeOKOn appear in public compiler helpers
public import Computational.Proofs.WordRAM.Session.SpkCompile  -- proof-setup: allow-public-import SpkCompile parameter and simulation structures appear in public definitions
import Computational.Proofs.WordRAM.Compile.CompFoldM
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompLoops

/-!
# Shared `ExtCode`, Bit-Exact Native `PhaseCode`/`RedCode`, and Clamped Projections for SPK & OuterCoin (`Session/SpkExtCode`)

**Not trusted.** Provides the shared macro-free (`RAMMacros.none`, `B = 35`) expression/phase/query
compiler infrastructure for the 6 reductions of `LinkSlices.SpkOuterCoinSlice`:

1. **Clamped reduction projections & `RAMWidthOK` headroom (§1)**:
   * Unfolds `.spk.{spkLeakRed, spkLeakRedU, hop2PrgRedK, hop2PrfRedK}`, `.epoch0Red`, and
     `.uniformStartRed` on `v1SessionRedsHaltedClamped` unconditionally in terms of
     `qepClamp qep q = min qep (q + 4)`.
   * `sessionRAMTimeMax_fits_headroom`: extracts `2 ^ 43 * (q + 3) ^ 2 + 2048 * (w + 1) * (q + 3) *
     (n + 1) < 2 ^ w` directly from `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`.
2. **4-layer `ExtCode.sumInl` lifting to `atomicSessionOps` & op/tag-relativized `RedGenOK1` (§2)**:
   * `sessLiftExtCode` embeds any `E₀ : ExtCode (atomicPureOps ℓ Pt)` across the 4 `Ops.sum` layers
     of `atomicSessionOps`; `sessPureExtCode` instantiates `E₀ := CompMFTable.compEMF ℓ Pt w`.
   * `sessInlineExtCode_extOKOn_false` discharges `ExtOKOn (fun _ => False)` on any `inlineE
     (loopBase _)`-backed lifted `ExtCode` via `InlineBlobEq.loopBase_extOKOn`.
   * `compileExpr_sumInl_genOK`, `compileExpr_sessPureExtCode_ok`, and `gen_of_exprGen_asmOn`
     provide direct `RedGenOK1` assembly without needing an unrelativized `ExtOKOn` wrapper.
3. **Bit-exact native phase codecs (`initPCN`, `handlePCN`, `finishPCN`, `nativeRC`,
   `NatCodecHolesRB`) (§3)**:
   * Because `Phase.regLen = QueryG.regQ` (`r14`), `SerI.nwSerCode` (`S0 : NSerI w enc regLen t []`)
     after `serPreCode` writes `packBits w (S0.bits v)` at `regOut = hp` and leaves the exact bit
     length `(S0.bits v).length` in `regLen` (omitting `serPostCode w`'s word-padding `* w`), so
     `halt regOut regLen` emits `S0.bits v` bit-for-bit (`QueryG.unpackWords_writeWords_packBits`).
   * `sLayPtPhaseDesCode` (`desPrologue ++ [.const regQ 0] ++ sLayPtDesCode`) bridges
     `SessLayPt`'s `DesFOKN` to `Phase.DesOK`.
   * `NatCodecHolesRB` threads the preserved query slot `c'.data.mem (FB + 1)` into `serStep` so
     both query-independent (`PtPrfG`) and query-dispatched (`SessG` `smRT`) handle serializers
     reuse the same `RedHolesRB` closer (`NatCodecHolesRB.toRB`).
4. **Pre-`reSampI` macro-free `SampCode` (`preReSampAtomicSampCode`) (§4)**:
   * Definitionally `rfl` after `reSampEC` to `UnifSampRandAtomic.atomicSampCodeR` on all three
     `sessRestReSampFn` / `sessBaseReSampFn` / `sessCoinBaseReSampFn` interfaces (`sampX = 0`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN spkSwapHybridCount
  v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.HeadlineSpk (spkLeakRedUAtomicProg)
open CryptoVerification.E2E.RAM (PtPrfG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits OracleRAMTransducer RAMCfg RAMInstr RAMMacros RAMProgram
  RAMSnapshot RAMWidthOK TransducerWireSpec packBits wordsFor writeWords)
open MainSecurity.RAMBound (ramQueryIOK ramTime ramTime0 ramTimeK)
open ReductionDsl (AtomicBaseUnif AtomicPureOp Comp CostedReduction Env Expr GameCodec Iface Ops
  Sig Ty atomicBaseSamplers atomicPureOps atomicSessionOps atomicSig extractPtPrfBaseIface)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog (epoch0DistinguisherProgHalted)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (spkHop2PrfProgHalted
  spkHop2PrgProgHalted)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedRInProgHalted)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog (uniformStartRedHalted)
open Computational.Proofs.SessionCostedHalt (clampSessionCostedReductionFamily_of_gt
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductions_epoch0Red
  clampSessionCostedReductions_spk clampSessionCostedReductions_uniformStartRed
  mkSpkCostedRedsHalted_hop2PrfRedK_of_lt mkSpkCostedRedsHalted_hop2PrgRedK_of_lt
  mkSpkCostedRedsHalted_spkLeakRed mkSpkCostedRedsHalted_spkLeakRedU qepClamp)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.Codec (DesFOK DesFPost DesFPre desPrologue
  desPrologue_exec)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC GenOKC compLen compReq
  compileComp genC_bind)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn genC_queryAt)
open Computational.Proofs.WordRAM.Compile.CompFoldM (genC_foldM)
open Computational.Proofs.WordRAM.Compile.CompGen (genC_caseOpt genC_caseSum genC_ite genC_sample)
open Computational.Proofs.WordRAM.Compile.CompIter (genC_iter)
open Computational.Proofs.WordRAM.Compile.CompLoops (genC_anyM genC_findM)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF compEMF_extOKOn_opB compMFOpB)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode blockAt_cons_right blockAt_whole
  frameDiscipline_mono)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode RedCode compilePhase
  phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG RedGenOK1 RedHolesRB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen GenOK compileExpr exprExtra
  exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode CompMapCfmOK QueryCode
  SampCode SampCodeOK asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE loopBase_extOKOn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameDiscipline FrameRepr
  Repr ValFitsW gsupp numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rC rONE rR rWR rZ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK DesPre Hmax InOK InvN LayoutOK
  Repr_valFitsW blockSpec_choose desStore_facts desStore_spec det_post finLoadCode
  finLoadCode_exec finLoadCode_safe fits_mono loadCfg pairLoadCode pairLoadCode_exec
  pairLoadCode_safe ramLoad_eq regC regLen regOut regSt regT regX serPreCode serPreCode_exec
  serPreCode_safe stStoreCode writeWords_input_ge writeWords_input_lt)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut haltSnap)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_stable Repr_transfer Safe SafeAll
  exec execs straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ unpackWords_writeWords_packBits
  writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN codeQueryN)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG_ret)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampGenR unifSampLenR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp exprOps_exprUnInl
  exprUnInl exprUnInl_cost exprUnInl_eval)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD ndes_desFOKN')
open Computational.Proofs.WordRAM.Native.DesI (NScratch)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nwSerCode nwSerCode_length
  nwSer_serFOK serKeepN_regFp_regQ serKeepN_regOut_regQ serKeepN_regSt_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (layNoNatTag_sLayPt ptBitsOf sLayPt
  sLayPtDesCode sLayPtDesCode_length sLayPtDesLen sLayPt_layOK sLayPt_layW)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatSer_bits flatSer_time_le
  flatTimeConst layNoNatTag regQ_ge13 sEnc_eq_aEnc tyFlat tyFlat_noTbl valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Session.FsExtCode (ExtCode.sumInl compileExpr_sumInl_eq
  exprExtra_sumInl_eq exprFitsW_exprUnInl exprLen_sumInl_eq exprOps_isInlOp_of_sumElim
  exprReq_sumInl_eq)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessIface)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (reSampEC sessBaseIface
  sessBaseReSampFn sessCoinBaseIface sessCoinBaseReSampFn sessRestReSampFn withBaseSmp)

namespace Computational.Proofs.WordRAM.Session.SpkExtCode

/-! ## 1. Clamped reduction projections & `RAMWidthOK` headroom -/

section ClampedProjections

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

private theorem v1Clamped_apply {α : Type} (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    (f : _ → α)
    (hclamp : f (Computational.Proofs.SessionCostedHalt.clampSessionCostedReductions (q + 4)
      (CryptoVerification.E2E.v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (q + 4) q)) =
      f (CryptoVerification.E2E.v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (q + 4) q)) :
    f (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) =
      f (CryptoVerification.E2E.v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (qepClamp qep q) q) := by
  rw [v1SessionRedsHaltedClamped_eq]; unfold qepClamp
  by_cases hqep : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hqep, Nat.min_eq_left hqep]
  · have hgt := Nat.lt_of_not_ge hqep
    rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam hgt,
      Nat.min_eq_right (Nat.le_of_lt hgt), hclamp]

theorem v1SessionRedsHaltedClamped_spkLeakRedU (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).spk.spkLeakRedU =
      spkLeakRedUAtomicProg (Pt := Pt) ℓ := by
  rw [v1Clamped_apply ℓ C K idA idB Dh encPt encT decT lam qep q (·.spk.spkLeakRedU)
    (by rw [clampSessionCostedReductions_spk]), v1SessionRedsHaltedRaw_eq]
  exact mkSpkCostedRedsHalted_spkLeakRedU _ _ _ _

theorem v1SessionRedsHaltedClamped_spkLeakRed (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).spk.spkLeakRed =
      spkLeakRedRInProgHalted (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q (qepClamp qep q) := by
  rw [v1Clamped_apply ℓ C K idA idB Dh encPt encT decT lam qep q (·.spk.spkLeakRed)
    (by rw [clampSessionCostedReductions_spk]), v1SessionRedsHaltedRaw_eq]
  exact mkSpkCostedRedsHalted_spkLeakRed _ _ _ _

theorem v1SessionRedsHaltedClamped_hop2PrgRedK_of_lt (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    {k : ℕ} (hk : k < spkSwapHybridCount) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).spk.hop2PrgRedK k =
      spkHop2PrgProgHalted (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q (qepClamp qep q) k := by
  rw [v1Clamped_apply ℓ C K idA idB Dh encPt encT decT lam qep q (·.spk.hop2PrgRedK k)
    (by rw [clampSessionCostedReductions_spk]), v1SessionRedsHaltedRaw_eq]
  exact mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hk

theorem v1SessionRedsHaltedClamped_hop2PrfRedK_of_lt (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    {k : ℕ} (hk : k < spkSwapHybridCount) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).spk.hop2PrfRedK k =
      spkHop2PrfProgHalted (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q (qepClamp qep q) k := by
  rw [v1Clamped_apply ℓ C K idA idB Dh encPt encT decT lam qep q (·.spk.hop2PrfRedK k)
    (by rw [clampSessionCostedReductions_spk]), v1SessionRedsHaltedRaw_eq]
  exact mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hk

theorem v1SessionRedsHaltedClamped_epoch0Red (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).epoch0Red =
      epoch0DistinguisherProgHalted (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q (qepClamp qep q) := by
  rw [v1Clamped_apply ℓ C K idA idB Dh encPt encT decT lam qep q (·.epoch0Red)
    (by rw [clampSessionCostedReductions_epoch0Red]), v1SessionRedsHaltedRaw_eq]

theorem v1SessionRedsHaltedClamped_uniformStartRed (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).uniformStartRed =
      uniformStartRedHalted (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q (qepClamp qep q) := by
  rw [v1Clamped_apply ℓ C K idA idB Dh encPt encT decT lam qep q (·.uniformStartRed)
    (by rw [clampSessionCostedReductions_uniformStartRed]), v1SessionRedsHaltedRaw_eq]

end ClampedProjections

/-- Quadratic `(q + 3) ^ 2` and linear `(w + 1) * (q + 3) * (n + 1)` word-width headroom from
`RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`. -/
theorem sessionRAMTimeMax_fits_headroom {ℓ w n qep q : ℕ}
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    2 ^ 43 * (q + 3) ^ 2 + 2048 * (w + 1) * (q + 3) * (n + 1) < 2 ^ w := by
  unfold RAMWidthOK at hW
  have hlt : Nat.log 2 ((2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1)) < w := by omega
  have hp := Nat.lt_pow_of_log_lt (by decide : 1 < 2) hlt
  have hJumps : maxForwardJumps = 25000 := rfl
  have hRatch : 2 ^ 26 * (q + 3) ^ 2 ≤ ratchetCostBudgetN (q + 2) (qep + 1) := by
    unfold ratchetCostBudgetN
    rw [hJumps]
    have h1 : 2 ^ 26 ≤ 2 ^ 12 * (25000 + (Nat.log 2 (qep + 1) + 1)) := by omega
    have h2 := Nat.mul_le_mul_left ((q + 3) ^ 2) h1
    nlinarith
  have hTimeGe : 2 ^ 42 * (q + 3) ^ 2 + 1024 * (q + 3) * (n + 1) ≤ sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax ramTime ramTimeK ramQueryIOK ramTime0
    nlinarith
  have h1 : 2 ^ 43 * (q + 3) ^ 2 + 2048 * (w + 1) * (q + 3) * (n + 1) ≤
      (2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1) := by
    have hw1 : 1 ≤ w + 1 := Nat.succ_pos w
    have hmulA : (2 ^ 43 * (q + 3) ^ 2) * 1 ≤ (2 ^ 43 * (q + 3) ^ 2) * (w + 1) :=
      Nat.mul_le_mul_left _ hw1
    nlinarith
  exact lt_of_le_of_lt h1 hp

/-! ## 2. 4-layer `ExtCode.sumInl` lifting & op/tag-relativized `RedGenOK1` -/

section SessExtCode

/-- Lift any pure-op `ExtCode` across all 4 `Ops.sum` layers of `atomicSessionOps`. -/
@[expose] def sessLiftExtCode (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (E₀ : ExtCode (atomicPureOps ℓ Pt)) :
    ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) :=
  ExtCode.sumInl _ (ExtCode.sumInl _ (ExtCode.sumInl _ (ExtCode.sumInl _ E₀)))

/-- Macro-free `ExtCode` on `atomicSessionOps` covering all `compMFOpB` pure ops. -/
@[expose] def sessPureExtCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (w : ℕ) :
    ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) :=
  sessLiftExtCode ℓ Pt C K Dh encPt encT decT lam (compEMF ℓ Pt w)

/-- Lift a pure-op predicate across the 4 `Ops.sum` layers of `atomicSessionOps` (`False` on
non-pure ops). -/
@[expose] def sessLiftOpPred {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (P₀ : AtomicPureOp → Prop) :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim P₀ (fun _ => False)) (fun _ => False)) (fun _ => False))
    (fun _ => False)

/-- Any `sessLiftExtCode` built on `inlineE tbl` satisfies `ExtOKOn (fun _ => False)`
for `28 ≤ B` because all 12 bounded-loop fields coincide definitionally with `loopBase`. -/
theorem sessInlineExtCode_extOKOn_false {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {w B : ℕ} {M : RAMMacros} {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    (tbl : InlineTbl (atomicPureOps ℓ Pt)) (hB : 28 ≤ B) :
    ExtOKOn (fun _ => False) w M enc B
      (sessLiftExtCode ℓ Pt C K Dh encPt encT decT lam (inlineE tbl)) := by
  have h0 := loopBase_extOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (w := w) (M := M) (enc := enc) hB
  exact
    { findB_ok := h0.findB_ok
      anyB_ok := h0.anyB_ok
      mapB_ok := h0.mapB_ok
      foldrB_ok := h0.foldrB_ok
      op_ok := fun _ _ _ _ _ _ h _ => h.elim }

/-- Chainable `GenOK` transport across `ExtCode.sumInl O₂ E₁` from any `GenOK` family on `E₁`. -/
theorem compileExpr_sumInl_genOK {S : Sig} {O₁ O₂ : Ops S} {P₁ : O₁.Op → Prop}
    {w B : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    (E₁ : ExtCode O₁)
    (hExpr₁ : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e₁ : Expr O₁ Γ' t'), ExprOps P₁ e₁ →
      GenOK w M enc B (compileExpr w E₁ e₁) (exprLen E₁ e₁) (exprReq E₁ e₁) (exprExtra E₁ e₁) e₁)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr (Ops.sum O₁ O₂) Γ t)
    (he : ExprOps (Sum.elim P₁ (fun _ => False)) e) :
    GenOK w M enc B (compileExpr w (ExtCode.sumInl O₂ E₁) e)
      (exprLen (ExtCode.sumInl O₂ E₁) e) (exprReq (ExtCode.sumInl O₂ E₁) e)
      (exprExtra (ExtCode.sumInl O₂ E₁) e) e := by
  have hinl : ExprOps IsInlOp e := exprOps_isInlOp_of_sumElim e he
  have he₁ : ExprOps P₁ (exprUnInl e hinl) := exprOps_exprUnInl e hinl he
  obtain ⟨hl, time, hb, hok⟩ := hExpr₁ _ he₁
  rw [compileExpr_sumInl_eq w E₁ e hinl, exprLen_sumInl_eq E₁ e hinl,
    exprReq_sumInl_eq E₁ e hinl]
  refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk ρ hb' ι spec _ _ => ?_⟩
  · rw [exprExtra_sumInl_eq E₁ e hinl ρ, ← exprUnInl_cost e hinl]
    exact hb ρ
  · obtain ⟨g, hg⟩ := hok p offs dst room o hr hblk ρ hb' (spec := spec)
    refine ⟨g, hg.mono
      (fun c ⟨hpc, hfp, hfw⟩ => ⟨hpc, hfp, (exprFitsW_exprUnInl e hinl ρ).2 hfw⟩)
      (fun c c' _ hp => ?_) le_rfl⟩
    rw [exprUnInl_eval e hinl ρ] at hp
    exact hp

/-- 4-layer `GenOK` transport from `E₀` on `atomicPureOps` to `sessLiftExtCode … E₀`. -/
theorem compileExpr_sessLiftExtCode_genOK {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {P₀ : AtomicPureOp → Prop} {w B : ℕ} {M : RAMMacros}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    (E₀ : ExtCode (atomicPureOps ℓ Pt))
    (hExpr₀ : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (e₀ : Expr (atomicPureOps ℓ Pt) Γ' t'), ExprOps P₀ e₀ →
        GenOK w M enc B (compileExpr w E₀ e₀) (exprLen E₀ e₀) (exprReq E₀ e₀) (exprExtra E₀ e₀) e₀)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : ExprOps (sessLiftOpPred P₀) e) :
    GenOK w M enc B
      (compileExpr w (sessLiftExtCode ℓ Pt C K Dh encPt encT decT lam E₀) e)
      (exprLen (sessLiftExtCode ℓ Pt C K Dh encPt encT decT lam E₀) e)
      (exprReq (sessLiftExtCode ℓ Pt C K Dh encPt encT decT lam E₀) e)
      (exprExtra (sessLiftExtCode ℓ Pt C K Dh encPt encT decT lam E₀) e) e :=
  compileExpr_sumInl_genOK _
    (fun _ h3 => compileExpr_sumInl_genOK _
      (fun _ h2 => compileExpr_sumInl_genOK _
        (fun _ h1 => compileExpr_sumInl_genOK E₀ hExpr₀ _ h1) _ h2) _ h3)
    e he

/-- Closed `GenOK` for `sessPureExtCode` on all `compMFOpB` pure ops at `aEnc ℓ Pt`. -/
theorem compileExpr_sessPureExtCode_ok {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {w B : ℕ} {M : RAMMacros} (hw64 : 64 ≤ w) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : ExprOps (sessLiftOpPred (fun o => compMFOpB o = true)) e) :
    GenOK w M (aEnc ℓ Pt) B
      (compileExpr w (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) e)
      (exprLen (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) e)
      (exprReq (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) e)
      (exprExtra (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) e) e := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact compileExpr_sessLiftExtCode_genOK (compEMF ℓ Pt w)
    (fun e₀ he₀ =>
      compileExpr_okOn (compEMF ℓ Pt w) (compEMF_extOKOn_opB ℓ Pt w B hw64 hB M) hB hw e₀ he₀)
    e he

/-- `compileComp` correctness from a direct per-expression `GenOK` hypothesis `hExpr` plus
`SampCodeOK`, `QueryCodeOKOn U`, and `CompMapCfmOK`. -/
theorem asmCompileComp_of_exprGen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {P : O.Op → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode) (U : I.Tag → Prop)
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'), ExprOps P e →
      GenOK w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e)
    (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O) w M enc A B U qc)
    (hmc : CompMapCfmOK (O := O) w M enc A B mc)
    (hB : 28 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hO : CompOps P cm) (hU : QueriesIn U cm) :
    GenOKC w M enc A B (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm) X cm := by
  revert hO hU
  induction hX with
  | ret e X h =>
    intro hO _
    obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
    refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
      CompOKG_ret e (ok p offs dst room o hr hblk)⟩
    have := hb ρ; have := h ρ
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
    omega
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro hO hU
    exact genC_bind c k (ihc hO.1 hU.1) (ihk hO.2 hU.2) h (by omega)
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    intro hO hU
    exact (genC_ite b c d (hExpr b hO.1) (ihc hO.2.1 hU.1) (ihd hO.2.2 hU.2) (by omega)).mono_X h
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    intro hO hU
    exact (genC_caseOpt e n s (hExpr e hO.1) (ihn hO.2.1 hU.1) (ihs hO.2.2 hU.2)
      (by omega)).mono_X h
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    intro hO hU
    exact (genC_caseSum e l r (hExpr e hO.1) (ihl hO.2.1 hU.1) (ihr hO.2.2 hU.2)
      (by omega)).mono_X h
  | sample s e X h =>
    intro hO _
    exact (genC_sample s e hsc (hExpr e hO)).mono_X h
  | query g e X h =>
    intro hO hU
    exact (genC_queryAt g e (hqc g hU) (hExpr e hO)).mono_X h
  | iter n e body Xb Y X _ hY h ihb =>
    intro hO hU
    exact (genC_iter n e body Y (hExpr e hO.1) (ihb hO.2 hU) hY (by omega)).mono_X h
  | findM K l p Xp X _ h ihp =>
    intro hO hU
    exact (genC_findM K l p (hExpr l hO.1) (ihp hO.2 hU) (by omega)).mono_X h
  | anyM K l p Xp X _ h ihp =>
    intro hO hU
    exact (genC_anyM K l p (hExpr l hO.1) (ihp hO.2 hU) (by omega)).mono_X h
  | mapM K l f Xf X _ h ihf =>
    intro hO hU
    exact (hmc.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hO.2 hU)).mono_X h
  | consumeFirstM K l p mk Xp X _ h ihp =>
    intro hO hU
    exact (hmc.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2.1 hU)
      (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f Xf Y X _ hY h ihf =>
    intro hO hU
    exact (genC_foldM K l z f Y (hExpr l hO.1) (hExpr z hO.2.1) (ihf hO.2.2 hU) hY
      (by omega)).mono_X h

/-- `RedGenOK1` from a direct per-expression `GenOK` hypothesis `hExpr`. -/
theorem gen_of_exprGen_asmOn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {P : O.Op → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode) (U : I.Tag → Prop)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'), ExprOps P e →
      GenOK w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e)
    (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O) w M enc A B U qc)
    (hmc : CompMapCfmOK (O := O) w M enc A B mc)
    (hO : RedOps P R) (hU : RedQueriesIn U R) (hB : 28 ≤ B) :
    RedGenOK1 B w M enc A E (asmExtCodeC sc qc mc) R where
  init hX := asmCompileComp_of_exprGen E sc qc mc U hExpr hsc hqc hmc hB hX hO.1 hU.init
  handle hX := asmCompileComp_of_exprGen E sc qc mc U hExpr hsc hqc hmc hB hX hO.2.1 hU.handle
  finish hX := asmCompileComp_of_exprGen E sc qc mc U hExpr hsc hqc hmc hB hX hO.2.2 hU.finish

end SessExtCode

/-! ## 3. Bit-exact native phase codecs (`initPCN`, `handlePCN`, `finishPCN`, `nativeRC`) -/

section NativePhaseCodec

theorem regLen_eq_regQ : regLen = regQ := rfl

theorem regLen_ge13 : 13 ≤ regLen.val := regQ_ge13

theorem keep_regSt : ∀ i : Fin numRegs, i = regSt →
    ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧ i ≠ rR ∧ i ≠ regX := by
  rintro _ rfl
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Phase deserializer block around `sLayPtDesCode`: runs `desPrologue` (`regC := 1; regT := mem[0]`),
zeros `regQ` (`[.const regQ 0]`), and runs `sLayPtDesCode` (`4 + sLayPtDesLen` instructions). -/
@[expose] def sLayPtPhaseDesCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat) :
    List (RAMInstr numRegs) :=
  desPrologue ++ ([.const regQ 0] ++ sLayPtDesCode (ℓ := ℓ) (Pt := Pt) w hw t h (o + 4))

@[expose] def sLayPtPhaseDesLen (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) : Nat :=
  3 + (1 + sLayPtDesLen (ℓ := ℓ) (Pt := Pt) w hw t h)

theorem sLayPtPhaseDesCode_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat) :
    (sLayPtPhaseDesCode ℓ Pt w hw t h o).length = sLayPtPhaseDesLen ℓ Pt w hw t h := by
  simp [sLayPtPhaseDesCode, sLayPtPhaseDesLen, desPrologue, sLayPtDesCode_length]; omega

/-- `sLayPtDesCode` meets `DesFOKN` keeping `regSt`. -/
theorem sLayPt_desFOKN_keepSt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    (hno : layNoNatTag (sLayPt ℓ Pt t (adm_noTbl t ha)) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (hc : BlockAt p o (sLayPtDesCode w hw t (adm_noTbl t ha) o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtDesLen w hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regSt) t (ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
        Fits w bs.length) :=
  ndes_desFOKN' (sLayPt ℓ Pt t (adm_noTbl t ha)) (sLayPt_layW w t (adm_noTbl t ha)) hw M p o hb
    regC regQ regT regX (· = regSt) _ nwRegs_regC_regQ regX_ne_regHp keep_regSt
    (fun _ v ⟨hbs, hf⟩ =>
      ⟨hbs, sLayPt_layOK hPt t (adm_noTbl t ha) ha v,
       valFitsW_of_layNoNatTag (sLayPt ℓ Pt t (adm_noTbl t ha)) hno v (hbs ▸ hf)⟩) hc

/-- Prepending `[.const regQ 0]` turns a `DesFOKN` block into `Codec.DesFOK` at `pre = []`. -/
theorem desFOK_of_constZero_desFOKN {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (_hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len hb : Nat} {Keep : Fin numRegs → Prop}
    {t : Ty S} {tD : Nat → Nat} {In : List Bool → t.denote → Prop}
    (h0 : BlockAt p o [.const regQ 0])
    (hN : DesFOKN (spec := spec) w M enc p (o + 1) len hb regC regQ regT regX Keep t tD In)
    (hKeepQ : ¬ Keep regQ) :
    DesFOK (spec := spec) w M enc p o (1 + len) hb regC regT regX Keep t
      (fun n => 1 + tD n) In := by
  intro bs v hin
  obtain ⟨g, hg⟩ := hN [] bs v hin
  have hf0 : Fits w 0 := Nat.two_pow_pos w
  have hZ := block_mono (straight_spec (spec := spec) w M p [.const regQ 0] o h0)
    (Pre' := DesFPre w hb regC regT (1 + tD bs.length) bs)
    (Post' := fun c c1 => c1 = execs [.const regQ 0] c ∧
      DesFPre w hb regC regT (1 + tD bs.length) bs c)
    (fun _ _ _ => by simp [SafeAll, Safe, hf0])
    (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl
  refine ⟨_, block_mono (det_seq hZ hg ?_) (fun _ _ h => h) ?_ le_rfl⟩
  · rintro c - ⟨hLen, hW, hInp, h0hb, hhb, hFit⟩ - -
    have hHp : (execs [.const regQ 0] c).data.regs regHp = c.data.regs regHp := by
      simp [execs, exec, show regHp ≠ regQ by decide]
    refine ⟨by simp [execs, exec], ?_, ?_, ?_, h0hb, ?_, fits_mono (by omega) hFit⟩
    · simpa [execs, exec, show regT ≠ regQ by decide] using hLen
    · simpa [execs, exec, show regC ≠ regQ by decide] using hW
    · simpa [execs, exec, show regC ≠ regQ by decide, show regHp ≠ regQ by decide] using hInp
    · simpa [execs, exec, show regHp ≠ regQ by decide] using hhb
  · rintro c c'' - - - ⟨⟨-, -⟩, rfl, hR, hle, hle', hbelow, hq, hK⟩
    have hHp : (execs [.const regQ 0] c).data.regs regHp = c.data.regs regHp := by
      simp [execs, exec, show regHp ≠ regQ by decide]
    rw [hHp] at hle hle' hbelow
    refine ⟨hR, by omega, by dsimp only; omega, fun a ha => ?_, hq, fun i hi => ?_⟩
    · rw [hbelow a ha]; rfl
    · rw [hK i hi]
      have hne : i ≠ regQ := fun h => hKeepQ (h ▸ hi)
      simp [execs, exec, hne]

/-- **Closed `Phase.DesOK` for `sLayPtPhaseDesCode`** on any `adm` + `layNoNatTag` type. -/
theorem sLayPt_phaseDesOK_of_fits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    (hno : layNoNatTag (sLayPt ℓ Pt t (adm_noTbl t ha)) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T : Nat)
    (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
      Fits w bs.length ∧
      4 + ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w bs.length ≤ T)
    (hT3 : 3 ≤ T)
    (hc : BlockAt p o (sLayPtPhaseDesCode ℓ Pt w hw t (adm_noTbl t ha) o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtPhaseDesLen ℓ Pt w hw t (adm_noTbl t ha))
      HB T t In := by
  have hpro : BlockAt p o desPrologue := hc.left
  have hrest : BlockAt p (o + 3)
      ([.const regQ 0] ++ sLayPtDesCode w hw t (adm_noTbl t ha) (o + 4)) := by
    simpa [desPrologue] using hc.right
  have h0 : BlockAt p (o + 3) [.const regQ 0] := hrest.left
  have hD : BlockAt p (o + 4) (sLayPtDesCode w hw t (adm_noTbl t ha) (o + 4)) := by
    simpa [Nat.add_assoc] using hrest.right
  have hFOKN := sLayPt_desFOKN_keepSt (spec := spec) hw hPt t ha hno M p (o + 4) HB hD
  have hFOK := desFOK_of_constZero_desFOKN hw h0 hFOKN (by decide)
  have hDOK := DesFOK.toDesOK (tD := fun n => 1 + ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w n)
    (T := T - 3) hpro
    (fun bs v hin => hFOK bs v ⟨(hIn bs v hin).1, (hIn bs v hin).2.1⟩)
    rfl (fun bs v hin => by have := (hIn bs v hin).2.2; omega)
  simpa [sLayPtPhaseDesLen, show 3 + (T - 3) = T by omega] using hDOK

/-- Bit-exact handle `PhaseCode` (omits `serPostCode w`; `cc.ser` leaves exact bit length in
`regLen`). -/
@[expose] def handlePCN {S : Sig} (cc : CodecCode S) (FB dst room xMax lB : Nat)
    (Qt Rt : Ty S) : PhaseCode where
  pre := cc.des Qt 0 ++ stStoreCode FB
  suf := pairLoadCode dst ++ (serPreCode ++ cc.ser Rt (cc.desLen Qt + 5 + lB + 7 + 2))
  ptr := regOut
  len := regLen
  offs := [0, 1]
  dst := dst
  room := room
  tPre := cc.tD + 5
  tSuf := 7 + (2 + cc.tS)
  xMax := xMax

/-- Bit-exact finish `PhaseCode`. -/
@[expose] def finishPCN {S : Sig} (cc : CodecCode S) (FB dst room xMax lB : Nat)
    (Bt Ot : Ty S) : PhaseCode where
  pre := cc.des Bt 0 ++ stStoreCode FB
  suf := finLoadCode dst ++ (serPreCode ++ cc.ser Ot (cc.desLen Bt + 5 + lB + 3 + 2))
  ptr := regOut
  len := regLen
  offs := [0, 1]
  dst := dst
  room := room
  tPre := cc.tD + 5
  tSuf := 3 + (2 + cc.tS)
  xMax := xMax

/-- Bit-exact init `PhaseCode`. -/
@[expose] def initPCN {S : Sig} (cc : CodecCode S) (FB HB dst room xMax lB : Nat)
    (Xt At : Ty S) : PhaseCode where
  pre := [.const regHp HB] ++ (cc.des Xt 1 ++ stStoreCode FB)
  suf := pairLoadCode dst ++ (serPreCode ++ cc.ser At (1 + cc.desLen Xt + 5 + lB + 7 + 2))
  ptr := regOut
  len := regLen
  offs := [1]
  dst := dst
  room := room
  tPre := 1 + (cc.tD + 5)
  tSuf := 7 + (2 + cc.tS)
  xMax := xMax

/-- Bit-exact `RedCode` built from `initPCN`, `handlePCN`, and `finishPCN`. -/
@[expose] def nativeRC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S)
    (FB HB dst xI xS xF : Nat) : RedCode where
  init := initPCN cc FB HB dst (compReq E EC R.init) xI (compLen E EC R.init) rIn aIn
  step := handlePCN cc FB dst (compReq E EC R.handle) xS (compLen E EC R.handle) Cd.Q Cd.R
  fin := finishPCN cc FB dst (compReq E EC R.finish) xF (compLen E EC R.finish) aOut out

/-- Native bit-exact serializer entry (`serPreCode` already copied `hp` into `regOut` and `regC`;
also exposes `mem` for query-dispatched `handle` serializers reading `mem (FB + 1)`). -/
@[expose] def SerNatPre {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (HB Hmax tS : Nat) (t : Ty S) (v : t.denote) (Extra : RAMCfg numRegs → Prop)
    (c : RAMCfg numRegs) : Prop :=
  Repr w enc HB (c.data.regs regHp) c.data.mem t v (c.data.regs regX) ∧
  c.data.regs regOut = c.data.regs regHp ∧
  c.data.regs regC = c.data.regs regHp ∧
  HB ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hmax ∧
  Fits w (Hmax + tS) ∧ Extra c

/-- Native bit-exact serializer exit: `haltOut w regOut regLen c'` satisfies `Out`, its packed words
fit a word and take `≤ hw` words, and `regHp`, `regFp`, `regSt`, and `mem` below `hp` persist. -/
@[expose] def SerNatPost {S : Sig} (w hw : Nat) {t : Ty S}
    (Out : List Bool → t.denote → Prop) (v : t.denote) (c c' : RAMCfg numRegs) : Prop :=
  Out (haltOut w regOut regLen c') v ∧
  Fits w (c'.data.regs regOut + wordsFor w (c'.data.regs regLen)) ∧
  wordsFor w (c'.data.regs regLen) ≤ hw ∧
  c'.data.regs regHp = c.data.regs regHp ∧
  c'.data.regs regFp = c.data.regs regFp ∧
  c'.data.regs regSt = c.data.regs regSt ∧
  ∀ a, a < c.data.regs regHp → c'.data.mem a = c.data.mem a

/-- Guarded native bit-exact phase serializer contract at `[o, o + len)` (immediately after
`serPreCode`, right before `halt regOut regLen`). -/
@[expose] def SerNatOKP {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len HB Hmax tS : Nat) (t : Ty S)
    (P : t.denote → Prop) (Extra : RAMCfg numRegs → Prop)
    (Out : List Bool → t.denote → Prop) : Prop :=
  ∃ tS' hw : Nat, tS' + hw ≤ tS ∧
    ∀ v : t.denote, P v → ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o len (SerNatPre w enc HB Hmax tS t v Extra)
        (SerNatPost w hw Out v) tS' (fun c => pure (some (g c)))

/-- **`nwSerCode S0 regX` (`S0 : NSerI w enc regLen t []`) meets `SerNatOKP` with exact bit output
`bs = S0.bits v`** whenever `2 * (5 + S0.time v + 5) ≤ tS` on `P`. -/
theorem serNatOKP_of_nwSerCode {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (S0 : NSerI w enc regLen t [])
    {p : RAMProgram numRegs} {o HB Hmax tS : Nat}
    {P : t.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v → 2 * (5 + S0.time v + 5) ≤ tS)
    (hc : BlockAt p o (nwSerCode S0 regX o)) :
    SerNatOKP (spec := spec) w M enc p o (5 + S0.len + 5) HB Hmax tS t P Extra
      (fun bs v => bs = S0.bits v) := by
  have hFOK := nwSer_serFOK (spec := spec) hw regLen_ge13 S0 M p o HB regX hc
  refine ⟨tS / 2, tS / 2, by omega, fun v hvP => ?_⟩
  obtain ⟨g, hg⟩ := hFOK v
  have hvB : 5 + S0.time v + 5 ≤ tS / 2 := by have := htS v hvP; omega
  refine ⟨g, hg.mono ?_ ?_ hvB⟩
  · rintro c ⟨hpc, hR, -, hC, -, hHmax, hFit, -⟩
    exact ⟨hpc, hR, by omega, fits_mono (by dsimp only; omega) hFit⟩
  · rintro c c' ⟨_, -, hOut, hC, -, hHmax, hFit, -⟩
      ⟨hpc', ws, ⟨hws, hlen⟩, hwlen, hmem, _, hHp, _, hK⟩
    have hKOut : c'.data.regs regOut = c.data.regs regOut :=
      hK regOut (regLen_eq_regQ ▸ serKeepN_regOut_regQ)
    have hKFp : c'.data.regs regFp = c.data.regs regFp :=
      hK regFp (regLen_eq_regQ ▸ serKeepN_regFp_regQ)
    have hKSt : c'.data.regs regSt = c.data.regs regSt :=
      hK regSt (regLen_eq_regQ ▸ serKeepN_regSt_regQ)
    subst hws
    have hpkLen : (packBits w (S0.bits v)).length = wordsFor w (S0.bits v).length :=
      packBits_length hw (S0.bits v)
    dsimp only at hwlen
    rw [hpkLen] at hwlen
    refine ⟨hpc', ?_, ?_, ?_, hHp, hKFp, hKSt, fun a ha => ?_⟩
    · simp only [haltOut]
      rw [hmem, hKOut, hOut, hC, hlen]
      exact unpackWords_writeWords_packBits hw c.data.mem (c.data.regs regHp) (S0.bits v)
    · rw [hKOut, hOut, hlen]
      exact fits_mono (by omega) hFit
    · rw [hlen]
      omega
    · rw [hmem, hC, writeWords_below c.data.mem _ _ ha]

/-- **Closed `SerNatOKP` for `flatSer` on any `tyFlat` Session type**, emitting exact
`(t.bitCodec _).encode v` bits. -/
theorem serNatOKP_of_flatSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros}
    (t : Ty (atomicSig ℓ Pt)) (hf : tyFlat t = true)
    {p : RAMProgram numRegs} {o HB Hmax tS : Nat}
    {P : t.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v →
      2 * (5 + (48 * ((t.bitCodec (tyFlat_noTbl t hf)).encode v).length +
        flatTimeConst t []) + 5) ≤ tS)
    (hc : BlockAt p o
      (nwSerCode (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t hf []) regX o)) :
    SerNatOKP (spec := spec) w M (aEnc ℓ Pt) p o
      (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t hf []).len + 5)
      HB Hmax tS t P Extra
      (fun bs v => bs = (t.bitCodec (tyFlat_noTbl t hf)).encode v) := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  have h := serNatOKP_of_nwSerCode (spec := spec) (M := M) (Extra := Extra) hw
    (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t hf [])
    (P := P) (tS := tS) (HB := HB) (Hmax := Hmax)
    (fun v hv => by
      have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t hf [] v
      rw [flatSer_bits] at ht
      have hb := htS v hv
      omega) hc
  simpa only [flatSer_bits] using h

/-- Shared serialize-and-halt suffix `serPreCode ++ ser` (without `serPostCode w`). -/
theorem serHaltNat_spec {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o lS HB Hmax tS : Nat) (t : Ty S)
    (P : t.denote → Prop) (Extra : RAMCfg numRegs → Prop)
    (hExtra : ∀ c, Extra c → Extra (execs serPreCode c))
    (Out : List Bool → t.denote → Prop)
    (hpre : BlockAt p o serPreCode)
    (hser : SerNatOKP (spec := spec) w M enc p (o + 2) lS HB Hmax tS t P Extra Out) :
    ∃ (tSH hw' : Nat) (g : RAMCfg numRegs → RAMCfg numRegs),
      tSH + hw' ≤ 2 + tS ∧
      BlockSpec (spec := spec) w M p o (2 + lS)
        (fun c => ∃ v, P v ∧ Repr w enc HB (c.data.regs regHp) c.data.mem t v (c.data.regs regX) ∧
          HB ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hmax ∧ Fits w (Hmax + tS) ∧ Extra c)
        (fun c c' => ∀ v, P v →
          Repr w enc HB (c.data.regs regHp) c.data.mem t v (c.data.regs regX) →
          HB ≤ c.data.regs regHp → c.data.regs regHp ≤ Hmax → Fits w (Hmax + tS) → Extra c →
          SerNatPost w hw' Out v c c')
        tSH (fun c => pure (some (g c))) := by
  obtain ⟨tS', hw', hsum, hser⟩ := hser
  let PreV : { v : t.denote // P v } → RAMCfg numRegs → Prop := fun vp c =>
    Repr w enc HB (c.data.regs regHp) c.data.mem t vp.1 (c.data.regs regX) ∧
      HB ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hmax ∧ Fits w (Hmax + tS) ∧ Extra c
  have hsub : ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o (2 + lS)
        (fun c => ∃ vp : { v : t.denote // P v }, PreV vp c)
        (fun c c' => ∀ vp : { v : t.denote // P v }, PreV vp c → SerNatPost w hw' Out vp.1 c c')
        (2 + tS') (fun c => pure (some (g c))) := by
    refine blockSpec_choose (spec := spec) (V := { v : t.denote // P v }) (fun ⟨v, hvP⟩ => ?_)
    obtain ⟨gS, hS⟩ := hser v hvP
    have h1 := straight_spec (spec := spec) w M p serPreCode o hpre
    have h1' : BlockSpec (spec := spec) w M p o 2 (PreV ⟨v, hvP⟩)
        (fun c c' => c' = execs serPreCode c) 2
        (fun c => pure (some (execs serPreCode c))) :=
      block_mono h1 (fun c _ _ => serPreCode_safe w c) (fun _ _ _ _ _ h => h) le_rfl
    have h12 := det_seq h1' hS (by
      rintro c - ⟨hr, hb, hH, hF, hEx⟩ - -
      obtain ⟨e1, e2, e3, _, _, e6, e7⟩ := serPreCode_exec c
      refine ⟨?_, by rw [e1, e3], by rw [e2, e3], by rw [e3]; exact hb, by rw [e3]; exact hH, hF,
        hExtra c hEx⟩
      rw [e3, e6, e7]; exact hr)
    refine ⟨_, block_mono h12 (fun _ _ h => h) ?_ le_rfl⟩
    rintro c c'' - _ - ⟨-, -, hOut, hFit, hWords, hHp, hFp, hSt, hMem⟩
    obtain ⟨_, _, e3, e4, e5, _, e7⟩ := serPreCode_exec c
    refine ⟨hOut, hFit, hWords, hHp.trans e3, hFp.trans e4, hSt.trans e5, fun a ha => ?_⟩
    rw [hMem a (by rw [e3]; exact ha), e7]
  obtain ⟨g, hg⟩ := hsub
  exact ⟨2 + tS', hw', g, by omega,
    block_mono hg (fun _ _ ⟨v, hvP, hR⟩ => ⟨⟨v, hvP⟩, hR⟩)
      (fun _ _ _ _ _ hp v hvP h1 h2 h3 h4 h5 => hp ⟨v, hvP⟩ ⟨h1, h2, h3, h4, h5⟩) le_rfl⟩

private theorem blockAt_phase7 {P des st body ld pre ser hlt : List (RAMInstr numRegs)}
    {o lD lB : Nat} (lLd : Nat)
    (h0 : BlockAt P o (des ++ (st ++ (body ++ (ld ++ (pre ++ (ser ++ hlt)))))))
    (hD : des.length = lD) (hSt : st.length = 5) (hB : body.length = lB)
    (hLd : ld.length = lLd) (hPre : pre.length = 2) :
    BlockAt P o des ∧ BlockAt P (o + lD) st ∧ BlockAt P (o + lD + 5 + lB) ld ∧
    BlockAt P (o + lD + 5 + lB + lLd) pre ∧ BlockAt P (o + lD + 5 + lB + lLd + 2) ser := by
  have h1 := blockAt_cons_right h0 (o' := o + lD) (by omega)
  have h2 := blockAt_cons_right h1 (o' := o + lD + 5) (by omega)
  have h3 := blockAt_cons_right h2 (o' := o + lD + 5 + lB) (by omega)
  have h4 := blockAt_cons_right h3 (o' := o + lD + 5 + lB + lLd) (by omega)
  have h5 := blockAt_cons_right h4 (o' := o + lD + 5 + lB + lLd + 2) (by omega)
  exact ⟨h0.left, h1.left, h3.left, h4.left, h5.left⟩

private theorem desStep_framePre {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {P : RAMProgram numRegs} {lD FB HB dst room tD tB Hm : Nat} {σ InT : Ty S}
    {InD : List Bool → InT.denote → Prop} {snap : RAMSnapshot numRegs} {s : σ.denote}
    {bs : List Bool} {x : InT.denote}
    (hdst : 2 ≤ dst) (hHB0 : 0 < HB) (hFB : FB + dst + room ≤ HB)
    (hFm : Fits w Hm) (hWH : Fits w (Hm + 0))
    (hinv1 : HB ≤ snap.data.regs regHp) (hinv2 : snap.data.regs regHp + tD + tB ≤ Hm)
    (hinv3 : Repr w enc HB (snap.data.regs regHp) snap.data.mem σ s (snap.data.regs regSt))
    (hin : InOK w HB bs) (hx : InD bs x)
    (hDes : DesOK (spec := wireSpec I) w M enc P 0 lD HB tD InT InD)
    (hst : BlockAt P lD (stStoreCode FB)) :
    ∃ (gD : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := wireSpec I) w M P 0 (lD + 5) (fun c => c = loadCfg w snap bs) (fun _ _ => True)
        (tD + 5) (fun c => pure (some (execs (stStoreCode FB) (gD c)))) ∧
      FramePre w enc (.cons s (.cons x .nil) : Env [σ, InT]) [0, 1] HB dst room tB
        (execs (stStoreCode FB) (gD (loadCfg w snap bs))) ∧
      (execs (stStoreCode FB) (gD (loadCfg w snap bs))).data.regs regFp = FB ∧
      (execs (stStoreCode FB) (gD (loadCfg w snap bs))).data.regs regHp = (gD (loadCfg w snap bs)).data.regs regHp ∧
      HB ≤ (gD (loadCfg w snap bs)).data.regs regHp ∧
      (gD (loadCfg w snap bs)).data.regs regHp ≤ snap.data.regs regHp + tD ∧
      Repr w enc HB ((gD (loadCfg w snap bs)).data.regs regHp)
        (execs (stStoreCode FB) (gD (loadCfg w snap bs))).data.mem InT x
        ((execs (stStoreCode FB) (gD (loadCfg w snap bs))).data.mem (FB + 1)) := by
  set c0 := loadCfg w snap bs
  have hhp0 : c0.data.regs regHp = snap.data.regs regHp := rfl
  obtain ⟨gD, hD⟩ := hDes bs x hx
  have hP := desStore_spec w M enc P 0 lD FB HB tD InT bs x (by simpa using hD)
    (by simpa using hst) (fits_mono (by omega) hFm)
  have hDpre : DesPre w HB tD bs c0 :=
    ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, fits_mono (by omega) hWH⟩
  obtain ⟨_, hPpost, -⟩ := det_post hP (c := c0) rfl hDpre
  set cD := gD c0; set c1 := execs (stStoreCode FB) cD
  obtain ⟨f1, f2, f3, f4, _, f6, f7, f8⟩ := desStore_facts w enc FB HB tD InT x c0 hPpost (by omega)
  have hagree : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := fun a ha1 ha2 => by
    rw [f8 a (by omega) (by omega) (by omega)]; exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  have hs : Repr w enc HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
    rw [f6]; exact Repr_transfer w enc hagree (by omega) σ s _ hinv3
  refine ⟨gD, block_mono hP (fun c _ h => by subst h; exact hDpre) (fun _ _ _ _ _ _ => trivial) le_rfl,
    ?_, f1, f2, by change HB ≤ cD.data.regs regHp; omega,
    by change cD.data.regs regHp ≤ snap.data.regs regHp + tD; omega, f7⟩
  show FrameRepr w enc HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
      (.cons s (.cons x .nil)) [0, 1] ∧ (∀ o ∈ [0, 1], o < dst) ∧ 0 < HB ∧
    c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
    Fits w (c1.data.regs regHp + tB) ∧ EnvFitsW w enc (.cons s (.cons x .nil))
  rw [f1, f2]
  exact ⟨⟨hs, f7, trivial⟩, fun o ho => by simp at ho; omega, hHB0, by omega, by omega,
    fits_mono (by omega) hFm, ⟨Repr_valFitsW w enc _ _ _ σ s _ hs, Repr_valFitsW w enc _ _ _ InT x _ f7, trivial⟩⟩

private theorem pairLoad_fd {S : Sig} {w FB HB dst room tB Hm Hbound : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {A σ : Ty S} {c1 : RAMCfg numRegs}
    (hFm : Fits w Hm) (hFB : FB + dst + room ≤ HB)
    (hfp1 : c1.data.regs regFp = FB) (hhp1 : HB ≤ c1.data.regs regHp)
    (hbd : c1.data.regs regHp + tB ≤ Hbound) (hHle : Hbound ≤ Hm)
    (v : (A.prod σ).denote) (c' : RAMCfg numRegs)
    (hv : FrameDiscipline w enc (A.prod σ) HB dst room tB c1 v c') :
    c'.data.regs regFp = FB ∧ c'.data.regs regHp ≤ Hbound ∧
    SafeAll w (pairLoadCode dst) c' ∧
    Repr w enc HB ((execs (pairLoadCode dst) c').data.regs regHp)
      (execs (pairLoadCode dst) c').data.mem A v.1 ((execs (pairLoadCode dst) c').data.regs regX) ∧
    Repr w enc HB (c'.data.regs regHp) c'.data.mem σ v.2 ((execs (pairLoadCode dst) c').data.regs regSt) ∧
    HB ≤ c'.data.regs regHp := by
  obtain ⟨d1, d2, d3, d4, _⟩ := hv
  simp only [hfp1] at d1 d4
  obtain ⟨x1, x2, x2b, x3, x4⟩ := d4
  obtain ⟨e1, e2, e3, _, e5⟩ := pairLoadCode_exec dst c'
  exact ⟨d1, by omega,
    pairLoadCode_safe w dst c' (fits_mono (by omega) hFm) (by rw [d1]; exact fits_mono (by omega) hFm)
      (by rw [d1]; exact fits_mono (by omega) hFm),
    by rw [e1, e3, e5, d1]; exact x3, by rw [e2, d1]; exact x4, by omega⟩

/-- **Init codec obligation for `initPCN`.** -/
theorem desSerOK_initN {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (_hw : 0 < w) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (cc : CodecCode S) (FB HB dst room Δ qFuel xMax lB tB : Nat) {σ Xt At : Ty S}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → Xt.denote → Prop) (dec : List Bool → At.denote)
    (Out : List Bool → At.denote → Prop)
    (hWH : Fits w (Hmax HB Δ qFuel + cc.tS)) (hL : LayoutOK FB HB dst room)
    (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (phaseProg (initPCN cc FB HB dst room xMax lB Xt At) body) 1 (cc.desLen Xt) HB cc.tD Xt InD)
    (hser : SerNatOKP (spec := wireSpec I) w M enc
      (phaseProg (initPCN cc FB HB dst room xMax lB Xt At) body)
      (1 + cc.desLen Xt + 5 + lB + 7 + 2) (cc.serLen At) HB (Hmax HB Δ qFuel) cc.tS At
      (fun _ => True) (fun _ => True) Out)
    (hgA : ∀ bs r, Out bs r → dec bs = r)
    (bs : List Bool) (x : Xt.denote) (hin : InOK w HB bs) (hx : InD bs x) :
    DesSerOK I w M enc (initPCN cc FB HB dst room xMax lB Xt At)
      (phaseProg (initPCN cc FB HB dst room xMax lB Xt At) body) lB tB
      (RAMSnapshot.empty numRegs) bs (.prod At σ) (.cons x .nil : Env [Xt])
      id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : At.denote × σ.denote) =>
        dec p.1 = z.1 ∧ InvN w enc HB Δ qFuel σ qFuel p.2 z.2) := by
  set P := phaseProg (initPCN cc FB HB dst room xMax lB Xt At) body with hPdef
  set lD := cc.desLen Xt with hlD; set lS := cc.serLen At with hlS
  have h0 : BlockAt P 0 ([.const regHp HB] ++ (cc.des Xt 1 ++ (stStoreCode FB ++ (body ++
      (pairLoadCode dst ++ (serPreCode ++ (cc.ser At (1 + lD + 5 + lB + 7 + 2) ++
        [.halt regOut regLen]))))))) := by
    rw [hPdef]; simp only [phaseProg, initPCN, List.append_assoc]; exact blockAt_whole _
  have ⟨_, hst, hld, hpre, _⟩ := blockAt_phase7 7 (blockAt_cons_right h0 (o' := 1) (by simp))
    (cc.des_length Xt 1) rfl hlB rfl rfl
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  set Hm := Hmax HB Δ qFuel
  have hk3 : Δ ≤ (qFuel + 2) * Δ := Nat.le_mul_of_pos_left _ (by omega)
  have hFm : Fits w Hm := fits_mono (by dsimp only [Hm, Hmax]; omega) hWH
  have hload := ramLoad_eq w HB (RAMSnapshot.empty numRegs) bs hin (fits_mono (by dsimp only [Hm, Hmax]; omega) hFm)
  set c0 := loadCfg w (RAMSnapshot.empty numRegs) bs
  obtain ⟨gD, hD⟩ := hDes bs x hx
  have hDS := desStore_spec w M enc P 1 lD FB HB cc.tD Xt bs x (by simpa using hD)
    (by simpa using hst) (fits_mono (by dsimp only [Hm, Hmax]; omega) hFm)
  have hConst : BlockSpec (spec := wireSpec I) w M P 0 1 (fun c => c = c0)
      (fun c c' => c' = execs [.const regHp HB] c) 1 (fun c => pure (some (execs [.const regHp HB] c))) :=
    block_mono (straight_spec (spec := wireSpec I) w M P [.const regHp HB] 0 h0.left)
      (fun _ _ _ => ⟨fits_mono (by dsimp only [Hm, Hmax]; omega) hFm, trivial⟩) (fun _ _ _ _ _ h => h) le_rfl
  set cI := execs [.const regHp HB] c0
  have hA1 : cI.data.regs regHp = HB := by simp [cI, execs, exec, MainSecurity.RAMData.set, Function.update]
  have hDpre : DesPre w HB cc.tD bs cI :=
    ⟨fun i hi => by rw [show cI.data.mem = c0.data.mem by simp [cI, execs, exec, MainSecurity.RAMData.set]]; exact writeWords_input_lt _ bs w i hi,
      hin.2, hHB0, by omega, by rw [hA1]; exact fits_mono (by dsimp only [Hm, Hmax]; omega) hWH⟩
  have hPref := det_seq (o := 0) (la := 1) hConst hDS (by rintro c - rfl - -; exact hDpre)
  obtain ⟨_, hDSpost, -⟩ := det_post hDS (c := cI) (by simp [cI, c0, loadCfg, execs, exec]) hDpre
  set cD := gD cI; set c1 := execs (stStoreCode FB) cD
  obtain ⟨f1, f2, f3, f4, _, _, f7, _⟩ := desStore_facts w enc FB HB cc.tD Xt x cI hDSpost (by omega)
  have hframe : FramePre w enc (.cons x .nil : Env [Xt]) [1] HB dst room tB c1 := by
    show FrameRepr w enc HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons x .nil) [1] ∧ (∀ o ∈ [1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧ EnvFitsW w enc (.cons x .nil)
    rw [f1, f2]
    exact ⟨⟨f7, trivial⟩, fun o ho => by simp at ho; omega, hHB0, by omega, by omega,
      fits_mono (by dsimp only [Hm, Hmax]; omega) hFm, ⟨Repr_valFitsW w enc _ _ _ Xt x _ f7, trivial⟩⟩
  have hL1 : BlockSpec (spec := wireSpec I) w M P (1 + lD + 5 + lB) 7 _ _ 7 _ :=
    straight_spec (spec := wireSpec I) w M P (pairLoadCode dst) (1 + lD + 5 + lB) hld
  obtain ⟨tSH, hw', gH, hSH_le, hH⟩ := serHaltNat_spec (spec := wireSpec I) w M enc P
    (1 + lD + 5 + lB + 7) lS HB Hm cc.tS At (fun _ => True) (fun _ => True) (fun _ _ => trivial) Out hpre hser
  let FD : (At.prod σ).denote → RAMCfg numRegs → Prop := FrameDiscipline w enc (At.prod σ) HB dst room tB c1
  have hFD := pairLoad_fd (enc := enc) (A := At) (σ := σ) (c1 := c1) (tB := tB) (Hbound := HB + Δ) hFm hFB f1
    (by rw [f2]; omega) (by rw [f2]; omega) (by dsimp only [Hm, Hmax]; omega)
  have hSfx := det_seq (block_mono hL1 (Pre' := fun c => ∃ v, FD v c)
      (fun c _ h => (hFD h.choose c h.choose_spec).2.2.1) (fun _ _ _ _ _ h => h) le_rfl) hH (by
    rintro c - ⟨v, hv⟩ - -
    obtain ⟨_, hbound, -, hR1, -, hHB⟩ := hFD v c hv
    obtain ⟨_, _, e3, _, _⟩ := pairLoadCode_exec dst c
    exact ⟨v.1, trivial, hR1, by rw [e3]; exact hHB, by rw [e3]; dsimp only [Hm, Hmax]; omega, hWH, trivial⟩)
  have hpl : (initPCN cc FB HB dst room xMax lB Xt At).pre.length = 1 + (lD + 5) := by
    simp [initPCN, hlD, cc.des_length, stStoreCode]; omega
  have hsl : (initPCN cc FB HB dst room xMax lB Xt At).suf.length = 7 + (2 + lS) := by
    simp [initPCN, hlS, cc.ser_length, pairLoadCode, serPreCode]; omega
  refine ⟨c0, 1 + (cc.tD + 5), 7 + tSH, hw', fun c => execs (stStoreCode FB) (gD (execs [.const regHp HB] c)),
    fun c => gH (execs (pairLoadCode dst) c), HB, fun c => ∃ v, FD v c, hload, le_rfl,
    by simp [initPCN]; omega,
    by rw [hpl]; exact block_mono hPref (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl,
    hframe, by rw [hpl, hsl]; exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl, ?_⟩
  intro tm htm v c' hpc hv
  rw [hpl] at hpc
  have hv' : FD v c' := frameDiscipline_mono hv htm
  obtain ⟨_, hbound, -, hR1, hSt, hHB⟩ := hFD v c' hv'
  obtain ⟨_, _, e3, _, e5⟩ := pairLoadCode_exec dst c'
  obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv'⟩).2
  obtain ⟨o1, o2, o3, o4, _, o6, o7⟩ :=
    hHpost v.1 trivial hR1 (by rw [e3]; exact hHB) (by rw [e3]; dsimp only [Hm, Hmax]; omega) hWH trivial
  refine ⟨⟨v, hv'⟩, o2, o3, hgA _ v.1 o1, ?_⟩
  simp only [InvN, haltSnap]; rw [o4, e3, o6]
  exact ⟨hHB, by simp; omega, Repr_stable w enc (fun a _ ha => by rw [o7 a (by rw [e3]; exact ha), e5]) σ v.2 _ hSt⟩

/-- **Handle codec obligation (`DesSerOKG`) for `handlePCN`**, exposing `Repr ... Qt q (c.data.mem
(FB + 1))` to `hser` so query-dispatched response serializers (`smRT`) work out of the box. -/
theorem desSerOKG_handleN {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (cc : CodecCode S) (FB HB dst room Δ qFuel xMax lB tB : Nat) {σ Qt Rt : Ty S}
    (cm : Comp O I [σ, Qt] (.prod Rt σ))
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → Qt.denote → Prop) {β : Type} (rd : Rt.denote → β) (dec : List Bool → β)
    (P_out : Rt.denote → Prop) (Out : List Bool → Rt.denote → Prop)
    (hWH : Fits w (Hmax HB Δ qFuel + cc.tS)) (hL : LayoutOK FB HB dst room)
    (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (phaseProg (handlePCN cc FB dst room xMax lB Qt Rt) body) 0 (cc.desLen Qt) HB cc.tD Qt InD)
    (n : Nat) (hn : n < qFuel) (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : InvN w enc HB Δ qFuel σ (n + 1) snap s)
    (bs : List Bool) (q : Qt.denote) (hin : InOK w HB bs) (hq : InD bs q)
    (hPout : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons q .nil))), P_out v.1)
    (hser : SerNatOKP (spec := wireSpec I) w M enc
      (phaseProg (handlePCN cc FB dst room xMax lB Qt Rt) body)
      (cc.desLen Qt + 5 + lB + 7 + 2) (cc.serLen Rt) HB (Hmax HB Δ qFuel) cc.tS Rt P_out
      (fun c => Repr w enc HB (c.data.regs regHp) c.data.mem Qt q (c.data.mem (FB + 1))) Out)
    (hOut : ∀ bs' v, v ∈ gsupp I A (wireEval cm (.cons s (.cons q .nil))) →
      Out bs' v.1 → dec bs' = rd v.1) :
    DesSerOKG I w M enc A (handlePCN cc FB dst room xMax lB Qt Rt)
      (phaseProg (handlePCN cc FB dst room xMax lB Qt Rt) body) lB tB snap bs cm
      (.cons s (.cons q .nil) : Env [σ, Qt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Rt.denote × σ.denote) =>
        dec p.1 = rd v.1 ∧ InvN w enc HB Δ qFuel σ n p.2 v.2) := by
  set P := phaseProg (handlePCN cc FB dst room xMax lB Qt Rt) body with hPdef
  set lD := cc.desLen Qt with hlD; set lS := cc.serLen Rt with hlS
  have h0 : BlockAt P 0 (cc.des Qt 0 ++ (stStoreCode FB ++ (body ++ (pairLoadCode dst ++
      (serPreCode ++ (cc.ser Rt (lD + 5 + lB + 7 + 2) ++ [.halt regOut regLen])))))) := by
    rw [hPdef]; simp only [phaseProg, handlePCN, List.append_assoc]; exact blockAt_whole _
  have ⟨_, hst, hld, hpre, _⟩ := blockAt_phase7 7 h0 (cc.des_length Qt 0) rfl hlB rfl rfl
  simp only [Nat.zero_add] at hst hld hpre
  obtain ⟨hdst, hHB0, hFB⟩ := hL; obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := Hmax HB Δ qFuel
  have hFm : Fits w Hm := fits_mono (by omega) hWH
  have hk1 : (qFuel - (n + 1) + 1) * Δ + Δ = (qFuel - n + 1) * Δ := by rw [← Nat.succ_mul]; congr 1; omega
  have hk2 : (qFuel - n + 1) * Δ ≤ (qFuel + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  have hload := ramLoad_eq w HB snap bs hin (fits_mono (by dsimp only [Hm, Hmax]; omega) hFm)
  obtain ⟨gD, hP, hframe, f1, f2, f3, f4, f7⟩ :=
    desStep_framePre (I := I) (tB := tB) hdst hHB0 hFB hFm (fits_mono (by omega) hWH)
      hinv1 (by dsimp only [Hm, Hmax]; omega) hinv3 hin hq hDes hst
  set c0 := loadCfg w snap bs; set cD := gD c0; set c1 := execs (stStoreCode FB) cD
  have hL1 : BlockSpec (spec := wireSpec I) w M P (lD + 5 + lB) 7 _ _ 7 _ :=
    straight_spec (spec := wireSpec I) w M P (pairLoadCode dst) (lD + 5 + lB) hld
  obtain ⟨tSH, hw', gH, hSH_le, hH⟩ := serHaltNat_spec (spec := wireSpec I) w M enc P
    (lD + 5 + lB + 7) lS HB Hm cc.tS Rt P_out
    (fun c => Repr w enc HB (c.data.regs regHp) c.data.mem Qt q (c.data.mem (FB + 1)))
    (fun c hRc => by obtain ⟨_, _, e3, _, _, _, e7⟩ := serPreCode_exec c; rwa [e3, e7]) Out hpre hser
  let FDG : (Rt.prod σ).denote → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w enc (Rt.prod σ) HB dst room tB c1 v c' ∧
      v ∈ gsupp I A (wireEval cm (.cons s (.cons q .nil)))
  have hFD := pairLoad_fd (enc := enc) (A := Rt) (σ := σ) (c1 := c1) (tB := tB)
    (Hbound := HB + (qFuel - n + 1) * Δ) hFm hFB f1 (by rw [f2]; exact f3) (by rw [f2]; omega) (by dsimp only [Hm, Hmax]; omega)
  have hQrepr : ∀ v c', FrameDiscipline w enc (Rt.prod σ) HB dst room tB c1 v c' →
      Repr w enc HB ((execs (pairLoadCode dst) c').data.regs regHp)
        (execs (pairLoadCode dst) c').data.mem Qt q ((execs (pairLoadCode dst) c').data.mem (FB + 1)) := by
    intro v c' ⟨d1, d2, _, _, d5⟩
    obtain ⟨_, _, e3, _, e5⟩ := pairLoadCode_exec dst c'
    rw [f1] at d1; rw [f2] at d2 d5
    rw [e3, e5, d5 (FB + 1) (by omega) (Or.inl (by omega))]
    exact Repr_transfer w enc (fun a ha1 ha2 => d5 a ha2 (Or.inr (by omega))) d2 Qt q _ f7
  have hSfx := det_seq (block_mono hL1 (Pre' := fun c => ∃ v, FDG v c)
      (fun c _ h => (hFD h.choose c h.choose_spec.1).2.2.1) (fun _ _ _ _ _ h => h) le_rfl) hH (by
    rintro c - ⟨v, hvD, hvG⟩ - -
    obtain ⟨_, hbound, -, hR1, -, hHB⟩ := hFD v c hvD
    obtain ⟨_, _, e3, _, _⟩ := pairLoadCode_exec dst c
    exact ⟨v.1, hPout v hvG, hR1, by rw [e3]; exact hHB, by rw [e3]; dsimp only [Hm, Hmax]; omega, hWH, hQrepr v c hvD⟩)
  have hpl : (handlePCN cc FB dst room xMax lB Qt Rt).pre.length = lD + 5 := by
    simp [handlePCN, hlD, cc.des_length, stStoreCode]
  have hsl : (handlePCN cc FB dst room xMax lB Qt Rt).suf.length = 7 + (2 + lS) := by
    simp [handlePCN, hlS, cc.ser_length, pairLoadCode, serPreCode]; omega
  refine ⟨c0, cc.tD + 5, 7 + tSH, hw', fun c => execs (stStoreCode FB) (gD c),
    fun c => gH (execs (pairLoadCode dst) c), HB, fun c => ∃ v, FDG v c, hload, le_rfl,
    by simp [handlePCN]; omega, by rw [hpl]; exact hP, hframe,
    by rw [hpl, hsl]; exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl, ?_⟩
  intro tm htm v c' hpc hvD hvG
  rw [hpl] at hpc
  have hvD' := frameDiscipline_mono hvD htm; have hv' : FDG v c' := ⟨hvD', hvG⟩
  obtain ⟨_, hbound, -, hR1, hSt, hHB⟩ := hFD v c' hvD'
  obtain ⟨_, _, e3, _, e5⟩ := pairLoadCode_exec dst c'
  obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv'⟩).2
  obtain ⟨o1, o2, o3, o4, _, o6, o7⟩ :=
    hHpost v.1 (hPout v hvG) hR1 (by rw [e3]; exact hHB) (by rw [e3]; dsimp only [Hm, Hmax]; omega) hWH (hQrepr v c' hvD')
  refine ⟨⟨v, hv'⟩, o2, o3, hOut _ v hvG o1, ?_⟩
  simp only [InvN, haltSnap]; rw [o4, e3, o6]
  exact ⟨hHB, hbound, Repr_stable w enc (fun a _ ha => by rw [o7 a (by rw [e3]; exact ha), e5]) σ v.2 _ hSt⟩

/-- **Finish codec obligation (`DesSerOKG`) for `finishPCN`.** -/
theorem desSerOKG_finishN {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (cc : CodecCode S) (FB HB dst room Δ qFuel xMax lB tB : Nat) {σ Bt Ot : Ty S}
    (cm : Comp O I [σ, Bt] Ot)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → Bt.denote → Prop) (dec : List Bool → Ot.denote)
    (P_out : Ot.denote → Prop) (Out : List Bool → Ot.denote → Prop)
    (hWH : Fits w (Hmax HB Δ qFuel + cc.tS)) (hL : LayoutOK FB HB dst room)
    (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (phaseProg (finishPCN cc FB dst room xMax lB Bt Ot) body) 0 (cc.desLen Bt) HB cc.tD Bt InD)
    (n : Nat) (hn : n ≤ qFuel) (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : InvN w enc HB Δ qFuel σ n snap s)
    (bs : List Bool) (b : Bt.denote) (hin : InOK w HB bs) (hb : InD bs b)
    (hPout : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons b .nil))), P_out v)
    (hser : SerNatOKP (spec := wireSpec I) w M enc
      (phaseProg (finishPCN cc FB dst room xMax lB Bt Ot) body)
      (cc.desLen Bt + 5 + lB + 3 + 2) (cc.serLen Ot) HB (Hmax HB Δ qFuel) cc.tS Ot P_out
      (fun _ => True) Out)
    (hOut : ∀ bs' v, v ∈ gsupp I A (wireEval cm (.cons s (.cons b .nil))) →
      Out bs' v → dec bs' = v) :
    DesSerOKG I w M enc A (finishPCN cc FB dst room xMax lB Bt Ot)
      (phaseProg (finishPCN cc FB dst room xMax lB Bt Ot) body) lB tB snap bs cm
      (.cons s (.cons b .nil) : Env [σ, Bt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => dec p.1 = o) := by
  set P := phaseProg (finishPCN cc FB dst room xMax lB Bt Ot) body with hPdef
  set lD := cc.desLen Bt with hlD; set lS := cc.serLen Ot with hlS
  have h0 : BlockAt P 0 (cc.des Bt 0 ++ (stStoreCode FB ++ (body ++ (finLoadCode dst ++
      (serPreCode ++ (cc.ser Ot (lD + 5 + lB + 3 + 2) ++ [.halt regOut regLen])))))) := by
    rw [hPdef]; simp only [phaseProg, finishPCN, List.append_assoc]; exact blockAt_whole _
  have ⟨_, hst, hld, hpre, _⟩ := blockAt_phase7 3 h0 (cc.des_length Bt 0) rfl hlB rfl rfl
  simp only [Nat.zero_add] at hst hld hpre
  obtain ⟨hdst, hHB0, hFB⟩ := hL; obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := Hmax HB Δ qFuel
  have hFm : Fits w Hm := fits_mono (by omega) hWH
  have hk2 : (qFuel - n + 1) * Δ + Δ ≤ (qFuel + 2) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hload := ramLoad_eq w HB snap bs hin (fits_mono (by dsimp only [Hm, Hmax]; omega) hFm)
  obtain ⟨gD, hP, hframe, f1, f2, f3, f4, _⟩ :=
    desStep_framePre (I := I) (tB := tB) hdst hHB0 hFB hFm (fits_mono (by omega) hWH)
      hinv1 (by dsimp only [Hm, Hmax]; omega) hinv3 hin hb hDes hst
  set c0 := loadCfg w snap bs; set cD := gD c0; set c1 := execs (stStoreCode FB) cD
  have hL1 : BlockSpec (spec := wireSpec I) w M P (lD + 5 + lB) 3 _ _ 3 _ :=
    straight_spec (spec := wireSpec I) w M P (finLoadCode dst) (lD + 5 + lB) hld
  obtain ⟨tSH, hw', gH, hSH_le, hH⟩ := serHaltNat_spec (spec := wireSpec I) w M enc P
    (lD + 5 + lB + 3) lS HB Hm cc.tS Ot P_out (fun _ => True) (fun _ _ => trivial) Out hpre hser
  let FDG : Ot.denote → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w enc Ot HB dst room tB c1 v c' ∧ v ∈ gsupp I A (wireEval cm (.cons s (.cons b .nil)))
  have hFD : ∀ v c', FrameDiscipline w enc Ot HB dst room tB c1 v c' →
      SafeAll w (finLoadCode dst) c' ∧
      Repr w enc HB ((execs (finLoadCode dst) c').data.regs regHp)
        (execs (finLoadCode dst) c').data.mem Ot v ((execs (finLoadCode dst) c').data.regs regX) ∧
      HB ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ Hm := by
    intro v c' ⟨d1, d2, d3, d4, _⟩
    rw [f1] at d1; rw [f2] at d2 d3
    obtain ⟨e1, _, e3, _, e5⟩ := finLoadCode_exec dst c'
    exact ⟨finLoadCode_safe w dst c' (fits_mono (by dsimp only [Hm, Hmax]; omega) hFm)
        (by rw [d1]; exact fits_mono (by dsimp only [Hm, Hmax]; omega) hFm),
      by rw [e1, e3, e5, d1]; exact d4, by omega, by dsimp only [Hm, Hmax]; omega⟩
  have hSfx := det_seq (block_mono hL1 (Pre' := fun c => ∃ v, FDG v c)
      (fun c _ h => (hFD h.choose c h.choose_spec.1).1) (fun _ _ _ _ _ h => h) le_rfl) hH (by
    rintro c - ⟨v, hvD, hvG⟩ - -
    obtain ⟨-, hR1, hHB, hHm1⟩ := hFD v c hvD
    obtain ⟨_, _, e3, _, _⟩ := finLoadCode_exec dst c
    exact ⟨v, hPout v hvG, hR1, by rw [e3]; exact hHB, by rw [e3]; exact hHm1, hWH, trivial⟩)
  have hpl : (finishPCN cc FB dst room xMax lB Bt Ot).pre.length = lD + 5 := by
    simp [finishPCN, hlD, cc.des_length, stStoreCode]
  have hsl : (finishPCN cc FB dst room xMax lB Bt Ot).suf.length = 3 + (2 + lS) := by
    simp [finishPCN, hlS, cc.ser_length, finLoadCode, serPreCode]; omega
  refine ⟨c0, cc.tD + 5, 3 + tSH, hw', fun c => execs (stStoreCode FB) (gD c),
    fun c => gH (execs (finLoadCode dst) c), HB, fun c => ∃ v, FDG v c, hload, le_rfl,
    by simp [finishPCN]; omega, by rw [hpl]; exact hP, hframe,
    by rw [hpl, hsl]; exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl, ?_⟩
  intro tm htm v c' hpc hvD hvG
  rw [hpl] at hpc
  have hvD' := frameDiscipline_mono hvD htm; have hv' : FDG v c' := ⟨hvD', hvG⟩
  obtain ⟨-, hR1, hHB, hHm1⟩ := hFD v c' hvD'
  obtain ⟨_, _, e3, _, _⟩ := finLoadCode_exec dst c'
  obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv'⟩).2
  obtain ⟨o1, o2, o3, -, -, -, -⟩ :=
    hHpost v (hPout v hvG) hR1 (by rw [e3]; exact hHB) (by rw [e3]; exact hHm1) hWH trivial
  exact ⟨⟨v, hv'⟩, o2, o3, hOut _ v hvG o1⟩

/-! ### `BlockAt` extractors for `nativeRC` phase programs -/

section BlockAtNat

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

private theorem initN_block0 (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    BlockAt (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init) 1
      (cc.des rIn 1 ++ (stStoreCode FB ++ (compileComp w E EC R.init [1] dst (1 + cc.desLen rIn + 5) ++
        (pairLoadCode dst ++ (serPreCode ++ (cc.ser aIn (1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2) ++
          [.halt regOut regLen])))))) := by
  have hpre : (nativeRC E EC R cc FB HB dst xI xS xF).init.pre.length = 1 + cc.desLen rIn + 5 := by
    simp [nativeRC, initPCN, cc.des_length, stStoreCode]; omega
  have h0 : BlockAt (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init) 0
      ([.const regHp HB] ++ (cc.des rIn 1 ++ (stStoreCode FB ++
        (compileComp w E EC R.init [1] dst (1 + cc.desLen rIn + 5) ++
        (pairLoadCode dst ++ (serPreCode ++ (cc.ser aIn (1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2) ++
          [.halt regOut regLen]))))))) := by
    rw [compilePhase, hpre]; simp only [phaseProg, nativeRC, initPCN, List.append_assoc]; exact blockAt_whole _
  exact blockAt_cons_right h0 (o' := 1) (by simp)

private theorem stepN_block0 (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    BlockAt (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle) 0
      (cc.des Cd.Q 0 ++ (stStoreCode FB ++ (compileComp w E EC R.handle [0, 1] dst (cc.desLen Cd.Q + 5) ++
        (pairLoadCode dst ++ (serPreCode ++ (cc.ser Cd.R (cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2) ++
          [.halt regOut regLen])))))) := by
  have hpre : (nativeRC E EC R cc FB HB dst xI xS xF).step.pre.length = cc.desLen Cd.Q + 5 := by
    simp [nativeRC, handlePCN, cc.des_length, stStoreCode]
  rw [compilePhase, hpre]; simp only [phaseProg, nativeRC, handlePCN, List.append_assoc]; exact blockAt_whole _

private theorem finN_block0 (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    BlockAt (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish) 0
      (cc.des aOut 0 ++ (stStoreCode FB ++ (compileComp w E EC R.finish [0, 1] dst (cc.desLen aOut + 5) ++
        (finLoadCode dst ++ (serPreCode ++ (cc.ser out (cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2) ++
          [.halt regOut regLen])))))) := by
  have hpre : (nativeRC E EC R cc FB HB dst xI xS xF).fin.pre.length = cc.desLen aOut + 5 := by
    simp [nativeRC, finishPCN, cc.des_length, stStoreCode]
  rw [compilePhase, hpre]; simp only [phaseProg, nativeRC, finishPCN, List.append_assoc]; exact blockAt_whole _

theorem blockAt_initN_des (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    BlockAt (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init) 1 (cc.des rIn 1) :=
  (initN_block0 w E EC R cc FB HB dst xI xS xF).left

theorem blockAt_stepN_des (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    BlockAt (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle) 0 (cc.des Cd.Q 0) :=
  (stepN_block0 w E EC R cc FB HB dst xI xS xF).left

theorem blockAt_finN_des (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    BlockAt (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish) 0 (cc.des aOut 0) :=
  (finN_block0 w E EC R cc FB HB dst xI xS xF).left

theorem blockAt_initN_ser (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    (hl : (compileComp w E EC R.init [1] dst (1 + cc.desLen rIn + 5)).length = compLen E EC R.init) :
    BlockAt (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init)
      (1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2)
      (cc.ser aIn (1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2)) :=
  (blockAt_phase7 7 (initN_block0 w E EC R cc FB HB dst xI xS xF) (cc.des_length rIn 1) rfl hl rfl rfl).2.2.2.2

theorem blockAt_stepN_ser (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    (hl : (compileComp w E EC R.handle [0, 1] dst (cc.desLen Cd.Q + 5)).length = compLen E EC R.handle) :
    BlockAt (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle)
      (cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2)
      (cc.ser Cd.R (cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2)) := by
  simpa only [Nat.zero_add] using
    (blockAt_phase7 7 (stepN_block0 w E EC R cc FB HB dst xI xS xF) (cc.des_length Cd.Q 0) rfl hl rfl rfl).2.2.2.2

theorem blockAt_finN_ser (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    (hl : (compileComp w E EC R.finish [0, 1] dst (cc.desLen aOut + 5)).length = compLen E EC R.finish) :
    BlockAt (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish)
      (cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2)
      (cc.ser out (cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2)) := by
  simpa only [Nat.zero_add] using
    (blockAt_phase7 3 (finN_block0 w E EC R cc FB HB dst xI xS xF) (cc.des_length aOut 0) rfl hl rfl rfl).2.2.2.2

end BlockAtNat

/-- Bit-exact analogue of `CompileSim.CodecHolesRB` for `nativeRC`. -/
structure NatCodecHolesRB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF Δ : Nat)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (Reach : Nat → R.σ.denote → Prop) (x : rIn.denote) (qFuel : Nat) : Prop where
  hw0 : 0 < w
  extOK : ExtOKOn (fun _ => False) w M enc B E
  gen : 28 ≤ B → 23 * w + 30 ≤ 128 * B → RedGenOK1 B w M enc A E EC R
  xInit : ∃ X, CompXB A E EC R.init X ∧ X (.cons x .nil) ≤ xI
  xStep : ∃ X, CompXB A E EC R.handle X ∧ ∀ n q snap s, n < qFuel → Q_in q →
    InvN w enc HB Δ qFuel R.σ (n + 1) snap s → Reach (n + 1) s →
    X (.cons s (.cons (Cd.qenc q) .nil)) ≤ xS
  xFin : ∃ X, CompXB A E EC R.finish X ∧ ∀ n snap s b, n ≤ qFuel →
    InvN w enc HB Δ qFuel R.σ n snap s → Reach n s → X (.cons s (.cons b .nil)) ≤ xF
  layInit : LayoutOK FB HB dst (compReq E EC R.init)
  layStep : LayoutOK FB HB dst (compReq E EC R.handle)
  layFin : LayoutOK FB HB dst (compReq E EC R.finish)
  width : Fits w (Hmax HB Δ qFuel + cc.tS)
  ΔInit : cc.tD + (B * R.init.cost + xI) ≤ Δ
  ΔStep : cc.tD + (B * R.handle.cost + xS) ≤ Δ
  ΔFin : cc.tD + (B * R.finish.cost + xF) ≤ Δ
  desInit : ∃ InD : List Bool → rIn.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init) 1
      (cc.desLen rIn) HB cc.tD rIn InD ∧
    InD (ws.cIn.encode x) x ∧ InOK w HB (ws.cIn.encode x)
  desStep : ∃ InD : List Bool → Cd.Q.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle) 0
      (cc.desLen Cd.Q) HB cc.tD Cd.Q InD ∧
    ∀ q, Q_in q → InD (ws.game.encQ q) (Cd.qenc q) ∧ InOK w HB (ws.game.encQ q)
  desFin : ∃ InD : List Bool → aOut.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish) 0
      (cc.desLen aOut) HB cc.tD aOut InD ∧
    ∀ b, InD (ws.cAOut.encode b) b ∧ InOK w HB (ws.cAOut.encode b)
  serInit : ∃ Out : List Bool → aIn.denote → Prop,
    SerNatOKP (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init)
      (1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2) (cc.serLen aIn) HB
      (Hmax HB Δ qFuel) cc.tS aIn (fun _ => True) (fun _ => True) Out ∧
    ∀ bs r, Out bs r → ws.cAIn.decodeOut bs = r
  serStep : ∀ n q s, n < qFuel → Q_in q → Reach (n + 1) s →
    ∃ (P_out : Cd.R.denote → Prop) (Out : List Bool → Cd.R.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc q) .nil))), P_out v.1) ∧
      SerNatOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle)
        (cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2) (cc.serLen Cd.R) HB
        (Hmax HB Δ qFuel) cc.tS Cd.R P_out
        (fun c => Repr w enc HB (c.data.regs regHp) c.data.mem Cd.Q (Cd.qenc q)
          (c.data.mem (FB + 1))) Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc q) .nil))) →
        Out bs v.1 → ws.game.decR q bs = Cd.rdec q v.1
  serFin : ∀ n s b, n ≤ qFuel → Reach n s →
    ∃ (P_out : out.denote → Prop) (Out : List Bool → out.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b .nil))), P_out v) ∧
      SerNatOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish)
        (cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2) (cc.serLen out) HB
        (Hmax HB Δ qFuel) cc.tS out P_out (fun _ => True) Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b .nil))) →
        Out bs v → ws.cOut.decodeOut bs = v
  fitsInit : compFitsW w enc A R.init (.cons x .nil)
  fitsStep : ∀ n q snap s, n < qFuel → Q_in q → InvN w enc HB Δ qFuel R.σ (n + 1) snap s →
    Reach (n + 1) s → compFitsW w enc A R.handle (.cons s (.cons (Cd.qenc q) .nil))
  fitsFin : ∀ n snap s b, n ≤ qFuel → InvN w enc HB Δ qFuel R.σ n snap s → Reach n s →
    compFitsW w enc A R.finish (.cons s (.cons b .nil))
  reachInit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2
  reachStep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
    ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2

/-- `NatCodecHolesRB` discharges `RedHolesRB` at `nativeRC` with `InvN := Phase.InvN`. -/
theorem NatCodecHolesRB.toRB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Q_in : G.Domain → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    {R : CostedReduction O I G Cd rIn aIn aOut out} {cc : CodecCode S} {FB HB dst xI xS xF Δ : Nat}
    {ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote}
    {Reach : Nat → R.σ.denote → Prop} {x : rIn.denote} {qFuel : Nat}
    (h : NatCodecHolesRB B w M enc A Q_in E EC R cc FB HB dst xI xS xF Δ ws Reach x qFuel)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedHolesRB B w M enc A Q_in E EC R (nativeRC E EC R cc FB HB dst xI xS xF) ws
      (fun n snap s => InvN w enc HB Δ qFuel R.σ n snap s) Reach x qFuel := by
  obtain ⟨XI, hXI, hXIb⟩ := h.xInit
  obtain ⟨XS, hXS, hXSb⟩ := h.xStep
  obtain ⟨XF, hXF, hXFb⟩ := h.xFin
  have lI := ((h.gen hB hw).init hXI).1
  have lS := ((h.gen hB hw).handle hXS).1
  have lF := ((h.gen hB hw).finish hXF).1
  obtain ⟨DI, hDI, hDIx, hIIx⟩ := h.desInit
  obtain ⟨DS, hDS, hDSq⟩ := h.desStep
  obtain ⟨DF, hDF, hDFb⟩ := h.desFin
  obtain ⟨OI, hOI, hOIo⟩ := h.serInit
  have hPinit : compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init =
      phaseProg (initPCN cc FB HB dst (compReq E EC R.init) xI (compLen E EC R.init) rIn aIn)
        (compileComp w E EC R.init [1] dst (1 + cc.desLen rIn + 5)) := by
    dsimp only [compilePhase, nativeRC, initPCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.init [1] dst) ?_)
    simp [cc.des_length, stStoreCode]; omega
  have hPstep : compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle =
      phaseProg (handlePCN cc FB dst (compReq E EC R.handle) xS (compLen E EC R.handle) Cd.Q Cd.R)
        (compileComp w E EC R.handle [0, 1] dst (cc.desLen Cd.Q + 5)) := by
    dsimp only [compilePhase, nativeRC, handlePCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.handle [0, 1] dst) ?_)
    simp [cc.des_length, stStoreCode]
  have hPfin : compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish =
      phaseProg (finishPCN cc FB dst (compReq E EC R.finish) xF (compLen E EC R.finish) aOut out)
        (compileComp w E EC R.finish [0, 1] dst (cc.desLen aOut + 5)) := by
    dsimp only [compilePhase, nativeRC, finishPCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.finish [0, 1] dst) ?_)
    simp [cc.des_length, stStoreCode]
  refine
    { extOK := h.extOK, gen := h.gen, xInit := ⟨XI, hXI, hXIb⟩, xStep := ⟨XS, hXS, hXSb⟩,
      xFin := ⟨XF, hXF, hXFb⟩, reqInit := le_rfl, reqStep := le_rfl, reqFin := le_rfl,
      dsInit := ?_, dsStep := ?_, dsFin := ?_, fitsInit := h.fitsInit, fitsStep := h.fitsStep,
      fitsFin := h.fitsFin, reachInit := h.reachInit, reachStep := h.reachStep }
  · rw [hPinit] at hDI hOI ⊢
    exact desSerOK_initN w h.hw0 M enc cc FB HB dst _ Δ qFuel xI _ _ (σ := R.σ) _
      (lI [1] dst (1 + cc.desLen rIn + 5)) DI ws.cAIn.decodeOut OI h.width h.layInit
      h.ΔInit hDI hOI hOIo (ws.cIn.encode x) x hIIx hDIx
  · intro n q snap s hn hq hs hR
    obtain ⟨P_out, OS, hPout, hOS, hOSo⟩ := h.serStep n q s hn hq hR
    rw [hPstep] at hDS hOS ⊢
    exact desSerOKG_handleN w M enc A cc FB HB dst _ Δ qFuel xS _ _ R.handle _
      (lS [0, 1] dst (cc.desLen Cd.Q + 5)) DS (Cd.rdec q) (ws.game.decR q) P_out OS h.width
      h.layStep h.ΔStep hDS n hn snap s hs _ _ (hDSq q hq).2 (hDSq q hq).1 hPout hOS hOSo
  · intro n snap s b hn hs hR
    obtain ⟨P_out, OF, hPout, hOF, hOFo⟩ := h.serFin n s b hn hR
    rw [hPfin] at hDF hOF ⊢
    exact desSerOKG_finishN w M enc A cc FB HB dst _ Δ qFuel xF _ _ R.finish _
      (lF [0, 1] dst (cc.desLen aOut + 5)) DF ws.cOut.decodeOut P_out OF h.width h.layFin h.ΔFin
      hDF n hn snap s hs _ b (hDFb b).2 (hDFb b).1 hPout hOF hOFo

end NativePhaseCodec

/-! ## 4. Pre-`reSampI` macro-free `SampCode` (`preReSampAtomicSampCode`) -/

section PreReSampSampCode

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-- Pre-`reSampI` `SampCode` for any interface `J` with `J.smp = atomicBaseSamplers ℓ Pt` (all three
of `sessIface … (withBaseSmp I)`, `sessBaseIface … I`, and `sessCoinBaseIface …`), becoming
definitionally `atomicSampCodeR w hw0 rfl` after `reSampEC`. -/
@[expose] def preReSampAtomicSampCode {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (hJ : J.smp = atomicBaseSamplers ℓ Pt) (w : Nat) (hw0 : 0 < w) : SampCode J :=
  Eq.ndrec (motive := fun s => SampCode { J with smp := s })
    ({ gS := unifSampGenR (atomicBaseRand ℓ Pt w hw0), lS := unifSampLenR (atomicBaseRand ℓ Pt w hw0),
       rS := fun _ => 1, XS := fun _ _ => 0 } : SampCode { J with smp := atomicBaseSamplers ℓ Pt })
    hJ.symm

section ReSampEq

variable [DecidableEq Pt] [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

theorem reSampEC_sessRest_eq {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (w : ℕ) (hw0 : 0 < w)
    (qc : QueryCode (sessIface ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I))) :
    reSampEC (sessRestReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (preReSampAtomicSampCode rfl w hw0) qc concreteCompMapCfmCode) =
    asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (I := reSampI (sessIface ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I))
        (sessRestReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      (atomicSampCodeR (I := reSampI (sessIface ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I))
        (sessRestReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) w hw0 rfl)
      { gQ := qc.gQ, lQ := qc.lQ, rQ := qc.rQ, XQ := qc.XQ } concreteCompMapCfmCode := rfl

theorem reSampEC_sessBase_eq [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (w : ℕ) (hw0 : 0 < w)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) :
    reSampEC (sessBaseReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (preReSampAtomicSampCode rfl w hw0) qc concreteCompMapCfmCode) =
    asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessBaseReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      (atomicSampCodeR (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessBaseReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) w hw0 rfl)
      { gQ := qc.gQ, lQ := qc.lQ, rQ := qc.rQ, XQ := qc.XQ } concreteCompMapCfmCode := rfl

theorem reSampEC_sessCoinBase_eq [SampleableType Pt] (w : ℕ) (hw0 : 0 < w)
    (qc : QueryCode (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)) :
    reSampEC (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)
      (asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (preReSampAtomicSampCode rfl w hw0) qc concreteCompMapCfmCode) =
    asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (I := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (atomicSampCodeR (I := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)) w hw0 rfl)
      { gQ := qc.gQ, lQ := qc.lQ, rQ := qc.rQ, XQ := qc.XQ } concreteCompMapCfmCode := rfl

end ReSampEq

end PreReSampSampCode

end Computational.Proofs.WordRAM.Session.SpkExtCode
