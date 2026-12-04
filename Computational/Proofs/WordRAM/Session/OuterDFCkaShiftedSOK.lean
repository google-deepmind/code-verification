/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK  -- proof-setup: allow-public-import pureAux_of_noOps and ckaSampMacro_*_ok appear in proofs and exported types
public import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK  -- proof-setup: allow-public-import EngineWordFit, GsOK, gsOK_init, and authOutE_sessOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters  -- proof-setup: allow-public-import sessReI and ckaDFCompilePureAuxRed_* appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK  -- proof-setup: allow-public-import re-exports liftReE_ckaOp* and liftReC_cka*
public import Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts  -- proof-setup: allow-public-import ckaSrcSig and ckaQueryCert_gen appear in exported signatures
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds  -- proof-setup: allow-public-import redCKAAuthDFShiftedPaperGenProg, hooksCKAShiftedC, initCKAShiftedEStateC appear in exported signatures

/-!
# Shifted `DeliverForge` CKA `SessOK` Kit (`OuterDFCkaShiftedSOK`, `#54` / `SESS-ODF-4`)

**Not trusted.** Complete shifted-reduction `SessOK` certificate layer for BOTH directions of `#54`
(`SESS-ODF-4`, `B_cka2` at `Δcka = 0, tStarH = 0, l = t - 1` and `B_cka3` at
`Δcka = 1, tStarH = t, l = t - 2`) unified via `redCKAAuthDFShiftedPaperGenProg`:

* **§0. `EngineWordFit` constructor + Regime A (`w = 64`) & Regime B (`w = 192`) witnesses:**
  `engineWordFit_of_q` plus explicit machine-checked witness theorems `engineWordFit_witness_regimeA`
  and `engineWordFit_witness_regimeB` (satisfying the SAUD-6 `EngineWordFit` witness requirement for
  `#54`–`#59`).
* **§1. Parametric `ShiftedCkaOpCerts` + local `CKAOp` / `CKASamp` / `CKATag` lift helpers:**
  matches `OuterDFPrngOps` macro certificates 1-for-1 with zero duplication.
* **§2. `initCKAShiftedEStateC` + `(redCKAAuthDFShiftedPaperGenProg …).init` `SessOK`:**
  exact `O(1)` bound `BsBv256 + 2 * BqCr + (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR)`
  and `GsOK` initialization bridge `gsOK_of_initCkaShiftedEsPost`.
* **§3. All 6 `hooksCKAShiftedC B l tStarH` `SessOK` certificates:**
  `ckaShiftedStartSendC_sessOK`, `ckaShiftedStartRecvC_sessOK`, `ckaShiftedFsSendC_sessOK`,
  `ckaShiftedFsRecvC_sessOK`, `ckaShiftedCommitC_sessOK`, and `ckaShiftedRevealC_sessOK`.
* **§4. `0`-work `finish` & `modeCfgEC` `SessOK` certificates:**
  `redCKAAuthDFShiftedPaperGenProg_finish_sessOK`, `compileCkaDF_shifted_finish_sessOK`, and
  `modeCfgEC_{injectFullE,challOKE,challMsgE}_sessOK`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp CKASort CKATag DHFun ckaHdrCtTy ckaIface)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (isSomeE leN pGet pSet)
open CryptoGames.SM.Engine (HooksC Policy authOutE cGsInitE cGsMk cGsTy cRecTy esMk
  mkPartiesE modeCfgEC realPartyE vpId vpMk vpRoot vpSetΓ vpTcur vpTcurNat vpTy vpVR vpVS)
open CryptoGames.SM.Construction (Mode ckaHsTy ckaShiftedCommitC ckaShiftedEsTy ckaShiftedFsRecvC
  ckaShiftedFsSendC ckaShiftedHsTy ckaShiftedRevealC ckaShiftedSetCache ckaShiftedSetΓPre
  ckaShiftedStartRecvC ckaShiftedStartSendC ckaStartRecvAnsE ckaVpTy hooksCKAShiftedC
  initCKAShiftedEStateC redCKAAuthDFShiftedPaperGenProg)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWordWindow)
open ReductionDsl (AtomicBaseUnif Comp CostedReduction Env Expr IdKey Iface Ops Sig Ty
  UniformSamplerTag Var atomicFig8Ops atomicSessionOps atomicSig ckaStT ckaTargetIface fsRecvStT
  fsSendStT lctT lpubT)

namespace Computational.Proofs.WordRAM.Session.OuterDFCkaShiftedSOK

open Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK (bv256_valFitsW)

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters ckaOpMacro
  ckaPureAuxBundle ckaSampMacro fig8CkaOpsShallow fSortCKA)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (ckaDFCompilePureAuxRed_finish_sessOK
  sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (aEnc_bv256_len ckaQueryCert_gen
  ckaSrcSig)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit GsOK authOutE_sessOK
  exprFitsW_isSomeE exprFitsW_leN exprFitsW_pGet exprFitsW_pSet gsOK_init)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_bind_ok liftReC_caseOpt
  liftReC_ite liftReC_ret_eq liftReC_sample_bv256_unit liftReE_add liftReE_and liftReE_bool
  liftReE_callPureMacroAux liftReE_caseOpt liftReE_eqN liftReE_fst liftReE_ite liftReE_letE
  liftReE_lt liftReE_nat liftReE_nil liftReE_none liftReE_not liftReE_pair liftReE_snd liftReE_some
  liftReE_tconst liftReE_tget liftReE_tset liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


/-! ## §0. `EngineWordFit` constructor + Regime A (`w = 64`) & Regime B (`w = 192`) witnesses -/

section EngineWordFitWitnesses

private theorem fits_of_lt64 {w k : ℕ} (hw64 : 64 ≤ w) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw64)

/-- Concrete `EngineWordFit` constructor for all outer `DeliverForge` reductions (`#54`–`#59`)
under standard outer session parameters (`L = q + 1`, `epCap = 2 * q + 4`, `idxCap = q + 1`,
`maxAccCap = (q + 1) * (maxForwardJumps + 1)`, `usedCap = q + 1`) whenever `64 ≤ w` and
`q < 2 ^ 40`. -/
theorem engineWordFit_of_q {w q Δ qep_c l tStar : ℕ} (hw64 : 64 ≤ w) (hq : q < 2 ^ 40) (hΔ : Δ ≤ 4)
    (hqep : qep_c ≤ q + 4) (hl : l ≤ 2 * q + 4) (htStar : tStar ≤ 2 * q + 4) :
    EngineWordFit w (q + 1) Δ (qep_c + 1) maxForwardJumps l tStar
      (2 * q + 4) (q + 1) ((q + 1) * (maxForwardJumps + 1)) (q + 1) := by
  have hmf : maxForwardJumps = 25000 := rfl
  refine
    { fit2 := fits_of_lt64 hw64 (by norm_num), fitL1 := fits_of_lt64 hw64 (by omega),
      fitEpDelta := fits_of_lt64 hw64 (by omega)
      fitQep1 := fits_of_lt64 hw64 (by omega)
      fitMaxAccSkip := fits_of_lt64 hw64 (by rw [hmf]; omega)
      fitIdx1 := fits_of_lt64 hw64 (by omega)
      fitUsed1 := fits_of_lt64 hw64 (by omega)
      fitLShift := fits_of_lt64 hw64 (by omega)
      fitTStar := fits_of_lt64 hw64 (by omega) }

end EngineWordFitWitnesses

/-! ## §1. Parametric `ShiftedCkaOpCerts` + local `CKAOp` / `CKASamp` / `CKATag` lift helpers -/

/-- Source `ckaIface` instance instantiated at `fig8CkaOpsShallow` / `ckaPureAuxBundle` types. -/
abbrev ckaShiftedSrcIface (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :
    Iface (ckaSrcSig ℓ Pt) (unifSpec + CkaG Pt) :=
  ckaIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

section ShiftedHooks

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}

local notation "lRE" => liftReE C K Dh encPt encT decT lam
local notation "lRC" => liftReC C K Dh encPt encT decT lam

/-- Reusable `ckaOpMacro` `SessOK` certificate bundle for shifted CKA reductions (`B_cka2`/`B_cka3`),
populated directly from `OuterDFPrngOps`. -/
structure ShiftedCkaOpCerts (idOf : Party → IdentityKey) (B0 B : ℕ)
    (SsInitPost : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    (RsInitPost : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    (FsSendPre : ((fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (ℕ × Option Pt) × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)) → Prop)
    (FsSendPost : ((fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (ℕ × Option Pt) × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)) →
      ((fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (lctT (ℓ := ℓ) (Pt := Pt)).denote) → Prop)
    (FsRecvPre : ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) → Prop)
    (FsRecvPost : ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) →
      Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × ℕ × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)) → Prop)
    (BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR BfsSend BfsRecv BeqT BlamI : ℕ) : Prop where
  ckaSend : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .ckaSend))
    (fun _ _ => True) BckaSend
  ckaReceive : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .ckaReceive))
    (fun _ _ => True) BckaRecv
  prngInit : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .prngInit))
    (fun _ _ => True) BprngInit
  prngUp : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .prngUp))
    (fun _ _ => True) BprngUp
  fsInitSender : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .fsInitSender))
    (fun _ ss => SsInitPost ss) BfsInitS
  fsInitReceiver : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .fsInitReceiver))
    (fun _ rs => RsInitPost rs) BfsInitR
  fsSend : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => FsSendPre (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .fsSend))
    (fun ρ y => FsSendPost (envHd ρ) y) BfsSend
  fsReceive : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => FsRecvPre (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 (.fsReceive B)))
    (fun ρ y => FsRecvPost (envHd ρ) y) BfsRecv
  eqT : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .eqT))
    (fun _ _ => True) BeqT
  lamI : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .lamI))
    (fun _ _ => True) BlamI

export OuterDFCkaHooksSOK (liftReE_ckaOp_rel liftReE_ckaOp liftReC_ckaSamp_kr
  liftReC_ckaSamp_ccoins liftReC_ckaQuery)

/-! ## §2. `initCKAShiftedEStateC` + `(redCKAAuthDFShiftedPaperGenProg …).init` `SessOK` -/

/-- Exact postcondition of `initCKAShiftedEStateC l bE`: `abort = false`, `win = false`,
`epoch = (0, 0)`, `idx = (0, 0)`, empty `trans`/`chall`/`leaks`/`corrs`, `maxAcc = (0, 0)`,
`vA` initialized with `RsInitPost` at epoch `0`, and `vB` initialized with `SsInitPost` at epoch `0`. -/
@[expose] def initCkaShiftedEsPost
    (SsInitPost : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    (RsInitPost : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    (es : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaShiftedEsTy).denote) : Prop :=
  let vA := es.1.1.1
  let vB := es.1.1.2
  es.2.2 = false ∧ es.1.2.2.1 = false ∧
    es.1.2.2.2.1 = (0, 0) ∧ es.1.2.2.2.2.1 = (0, 0) ∧
    es.1.2.2.2.2.2.1 = none ∧
    es.1.2.2.2.2.2.2.1 = [] ∧ es.1.2.2.2.2.2.2.2.1 = [] ∧
    es.1.2.2.2.2.2.2.2.2.2.1 = (fun _ => 0, fun _ => 0) ∧
    es.1.2.2.2.2.2.2.2.2.2.2.1 = [] ∧ es.1.2.2.2.2.2.2.2.2.2.2.2 = [] ∧
    vA.2.2.1 = none ∧ vA.2.2.2.2.2.2 = 0 ∧
    (∃ rs, (∀ k, vA.2.2.2.1 k = if k == 0 then some rs else none) ∧ RsInitPost rs) ∧
    (∃ ss, vB.2.2.1 = some ss ∧ SsInitPost ss) ∧ vB.2.2.2.2.2.2 = 0 ∧ (∀ k, vB.2.2.2.1 k = none)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- Direct bridge from `initCkaShiftedEsPost` to `GsOK` (`used = 0`) at initialization. -/
theorem gsOK_of_initCkaShiftedEsPost {epCap idxCap maxAccCap : ℕ}
    {SsInitPost : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    {RsInitPost : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    {VpOK : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaVpTy).denote → Prop}
    {RecOK : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) cRecTy).denote → Prop}
    {es : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaShiftedEsTy).denote}
    (h : initCkaShiftedEsPost SsInitPost RsInitPost es)
    (hvA : ∀ v : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaVpTy).denote,
      v.2.2.1 = none → v.2.2.2.2.2.2 = 0 →
      (∃ rs, (∀ k, v.2.2.2.1 k = if k == 0 then some rs else none) ∧ RsInitPost rs) → VpOK v)
    (hvB : ∀ v : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaVpTy).denote,
      (∃ ss, v.2.2.1 = some ss ∧ SsInitPost ss) → v.2.2.2.2.2.2 = 0 →
      (∀ k, v.2.2.2.1 k = none) → VpOK v) :
    GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0 VpOK RecOK es.1 where
  vpA := hvA es.1.1.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.2.2.1
  vpB := hvB es.1.1.2 h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  epA := by rw [congrArg Prod.fst h.2.2.1]; exact Nat.zero_le _
  epB := by rw [congrArg Prod.snd h.2.2.1]; exact Nat.zero_le _
  idxA := by rw [congrArg Prod.fst h.2.2.2.1]; exact Nat.zero_le _
  idxB := by rw [congrArg Prod.snd h.2.2.2.1]; exact Nat.zero_le _
  tL_le _ hx := by rw [h.2.2.2.2.1] at hx; cases hx
  trans_len := by rw [h.2.2.2.2.2.1]; exact le_rfl
  trans_pos _ hr := by rw [h.2.2.2.2.2.1] at hr; nomatch hr
  trans_rec _ hr := by rw [h.2.2.2.2.2.1] at hr; nomatch hr
  chall_len := by rw [h.2.2.2.2.2.2.1]; exact le_rfl
  chall_pos _ hp := by rw [h.2.2.2.2.2.2.1] at hp; nomatch hp
  maxAccA t := by rw [congrArg Prod.fst h.2.2.2.2.2.2.2.1]; exact Nat.zero_le _
  maxAccB t := by rw [congrArg Prod.snd h.2.2.2.2.2.2.2.1]; exact Nat.zero_le _
  leaks_len := by rw [h.2.2.2.2.2.2.2.2.1]; exact le_rfl
  leaks_le _ hl := by rw [h.2.2.2.2.2.2.2.2.1] at hl; nomatch hl
  corrs_len := by rw [h.2.2.2.2.2.2.2.2.2.1]; exact le_rfl
  corrs_le _ hc := by rw [h.2.2.2.2.2.2.2.2.2.1] at hc; nomatch hc

private theorem initCkaShiftedParties_sessOK (idOf : Party → IdentityKey) (B0 B : ℕ) (h0 : Fits w 0)
    {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR BfsSend BfsRecv BeqT BlamI : ℕ}
    (hOps : ShiftedCkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {Pp : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      ((.prod (.opt (.base .γ)) (.opt (.base .γ))) :: (.base .kr) :: .bool :: Γ)) → Prop}
    (hAuxP : ∀ ρ, Pp ρ → ρ.get (auxVar (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        ((.prod (.opt (.base .γ)) (.opt (.base .γ))) :: (.base .kr) :: .bool :: Γ)) =
        (idOf .A, idOf .B)) :
    let Γp : List (Ty (ckaSrcSig ℓ Pt)) := (.prod (.opt (.base .γ)) (.opt (.base .γ))) :: (.base .kr) :: .bool :: Γ
    let O' := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let eOut := Expr.op (O := O') (Γ := Γp) CKAOp.prngUp
      (.pair (Expr.op (O := O') CKAOp.prngInit (.var (.succ .zero))) (Expr.op (O := O') CKAOp.lamI .unit))
    SessOK w (aEnc ℓ Pt) A Wd Pp
      (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr M
          (mkPartiesE (O' := O') (γvT := .opt (.base .γ)) .none .none (.fst eOut)
            (Expr.op (O := O') CKAOp.fsInitSender (.snd eOut))
            (Expr.op (O := O') CKAOp.fsInitReceiver (.snd eOut)))))
      (fun _ p =>
        p.1.2.2.1 = none ∧ p.1.2.2.2.2.2.2 = 0 ∧
        (∃ rs, (∀ k, p.1.2.2.2.1 k = if k == 0 then some rs else none) ∧ RsInitPost rs) ∧
        (∃ ss, p.2.2.2.1 = some ss ∧ SsInitPost ss) ∧ p.2.2.2.2.2.2.2 = 0 ∧
        (∀ k, p.2.2.2.2.1 k = none))
      (3 * (BprngInit + BlamI + BprngUp) + BfsInitS + BfsInitR) := by
  intro Γp O' M eOut
  let ePrngInit :=
    Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γp) CKAOp.prngInit (.var (.succ .zero))
  let eLam := Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γp) CKAOp.lamI .unit
  have hPrngInit := (liftReE_ckaOp .prngInit hOps.prngInit (Γ := Γp) (P := Pp) (a := .var (.succ .zero))
    ((liftReE_var Pp _) <~T le_rfl) hAuxP) <~T (Nat.zero_add BprngInit).le
  have hLam := (liftReE_ckaOp .lamI hOps.lamI (Γ := Γp) (P := Pp) (a := .unit)
    ((liftReE_unit Pp) <~T le_rfl) hAuxP) <~T (Nat.zero_add BlamI).le
  have hOut := (liftReE_ckaOp .prngUp hOps.prngUp (Γ := Γp) (P := Pp) (a := .pair ePrngInit eLam)
    ((liftReE_pair hPrngInit hLam) <~T le_rfl) hAuxP) <~T le_rfl
  have hSS := liftReE_ckaOp .fsInitSender hOps.fsInitSender (Γ := Γp) (P := Pp) (a := .snd eOut)
    ((liftReE_snd hOut) <~T le_rfl) hAuxP
  have hRS := liftReE_ckaOp .fsInitReceiver hOps.fsInitReceiver (Γ := Γp) (P := Pp) (a := .snd eOut)
    ((liftReE_snd hOut) <~T le_rfl) hAuxP
  dsimp only [mkPartiesE, compilePureAuxExpr]
  let argMkT : Ty (ckaSrcSig ℓ Pt) :=
    .prod (.opt (.base .γ)) (.prod (.opt (.base .γ)) (.prod (.base .sig) (.prod (.base .ss) (.base .rs))))
  refine (liftReE_letE (Be := 3 * (BprngInit + BlamI + BprngUp) + BfsInitS + BfsInitR) (Bb := 0)
    (Qa := fun _ (y : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) argMkT).denote) =>
      SsInitPost y.2.2.2.1 ∧ RsInitPost y.2.2.2.2)
    ((liftReE_pair (liftReE_none (I := ckaTargetIface ℓ Pt)
        (t := mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.base .γ)) Pp)
      (liftReE_pair (liftReE_none (I := ckaTargetIface ℓ Pt)
          (t := mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.base .γ)) Pp)
        (liftReE_pair (liftReE_fst hOut) (liftReE_pair hSS hRS)))).conseq
      (fun _ h => h)
      (fun _ _ _ hy => ⟨hy.2.2.2.1, hy.2.2.2.2⟩) (by omega))
    ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
  let eMkBody : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (argMkT :: Γp) (.prod ckaVpTy ckaVpTy) :=
    .pair
      (vpMk (.bool false) (.fst (.snd (.snd (.var .zero)))) .none
        (.tset (.tconst .none) (.nat 0) (.some (.snd (.snd (.snd (.snd (.var .zero)))))))
        (.fst (.var .zero)) .none (.nat 0))
      (vpMk (.bool true) (.fst (.snd (.snd (.var .zero))))
        (.some (.fst (.snd (.snd (.snd (.var .zero)))))) (.tconst .none)
        (.fst (.snd (.var .zero))) .none (.nat 0))
  exact pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := aEnc ℓ Pt) M eMkBody (by simp [eMkBody, vpMk, ExprOps])
    (fun _ _ _ => by simp [eMkBody, vpMk, compilePureAuxExpr, exprFitsW, h0]) (fun ρ hp _ => by
      rcases ρ with _ | ⟨⟨γA, γB, σ, ssB, rsA⟩, r⟩
      refine ⟨rfl, rfl, ⟨rsA, fun k => ?_, hp.2.2⟩, ⟨ssB, rfl, hp.2.1⟩, rfl, fun _ => rfl⟩
      dsimp only [eMkBody, vpMk, compilePureAuxExpr, Expr.eval]
      by_cases hk : k = 0 <;> simp [hk, Computational.Proofs.ReductionDsl.MacroLift.mapVarAux])

/-- **`SessOK` for `initCKAShiftedEStateC l bE`** (exact `O(1)` bound independent of `n`, `q`, `ℓ`!). -/
theorem initCKAShiftedEStateC_sessOK (idOf : Party → IdentityKey) (B0 B l : ℕ)
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR BfsSend BfsRecv BeqT BlamI BsBv256 BqCr : ℕ}
    (hOps : ShiftedCkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr) {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (bE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)) {Bb : ℕ}
    (hb : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) bE))
      (fun _ _ => True) Bb) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaShiftedSrcIface ℓ Pt)
        Γ ckaShiftedEsTy := initCKAShiftedEStateC l bE
    SessOK w (aEnc ℓ Pt) A Wd P (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M c))
      (fun _ es => initCkaShiftedEsPost SsInitPost RsInitPost es)
      (Bb + (BsBv256 + 2 * BqCr +
        (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR))) := by
  intro M c
  have h0 : Fits w 0 := fits_of_lt64 hw64 (by norm_num)
  dsimp only [c, initCKAShiftedEStateC, compilePureAuxComp]
  refine liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True)
    (Qb := fun _ es => initCkaShiftedEsPost SsInitPost RsInitPost es)
    (Bc := Bb)
    (Bk := BsBv256 + 2 * BqCr + (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR))
    (by rw [liftReC_ret_eq]; exact hb) ?_
  refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True)
    (Qb := fun _ es => initCkaShiftedEsPost SsInitPost RsInitPost es)
    (Bc := BsBv256)
    (Bk := 2 * BqCr + (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR))
    (liftReC_ckaSamp_kr (idOf := idOf) (B0 := B0) (Γ := .bool :: Γ)
      (P := fun ρ' => P (envTl ρ') ∧ True) (Bs := BsBv256) (A := A) (Wd := Wd) hw64 hBv)
    ?_) <~
    (show BsBv256 + (2 * BqCr + (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR)) ≤
      BsBv256 + 2 * BqCr +
        (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR) by omega)
  have hCorr2 : SessOK w (aEnc ℓ Pt) A Wd (fun ρ' => (P (envTl (envTl ρ')) ∧ True) ∧ True)
      (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M (Comp.ite (.bool (decide (1 ≤ l)))
            (.bind (.query CKATag.corr (.bool false)) (.bind (.query CKATag.corr (.bool true))
                (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
            (.ret (.pair .none .none)) :
            Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
              (ckaShiftedSrcIface ℓ Pt) ((.base .kr) :: .bool :: Γ)
              (.prod (.opt (.base .γ)) (.opt (.base .γ))))))
      (fun _ _ => True) (2 * BqCr) := by
    dsimp only [compilePureAuxComp]
    refine (liftReC_ite (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (Q := fun _ _ => True)
      (Bb := 0) (Bbody := 2 * BqCr)
      (liftReE_bool _ (decide (1 ≤ l))) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
    · refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd)
        (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Bc := BqCr) (Bk := BqCr)
        ((liftReC_ckaQuery idOf B0 hw64 hPt .corr (Ba := 0) hWCr (Γ := (.base .kr) :: .bool :: Γ) (.bool false)
          (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := aEnc ℓ Pt) M
            (Γ := (.base .kr) :: .bool :: Γ) (.bool false) (Q := fun _ _ => True)
            trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))) <~T (Nat.zero_add BqCr).le) ?_).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (show BqCr + BqCr ≤ 2 * BqCr by omega)
      refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd)
        (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Bc := BqCr) (Bk := 0)
        ((liftReC_ckaQuery idOf B0 hw64 hPt .corr (Ba := 0) hWCr
          (Γ := (.opt (.base .γ)) :: (.base .kr) :: .bool :: Γ) (.bool true)
          (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := aEnc ℓ Pt) M
            (Γ := (.opt (.base .γ)) :: (.base .kr) :: .bool :: Γ) (.bool true)
            (Q := fun _ _ => True)
            trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))) <~T (Nat.zero_add BqCr).le) ?_).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (Nat.add_zero BqCr).le
      rw [liftReC_ret_eq]
      exact pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := aEnc ℓ Pt) M
        (Γ := (.opt (.base .γ)) :: (.opt (.base .γ)) :: (.base .kr) :: .bool :: Γ)
        (.pair (.var (.succ .zero)) (.var .zero))
        (Q := fun _ _ => True)
        ⟨trivial, trivial⟩ (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun _ _ _ => trivial)
    · rw [liftReC_ret_eq]
      exact (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := aEnc ℓ Pt) M (Γ := (.base .kr) :: .bool :: Γ)
        (t := .prod (.opt (.base .γ)) (.opt (.base .γ)))
        (.pair .none .none)
        (Q := fun _ _ => True)
        ⟨trivial, trivial⟩ (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun _ _ _ => trivial)) <~T (Nat.zero_le _)
  refine liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True)
    (Qb := fun _ es => initCkaShiftedEsPost SsInitPost RsInitPost es)
    (Bc := 2 * BqCr)
    (Bk := 6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR)
    hCorr2 ?_
  rw [liftReC_ret_eq]
  let Γp : List (Ty (ckaSrcSig ℓ Pt)) := (.prod (.opt (.base .γ)) (.opt (.base .γ))) :: (.base .kr) :: .bool :: Γ
  let Pp : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γp) → Prop :=
    fun ρ => ((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True
  have hAuxP : ∀ ρ, Pp ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γp) = (idOf .A, idOf .B) := by
    intro ρ h; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩; exact haux r h.1.1.1
  have hMk := initCkaShiftedParties_sessOK idOf B0 B h0 hOps (Pp := Pp) hAuxP
  let rest1Ty : Ty (ckaSrcSig ℓ Pt) :=
    .prod .bool (.prod .bool (.prod (.prod .nat .nat) (.prod (.prod .nat .nat)
      (.prod (.opt .nat) (.prod (.list cRecTy) (.prod (.list (.prod .bool (.prod .nat .nat)))
          (.prod (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool))) (.prod (.prod (.tbl .nat) (.tbl .nat))
              (.prod (.list .nat) (.list (.prod .bool .nat)))))))))))
  let eRest1 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γp rest1Ty :=
    .pair (.var (.succ (.succ .zero)))
      (.pair (.bool false) (.pair (.pair (.nat 0) (.nat 0)) (.pair (.pair (.nat 0) (.nat 0)) (.pair .none
              (.pair .nil (.pair .nil (.pair (.pair (.tconst (.tconst (.bool false)))
                      (.tconst (.tconst (.bool false))))
                    (.pair (.pair (.tconst (.nat 0)) (.tconst (.nat 0))) (.pair .nil .nil)))))))))
  have hRest1 := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := aEnc ℓ Pt) M
    (Γ := Γp) (P := Pp) (A := A) (Wd := Wd) eRest1
    (Q := fun _ r1 => r1.2 = (false, (0, 0), (0, 0), none, [], [],
      (fun _ _ => false, fun _ _ => false), (fun _ => 0, fun _ => 0), [], []))
    (by simp [eRest1, ExprOps]) (fun _ _ _ => by simp [eRest1, compilePureAuxExpr, exprFitsW, h0])
    (fun _ _ _ => rfl)
  let eRest2 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γp (.prod ckaShiftedHsTy .bool) :=
    .pair (.pair (.tconst .none) (.var .zero)) (.bool false)
  have hRest2 := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := aEnc ℓ Pt) M
    (Γ := Γp) (P := Pp) (A := A) (Wd := Wd) eRest2
    (Q := fun _ r2 => r2.2 = false)
    (by simp [eRest2, ExprOps]) (fun _ _ _ => by simp [eRest2, compilePureAuxExpr, exprFitsW]) (fun _ _ _ => rfl)
  let O' := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
  let eOut := Expr.op (O := O') (Γ := Γp) CKAOp.prngUp
    (.pair (Expr.op (O := O') CKAOp.prngInit (.var (.succ .zero))) (Expr.op (O := O') CKAOp.lamI .unit))
  let eParties := mkPartiesE (O' := O') (Γ' := Γp) (γvT := .opt (.base .γ)) .none .none
    (.fst eOut) (Expr.op (O := O') CKAOp.fsInitSender (.snd eOut))
    (Expr.op (O := O') CKAOp.fsInitReceiver (.snd eOut))
  change SessOK w (aEnc ℓ Pt) A Wd Pp
    (lRE (ckaTargetIface ℓ Pt) hw0 (.pair (.pair (.pair (.fst (compilePureAuxExpr M eParties))
        (.snd (compilePureAuxExpr M eParties)))
        (compilePureAuxExpr M eRest1))
        (compilePureAuxExpr M eRest2)))
    (fun _ es => initCkaShiftedEsPost SsInitPost RsInitPost es)
    (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR)
  refine (liftReE_pair (liftReE_pair (liftReE_pair (liftReE_fst hMk) (liftReE_snd hMk)) hRest1) hRest2).conseq
    (fun _ h => h) ?_ (by omega)
  intro ρ y _ ⟨⟨⟨⟨p1, hp1, hp1Eq⟩, ⟨p2, hp2, hp2Eq⟩⟩, hr1⟩, hr2⟩
  refine ⟨hr2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg Prod.fst hr1
  · exact congrArg (fun z => z.2.1) hr1
  · exact congrArg (fun z => z.2.2.1) hr1
  · exact congrArg (fun z => z.2.2.2.1) hr1
  · exact congrArg (fun z => z.2.2.2.2.1) hr1
  · exact congrArg (fun z => z.2.2.2.2.2.1) hr1
  · exact congrArg (fun z => z.2.2.2.2.2.2.2.1) hr1
  · exact congrArg (fun z => z.2.2.2.2.2.2.2.2.1) hr1
  · exact congrArg (fun z => z.2.2.2.2.2.2.2.2.2) hr1
  · rw [hp1Eq]; exact hp1.1
  · rw [hp1Eq]; exact hp1.2.1
  · rw [hp1Eq]; exact hp1.2.2.1
  · rw [hp2Eq]; exact hp2.2.2.2.1
  · rw [hp2Eq]; exact hp2.2.2.2.2.1
  · rw [hp2Eq]; exact hp2.2.2.2.2.2

/-- Zero-overhead wrapper turning `initCKAShiftedEStateC l (.bool false)` into
`SessOK` for `(redCKAAuthDFShiftedPaperGenProg …).init`. -/
theorem redCKAAuthDFShiftedPaperGenProg_init_sessOK {B0 L B Δcka qep maxSkip l tStarH tStar Binit : ℕ}
    (idOf : Party → IdentityKey)
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [.unit]) → Prop}
    {Qes : (mapTy (fSortCKA ℓ Pt) ckaShiftedEsTy).denote → Prop} (hinit :
      let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
      let initC : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          (ckaShiftedSrcIface ℓ Pt) [.unit] ckaShiftedEsTy :=
        initCKAShiftedEStateC l (.bool false)
      SessOK w (aEnc ℓ Pt) A Wd P (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M initC))
        (fun _ es => Qes es) Binit) :
    let R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (ckaShiftedSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool :=
      redCKAAuthDFShiftedPaperGenProg L B Δcka qep maxSkip l tStarH tStar
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    SessOK w (aEnc ℓ Pt) A Wd P (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M R.init))
      (fun _ y => Qes y.2) Binit := by
  intro R M
  dsimp only [R, redCKAAuthDFShiftedPaperGenProg, compilePureAuxComp]
  refine (liftReC_bind_ok hinit ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.add_zero Binit).le
  rw [liftReC_ret_eq]
  exact (liftReE_pair (liftReE_unit _) (liftReE_var _ .zero)).conseq (fun _ h => h)
    (fun ρ y hp hy => by rcases ρ with _ | ⟨es, _⟩; simpa [envHd] using (hy.2 ▸ hp.2)) le_rfl

/-! ## §3. All 6 `hooksCKAShiftedC` `SessOK` certificates -/

/-- Postcondition for `ckaShiftedStartSendC`: every newly returned sender state `some (_, _, _, ss)`
satisfies `SsInitPost ss`. -/
@[expose] def shiftedStartSendAnsPost (SsInitPost : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote → Prop) :
    Option (Option (ckaStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (Pt × (BitVec 256 × (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote))) → Prop
  | some (_, (_, (_, ss))) => SsInitPost ss
  | none => True

set_option maxHeartbeats 600000 in
/-- **`SessOK` for `ckaShiftedStartSendC l`** (`(hooksCKAShiftedC B l tStarH).startSend`). -/
theorem ckaShiftedStartSendC_sessOK (idOf : Party → IdentityKey) (B0 B l epCap : ℕ)
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hL2 : Fits w (l + 2)) (hEp1 : Fits w (epCap + 1))
    {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI BsBv256 BqCh BqS BqSB BqCr : ℕ}
    (hOps : ShiftedCkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    (hWCh : ∀ x, Wd.q (.inr (.inr .chall)) x ≤ BqCh) (hWS : ∀ x, Wd.q (.inr (.inr .send)) x ≤ BqS)
    (hWSB : ∀ x, Wd.q (.inr (.inr .sendBad)) x ≤ BqSB) (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaShiftedHsTy)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy ckaVpTy))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (γvE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base .γ)))
    (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig))
    (rE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base .ccoins)))
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    {Bh Bp Bt Bγ Bσ Br : ℕ} (hh : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hE))
      (fun _ _ => True) Bh)
    (hp : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) pE))
      (fun _ _ => True) Bp)
    (ht : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) tE))
      (fun _ t => t ≤ epCap) Bt)
    (hγ : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) γvE))
      (fun _ _ => True) Bγ)
    (hσ : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) σE))
      (fun _ _ => True) Bσ)
    (hr : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) rE))
      (fun _ _ => True) Br) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaShiftedSrcIface ℓ Pt) Γ
        (.prod (.opt (.prod (.opt (.base .γ))
          (.prod (.base .t) (.prod (.base .sig) (.base .ss))))) ckaShiftedHsTy) :=
      ckaShiftedStartSendC l hE ctxE pE tE γvE σE rE
    SessOK w (aEnc ℓ Pt) A Wd P (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M c))
      (fun _ y => shiftedStartSendAnsPost SsInitPost y.1)
      ((Bh + Bp + Bt + Bγ + Bσ + Br) + max (max (max BqCh BqS) BqSB + (BqCr + 2 * BprngUp + BfsInitS))
          (BsBv256 + (6 * BckaSend + 2 * BprngUp + BfsInitS))) := by
  intro M c
  have h1 : Fits w 1 := lt_of_le_of_lt (by omega) hEp1
  have hL0 : Fits w l := lt_of_le_of_lt (by omega) hL2
  have hL1 : Fits w (l + 1) := lt_of_le_of_lt (by omega) hL2
  dsimp only [c, ckaShiftedStartSendC, compilePureAuxComp]
  let argsT : Ty (ckaSrcSig ℓ Pt) :=
    .prod ckaShiftedHsTy (.prod .bool (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig)
      (.opt (.base .ccoins))))))
  refine liftReC_bind_ok (I := ckaTargetIface ℓ Pt)
    (Qa := fun _ (a : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) argsT).denote) =>
      a.2.2.1 ≤ epCap)
    (Bc := Bh + Bp + Bt + Bγ + Bσ + Br)
    (Bk := max (max (max BqCh BqS) BqSB + (BqCr + 2 * BprngUp + BfsInitS))
      (BsBv256 + (6 * BckaSend + 2 * BprngUp + BfsInitS)))
    (by
      rw [liftReC_ret_eq]
      exact (liftReE_pair hh (liftReE_pair hp (liftReE_pair ht (liftReE_pair hγ (liftReE_pair hσ hr))))).conseq
        (fun _ h => h) (fun _ _ _ hy => hy.2.2.1) (by omega))
    ?_
  refine (liftReC_caseOpt (I := ckaTargetIface ℓ Pt) (Qe := fun _ _ => True) (Qa := fun _ _ => True)
    (Be := 0) (Bbody := max (max (max BqCh BqS) BqSB + (BqCr + 2 * BprngUp + BfsInitS))
      (BsBv256 + (6 * BckaSend + 2 * BprngUp + BfsInitS)))
    ((liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ _))))) <~T le_rfl)
    (fun _ _ _ _ => trivial) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
  · -- `γv0 = none`
    refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True)
      (Bc := max (max BqCh BqS) BqSB) (Bk := BqCr + 2 * BprngUp + BfsInitS) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
    · refine (liftReC_caseOpt (I := ckaTargetIface ℓ Pt) (Qe := fun _ _ => True) (Qa := fun _ _ => True)
        (Be := 0) (Bbody := max (max BqCh BqS) BqSB)
        ((liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ _)))))) <~T le_rfl)
        (fun _ _ _ _ => trivial)
        ((liftReC_ite (I := ckaTargetIface ℓ Pt) (Bb := 0) (Bbody := max (max BqCh BqS) BqSB)
          ((liftReE_eqN (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var _ _))))
            (liftReE_nat _ (l + 1) hL1)) <~T le_rfl)
          ((liftReC_ckaQuery idOf B0 hw64 hPt .chall (Ba := 0) hWCh (.fst (.snd (.var .zero)))
            ((liftReE_fst (liftReE_snd (liftReE_var _ _))) <~T le_rfl)) <~T (by omega))
          ((liftReC_ckaQuery idOf B0 hw64 hPt .send (Ba := 0) hWS (.fst (.snd (.var .zero)))
            ((liftReE_fst (liftReE_snd (liftReE_var _ _))) <~T le_rfl)) <~T (by omega))) <~T (by omega))
        ((liftReC_ckaQuery idOf B0 hw64 hPt .sendBad (Ba := 0) hWSB
          (.pair (.fst (.snd (.var (.succ .zero)))) (.var .zero))
          ((liftReE_pair (liftReE_fst (liftReE_snd (liftReE_var _ _))) (liftReE_var _ _)) <~T le_rfl)) <~T (by omega))) <~T (by omega)
    refine (liftReC_caseOpt (I := ckaTargetIface ℓ Pt) (Qe := fun _ _ => True) (Qa := fun _ _ => True)
      (Be := 0) (Bbody := BqCr + 2 * BprngUp + BfsInitS)
      ((liftReE_var _ _) <~T le_rfl)
      (fun _ _ _ _ => trivial)
      (by
        rw [liftReC_ret_eq]
        exact (liftReE_pair (liftReE_none _) (liftReE_fst (liftReE_var _ _))).conseq
          (fun _ h => h) (fun _ y _ ⟨hn, _⟩ => by rw [hn]; trivial) (by omega))
      ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
    let Γti : List (Ty (ckaSrcSig ℓ Pt)) :=
      (.prod (.base .t) (.base .i)) :: (.opt (.prod (.base .t) (.base .i))) :: argsT :: Γ
    have hAuxTi : ∀ ρ : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γti),
        (((P (envTl (envTl (envTl ρ))) ∧ (envHd (envTl (envTl ρ))).2.2.1 ≤ epCap) ∧ True) ∧ True) ∧ True →
        ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γti) = (idOf .A, idOf .B) := by
      intro ρ h; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩; exact haux r h.1.1.1.1
    refine (liftReC_ite (I := ckaTargetIface ℓ Pt) (Bb := 0) (Bbody := BqCr + 2 * BprngUp + BfsInitS)
      ((liftReE_not (liftReE_lt (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var _ (.succ (.succ .zero))))))
        (liftReE_nat _ (l + 2) hL2))) <~T le_rfl)
      ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
    · -- `l + 2 ≤ t0`
      refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (Qa := fun _ _ => True)
        (Bc := BqCr) (Bk := 2 * BprngUp + BfsInitS)
        ((liftReC_ckaQuery idOf B0 hw64 hPt .corr (Ba := 0) hWCr (Γ := Γti)
          (.fst (.snd (.var (.succ (.succ .zero)))))
          (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) M (Γ := Γti)
            (.fst (.snd (.var (.succ (.succ .zero))))) (Q := fun _ _ => True)
            trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))) <~T (Nat.zero_add BqCr).le)
        ?_) <~
          (show BqCr + (2 * BprngUp + BfsInitS) ≤ BqCr + 2 * BprngUp + BfsInitS by omega)
      refine (liftReC_caseOpt (I := ckaTargetIface ℓ Pt) (Qe := fun _ _ => True) (Qa := fun _ _ => True)
        (Be := 0) (Bbody := 2 * BprngUp + BfsInitS)
        ((liftReE_var _ _) <~T le_rfl)
        (fun _ _ _ _ => trivial)
        (by
          rw [liftReC_ret_eq]
          let eRetNone : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) ((.opt (.base .γ)) :: Γti)
              (.prod (.opt (.prod (.opt (.base .γ))
                (.prod (.base .t) (.prod (.base .sig) (.base .ss))))) ckaShiftedHsTy) :=
            .pair .none (ckaShiftedSetCache (.fst (.var (.succ (.succ (.succ .zero)))))
              (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))
              (.some (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))))
          refine (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) M eRetNone
            (Q := fun _ y => shiftedStartSendAnsPost SsInitPost y.1)
            (by simp [eRetNone, ckaShiftedSetCache, ExprOps])
            (fun _ _ _ => by simp [eRetNone, ckaShiftedSetCache, compilePureAuxExpr, exprFitsW])
            (fun _ _ _ => trivial)) <~ (Nat.zero_le _))
        ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
      rw [liftReC_ret_eq]
      let Γ4 : List (Ty (ckaSrcSig ℓ Pt)) := (.base .γ) :: (.opt (.base .γ)) :: Γti
      let P4 : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ4) → Prop :=
        fun ρ => P (envTl (envTl (envTl (envTl (envTl ρ)))))
      have hAux4 : ∀ ρ, P4 ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ4) = (idOf .A, idOf .B) := by
        intro ρ h
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩⟩⟩
        exact haux r h
      let vArgs4 : Var Γ4 argsT := .succ (.succ (.succ (.succ .zero)))
      let vTi4 : Var Γ4 (.prod (.base .t) (.base .i)) := .succ (.succ .zero)
      let eP4 := Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γ4) CKAOp.prngUp
        (.pair (.fst (.snd (.snd (.snd (.snd (.var vArgs4)))))) (.snd (.var vTi4)))
      have hP4 := (liftReE_ckaOp .prngUp hOps.prngUp (Γ := Γ4) (P := P4)
        (a := .pair (.fst (.snd (.snd (.snd (.snd (.var vArgs4)))))) (.snd (.var vTi4)))
        ((liftReE_pair (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ _))))))
          (liftReE_snd (liftReE_var _ _))) <~T le_rfl)
        hAux4) <~T (Nat.zero_add BprngUp).le
      have hSS4 := liftReE_ckaOp .fsInitSender hOps.fsInitSender (Γ := Γ4) (P := P4) (a := .snd eP4)
        ((liftReE_snd hP4) <~T le_rfl) hAux4
      let eH1_4 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ4 ckaShiftedHsTy :=
        ckaShiftedSetCache (.fst (.var vArgs4)) (.fst (.snd (.snd (.var vArgs4))))
          (.some (.pair (.fst (.var vTi4)) (.snd (.var vTi4))))
      have hH1_4 := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := aEnc ℓ Pt) M (Γ := Γ4)
        (P := P4) (A := A) (Wd := Wd) eH1_4 (Q := fun _ _ => True)
        (by simp [eH1_4, ckaShiftedSetCache, ExprOps])
        (fun _ _ _ => by simp [eH1_4, ckaShiftedSetCache, compilePureAuxExpr, exprFitsW])
        (fun _ _ _ => trivial)
      exact (liftReE_pair (liftReE_some (liftReE_pair (liftReE_some (liftReE_var P4 .zero))
          (liftReE_pair (liftReE_fst (liftReE_var P4 (.succ (.succ .zero))))
            (liftReE_pair (liftReE_fst hP4) hSS4))))
        hH1_4).conseq
        (fun _ h => h.1.1.1.1.1.1.1)
        (fun _ y _ hy => by
          rcases hy.1 with ⟨⟨_, _, _, ss⟩, h1, hEq⟩
          rw [hEq]; exact h1.2.2.2) (by omega)
    · -- `¬(l + 2 ≤ t0)` → `if leN (t0 + 1) (nat l)`
      refine (liftReC_ite (I := ckaTargetIface ℓ Pt) (Bb := 0) (Bbody := BqCr + 2 * BprngUp + BfsInitS)
        ((liftReE_not (liftReE_lt (liftReE_nat _ l hL0) (liftReE_add
            ((liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var _ (.succ (.succ .zero)))))).conseq
              (Q' := fun _ (x : ℕ) => x ≤ epCap)
              (fun _ h => h)
              (fun ρ t hp htEq => by
                rcases htEq with ⟨_, ⟨_, ⟨a0, h0, rfl⟩, rfl⟩, rfl⟩
                have ha0 : a0 = envHd (envTl (envTl ρ)) := by
                  rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact h0
                rw [ha0]; exact hp.1.1.1.1.2) le_rfl)
            (liftReE_nat _ 1 h1)
            (fun _ x y _ hx hy => by subst hy; exact lt_of_le_of_lt (Nat.succ_le_succ hx) hEp1)))) <~T le_rfl)
        ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
      · -- `t0 + 1 ≤ l`: query `corr` and update `γPre`
        refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (Qa := fun _ _ => True)
          (Bc := BqCr) (Bk := 2 * BprngUp + BfsInitS)
          ((liftReC_ckaQuery idOf B0 hw64 hPt .corr (Ba := 0) hWCr (Γ := Γti)
            (.fst (.snd (.var (.succ (.succ .zero)))))
            (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) M (Γ := Γti)
              (.fst (.snd (.var (.succ (.succ .zero))))) (Q := fun _ _ => True)
              trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))) <~T (Nat.zero_add BqCr).le)
          ?_) <~
            (show BqCr + (2 * BprngUp + BfsInitS) ≤ BqCr + 2 * BprngUp + BfsInitS by omega)
        refine (liftReC_caseOpt (I := ckaTargetIface ℓ Pt) (Qe := fun _ _ => True) (Qa := fun _ _ => True)
          (Be := 0) (Bbody := 2 * BprngUp + BfsInitS)
          ((liftReE_var _ _) <~T le_rfl)
          (fun _ _ _ _ => trivial)
          (by
            rw [liftReC_ret_eq]
            let eRetNone : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) ((.opt (.base .γ)) :: Γti)
                (.prod (.opt (.prod (.opt (.base .γ))
                  (.prod (.base .t) (.prod (.base .sig) (.base .ss))))) ckaShiftedHsTy) :=
              .pair .none (ckaShiftedSetCache (.fst (.var (.succ (.succ (.succ .zero)))))
                (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))
                (.some (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))))
            refine (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) M eRetNone
              (Q := fun _ y => shiftedStartSendAnsPost SsInitPost y.1)
              (by simp [eRetNone, ckaShiftedSetCache, ExprOps])
              (fun _ _ _ => by simp [eRetNone, ckaShiftedSetCache, compilePureAuxExpr, exprFitsW])
              (fun _ _ _ => trivial)) <~ (Nat.zero_le _))
          ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
        rw [liftReC_ret_eq]
        let Γ4 : List (Ty (ckaSrcSig ℓ Pt)) := (.base .γ) :: (.opt (.base .γ)) :: Γti
        let P4 : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ4) → Prop :=
          fun ρ => P (envTl (envTl (envTl (envTl (envTl ρ)))))
        have hAux4 : ∀ ρ, P4 ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ4) = (idOf .A, idOf .B) := by
          intro ρ h
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩⟩⟩
          exact haux r h
        let vArgs4 : Var Γ4 argsT := .succ (.succ (.succ (.succ .zero)))
        let vTi4 : Var Γ4 (.prod (.base .t) (.base .i)) := .succ (.succ .zero)
        let eP4 := Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γ4) CKAOp.prngUp
          (.pair (.fst (.snd (.snd (.snd (.snd (.var vArgs4)))))) (.snd (.var vTi4)))
        have hP4 := (liftReE_ckaOp .prngUp hOps.prngUp (Γ := Γ4) (P := P4)
          (a := .pair (.fst (.snd (.snd (.snd (.snd (.var vArgs4)))))) (.snd (.var vTi4)))
          ((liftReE_pair (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ _))))))
            (liftReE_snd (liftReE_var _ _))) <~T le_rfl)
          hAux4) <~T (Nat.zero_add BprngUp).le
        have hSS4 := liftReE_ckaOp .fsInitSender hOps.fsInitSender (Γ := Γ4) (P := P4) (a := .snd eP4)
          ((liftReE_snd hP4) <~T le_rfl) hAux4
        let eH1Pre_4 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ4 ckaShiftedHsTy :=
          ckaShiftedSetΓPre
            (ckaShiftedSetCache (.fst (.var vArgs4)) (.fst (.snd (.snd (.var vArgs4))))
              (.some (.pair (.fst (.var vTi4)) (.snd (.var vTi4)))))
            (.fst (.snd (.var vArgs4))) (.some (.var .zero))
        have hH1Pre_4 := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := aEnc ℓ Pt) M
          (Γ := Γ4) (P := P4) (A := A) (Wd := Wd) eH1Pre_4 (Q := fun _ _ => True)
          (by simp [eH1Pre_4, ckaShiftedSetΓPre, ckaShiftedSetCache, pSet, ExprOps, Expr.v0])
          (fun _ _ _ => by
            simp only [eH1Pre_4, ckaShiftedSetΓPre, ckaShiftedSetCache, compilePureAuxExpr, exprFitsW]
            exact ⟨⟨⟨trivial, trivial, trivial, trivial⟩, trivial⟩,
              exprFitsW_pSet (by simp [compilePureAuxExpr, exprFitsW]) trivial trivial⟩)
          (fun _ _ _ => trivial)
        exact (liftReE_pair (liftReE_some (liftReE_pair (liftReE_none (I := ckaTargetIface ℓ Pt)
              (t := mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.base .γ)) P4)
            (liftReE_pair (liftReE_fst (liftReE_var P4 (.succ (.succ .zero))))
              (liftReE_pair (liftReE_fst hP4) hSS4))))
          hH1Pre_4).conseq
          (fun _ h => h.1.1.1.1.1.1.1.1)
          (fun _ y _ hy => by
            rcases hy.1 with ⟨⟨_, _, _, ss⟩, h1, hEq⟩
            rw [hEq]; exact h1.2.2.2) (by omega)
      · -- `t0 = l + 1` (neither `l + 2 ≤ t0` nor `t0 + 1 ≤ l`)
        rw [liftReC_ret_eq]
        let Pti : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γti) → Prop :=
          fun ρ => P (envTl (envTl (envTl ρ)))
        have hAuxPti : ∀ ρ, Pti ρ →
            ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γti) = (idOf .A, idOf .B) := by
          intro ρ h; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩; exact haux r h
        let vArgs2 : Var Γti argsT := .succ (.succ .zero)
        let eP2 := Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γti) CKAOp.prngUp
          (.pair (.fst (.snd (.snd (.snd (.snd (.var vArgs2)))))) (.snd (.var .zero)))
        have hP2 := (liftReE_ckaOp .prngUp hOps.prngUp (Γ := Γti) (P := Pti)
          (a := .pair (.fst (.snd (.snd (.snd (.snd (.var vArgs2)))))) (.snd (.var .zero)))
          ((liftReE_pair (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ _))))))
            (liftReE_snd (liftReE_var _ _))) <~T le_rfl)
          hAuxPti) <~T (Nat.zero_add BprngUp).le
        have hSS2 := liftReE_ckaOp .fsInitSender hOps.fsInitSender (Γ := Γti) (P := Pti) (a := .snd eP2)
          ((liftReE_snd hP2) <~T le_rfl)
          hAuxPti
        let eH1_2 : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γti ckaShiftedHsTy :=
          ckaShiftedSetCache (.fst (.var vArgs2)) (.fst (.snd (.snd (.var vArgs2))))
            (.some (.pair (.fst (.var .zero)) (.snd (.var .zero))))
        have hH1_2 := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := aEnc ℓ Pt) M
          (Γ := Γti) (P := Pti) (A := A) (Wd := Wd)
          eH1_2 (Q := fun _ _ => True)
          (by simp [eH1_2, ckaShiftedSetCache, ExprOps])
          (fun _ _ _ => by simp [eH1_2, ckaShiftedSetCache, compilePureAuxExpr, exprFitsW])
          (fun _ _ _ => trivial)
        exact (liftReE_pair (liftReE_some (liftReE_pair (liftReE_none (I := ckaTargetIface ℓ Pt)
              (t := mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.base .γ)) Pti)
            (liftReE_pair (liftReE_fst (liftReE_var Pti .zero)) (liftReE_pair (liftReE_fst hP2) hSS2))))
          hH1_2).conseq
          (fun _ h => h.1.1.1.1.1.1)
          (fun _ y _ hy => by
            rcases hy.1 with ⟨⟨_, _, _, ss⟩, h1, hEq⟩
            rw [hEq]; exact h1.2.2.2) (by omega)
  · -- `γv0 = some γ`
    refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True)
      (Bc := BsBv256) (Bk := 6 * BckaSend + 2 * BprngUp + BfsInitS)
      (by
        refine (liftReC_caseOpt (I := ckaTargetIface ℓ Pt)
          (Qe := fun _ _ => True) (Qa := fun _ _ => True) (Q := fun _ _ => True)
          (Be := 0) (Bbody := BsBv256)
          ((liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ _)))))) <~T le_rfl)
          (fun _ _ _ _ => trivial)
          (liftReC_ckaSamp_ccoins (idOf := idOf) (B0 := B0) (Γ := (.base .γ) :: argsT :: Γ)
            (Bs := BsBv256) (A := A) (Wd := Wd) hw64 hBv)
          (by
            rw [liftReC_ret_eq]
            exact (liftReE_var (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) _ .zero) <~T (Nat.zero_le BsBv256))) <~T (Nat.zero_add BsBv256).le)
      ?_) <~
      (show BsBv256 + (6 * BckaSend + 2 * BprngUp + BfsInitS) ≤
        max (max (max BqCh BqS) BqSB + (BqCr + 2 * BprngUp + BfsInitS))
          (BsBv256 + (6 * BckaSend + 2 * BprngUp + BfsInitS)) by omega)
    rw [liftReC_ret_eq]
    let Γs : List (Ty (ckaSrcSig ℓ Pt)) := (.base .ccoins) :: (.base .γ) :: argsT :: Γ
    let Ps : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γs) → Prop :=
      fun ρ => ((P (envTl (envTl (envTl ρ))) ∧ (envHd (envTl (envTl ρ))).2.2.1 ≤ epCap) ∧ True) ∧ True
    have hAuxS : ∀ ρ, Ps ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γs) = (idOf .A, idOf .B) := by
      intro ρ h; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩; exact haux r h.1.1.1
    let eC := Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γs)
      CKAOp.ckaSend (.pair (.var (.succ .zero)) (.var .zero))
    have hC := (liftReE_ckaOp .ckaSend hOps.ckaSend (Γ := Γs) (P := Ps)
      (a := .pair (.var (.succ .zero)) (.var .zero))
      ((liftReE_pair (liftReE_var _ _) (liftReE_var _ _)) <~T le_rfl) hAuxS) <~T (Nat.zero_add BckaSend).le
    let eP := Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γs) CKAOp.prngUp
      (.pair (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ .zero)))))))) (.snd (.snd eC)))
    have hP := (liftReE_ckaOp .prngUp hOps.prngUp (Γ := Γs) (P := Ps)
      (a := .pair (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ .zero)))))))) (.snd (.snd eC)))
      ((liftReE_pair (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ _))))))
        (liftReE_snd (liftReE_snd hC))) <~T (Nat.zero_add BckaSend).le)
      hAuxS) <~T le_rfl
    have hSS := liftReE_ckaOp .fsInitSender hOps.fsInitSender (Γ := Γs) (P := Ps) (a := .snd eP)
      ((liftReE_snd hP) <~T le_rfl) hAuxS
    exact (liftReE_pair (liftReE_some (liftReE_pair (liftReE_some (liftReE_fst hC))
        (liftReE_pair (liftReE_fst (liftReE_snd hC)) (liftReE_pair (liftReE_fst hP) hSS))))
      (liftReE_pair (liftReE_tset (liftReE_fst (liftReE_fst (liftReE_var Ps (.succ (.succ .zero)))))
          (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var Ps (.succ (.succ .zero))))))
          (liftReE_some (liftReE_pair (liftReE_fst (liftReE_snd hC)) (liftReE_snd (liftReE_snd hC)))))
        (liftReE_snd (liftReE_fst (liftReE_var Ps (.succ (.succ .zero))))))).conseq
      (fun _ h => h)
      (fun _ y _ hy => by
        rcases hy.1 with ⟨⟨_, _, _, ss⟩, h1, hEq⟩
        rw [hEq]; exact h1.2.2.2) (by omega)

/-- Postcondition for `ckaShiftedStartRecvC`: every newly returned receiver state
`some (some (_, (_, rs)))` satisfies `RsInitPost rs`. -/
@[expose] def shiftedStartRecvAnsPost
    (RsInitPost : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop) :
    Option (Option (Option (ckaStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (BitVec 256 × (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote))) → Prop
  | some (some (_, (_, rs))) => RsInitPost rs
  | _ => True

/-- **`SessOK` for `ckaStartRecvAnsE ⟨true, none, tStarH⟩`** (used inside `ckaShiftedStartRecvC`). -/
theorem ckaStartRecvAnsE_sessOK (idOf : Party → IdentityKey) (B0 B tStarH : ℕ) (htStarH : Fits w tStarH)
    {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR BfsSend BfsRecv BeqT BlamI : ℕ}
    (hOps : ShiftedCkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHsTy)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (γvE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base .γ)))
    (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig))
    (tnE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .t))
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    {Bh Bt Bγ Bσ Btn : ℕ} (hh : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hE))
      (fun _ _ => True) Bh)
    (ht : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) tE))
      (fun _ _ => True) Bt)
    (hγ : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) γvE))
      (fun _ _ => True) Bγ)
    (hσ : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) σE))
      (fun _ _ => True) Bσ)
    (htn : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) tnE))
      (fun _ _ => True) Btn) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    SessOK w (aEnc ℓ Pt) A Wd P
      (lRE (ckaTargetIface ℓ Pt) hw0
        (compilePureAuxExpr M (ckaStartRecvAnsE ⟨true, none, tStarH⟩ hE tE γvE σE tnE)))
      (fun _ y => shiftedStartRecvAnsPost RsInitPost y)
      ((Bh + (Bt + (Bγ + (Bσ + Btn)))) + (BeqT + (3 * BckaRecv + 2 * BprngUp + BfsInitR))) := by
  intro M
  dsimp only [ckaStartRecvAnsE, compilePureAuxExpr]
  let argsT : Ty (ckaSrcSig ℓ Pt) :=
    .prod ckaHsTy (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .t))))
  refine liftReE_letE (liftReE_pair hh (liftReE_pair ht (liftReE_pair hγ (liftReE_pair hσ htn)))) ?_
  let Γ₁ : List (Ty (ckaSrcSig ℓ Pt)) := argsT :: Γ
  let P₁ : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ₁) → Prop :=
    fun ρ => P (envTl ρ) ∧ (True ∧ True ∧ True ∧ True ∧ True)
  have hHonest : SessOK w (aEnc ℓ Pt) A Wd P₁ (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr M
          (Expr.caseOpt (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
            (.tget (.fst .v0) (.fst (.snd .v0))) .none
            (.ite (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.eqT (.pair (.fst .v0)
                (.snd (.snd (.snd (.snd (.var (.succ .zero))))))))
              (.some (.snd .v0)) .none) :
            Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ₁ (.opt (.base .i)))))
      (fun _ _ => True) BeqT := by
    dsimp only [compilePureAuxExpr]
    refine (liftReE_caseOpt (liftReE_tget (liftReE_fst (liftReE_var _ .zero))
        (liftReE_fst (liftReE_snd (liftReE_var _ .zero))))
      (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
      ((liftReE_none _).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) (Nat.zero_le BeqT))
      ?_).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (Nat.zero_add BeqT).le
    let Γeq : List (Ty (ckaSrcSig ℓ Pt)) := (.prod (.base .t) (.base .i)) :: Γ₁
    have hEqOp := (liftReE_ckaOp .eqT hOps.eqT (Γ := Γeq) (P := fun ρ => P₁ (envTl ρ) ∧ True)
      (a := .pair (.fst (.var .zero)) (.snd (.snd (.snd (.snd (.var (.succ .zero)))))))
      ((liftReE_pair (liftReE_fst (liftReE_var _ .zero))
        (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ (.succ .zero))))))) <~T le_rfl)
      (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, r⟩⟩; exact haux r h.1.1)) <~T (Nat.zero_add BeqT).le
    exact (liftReE_ite hEqOp ((liftReE_some (liftReE_snd (liftReE_var _ .zero))) <~T le_rfl)
      ((liftReE_none _) <~T le_rfl)) <~T (Nat.add_zero BeqT).le
  refine liftReE_caseOpt hHonest (Qa := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
  · -- `honest = none`
    refine (liftReE_ite (liftReE_and (liftReE_bool _ true)
        (liftReE_eqN (liftReE_fst (liftReE_snd (liftReE_var _ .zero))) (liftReE_nat _ tStarH htStarH)))
      ?_
      ((liftReE_some (liftReE_none _)).conseq
        (fun _ _ => trivial) (fun _ y _ hy => by rcases hy with ⟨_, rfl, rfl⟩; trivial)
        (Nat.zero_le _))).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
    refine (liftReE_caseOpt (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var _ .zero))))
      (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
      ((liftReE_none _).conseq (fun _ _ => trivial) (fun _ y _ hy => by rw [hy]; trivial) (Nat.zero_le _))
      ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
    let Γg : List (Ty (ckaSrcSig ℓ Pt)) := (.base .γ) :: Γ₁
    let Pg : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γg) → Prop :=
      fun ρ => (P₁ (envTl ρ) ∧ True) ∧ True
    have hAuxG : ∀ ρ, Pg ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γg) = (idOf .A, idOf .B) := by
      intro ρ h; rcases ρ with _ | ⟨_, _ | ⟨_, r⟩⟩; exact haux r h.1.1.1
    let eK := Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γg) CKAOp.ckaReceive
      (.pair (.var .zero) (.snd (.snd (.snd (.snd (.var (.succ .zero)))))))
    have hK := (liftReE_ckaOp .ckaReceive hOps.ckaReceive (Γ := Γg) (P := Pg)
      (a := .pair (.var .zero) (.snd (.snd (.snd (.snd (.var (.succ .zero)))))))
      ((liftReE_pair (liftReE_var _ .zero)
        (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ (.succ .zero))))))) <~T le_rfl) hAuxG) <~T (Nat.zero_add BckaRecv).le
    let eP := Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γg) CKAOp.prngUp
      (.pair (.fst (.snd (.snd (.snd (.var (.succ .zero)))))) (.snd eK))
    have hP := (liftReE_ckaOp .prngUp hOps.prngUp (Γ := Γg) (P := Pg)
      (a := .pair (.fst (.snd (.snd (.snd (.var (.succ .zero)))))) (.snd eK))
      ((liftReE_pair (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ (.succ .zero))))))
        (liftReE_snd hK)) <~T (Nat.zero_add BckaRecv).le) hAuxG) <~T le_rfl
    have hRS := liftReE_ckaOp .fsInitReceiver hOps.fsInitReceiver (Γ := Γg) (P := Pg) (a := .snd eP)
      ((liftReE_snd hP) <~T le_rfl) hAuxG
    exact (liftReE_some (liftReE_some (liftReE_pair (liftReE_some (liftReE_fst hK))
        (liftReE_pair (liftReE_fst hP) hRS)))).conseq
      (fun _ h => h)
      (fun _ y _ hy => by
        rcases hy with ⟨_, ⟨⟨γv, σ, rs⟩, h1, rfl⟩, rfl⟩
        exact h1.2.2) (by omega)
  · -- `honest = some ik`
    let Γik : List (Ty (ckaSrcSig ℓ Pt)) := (.base .i) :: Γ₁
    let Pik : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γik) → Prop :=
      fun ρ => P₁ (envTl ρ) ∧ True
    have hAuxIk : ∀ ρ, Pik ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γik) = (idOf .A, idOf .B) := by
      intro ρ h; rcases ρ with _ | ⟨_, _ | ⟨_, r⟩⟩; exact haux r h.1.1
    let eP := Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γik) CKAOp.prngUp
      (.pair (.fst (.snd (.snd (.snd (.var (.succ .zero)))))) (.var .zero))
    have hP := (liftReE_ckaOp .prngUp hOps.prngUp (Γ := Γik) (P := Pik)
      (a := .pair (.fst (.snd (.snd (.snd (.var (.succ .zero)))))) (.var .zero))
      ((liftReE_pair (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ (.succ .zero))))))
        (liftReE_var _ .zero)) <~T le_rfl) hAuxIk) <~T (Nat.zero_add BprngUp).le
    have hRS := liftReE_ckaOp .fsInitReceiver hOps.fsInitReceiver (Γ := Γik) (P := Pik) (a := .snd eP)
      ((liftReE_snd hP) <~T le_rfl) hAuxIk
    have hGv : SessOK w (aEnc ℓ Pt) A Wd Pik (lRE (ckaTargetIface ℓ Pt) hw0
          (.caseOpt (.fst (.snd (.snd (.var (.succ .zero))))) .none (.some (.fst (compilePureAuxExpr M
              (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
                (Γ := (.base .γ) :: Γik) CKAOp.ckaReceive
                (.pair (.var .zero) (.snd (.snd (.snd (.snd (.var (.succ (.succ .zero))))))))))))))
        (fun _ _ => True) BckaRecv := by
      refine (liftReE_caseOpt (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var _ (.succ .zero)))))
        (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
        ((liftReE_none _).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) (Nat.zero_le _))
        ?_).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
      let Γg2 : List (Ty (ckaSrcSig ℓ Pt)) := (.base .γ) :: Γik
      have hK2 := (liftReE_ckaOp .ckaReceive hOps.ckaReceive (Γ := Γg2) (P := fun ρ => Pik (envTl ρ) ∧ True)
        (a := .pair (.var .zero) (.snd (.snd (.snd (.snd (.var (.succ (.succ .zero))))))))
        ((liftReE_pair (liftReE_var _ .zero) (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd
            (liftReE_var _ (.succ (.succ .zero)))))))) <~T le_rfl)
        (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩; exact haux r h.1.1.1)) <~T (Nat.zero_add BckaRecv).le
      exact (liftReE_some (liftReE_fst hK2)) <~T le_rfl
    exact (liftReE_some (liftReE_some (liftReE_pair hGv (liftReE_pair (liftReE_fst hP) hRS)))).conseq
      (fun _ h => h)
      (fun _ y _ hy => by
        rcases hy with ⟨_, ⟨⟨γv, σ, rs⟩, h1, rfl⟩, rfl⟩
        exact h1.2.2) (by omega)

/-- **`SessOK` for `ckaShiftedStartRecvC tStarH`** (`(hooksCKAShiftedC B l tStarH).startRecv`). -/
theorem ckaShiftedStartRecvC_sessOK (idOf : Party → IdentityKey) (B0 B tStarH : ℕ) (htStarH : Fits w tStarH)
    {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR BfsSend BfsRecv BeqT BlamI : ℕ}
    (hOps : ShiftedCkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaShiftedHsTy)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy ckaVpTy))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (γvE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base .γ)))
    (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig))
    (tnE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .t))
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    {Qh} {Bh Bt Bγ Bσ Btn : ℕ} (hh : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hE)) Qh Bh)
    (ht : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) tE))
      (fun _ _ => True) Bt)
    (hγ : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) γvE))
      (fun _ _ => True) Bγ)
    (hσ : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) σE))
      (fun _ _ => True) Bσ)
    (htn : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) tnE))
      (fun _ _ => True) Btn) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaShiftedSrcIface ℓ Pt) Γ
        (.prod (.opt (.opt (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .rs))))) ckaShiftedHsTy) :=
      ckaShiftedStartRecvC tStarH hE ctxE pE tE γvE σE tnE
    SessOK w (aEnc ℓ Pt) A Wd P (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M c))
      (fun ρ y => shiftedStartRecvAnsPost RsInitPost y.1 ∧ Qh ρ y.2)
      (((Bh + (Bt + (Bγ + (Bσ + Btn)))) + (BeqT + (3 * BckaRecv + 2 * BprngUp + BfsInitR))) + Bh) := by
  intro M c
  dsimp only [c, ckaShiftedStartRecvC, compilePureAuxComp]
  rw [liftReC_ret_eq]
  have hAns := ckaStartRecvAnsE_sessOK idOf B0 B tStarH htStarH hOps (.fst hE) tE γvE σE tnE haux
    ((liftReE_fst hh) <~T le_rfl) ht hγ hσ htn
  exact (liftReE_pair hAns hh) <~ le_rfl

/-- **`SessOK` for `ckaShiftedFsSendC`** (`1× fsSend` macro call, exact `FsSendPre` → `FsSendPost`). -/
theorem ckaShiftedFsSendC_sessOK (idOf : Party → IdentityKey) (B0 B : ℕ)
    {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR BfsSend BfsRecv BeqT BlamI : ℕ}
    (hOps : ShiftedCkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaShiftedHsTy)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy ckaVpTy))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (ssE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .ss))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.prod .nat (.opt (.base .t))))
    (mE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .msg))
    (pairE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.prod (.base .msg) (.base .msg))))
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)) {Qss Qhdr Qm Qh}
    {Bh Bss Bhdr Bm : ℕ} (hh : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hE)) Qh Bh)
    (hss : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) ssE)) Qss Bss)
    (hhdr : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hdrE)) Qhdr Bhdr)
    (hm : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) mE)) Qm Bm)
    (hPre : ∀ ρ ss hdr m, P ρ → Qss ρ ss → Qhdr ρ hdr → Qm ρ m → FsSendPre (ss, hdr, m)) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaShiftedSrcIface ℓ Pt) Γ
        (.prod (.opt (.prod (.base .ss) (.base .ct))) ckaShiftedHsTy) :=
      ckaShiftedFsSendC hE ctxE pE tE ssE hdrE mE pairE
    SessOK w (aEnc ℓ Pt) A Wd P (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M c))
      (fun ρ y =>
        (∃ ss hdr m out, Qss ρ ss ∧ Qhdr ρ hdr ∧ Qm ρ m ∧ FsSendPost (ss, hdr, m) out ∧ y.1 = some out) ∧ Qh ρ y.2)
      ((Bss + (Bhdr + Bm)) + BfsSend + Bh) := by
  intro M c
  dsimp only [c, ckaShiftedFsSendC, compilePureAuxComp]
  rw [liftReC_ret_eq]
  have hOp := liftReE_ckaOp_rel .fsSend hOps.fsSend (a := .pair ssE (.pair hdrE mE))
    (liftReE_pair hss (liftReE_pair hhdr hm)) (fun ρ x hp ⟨h1, h2, h3⟩ => hPre ρ x.1 x.2.1 x.2.2 hp h1 h2 h3) haux
  exact (liftReE_pair (liftReE_some hOp) hh).conseq (fun _ h => h)
    (fun ρ y _ ⟨⟨out, ⟨⟨ss, hdr, m⟩, ⟨h1, h2, h3⟩, hPost⟩, hEq⟩, hQh⟩ =>
      ⟨⟨ss, hdr, m, out, h1, h2, h3, hPost, hEq⟩, hQh⟩) le_rfl

/-- **`SessOK` for `ckaShiftedFsRecvC B`** (`1× fsReceive B` macro call, exact `FsRecvPre` → `FsRecvPost`). -/
theorem ckaShiftedFsRecvC_sessOK (idOf : Party → IdentityKey) (B0 B : ℕ)
    {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR BfsSend BfsRecv BeqT BlamI : ℕ}
    (hOps : ShiftedCkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaShiftedHsTy)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy ckaVpTy))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (rsE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .rs))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.prod .nat (.opt (.base .t))))
    (eE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .ct))
    (recE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt cRecTy))
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)) {Qrs Qhdr Qe Qh}
    {Bh Brs Bhdr Be : ℕ} (hh : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hE)) Qh Bh)
    (hrs : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) rsE)) Qrs Brs)
    (hhdr : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hdrE)) Qhdr Bhdr)
    (he : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) eE)) Qe Be)
    (hPre : ∀ ρ rs hdr e, P ρ → Qrs ρ rs → Qhdr ρ hdr → Qe ρ e → FsRecvPre (rs, hdr, e)) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaShiftedSrcIface ℓ Pt) Γ
        (.prod (.opt (.opt (.prod (.base .rs) (.prod .nat (.base .msg))))) ckaShiftedHsTy) :=
      ckaShiftedFsRecvC B hE ctxE pE tE rsE hdrE eE recE
    SessOK w (aEnc ℓ Pt) A Wd P (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M c))
      (fun ρ y =>
        (∃ rs hdr e out, Qrs ρ rs ∧ Qhdr ρ hdr ∧ Qe ρ e ∧ FsRecvPost (rs, hdr, e) out ∧ y.1 = some out) ∧ Qh ρ y.2)
      ((Brs + (Bhdr + Be)) + BfsRecv + Bh) := by
  intro M c
  dsimp only [c, ckaShiftedFsRecvC, compilePureAuxComp]
  rw [liftReC_ret_eq]
  have hOp := liftReE_ckaOp_rel (.fsReceive B) hOps.fsReceive (a := .pair rsE (.pair hdrE eE))
    (liftReE_pair hrs (liftReE_pair hhdr he)) (fun ρ x hp ⟨h1, h2, h3⟩ => hPre ρ x.1 x.2.1 x.2.2 hp h1 h2 h3) haux
  exact (liftReE_pair (liftReE_some hOp) hh).conseq (fun _ h => h)
    (fun ρ y _ ⟨⟨out, ⟨⟨rs, hdr, e⟩, ⟨h1, h2, h3⟩, hPost⟩, hEq⟩, hQh⟩ =>
      ⟨⟨rs, hdr, e, out, h1, h2, h3, hPost, hEq⟩, hQh⟩) le_rfl

/-- Two virtual party tuples `v₁, v₂ : ckaVpTy` agree on every field except `γ` (`v.2.2.2.2.1`). -/
@[expose] def vpSameShape
    (v₁ v₂ : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaVpTy).denote) : Prop :=
  v₁.1 = v₂.1 ∧ v₁.2.1 = v₂.2.1 ∧ v₁.2.2.1 = v₂.2.2.1 ∧ v₁.2.2.2.1 = v₂.2.2.2.1 ∧
    v₁.2.2.2.2.2.1 = v₂.2.2.2.2.2.1 ∧ v₁.2.2.2.2.2.2 = v₂.2.2.2.2.2.2

/-- **`SessOK` for `ckaShiftedCommitC l`** (`0` `CKAOp` calls; optional `receive` + `corr` queries;
preserves `vpSameShape` identically from `newE`!). -/
theorem ckaShiftedCommitC_sessOK (idOf : Party → IdentityKey) (B0 l epCap : ℕ)
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hL2 : Fits w (l + 2)) (hEp1 : Fits w (epCap + 1)) {BqR BqCr : ℕ}
    (hWR : ∀ x, Wd.q (.inr (.inr .receive)) x ≤ BqR) (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaShiftedHsTy)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy ckaVpTy))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (oldE newE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaVpTy)
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {Qnew} {Bh Bp Bold Bnew : ℕ} (hh : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0
        (compilePureAuxExpr (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hE))
      (fun _ _ => True) Bh)
    (hp : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) pE))
      (fun _ _ => True) Bp)
    (hold : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) oldE))
      (fun _ _ => True) Bold)
    (hnew : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) newE)) Qnew Bnew)
    (htc : ∀ ρ v, P ρ → Qnew ρ v → v.2.2.2.2.2.2 ≤ epCap) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaShiftedSrcIface ℓ Pt) Γ
        (.prod (.opt ckaVpTy) ckaShiftedHsTy) :=
      ckaShiftedCommitC l hE ctxE pE oldE newE
    SessOK w (aEnc ℓ Pt) A Wd P (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M c))
      (fun ρ y => ∀ v, y.1 = some v → ∃ v0, Qnew ρ v0 ∧ vpSameShape v v0)
      ((Bh + Bp + Bold + Bnew) + (BqR + BqCr)) := by
  intro M c
  have h1 : Fits w 1 := lt_of_le_of_lt (by omega) hEp1
  have hL0 : Fits w l := lt_of_le_of_lt (by omega) hL2
  dsimp only [c, ckaShiftedCommitC, compilePureAuxComp]
  let argsT : Ty (ckaSrcSig ℓ Pt) := .prod ckaShiftedHsTy (.prod .bool (.prod ckaVpTy ckaVpTy))
  let Qout : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) →
      (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod (.opt ckaVpTy) ckaShiftedHsTy)).denote →
      Prop :=
    fun ρ y => ∀ v, y.1 = some v → ∃ v0, Qnew ρ v0 ∧ vpSameShape v v0
  refine liftReC_bind_ok (I := ckaTargetIface ℓ Pt)
    (Qa := fun ρ (a : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) argsT).denote) =>
      Qnew ρ a.2.2.2)
    (Qb := Qout)
    (Bc := Bh + Bp + Bold + Bnew) (Bk := BqR + BqCr)
    (by
      rw [liftReC_ret_eq]
      exact (liftReE_pair hh (liftReE_pair hp (liftReE_pair hold hnew))).conseq
        (fun _ h => h) (fun _ _ _ h => h.2.2.2) (by omega))
    ?_
  refine (liftReC_ite (I := ckaTargetIface ℓ Pt) (Bb := 0) (Bbody := BqR + BqCr) (liftReE_and (liftReE_lt
        (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd
          (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var _ _))))))))))
        (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd
          (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ _)))))))))))
      (liftReE_not (liftReE_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True) (Be := 0) (Bbody := 0)
          ((liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd
            (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var _ _))))))))) <~T le_rfl)
          (fun _ _ _ _ => trivial)
          ((liftReE_bool _ false) <~T le_rfl)
          ((liftReE_bool _ true) <~T le_rfl))))
    ?_
    (by
      rw [liftReC_ret_eq]
      let eElse : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (argsT :: Γ)
          (.prod (.opt ckaVpTy) ckaShiftedHsTy) :=
        .pair (.some (.snd (.snd (.snd (.var .zero))))) (.fst (.var .zero))
      refine (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) M (Γ := argsT :: Γ)
        (P := fun ρ => Qnew (envTl ρ) (envHd ρ).2.2.2)
        eElse
        (Q := fun ρ y => Qout (envTl ρ) y)
        (by simp [eElse, ExprOps])
        (fun _ _ _ => by simp [eElse, compilePureAuxExpr, exprFitsW])
        (fun ρ h _ => by
          rcases ρ with _ | ⟨⟨h0, p0, old0, new0⟩, r⟩
          exact fun v hv => ⟨new0, h, by
            cases Option.some.inj hv; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)).conseq
        (fun ρ h => h.1.2)
        (fun _ _ _ h => h) (Nat.zero_le _))).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
  refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True) (Bc := BqR) (Bk := BqCr)
    ((liftReC_ckaQuery idOf B0 hw64 hPt .receive (Ba := 0) hWR (.fst (.snd (.var .zero)))
      ((liftReE_fst (liftReE_snd (liftReE_var _ _))) <~T le_rfl)) <~T (Nat.zero_add _).le)
    ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) le_rfl
  refine (liftReC_caseOpt (I := ckaTargetIface ℓ Pt)
    (Qe := fun _ _ => True) (Qa := fun _ _ => True) (Be := 0) (Bbody := BqCr)
    ((liftReE_var _ _) <~T le_rfl) (fun _ _ _ _ => trivial) (by
      rw [liftReC_ret_eq]
      exact (liftReE_pair (liftReE_none _) (liftReE_fst (liftReE_var _ (.succ .zero)))).conseq
        (fun _ h => h) (fun _ _ _ ⟨hn, _⟩ v hv => by rw [hn] at hv; cases hv) (Nat.zero_le _))
    ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
  refine (liftReC_ite (I := ckaTargetIface ℓ Pt) (Bb := 0) (Bbody := BqCr) ((liftReE_not (liftReE_lt
      (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd
        (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ (.succ (.succ .zero))))))))))))
      (liftReE_nat _ (l + 2) hL2))) <~T (by omega))
    ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
  · -- `l + 2 ≤ vpTcurNat new0`
    refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True) (Bc := BqCr) (Bk := 0)
      ((liftReC_ckaQuery idOf B0 hw64 hPt .corr (Ba := 0) hWCr (Γ := .unit :: (.opt .unit) :: argsT :: Γ)
        (.fst (.snd (.var (.succ (.succ .zero)))))
        (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) M (Γ := .unit :: (.opt .unit) :: argsT :: Γ)
          (.fst (.snd (.var (.succ (.succ .zero))))) (Q := fun _ _ => True)
          trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))) <~T (Nat.zero_add _).le)
      ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.add_zero _).le
    refine (liftReC_caseOpt (I := ckaTargetIface ℓ Pt)
      (Qe := fun _ _ => True) (Qa := fun _ _ => True) (Be := 0) (Bbody := 0)
      ((liftReE_var _ _) <~T le_rfl)
      (fun _ _ _ _ => trivial)
      (by
        rw [liftReC_ret_eq]
        exact (liftReE_pair (liftReE_none _) (liftReE_fst (liftReE_var _ (.succ (.succ (.succ .zero)))))).conseq
          (fun _ h => h) (fun _ _ _ ⟨hn, _⟩ v hv => by rw [hn] at hv; cases hv) le_rfl)
      ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) le_rfl
    rw [liftReC_ret_eq]
    let eSet : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        ((.base .γ) :: (.opt (.base .γ)) :: .unit :: (.opt .unit) :: argsT :: Γ)
        (.prod (.opt ckaVpTy) ckaShiftedHsTy) :=
      .pair (.some (vpSetΓ (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))) (.some (.var .zero))))
        (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
    refine (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) M
      (Γ := (.base .γ) :: (.opt (.base .γ)) :: .unit :: (.opt .unit) :: argsT :: Γ)
      (P := fun ρ => Qnew (envTl (envTl (envTl (envTl (envTl ρ)))))
        (envHd (envTl (envTl (envTl (envTl ρ))))).2.2.2)
      eSet
      (Q := fun ρ y => Qout (envTl (envTl (envTl (envTl (envTl ρ))))) y)
      (by simp [eSet, vpSetΓ, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat, ExprOps, Expr.v0])
      (fun _ _ _ => by
        simp [eSet, vpSetΓ, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat,
          compilePureAuxExpr, exprFitsW, Expr.v0])
      (fun ρ h _ => by
        rcases ρ with _ | ⟨γ', _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨h0, p0, old0, new0⟩, r⟩⟩⟩⟩⟩
        exact fun v hv => ⟨new0, h, by
          cases Option.some.inj hv; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)).conseq
      (fun ρ h => h.1.1.1.1.1.1.2)
      (fun _ _ _ h => h) le_rfl
  · -- `¬(l + 2 ≤ vpTcurNat new0)` → `if leN (vpTcurNat new0 + 1) (nat l)`
    refine (liftReC_ite (I := ckaTargetIface ℓ Pt) (Bb := 0) (Bbody := BqCr)
      ((liftReE_not (liftReE_lt (liftReE_nat _ l hL0) (liftReE_add
          ((liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd
            (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ (.succ (.succ .zero)))))))))))).conseq
            (Q' := fun _ (tc : ℕ) => tc ≤ epCap)
            (fun _ h => h)
            (fun ρ tc hp htcEq => by
              rcases htcEq with ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨a0, h0, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨h0', p0', old0', new0'⟩, r⟩⟩⟩
              change a0 = (h0', p0', old0', new0') at h0; subst h0
              exact htc r new0' hp.1.1.1.1.1 hp.1.1.1.1.2) le_rfl)
          (liftReE_nat _ 1 h1)
          (fun _ x y _ hx hy => by subst hy; exact lt_of_le_of_lt (Nat.succ_le_succ hx) hEp1)))) <~T le_rfl)
      ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
    · -- `vpTcurNat new0 + 1 ≤ l`: query `corr` and update `γPre`
      refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True) (Bc := BqCr) (Bk := 0)
        ((liftReC_ckaQuery idOf B0 hw64 hPt .corr (Ba := 0) hWCr (Γ := .unit :: (.opt .unit) :: argsT :: Γ)
          (.fst (.snd (.var (.succ (.succ .zero)))))
          (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) M (Γ := .unit :: (.opt .unit) :: argsT :: Γ)
            (.fst (.snd (.var (.succ (.succ .zero))))) (Q := fun _ _ => True)
            trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))) <~T (Nat.zero_add _).le)
        ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.add_zero _).le
      refine (liftReC_caseOpt (I := ckaTargetIface ℓ Pt)
        (Qe := fun _ _ => True) (Qa := fun _ _ => True) (Be := 0) (Bbody := 0)
        ((liftReE_var _ _) <~T le_rfl)
        (fun _ _ _ _ => trivial)
        (by
          rw [liftReC_ret_eq]
          exact (liftReE_pair (liftReE_none _) (liftReE_fst (liftReE_var _ (.succ (.succ (.succ .zero)))))).conseq
            (fun _ h => h) (fun _ _ _ ⟨hn, _⟩ v hv => by rw [hn] at hv; cases hv) le_rfl)
        ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) le_rfl
      rw [liftReC_ret_eq]
      let ePre : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
          ((.base .γ) :: (.opt (.base .γ)) :: .unit :: (.opt .unit) :: argsT :: Γ)
          (.prod (.opt ckaVpTy) ckaShiftedHsTy) :=
        .pair (.some (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))
          (ckaShiftedSetΓPre (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
            (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero))))))) (.some (.var .zero)))
      refine (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) M
        (Γ := (.base .γ) :: (.opt (.base .γ)) :: .unit :: (.opt .unit) :: argsT :: Γ)
        (P := fun ρ => Qnew (envTl (envTl (envTl (envTl (envTl ρ)))))
          (envHd (envTl (envTl (envTl (envTl ρ))))).2.2.2)
        ePre
        (Q := fun ρ y => Qout (envTl (envTl (envTl (envTl (envTl ρ))))) y)
        (by simp [ePre, ckaShiftedSetΓPre, pSet, ExprOps, Expr.v0])
        (fun _ _ _ => by
          dsimp only [ePre, ckaShiftedSetΓPre, compilePureAuxExpr, exprFitsW]
          exact ⟨trivial, trivial, exprFitsW_pSet trivial trivial trivial⟩)
        (fun ρ h _ => by
          rcases ρ with _ | ⟨γ', _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨h0, p0, old0, new0⟩, r⟩⟩⟩⟩⟩
          exact fun v hv => ⟨new0, h, by
            cases Option.some.inj hv; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)).conseq
        (fun ρ h => h.1.1.1.1.1.1.1.2)
        (fun _ _ _ h => h) le_rfl
    · -- `else`: `return (some new0, h0)`
      rw [liftReC_ret_eq]
      let eRet : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (.unit :: (.opt .unit) :: argsT :: Γ)
          (.prod (.opt ckaVpTy) ckaShiftedHsTy) :=
        .pair (.some (.snd (.snd (.snd (.var (.succ (.succ .zero))))))) (.fst (.var (.succ (.succ .zero))))
      refine (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) M (Γ := .unit :: (.opt .unit) :: argsT :: Γ)
        (P := fun ρ => Qnew (envTl (envTl (envTl ρ))) (envHd (envTl (envTl ρ))).2.2.2)
        eRet
        (Q := fun ρ y => Qout (envTl (envTl (envTl ρ))) y)
        (by simp [eRet, ExprOps])
        (fun _ _ _ => by simp [eRet, compilePureAuxExpr, exprFitsW])
        (fun ρ h _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨h0, p0, old0, new0⟩, r⟩⟩⟩
          exact fun v hv => ⟨new0, h, by
            cases Option.some.inj hv; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)).conseq
        (fun ρ h => h.1.1.1.1.1.2)
        (fun _ _ _ h => h) (Nat.zero_le _)

/-- Structural equality between revealed party state `ps` and virtual party `vp` on all fields
except `γ` (preserving `(id, root, vS, vR, curCkaMsg, tcur)` for arm-2 `Fig8DFROutBound`!). -/
@[expose] def psSameShapeAsVp
    (ps : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (vpTy (γvT := .base .γ) (svT := .base .sig) (ssvT := .base .ss) (vrT := .tbl (.opt (.base .rs))))).denote)
    (vp : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaVpTy).denote) : Prop :=
  ps.1 = vp.1 ∧ ps.2.1 = vp.2.1 ∧ ps.2.2.1 = vp.2.2.1 ∧ ps.2.2.2.1 = vp.2.2.2.1 ∧
    ps.2.2.2.2.2.1 = vp.2.2.2.2.2.1 ∧ ps.2.2.2.2.2.2 = vp.2.2.2.2.2.2

/-- **`SessOK` for `ckaShiftedRevealC l`** (`0` `CKAOp` calls; at most `1` `CKATag.corr` query;
preserves `psSameShapeAsVp` for `fig8DFROutBound_arm2_of_skippedSum`!). -/
theorem ckaShiftedRevealC_sessOK (idOf : Party → IdentityKey) (B0 l epCap : ℕ)
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hL0 : Fits w l) (hEp1 : Fits w (epCap + 1))
    {BqCr : ℕ} (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr) {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaShiftedHsTy)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy ckaVpTy))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (vpE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaVpTy)
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {Qh Qvp} {Bh Bp Bvp : ℕ} (hh : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hE)) Qh Bh)
    (hp : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) pE))
      (fun _ _ => True) Bp)
    (hvp : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) vpE)) Qvp Bvp)
    (htc : ∀ ρ v, P ρ → Qvp ρ v → v.2.2.2.2.2.2 ≤ epCap) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaShiftedSrcIface ℓ Pt) Γ
        (.prod (.opt (vpTy (γvT := .base .γ) (svT := .base .sig)
          (ssvT := .base .ss) (vrT := .tbl (.opt (.base .rs))))) ckaShiftedHsTy) :=
      ckaShiftedRevealC l hE ctxE pE vpE
    SessOK w (aEnc ℓ Pt) A Wd P (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M c))
      (fun ρ y =>
        (∀ ps, y.1 = some ps → ∃ vp, Qvp ρ vp ∧ psSameShapeAsVp ps vp) ∧ Qh ρ y.2)
      ((Bh + Bp + Bvp) + BqCr) := by
  intro M c
  have h1 : Fits w 1 := lt_of_le_of_lt (by omega) hEp1
  dsimp only [c, ckaShiftedRevealC, compilePureAuxComp]
  let argsT : Ty (ckaSrcSig ℓ Pt) := .prod ckaShiftedHsTy (.prod .bool ckaVpTy)
  let Qout : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) →
      (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod (.opt (vpTy (γvT := .base .γ) (svT := .base .sig)
          (ssvT := .base .ss) (vrT := .tbl (.opt (.base .rs))))) ckaShiftedHsTy)).denote → Prop :=
    fun ρ y => (∀ ps, y.1 = some ps → ∃ vp, Qvp ρ vp ∧ psSameShapeAsVp ps vp) ∧ Qh ρ y.2
  refine liftReC_bind_ok (I := ckaTargetIface ℓ Pt)
    (Qa := fun ρ (a : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) argsT).denote) =>
      Qh ρ a.1 ∧ Qvp ρ a.2.2)
    (Qb := Qout)
    (Bc := Bh + Bp + Bvp) (Bk := BqCr)
    (by
      rw [liftReC_ret_eq]
      exact (liftReE_pair hh (liftReE_pair hp hvp)).conseq
        (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) (by omega))
    ?_
  refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True) (Bc := BqCr) (Bk := 0)
    ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.add_zero BqCr).le
  · refine (liftReC_caseOpt (I := ckaTargetIface ℓ Pt)
      (Qe := fun _ _ => True) (Qa := fun _ _ => True) (Q := fun _ _ => True)
      (Be := 0) (Bbody := BqCr)
      ((liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd
        (liftReE_snd (liftReE_snd (liftReE_var _ .zero)))))))) <~T le_rfl)
      (fun _ _ _ _ => trivial)
      ?_
      (by
        rw [liftReC_ret_eq]
        exact (liftReE_some (liftReE_var _ .zero)) <~T (Nat.zero_le _))).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
    refine (liftReC_ite (I := ckaTargetIface ℓ Pt) (Bb := 0) (Bbody := BqCr)
      ((liftReE_not (liftReE_lt (liftReE_nat _ l hL0) (liftReE_add
          ((liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd
            (liftReE_snd (liftReE_snd (liftReE_var _ .zero))))))))).conseq
            (Q' := fun _ (tc : ℕ) => tc ≤ epCap)
            (fun _ h => h)
            (fun ρ tc hp htcEq => by
              rcases htcEq with ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨a0, h0, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              rcases ρ with _ | ⟨⟨h0', p0', vp0'⟩, r⟩
              change a0 = (h0', p0', vp0') at h0; subst h0
              exact htc r vp0' hp.1.1 hp.1.2.2) le_rfl)
          (liftReE_nat _ 1 h1)
          (fun _ x y _ hx hy => by subst hy; exact lt_of_le_of_lt (Nat.succ_le_succ hx) hEp1)))) <~T le_rfl)
      (by
        rw [liftReC_ret_eq]
        let ePget : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (argsT :: Γ) (.opt (.base .γ)) :=
          pGet (.snd (.fst (.var .zero))) (.fst (.snd (.var .zero)))
        exact (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) M ePget (Q := fun _ _ => True)
          (by simp [ePget, pGet, ExprOps, Expr.v0])
          (fun _ _ _ => exprFitsW_pGet trivial trivial)
          (fun _ _ _ => trivial)) <~T (Nat.zero_le _))
      ((liftReC_ckaQuery idOf B0 hw64 hPt .corr (Ba := 0) hWCr (Γ := argsT :: Γ) (.fst (.snd (.var .zero)))
        ((liftReE_fst (liftReE_snd (liftReE_var (I := ckaTargetIface ℓ Pt) _ .zero))) <~T le_rfl)) <~T (Nat.zero_add _).le)) <~T (Nat.zero_add _).le
  · refine (liftReC_caseOpt (I := ckaTargetIface ℓ Pt)
      (Qe := fun _ _ => True) (Qa := fun _ _ => True) (Be := 0) (Bbody := 0)
      ((liftReE_var _ .zero) <~T le_rfl)
      (fun _ _ _ _ => trivial)
      (by
        rw [liftReC_ret_eq]
        exact (liftReE_pair (liftReE_none _) (liftReE_fst (liftReE_var _ (.succ .zero)))).conseq (fun _ h => h)
          (fun ρ y hp hy => by
            rcases ρ with _ | ⟨_, _ | ⟨⟨h0, p0, vp0⟩, r⟩⟩
            have h2 : y.2 = h0 := by
              rcases hy.2 with ⟨a0, h0Eq, hy2⟩
              exact hy2.trans (congrArg Prod.fst h0Eq)
            exact ⟨(fun _ hv => by rw [hy.1] at hv; cases hv), (by rw [h2]; exact hp.1.1.2.1)⟩) le_rfl)
      ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) le_rfl
    rw [liftReC_ret_eq]
    let eReal : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        ((.base .γ) :: (.opt (.base .γ)) :: argsT :: Γ)
        (.prod (.opt (vpTy (γvT := .base .γ) (svT := .base .sig)
          (ssvT := .base .ss) (vrT := .tbl (.opt (.base .rs))))) ckaShiftedHsTy) :=
      .pair
        (.some (realPartyE (.snd (.snd (.var (.succ (.succ .zero))))) (.var .zero)
          (vpRoot (.snd (.snd (.var (.succ (.succ .zero))))))
          (vpVS (.snd (.snd (.var (.succ (.succ .zero))))))
          (vpVR (.snd (.snd (.var (.succ (.succ .zero))))))))
        (.fst (.var (.succ (.succ .zero))))
    refine (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) M (Γ := (.base .γ) :: (.opt (.base .γ)) :: argsT :: Γ)
      (P := fun ρ => Qh (envTl (envTl (envTl ρ))) (envHd (envTl (envTl ρ))).1 ∧
        Qvp (envTl (envTl (envTl ρ))) (envHd (envTl (envTl ρ))).2.2)
      eReal
      (Q := fun ρ y => Qout (envTl (envTl (envTl ρ))) y)
      (by simp [eReal, realPartyE, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat, ExprOps, Expr.v0])
      (fun _ _ _ => by
        simp [eReal, realPartyE, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat,
          compilePureAuxExpr, exprFitsW, Expr.v0])
      (fun ρ h _ => by
        rcases ρ with _ | ⟨γ, _ | ⟨_, _ | ⟨⟨h0, p0, vp0⟩, r⟩⟩⟩
        exact ⟨fun ps hps => ⟨vp0, h.2, by
          cases Option.some.inj hps; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, h.1⟩)).conseq
      (fun ρ h => h.1.1.2)
      (fun _ _ _ h => h) le_rfl

/-! ## §4. `0`-work `finish` & `modeCfgEC` `SessOK` certificates -/

/-- **`0`-work `SessOK` for `(redCKAAuthDFShiftedPaperGenProg …).finish`** (`authOutE`). -/
theorem redCKAAuthDFShiftedPaperGenProg_finish_sessOK
    (idOf : Party → IdentityKey) (B0 L B Δcka qep maxSkip l tStarH tStar : ℕ)
    (h2 : Fits w 2) (hL : Fits w L) (htStar : Fits w tStar)
    (hDelta : Fits w (2 + Δcka)) (hlDelta : Fits w (l - 1 + (2 + Δcka)))
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [ckaShiftedEsTy, .bool]) → Prop} :
    let R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (ckaShiftedSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool :=
      redCKAAuthDFShiftedPaperGenProg L B Δcka qep maxSkip l tStarH tStar
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    SessOK w (aEnc ℓ Pt) A Wd P (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M R.finish))
      (fun _ _ => True) 0 := by
  intro R M
  dsimp only [R, redCKAAuthDFShiftedPaperGenProg, compilePureAuxComp]
  rw [liftReC_ret_eq]
  have hlFit : Fits w (l - 1) := lt_of_le_of_lt (by omega) hlDelta
  exact authOutE_sessOK (I := ckaTargetIface ℓ Pt) M (vpT := ckaVpTy) (hsT := ckaShiftedHsTy)
    (Γ := [ckaShiftedEsTy, .bool]) L (2 + Δcka)
    (⟨true, some (l - 1), tStar⟩ : Mode).policy
    (.var .zero : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      [ckaShiftedEsTy, .bool] ckaShiftedEsTy) P
    h2 hL htStar
    (fun x hx => by
      have heq : x = l - 1 := Option.some.inj hx.symm
      subst heq
      exact ⟨hlFit, hDelta, hlDelta⟩)
    trivial
    (fun _ _ _ => trivial)

/-- **`0`-work `SessOK` for `(compilePureAuxRed … (redCKAAuthDFShiftedPaperGenProg …)).finish`**. -/
theorem compileCkaDF_shifted_finish_sessOK
    (idOf : Party → IdentityKey) (B0 L B Δcka qep maxSkip l tStarH tStar : ℕ)
    (h2 : Fits w 2) (hL : Fits w L) (htStar : Fits w tStar)
    (hDelta : Fits w (2 + Δcka)) (hlDelta : Fits w (l - 1 + (2 + Δcka)))
    {Pst : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaShiftedEsTy).denote → Prop} :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (ckaShiftedSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool :=
      redCKAAuthDFShiftedPaperGenProg L B Δcka qep maxSkip l tStarH tStar
    let R' := compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => Pst (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from envHd ρ).1 ∧
        (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from
          envHd ρ).2 = (idOf .A, idOf .B))
      (kitLiftC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 R'.finish)
      (fun _ _ => True) 0 := by
  intro M R R'
  exact ckaDFCompilePureAuxRed_finish_sessOK C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
    (A := A) (Wd := Wd) idOf M.opMacro M.sampMacro M.queryMacro R (Pst := Pst)
    (redCKAAuthDFShiftedPaperGenProg_finish_sessOK idOf B0 L B Δcka qep maxSkip l tStarH tStar
      h2 hL htStar hDelta hlDelta)

end ShiftedHooks


end Computational.Proofs.WordRAM.Session.OuterDFCkaShiftedSOK
