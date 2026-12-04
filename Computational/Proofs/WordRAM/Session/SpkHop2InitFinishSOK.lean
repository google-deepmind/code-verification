/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg  -- proof-setup: allow-public-import hop2InitBodyTrackC, hop2InitPrfTrackC, and hop2HaltedStTy appear in exported Hop-2 init/finish theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2LiftKit  -- proof-setup: allow-public-import SpkLiftCtx, Sat, and aEnc appear in exported Hop-2 invariants and theorems
public import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators  -- proof-setup: allow-public-import GhostSnapTightW appears in exported Hop2GsCoreInv and Hop-2 init theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2PureKit  -- proof-setup: allow-public-import pure expression and ghost-state helpers used across Hop-2 step modules
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Mathlib.Tactic.Linarith

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey currentVersion)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp B BV128 BV256 BV512 Comp Env Expr GhostStT IdKey Iface Ops PK
  PlainT PtT Sig Ty U32 U64 U8 UniformSamplerTag Var atomicPureOps atomicSessionOps atomicSig bits
  coinOnlyIface e2eSessionCodec extractPtPrfBaseIface extractPtPrfIface ghostJoinEval ghostPartsT
  liftRen recvResultT smQT smQenc smRT)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkBobE)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (idKeyPairLitE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (drReceiveAtomicC
  drSendAtomicC emptyE2EIface eval_sessPureOp liftCompCoins liftCompEmpty liftCtx liftExpr liftTy
  renComp renExpr sessCurveOp sessGroupOp sessPtDecOp sessPureOp sessSpqrKemOp sessSymOp wk1Comp
  wk1Expr zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (hop2HaltedStTy
  hop2InitBodyTrackC hop2InitPrfTrackC hstBase hstMk hstSessionTr hstTr hstWires)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (initKemTrackAtomicE
  initV1BraidStAtomicE kemCoinsT kemSentEntryT kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (Hop2Mode auxBad auxCoins auxIdx
  auxLazy auxMade auxMk compCoinToPrf draw256Coin drawBoolCoin hop2AuxTy hop2ChallTy hop2EntryTy
  hop2FullStTy hop2InitAliceE2EE hop2InitArgT hop2InitGsE2EE prfOracleMode prgCoinMode sGroupOp
  sPureOp stAux stChall stGs stMk stS)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.SessionCostedHalt (qepClamp)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bv8_list_len encode_plain_len)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_plain_length)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW gsupp opFitsK
  wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessPureOpSz)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (isSamplePt withAtomicSmp)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (GhostSnapTightW)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit (noPtEqC_liftCompEmpty
 noPtEqC_renameM noPtEqE_liftExpr noPtEqE_renameM ok_extractPrfTag ok_ghostStateJoin
 ok_ptBase ok_ptDh ok_sessionKeyPairGen ok_sessionRootCreateChain
 ok_spqrNegotiateInit ok_spqrV1InitOp renComp_eq_renameM wk1Expr_eq_renameM)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.Hop2LiftCtxExt (ok_caseOpt_any
  ok_caseSum_any ok_ite_any ok_letE ok_pairE ok_renComp ok_renExpr ok_wk1Expr)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt (ok_bool ok_caseOptE ok_consE
  ok_fstE ok_nat ok_nil ok_none ok_pureOpE ok_sndE ok_unit ok_var)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (Hop2LiftCtx hop2CoinLiftCtx
  hop2PtPrfLiftCtx noPtEqC)
open Computational.Proofs.WordRAM.Session.SpkHop2PureKit (fpcPowLe 
 isNoGrowFixedPureE liftExpr_e2eCryptoOp liftExpr_e2ePureOp liftExpr_letE
 liftExpr_none liftExpr_pair liftExpr_some ok_bind_sub ok_eval20 ok_fixedPureE ok_letE_lift
 ok_letE_sub ok_noGrowFixedPureE ok_noGrowPow ok_pairE_lift ok_someE_lift ok_trivial20
 sat_ghostJoinPartsShpW_of_invs)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW SpkLiftCtx
  ghostJoinPartsShpW noPtEqE spkPtPrfLiftCtx_ok_ptPrfQuery)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessRespCap spkSessXF spkSessXI
 spkSessXS)

namespace Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK

/-! ## §2. Mode-Generic Coin Embedding, `Hop2ModeCerts`, Width Helpers, `Hop2Reach`, & Init/Finish `SessOK` -/

section ModeCertsAndHelpers

theorem fits_of_lt64 {w : ℕ} (hw64 : 64 ≤ w) (k : ℕ) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw64)

/-- Automatic upgrade of any `hctx.OK P c Q B` to carry `ValFitsW w (aEnc ℓ Pt) t y` via
`CompFitsVal.compFitsW_val` (`0` extra cost). -/
theorem ok_with_valFitsW {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : hctx.OK P c Q B) :
    hctx.OK P c (fun ρ y => ValFitsW w (aEnc ℓ Pt) t y ∧ Q ρ y) B :=
  { fits := h.fits
    post := fun ρ hp hρ y hy =>
      ⟨compFitsW_val w (aEnc ℓ Pt) hctx.base.A (hctx.liftUqC c) ρ hρ (h.fits ρ hp hρ) y hy,
       h.post ρ hp hρ y hy⟩
    dyn := h.dyn }

/-- Embed any `coinOnlyIface ℓ Pt` computation into `withAtomicSmp I₀` (`rfl` on `prfOracleMode`,
identity on `prgCoinMode`). -/
@[expose] def embedAtomicSmp {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {O : Ops (atomicSig ℓ Pt)}
    {ι₀ : Type} {T₀ : OracleSpec ι₀} (I₀ : Iface (atomicSig ℓ Pt) T₀) :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      Comp O (coinOnlyIface ℓ Pt) Γ t → Comp O (withAtomicSmp I₀) Γ t
  | _, _, .ret e => .ret e
  | _, _, .bind c k => .bind (embedAtomicSmp I₀ c) (embedAtomicSmp I₀ k)
  | _, _, .sample u e => Comp.sample (I := withAtomicSmp I₀) u e
  | _, _, .query q _ => Empty.elim q
  | _, _, .ite b ct cf => .ite b (embedAtomicSmp I₀ ct) (embedAtomicSmp I₀ cf)
  | _, _, .caseOpt e cn cs => .caseOpt e (embedAtomicSmp I₀ cn) (embedAtomicSmp I₀ cs)
  | _, _, .caseSum e cl cr => .caseSum e (embedAtomicSmp I₀ cl) (embedAtomicSmp I₀ cr)
  | _, _, .iter n e body => .iter n e (embedAtomicSmp I₀ body)
  | _, _, .findM K l p => .findM K l (embedAtomicSmp I₀ p)
  | _, _, .anyM K l p => .anyM K l (embedAtomicSmp I₀ p)
  | _, _, .mapM K l f => .mapM K l (embedAtomicSmp I₀ f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l (embedAtomicSmp I₀ p) mk
  | _, _, .foldM K l z f => .foldM K l z (embedAtomicSmp I₀ f)

theorem embedAtomicSmp_empty_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (coinOnlyIface ℓ Pt) Γ t),
      embedAtomicSmp (coinOnlyIface ℓ Pt) c = c
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query q _ => Empty.elim q
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [embedAtomicSmp]
      rw [embedAtomicSmp_empty_eq c, embedAtomicSmp_empty_eq k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [embedAtomicSmp]
      rw [embedAtomicSmp_empty_eq b]

theorem embedAtomicSmp_prf_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (coinOnlyIface ℓ Pt) Γ t),
      embedAtomicSmp (extractPtPrfBaseIface ℓ Pt) c = compCoinToPrf c
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query q _ => Empty.elim q
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [embedAtomicSmp, compCoinToPrf]
      rw [embedAtomicSmp_prf_eq c, embedAtomicSmp_prf_eq k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [embedAtomicSmp, compCoinToPrf]
      rw [embedAtomicSmp_prf_eq b]

theorem embedAtomicSmp_renComp {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι₀ : Type} {T₀ : OracleSpec ι₀} (I₀ : Iface (atomicSig ℓ Pt) T₀) :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O (coinOnlyIface ℓ Pt) Γ t),
      embedAtomicSmp I₀ (renComp ξ c) = renComp ξ (embedAtomicSmp I₀ c)
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ => rfl
  | _, _, _, _, .query q _ => Empty.elim q
  | _, _, _, _, .bind c k | _, _, _, _, .ite _ c k | _, _, _, _, .caseOpt _ c k
  | _, _, _, _, .caseSum _ c k => by
      dsimp only [renComp, embedAtomicSmp]
      rw [embedAtomicSmp_renComp I₀ _ c, embedAtomicSmp_renComp I₀ _ k]
  | _, _, _, _, .iter _ _ b | _, _, _, _, .findM _ _ b | _, _, _, _, .anyM _ _ b
  | _, _, _, _, .mapM _ _ b | _, _, _, _, .consumeFirstM _ _ b _
  | _, _, _, _, .foldM _ _ _ b => by
      dsimp only [renComp, embedAtomicSmp]
      rw [embedAtomicSmp_renComp I₀ _ b]

theorem embedAtomicSmp_wk1Comp {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι₀ : Type} {T₀ : OracleSpec ι₀} (I₀ : Iface (atomicSig ℓ Pt) T₀)
    {a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (c : Comp O (coinOnlyIface ℓ Pt) [a] b) :
    embedAtomicSmp I₀ (wk1Comp (Γ := Γ) c) = wk1Comp (Γ := Γ) (embedAtomicSmp I₀ c) :=
  embedAtomicSmp_renComp I₀ _ c

theorem compCoinToPrf_drSendAtomicC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.prod GhostStT (.prod PlainT BV512))) :
    compCoinToPrf
      (drSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt) inpE) =
    drSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (extractPtPrfIface ℓ Pt) inpE :=
  rfl

theorem compCoinToPrf_drReceiveAtomicC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.prod GhostStT (.prod (B 32) BV256))) :
    compCoinToPrf
      (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt) inpE) =
    drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (extractPtPrfIface ℓ Pt) inpE :=
  rfl

/-- Interface bundle for `ok_drSendAtomicC` and `ok_drReceiveAtomicC` from `SpkHop2SpqrDrSOK`
(`384 * B_wire` slope on `drReceiveAtomicC`). -/
structure DrSimCerts {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) : Prop where
  ok_drSend :
    ∀ {epMax : ℕ}, Fits w (epMax + 1) → epMax + 1 ≤ 2 ^ 144 →
      ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
        (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
          (.prod GhostStT (.prod PlainT BV512))) {Ba : ℕ},
        ctx.OK P (.ret inpE) (fun _ x => GhostSnapTightW ℓ Pt epMax x.1) Ba →
        ctx.OK P
          (drSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (withAtomicSmp ctx.I₀) inpE)
          (fun _ out =>
            GhostSnapTightW ℓ Pt (epMax + 1) out.1 ∧
            (aEnc ℓ Pt (.bytes 32) out.2).length ≤ 18 * ℓ + 2 ^ 20 ∧
            out.2.length ≤ 2 * ℓ + 2 ^ 17)
          (Ba + 16384 * ℓ + 2 ^ 38 + 2 ^ 35)
  ok_drReceive :
    ∀ {epMax : ℕ} (B_wire : ℕ), Fits w (epMax + 1) → epMax + 1 ≤ 2 ^ 144 →
      Fits w (256 * B_wire + 512 * ℓ + 2 ^ 24) →
      ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
        (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
          (.prod GhostStT (.prod (B 32) BV256))) {Ba : ℕ},
        ctx.OK P (.ret inpE)
          (fun _ x => GhostSnapTightW ℓ Pt epMax x.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.1).length ≤ B_wire) Ba →
        ctx.OK P
          (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (withAtomicSmp ctx.I₀) inpE)
          (fun _ out => ∀ g' tOut idxOut pt, out = some (g', (tOut, (idxOut, pt))) →
            GhostSnapTightW ℓ Pt (epMax + 1) g' ∧ tOut ≤ epMax + 1 ∧ idxOut ≤ 2 ^ 32)
          (Ba + 384 * B_wire + 8192 * ℓ + 2 ^ 39 + 2 ^ 37)

/-- Mode-generic `Hop2LiftCtx` certificates covering both `prgCoinMode` (`#28`) and `prfOracleMode`
(`#29`). -/
structure Hop2ModeCerts {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (withAtomicSmp hctx.base.I₀)) : Prop where
  embedCoin_eq : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t),
    M.embedCoin c = embedAtomicSmp hctx.base.I₀ c
  embedCoin_drSendAtomicC : ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.prod GhostStT (.prod PlainT BV512))),
    M.embedCoin
      (drSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt) inpE) =
    drSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (withAtomicSmp hctx.base.I₀) inpE
  embedCoin_drReceiveAtomicC : ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.prod GhostStT (.prod (B 32) BV256))),
    M.embedCoin
      (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt) inpE) =
    drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (withAtomicSmp hctx.base.I₀) inpE
  ok_stepC : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (c1E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ BV256)
    (qE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ PtT)
    (_ : noPtEqE c1E = true) (_ : noPtEqE qE = true) {B1 Bq : ℕ},
    hctx.base.OK P (.ret c1E) (fun _ _ => True) B1 →
    hctx.base.OK P (.ret qE) (fun _ _ => True) Bq →
    hctx.OK P (M.stepC c1E qE) (fun _ _ => True) (B1 + Bq + 2 ^ 27)

/-- `Hop2ModeCerts` instance for `#28` (`hop2CoinLiftCtx` + `prgCoinMode`). -/
theorem hop2PrgModeCerts {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Hop2ModeCerts (hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      prgCoinMode := by
  refine ⟨(fun c => (embedAtomicSmp_empty_eq c).symm), (fun _ => rfl), (fun _ => rfl), ?_⟩
  intro Γ P c1E qE hno1 hnoq B1 Bq hc1 hq
  let hctx := hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hno : noPtEqC (prgCoinMode.stepC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) c1E qE) = true := by
    dsimp only [prgCoinMode, noPtEqC, sGroupOp, sessGroupOp, noPtEqE]
    rw [hno1, hnoq]; rfl
  have hpair : hctx.base.OK P (.ret (.pair c1E qE)) (fun _ _ => True) (B1 + Bq) :=
    (SpkLiftCtx.ok_pairE hctx.base c1E qE hc1 hq).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  exact hctx.of_noPtEqC hno
    ((ok_extractPrfTag hctx.base (.pair c1E qE) hpair).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))

/-- `Hop2ModeCerts` instance for `#29` (`hop2PtPrfLiftCtx` + `prfOracleMode`). -/
theorem hop2PrfModeCerts {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Hop2ModeCerts (hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      prfOracleMode := by
  refine ⟨(fun c => (embedAtomicSmp_prf_eq c).symm),
    (fun inpE => compCoinToPrf_drSendAtomicC inpE),
    (fun inpE => compCoinToPrf_drReceiveAtomicC inpE), ?_⟩
  intro Γ P c1E qE _ hnoq B1 Bq _ hq
  let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hno : noPtEqC (prfOracleMode.stepC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) c1E qE) = true := hnoq
  exact hctx.of_noPtEqC hno
    ((spkPtPrfLiftCtx_ok_ptPrfQuery hLaw hWin hPt768 hCapFit qE hq).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))

theorem ok_drawBool_embed {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    hctx.OK P
      (embedAtomicSmp hctx.base.I₀
        (drawBoolCoin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)))
      (fun _ _ => True) 16 := by
  dsimp only [drawBoolCoin, embedAtomicSmp]
  exact hctx.of_noPtEqC rfl
    ((hctx.base.ok_drawBool (P := P)).conseq (B' := 16) (fun _ h => h) (fun _ _ _ h => h) (by decide))

theorem ok_draw256_embed {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    hctx.OK P
      (embedAtomicSmp hctx.base.I₀
        (draw256Coin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)))
      (fun _ _ => True) 16 := by
  dsimp only [draw256Coin,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.atomicDraw256,
    embedAtomicSmp]
  exact hctx.of_noPtEqC rfl
    ((hctx.base.ok_draw256 (P := P)).conseq (B' := 16) (fun _ h => h) (fun _ _ _ h => h) (by decide))

/-- Extract all Word-RAM width and epoch arithmetic fits from `RAMWordWindow` + `RAMWidthOK`. -/
theorem hop2_fits_bundle {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hℓ : ℓ < 10 ^ 6) :
    Fits w (2 * q + 32) ∧
    2 * q + 32 ≤ 2 ^ 144 ∧
    Fits w (64 * ℓ + 2 ^ 26) ∧
    Fits w (256 * n + 512 * ℓ + 2 ^ 24) ∧
    Fits w (qepClamp qep q + 2) ∧
    Fits w n := by
  have h64 := sessionRAMTimeMax_fits_headroom64 hWin.1 hW
  have h50_lt : 2 ^ 50 * (q + 2) < 2 ^ w :=
    lt_of_le_of_lt ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) h64
  have h2q : 2 * q + 32 ≤ 2 ^ 50 * (q + 2) := by
    have : 32 ≤ 2 ^ 50 := by decide
    nlinarith
  have h2q_fit : Fits w (2 * q + 32) := lt_of_le_of_lt h2q h50_lt
  have h2q_144 : 2 * q + 32 ≤ 2 ^ 144 := by
    have hpow : 2 ^ w ≤ 2 ^ 50 * 2 ^ 142 := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) hWin.2
    have hlt142 : q + 2 < 2 ^ 142 := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h50_lt hpow)
    have h144 : 2 ^ 142 * 4 = 2 ^ 144 := by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← Nat.pow_add]
    have hpos142 : 32 ≤ 2 ^ 142 :=
      (by decide : 32 = 2 ^ 5).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
    nlinarith
  have hCap_le : 64 * ℓ + 2 ^ 26 ≤ 2 ^ 50 * (q + 2) := by
    have : 64 * 10 ^ 6 + 2 ^ 26 ≤ 2 ^ 50 := by decide
    nlinarith
  have hWire_le :
      256 * n + 512 * ℓ + 2 ^ 24 ≤
        2 ^ 50 * (q + 2) + 2 ^ 48 * (q + 2) ^ 2 + 2048 * (w + 1) * (q + 3) * (n + 1) := by
    have h1 : 512 * ℓ + 2 ^ 24 ≤ 2 ^ 50 * (q + 2) := by
      have : 512 * 10 ^ 6 + 2 ^ 24 ≤ 2 ^ 50 := by decide
      nlinarith
    have h2 : 256 * n ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := by
      have hw1 : 1 ≤ w + 1 := Nat.succ_pos w
      have hq3 : 1 ≤ q + 3 := by omega
      have hm1 : 2048 ≤ 2048 * (w + 1) := Nat.le_mul_of_pos_right 2048 hw1
      have hm2 : 2048 ≤ 2048 * (w + 1) * (q + 3) :=
        hm1.trans (Nat.le_mul_of_pos_right _ hq3)
      nlinarith
    omega
  have hqep : qepClamp qep q + 2 ≤ 2 * q + 32 := by
    unfold qepClamp; omega
  have hn_le : n ≤ 256 * n + 512 * ℓ + 2 ^ 24 := by omega
  exact ⟨h2q_fit, h2q_144, lt_of_le_of_lt hCap_le h50_lt, lt_of_le_of_lt hWire_le h64,
    lt_of_le_of_lt hqep h2q_fit, lt_of_le_of_lt hn_le (lt_of_le_of_lt hWire_le h64)⟩

/-- `ValFitsW` on `(e2eSessionCodec ℓ Pt).qenc t` plus wire bit-length bound `≤ n` on `.dl`/`.ij`. -/
theorem valFitsW_smQT {ℓ w n : ℕ} (Pt : Type) [BitCodec Pt]
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hnFit : Fits w n)
    (t : (SessG ℓ).Domain) (ht : (BitCodec.encode t).length ≤ n) :
    ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t) ∧
    (∀ pB c, (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inl (pB, c))) →
      (aEnc ℓ Pt (.bytes 32) c).length ≤ n) ∧
    (∀ pB c, (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr (.inl (pB, c)))) →
      (aEnc ℓ Pt (.bytes 32) c).length ≤ n) := by
  have hPlainFit : ∀ m : Plain ℓ, ValFitsW w (aEnc ℓ Pt) PlainT m := fun m => by
    change Fits w (BitCodec.encode m).length
    rw [encode_plain_len ℓ m]
    exact fits_of_lt64 hw64 _ (by omega)
  have hOpt512Fit : ∀ r : Option (BitVec 512), ValFitsW w (aEnc ℓ Pt) (.opt BV512) r
    | none => trivial
    | some v => by
        change Fits w (BitCodec.encode v).length
        rw [encode_bv_length]
        exact fits_of_lt64 hw64 _ (by decide)
  rcases t with ((((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p)
  · exact ⟨⟨trivial, hPlainFit m, hOpt512Fit r⟩,
      (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  · exact ⟨⟨trivial, hPlainFit m0, hPlainFit m1, hOpt512Fit r⟩,
      (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  · have hcLen : (aEnc ℓ Pt (.bytes 32) c).length ≤ n := by
      change (BitCodec.encode c).length ≤ n
      change (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n at ht
      simp only [List.length_cons, List.length_append] at ht
      omega
    exact ⟨⟨trivial, lt_of_le_of_lt hcLen hnFit⟩,
      (fun _ c' h => by cases h; exact hcLen),
      (fun _ _ h => nomatch h)⟩
  · have hcLen : (aEnc ℓ Pt (.bytes 32) c).length ≤ n := by
      change (BitCodec.encode c).length ≤ n
      change (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n at ht
      simp only [List.length_cons, List.length_append] at ht
      omega
    exact ⟨⟨trivial, lt_of_le_of_lt hcLen hnFit⟩,
      (fun _ _ h => nomatch h),
      (fun _ c' h => by cases h; exact hcLen)⟩
  · exact ⟨trivial, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩

end ModeCertsAndHelpers

/-! ### `Hop2Reach` State Invariant, Inhabitation, Finish, & Init `SessOK` -/

section Hop2ReachAndInit

/-- Mode-generic dynamic state invariant on `hop2HaltedStTy ℓ Pt` indexed by remaining query budget
`rem ≤ q` (`done := q - rem`), shared identically by `#28` (`hop2PrgRedK`) and `#29` (`hop2PrfRedK`). -/
@[expose] def Hop2GsCoreInv (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (done : ℕ)
    (gs : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) : Prop :=
  GhostSnapTightW ℓ Pt (2 * done + 2) gs.1.1 ∧
  GhostSnapTightW ℓ Pt (2 * done + 2) gs.1.2 ∧
  gs.2.2.2.1.1 ≤ 2 * done + 2 ∧
  gs.2.2.2.1.2 ≤ 2 * done + 2 ∧
  gs.2.2.2.2.1.1 ≤ done ∧
  gs.2.2.2.2.1.2 ≤ done ∧
  (∀ m, gs.2.2.2.2.2.1 = some m → m ≤ 2 * done + 2) ∧
  gs.2.2.2.2.2.2.1.length ≤ done ∧
  (∀ r ∈ gs.2.2.2.2.2.2.1,
    r.1.2.1 ≤ 2 * done + 2 ∧ (aEnc ℓ Pt (.bytes 32) r.2.2.1).length ≤ 18 * ℓ + 2 ^ 20) ∧
  gs.2.2.2.2.2.2.2.1.length ≤ done ∧
  gs.2.2.2.2.2.2.2.2.1.length ≤ done ∧
  gs.2.2.2.2.2.2.2.2.2.2.1.length ≤ done ∧
  gs.2.2.2.2.2.2.2.2.2.2.2.length ≤ done

@[expose] def Hop2AuxCoreInv {ℓ : ℕ} {Pt : Type} (done : ℕ)
    (aux : (hop2AuxTy ℓ Pt).denote) : Prop :=
  aux.1.length ≤ done ∧
  aux.2.1.length ≤ done + 1 ∧
  (∀ j, aux.2.2.1.1 = some j → j ≤ 2 * done + 1) ∧
  (∀ j, aux.2.2.1.2 = some j → j ≤ 2 * done + 1)

@[expose] def Hop2TrCoreInv (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (done : ℕ)
    (tr : (kemTrackT ℓ Pt).denote) : Prop :=
  (aEnc ℓ Pt (.bytes 32) tr.2.2.1.1).length ≤ 2 ^ 20 ∧
  (aEnc ℓ Pt (.bytes 32) tr.2.2.1.2).length ≤ 2 ^ 20 ∧
  (∀ e ∈ tr.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧
  (∀ i, tr.2.2.2.2.1.1 i ≤ done ∧ tr.2.2.2.2.1.2 i ≤ done)

@[expose] def Hop2WiresCoreInv (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (done : ℕ)
    (wires : List (Bytes × Bool)) : Prop :=
  wires.length ≤ done ∧
  (∀ wp ∈ wires, (aEnc ℓ Pt (.bytes 32) wp.1).length ≤ 18 * ℓ + 2 ^ 20)

@[expose] def Hop2CoreInv (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (done : ℕ)
    (st : (hop2HaltedStTy ℓ Pt).denote) : Prop :=
  Hop2GsCoreInv ℓ Pt done st.1.2.1 ∧
  Hop2AuxCoreInv done st.1.2.2.1 ∧
  Hop2TrCoreInv ℓ Pt done st.2.1 ∧
  Hop2WiresCoreInv ℓ Pt done st.2.2

/-- Full reachable-state invariant bundling `ValFitsW w` with `Hop2CoreInv (q - rem)`. -/
@[expose] def Hop2Reach (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (q rem : ℕ)
    (st : (hop2HaltedStTy ℓ Pt).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (hop2HaltedStTy ℓ Pt) st ∧
  Hop2CoreInv ℓ Pt (q - rem) st

theorem hop2GsCoreInv_mono {ℓ d₁ d₂ : ℕ} {Pt : Type} [BitCodec Pt] (hd : d₁ ≤ d₂)
    {gs : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote}
    (h : Hop2GsCoreInv ℓ Pt d₁ gs) : Hop2GsCoreInv ℓ Pt d₂ gs := by
  have hd2 : 2 * d₁ + 2 ≤ 2 * d₂ + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hd) 2
  obtain ⟨hgA, hgB, hepA, hepB, hiA, hiB, htL, htrL, htrB, hchL, hcoL, hlkL, hcrL⟩ := h
  refine ⟨GhostSnapTightW.mono hd2 hgA, GhostSnapTightW.mono hd2 hgB,
    hepA.trans hd2, hepB.trans hd2, hiA.trans hd, hiB.trans hd,
    (fun m hm => (htL m hm).trans hd2),
    htrL.trans hd, (fun r hr => ⟨(htrB r hr).1.trans hd2, (htrB r hr).2⟩),
    hchL.trans hd, hcoL.trans hd, hlkL.trans hd, hcrL.trans hd⟩

theorem hop2AuxCoreInv_mono {ℓ d₁ d₂ : ℕ} {Pt : Type} (hd : d₁ ≤ d₂)
    {aux : (hop2AuxTy ℓ Pt).denote}
    (h : Hop2AuxCoreInv d₁ aux) : Hop2AuxCoreInv d₂ aux := by
  have hd1 : 2 * d₁ + 1 ≤ 2 * d₂ + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hd) 1
  obtain ⟨hlz, hmd, hi1, hi2⟩ := h
  exact ⟨hlz.trans hd, hmd.trans (Nat.add_le_add_right hd 1),
    (fun j hj => (hi1 j hj).trans hd1),
    (fun j hj => (hi2 j hj).trans hd1)⟩

theorem hop2TrCoreInv_mono {ℓ d₁ d₂ : ℕ} {Pt : Type} [BitCodec Pt] (hd : d₁ ≤ d₂)
    {tr : (kemTrackT ℓ Pt).denote}
    (h : Hop2TrCoreInv ℓ Pt d₁ tr) : Hop2TrCoreInv ℓ Pt d₂ tr := by
  obtain ⟨hs1, hs2, hsent, hctr⟩ := h
  exact ⟨hs1, hs2, hsent, fun i => ⟨(hctr i).1.trans hd, (hctr i).2.trans hd⟩⟩

theorem hop2WiresCoreInv_mono {ℓ d₁ d₂ : ℕ} {Pt : Type} [BitCodec Pt] (hd : d₁ ≤ d₂)
    {wires : List (Bytes × Bool)}
    (h : Hop2WiresCoreInv ℓ Pt d₁ wires) : Hop2WiresCoreInv ℓ Pt d₂ wires :=
  ⟨h.1.trans hd, h.2⟩

theorem hop2CoreInv_mono {ℓ d₁ d₂ : ℕ} {Pt : Type} [BitCodec Pt] (hd : d₁ ≤ d₂)
    {st : (hop2HaltedStTy ℓ Pt).denote}
    (h : Hop2CoreInv ℓ Pt d₁ st) : Hop2CoreInv ℓ Pt d₂ st :=
  ⟨hop2GsCoreInv_mono hd h.1, hop2AuxCoreInv_mono hd h.2.1,
    hop2TrCoreInv_mono hd h.2.2.1, hop2WiresCoreInv_mono hd h.2.2.2⟩

/-- `SessOK` for the shared Hop-2 `finish` computation `.ret (auxBad (stAux … (hstBase … .v0)))`
(`≤ 2 ^ 20 ≤ spkSessXF ℓ q n`). -/
theorem ok_hop2Finish {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam) (q n : ℕ)
    {P : Env [hop2HaltedStTy ℓ Pt, .bool] → Prop} :
    hctx.OK P
      (.ret (auxBad (stAux C K Dh encPt encT decT lam
        (hstBase C K Dh encPt encT decT lam .v0))))
      (fun _ _ => True) (spkSessXF ℓ q n) := by
  have hbase := ok_trivial20 hctx.base
    (Γ := [hop2HaltedStTy ℓ Pt, .bool]) (P := P)
    (auxBad (stAux C K Dh encPt encT decT lam (hstBase C K Dh encPt encT decT lam .v0)))
    rfl rfl
  exact hctx.of_noPtEqC rfl
    (hbase.conseq (fun _ h => h) (fun _ _ _ h => h)
      (by dsimp only [spkSessXF]; omega))

/-- `ctx.OK` for lifted `hop2InitAliceE2EE` (`≤ Bids + Bkeys + 2 ^ 34`), producing `GhostSnapTightW ℓ Pt 0`. -/
theorem ok_hop2InitAliceE2EE {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (idsE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ
      (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey))
    (keysE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ
      (.prod CryptoVerification.E2E.Costed.BV256
        (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
          (.prod CryptoVerification.E2E.Costed.BV256
            (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)))))
    {Bids Bkeys : ℕ}
    (hids : ctx.OK P (.ret (liftExpr idsE)) (fun _ _ => True) Bids)
    (hkeys : ctx.OK P (.ret (liftExpr keysE)) (fun _ _ => True) Bkeys) :
    ctx.OK P
      (.ret (liftExpr
        (hop2InitAliceE2EE (C := C) (K := K) (decT := decT) (encT := encT) idsE keysE)))
      (fun _ g => GhostSnapTightW ℓ Pt 0 g)
      (Bids + Bkeys + 2 ^ 34 + 2 ^ 33) := by
  unfold hop2InitAliceE2EE
  refine ok_letE_lift (Be := Bids + Bkeys + 25600) ctx (.pair idsE keysE) _
    (by omega)
    (ok_pairE_lift ctx idsE keysE hids hkeys) ?_
  let Γ0 := liftCtx (Pt := Pt)
    (.prod (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey)
      (.prod CryptoVerification.E2E.Costed.BV256
        (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
          (.prod CryptoVerification.E2E.Costed.BV256
            (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)))) :: Γ)
  rw [liftExpr_e2ePureOp]
  refine (ok_ghostStateJoin (Ba := 2 ^ 33) (epMax := 0) ctx (by decide) _
    (Qp := fun _ p => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) p.2.2.2.2.2.2.2.2.2.2.2) ?_).conseq
    (fun _ h => h) (fun _ _ _ ⟨hwf, _, heq, hpq⟩ => ⟨hwf, by subst heq; exact hpq⟩) (by omega)
  -- Decompose the 12-field `ghostPartsT` pair for `hop2InitAliceE2EE`:
  have hpq : ∀ {P0 : Env Γ0 → Prop},
      ctx.OK P0
        (.ret (liftExpr (Γ := _ :: Γ)
          (e2eCryptoOp (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT)
            (encT := encT) .spqrV1InitOp
            (.pair (.bool true) (.snd (.snd (.snd (.snd (.snd .v0)))))))))
        (fun _ raw => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) raw) (2 ^ 32) := by
    intro P0
    rw [liftExpr_e2eCryptoOp]
    exact (ok_spqrV1InitOp ctx _ (ok_trivial20 ctx _ rfl rfl)).conseq
      (fun _ h => h)
      (fun _ raw _ hlen => by
        have ha := aEnc_bytes_length ℓ Pt 32 raw
        exact ⟨by show (raw.length + 32 - 1) / 32 ≤ 11000; omega,
          hlen.trans (by decide)⟩)
      (by omega)
  have hspk : ∀ {P0 : Env Γ0 → Prop},
      ctx.OK P0
        (.ret (liftExpr (Γ := _ :: Γ)
          (.fst (e2eCryptoOp (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT)
            (encT := encT) .sessionKeyPairGen (.fst (.snd .v0))))))
        (fun _ _ => True) (2 ^ 23) := by
    intro P0
    change ctx.OK P0 (.ret (.fst (liftExpr (e2eCryptoOp .sessionKeyPairGen (.fst (.snd .v0)))))) _ _
    rw [liftExpr_e2eCryptoOp]
    exact (ok_fstE ctx _ (ok_sessionKeyPairGen ctx _ (ok_trivial20 ctx _ rfl rfl))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hkpA : ∀ {P0 : Env Γ0 → Prop},
      ctx.OK P0
        (.ret (liftExpr (Γ := _ :: Γ)
          (e2eCryptoOp (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT)
            (encT := encT) .sessionKeyPairGen (.fst (.snd (.snd (.snd (.snd .v0))))))))
        (fun _ _ => True) (2 ^ 23) := by
    intro P0
    rw [liftExpr_e2eCryptoOp]
    exact (ok_sessionKeyPairGen ctx _ (ok_trivial20 ctx _ rfl rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hf1 := fits_of_lt64 ctx.hw64 1 (by decide)
  have hcEps : ∀ {P0 : Env Γ0 → Prop},
      ctx.OK P0 (.ret (liftExpr (Γ := _ :: Γ) (.cons (.nat 0) .nil)))
        (fun _ (xs : List ℕ) => xs.length ≤ 5 ∧ ∀ e ∈ xs, e ≤ 0) (2 ^ 10) := by
    intro P0
    change ctx.OK P0 (.ret (.cons (.nat 0) .nil)) _ _
    exact (ok_consE ctx (.nat 0) .nil
      (ok_nat ctx 0 (fits_of_lt64 ctx.hw64 0 (by decide)))
      (ok_nil ctx)
      (fun _ _ _ h => by subst h; exact hf1)).conseq
      (fun _ h => h)
      (fun _ _ _ ⟨x, xs, hxs, hx, hnil⟩ => by
        subst hxs; subst hx; subst hnil
        exact ⟨by simp, fun e he => by simp at he; omega⟩)
      (by omega)
  have hsc : ∀ {P0 : Env Γ0 → Prop},
      ctx.OK P0
        (.ret (liftExpr (Γ := _ :: Γ)
          (.some (.pair (e2eCryptoOp .sessionKeyPairGen (.fst (.snd (.snd (.snd (.snd .v0))))))
            (.pair (.snd (.fst (.snd (.snd .v0)))) (e2ePureOp (.u32Lit 0#32) .unit))))))
        (fun _ _ => True) (2 ^ 24) := by
    intro P0
    exact (ok_someE_lift ctx _ (ok_pairE_lift ctx _ _ hkpA (ok_trivial20 ctx _ rfl rfl))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hrcs : ∀ {P0 : Env Γ0 → Prop},
      ctx.OK P0
        (.ret (liftExpr (Γ := _ :: Γ)
          (.cons
            (.pair (.fst (e2eCryptoOp .sessionKeyPairGen (.fst (.snd .v0))))
              (.pair (.some (.pair (.fst (.snd (.snd (.snd .v0))))
                (e2ePureOp (.u32Lit 0#32) .unit)))
                (.nil : Expr _ _
                  (.list (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32)))))
            .nil)))
        (fun _ (xs : List (ReductionDsl.drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) =>
          xs.length ≤ 5 ∧ ∀ rc ∈ xs, rc.2.2.length ≤ 2000) (2 ^ 24) := by
    intro P0
    change ctx.OK P0 (.ret (.cons (liftExpr _) .nil)) _ _
    have htail : ctx.OK P0
        (.ret (liftExpr (Γ := _ :: Γ)
          (.pair (.some (.pair (.fst (.snd (.snd (.snd .v0))))
            (e2ePureOp (.u32Lit 0#32) .unit)))
            (.nil : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) _
              (.list (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32))))))
        (fun ρ v => v = (liftExpr _).eval ρ) (2 ^ 20) :=
      ok_eval20 ctx _ rfl rfl
    have hrc0 := ok_pairE_lift ctx _ _ hspk htail
    exact (ok_consE ctx _ .nil hrc0 (ok_nil ctx)
      (fun _ _ _ h => by subst h; exact hf1)).conseq
      (fun _ h => h)
      (fun _ _ _ ⟨x, xs, hxs, ⟨_, hx2⟩, hnil⟩ => by
        subst hxs; subst hnil
        refine ⟨by simp, fun rc hrc => ?_⟩
        rcases List.mem_cons.mp hrc with rfl | hmem
        · rw [hx2]; exact Nat.zero_le 2000
        · exact nomatch hmem)
      (by omega)
  exact (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
    (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
      (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
        (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
          (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
            (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
              (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
                (ok_pairE_lift ctx _ _ (ok_eval20 ctx _ rfl rfl)
                  (ok_pairE_lift ctx _ _ hcEps
                    (ok_pairE_lift ctx _ _ hsc
                      (ok_pairE_lift ctx _ _ hrcs hpq))))))))))).conseq
    (fun _ h => h)
    (fun _ p _ ⟨_, _, _, _, _, _, _, hep0, ⟨hcL, hcE⟩, _, ⟨hrL, hrE⟩, hpqS⟩ => by
      have hep : p.2.2.2.2.2.2.2.1 ≤ 0 := by rw [hep0]; exact le_rfl
      exact ⟨sat_ghostJoinPartsShpW_of_invs p hep hcL hcE hrL hrE hpqS, hpqS⟩)
    (by omega)

/-- `ctx.OK` for lifted `initFixedSpkBobE` (`≤ Bids + Bkeys + 2 ^ 33`), producing `GhostSnapTightW ℓ Pt 0`. -/
theorem ok_initFixedSpkBobE {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (idsE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ
      (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey))
    (keysE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ
      (.prod CryptoVerification.E2E.Costed.BV256
        (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
          CryptoVerification.E2E.Costed.BV256)))
    {Bids Bkeys : ℕ}
    (hids : ctx.OK P (.ret (liftExpr idsE)) (fun _ _ => True) Bids)
    (hkeys : ctx.OK P (.ret (liftExpr keysE)) (fun _ _ => True) Bkeys) :
    ctx.OK P
      (.ret (liftExpr
        (initFixedSpkBobE (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
          (decT := decT) (encT := encT) idsE keysE)))
      (fun _ (g : GhostState Bytes) => GhostSnapTightW ℓ Pt 0 g)
      (Bids + Bkeys + 2 ^ 34) := by
  unfold initFixedSpkBobE
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk]
  refine ok_letE_lift (Be := Bids + Bkeys + 25600) ctx (.pair idsE keysE) _
    (by omega)
    (ok_pairE_lift ctx idsE keysE hids hkeys) ?_
  refine ok_letE_lift (Be := 2 ^ 20 + 2 ^ 21) ctx
    (e2eCryptoOp .sessionKeyPairGen (.fst (.snd .v0))) _ (by omega)
    (by
      rw [liftExpr_e2eCryptoOp]
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCryptoOpExpr,
        liftExpr, Expr.v0]
      exact ok_sessionKeyPairGen ctx (.fst (.snd (.var .zero)))
        (ok_trivial20 ctx (.fst (.snd (.var .zero))) rfl rfl)) ?_
  refine ok_letE_lift (Be := 2 ^ 20 + 2 ^ 31) ctx
    (e2eCryptoOp .spqrV1InitOp (.pair (.bool false) (.snd (.snd (.snd (.var (.succ .zero))))))) _
    (by omega)
    (by
      rw [liftExpr_e2eCryptoOp]
      dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCryptoOpExpr,
        liftExpr]
      exact (ok_spqrV1InitOp ctx
        (.pair (.bool false) (.snd (.snd (.snd (.var (.succ .zero))))))
        (ok_trivial20 ctx (.pair (.bool false) (.snd (.snd (.snd (.var (.succ .zero)))))) rfl rfl)).conseq
        (fun _ h => h)
        (fun _ raw _ hlen => by
          have ha := aEnc_bytes_length ℓ Pt 32 raw
          show Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) raw
          exact ⟨by show (raw.length + 32 - 1) / 32 ≤ 11000; omega,
            hlen.trans (by decide)⟩)
        le_rfl)
    ?_
  rw [liftExpr_e2ePureOp]
  refine (ok_ghostStateJoin (Ba := 2 ^ 25) (epMax := 0) ctx (by decide) _
    (Qp := fun _ p => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) p.2.2.2.2.2.2.2.2.2.2.2) ?_).conseq
    (fun _ h => h) (fun _ _ _ ⟨hwf, _, heq, hpq⟩ => ⟨hwf, by subst heq; exact hpq⟩) (by omega)
  have hpqVar : ∀ {Δ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
      {P0 : Env (liftCtx (Pt := Pt) (CryptoVerification.E2E.Costed.B 32 :: Δ)) → Prop},
      ctx.OK P0 (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam)
          (.var .zero : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
            (CryptoVerification.E2E.Costed.B 32 :: Δ) (CryptoVerification.E2E.Costed.B 32))))
        (fun ρ raw => raw = envHd ρ) (2 ^ 10) := fun {_} {_} =>
    (ok_var ctx .zero).conseq (fun _ h => h)
      (fun ρ _ _ hx => by rcases ρ with _ | ⟨hd, _⟩; exact hx) (by decide)
  exact (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
    (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
      (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
        (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
          (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
            (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
              (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
                (ok_pairE_lift ctx _ _ (ok_eval20 ctx _ rfl rfl)
                  (ok_pairE_lift ctx _ _ (ok_eval20 ctx _ rfl rfl)
                    (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
                      (ok_pairE_lift ctx _ _ (ok_eval20 ctx _ rfl rfl) hpqVar))))))))))).conseq
    (fun _ h => h)
    (fun ρ p ⟨_, hpq⟩ ⟨_, _, _, _, _, _, _, hep0, hc0, _, hr0, hpq0⟩ => by
      rcases ρ with _ | ⟨pqSt, _ | ⟨kpB, _ | ⟨pk, ρ0⟩⟩⟩
      have hep : p.2.2.2.2.2.2.2.1 ≤ 0 := by rw [hep0]; exact le_rfl
      have hcL : p.2.2.2.2.2.2.2.2.1.length ≤ 5 := by rw [hc0]; exact Nat.zero_le 5
      have hcE : ∀ e ∈ p.2.2.2.2.2.2.2.2.1, e ≤ 0 := fun _ h => by rw [hc0] at h; exact nomatch h
      have hrL : p.2.2.2.2.2.2.2.2.2.2.1.length ≤ 5 := by rw [hr0]; exact Nat.zero_le 5
      have hrE : ∀ rc ∈ p.2.2.2.2.2.2.2.2.2.2.1, rc.2.2.length ≤ 2000 :=
        fun _ h => by rw [hr0] at h; exact nomatch h
      rw [← hpq0] at hpq
      exact ⟨sat_ghostJoinPartsShpW_of_invs p hep hcL hcE hrL hrE hpq, hpq⟩)
    (by omega)

/-- `ctx.OK` for lifted `hop2InitGsE2EE idA idB` (`≤ 2 ^ 35`), establishing `Hop2GsCoreInv 0`. -/
theorem ok_hop2InitGsE2EE {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (idA idB : IdentityKey) :
    ctx.OK (fun _ : Env [liftTy (Pt := Pt) (hop2InitArgT ℓ)] => True)
      (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)))
      (fun _ gs => Hop2GsCoreInv ℓ Pt 0 gs)
      (2 ^ 35 + 2 ^ 34) := by
  unfold hop2InitGsE2EE
  let Ptop : Env [liftTy (Pt := Pt) (hop2InitArgT ℓ)] → Prop := fun _ => True
  have hid1 : ∀ ik : IdentityKey,
      ctx.OK Ptop
        (.ret (liftExpr (Γ := [hop2InitArgT ℓ])
          (Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon.idKeyLitE
            (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) ik)))
        (fun _ _ => True) (2 ^ 23) := fun ik => by
    let bs := CryptoVerification.E2E.toU8 ik.publicKey.bytes.toList
    have hbs : bs.length = 32 := by simp [bs, CryptoVerification.E2E.toU8]
    have hpb : ctx.OK Ptop
        (.ret (sessPureOp (.pbytesLit 32 bs) .unit))
        (fun _ x => x.length = 32) (2 ^ 22) := by
      refine ok_noGrowFixedPureE ctx (sessPureOp (.pbytesLit 32 bs) .unit) ?_ ?_ ?_
      · dsimp only [sessPureOp, isNoGrowFixedPureE,
          Computational.Proofs.WordRAM.Session.SpkHop2PureKit.isFixedPureOpSession,
          Computational.Proofs.WordRAM.Session.SpkHop2PureKit.isFixedIoPureOp]
        rw [hbs]; rfl
      · intro _ _ _; exact hbs
      · dsimp only [sessPureOp, Expr.cost, AtomicPureOp.cost, atomicSessionOps,
          ReductionDsl.atomicFig8Ops, ReductionDsl.atomicFsOps, Ops.sum, Sum.elim, atomicPureOps]
        have h32 : ((32 : ℕ+) : ℕ) = 32 := rfl
        rw [h32, hbs]; decide
    dsimp only [Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon.idKeyLitE,
      e2ePureOp, liftExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
    refine (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt.ok_pureOpE
      (Bp := 2 ^ 20) ctx .idKeyOfPbytes _ hpb ?_ ?_ ?_ (fun _ _ _ _ => trivial)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
    · intro _ x _ _
      change Fits w (BitCodec.encode (AtomicPureOp.eval ℓ Pt .idKeyOfPbytes x)).length
      rw [encode_identityKey_len]
      exact fits_of_lt64 ctx.hw64 _ (by decide)
    · intro _ x _ hx
      show Fits w (opFitsK * w * ((((x.length + 31) / 32 + 1) + 2) + 1))
      have hw192 := ctx.hw192
      exact fits_of_lt64 ctx.hw64 _ (by dsimp only [opFitsK]; rw [hx]; omega)
    · intro _ x _ hx
      show 1600 * (33 + (((x.length + 31) / 32 + 1) + 2)) ≤ 2 ^ 20
      rw [hx]; decide
  have hids :
      ctx.OK Ptop
        (.ret (liftExpr (Γ := [hop2InitArgT ℓ])
          (idKeyPairLitE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)))
        (fun _ _ => True) (2 ^ 25) := by
    dsimp only [idKeyPairLitE]
    rw [liftExpr_pair]
    exact (ctx.ok_pairE _ _ (hid1 idA) (hid1 idB)).conseq (B' := 2 ^ 25)
      (fun _ h => h) (fun _ _ _ _ => trivial) (by decide)
  have hkA :
      ctx.OK Ptop
        (.ret (liftExpr (Γ := [hop2InitArgT ℓ])
          (.snd (.v0 : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
            [hop2InitArgT ℓ] (hop2InitArgT ℓ)))))
        (fun _ _ => True) (2 ^ 20) :=
    ok_trivial20 ctx _ rfl rfl
  have hkB :
      ctx.OK Ptop
        (.ret (liftExpr (Γ := [hop2InitArgT ℓ])
          (.pair (.fst (.snd (.v0 : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
              [hop2InitArgT ℓ] (hop2InitArgT ℓ))))
            (.pair (.pair (e2ePureOp (.bv256Lit 0) .unit) (.fst (.snd (.snd (.snd .v0)))))
              (.snd (.snd (.snd (.snd (.snd .v0)))))))))
        (fun _ _ => True) (2 ^ 20) :=
    ok_trivial20 ctx _ rfl rfl
  have hA := ok_hop2InitAliceE2EE (Γ := [hop2InitArgT ℓ]) (P := Ptop)
    ctx (idKeyPairLitE idA idB) (.snd .v0) hids hkA
  have hB := ok_initFixedSpkBobE (Γ := [hop2InitArgT ℓ]) (P := Ptop)
    ctx (idKeyPairLitE idA idB)
    (.pair (.fst (.snd .v0))
      (.pair (.pair (e2ePureOp (.bv256Lit 0) .unit) (.fst (.snd (.snd (.snd .v0)))))
        (.snd (.snd (.snd (.snd (.snd .v0)))))))
    hids hkB
  have hAB :
      ctx.OK Ptop
        (.ret (liftExpr (Γ := [hop2InitArgT ℓ])
          (.pair
            (hop2InitAliceE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
              (idKeyPairLitE idA idB) (.snd .v0))
            (initFixedSpkBobE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
              (idKeyPairLitE idA idB)
              (.pair (.fst (.snd .v0))
                (.pair (.pair (e2ePureOp (.bv256Lit 0) .unit) (.fst (.snd (.snd (.snd .v0)))))
                  (.snd (.snd (.snd (.snd (.snd .v0)))))))))))
        (fun _ ab => GhostSnapTightW ℓ Pt 0 ab.1 ∧ GhostSnapTightW ℓ Pt 0 ab.2) (2 ^ 35 + 2 ^ 33 + 2 ^ 28) := by
    rw [liftExpr_pair]
    exact (ctx.ok_pairE _ _ hA hB).conseq (fun _ h => h) (fun _ _ _ h => h) (by decide)
  simp only [liftExpr_pair, liftExpr_none]
  have h00 : ctx.OK Ptop (.ret (.pair (.nat 0) (.nat 0)))
      (fun _ p => p = (0, 0)) (2 ^ 16) := by
    have h0 := ok_nat (P := Ptop) ctx 0 (fits_of_lt64 ctx.hw64 0 (by decide))
    exact (ctx.ok_pairE _ _ h0 h0).conseq (fun _ h => h)
      (fun _ _ _ ⟨h1, h2⟩ => Prod.ext h1 h2) (by decide)
  exact (ctx.ok_pairE _ _ hAB
    (ctx.ok_pairE _ _ (ok_trivial20 (P := Ptop) ctx _ rfl rfl)
      (ctx.ok_pairE _ _ (ok_bool (P := Ptop) ctx false)
        (ctx.ok_pairE _ _ h00
          (ctx.ok_pairE _ _ h00
            (ctx.ok_pairE _ _ (ok_none (P := Ptop) ctx)
              (ctx.ok_pairE _ _ (ok_nil (P := Ptop) ctx)
                (ctx.ok_pairE _ _ (ok_nil (P := Ptop) ctx)
                  (ctx.ok_pairE _ _ (ok_nil (P := Ptop) ctx)
                    (ctx.ok_pairE _ _ (ok_trivial20 (P := Ptop) ctx _ rfl rfl)
                      (ctx.ok_pairE _ _ (ok_nil (P := Ptop) ctx) (ok_nil (P := Ptop) ctx)))))))))))).conseq
    (fun _ h => h)
    (fun _ gs _ ⟨⟨hgA, hgB⟩, _, _, he0, hi0, htl, htr, hch, hco, _, hlk, hcr⟩ => by
      refine ⟨GhostSnapTightW.mono (Nat.zero_le _) hgA, GhostSnapTightW.mono (Nat.zero_le _) hgB, ?_⟩
      rw [he0, hi0, htl, htr, hch, hco, hlk, hcr]
      exact ⟨Nat.zero_le _, Nat.zero_le _, le_rfl, le_rfl, (fun _ h => nomatch h),
        le_rfl, (fun _ h => nomatch h), le_rfl, le_rfl, le_rfl, le_rfl⟩)
    (by decide)

/-- `ctx.OK` for `initV1BraidStAtomicE` on `.var .zero` (`≤ 2 ^ 34 + 2 ^ 24`), bounding
`|aEnc out| ≤ 2 ^ 22`. -/
theorem ok_initV1BraidStAtomicE_v0 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (isAlice : Bool) {Δ : List (Ty (atomicSig ℓ Pt))} {P : Env (BV256 :: Δ) → Prop} :
    ctx.OK P
      (.ret (initV1BraidStAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) isAlice (.var .zero)))
      (fun _ out => (aEnc ℓ Pt (.bytes 32) out).length ≤ 2 ^ 20)
      (2 ^ 34 + 2 ^ 24) := by
  unfold initV1BraidStAtomicE
  have harg : ctx.OK P
      (.ret (.pair (sessPureOp (.u8Lit 1#8) .unit)
        (.pair (sessPureOp (.u32Lit (if isAlice then 0#32 else 1#32)) .unit)
          (sessPureOp .bv256ToBytes32 (.var .zero)))))
      (fun _ x => (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ 1024) (2 ^ 22) := by
    refine ok_noGrowPow ctx 22 _ (by cases isAlice <;> rfl) ?_ (by cases isAlice <;> rfl)
    intro ρ _ _
    rcases ρ with _ | ⟨kv, _⟩
    change (aEnc ℓ Pt (.bytes 32) (AtomicPureOp.eval ℓ Pt .bv256ToBytes32 kv)).length ≤ 1024
    rw [aEnc_bytes_length]
    simp [AtomicPureOp.eval, CryptoGames.HMAC.keyToBytes32]
  have hneg := ok_sndE ctx _ (ok_spqrNegotiateInit ctx _ harg)
  have hempty : ∀ {Γ'} {P0 : Env Γ' → Prop},
      ctx.OK P0 (.ret (sessPureOp (.bytesLit 32 []) .unit))
        (fun _ out => (aEnc ℓ Pt (.bytes 32) out).length ≤ 2 ^ 20) (2 ^ 21) := by
    intro Γ' P0
    refine ok_noGrowPow ctx 21 (sessPureOp (.bytesLit 32 []) .unit) rfl ?_ rfl
    intro _ _ _
    change (aEnc ℓ Pt (.bytes 32) []).length ≤ 2 ^ 20
    rw [aEnc_bytes_length]; decide
  refine (ok_caseOptE (Bbody := 2 ^ 22)
    (Qe := fun _ (y : Option (Option Bytes)) =>
      ∀ opt2, y = some opt2 → ∀ bs, opt2 = some bs → (aEnc ℓ Pt (.bytes 32) bs).length ≤ 2 ^ 20)
    ctx _ _ _
    (hneg.conseq (fun _ h => h)
      (fun _ y _ ⟨p, hp, hlen⟩ => by
        subst hp
        change (BitCodec.encode p.1 ++ BitCodec.encode p.2).length ≤ 2 ^ 20 at hlen
        rw [List.length_append, encode_bool_length] at hlen
        rcases hp2 : p.2 with _ | opt2
        · exact fun _ h => nomatch h
        · intro opt' hopt'; cases hopt'
          rcases hopt2 : opt2 with _ | bs
          · exact fun _ h => nomatch h
          · intro bs' hbs'; cases hbs'
            rw [hp2, hopt2] at hlen
            change 1 + (true :: true :: aEnc ℓ Pt (.bytes 32) bs).length ≤ 2 ^ 20 at hlen
            simp only [List.length_cons] at hlen
            omega)
      le_rfl)
    (hempty.conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))
    ((ok_caseOptE (Bbody := 2 ^ 21)
      (Qe := fun _ (opt2 : Option Bytes) =>
        ∀ bs, opt2 = some bs → (aEnc ℓ Pt (.bytes 32) bs).length ≤ 2 ^ 20)
      ctx (.var .zero) _ (.var .zero)
      ((ok_var ctx .zero).conseq (fun _ h => h)
        (fun ρ _ ⟨_, hq⟩ hx => by rcases ρ with _ | ⟨hd, _⟩; rw [hx]; exact hq hd rfl) le_rfl)
      hempty
      ((ok_var ctx .zero).conseq (fun _ h => h)
        (fun ρ _ ⟨_, hq⟩ hx => by rcases ρ with _ | ⟨hd, _⟩; rw [hx]; exact hq hd rfl) (by omega))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `ctx.OK` for `initKemTrackAtomicE` on variable `.v1` (`≤ 2 ^ 35 + 2 ^ 26`), establishing
`Hop2TrCoreInv 0`. -/
theorem ok_initKemTrackAtomicE_v1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ0 : List (Ty (atomicSig ℓ Pt))}
    {P : Env (BV256 :: BV256 :: Γ0) → Prop} :
    ctx.OK P
      (.ret (initKemTrackAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) .v1))
      (fun _ tr => Hop2TrCoreInv ℓ Pt 0 tr)
      (2 ^ 35 + 2 ^ 26) := by
  dsimp only [initKemTrackAtomicE, Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eLet]
  have hv1A : ∀ {P0 : Env (BV256 :: BV256 :: BV256 :: Γ0) → Prop},
      ctx.OK P0 (.ret (initV1BraidStAtomicE true (.var .zero)))
        (fun _ out => (aEnc ℓ Pt (.bytes 32) out).length ≤ 2 ^ 20) (2 ^ 34 + 2 ^ 24) :=
    fun {_} => ok_initV1BraidStAtomicE_v0 ctx true
  have hv1B : ∀ {P0 : Env (BV256 :: BV256 :: BV256 :: Γ0) → Prop},
      ctx.OK P0 (.ret (initV1BraidStAtomicE false (.var .zero)))
        (fun _ out => (aEnc ℓ Pt (.bytes 32) out).length ≤ 2 ^ 20) (2 ^ 34 + 2 ^ 24) :=
    fun {_} => ok_initV1BraidStAtomicE_v0 ctx false
  refine (SpkLiftCtx.ok_letE (Bb := 2 ^ 35 + 2 ^ 25 + 2 ^ 24)
    ctx (.v1 : Expr _ (BV256 :: BV256 :: Γ0) BV256) _
    (ok_trivial20 ctx _ rfl rfl) ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (SpkLiftCtx.ok_pairE ctx _ _ (ok_trivial20 ctx _ rfl rfl)
    (SpkLiftCtx.ok_pairE ctx _ _ (ok_trivial20 ctx _ rfl rfl)
      (SpkLiftCtx.ok_pairE ctx _ _ (SpkLiftCtx.ok_pairE ctx _ _ hv1A hv1B)
        (ok_eval20 ctx _ rfl rfl)))).conseq
    (fun _ h => h)
    (fun _ tr _ ⟨_, _, ⟨hA, hB⟩, hrest⟩ => by
      refine ⟨hA, hB, ?_⟩
      rw [hrest]
      exact ⟨(fun _ h => nomatch h), fun _ => ⟨le_rfl, le_rfl⟩⟩)
    (by omega)

/-- Mode-generic `hctx.OK` for `embedAtomicSmp hctx.base.I₀ (hop2InitBodyTrackC … j)`
(`≤ 2 ^ 36 ≤ spkSessXI ℓ q n`), establishing `Hop2Reach ℓ w Pt q q v.2` (`done = 0`). -/
theorem ok_hop2InitBodyTrackC_tight {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (idA idB : IdentityKey) (q j : ℕ)
    {P : Env [.prod BV256 (hop2ChallTy ℓ Pt)] → Prop} :
    hctx.OK P
      (embedAtomicSmp hctx.base.I₀
        (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam j))
      (fun _ v => Hop2Reach ℓ w Pt q q v.2)
      (2 ^ 37) := by
  suffices hcore : hctx.OK P
      (embedAtomicSmp hctx.base.I₀
        (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam j))
      (fun _ v => Hop2CoreInv ℓ Pt 0 v.2)
      (2 ^ 37) by
    refine (ok_with_valFitsW hctx hcore).conseq (fun _ h => h)
      (fun _ v _ ⟨hfit, hinv⟩ => ⟨hfit.2, by simpa only [Nat.sub_self] using hinv⟩) le_rfl
  dsimp only [hop2InitBodyTrackC, embedAtomicSmp]
  let Γ6 : List (Ty (atomicSig ℓ Pt)) :=
    [BV256, BV256, BV256, BV256, BV256, .bool, .prod BV256 (hop2ChallTy ℓ Pt)]
  let ck1E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ6 BV256 :=
    if j = 0 then .snd (.snd .v6) else .v0
  have hck1_pure : isNoGrowFixedPureE ck1E = true ∧ 32768 * ck1E.cost ≤ 2 ^ 20 := by
    dsimp only [ck1E]
    split_ifs <;> exact ⟨rfl, by dsimp only [Expr.v0, Expr.v6, Expr.cost]; decide⟩
  let initArgE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ6 _ :=
    .pair .v5 (.pair .v3 (.pair (.pair (sPureOp (.bv256Lit 0) .unit) ck1E)
      (.pair .v4 (.pair .v2 .v1))))
  have hinitArg : ∀ {P0 : Env Γ6 → Prop},
      hctx.base.OK P0 (.ret initArgE) (fun _ _ => True) (2 ^ 21) := by
    intro P0
    refine ok_noGrowFixedPureE hctx.base initArgE ?_ (fun _ _ _ => trivial) ?_
    · dsimp only [initArgE, ck1E]; split_ifs <;> rfl
    · dsimp only [initArgE, ck1E]
      split_ifs <;> {
        dsimp only [sPureOp, sessPureOp, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
          Expr.v5, Expr.v6, Expr.cost, AtomicPureOp.cost, atomicSessionOps,
          ReductionDsl.atomicFig8Ops, ReductionDsl.atomicFsOps, Ops.sum, Sum.elim, atomicPureOps]
        decide
      }
  have hgs0 : ∀ {P0 : Env Γ6 → Prop},
      hctx.base.OK P0
        (.ret (.letE initArgE
          (wk1Expr (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam)
            (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)))))
        (fun _ gs => Hop2GsCoreInv ℓ Pt 0 gs) (2 ^ 35 + 2 ^ 34 + 2 ^ 22) := by
    intro P0
    exact (SpkLiftCtx.ok_letE hctx.base initArgE _ hinitArg
      (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt.ok_wk1Expr hctx.base
        (a := liftTy (Pt := Pt) (hop2InitArgT ℓ))
        (b := liftTy (Pt := Pt) (e2eGsTy ℓ))
        (P := fun _ => True)
        (Q := fun _ (gs : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) => Hop2GsCoreInv ℓ Pt 0 gs) _
        (ok_hop2InitGsE2EE hctx.base idA idB)
        (fun _ _ => trivial) (fun _ _ _ h => h))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hi0 : ∀ {P0 : Env Γ6 → Prop},
      hctx.base.OK P0
        (.ret (sGroupOp .ptDh (.pair .v3 (sGroupOp .ptDh (.pair .v2 (sGroupOp .ptBase .unit))))))
        (fun _ _ => True) (2 ^ 24) := by
    intro P0
    have hb : hctx.base.OK P0 (.ret (sGroupOp .ptBase .unit)) (fun _ _ => True) (2 ^ 21) :=
      ok_ptBase hctx.base
    have hd1 := ok_ptDh hctx.base (.pair .v2 _)
      ((SpkLiftCtx.ok_pairE hctx.base .v2 _ (ok_trivial20 hctx.base .v2 rfl rfl) hb).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    exact (ok_ptDh hctx.base (.pair .v3 _)
      ((SpkLiftCtx.ok_pairE hctx.base .v3 _ (ok_trivial20 hctx.base .v3 rfl rfl) hd1).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hf0 := fits_of_lt64 hctx.base.hw64 0 (by decide)
  have hf1 := fits_of_lt64 hctx.base.hw64 1 (by decide)
  have haux0 : ∀ {P0 : Env Γ6 → Prop},
      hctx.base.OK P0
        (.ret (auxMk .nil
          (.cons (.pair (.pair (.nat 0)
            (sGroupOp .ptDh (.pair .v3 (sGroupOp .ptDh (.pair .v2 (sGroupOp .ptBase .unit))))))
            ck1E) .nil)
          (.pair (.some (.nat 1)) (.some (.nat 0)))
          (.pair .v2 .v3) (.bool false)))
        (fun _ aux => Hop2AuxCoreInv 0 aux) (2 ^ 25) := by
    intro P0
    dsimp only [auxMk]
    have hck1_ok : hctx.base.OK P0 (.ret ck1E) (fun _ _ => True) (2 ^ 20) :=
      ok_noGrowFixedPureE hctx.base ck1E hck1_pure.1 (fun _ _ _ => trivial) hck1_pure.2
    have hent := SpkLiftCtx.ok_pairE hctx.base _ _
      (SpkLiftCtx.ok_pairE hctx.base _ _ (ok_nat hctx.base 0 hf0) hi0) hck1_ok
    have hmade := ok_consE hctx.base _ .nil hent (ok_nil hctx.base)
      (fun _ _ _ h => by subst h; exact hf1)
    have hrest := ok_eval20 hctx.base (P := P0)
      (.pair (.pair (.some (.nat 1)) (.some (.nat 0))) (.pair (.pair (.v2 : Expr _ Γ6 BV256) .v3) (.bool false)))
      rfl rfl
    exact (SpkLiftCtx.ok_pairE hctx.base _ _ (ok_nil hctx.base)
      (SpkLiftCtx.ok_pairE hctx.base _ _ hmade hrest)).conseq
      (fun _ h => h)
      (fun _ aux _ ⟨hlz, ⟨x, xs, hxs, _, hnil⟩, htl⟩ => by
        refine ⟨by rw [hlz]; exact le_rfl, by rw [hxs, hnil]; exact le_rfl, ?_, ?_⟩
        · intro j0 hj0; rw [htl] at hj0; cases hj0; exact le_rfl
        · intro j0 hj0; rw [htl] at hj0; cases hj0; exact Nat.zero_le 1)
      (by omega)
  have hret : ∀ {P0 : Env Γ6 → Prop},
      hctx.base.OK P0
        (.ret (.pair .unit
          (hstMk C K Dh encPt encT decT lam
            (stMk C K Dh encPt encT decT lam (.fst .v6)
              (.letE initArgE
                (wk1Expr (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                  (encT := encT) (decT := decT) (lam := lam)
                  (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB))))
              (auxMk .nil
                (.cons (.pair (.pair (.nat 0)
                  (sGroupOp .ptDh (.pair .v3 (sGroupOp .ptDh (.pair .v2 (sGroupOp .ptBase .unit))))))
                  ck1E) .nil)
                (.pair (.some (.nat 1)) (.some (.nat 0)))
                (.pair .v2 .v3) (.bool false))
              (.snd .v6))
            (initKemTrackAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam) .v1)
            .nil)))
        (fun _ v => Hop2CoreInv ℓ Pt 0 v.2) (2 ^ 36 + 2 ^ 35) := by
    intro P0
    dsimp only [hstMk, stMk]
    exact (SpkLiftCtx.ok_pairE hctx.base _ _ (ok_unit hctx.base)
      (SpkLiftCtx.ok_pairE hctx.base _ _
        (SpkLiftCtx.ok_pairE hctx.base _ _ (ok_trivial20 hctx.base (.fst .v6) rfl rfl)
          (SpkLiftCtx.ok_pairE hctx.base _ _ hgs0
            (SpkLiftCtx.ok_pairE hctx.base _ _ haux0 (ok_trivial20 hctx.base (.snd .v6) rfl rfl))))
        (SpkLiftCtx.ok_pairE hctx.base _ _ (ok_initKemTrackAtomicE_v1 hctx.base) (ok_nil hctx.base)))).conseq
      (fun _ h => h)
      (fun _ v _ ⟨_, ⟨_, hgs, haux, _⟩, htr, hwires⟩ =>
        ⟨hgs, haux, htr, by rw [hwires]; exact le_rfl,
          fun _ h => by rw [hwires] at h; exact nomatch h⟩)
      (by omega)
  have hno_ret : noPtEqE
      (.pair .unit
        (hstMk C K Dh encPt encT decT lam
          (stMk C K Dh encPt encT decT lam (.fst (.v6 : Expr _ Γ6 _))
            (.letE initArgE
              (wk1Expr (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                (encT := encT) (decT := decT) (lam := lam)
                (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB))))
            (auxMk .nil
              (.cons (.pair (.pair (.nat 0)
                (sGroupOp .ptDh (.pair .v3 (sGroupOp .ptDh (.pair .v2 (sGroupOp .ptBase .unit))))))
                ck1E) .nil)
              (.pair (.some (.nat 1)) (.some (.nat 0)))
              (.pair .v2 .v3) (.bool false))
            (.snd .v6))
          (initKemTrackAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) .v1)
          .nil)) = true := by
    have hno_arg : noPtEqE initArgE = true := by
      dsimp only [initArgE, ck1E]; split_ifs <;> rfl
    have hno_ck1 : noPtEqE ck1E = true := by
      dsimp only [ck1E]; split_ifs <;> rfl
    have hno_gs : noPtEqE
        (wk1Expr (Γ := Γ6)
          (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam)
            (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB))) = true := by
      rw [wk1Expr_eq_renameM, noPtEqE_renameM]
      exact noPtEqE_liftExpr _
    dsimp only [hstMk, stMk, auxMk, initKemTrackAtomicE, initV1BraidStAtomicE,
      Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eLet,
      sGroupOp, sessGroupOp, sPureOp, sessPureOp, sessSpqrKemOp, noPtEqE]
    rw [hno_arg, hno_gs, hno_ck1]; rfl
  have hinner : ∀ {P6 : Env Γ6 → Prop},
      hctx.OK P6
        (.ret (.pair .unit
          (hstMk C K Dh encPt encT decT lam
            (stMk C K Dh encPt encT decT lam (.fst .v6)
              (.letE initArgE
                (wk1Expr (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                  (encT := encT) (decT := decT) (lam := lam)
                  (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB))))
              (auxMk .nil
                (.cons (.pair (.pair (.nat 0)
                  (sGroupOp .ptDh (.pair .v3 (sGroupOp .ptDh (.pair .v2 (sGroupOp .ptBase .unit))))))
                  ck1E) .nil)
                (.pair (.some (.nat 1)) (.some (.nat 0)))
                (.pair .v2 .v3) (.bool false))
              (.snd .v6))
            (initKemTrackAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam) .v1)
            .nil)))
        (fun _ v => Hop2CoreInv ℓ Pt 0 v.2) (2 ^ 36 + 2 ^ 35) := fun {_} =>
    hctx.of_noPtEqC hno_ret hret
  exact (hctx.ok_bind (ok_drawBool_embed hctx)
    (hctx.ok_bind (ok_draw256_embed hctx)
      (hctx.ok_bind (ok_draw256_embed hctx)
        (hctx.ok_bind (ok_draw256_embed hctx)
          (hctx.ok_bind (ok_draw256_embed hctx)
            (hctx.ok_bind (ok_draw256_embed hctx) hinner)))))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem ok_hop2InitBodyTrackC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (idA idB : IdentityKey) (q n j : ℕ)
    {P : Env [.prod BV256 (hop2ChallTy ℓ Pt)] → Prop} :
    hctx.OK P
      (embedAtomicSmp hctx.base.I₀
        (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam j))
      (fun _ v => Hop2Reach ℓ w Pt q q v.2)
      (spkSessXI ℓ q n) :=
  (ok_hop2InitBodyTrackC_tight hctx idA idB q j).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [spkSessXI]; omega)

/-- `hctx.OK` for `#29`'s `hop2InitPrfTrackC` (`≤ spkSessXI ℓ q n`), reusing `ok_hop2InitBodyTrackC_tight`! -/
theorem ok_hop2InitPrfTrackC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (q n j : ℕ)
    {P : Env [BV256] → Prop} :
    let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    hctx.OK P
      (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam j)
      (fun _ v => Hop2Reach ℓ w Pt q q v.2)
      (spkSessXI ℓ q n) := by
  intro hctx
  dsimp only [hop2InitPrfTrackC]
  rw [← embedAtomicSmp_prf_eq]
  dsimp only [embedAtomicSmp]
  rw [embedAtomicSmp_wk1Comp]
  have harg : ∀ {P0 : Env [BV256, BV256, BV256] → Prop},
      hctx.OK P0 (.ret (.pair .v2 (.pair .v1 .v0))) (fun _ _ => True) (2 ^ 20) :=
    fun {_} => hctx.of_noPtEqC rfl (ok_trivial20 hctx.base _ rfl rfl)
  exact (hctx.ok_bind (ok_draw256_embed hctx)
    (hctx.ok_bind (ok_draw256_embed hctx)
      (hctx.ok_bind harg
        (hctx.ok_wk1Comp
          (a := .prod BV256 (hop2ChallTy ℓ Pt))
          (b := .prod .unit (hop2HaltedStTy ℓ Pt))
          (P := fun _ => True)
          (Q := fun _ (v : Unit × (hop2HaltedStTy ℓ Pt).denote) => Hop2Reach ℓ w Pt q q v.2) _
          (ok_hop2InitBodyTrackC_tight hctx idA idB q j)
          (fun _ _ => trivial) (fun _ _ _ h => h))))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [spkSessXI]; omega)

end Hop2ReachAndInit

end Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK
