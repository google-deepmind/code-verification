/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted  -- proof-setup: allow-public-import dfHaltedT and simDeliverForgeRedProgHalted appear in exported Reach/SessOK signatures
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit  -- proof-setup: allow-public-import atomicSpqrStateSplitTbl appears in exported sessSpqrDynKit1600
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import dfSessQueryCodeAll_tight, dfTightChalWeight, and sLayPtK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPhaseCap  -- proof-setup: allow-public-import smRTFitsTS and sessSpqrExtCode appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimHooks  -- proof-setup: allow-public-import GhostSnapWF, outerPureHooks, and ghostPartsT appear in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.PqQueryCodes
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.OuterDFNativeKit

/-!
# Base `1600`-Factor `SiteD`, Exact `dfSessQueryCodeAll_tight` `XQ` Bounds, Answer Shapes, & `DFHaltedReach` (`OuterDFSimDFSOKBase`)

**Not trusted.** Foundation module for `OuterDFSimDFSOK` (`SESS-ODF-2` — `simDeliverForge` `SessOK`):

* **§1 Constants, `Caps` / `CapsEnv` Algebra, & `SessOK.mapM`**:
  canonical `OuterDFSlice` budgets (`outerPrimCap`, `outerSessTD`, `outerSessTS`, `outerSessXI`,
  `outerSessXS`, `outerSessXF`), `caps_zero`, `caps_max`, `caps_mono`, `CapsEnv`, and `SessOK.mapM`.
* **§2 `1600`-Factor `spqrSiteD1600`, `sessSpqrDynKit1600`, & Pure-Op `sessCw1600` Gate**:
  `OpTableOKSize … 1600 1600` on `sessSpqrExtCode … (atomicSpqrStateSplitTbl ℓ Pt w)`,
  `sessSpqrDynKit1600`, `pureGateHooks`, and `sessPureOpWeight1600_le_of_gate`.
* **§3 Shape-Driven Domain Bit-Length (`tyDomBits`) & Sharp `dfSessQueryCodeAll_tight` `XQ + 6` Bounds**:
  reads exact query bit-length caps directly out of `Sat (aEnc ℓ Pt) t sh x` (`0 * n` on
  `.hmacSha256Op 1` and `.chainStep`, `1 * n` on wire blobs) across all 32 `SessOp`s + `.samplePt` +
  6 `SMTagDF` challenger tags.
* **§4 `primAnsShp`, `dfAnsShp`, & `liftOpHooks`**:
  exact intrinsic shapes on fixed sorts + `capPrim`-bounded blobs/lists for primitive and
  `Fig8DFG` challenger answers under `dfChalAnsA_at`.
* **§5 Wide `ghostJoinEval_wf_and_fits_wide`, `DFHaltedReach`, & `smRTFitsTS` Closures**:
  extends `ghostJoinEval_wf_and_fits` to `pqSt` up to `27,000,000` encoded bits, defines
  `dfHaltedShp` and `DFHaltedReach`, and discharges `smRTFitsTS ℓ Pt (outerSessTS ℓ)` across all 3
  `smRT` arms at `ℓ < 10 ^ 6`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoGames.SM (posTy)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG SessG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros packBits)
open ReductionDsl (AtomicPureOp AtomicSort BV128 BV256 BV512 B Comp Env Expr GhostStT IdKey Iface
  Ops PK PU32 PlainT PtT SMTagDF Sig Ty U32 U64 U8 Var atomicPureOps atomicSessionOps atomicSig
  bits ckaStT drRecvChainT drSenderChainT e2eSessionCodec fig8CtT fig8SmIfaceDF fig8StOfV
  fig8StT fsRecvStT fsSendStT ghostPartsT ghostSplitEval ghostJoinEval hdrT lctT lpubT mapML
  partyToBool recvResultDec recvResultT smQT smRT smRrT spqrChainT spqrDirT spqrEpochLinkT
  spqrParamsT spqrPrevEntryT spqrVnT wireSaltCtT)
open SessionPrim (SessOp curveOpList grpOpList sessPrimSpec spqrOpList symOpList)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase

open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemCoinsT kemSentEntryT
  kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfHaltedT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle (dfFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (SnapWFProd)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT keptT sentEntryT
  simBaseT simFullT simMirT simRecT snapT)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compMFTbl_bnd compOpW compSz)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encodeList_eq_flatMap
  encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit (encode_ghostState_eq
  encode_privateKey_eq_bytesToKey32)
open Computational.Proofs.WordRAM.Compile.InlineOps (withInlineE)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  atomicSpqrStateSplitTbl_bnd0)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_opTableOKSize)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK regFp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat IfHooks OpHooks Sat Shp
  envSat_get le_addMul le_max_left le_refl le_trans loopOk loopShp sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.QueryG (PrimOKC.mono_time regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (codeQueryN)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (CallLe bits_mono ioW_le_opCapL opCapL)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.Layout (layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nwSerCode nwSerCode_length
  nwSer_serFOK serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl grpCod_adm grpCod_layEnc
  spqrCod_adm spqrCod_layEnc symCod_adm symCod_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (layNoNatTag_sLayPt ptBitsOf sLayPt
  sLayPtDesCode sLayPtDesCode_length sLayPtDesLen sLayPt_desFOKN_of_fits sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (curveOpDomSer curveOpDomSer_bits
  fig8SmDFChalPrefix fig8SmDFChalSer fig8SmDFChalSer_bits_inr fig8SmDFDom_tyFlat flatTimeConst
  grpOpDomSer grpOpDomSer_bits lawful_wireBij_domCodec layNoNatTag length_lt_layEncList
  mem_layEnc_le_layEncList prefixedFlatSer_bits prefixedFlatSer_time_le ptDecDomSer ptDecDomSer_bits
  ptEncDomSer ptEncDomSer_bits regQ_ge13 samplePtDomSer samplePtDomSer_bits sessDomSer sessDomTy
  sessDom_tyFlat sessOpFlat sessOpTagBits sessOpTagBits_eq spqrFlatOpDomSer spqrFlatOpDomSer_bits
  spqrOpFlat symOpDomSer symOpDomSer_bits tyFlat_noTbl)
open Computational.Proofs.WordRAM.Session.AtomicT1 (DynKit)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessPureOpSz_le_ioW)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (encode_nat_length_eq fig8CapNat
  fig8DFChalAnsA)
open Computational.Proofs.WordRAM.Session.Fig8Compile (ptStbl reSampEC sessBaseIface sessBaseWireBij
  sessReSampFn sessReSampWireBij)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ChalTargetPrimOK pqLenGuardBlk_sessWireAnsA_ok
  reSampEC_sessBaseExtCodeC_eq reSampQC sessBaseExtCodeC sessPureOpSz sessWireAnsA
  sessWire_pair_split)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (mkSessQueryCodeAll_cap
  mkSessQueryCodeAll_cap_ok primTagXQCap queryPrimOKN_clamp_cap)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fig8DFAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalAnsA_at)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfChalQC_tight
  dfChalQC_tight_XQ_le dfSessQueryCodeAll_tight dfTightChalWeight flatTimeUpper layK_sLayPt_eq
  sLayPtK)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKit (mkSessQueryCodeAll_queryR)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (smRTFlatConst)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (mkSessQueryCodeAll
  spqrChainAddEpochDomSer spqrChainAddEpochDomSer_bits spqrChainAddEpochDomSer_time_le)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (exprCalls_true smRTFitsTS)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (GhostSnapWF outerPureHooks
  outerPureHooks_sound)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode
  sessSpqrExtCode_extOKOn_false)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  ofCapAndNat sat_ofCapAndNat_of_layEnc sessExc sessExcB sessIfHooksAt sessIfHooksAt_ansSound
  sessIfHooksAt_smpSound sessLeaf sessLeafCap sessLeafLe_of_sat sessLeaf_io_le sumOpHooks
  sumOpHooks_sound)

/-! ## §1. Canonical `OuterDFSlice` Constants, `Caps` / `CapsEnv` Algebra, & `SessOK.mapM` -/

/-- Uniform primitive-answer bit-length cap (`18 * ℓ + 2 ^ 23`, `rfl` match with `OuterDFSliceInst`). -/
@[expose] def outerPrimCap (ℓ : ℕ) : ℕ := 18 * ℓ + 2 ^ 23

/-- Outer `SessG ℓ` step-deserialization budget (`70 * n + 2 ^ 20`). -/
@[expose] def outerSessTD (n : ℕ) : ℕ := 70 * n + 2 ^ 20

/-- Outer `SessG ℓ` step-serialization budget (`4096 * ℓ + 2 ^ 32`, `0 * n` slope). -/
@[expose] def outerSessTS (ℓ : ℕ) : ℕ := 4096 * ℓ + 2 ^ 32

/-- Outer `SessG ℓ` init fuel (`2 ^ 20 * ℓ + 2 ^ 36`). -/
@[expose] def outerSessXI (ℓ : ℕ) : ℕ := 2 ^ 20 * ℓ + 2 ^ 36

/-- Outer `SessG ℓ` handle fuel (`940 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)`). -/
@[expose] def outerSessXS (ℓ n q : ℕ) : ℕ := 940 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)

/-- Outer `SessG ℓ` finish fuel (`2 ^ 25`). -/
@[expose] def outerSessXF : ℕ := 2 ^ 25

/-- Honest wire / `Fig8C` blob byte-length ceiling (`6 * ℓ + 2 ^ 22`, `0 * n` slope). -/
@[expose] def L_honest (ℓ : ℕ) : ℕ := 6 * ℓ + 2 ^ 22

/-- Top-level `.inject` wire blob byte-length ceiling (`n / 9 + L_honest ℓ`, `1 * n` bit slope). -/
@[expose] def L_inj (ℓ n : ℕ) : ℕ := n / 9 + L_honest ℓ

/-- Per-step `.nat` counter ceiling (`2 ^ 60 + j * 25010`, `< 2 ^ 61` for `j ≤ q < 2 ^ 31`). -/
@[expose] def natCap (j : ℕ) : ℕ := 2 ^ 60 + j * 25010

/-- Per-step flat state-list ceiling (`j * (q + 4) + 8`, `< 2 ^ 63` for `j ≤ q < 2 ^ 31`). -/
@[expose] def listCap (q j : ℕ) : ℕ := j * (q + 4) + 8

/-- Invariant `skippedKeys` list ceiling (`2 ^ 28 * (q + 2) + 50000 * q + 25000`, `< 2 ^ 60`). -/
@[expose] def skCap (q : ℕ) : ℕ := 2 ^ 28 * (q + 2) + 50000 * q + 25000

section CapsAndMapM

theorem caps_zero {S : Sig} {w : ℕ} (hw0 : 0 < w) : ∀ t : Ty S, Caps w t (Shp.zero t)
  | .base _ | .nat => Nat.two_pow_pos w
  | .unit | .bool => trivial
  | .opt t | .tbl t => caps_zero hw0 t
  | .prod t u | .sum t u => ⟨caps_zero hw0 t, caps_zero hw0 u⟩
  | .list t => ⟨Nat.two_pow_pos w, caps_zero hw0 t⟩

theorem caps_max {S : Sig} {w : ℕ} : ∀ (t : Ty S) (a b : Shp t), Caps w t a → Caps w t b → Caps w t (Shp.max t a b)
  | .base _, _, _, ha, hb => max_lt ha hb
  | .unit, _, _, _, _ | .bool, _, _, _, _ => trivial
  | .nat, _, _, ha, hb => max_lt ha hb
  | .opt t, a, b, ha, hb | .tbl t, a, b, ha, hb => caps_max t a b ha hb
  | .prod t u, a, b, ha, hb | .sum t u, a, b, ha, hb =>
      ⟨caps_max t a.1 b.1 ha.1 hb.1, caps_max u a.2 b.2 ha.2 hb.2⟩
  | .list t, a, b, ha, hb => ⟨max_lt ha.1 hb.1, caps_max t a.2 b.2 ha.2 hb.2⟩

/-- Every shape entry in an abstract environment `ε` satisfies `Caps w`. -/
@[expose] def CapsEnv {S : Sig} (w : ℕ) : {Γ : List (Ty S)} → AEnv Γ → Prop
  | [], .nil => True
  | t :: _, .cons s ε => Caps w t s ∧ CapsEnv w ε

/-- Pull back a runtime environment along `ξ`. -/
@[expose] def renEnv {S : Sig} :
    {Γ : List (Ty S)} → {Δ : List (Ty S)} → (∀ ⦃u⦄, Var Γ u → Var Δ u) → Env Δ → Env Γ
  | [], _, _, _ => .nil
  | _ :: _, _, ξ, ρ => .cons (ρ.get (ξ .zero)) (renEnv (fun ⦃_⦄ v => ξ (.succ v)) ρ)

private theorem mem_gsupp_mapML {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {α β : Type} {f : α → OracleComp (unifSpec + wireSpec I) β} {P : β → Prop} : ∀ {xs : List α},
      (∀ x ∈ xs, ∀ y ∈ gsupp I A (f x), P y) →
      ∀ ys ∈ gsupp I A (mapML f xs), ys.length = xs.length ∧ ∀ y ∈ ys, P y
  | [], _, ys, hys => by
      cases mem_gsupp_pure hys
      exact ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | x :: xs, hf, ys, hys => by
      dsimp only [mapML] at hys
      obtain ⟨y, hy, hrest⟩ := mem_gsupp_bind hys
      obtain ⟨tl, htl, hpur⟩ := mem_gsupp_bind hrest
      cases mem_gsupp_pure hpur
      obtain ⟨hlen, hall⟩ := mem_gsupp_mapML (fun a ha => hf a (List.mem_cons_of_mem x ha)) tl htl
      refine ⟨by simp [hlen], fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact hf x List.mem_cons_self u hy
      · exact hall u hmem

private theorem sum_map_le_mul_right {α : Type} (c : ℕ) (g : α → ℕ) :
    ∀ (ys : List α), (∀ x ∈ ys, g x ≤ c) → (ys.map g).sum ≤ ys.length * c
  | [], _ => by simp
  | a :: l, h => by
      have ha := h a List.mem_cons_self
      have hl := sum_map_le_mul_right c g l (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem loopX_le_mul {α : Type} (K c : ℕ) (xs : List α) (g : α → ℕ)
    (hg : ∀ x ∈ xs.take K, g x ≤ c) : loopX K xs g ≤ K * c := by
  dsimp only [loopX]
  exact (sum_map_le_mul_right c g (xs.take K) hg).trans (Nat.mul_le_mul_right c (List.length_take_le K xs))

/-- Bounded monadic `mapM` combinator for `SessOK`. -/
theorem SessOK.mapM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {a b : Ty S}
    {P : Env Γ → Prop} (K : ℕ) (l : Expr O Γ (.list a)) (f : Comp O I (a :: Γ) b)
    (ElemIn : Env Γ → a.denote → Prop) (ElemOut : Env Γ → b.denote → Prop) {Bl Bf : ℕ} (hK : Fits w K)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork W.f l ρ ≤ Bl ∧
      ∀ x ∈ (l.eval ρ).take K, ElemIn ρ x)
    (hf : SessOK w enc A W (fun ρ' => P (envTl ρ') ∧ ElemIn (envTl ρ') (envHd ρ')) f
      (fun ρ' y => ElemOut (envTl ρ') y) Bf) :
    SessOK w enc A W P (.mapM K l f) (fun ρ ys => ys.length = min K (l.eval ρ).length ∧ ∀ y ∈ ys, ElemOut ρ y)
      (Bl + K * Bf) where
  fits ρ hP hρ := by
    obtain ⟨hlf, _, hle⟩ := hl ρ hP hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    exact ⟨hK, hlf, fun x hx =>
      hf.fits (.cons x ρ) ⟨hP, hle x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩⟩
  post ρ hP hρ ys hys := by
    obtain ⟨hlf, _, hle⟩ := hl ρ hP hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    obtain ⟨hlen, hall⟩ := mem_gsupp_mapML (P := fun y => ElemOut ρ y)
      (fun x hx y hy => hf.post (.cons x ρ) ⟨hP, hle x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩ y hy)
      ys hys
    rw [List.length_take] at hlen
    exact ⟨hlen, hall⟩
  dyn ρ hP hρ := by
    obtain ⟨hlf, hlw, hle⟩ := hl ρ hP hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    dsimp only [dynX]
    refine Nat.add_le_add hlw (loopX_le_mul K Bf (l.eval ρ) _ fun x hx => ?_)
    exact hf.dyn (.cons x ρ) ⟨hP, hle x hx⟩ ⟨hlv.2 x (List.mem_of_mem_take hx), hρ⟩

end CapsAndMapM

/-! ## §2. `1600`-Factor `spqrSiteD1600`, `sessSpqrDynKit1600`, & Pure-Op `sessCw1600` Gate -/

section SpqrSite1600

/-- Run-local `1600`-factor `SiteD` matching `InlineSpqrStateSplit.atomicSpqrStateSplitTbl_bnd0`. -/
@[expose] def spqrSiteD1600 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hw0 : 0 < w)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) :
    SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) :=
  SiteD.ofSize 1600 1600
    (sessPureOpSz ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w)
    (fun _ _ => 6) (fun g x => qc.XQ g x + 6)

private theorem withInlineE_orElse_local {S : Sig} {O : Ops S} (E : Compile.ExprCompile.ExtCode O)
    (t₁ t₂ : Compile.InlineOps.InlineTbl O) :
    withInlineE E (t₁.orElse t₂) = withInlineE (withInlineE E t₂) t₁ := by
  cases E
  dsimp only [withInlineE, Compile.InlineOps.InlineTbl.orElse]
  congr 1 <;> (funext o; cases t₁ o <;> rfl)

/-- Unconditional `OpTableOKSize … 1600 1600` on `sessSpqrExtCode … (atomicSpqrStateSplitTbl ℓ Pt w)`. -/
theorem sessSpqrExtCode_opTableOKSize_1600 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw64 : 64 ≤ w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) : OpTableOKSize
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)).opX
      (fun _ => True) 1600 1600
      (sessPureOpSz ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w) := by
  have hBase : OpTableOKSize (loopBase (atomicPureOps ℓ Pt)).opX (fun _ => True) 1600 1600
      (compSz ℓ Pt w) := fun _ _ _ => Nat.zero_le _
  have hSplitBnd := atomicSpqrStateSplitTbl_bnd0 ℓ Pt w hw64 (N := w) le_rfl (compSz ℓ Pt w) (fun _ => le_rfl)
  have hExtra := withInlineE_opTableOKSize (loopBase (atomicPureOps ℓ Pt)) (atomicSpqrStateSplitTbl ℓ Pt w) hBase
    (hSplitBnd.mono (W' := compOpW ℓ Pt) (fun _ _ => le_rfl) le_rfl (by decide : 4221 ≤ 4225)
      (fun _ => Nat.zero_le _))
  have hExtraAll : OpTableOKSize (withInlineE (loopBase (atomicPureOps ℓ Pt)) (atomicSpqrStateSplitTbl ℓ Pt w)).opX
      (fun _ => True) 1600 1600 (compSz ℓ Pt w) :=
    fun o _ x => hExtra o (Or.inr trivial) x
  have hMFBnd := (compMFTbl_bnd ℓ Pt w hw64 (N := w) (by omega) le_rfl).mono
    (fun o v => Nat.add_le_add (Nat.mul_le_mul_right _ (by decide : 1377 ≤ 1600))
      (Nat.mul_le_mul_right _ (by decide : 1377 ≤ 1600)))
    le_rfl le_rfl (fun _ => le_rfl)
  have hMF := withInlineE_opTableOKSize
    (withInlineE (loopBase (atomicPureOps ℓ Pt)) (atomicSpqrStateSplitTbl ℓ Pt w))
    (compMFTbl ℓ Pt w) hExtraAll hMFBnd
  have hPure : OpTableOKSize (inlineE ((compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w))).opX
      (fun _ => True) 1600 1600 (compSz ℓ Pt w) := by
    intro o _ x
    change (withInlineE (loopBase (atomicPureOps ℓ Pt))
      ((compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w))).opX o x ≤ _
    rw [withInlineE_orElse_local]
    exact hMF o (Or.inr trivial) x
  rintro ((((o₁ | _) | _) | _) | _) _ x
  · exact hPure o₁ trivial x
  all_goals exact Nat.zero_le _

/-- Concrete `1600`-factor `AtomicT1.DynKit` for `sessSpqrExtCode … (atomicSpqrStateSplitTbl ℓ Pt w)`;
its `.W` field is definitionally equal (`rfl`) to `spqrSiteD1600`. -/
@[expose] noncomputable def sessSpqrDynKit1600 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (_hw192 : w ≤ 192) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (M : RAMMacros)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) A)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) : DynKit w M (aEnc ℓ Pt) A
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
        (sessBaseExtCodeC w (by omega) qc)) :=
  DynKit.ofSize
    (sessSpqrExtCode_extOKOn_false (atomicSpqrStateSplitTbl ℓ Pt w) (by omega)) hfin
    (sessSpqrExtCode_opTableOKSize_1600 hw64 C K Dh encPt encT decT lam) (fun _ _ => 6) (fun g x => qc.XQ g x + 6)
    (fun _ _ => True) (fun e ρ _ => exprCalls_true e ρ) (fun s' _ e ρ _ => by
      let hw0 : 0 < w := by omega
      rw [reSampEC_sessBaseExtCodeC_eq w hw0 qc]
      change (atomicSampCodeR w hw0 rfl).XS s' (e.eval ρ) + 6 ≤ 6
      have h0 : (atomicSampCodeR (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
              (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) w hw0 rfl).XS
            s' (e.eval ρ) = 0 :=
        unifSampCodeR_XS (atomicBaseRand ℓ Pt w hw0) rfl s' (e.eval ρ)
      omega)
    (fun g _ _ _ _ => by
      let hw0 : 0 < w := by omega
      rw [reSampEC_sessBaseExtCodeC_eq w hw0 qc]
      exact le_rfl)

/-- Pure-operator excess (`min`-gated on `.bytesEq`/`.pbytesEq`, `dom + cod` elsewhere). -/
@[expose] def pureCallExc {ℓ : ℕ} {Pt : Type} (L G Nb K : ℕ)
    (H : OpHooks (atomicPureOps ℓ Pt)) (p : AtomicPureOp) (s : Shp ((atomicPureOps ℓ Pt).dom p)) : ℕ :=
  match p, s with
  | .bytesEq m₁ m₂, s' =>
      min (sessExcB L G (.bytes m₁) (show (ℕ × ℕ) × (ℕ × ℕ) from s').1)
          (sessExcB L G (.bytes m₂) (show (ℕ × ℕ) × (ℕ × ℕ) from s').2)
  | .pbytesEq m₁ m₂, s' =>
      min (sessExcB L G (.pbytes m₁) (show (ℕ × ℕ) × (ℕ × ℕ) from s').1)
          (sessExcB L G (.pbytes m₂) (show (ℕ × ℕ) × (ℕ × ℕ) from s').2)
  | p', s' =>
      sessExc L G Nb K _ s' + sessExc L G Nb K _ (H.opShp p' s')

/-- Gated `OpHooks` on `atomicPureOps ℓ Pt` (never gating tabled crypto/SPQR codomains). -/
@[expose] def pureGateHooks {ℓ : ℕ} {Pt : Type} (w L G Nb K : ℕ)
    (H : OpHooks (atomicPureOps ℓ Pt)) : OpHooks (atomicPureOps ℓ Pt) where
  opShp := H.opShp
  opIo p s := H.opIo p s + 2 ^ w * pureCallExc L G Nb K H p s

/-- Static `1600`-factor per-pure-op charge `1600 * (cost p + opCapL p)` at `(L, G, Nb, K)`. -/
@[expose] def pureCw1600 (ℓ : ℕ) (Pt : Type) (L G Nb K : ℕ) (p : AtomicPureOp) : ℕ :=
  let O := atomicPureOps ℓ Pt
  1600 * (O.cost p + opCapL O (sessLeafCap ℓ L G) Nb K p)

private theorem pureCallExc_zero_of_fits {ℓ : ℕ} {Pt : Type} (w L G Nb K : ℕ) (hw : 0 < w)
    (H : OpHooks (atomicPureOps ℓ Pt)) (p : AtomicPureOp) (s : Shp ((atomicPureOps ℓ Pt).dom p))
    (hf : Fits w (opFitsK * w * ((pureGateHooks w L G Nb K H).opIo p s + 1))) :
    pureCallExc L G Nb K H p s = 0 := by
  have hf' : opFitsK * w * (H.opIo p s + 2 ^ w * pureCallExc L G Nb K H p s + 1) < 2 ^ w := hf
  have hk : 1 ≤ opFitsK * w := Nat.mul_pos (by decide) hw
  rcases Nat.eq_zero_or_pos (pureCallExc L G Nb K H p s) with h0 | hpos
  · exact h0
  · exfalso
    have h1 : 2 ^ w ≤ 2 ^ w * pureCallExc L G Nb K H p s := Nat.le_mul_of_pos_right _ hpos
    have h2 : H.opIo p s + 2 ^ w * pureCallExc L G Nb K H p s + 1 ≤
        opFitsK * w * (H.opIo p s + 2 ^ w * pureCallExc L G Nb K H p s + 1) :=
      Nat.le_mul_of_pos_left _ hk
    omega

private theorem blob_le_of_exc_zero_local (L n w s1 s2 : ℕ) (hw : 0 < w)
    (hb : (n + w - 1) / w ≤ s1) (he : 9 * n + 1 ≤ s2) (hx : min (w * s1 - L) (s2 - (9 * L + 1)) = 0) : n ≤ L := by
  have hdiv := Nat.div_add_mod (n + w - 1) w
  have hmod := Nat.mod_lt (n + w - 1) hw
  have h2 := Nat.mul_le_mul_left w hb
  rcases Nat.min_eq_zero_iff.mp hx with h | h <;> omega

private def isPureBlobEq : AtomicPureOp → Bool
  | .bytesEq _ _ | .pbytesEq _ _ => true
  | _ => false


section AutoVars

variable {ℓ : ℕ} {Pt : Type}

local notation "sEnc" => aEnc ℓ Pt

private theorem pureCallExc_eq_of_not_blobEq (L G Nb K : ℕ)
 (H : OpHooks (atomicPureOps ℓ Pt)) (p : AtomicPureOp) (h : isPureBlobEq p = false)
 (s : Shp ((atomicPureOps ℓ Pt).dom p)) :
    pureCallExc L G Nb K H p s =
      sessExc L G Nb K _ s + sessExc L G Nb K _ (H.opShp p s) := by
  cases p <;> first | exact Bool.noConfusion h | rfl

/-- `1600`-factor site-weight bound on any gated pure operator call (`64 ≤ w`). -/
theorem sessPureOpWeight1600_le_of_gate {w : ℕ} [BitCodec Pt] [DecidableEq Pt]
 [Zero Pt] (hw64 : 64 ≤ w)
 {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
 {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 (L G Nb K : ℕ) (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (sEnc))
 (p : AtomicPureOp) (s : Shp ((atomicPureOps ℓ Pt).dom p))
 (x : ((atomicPureOps ℓ Pt).dom p).denote)
 (hx : Sat (sEnc) _ s x)
 (hf : Fits w (opFitsK * w * ((pureGateHooks w L G Nb K H).opIo p s + 1))) :
    let o : (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).Op := .inl (.inl (.inl (.inl p)))
    1600 * (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).cost o +
      1600 * sessPureOpSz ℓ Pt (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w o x ≤
      pureCw1600 ℓ Pt L G Nb K p := by
  intro o
  have hex := pureCallExc_zero_of_fits w L G Nb K (by omega) H p s hf
  by_cases hbe : isPureBlobEq p = true
  · cases p with
    | bytesEq m₁ m₂ =>
        rcases x with ⟨a, b⟩
        dsimp only [pureCallExc] at hex
        have hminL : min a.length b.length ≤ L := by
          rcases Nat.min_eq_zero_iff.mp hex with h1 | h2
          · have ha := hx.1.2; rw [aEnc_bytes_length] at ha
            exact (Nat.min_le_left _ _).trans
              (blob_le_of_exc_zero_local L a.length m₁ s.1.1 s.1.2 m₁.pos hx.1.1 ha h1)
          · have hb := hx.2.2; rw [aEnc_bytes_length] at hb
            exact (Nat.min_le_right _ _).trans
              (blob_le_of_exc_zero_local L b.length m₂ s.2.1 s.2.2 m₂.pos hx.2.1 hb h2)
        have hdiv : min a.length b.length / w + 1 ≤ (L + 31) / 32 + 1 := by
          have h1 : min a.length b.length / w ≤ L / w := Nat.div_le_div_right hminL
          have h2 : L / w ≤ L / 64 := Nat.div_le_div_left hw64 (by norm_num)
          have h3 : L / 64 ≤ (L + 31) / 32 :=
            (Nat.div_le_div_left (by norm_num : 32 ≤ 64) (by norm_num)).trans (Nat.div_le_div_right (by omega))
          omega
        change 1600 * (atomicPureOps ℓ Pt).cost (.bytesEq m₁ m₂) + 1600 * (min a.length b.length / w + 1) ≤
          1600 * ((atomicPureOps ℓ Pt).cost (.bytesEq m₁ m₂) + (((L + 31) / 32 + 1 + ((L + 31) / 32 + 1) + 1) + 1))
        omega
    | pbytesEq m₁ m₂ =>
        rcases x with ⟨a, b⟩
        dsimp only [pureCallExc] at hex
        have hminL : min a.length b.length ≤ L := by
          rcases Nat.min_eq_zero_iff.mp hex with h1 | h2
          · have ha := hx.1.2; rw [aEnc_pbytes_length] at ha
            exact (Nat.min_le_left _ _).trans
              (blob_le_of_exc_zero_local L a.length m₁ s.1.1 s.1.2 m₁.pos hx.1.1 ha h1)
          · have hb := hx.2.2; rw [aEnc_pbytes_length] at hb
            exact (Nat.min_le_right _ _).trans
              (blob_le_of_exc_zero_local L b.length m₂ s.2.1 s.2.2 m₂.pos hx.2.1 hb h2)
        have hdiv : min a.length b.length / w + 1 ≤ (L + 31) / 32 + 1 := by
          have h1 : min a.length b.length / w ≤ L / w := Nat.div_le_div_right hminL
          have h2 : L / w ≤ L / 64 := Nat.div_le_div_left hw64 (by norm_num)
          have h3 : L / 64 ≤ (L + 31) / 32 :=
            (Nat.div_le_div_left (by norm_num : 32 ≤ 64) (by norm_num)).trans (Nat.div_le_div_right (by omega))
          omega
        change 1600 * (atomicPureOps ℓ Pt).cost (.pbytesEq m₁ m₂) + 1600 * (min a.length b.length / w + 1) ≤
          1600 * ((atomicPureOps ℓ Pt).cost (.pbytesEq m₁ m₂) +
            (((L + 31) / 32 + 1 + ((L + 31) / 32 + 1) + 1) + 1))
        omega
    | _ => exact Bool.noConfusion hbe
  · rw [pureCallExc_eq_of_not_blobEq L G Nb K H p (Bool.eq_false_iff.mpr hbe) s] at hex
    have hCall : CallLe (O := atomicPureOps ℓ Pt) (sessLeaf ℓ L G) Nb K p x :=
      ⟨sessLeafLe_of_sat L G Nb K _ s x hx (by omega), sessLeafLe_of_sat L G Nb K _ _ _ (hH p s x hx).1 (by omega)⟩
    have hio := ioW_le_opCapL (O := atomicPureOps ℓ Pt) (sessLeaf_io_le ℓ L G) p x hCall
    have hsz := sessPureOpSz_le_ioW (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw64 o x
    change 1600 * (atomicPureOps ℓ Pt).cost p + 1600 * sessPureOpSz ℓ Pt w o x ≤
      1600 * ((atomicPureOps ℓ Pt).cost p + opCapL (atomicPureOps ℓ Pt) (sessLeafCap ℓ L G) Nb K p)
    have hioEq : (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).ioW o x =
        (atomicPureOps ℓ Pt).ioW p x := rfl
    rw [hioEq] at hsz
    omega

end AutoVars

end SpqrSite1600

/-! ## §3. Shape-Driven Domain Bit-Length (`tyDomBits`) & Sharp `dfSessQueryCodeAll_tight` `XQ + 6` Bounds -/

section QueryBounds

/-- Exact `sLayPt` bit-length upper bound extracted directly from `Sat (aEnc ℓ Pt) t sh x`. -/
@[expose] def tyDomBits {ℓ : ℕ} {Pt : Type} : (t : Ty (atomicSig ℓ Pt)) → Shp t → ℕ
  | .unit, _ => 0
  | .bool, _ => 1
  | .nat, s => 2 * bits (show ℕ from s) + 2
  | .base _, s => (show ℕ × ℕ from s).2
  | .opt t, s => 1 + tyDomBits t s
  | .prod t u, s => tyDomBits t s.1 + tyDomBits u s.2
  | .sum t u, s => 1 + max (tyDomBits t s.1) (tyDomBits u s.2)
  | .list t, s => (show ℕ from s.1) * (1 + tyDomBits t s.2) + 1
  | .tbl _, _ => 0

private theorem layEncList_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {t : Ty (atomicSig ℓ Pt)}
    (L : Native.Layout.Lay t) (c : ℕ) : ∀ (xs : List t.denote), (∀ x ∈ xs, (layEnc (aEnc ℓ Pt) L x).length ≤ c) →
      (layEncList (aEnc ℓ Pt) L xs).length ≤ xs.length * (1 + c) + 1
  | [], _ => by simp [layEncList]
  | a :: l, h => by
      have ha := h a List.mem_cons_self
      have hl := layEncList_len_le L c l (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [layEncList, List.length_cons, List.length_append, Nat.add_mul, Nat.one_mul] at hl ⊢
      omega

theorem layEnc_len_le_tyDomBits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (sh : Shp t) (x : t.denote),
      Sat (aEnc ℓ Pt) t sh x →
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) x).length ≤ tyDomBits t sh
  | .unit, _, _, _, _ => by simp [sLayPt, layEnc, tyDomBits]
  | .bool, _, _, _, _ => by simp [sLayPt, layEnc, tyDomBits]
  | .nat, h, sh, x, hx => by
      have hsx : (x : ℕ) ≤ (show ℕ from sh) := hx
      rw [Native.SessLayPt.sLayPt_layEnc .nat h x]
      change (BitCodec.encode x).length ≤ 2 * bits (show ℕ from sh) + 2
      have h1 := encode_nat_length_le x
      have h2 := bits_mono hsx
      omega
  | .base b, _, sh, x, hx => by
      simp only [sLayPt, layEnc, tyDomBits]
      exact hx.2
  | .opt _, _, _, none, _ => by simp [sLayPt, layEnc, tyDomBits]
  | .opt t, h, sh, some a, hx => by
      simp only [sLayPt, layEnc, List.length_cons, tyDomBits]
      have ha := layEnc_len_le_tyDomBits t h sh a hx
      omega
  | .prod t u, h, sh, (a, b), hx => by
      simp only [sLayPt, layEnc, List.length_append, tyDomBits]
      exact Nat.add_le_add (layEnc_len_le_tyDomBits t h.1 sh.1 a hx.1) (layEnc_len_le_tyDomBits u h.2 sh.2 b hx.2)
  | .sum t _, h, sh, .inl a, hx => by
      simp only [sLayPt, layEnc, List.length_cons, tyDomBits]
      have ha := layEnc_len_le_tyDomBits t h.1 sh.1 a hx
      omega
  | .sum _ u, h, sh, .inr b, hx => by
      simp only [sLayPt, layEnc, List.length_cons, tyDomBits]
      have hb := layEnc_len_le_tyDomBits u h.2 sh.2 b hx
      omega
  | .list t, h, sh, xs, hx => by
      simp only [sLayPt, layEnc, tyDomBits]
      exact (layEncList_len_le (sLayPt ℓ Pt t h) (tyDomBits t sh.2) xs
        (fun a ha => layEnc_len_le_tyDomBits t h sh.2 a (hx.2 a ha))).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hx.1) 1)
  | .tbl _, h, _, _, _ => h.elim

/-- Arbitrary-slope `(2 * M_q + 1) * |encode q| + (K_cod + 2) * cap` bound on `primTagXQCap`
(generalizing `OuterDFDeliverForgeLift.primTagXQCap_XQ_le` so `.spqrChainAddEpoch` at `M_q = 2048`
and all 31 flat tags at `M_q = 48` share one proof). -/
theorem primTagXQCap_XQ_le_gen {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) (S0 : NSerI w (aEnc ℓ Pt) Compile.QueryG.regQ
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (ha : adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) = true)
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote) {K_cod C_ser M_q : ℕ}
    (hK : sLayPtK ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) ≤ K_cod)
    (hSer : S0.time x ≤ M_q * (BitCodec.encode
      ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)).length + C_ser) :
    primTagXQCap hI w cap S0 (adm_noTbl _ ha) x + 6 ≤
      (2 * M_q + 1) * (BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)).length +
        (K_cod + 2) * cap + K_cod + 2 * C_ser + w + 64 := by
  dsimp only [sessBaseIface] at *
  set qlen := (BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)).length
  let L := sLayPt ℓ Pt ((Fig8Compile.sessPtIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)
  have hlayK : layK L ≤ K_cod := by
    dsimp only [L]
    rw [layK_sLayPt_eq _ _ ha]
    exact hK
  have hndes : ndesTD L w cap ≤ (K_cod + 1) * cap + K_cod + 1 + w + 16 := by
    dsimp only [ndesTD]
    have hm : (layK L + 1) * (cap + 1) ≤ (K_cod + 1) * (cap + 1) := Nat.mul_le_mul_right _ (by omega)
    have hd : (K_cod + 1) * (cap + 1) = (K_cod + 1) * cap + K_cod + 1 := by ring
    omega
  have h2Ser : 2 * S0.time x + qlen ≤ (2 * M_q + 1) * qlen + 2 * C_ser := by
    have hd2 : (2 * M_q + 1) * qlen = 2 * (M_q * qlen) + qlen := by ring
    have hm : M_q * qlen ≤ M_q * qlen := le_rfl
    omega
  have hcap2 : cap + (K_cod + 1) * cap = (K_cod + 2) * cap := by ring
  dsimp only [primTagXQCap]
  change 2 * (5 + S0.time x + 5) + (qlen + cap) + 4 + ndesTD L w cap + 12 + 6 ≤ _
  omega

private theorem flatTimeConst_le_upper_local {S : Sig} :
    ∀ (t : Ty S) (π : List Bool), flatTimeConst t π ≤ flatTimeUpper t π.length
  | .unit, _ | .list _, _ | .tbl _, _ => Nat.zero_le _
  | .bool, π | .nat, π | .base _, π => by
      have := Compile.MacroWord.Nav.navCode_length_le π
      simp only [flatTimeConst, flatTimeUpper]
      omega
  | .opt t, π => by
      have h1 := Compile.MacroWord.Nav.navCode_length_le π
      have h2 := flatTimeConst_le_upper_local t (π ++ [false])
      simp only [flatTimeConst, flatTimeUpper, List.length_append, List.length_singleton] at h2 ⊢
      omega
  | .prod t u, π => by
      have h1 := Compile.MacroWord.Nav.navCode_length_le π
      have h2 := flatTimeConst_le_upper_local t (π ++ [false])
      have h3 := flatTimeConst_le_upper_local u (π ++ [true])
      simp only [flatTimeConst, flatTimeUpper, List.length_append, List.length_singleton] at h2 h3 ⊢
      omega
  | .sum t u, π => by
      have h0 := Compile.MacroWord.Nav.navCode_length_le π
      have h1 := flatTimeConst_le_upper_local t (π ++ [true])
      have h2 := flatTimeConst_le_upper_local u (π ++ [true])
      simp only [flatTimeConst, flatTimeUpper, List.length_append, List.length_singleton] at h1 h2 ⊢
      omega

private theorem sessDomSer_time_le_local {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (o : SessOp) (ho : sessOpFlat o = true) (x : (sessDomTy ℓ Pt o).denote) {C_f : ℕ}
    (hC : flatTimeUpper (sessDomTy ℓ Pt o) 0 ≤ C_f) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho).time x ≤
      48 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho).bits x).length + C_f := by
  have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    ([false] ++ sessOpTagBits o) (sessDomTy ℓ Pt o) (sessDom_tyFlat o ho) x
  have hc0 : flatTimeConst (sessDomTy ℓ Pt o) [] ≤ C_f :=
    (flatTimeConst_le_upper_local (sessDomTy ℓ Pt o) []).trans hC
  exact ht.trans (Nat.add_le_add_left hc0 _)

/-- Wire-length slope (`4097` on `.spqr .spqrChainAddEpoch`, `97` on all other tags). -/
@[expose] def tagQuerySlope {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → ℕ
  | .inl ⟨.inr .spqrChainAddEpoch, _⟩ => 4097
  | _ => 97

/-- Per-tag `XQ + 6` bound on ALL 32 primitive tags + `.samplePt` of `mkSessQueryCodeAll_cap`,
retaining the exact codomain constant `sLayPtK (cod g)` (`147` on `.hmacSha256Op`, `306` on
`.chainStep`)! -/
theorem mkSessQueryCodeAll_cap_prim_XQ_le_exact {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w) (chalQC : QueryCode I)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) (hprim : ∀ g₀, g ≠ .inr (.inr g₀))
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote) :
    let K_cod := sLayPtK ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g)
    let qlen := (BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)).length
    (mkSessQueryCodeAll_cap hI w hw0 cap chalQC).XQ g x + 6 ≤
      tagQuerySlope g * qlen + (K_cod + 2) * cap + K_cod + w + 33000 := by
  intro K_cod qlen
  let M_slope := tagQuerySlope g
  change (mkSessQueryCodeAll_cap hI w hw0 cap chalQC).XQ g x + 6 ≤
    M_slope * qlen + (K_cod + 2) * cap + K_cod + w + 33000
  rcases g with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · cases o
    have h1 := primTagXQCap_XQ_le_gen (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI (cap := cap)
      (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩)
      (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) rfl x
      (K_cod := K_cod) (C_ser := 1000) (M_q := 48) le_rfl
      (by
        have ht := sessDomSer_time_le_local (ℓ := ℓ) (Pt := Pt) (w := w) .ptEnc rfl x
          (C_f := 1000) (by simp only [flatTimeUpper]; omega)
        have hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEnc rfl).bits x =
            BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
              (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) x) :=
          ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x
        change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEnc rfl).time x ≤ _
        rwa [hb] at ht)
    dsimp only [mkSessQueryCodeAll_cap, M_slope, tagQuerySlope, qlen] at h1 ⊢
    omega
  · have h1 := primTagXQCap_XQ_le_gen (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI (cap := cap)
      (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩)
      (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o) (symCod_adm o) x
      (K_cod := K_cod) (C_ser := 1000) (M_q := 48) le_rfl
      (by
        have ht := sessDomSer_time_le_local (ℓ := ℓ) (Pt := Pt) (w := w) (.sym o) rfl x
          (C_f := 1000) (by cases o <;> simp only [flatTimeUpper] <;> omega)
        have hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.sym o) rfl).bits x =
            BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
              (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩) x) :=
          symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o x
        change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.sym o) rfl).time x ≤ _
        rwa [hb] at ht)
    dsimp only [mkSessQueryCodeAll_cap, M_slope, tagQuerySlope, qlen] at h1 ⊢
    omega
  · have h1 := primTagXQCap_XQ_le_gen (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI (cap := cap)
      (.inl ⟨.inl (.inl (.inr o)), h⟩)
      (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o) (grpCod_adm o) x
      (K_cod := K_cod) (C_ser := 1000) (M_q := 48) le_rfl
      (by
        have ht := sessDomSer_time_le_local (ℓ := ℓ) (Pt := Pt) (w := w) (.grp o) rfl x
          (C_f := 1000) (by cases o <;> simp only [flatTimeUpper] <;> omega)
        have hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.grp o) rfl).bits x =
            BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
              (.inl ⟨.inl (.inl (.inr o)), h⟩) x) :=
          grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o x
        change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.grp o) rfl).time x ≤ _
        rwa [hb] at ht)
    dsimp only [mkSessQueryCodeAll_cap, M_slope, tagQuerySlope, qlen] at h1 ⊢
    omega
  · cases o
    have h1 := primTagXQCap_XQ_le_gen (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI (cap := cap)
      (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩)
      (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) rfl x
      (K_cod := K_cod) (C_ser := 1000) (M_q := 48) le_rfl
      (by
        have ht := sessDomSer_time_le_local (ℓ := ℓ) (Pt := Pt) (w := w) .ptDec rfl x
          (C_f := 1000) (by simp only [flatTimeUpper]; omega)
        have hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptDec rfl).bits x =
            BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
              (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) x) :=
          ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x
        change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptDec rfl).time x ≤ _
        rwa [hb] at ht)
    dsimp only [mkSessQueryCodeAll_cap, M_slope, tagQuerySlope, qlen] at h1 ⊢
    omega
  · cases o with
    | decEncCheck =>
        have h1 := primTagXQCap_XQ_le_gen (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) hI (cap := cap)
          (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩)
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck) rfl x
          (K_cod := K_cod) (C_ser := 1000) (M_q := 48) le_rfl
          (by
            have ht := sessDomSer_time_le_local (ℓ := ℓ) (Pt := Pt) (w := w) (.curve .decEncCheck)
              rfl x (C_f := 1000) (by simp only [flatTimeUpper]; omega)
            have hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.curve .decEncCheck) rfl).bits x =
                BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
                  (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) x) :=
              curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck x
            change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.curve .decEncCheck) rfl).time x ≤ _
            rwa [hb] at ht)
        dsimp only [mkSessQueryCodeAll_cap, M_slope, tagQuerySlope, qlen] at h1 ⊢
        omega
    | checkRatchetKeyOnCurve =>
        have h1 := primTagXQCap_XQ_le_gen (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) hI (cap := cap)
          (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩)
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve) rfl x
          (K_cod := K_cod) (C_ser := 1000) (M_q := 48) le_rfl
          (by
            have ht := sessDomSer_time_le_local (ℓ := ℓ) (Pt := Pt) (w := w)
              (.curve .checkRatchetKeyOnCurve) rfl x (C_f := 1000)
              (by simp only [flatTimeUpper]; omega)
            have hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]
                (.curve .checkRatchetKeyOnCurve) rfl).bits x =
                BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
                  (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩) x) :=
              curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve x
            change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]
              (.curve .checkRatchetKeyOnCurve) rfl).time x ≤ _
            rwa [hb] at ht)
        dsimp only [mkSessQueryCodeAll_cap, M_slope, tagQuerySlope, qlen] at h1 ⊢
        omega
  · by_cases ho : spqrOpFlat o = true
    · have h1 := primTagXQCap_XQ_le_gen (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hI (cap := cap)
        (.inl ⟨.inr o, h⟩)
        (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho) (spqrCod_adm o) x
        (K_cod := K_cod) (C_ser := 1500) (M_q := 48) le_rfl
        (by
          have ht := sessDomSer_time_le_local (ℓ := ℓ) (Pt := Pt) (w := w) (.spqr o) ho x
            (C_f := 1500) (by
              cases o <;> first
                | exact Bool.noConfusion ho
                | (simp only [flatTimeUpper]; omega))
          have hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.spqr o) ho).bits x =
              BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
                (.inl ⟨.inr o, h⟩) x) :=
            spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho x
          change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.spqr o) ho).time x ≤ _
          rwa [hb] at ht)
      have hM : M_slope = 97 := by
        cases o <;> first | exact Bool.noConfusion ho | rfl
      unfold mkSessQueryCodeAll_cap
      dsimp only
      simp only [ho, ↓reduceDIte]
      rw [hM]
      dsimp only [qlen] at h1 ⊢
      omega
    · have ho' : o = .spqrChainAddEpoch := by
        cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      have h1 := primTagXQCap_XQ_le_gen (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hI (cap := cap)
        (.inl ⟨.inr .spqrChainAddEpoch, h⟩)
        (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (spqrCod_adm .spqrChainAddEpoch) x
        (K_cod := K_cod) (C_ser := 16384) (M_q := 2048) le_rfl
        (by
          have ht := spqrChainAddEpochDomSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x
          have hb : (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]).bits x =
              BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
                (.inl ⟨.inr .spqrChainAddEpoch, h⟩) x) :=
            spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x
          rwa [hb] at ht)
      unfold mkSessQueryCodeAll_cap
      dsimp only
      simp only [show spqrOpFlat .spqrChainAddEpoch = false from rfl, Bool.false_eq_true, ↓reduceDIte]
      dsimp only [M_slope, tagQuerySlope, qlen] at h1 ⊢
      omega
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · have h1 := primTagXQCap_XQ_le_gen (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hI (cap := cap)
        (.inr (.inl ⟨.base .pt, h⟩))
        (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) rfl x
        (K_cod := K_cod) (C_ser := 1000) (M_q := 48) le_rfl
        (by
          have ht := sessDomSer_time_le_local (ℓ := ℓ) (Pt := Pt) (w := w) .samplePt rfl x
            (C_f := 1000) (by simp only [flatTimeUpper]; omega)
          have hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .samplePt rfl).bits x =
              BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
                (.inr (.inl ⟨.base .pt, h⟩)) x) :=
            samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x
          change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .samplePt rfl).time x ≤ _
          rwa [hb] at ht)
      dsimp only [mkSessQueryCodeAll_cap, M_slope, tagQuerySlope, qlen] at h1 ⊢
      omega
  · exact (hprim g₀ rfl).elim

theorem dom_noTbl_of_primTag_poly {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true }) :
    ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inl g₁)).NoTbl := by
  rcases g₁ with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩
  · exact nomatch h
  · cases o; trivial
  · cases o <;> trivial
  · cases o <;> trivial
  · cases o; trivial
  · cases o <;> trivial
  · cases o <;> trivial

private theorem findIdx_go_le_local {α : Type} (p : α → Bool) :
    ∀ (l : List α) (acc : ℕ), List.findIdx.go p l acc ≤ acc + l.length
  | [], acc => by simp [List.findIdx.go]
  | a :: l, acc => by
      simp only [List.findIdx.go, List.length_cons]
      cases p a <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · have := findIdx_go_le_local p l (acc + 1); omega
      · omega

private theorem idxOf_le_length_local {α : Type} [BEq α] (a : α) (l : List α) : l.idxOf a ≤ l.length := by
  simpa [List.idxOf, List.findIdx] using findIdx_go_le_local (· == a) l 0

@[expose] def opHmacTagExtra : SessOp → ℕ
  | .sym (.hmacSha256Op m) => 2 * bits m.1
  | _ => 0

theorem sessOpTagBits_len_le (op : SessOp) : ([false] ++ sessOpTagBits op).length ≤ 24 + opHmacTagExtra op := by
  rw [List.length_append, List.length_singleton, sessOpTagBits_eq]
  have hb4 : ∀ n : ℕ, n < 16 → (BitCodec.encode n).length ≤ 10 := fun n hn => by
    have h1 := encode_nat_length_le n
    have h2 : bits n ≤ bits 15 := bits_mono (by omega : n ≤ 15)
    have h3 : bits 15 = 4 := by decide
    omega
  rcases op with o | o | o | _ | _ | o | _
  · have h0 := hb4 0 (by decide)
    have hidx : symOpList.idxOf o + 1 < 16 := by
      have := idxOf_le_length_local o symOpList
      have hL : symOpList.length = 10 := rfl
      omega
    have hi := hb4 (symOpList.idxOf o + 1) hidx
    cases o with
    | hmacSha256Op m =>
        have hw := encode_nat_length_le m.1
        change 1 + (BitCodec.encode (0 : ℕ) ++
          (BitCodec.encode (0 : ℕ) ++ BitCodec.encode m.1)).length ≤ 24 + 2 * bits m.1
        rw [List.length_append, List.length_append]
        omega
    | _ =>
        change 1 + (BitCodec.encode (0 : ℕ) ++ BitCodec.encode (_ + 1)).length ≤ 24 + 0
        rw [List.length_append]
        omega
  · have h1 := hb4 1 (by decide)
    have hidx : grpOpList.idxOf o < 16 := by
      have := idxOf_le_length_local o grpOpList
      have hL : grpOpList.length = 8 := rfl
      omega
    have hi := hb4 (grpOpList.idxOf o) hidx
    change 1 + (BitCodec.encode (1 : ℕ) ++ BitCodec.encode (grpOpList.idxOf o)).length ≤ 24 + 0
    rw [List.length_append]; omega
  · have h2 := hb4 2 (by decide)
    have hidx : spqrOpList.idxOf o < 16 := by
      have := idxOf_le_length_local o spqrOpList
      have hL : spqrOpList.length = 12 := rfl
      omega
    have hi := hb4 (spqrOpList.idxOf o) hidx
    change 1 + (BitCodec.encode (2 : ℕ) ++ BitCodec.encode (spqrOpList.idxOf o)).length ≤ 24 + 0
    rw [List.length_append]; omega
  · have h3 := hb4 3 (by decide)
    change 1 + (BitCodec.encode (3 : ℕ)).length ≤ 24 + 0; omega
  · have h4 := hb4 4 (by decide)
    change 1 + (BitCodec.encode (4 : ℕ)).length ≤ 24 + 0; omega
  · have h5 := hb4 5 (by decide)
    have hidx : curveOpList.idxOf o < 16 := by
      have := idxOf_le_length_local o curveOpList
      have hL : curveOpList.length = 2 := rfl
      omega
    have hi := hb4 (curveOpList.idxOf o) hidx
    change 1 + (BitCodec.encode (5 : ℕ) ++ BitCodec.encode (curveOpList.idxOf o)).length ≤ 24 + 0
    rw [List.length_append]; omega
  · have h6 := hb4 6 (by decide)
    change 1 + (BitCodec.encode (6 : ℕ)).length ≤ 24 + 0; omega

/-- Extra wire-tag bit allowance for parametric `.hmacSha256Op m` (`0` on all other tags). -/
@[expose] def tagHmacBits {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag → ℕ
  | .inl ⟨.inl (.inl (.inl (.inr (.inr (.hmacSha256Op m))))), _⟩ => 2 * bits m.1
  | _ => 0

theorem sessDomSer_bits_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (op : SessOp) (hop : sessOpFlat op = true) (x : (sessDomTy ℓ Pt op).denote) :
    ((sessDomSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] op hop).bits x).length ≤
      24 + opHmacTagExtra op + (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (sessDomTy ℓ Pt op)
        (tyFlat_noTbl _ (sessDom_tyFlat op hop))) x).length := by
  rw [sessDomSer, prefixedFlatSer_bits, ← Native.SessLayPt.sLayPt_layEnc, List.length_append]
  exact Nat.add_le_add_right (sessOpTagBits_len_le op) _

@[expose] def primHmacTagExtraPoly {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true }) : ℕ :=
  match g₁.1 with
  | .inl (.inl (.inl (.inr (.inr (.hmacSha256Op m))))) => 2 * bits m.1
  | _ => 0


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "dfBaseI" => sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

theorem toQ_prim_encode_len_le_poly
 [MainSecurity.OracleRangeCodec W] [BitCodec W.Domain]
 (hI : Computational.Proofs.ReductionDsl.OpQuery.WireBij W I)
 (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true })
 (qbits : ℕ)
 (x : ((sBaseI).dom (.inl g₁)).denote)
 (hx : (layEnc (sEnc) (sLayPt ℓ Pt _ (dom_noTbl_of_primTag_poly (I := I) g₁)) x).length ≤ qbits) :
    (BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inl g₁) x)).length ≤
      24 + primHmacTagExtraPoly g₁ + qbits := by
  rcases g₁ with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩
  · exact nomatch h
  · cases o
    have hb : (ptEncDomSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false]).bits x =
        BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
          (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) x) :=
      ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] x
    rw [← hb]
    exact (sessDomSer_bits_len_le (ℓ := ℓ) (Pt := Pt) .ptEnc rfl x).trans (Nat.add_le_add_left hx 24)
  · have hb : (symOpDomSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] o).bits x =
        BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
          (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩) x) :=
      symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] o x
    have hl := sessDomSer_bits_len_le (ℓ := ℓ) (Pt := Pt) (.sym o) rfl x
    have htagEq : opHmacTagExtra (.sym o) =
        primHmacTagExtraPoly (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩ := by
      cases o <;> rfl
    rw [← hb]; rw [htagEq] at hl
    exact hl.trans (Nat.add_le_add_left hx _)
  · have hb : (grpOpDomSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] o).bits x =
        BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
          (.inl ⟨.inl (.inl (.inr o)), h⟩) x) :=
      grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] o x
    rw [← hb]
    exact (sessDomSer_bits_len_le (ℓ := ℓ) (Pt := Pt) (.grp o) rfl x).trans (Nat.add_le_add_left hx 24)
  · cases o
    have hb : (ptDecDomSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false]).bits x =
        BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
          (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) x) :=
      ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] x
    rw [← hb]
    exact (sessDomSer_bits_len_le (ℓ := ℓ) (Pt := Pt) .ptDec rfl x).trans (Nat.add_le_add_left hx 24)
  · cases o with
    | decEncCheck =>
        have hb : (curveOpDomSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] .decEncCheck).bits x =
            BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
              (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) x) :=
          curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] .decEncCheck x
        rw [← hb]
        exact (sessDomSer_bits_len_le (ℓ := ℓ) (Pt := Pt) (.curve .decEncCheck) rfl x).trans
          (Nat.add_le_add_left hx 24)
    | checkRatchetKeyOnCurve =>
        have hb : (curveOpDomSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] .checkRatchetKeyOnCurve).bits x =
            BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
              (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩) x) :=
          curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] .checkRatchetKeyOnCurve x
        rw [← hb]
        exact (sessDomSer_bits_len_le (ℓ := ℓ) (Pt := Pt) (.curve .checkRatchetKeyOnCurve) rfl x).trans
          (Nat.add_le_add_left hx 24)
  · by_cases ho : spqrOpFlat o = true
    · have hb : (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] o ho).bits x =
          BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inl ⟨.inr o, h⟩) x) :=
        spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] o ho x
      rw [← hb]
      exact (sessDomSer_bits_len_le (ℓ := ℓ) (Pt := Pt) (.spqr o) ho x).trans (Nat.add_le_add_left hx 24)
    · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      let gAdd : (sBaseI).Tag := .inl ⟨.inr .spqrChainAddEpoch, h⟩
      have hnt := dom_noTbl_of_primTag_poly (I := I) ⟨.inr .spqrChainAddEpoch, h⟩
      have heqEnc : BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ gAdd x) =
          [false] ++ sessOpTagBits (.spqr .spqrChainAddEpoch) ++
            ((sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)).bitCodec hnt).encode x := rfl
      have hlayEq : ((sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)).bitCodec hnt).encode x =
          layEnc (sEnc) (sLayPt ℓ Pt (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) hnt) x :=
        (Native.SessLayPt.sLayPt_layEnc (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) hnt x).symm
      change (BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ gAdd x)).length ≤ _
      rw [heqEnc, hlayEq, List.length_append]
      exact Nat.add_le_add (sessOpTagBits_len_le (.spqr .spqrChainAddEpoch)) hx

theorem toQ_samplePt_encode_len_le_poly
 [MainSecurity.OracleRangeCodec W] [BitCodec W.Domain]
 (hI : Computational.Proofs.ReductionDsl.OpQuery.WireBij W I)
 (g₂ : { s // (ptStbl ℓ Pt W I s).isSome = true })
 (sh : Shp ((sBaseI).dom (.inr (.inl g₂))))
 (x : ((sBaseI).dom (.inr (.inl g₂))).denote)
 (hx : SatE _ sh x) :
    (BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inr (.inl g₂)) x)).length ≤
      24 + 0 + tyDomBits _ sh := by
  rcases g₂ with ⟨s, h⟩
  rcases s with _ | _ | (_ | _ | _ | _)
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · have hlay := layEnc_len_le_tyDomBits .unit trivial sh x hx
    have hb : (samplePtDomSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false]).bits x =
        BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
          (.inr (.inl ⟨.base .pt, h⟩)) x) :=
      samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] x
    rw [← hb]
    exact (sessDomSer_bits_len_le (ℓ := ℓ) (Pt := Pt) .samplePt rfl x).trans (Nat.add_le_add_left hlay 24)

private theorem toQ_encode_len_le_tyDomBits
 (g : (dfBaseI).Tag)
 (sh : Shp ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).dom g))
 (x : ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).dom g).denote)
 (hx : SatE _ sh x) :
    (BitCodec.encode ((sessBaseWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) (fig8SmDFWireBij ℓ Pt)).toQ g x)).length ≤
      24 + tagHmacBits g + tyDomBits _ sh := by
  rcases g with g₁ | (g₂ | g₀)
  · have hq := toQ_prim_encode_len_le_poly (fig8SmDFWireBij ℓ Pt) g₁ _ x
      (layEnc_len_le_tyDomBits _ (dom_noTbl_of_primTag_poly g₁) sh x hx)
    have htag : primHmacTagExtraPoly g₁ = tagHmacBits (.inl g₁) := by
      rcases g₁ with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩
      · exact nomatch h
      all_goals (try cases o) <;> rfl
    rwa [htag] at hq
  · exact toQ_samplePt_encode_len_le_poly (fig8SmDFWireBij ℓ Pt) g₂ sh x hx
  · let x' : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote := x
    let sh' : Shp ((fig8SmIfaceDF ℓ Pt).dom g₀) := sh
    have hlay' := layEnc_len_le_tyDomBits ((fig8SmIfaceDF ℓ Pt).dom g₀)
      (tyFlat_noTbl _ (fig8SmDFDom_tyFlat g₀)) sh' x' hx
    have hb := fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 g₀ x'
    have hl : ((fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [true] g₀).bits x').length ≤
        24 + (layEnc (sEnc) (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).dom g₀)
            (tyFlat_noTbl _ (fig8SmDFDom_tyFlat g₀))) x').length := by
      rw [fig8SmDFChalSer, prefixedFlatSer_bits, ← Native.SessLayPt.sLayPt_layEnc, List.length_append]
      have htag : ([true] ++ fig8SmDFChalPrefix g₀).length ≤ 24 := by cases g₀ <;> decide
      exact Nat.add_le_add_right htag _
    change (BitCodec.encode (.inr (Fig8WireBij.fig8DFToQ ℓ Pt g₀ x') :
      (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length ≤ 24 + 0 + tyDomBits _ sh'
    rw [← hb]
    exact hl.trans (by omega)

end AutoVars

/-- Exact shape-driven `XQ + 6` bound for `dfSessQueryCodeAll_tight` at tag `g` and domain shape `sh`. -/
@[expose] def dfQueryWeightBound {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (w capPrim : ℕ) (capTag : SMTagDF → ℕ)
    (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag)
    (sh : Shp ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).dom g)) : ℕ :=
  let tb := tyDomBits ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
    (fig8SmIfaceDF ℓ Pt)).dom g) sh
  let hb := tagHmacBits g
  match g with
  | .inr (.inr g₀) => 97 * (24 + hb + tb) + dfTightChalWeight w capTag g₀
  | .inl ⟨.inr .spqrChainAddEpoch, h⟩ =>
      let K_cod := sLayPtK ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt)).cod (.inl ⟨.inr .spqrChainAddEpoch, h⟩))
      4097 * (24 + hb + tb) + (K_cod + 2) * capPrim + K_cod + w + 33000
  | g' =>
      let K_cod := sLayPtK ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt)).cod g')
      97 * (24 + hb + tb) + (K_cod + 2) * capPrim + K_cod + w + 33000

private theorem dfQueryWeightBound_prim_ne_add {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w capPrim : ℕ) (capTag : SMTagDF → ℕ)
    (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag)
    (sh : Shp ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).dom g))
    (hprim : ∀ g₀, g ≠ .inr (.inr g₀)) (hadd : ∀ h, g ≠ .inl ⟨.inr .spqrChainAddEpoch, h⟩) :
    let K_cod := sLayPtK ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)).cod g)
    dfQueryWeightBound w capPrim capTag g sh =
      97 * (24 + tagHmacBits g + tyDomBits ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
          (fig8SmIfaceDF ℓ Pt)).dom g) sh) +
        (K_cod + 2) * capPrim + K_cod + w + 33000 := by
  intro K_cod
  rcases g with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩ | (g₂ | g₀)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · cases o <;> first | exact (hadd h rfl).elim | rfl
  · rfl
  · exact (hprim g₀ rfl).elim

theorem dfSessQueryCodeAll_tight_XQ_le_of_sat {ℓ w capPrim capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw192 : w ≤ 192) (capTag : SMTagDF → ℕ)
    (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag)
    (sh : Shp ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).dom g))
    (x : ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).dom g).denote)
    (hx : Sat (aEnc ℓ Pt) _ sh x) :
    (dfSessQueryCodeAll_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 capPrim capTag capNat).XQ g x + 6 ≤
      dfQueryWeightBound w capPrim capTag g sh := by
  have hqlen := toQ_encode_len_le_tyDomBits g sh x hx
  by_cases hchal : ∃ g₀, g = .inr (.inr g₀)
  · obtain ⟨g₀, rfl⟩ := hchal
    have hc := dfChalQC_tight_XQ_le (ℓ := ℓ) (Pt := Pt) (capNat := capNat) hw0 hw192 capTag g₀ x
    have hqEq : (BitCodec.encode ((sessBaseWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
          (fig8SmIfaceDF ℓ Pt) (fig8SmDFWireBij ℓ Pt)).toQ (.inr (.inr g₀)) x)).length =
        (BitCodec.encode (.inr ((fig8SmDFWireBij ℓ Pt).toQ g₀ x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length := rfl
    rw [hqEq] at hqlen
    change (dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).XQ g₀ x + 6 ≤
      97 * (24 + tagHmacBits (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (.inr (.inr g₀)) +
        tyDomBits ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
          (fig8SmIfaceDF ℓ Pt)).dom (.inr (.inr g₀))) sh) + dfTightChalWeight w capTag g₀
    have hm := Nat.mul_le_mul_left 97 hqlen
    omega
  · have hprim : ∀ g₀, g ≠ .inr (.inr g₀) := fun g₀ hg => hchal ⟨g₀, hg⟩
    have hp := mkSessQueryCodeAll_cap_prim_XQ_le_exact (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (cap := capPrim) (fig8SmDFWireBij ℓ Pt) hw0
      (dfChalQC_tight w hw0 capTag capNat) g hprim x
    change (mkSessQueryCodeAll_cap (fig8SmDFWireBij ℓ Pt) w hw0 capPrim
        (dfChalQC_tight w hw0 capTag capNat)).XQ g x + 6 ≤
      tagQuerySlope g * (BitCodec.encode ((sessBaseWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
          (fig8SmIfaceDF ℓ Pt) (fig8SmDFWireBij ℓ Pt)).toQ g x)).length +
        (sLayPtK ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
          (fig8SmIfaceDF ℓ Pt)).cod g) + 2) * capPrim +
        sLayPtK ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
          (fig8SmIfaceDF ℓ Pt)).cod g) + w + 33000 at hp
    by_cases hadd : ∃ h, g = .inl ⟨.inr .spqrChainAddEpoch, h⟩
    · obtain ⟨h, rfl⟩ := hadd
      have hSlopeAdd : tagQuerySlope (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt)
          (.inl ⟨.inr .spqrChainAddEpoch, h⟩) = 4097 := rfl
      rw [hSlopeAdd] at hp
      change (mkSessQueryCodeAll_cap (fig8SmDFWireBij ℓ Pt) w hw0 capPrim
          (dfChalQC_tight w hw0 capTag capNat)).XQ (.inl ⟨.inr .spqrChainAddEpoch, h⟩) x + 6 ≤
        4097 * (24 + tagHmacBits (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (.inl ⟨.inr .spqrChainAddEpoch, h⟩) +
          tyDomBits ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
            (fig8SmIfaceDF ℓ Pt)).dom (.inl ⟨.inr .spqrChainAddEpoch, h⟩)) sh) +
          (sLayPtK ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
            (fig8SmIfaceDF ℓ Pt)).cod (.inl ⟨.inr .spqrChainAddEpoch, h⟩)) + 2) * capPrim +
          sLayPtK ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
            (fig8SmIfaceDF ℓ Pt)).cod (.inl ⟨.inr .spqrChainAddEpoch, h⟩)) + w + 33000
      have hm := Nat.mul_le_mul_left 4097 hqlen
      omega
    · have hadd' : ∀ h, g ≠ .inl ⟨.inr .spqrChainAddEpoch, h⟩ := fun h hg => hadd ⟨h, hg⟩
      have hslope : tagQuerySlope g = 97 := by
        rcases g with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩ | (g₂ | g₀)
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · cases o <;> first | exact (hadd' h rfl).elim | rfl
        · rfl
        · exact (hprim g₀ rfl).elim
      rw [hslope] at hp
      rw [dfQueryWeightBound_prim_ne_add w capPrim capTag g sh hprim hadd']
      change (mkSessQueryCodeAll_cap (fig8SmDFWireBij ℓ Pt) w hw0 capPrim
          (dfChalQC_tight w hw0 capTag capNat)).XQ g x + 6 ≤ _
      have hm := Nat.mul_le_mul_left 97 hqlen
      omega

end QueryBounds

/-! ## §4. `primAnsShp`, `dfAnsShp`, & `liftOpHooks` -/

section AnswerShapesAndHooks

/-- Exact intrinsic shape on fixed base sorts and `capBits`-bounded shape on variable sorts. -/
@[expose] def primBaseShp (ℓ capBits : ℕ) : AtomicSort → ℕ × ℕ
  | .pu32 | .u32 => (1, 32)
  | .u8 => (1, 8)
  | .u64 => (1, 64)
  | .bv128 => (1, 128)
  | .bv256 => (1, 256)
  | .bv512 => (2, 512)
  | .pk | .idKey => (2, 256)
  | .pt => (1, 768)
  | .plain => (ℓ / 32 + 1, 8 * ℓ)
  | .bytes _ | .pbytes _ => (capBits / 9 + 1, capBits)
  | .fin _ | .ghostSt | .binSt => (capBits + 2, capBits)

/-- Tight shape for `adm` primitive/challenger answers (`|layEnc v| ≤ capBits`, `.nat ≤ capNat`). -/
@[expose] def primAnsShp (ℓ : ℕ) {Pt : Type} (capBits capNat : ℕ) :
    (t : Ty (atomicSig ℓ Pt)) → Shp t
  | .base b => primBaseShp ℓ capBits b
  | .unit | .bool => ()
  | .nat => capNat
  | .opt t | .tbl t => primAnsShp ℓ capBits capNat t
  | .prod t u | .sum t u => (primAnsShp ℓ capBits capNat t, primAnsShp ℓ capBits capNat u)
  | .list t => (capBits, primAnsShp ℓ capBits capNat t)


section AutoVars

variable {ℓ : ℕ} {Pt : Type}

local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

theorem caps_primAnsShp {w capBits capNat : ℕ}
 (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hb : Fits w capBits) (hn : Fits w capNat) :
    ∀ t : Ty (sSig), Caps w t (primAnsShp ℓ capBits capNat t)
  | .base b => by
      have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
      cases b <;> dsimp only [Caps, primAnsShp, primBaseShp] <;>
        first
          | exact hb
          | exact lt_of_lt_of_le (by omega) h2pow
  | .unit | .bool => trivial
  | .nat => hn
  | .opt t | .tbl t => caps_primAnsShp hw64 hℓ hb hn t
  | .prod t u | .sum t u =>
      ⟨caps_primAnsShp hw64 hℓ hb hn t, caps_primAnsShp hw64 hℓ hb hn u⟩
  | .list t => ⟨hb, caps_primAnsShp hw64 hℓ hb hn t⟩

theorem sat_primAnsShp_of_layEnc {capBits capNat : ℕ} [BitCodec Pt] [Zero Pt]
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    ∀ (t : Ty (sSig)) (ha : adm ℓ Pt t = true) (v : t.denote),
      (layEnc (sEnc) (sLayPt ℓ Pt t (adm_noTbl t ha)) v).length ≤ capBits →
      NatLeavesLt (capNat + 1) t v →
      Sat (sEnc) t (primAnsShp ℓ capBits capNat t) v
  | .base b, ha, v, hlen, _ => by
      simp only [sLayPt, layEnc] at hlen
      cases b with
      | pu32 =>
          dsimp only [primAnsShp, primBaseShp, Sat]
          exact ⟨le_rfl, by change (BitCodec.encode v.toBitVec).length ≤ 32; rw [encode_bv_length]⟩
      | u8 =>
          dsimp only [primAnsShp, primBaseShp, Sat]
          exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 8; rw [encode_bv_length]⟩
      | u32 =>
          dsimp only [primAnsShp, primBaseShp, Sat]
          exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 32; rw [encode_bv_length]⟩
      | u64 =>
          dsimp only [primAnsShp, primBaseShp, Sat]
          exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 64; rw [encode_bv_length]⟩
      | bv128 =>
          dsimp only [primAnsShp, primBaseShp, Sat]
          exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 128; rw [encode_bv_length]⟩
      | bv256 =>
          dsimp only [primAnsShp, primBaseShp, Sat]
          exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 256; rw [encode_bv_length]⟩
      | bv512 =>
          dsimp only [primAnsShp, primBaseShp, Sat]
          exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 512; rw [encode_bv_length]⟩
      | pk =>
          dsimp only [primAnsShp, primBaseShp, Sat]
          exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 256; rw [pk_len]⟩
      | idKey =>
          dsimp only [primAnsShp, primBaseShp, Sat]
          exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 256; rw [encode_identityKey_len]⟩
      | pt =>
          dsimp only [primAnsShp, primBaseShp, Sat, atomicSig, AtomicSort.blocks]
          exact ⟨le_rfl, hPt v⟩
      | plain =>
          dsimp only [primAnsShp, primBaseShp, Sat]
          exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 8 * ℓ; rw [encode_plain_len]⟩
      | bytes m =>
          dsimp only [primAnsShp, primBaseShp, Sat, atomicSig, AtomicSort.blocks]
          rw [aEnc_bytes_length] at hlen ⊢
          have hm1 : 1 ≤ (m : ℕ) := m.pos
          have hdiv : (v.length + m - 1) / m ≤ capBits / 9 + 1 := by
            have hv : v.length ≤ capBits / 9 := by omega
            have hle : (v.length + m - 1) / m ≤ v.length :=
              Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm1).2
                (by rw [Nat.succ_mul]; have := Nat.mul_le_mul_left v.length hm1; omega))
            omega
          exact ⟨hdiv, hlen⟩
      | pbytes m =>
          dsimp only [primAnsShp, primBaseShp, Sat, atomicSig, AtomicSort.blocks]
          rw [aEnc_pbytes_length] at hlen ⊢
          have hm1 : 1 ≤ (m : ℕ) := m.pos
          have hdiv : (v.length + m - 1) / m ≤ capBits / 9 + 1 := by
            have hv : v.length ≤ capBits / 9 := by omega
            have hle : (v.length + m - 1) / m ≤ v.length :=
              Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm1).2
                (by rw [Nat.succ_mul]; have := Nat.mul_le_mul_left v.length hm1; omega))
            omega
          exact ⟨hdiv, hlen⟩
      | fin k =>
          have h0 := sat_ofCapAndNat_of_layEnc (ℓ := ℓ) (Pt := Pt) (capBits := capBits)
            (capNat := capNat) (.base (.fin k)) ha v (by simpa [sLayPt, layEnc] using hlen) trivial
          exact h0
      | ghostSt | binSt =>
          simp [adm, Native.SessLay.aFrame] at ha
  | .unit, _, _, _, _ | .bool, _, _, _, _ => trivial
  | .nat, _, _, _, hnl => Nat.lt_succ_iff.mp hnl
  | .opt _, _, none, _, _ => trivial
  | .opt t, ha, some a, hlen, hnl => by
      simp only [sLayPt, layEnc, List.length_cons] at hlen
      exact sat_primAnsShp_of_layEnc hPt t ha a (Nat.le_of_succ_le hlen) hnl
  | .prod t u, ha, (a, b), hlen, hnl => by
      obtain ⟨hat, hau⟩ := Bool.and_eq_true_iff.1 ha
      simp only [sLayPt, layEnc, List.length_append] at hlen
      exact ⟨sat_primAnsShp_of_layEnc hPt t hat a (by omega) hnl.1,
             sat_primAnsShp_of_layEnc hPt u hau b (by omega) hnl.2⟩
  | .sum t _, ha, .inl a, hlen, hnl => by
      simp only [sLayPt, layEnc, List.length_cons] at hlen
      exact sat_primAnsShp_of_layEnc hPt t (Bool.and_eq_true_iff.1 ha).1 a (Nat.le_of_succ_le hlen) hnl
  | .sum _ u, ha, .inr b, hlen, hnl => by
      simp only [sLayPt, layEnc, List.length_cons] at hlen
      exact sat_primAnsShp_of_layEnc hPt u (Bool.and_eq_true_iff.1 ha).2 b (Nat.le_of_succ_le hlen) hnl
  | .list t, ha, l, hlen, hnl => by
      simp only [sLayPt, layEnc] at hlen
      refine ⟨(Nat.le_of_lt (length_lt_layEncList (sLayPt ℓ Pt t (adm_noTbl t ha)) l)).trans hlen,
        fun x hx => sat_primAnsShp_of_layEnc hPt t ha x
          ((mem_layEnc_le_layEncList (sLayPt ℓ Pt t (adm_noTbl t ha)) l x hx).trans hlen)
          (hnl x hx)⟩
  | .tbl _, ha, _, _, _ => (adm_noTbl _ ha).elim

end AutoVars

/-- Shape for `.cr` (`Option fig8StT`) answers under `dfChalAnsA_at`. -/
@[expose] def fig8CrAnsShp (capCr capNat : ℕ) {ℓ : ℕ} {Pt : Type} :
    Shp (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) :=
  ((), ((1, 256), (((1, 256), capNat), (((1, 256), (capNat, (capCr, (capNat, (1, 256))))),
    (((1, 768), (1, 256)), ((1, 768), capNat))))))

/-- Per-tag answer shape table on `sessBaseIface … (fig8SmIfaceDF ℓ Pt)`. -/
@[expose] def dfAnsShp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (capPrim : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ) :
    (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag) →
      Shp ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).cod g)
  | .inl g₁ =>
      primAnsShp ℓ capPrim 0
        ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).cod (.inl g₁))
  | .inr (.inl g₂) =>
      primAnsShp ℓ capPrim 0
        ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).cod (.inr (.inl g₂)))
  | .inr (.inr .cr) => fig8CrAnsShp (capTag .cr) capNat
  | .inr (.inr g₀) =>
      primAnsShp ℓ (capTag g₀) capNat ((fig8SmIfaceDF ℓ Pt).cod g₀)


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt}

local notation "dfBaseI" => sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sEnc" => aEnc ℓ Pt

omit [BitCodec Pt] in
theorem caps_dfAnsShp {capPrim capNat : ℕ}
 (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hcapPrim : Fits w capPrim)
 (capTag : SMTagDF → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
 (g : (dfBaseI).Tag) :
    Caps w _ (dfAnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) capPrim capTag capNat g) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  rcases g with g₁ | (g₂ | g₀)
  · exact caps_primAnsShp hw64 hℓ hcapPrim (Nat.two_pow_pos w) _
  · exact caps_primAnsShp hw64 hℓ hcapPrim (Nat.two_pow_pos w) _
  · cases g₀ with
    | cr =>
        have h256 : Fits w 256 := lt_of_lt_of_le (by decide) h2pow
        have h768 : Fits w 768 := lt_of_lt_of_le (by decide) h2pow
        exact ⟨trivial, ⟨h256, ⟨⟨h256, hcapNat⟩, ⟨⟨h256, ⟨hcapNat, ⟨hcapTag .cr, ⟨hcapNat, h256⟩⟩⟩⟩,
           ⟨⟨h768, h256⟩, ⟨h768, hcapNat⟩⟩⟩⟩⟩⟩
    | tr | ch | dl | ij | df =>
        exact caps_primAnsShp hw64 hℓ (hcapTag _) hcapNat _

theorem prim_cod_adm_and_noNat_poly
 {ιW : Type} {W : OracleSpec ιW} [MainSecurity.OracleRangeCodec W]
 {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
 (hI : Computational.Proofs.ReductionDsl.OpQuery.WireBij W I)
 (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true })
 (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inl g₁)).denote)
 (y : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod (.inl g₁)).denote) :
    ∃ ha : adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod (.inl g₁)) = true,
      (layEnc (sEnc) (sLayPt ℓ Pt _ (adm_noTbl _ ha)) y).length =
        (Fig8ExtCode.primAddAnsBits ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inl g₁) x)
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd (.inl g₁) x y)).length ∧
      NatLeavesLt 1 _ y := by
  rcases g₁ with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (o | o))) | o, h⟩
  · exact nomatch h
  · refine ⟨rfl, ?_, SessLiftSOK.natLeavesLt_of_layNoNatTag 1 (sLay ℓ Pt PK trivial) rfl y⟩
    rw [Native.SessLayPt.sLayPt_layEnc_eq_sLay, Native.SessLay.sLay_layEnc]; rfl
  · refine ⟨symCod_adm o, ?_, SessLiftSOK.natLeavesLt_of_layNoNatTag 1 (sLay ℓ Pt _ (adm_noTbl _ (symCod_adm o)))
        (by cases o <;> rfl) y⟩
    let y' : (ReductionDsl.AtomicSymOp.cod ℓ Pt o).denote := y
    change (layEnc (sEnc)
      (sLayPt ℓ Pt (ReductionDsl.AtomicSymOp.cod ℓ Pt o) (adm_noTbl _ (symCod_adm o))) y').length = _
    rw [Native.SessLayPt.sLayPt_layEnc_eq_sLay, Native.SessAnsBridge.symCod_layEnc]; rfl
  · refine ⟨grpCod_adm o, ?_, SessLiftSOK.natLeavesLt_of_layNoNatTag 1 (sLay ℓ Pt _ (adm_noTbl _ (grpCod_adm o)))
        (by cases o <;> rfl) y⟩
    let y' : (ReductionDsl.AtomicGroupOp.cod ℓ Pt o).denote := y
    change (layEnc (sEnc)
      (sLayPt ℓ Pt (ReductionDsl.AtomicGroupOp.cod ℓ Pt o) (adm_noTbl _ (grpCod_adm o))) y').length = _
    rw [Native.SessLayPt.sLayPt_layEnc_eq_sLay, Native.SessAnsBridge.grpCod_layEnc]; rfl
  · refine ⟨rfl, ?_, SessLiftSOK.natLeavesLt_of_layNoNatTag 1 (sLay ℓ Pt (.opt PtT) trivial) rfl y⟩
    rw [Native.SessLayPt.sLayPt_layEnc_eq_sLay, Native.SessLay.sLay_layEnc]; rfl
  · refine ⟨rfl, ?_, trivial⟩
    rw [Native.SessLayPt.sLayPt_layEnc_eq_sLay, Native.SessLay.sLay_layEnc]; rfl
  · refine ⟨rfl, ?_, trivial⟩
    rw [Native.SessLayPt.sLayPt_layEnc_eq_sLay, Native.SessLay.sLay_layEnc]; rfl
  · refine ⟨spqrCod_adm o, ?_, SessLiftSOK.natLeavesLt_of_layNoNatTag 1 (sLay ℓ Pt _ (adm_noTbl _ (spqrCod_adm o)))
        (by cases o <;> rfl) y⟩
    let y' : (ReductionDsl.AtomicSpqrKemOp.cod ℓ Pt o).denote := y
    change (layEnc (sEnc)
      (sLayPt ℓ Pt (ReductionDsl.AtomicSpqrKemOp.cod ℓ Pt o) (adm_noTbl _ (spqrCod_adm o))) y').length = _
    rw [Native.SessLayPt.sLayPt_layEnc_eq_sLay, Native.SessAnsBridge.spqrCod_layEnc]; rfl

private theorem len_le_flatMap_cons_true {α : Type} [BitCodec α] :
    ∀ xs : List α, xs.length ≤ (xs.flatMap fun p => true :: BitCodec.encode p).length
  | [] => Nat.zero_le _
  | _ :: l => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have ih := len_le_flatMap_cons_true l
      omega

private theorem mem_len_le_flatMap {α : Type} (f : α → List Bool) (a : α) :
    ∀ xs : List α, a ∈ xs → (f a).length ≤ (xs.flatMap f).length
  | [], h => absurd h List.not_mem_nil
  | b :: l, h => by
      simp only [List.flatMap_cons, List.length_append]
      rcases List.mem_cons.mp h with rfl | hm
      · exact Nat.le_add_right _ _
      · exact (mem_len_le_flatMap f a l hm).trans (Nat.le_add_left _ _)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem cr_vr_list_len_le_encode
 (st : CryptoGames.SM.Construction.PartyState (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
 Pt (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
 (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)))
 {k : ℕ} (hk : k ≤ st.tcur)
 {rs : CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)}
 (hrs : st.vR k = some rs) :
    rs.skippedKeys.length ≤ (BitCodec.encode st).length := by
  have hmem : some rs ∈ (List.range (st.tcur + 1)).map st.vR := by
    rw [List.mem_map]
    exact ⟨k, List.mem_range.mpr (by omega), hrs⟩
  have h1 : rs.skippedKeys.length ≤ (BitCodec.encode rs).length := by
    change rs.skippedKeys.length ≤
      (BitCodec.encode rs.chainKey ++ (BitCodec.encode rs.lastIndex ++ BitCodec.encode rs.skippedKeys)).length
    simp only [List.length_append]
    have hsk : rs.skippedKeys.length ≤ (BitCodec.encode rs.skippedKeys).length := by
      rw [encodeList_eq_flatMap, List.length_append]
      exact (len_le_flatMap_cons_true rs.skippedKeys).trans (Nat.le_add_right _ _)
    omega
  have h2 : (BitCodec.encode (some rs)).length ≤
      (BitCodec.encode ((List.range (st.tcur + 1)).map st.vR)).length := by
    rw [encodeList_eq_flatMap, List.length_append]
    have hm := mem_len_le_flatMap (fun o => true :: BitCodec.encode o) (some rs) _ hmem
    simp only [List.length_cons] at hm ⊢
    omega
  cases st with
  | mk id0 rk0 vS0 vR0 γ0 cur0 tc0 =>
    change rs.skippedKeys.length ≤
      (BitCodec.encode id0 ++ (BitCodec.encode rk0 ++ (BitCodec.encode vS0 ++
        (BitCodec.encode ((List.range (tc0 + 1)).map vR0) ++
          (BitCodec.encode γ0 ++ (BitCodec.encode cur0 ++ BitCodec.encode tc0)))))).length
    dsimp only at h2
    have hrs1 : (BitCodec.encode rs).length < (BitCodec.encode (some rs)).length := by
      change (BitCodec.encode rs).length < (true :: BitCodec.encode rs).length
      simp
    simp only [List.length_append]
    omega

/-- Every `dfChalAnsA_at` answer satisfies `Sat (aEnc ℓ Pt) _ (dfAnsShp capPrim capTag capNat g) y`. -/
theorem sat_dfAnsShp_of_ansA {capPrim capNat : ℕ} [Inhabited Pt]
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
 (capTag : SMTagDF → ℕ)
 (g : (dfBaseI).Tag)
 (x : ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).dom g).denote)
 (y : ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).cod g).denote)
 (hy : dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
 (lam := lam) w capPrim capTag capNat g x y) :
    SatE _
      (dfAnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) capPrim capTag capNat g) y := by
  rcases g with g₁ | (g₂ | g₀)
  · obtain ⟨ha, hlenEq, hnl⟩ := prim_cod_adm_and_noNat_poly (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) g₁ x y
    exact sat_primAnsShp_of_layEnc hPt _ ha y (hlenEq.trans_le hy) hnl
  · rcases g₂ with ⟨s, h⟩
    rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact ⟨le_rfl, hPt y⟩
  · by_cases hcr : g₀ = .cr
    · subst hcr
      obtain ⟨hlen, _, hnl, htrunc⟩ := hy
      cases y with
      | none => exact trivial
      | some st =>
          rcases st with ⟨idB, rk, vs?, vrTbl, γv, cur?, tc⟩
          dsimp only [NatLeavesLt] at hnl
          obtain ⟨-, -, hvsNl, hvrNl, -, -, htcNl⟩ := hnl
          have hstLen : (BitCodec.encode (fig8StOfV (ℓ := ℓ) (Pt := Pt)
              (idB, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))).length ≤ capTag .cr := by
            change (true :: BitCodec.encode (fig8StOfV
              (idB, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))).length ≤ capTag .cr at hlen
            simp only [List.length_cons] at hlen
            omega
          refine ⟨trivial, ⟨⟨le_rfl, by change (BitCodec.encode rk).length ≤ 256; rw [encode_bv_length]⟩,
            ⟨?_, ⟨?_, ⟨?_, ⟨?_, Nat.lt_succ_iff.mp htcNl⟩⟩⟩⟩⟩⟩
          · cases vs? with
            | none => exact trivial
            | some vs =>
                dsimp only [NatLeavesLt] at hvsNl
                exact ⟨⟨le_rfl, by change (BitCodec.encode vs.1).length ≤ 256; rw [encode_bv_length]⟩,
                  Nat.lt_succ_iff.mp hvsNl.2⟩
          · intro k
            change SatE (.opt fsRecvStT) ((1, 256), (capNat, (capTag .cr, (capNat, (1, 256))))) (vrTbl k)
            by_cases hktc : k ≤ tc
            · cases hvk : vrTbl k with
              | none => exact trivial
              | some rs =>
                  have hvrk := hvrNl k
                  rw [hvk] at hvrk
                  have hskLen : rs.2.2.length ≤ capTag .cr := by
                    have h1 := cr_vr_list_len_le_encode
                      (fig8StOfV (ℓ := ℓ) (Pt := Pt) (idB, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))
                      hktc (rs := ReductionDsl.fsRecvStOfV rs)
                      (by simp [fig8StOfV, hvk])
                    have hmap : (ReductionDsl.fsRecvStOfV rs).skippedKeys.length = rs.2.2.length := by
                      rcases rs with ⟨ck, li, sk⟩; simp [ReductionDsl.fsRecvStOfV]
                    omega
                  exact ⟨⟨le_rfl, by change (BitCodec.encode rs.1).length ≤ 256; rw [encode_bv_length]⟩,
                    ⟨Nat.lt_succ_iff.mp hvrk.2.1, ⟨hskLen, fun p hp =>
                      ⟨Nat.lt_succ_iff.mp (hvrk.2.2 p hp).1,
                       ⟨le_rfl, by change (BitCodec.encode p.2).length ≤ 256; rw [encode_bv_length]⟩⟩⟩⟩⟩
            · have hnone : (fig8StOfV (ℓ := ℓ) (Pt := Pt)
                  (idB, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))).vR k = none :=
                htrunc _ rfl k (by dsimp only [fig8StOfV]; omega)
              dsimp only [fig8StOfV] at hnone
              cases hvk : vrTbl k with
              | none => exact trivial
              | some rs => rw [hvk] at hnone; cases hnone
          · cases γv with
            | inl p => exact ⟨le_rfl, hPt p⟩
            | inr kv =>
                exact ⟨le_rfl, by change (BitCodec.encode kv).length ≤ 256; rw [encode_bv_length]⟩
          · cases cur? with
            | none => exact trivial
            | some p => exact ⟨le_rfl, hPt p⟩
    · have ha := Fig8ChallCodecs.fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) g₀ hcr
      let x' : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote := x
      let y' : ((fig8SmIfaceDF ℓ Pt).cod g₀).denote := y
      have hlay : (layEnc (sEnc)
          (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod g₀) (adm_noTbl _ ha)) y').length ≤ capTag g₀ := by
        rw [Native.SessLayPt.sLayPt_layEnc_eq_sLay]
        have hlpub : ∀ p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote,
            layEnc (sEnc) (sLay ℓ Pt (.prod lpubT PlainT) (adm_noTbl _ rfl)) p =
              BitCodec.encode (ReductionDsl.lpubOfV p.1, p.2) := by
          rintro ⟨pv, m⟩
          rw [sLay, Native.DesComb.layEnc_prod, Native.SessAnsBridge.sLay_lpub_layEnc _ pv,
            Native.SessLay.sLay_layEnc PlainT _ m]
          rfl
        cases g₀ with
        | cr => exact absurd rfl hcr
        | tr | ch =>
            have hlen : (Fig8ExtCode.primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8DFG Pt ℓ)
                (.inr (Fig8WireBij.fig8DFToQ ℓ Pt _ x'))
                (Fig8WireBij.fig8DFAnsFwd ℓ Pt _ x' y')).length ≤ capTag _ := hy.1
            have heq := Native.SessAnsBridge.sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt)
              (msgT := fig8CtT) (adm_noTbl fig8CtT rfl) ReductionDsl.fig8CtOfV
              (Native.SessAnsBridge.sLay_fig8Ct_layEnc (adm_noTbl fig8CtT rfl)) y'
            rwa [heq]
        | dl | ij | df =>
            have hlen : (Fig8ExtCode.primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8DFG Pt ℓ)
                (.inr (Fig8WireBij.fig8DFToQ ℓ Pt _ x'))
                (Fig8WireBij.fig8DFAnsFwd ℓ Pt _ x' y')).length ≤ capTag _ := hy.1
            have heq := Native.SessAnsBridge.sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt)
              (msgT := smRrT (.prod lpubT PlainT))
              (adm_noTbl (smRrT (.prod lpubT PlainT)) rfl)
              (ReductionDsl.smRrDec (msgT := .prod lpubT PlainT) fun p => (ReductionDsl.lpubOfV p.1, p.2))
              (Native.SessAnsBridge.sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt)
                (msgT := .prod lpubT PlainT) (adm_noTbl (smRrT (.prod lpubT PlainT)) rfl)
                (fun p => (ReductionDsl.lpubOfV p.1, p.2)) hlpub) y'
            rwa [heq]
      have hnl : NatLeavesLt (capNat + 1) ((fig8SmIfaceDF ℓ Pt).cod g₀) y' := by
        cases g₀ with
        | cr => exact absurd rfl hcr
        | tr | ch | dl | ij | df => exact hy.2.2
      have hsat := sat_primAnsShp_of_layEnc hPt ((fig8SmIfaceDF ℓ Pt).cod g₀) ha y' hlay hnl
      cases g₀ with
      | cr => exact absurd rfl hcr
      | tr | ch | dl | ij | df => exact hsat

end AutoVars

/-- `OpHooks` for `O` assigning constant `primAnsShp ℓ capPrim 0 (O.cod o)` and `opIo = 0`
(for tabled op summands whose calls lift to `gsupp` queries rather than `.op` instructions). -/
@[expose] def tabledPrimOpHooks {ℓ : ℕ} {Pt : Type} (O : Ops (atomicSig ℓ Pt)) (capPrim : ℕ) :
    OpHooks O where
  opShp o _ := primAnsShp ℓ capPrim 0 (O.cod o)
  opIo _ _ := 0

/-- Full `OpHooks` on `atomicSessionOps`: gates pure ops at `(w, L, G, Nb, K)` via `outerPureHooks`
and maps all 6 tabled summands to `primAnsShp ℓ capPrim 0` (`opIo = 0`). -/
@[expose] def liftOpHooks (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K_ml : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (w L G Nb K capPrim : ℕ) :
    OpHooks (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) :=
  sumOpHooks
    (sumOpHooks (sumOpHooks (sumOpHooks (pureGateHooks w L G Nb K (outerPureHooks ℓ Pt))
          (tabledPrimOpHooks _ capPrim))
        (tabledPrimOpHooks _ capPrim))
      (tabledPrimOpHooks _ capPrim))
    (tabledPrimOpHooks _ capPrim)

end AnswerShapesAndHooks

/-! ## §5. Wide `ghostJoinEval_wf_and_fits_wide`, `DFHaltedReach`, & `smRTFitsTS` Closures -/

section ReachAndPhaseOut

/-- Wide shape of `ghostPartsT` allowing `pqRatchetState` up to `27,000,000` encoded bits
(covering both `.spqrV1InitOp` in `gsupp` at `outerPrimCap ℓ < 27,000,000` and `.spqrStateJoin`). -/
@[expose] def ghostCorrPartsWideShp {ℓ : ℕ} {Pt : Type} : Shp (ghostPartsT (ℓ := ℓ) (Pt := Pt)) :=
  let scShp : Shp (drSenderChainT (ℓ := ℓ) (Pt := Pt)) := (((2, 256), (1, 256)), ((1, 256), (1, 32)))
  let rcShp : Shp (drRecvChainT (ℓ := ℓ) (Pt := Pt)) :=
    ((2, 256), (((1, 256), (1, 32)), (2000, ((1, 256), (1, 32)))))
  ((), ((1, 32), ((2, 256), ((2, 256), ((1, 256), ((1, 32),
    ((), (2 ^ 61, ((5, 2 ^ 61), (scShp, ((5, rcShp), (3000001, 27000000))))))))))))


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Sig}

local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sEnc" => aEnc ℓ Pt

private theorem sum_map_le_mul_local {α : Type} (c : ℕ) (f : α → ℕ) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ c) → (xs.map f).sum ≤ c * xs.length
  | [], _ => by simp
  | a :: l, h => by
      have ha := h a List.mem_cons_self
      have hl := sum_map_le_mul_local c f l (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

private theorem length_flatMap_le_mul_local {α β : Type} (c : ℕ) (f : α → List β) :
    ∀ xs : List α, (∀ x ∈ xs, (f x).length ≤ c) → (xs.flatMap f).length ≤ c * xs.length
  | [], _ => by simp
  | a :: l, h => by
      have ha := h a List.mem_cons_self
      have hl := length_flatMap_le_mul_local c f l (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

private theorem opt_io_le_local {t : Ty S} {c : ℕ} (o : Option t.denote)
 (h : ∀ a, o = some a → t.io a ≤ c) : (Ty.opt t).io o ≤ 1 + c := by
  cases o with
  | none => exact Nat.le_add_right 1 c
  | some a => exact Nat.add_le_add_left (h a rfl) 1

private theorem prod_io_le_local {a b : Ty S} {x : (a.prod b).denote} {ca cb : ℕ}
 (ha : a.io x.1 ≤ ca) (hb : b.io x.2 ≤ cb) : (a.prod b).io x ≤ 1 + ca + cb :=
  Nat.add_le_add (Nat.add_le_add_left ha 1) hb

private theorem list_io_le_local {a : Ty S} (c m : ℕ) (xs : List a.denote)
 (hm : xs.length ≤ m) (h : ∀ x ∈ xs, a.io x ≤ c) : a.list.io xs ≤ 1 + c * m :=
  Nat.add_le_add_left ((sum_map_le_mul_local c a.io xs h).trans (Nat.mul_le_mul_left c hm)) 1

/-- Direct `GhostSnapWF`, `ValFitsW`, and `Fits w (opFitsK * w * (ioW + 1))` bound for
`ghostJoinEval p` under `ghostCorrPartsWideShp` (`3,225,162 + 27,000,000 = 30,225,162 ≤ 2 ^ 25`). -/
theorem ghostJoinEval_wf_and_fits_wide {w : ℕ}
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 {p : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote}
 (hp : SatE (ghostPartsT (ℓ := ℓ) (Pt := Pt)) ghostCorrPartsWideShp p) :
    GhostSnapWF (ghostJoinEval p) ∧ ValFitsW w (sEnc) (GhostStT (ℓ := ℓ) (Pt := Pt)) (ghostJoinEval p) ∧
      (atomicPureOps ℓ Pt).ioW .ghostStateJoin p ≤ 2 ^ 22 ∧
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .ghostStateJoin p + 1)) := by
  rcases p with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt⟩
  dsimp only [ghostPartsT, drSenderChainT, drRecvChainT, PK, IdKey, BV256, U32, B,
    ghostCorrPartsWideShp, Sat, atomicSig] at hp
  obtain ⟨-, -, -, -, -, -, -, hep, ⟨hcEpsLen, hcEps⟩, -, ⟨hrcsLen, hrcsEl⟩, hpqBlk, hpqEnc⟩ := hp
  have hSnap : SnapWFProd (ghostJoinEval
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt)))))))))))) := by
    refine ⟨by dsimp only [ghostJoinEval]; rw [List.length_map]; exact List.length_take_le 5 rcs, ?_⟩
    intro rc hrc
    dsimp only [ghostJoinEval] at hrc
    rw [List.mem_map] at hrc
    obtain ⟨⟨srk, ck?, mks⟩, htake, rfl⟩ := hrc
    have hmem : (srk, (ck?, mks)) ∈ rcs := List.mem_of_mem_take htake
    have hmkLen := (hrcsEl _ hmem).2.2.1
    refine ⟨by rw [List.length_map]; exact hmkLen, ?_⟩
    intro mk hmk
    rw [List.mem_map] at hmk
    obtain ⟨⟨sd, ctr⟩, _, rfl⟩ := hmk
    simp [CryptoGames.HMAC.keyToBytes32]
  set g := ghostJoinEval (ℓ := ℓ) (Pt := Pt)
    (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt)))))))))))
  have hencLen : (BitCodec.encode g).length ≤ 2 ^ 25 := by
    have heq := congrArg List.length (encode_ghostState_eq g)
    have hpB : ([partyToBool g.party]).length = 1 := rfl
    have hver : (BitCodec.encode g.session.sessionVersion).length = 32 := encode_bv_length _
    have hloc : (BitCodec.encode g.session.localIdentity).length = 256 := encode_identityKey_len _
    have hrem : (BitCodec.encode g.session.remoteIdentity).length ≤ 257 := by
      cases g.session.remoteIdentity with
      | none => decide
      | some ik => change (true :: BitCodec.encode ik).length ≤ 257; simp [encode_identityKey_len]
    have hrk : (BitCodec.encode g.session.rootKey).length = 256 := encode_bv_length _
    have hpc : (BitCodec.encode g.session.previousCounter).length = 32 := encode_bv_length _
    have hsc : (BitCodec.encode g.session.senderChain).length ≤ 801 := by
      cases g.session.senderChain with
      | none => decide
      | some sc =>
          rcases sc with ⟨⟨pub, priv⟩, ⟨ck, idx⟩⟩
          change (true :: ((BitCodec.encode pub ++ BitCodec.encode priv) ++
            (BitCodec.encode ck ++ BitCodec.encode idx))).length ≤ 801
          have hpriv : (BitCodec.encode priv).length = 256 := by
            rw [← encode_privateKey_eq_bytesToKey32, encode_bv_length]
          simp only [List.length_cons, List.length_append, pk_len, hpriv, encode_bv_length]
          omega
    have hdrop : ((g.session.receiverChains.drop 5).flatMap fun rc =>
        true :: BitCodec.encode rc).length = 0 := by
      rw [List.drop_eq_nil_of_le hSnap.1]; rfl
    have hrcsFlat : (((g.session.receiverChains.take 5).flatMap fun rc =>
        true :: BitCodec.encode rc)).length ≤ 5 * 644548 := by
      have ht5 : (g.session.receiverChains.take 5).length ≤ 5 := List.length_take_le 5 _
      have hfl := length_flatMap_le_mul_local 644548 (fun rc => true :: BitCodec.encode rc)
        (g.session.receiverChains.take 5) (fun rc hrc => by
          obtain ⟨hmkL, hmkS⟩ := hSnap.2 rc (List.mem_of_mem_take hrc)
          rcases rc with ⟨srk, ck?, mks⟩
          dsimp only at hmkL hmkS
          have hck : (BitCodec.encode ck?).length ≤ 290 := by
            cases ck? with
            | none => decide
            | some ck =>
                rcases ck with ⟨k, i⟩
                change (true :: (BitCodec.encode k ++ BitCodec.encode i)).length ≤ 290
                simp only [List.length_cons, List.length_append, encode_bv_length]
                omega
          have hmks : (BitCodec.encode mks).length ≤ 2000 * 322 + 1 := by
            rw [encodeList_eq_flatMap]
            simp only [List.length_append, List.length_singleton]
            have hfl2 := length_flatMap_le_mul_local 322 (fun mk => true :: BitCodec.encode mk) mks
              (fun mk hmk => by
                have hs := hmkS mk hmk
                rcases mk with ⟨sd, ctr⟩
                dsimp only at hs
                change (true :: (BitCodec.encode sd ++ BitCodec.encode ctr)).length ≤ 322
                have hsd : (BitCodec.encode sd).length = 9 * sd.length + 1 := aEnc_bytes_length ℓ Pt 32 sd
                simp only [List.length_cons, List.length_append, hsd, hs, encode_bv_length]
                omega)
            omega
          change (true :: (BitCodec.encode srk ++ (BitCodec.encode ck? ++ BitCodec.encode mks))).length ≤ 644548
          simp only [List.length_cons, List.length_append, pk_len]
          omega)
      omega
    have hpqB : (BitCodec.encode g.session.pqRatchetState).length ≤ 27000000 := hpqEnc
    have hepB : (BitCodec.encode g.epoch).length ≤ 2 * 64 + 2 := by
      have h1 := encode_nat_length_le g.epoch
      have h2 : bits g.epoch ≤ bits (2 ^ 61) := bits_mono hep
      have h3 : bits (2 ^ 61) ≤ 62 := by decide
      omega
    have hcEpsB : ((g.chainEpochs.flatMap fun e => true :: BitCodec.encode e)).length ≤ 5 * 131 := by
      have hfl := length_flatMap_le_mul_local 131 (fun e : ℕ => true :: BitCodec.encode e)
        g.chainEpochs (fun e he => by
          have h1 := encode_nat_length_le e
          have h2 : bits e ≤ bits (2 ^ 61) := bits_mono (hcEps e he)
          have h3 : bits (2 ^ 61) ≤ 62 := by decide
          simp only [List.length_cons]; omega)
      have hceL : g.chainEpochs.length = cEps.length := rfl
      omega
    simp only [List.length_append, List.length_cons, List.length_nil] at heq
    omega
  have hgWF : GhostSnapWF g := ⟨hSnap, hep, hcEps, hcEpsLen, hencLen⟩
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hvFit : ValFitsW w (sEnc) (GhostStT (ℓ := ℓ) (Pt := Pt)) g := by
    change Fits w (BitCodec.encode g).length
    exact lt_of_le_of_lt hencLen (lt_of_lt_of_le (by decide : 2 ^ 25 < 2 ^ 64) h2pow)
  have hpqLen : pqSt.length ≤ 3000000 := by
    have h9 := aEnc_bytes_length ℓ Pt 32 pqSt
    omega
  have hb61 : bits (2 ^ 61) ≤ 62 := by decide
  have hepIo : bits ep / 256 + 1 ≤ 2 := by have := bits_mono hep; omega
  have hcEpsSum : ((cEps : List ℕ).map fun e => bits e / 256 + 1).sum ≤ 10 := by
    have hm := sum_map_le_mul_local 2 (fun e : ℕ => bits e / 256 + 1) cEps
      (fun e he => by have := bits_mono (hcEps e he); omega)
    omega
  have hgio : ReductionDsl.ghostStIo g ≤ 2 ^ 20 := by
    have hrcSum : (g.session.receiverChains.map fun rc =>
        8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum ≤ 30040 := by
      obtain ⟨hrcLen, hrcEl⟩ := hSnap
      have hm := sum_map_le_mul_local 6008
        (fun rc : CryptoGames.LibsignalSession.ReceiverChain =>
          8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum)
        g.session.receiverChains (fun rc hrc => by
          obtain ⟨hmkL, hmkS⟩ := hrcEl rc hrc
          have hmkSum := sum_map_le_mul_local 3
            (fun mk : CryptoGames.LibsignalSession.MessageKeyGenerator =>
              (mk.seed.length + 31) / 32 + 2)
            rc.messageKeys (fun mk hmk => by rw [hmkS mk hmk])
          omega)
      omega
    change 16 + ((pqSt.length + 31) / 32 + 1) +
      (g.session.receiverChains.map fun rc =>
        8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum +
      ((cEps : List ℕ).map fun e => bits e / 256 + 1).sum + (bits ep / 256 + 1) ≤ 2 ^ 20
    omega
  have hpio : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt))))))))))) ≤
      2 ^ 20 := by
    have hrem := opt_io_le_local (t := IdKey (ℓ := ℓ) (Pt := Pt)) (c := 2) remId? fun _ _ => le_rfl
    have hsc := opt_io_le_local (t := drSenderChainT (ℓ := ℓ) (Pt := Pt)) (c := 8) sc? fun _ _ => le_rfl
    have hcEpsIo : ((Ty.nat (S := atomicSig ℓ Pt)).list).io cEps ≤ 1 + 2 * 5 :=
      list_io_le_local 2 5 cEps hcEpsLen fun e he => by
        show bits e / 256 + 1 ≤ 2; have := bits_mono (hcEps e he); omega
    have hrcsIo : ((drRecvChainT (ℓ := ℓ) (Pt := Pt)).list).io rcs ≤ 1 + 6010 * 5 :=
      list_io_le_local 6010 5 rcs hrcsLen fun x hx =>
        (prod_io_le_local (ca := 2) le_rfl (prod_io_le_local (opt_io_le_local (c := 3) x.2.1 fun _ _ => le_rfl)
            (list_io_le_local 3 2000 x.2.2 (hrcsEl x hx).2.2.1 fun _ _ => le_rfl))).trans
          (by decide)
    have hpqIo : (B (ℓ := ℓ) (Pt := Pt) 32).io pqSt ≤ 93752 := by show (pqSt.length + 31) / 32 + 1 ≤ 93752; omega
    exact (prod_io_le_local (ca := 1) le_rfl (prod_io_le_local (ca := 1) le_rfl
      (prod_io_le_local (ca := 2) le_rfl (prod_io_le_local hrem (prod_io_le_local (ca := 1) le_rfl
        (prod_io_le_local (ca := 1) le_rfl (prod_io_le_local (ca := 1) le_rfl
          (prod_io_le_local hepIo (prod_io_le_local hcEpsIo
            (prod_io_le_local hsc (prod_io_le_local hrcsIo hpqIo))))))))))).trans (by decide)
  have hioW : (atomicPureOps ℓ Pt).ioW .ghostStateJoin
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt))))))))))) ≤
      2 ^ 22 := by
    change (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io _ + ReductionDsl.ghostStIo g ≤ 2 ^ 22
    omega
  have hlt64 : opFitsK * w * ((atomicPureOps ℓ Pt).ioW .ghostStateJoin
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt))))))))))) +
      1) < 2 ^ 64 := by
    dsimp only [opFitsK]
    have hm1 : w ≤ 192 := hw192
    have hm2 : (atomicPureOps ℓ Pt).ioW .ghostStateJoin
        (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt))))))))))) +
        1 ≤ 2 ^ 22 + 1 := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hm1) hm2
    omega
  exact ⟨hgWF, hvFit, hioW, lt_of_lt_of_le hlt64 h2pow⟩

private theorem foldr_max_le_local {α : Type} (c z : ℕ) (f : α → ℕ) (hz : z ≤ c) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ c) → xs.foldr (fun x acc => max acc (f x)) z ≤ c
  | [], _ => hz
  | a :: l, h =>
      Nat.max_le.mpr
        ⟨foldr_max_le_local c z f hz l (fun x hx => h x (List.mem_cons_of_mem a hx)), h a List.mem_cons_self⟩

theorem sat_ghostSt_of_wf {g : GhostState Bytes}
 (hg : GhostSnapWF g) :
    SatE (GhostStT (ℓ := ℓ) (Pt := Pt)) (2 ^ 25, 2 ^ 25) g := by
  have henc : (sEnc .ghostSt g).length ≤ 2 ^ 25 := hg.2.2.2.2
  have hblk : ReductionDsl.ghostStBlocks g ≤ 2 ^ 25 := by
    have heq := congrArg List.length (encode_ghostState_eq g)
    have htot := hg.2.2.2.2
    simp only [List.length_append, List.length_cons, List.length_nil] at heq
    have hpqB : (BitCodec.encode g.session.pqRatchetState).length = 9 * g.session.pqRatchetState.length + 1 :=
      aEnc_bytes_length ℓ Pt 32 g.session.pqRatchetState
    have hpqBlk : (g.session.pqRatchetState.length + 31) / 32 ≤ 2 ^ 25 := by omega
    have hrcBlk : g.session.receiverChains.foldr (fun rc acc => max acc (rc.messageKeys.foldr
          (fun mk m => max m ((mk.seed.length + 31) / 32)) rc.messageKeys.length))
        g.session.receiverChains.length ≤ 2 ^ 25 :=
      foldr_max_le_local (2 ^ 25) _ _ (hg.1.1.trans (by decide)) g.session.receiverChains
        (fun rc hrc =>
          foldr_max_le_local (2 ^ 25) _ _ ((hg.1.2 rc hrc).1.trans (by decide)) rc.messageKeys
            (fun mk hmk => by rw [(hg.1.2 rc hrc).2 mk hmk]; decide))
    have hb61 : bits (2 ^ 61) ≤ 62 := by decide
    have hceBlk : g.chainEpochs.foldr (fun e acc => max acc (bits e)) g.chainEpochs.length ≤ 2 ^ 25 :=
      foldr_max_le_local (2 ^ 25) _ _ (hg.2.2.2.1.trans (by decide)) g.chainEpochs
        (fun e he => by have := bits_mono (hg.2.2.1 e he); omega)
    have hepBlk : bits g.epoch ≤ 2 ^ 25 := by
      have := bits_mono hg.2.1; omega
    dsimp only [ReductionDsl.ghostStBlocks]
    exact Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨hpqBlk,
      Nat.max_le.mpr ⟨hrcBlk, Nat.max_le.mpr ⟨hceBlk, hepBlk⟩⟩⟩⟩
  exact ⟨hblk, henc⟩

end AutoVars

/-- Snapshot-list well-formedness on raw `scSnaps : List (Bool × (ℕ × GhostState Bytes))`. -/
@[expose] def RawSnapsWF (snaps : List (Bool × (ℕ × GhostState Bytes))) : Prop := ∀ e ∈ snaps, GhostSnapWF e.2.2

/-- Shape of honest wire / `Fig8C` prefix bytes (`≤ L_honest ℓ = 6 * ℓ + 2 ^ 22` bytes). -/
@[expose] def honestBytesShp (ℓ : ℕ) : ℕ × ℕ := ((L_honest ℓ + 31) / 32, 9 * L_honest ℓ + 1)

/-- Shape of honest `fig8CtT` ciphertexts in `ssHonest`, `scSent`, and `ex`. -/
@[expose] def honestFig8CtShp (ℓ : ℕ) {Pt : Type} (nc : ℕ) : Shp (fig8CtT (ℓ := ℓ) (Pt := Pt)) :=
  ((nc, (1, 768)), (nc, ((honestBytesShp ℓ, (1, 64)), (1, 256))))

/-- Shape of `simMirT ℓ Pt` after `j` handled queries (`nc = natCap j`, `lc = listCap q j`). -/
@[expose] def simMirShp (ℓ q j : ℕ) {Pt : Type} : Shp (simMirT ℓ Pt) :=
  let nc := natCap j
  let lc := listCap q j
  let posShp : Shp (posTy : Ty (atomicSig ℓ Pt)) := ((), (nc, nc))
  let recShp : Shp (simRecT ℓ Pt) := (posShp, ((ℓ / 32 + 1, 8 * ℓ), honestBytesShp ℓ))
  ((), ((), ((nc, nc), ((nc, nc), (nc, (lc, recShp), (lc, posShp), (lc, posShp),
    (nc, nc), (lc, nc), (lc, ((), nc)))))))

/-- Shape of `simBaseT ℓ Pt` after `j` handled queries. -/
@[expose] def simBaseShp (ℓ q j : ℕ) {Pt : Type} : Shp (simBaseT ℓ Pt) :=
  let nc := natCap j
  let lc := listCap q j
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  let chShp : Shp (ghostChainT ℓ Pt) := ((2, 256), (nc, (nc, (2000, nc))))
  (simMirShp ℓ q j, ((pqShp, pqShp), (((1, 32), (1, 32)), ((), ((lc, (honestBytesShp ℓ, honestFig8CtShp ℓ nc)),
     (((5, chShp), (5, chShp)), (nc, ())))))))

/-- Shape of `keptT ℓ Pt` after `j` handled queries. -/
@[expose] def keptShp (q j : ℕ) {ℓ : ℕ} {Pt : Type} : Shp (keptT ℓ Pt) :=
  let nc := natCap j
  let rsShp : Shp (fsRecvStT (ℓ := ℓ) (Pt := Pt)) := ((1, 256), (nc, (skCap q, (nc, (1, 256)))))
  let f8Shp : Shp (fig8StT (ℓ := ℓ) (Pt := Pt)) :=
    ((), ((1, 256), (((1, 256), nc), (rsShp, (((1, 768), (1, 256)), ((1, 768), nc))))))
  (f8Shp, rsShp)

/-- Shape of `simFullT ℓ Pt` after `j` handled queries. -/
@[expose] def simFullShp (ℓ q j : ℕ) {Pt : Type} : Shp (simFullT ℓ Pt) :=
  let nc := natCap j
  let lc := listCap q j
  (simBaseShp ℓ q j, ((keptShp q j, keptShp q j), ((lc, (honestFig8CtShp ℓ nc, ((1, 256), nc))),
      (lc, ((), (nc, (2 ^ 25, 2 ^ 25)))))))

/-- Shape of `kemTrackT ℓ Pt` after `j` handled queries. -/
@[expose] def kemTrackShp (ℓ q j : ℕ) {Pt : Type} : Shp (kemTrackT ℓ Pt) :=
  let nc := natCap j
  let lc := listCap q j
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  ((1, 64), (((), ((2, 512), ((2, 512), (1, 256)))), ((pqShp, pqShp),
      ((lc, (((1, 64), (200, 9 * 12800 + 1)), (1, 32))), ((nc, nc), ((2, 512), (1, 256)))))))

/-- Full step-indexed shape of `dfHaltedT ℓ Pt` after `j = q - k` handled queries. -/
@[expose] def dfHaltedShp (ℓ q j : ℕ) {Pt : Type} : Shp (dfHaltedT ℓ Pt) :=
  ((simFullShp ℓ q j, (listCap q j, honestFig8CtShp ℓ (natCap j))), kemTrackShp ℓ q j)

/-- Step-indexed reachable-state invariant for `simDeliverForgeRedProgHalted` (`k ≤ q` remaining):
combines `Sat (dfHaltedShp ℓ q (q - k))` with `RawSnapsWF` on `scSnaps`. -/
@[expose] def DFHaltedReach (ℓ q : ℕ) {Pt : Type} [BitCodec Pt]
    (k : ℕ) (s : (dfHaltedT ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (dfHaltedT ℓ Pt) (dfHaltedShp ℓ q (q - k)) s ∧
    RawSnapsWF s.1.1.2.2.2

private theorem smRTFlatConst_le (ℓ : ℕ) (Pt : Type) : smRTFlatConst ℓ Pt ≤ 512 := by
  have h0 := flatTimeConst_le_upper_local (S := atomicSig ℓ Pt) (.opt (B 32)) []
  have h1 := flatTimeConst_le_upper_local (S := atomicSig ℓ Pt) (.opt recvResultT) []
  have h2 := flatTimeConst_le_upper_local (S := atomicSig ℓ Pt) (.opt GhostStT) []
  dsimp only [smRTFlatConst]
  simp only [flatTimeUpper, List.length_nil] at h0 h1 h2
  omega

/-- `smRTFitsTS ℓ Pt (outerSessTS ℓ) q_sess v` holds whenever all 3 `smRT` arms satisfy
`(|encode v.1| ≤ 18 * ℓ + 2 ^ 25)`, `(|encode (v.2.1.map recvResultDec)| ≤ 8 * ℓ + 1024)`, and
`(|encode v.2.2| ≤ 2 ^ 25 + 8)`. -/
theorem smRTFitsTS_of_arms {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (q_sess : (SessG ℓ).Domain)
    (v : (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))).denote)
    (h0 : (BitCodec.encode v.1).length ≤ 18 * ℓ + 2 ^ 25)
    (h1 : (BitCodec.encode (v.2.1.map recvResultDec)).length ≤ 8 * ℓ + 1024)
    (h2 : (BitCodec.encode v.2.2).length ≤ 2 ^ 25 + 8) : smRTFitsTS ℓ Pt (outerSessTS ℓ) q_sess v := by
  have hfc := smRTFlatConst_le ℓ Pt
  dsimp only [OuterDFPhaseCap.smRTFitsTS, OuterDFNativeKitPhase.smRTFitsTS, outerSessTS]
  rcases q_sess with ((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _)
  · change 2 * (64 + 48 * (BitCodec.encode v.1).length + smRTFlatConst ℓ Pt) ≤ _
    omega
  · change 2 * (64 + 48 * (BitCodec.encode v.1).length + smRTFlatConst ℓ Pt) ≤ _
    omega
  · change 2 * (64 + 48 * (BitCodec.encode (v.2.1.map recvResultDec)).length + smRTFlatConst ℓ Pt) ≤ _
    omega
  · change 2 * (64 + 48 * (BitCodec.encode (v.2.1.map recvResultDec)).length + smRTFlatConst ℓ Pt) ≤ _
    omega
  · have hmap : Option.map id v.2.2 = v.2.2 := by cases v.2.2 <;> rfl
    change 2 * (64 + 48 * (BitCodec.encode (Option.map id v.2.2)).length + smRTFlatConst ℓ Pt) ≤ _
    rw [hmap]
    omega

theorem smRTFitsTS_none {ℓ : ℕ} (Pt : Type) [BitCodec Pt] (q_sess : (SessG ℓ).Domain) :
    smRTFitsTS ℓ Pt (outerSessTS ℓ) q_sess (none, (none, none)) :=
  smRTFitsTS_of_arms q_sess (none, (none, none))
    (by dsimp only; have : (BitCodec.encode (none : Option Bytes)).length = 1 := rfl; omega)
    (by dsimp only; have : (BitCodec.encode (Option.map recvResultDec
          (none : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).denote))).length = 1 := rfl; omega)
    (by dsimp only; have : (BitCodec.encode (none : Option (GhostState Bytes))).length = 1 := rfl; omega)

end ReachAndPhaseOut

end Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase
