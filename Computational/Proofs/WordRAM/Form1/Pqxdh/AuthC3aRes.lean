/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
public import Computational.Specifications.MainSecurity.RAMAdversaryNative  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Cluster `C3a` (`Auth` `{ck, mk, int}`) Resource & Query-Cap Assembly (`AuthC3aRes`)

Untrusted, proofs only (`Computational/Proofs/`). Shared `RES` and `queryCaps` infrastructure for
the three single-stage symmetric `Auth` reductions (`PQ-AU-RES-ck` `#7`, `PQ-AU-RES-mk` `#8`,
`PQ-AU-RES-int` `#10`):

1. **`ShortAnsAt` ↔ `nativeAnsA` bridge (`AnsBudgetFitsCap`, `AuthQueryBudgetShort`, §1):**
   * Generic 4-line pullback `nativeAnsA_of_shortAnsAt_wireSec` using
     `PqIfaceAnsBridge.pair_encode_split`, instantiated for `pqAuthPrimWireSecW`,
     `pqPrfMkWireSecW`, and `pqPrfHmacWireSecW`.
   * Byte-length query precondition `AuthQueryBudgetShort B_spqr B_ad B_pt B_ct` (refining
     `AuthDomShort B_spqr B_pt B_ct`) implying `AnsBudgetFitsCap` parametrically in `cap` (and at
     `cap = 2 ^ 23` for `(2 ^ 17, 2 ^ 17, 2 ^ 17, 2 ^ 17)`).
   * Honest challenger answer and input bounds (`primAnsHonest_shortAnsAt`,
     `mkAnsHonest_shortAnsAt`, `intAnsHonest_shortAnsAt`, `ckInHonest_encode_le_authNIO`,
     `unitInHonest_mk_encode_le_authNIO`, `unitInHonest_int_encode_le_authNIO`).
2. **`NoDhSecretsAuth` preservation, static phase query caps, & 1-stage closer (§2):**
   * `compNoDhB` invariance across `reSampC`, `canonAuthPrimC`, `canonPrfMkC`, and `canonPrfHmacC`,
     closing `NoDhSecretsAuth` unconditionally on all worst-case `gsupp` handle outputs of
     `canonAuCkR`, `canonAuMkR`, and `canonAuHmR` (`ckH_noDh_handle`, `mkH_noDh_handle`,
     `hmH_noDh_handle`).
   * Static per-phase `Comp.queries (fun _ => 1) (fun _ => 0)` bounds (`≤ c3aQFix` / `≤ c3aQKind`,
     definitionally matching `pqCanonQFix` / `pqCanonQKind`).
   * Clean 1-stage `RAMHandleChainHaltsByKind ∧ RAMHandleChainHonestResp` closer
     `c3a_haltsAndHonest_of_phases`.
3. **`evalKernel` transport under `restrictAnsAt` & closed `queryCaps` for all 3 `C3a` arms (§3):**
   * Generic `evalKernel_restrictAnsAt_eq_of_kernelSim1_q` via `simulateQ_evalKernel_transport` +
     `CompileSim.eq_of_implA_q` (stateless, zero `AnswerMeasure` constraint).
   * Closed `au_ck_queryCaps` (`#7`, `![primQueryBudget S b]`, unconditional on `AdvGameBounded`),
     `au_mk_queryCaps` (`#8`, `![S.N_recv_tot + 1, primQueryBudget S b]`, unconditional on
     `AdvGameBounded` via `mkPostRunC`'s `bud` counter), and `au_int_queryCaps` (`#10`,
     `![S.N_recv_tot + 1, primQueryBudget S b]`, under `AdvGameBounded` +
     `IsQueryBoundP oa isAuthRecvQuery S.N_recv_tot` / `QueryBounded ⟨oa⟩ b`).
4. **Concrete satisfiability witnesses at both `w = 64` and `w = 192, n = 2 ^ 130` (§4).**
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMMacros RAMWordWindow ShortAnsAt
  TransducerWireSpec restrictAnsAt specAnsAt)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ops Sig Ty Var iterM findML anyML
  mapML consumeFirstML foldML pqAtomicOps pqAtomicSig)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open _root_.SignalPqxdh (AuthAdversary AuthQuery Bytes PrimQuery QueryBounded QueryBudget Setup
  SetupFits32 authMaxMsgLen authMaxWireLen authSpec isAuthRecvQuery prfHmacSpec prfMsgKeysSpec
  primQueryBudget primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec msgKeysOfV pqAuthPrimIface pqPrfHmacIface
  pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface)
open _root_.SignalPqxdh.Security (authChalIfacePrimQueryWeight authKindCounts
  authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (authGame ckWire intWire mkWire)
open _root_.SignalPqxdh.NativeCodecs (enc)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfHmac aiPrfMk compRename compRename_queries
  embedCtx embedTy embedVar exprRename_eval liftRen mapComp mapExpr mapSampCast tlPrfHmac tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authFixedShadowStTy dispatchAuthQ roBothAvlTy roFixedShadowArmC roListAtomicTy
  roRootFixedShadowArmC roRootListAtomicTy roRootShadowStepC roShadowStepC syncRoBothC
  syncRoHeadB192C syncRoHeadPair32C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (dropShadow0
  dropShadow1 hmBaseArmC hmPostRunC liftPrfHmac1 liftPrfMk1 mkBaseArmC mkPostRunC prfCk1KeyKindProgH
  prfHmac1KeyKindProgH prfHmacKindFinishC prfHmacKindHandleC prfHmacKindInitC prfMkKindFinishC
  prfMkKindHandleC prfMkKindInitC prfMsgKeys1KeyKindProgH shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH (hmRecvKC
  hmRecvTailKC hmSchedKC hmSendKC)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_msgKeys_len_le
  encode_nat_len_le primImpl_shortAnsAt shortAnsAt_sigmaCodec_iff shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Simulation (wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Compile.CompileSim (AnswersInQ eq_of_implA_q)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queries_reSampC reSampC reSampI reSampR
  totalQueries_reSampR)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge pqAuthPrimAnsBridge
  pqPrfHmacAnsBridge pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth noDhSecretsAuth_of_avoidsDh)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso simulateQ_evalKernel_transport)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (EnvAvoidsDh avoidsDhSecrets_of_not_contains
  compNoDhB compNoDhB_sound containsDhSecretsB exprNoDhB isDhSecretsTy)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed (ckH_noDh_handle hmH_noDh_handle
  mkH_noDh_handle)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths ansBridgeReSamp canonAuthPTag
  canonAuthPTagQuery canonAuthPrimC canonAuthPrimR canonPrfHmacC canonPrfHmacQuery canonPrfHmacR
  canonPrfMkC canonPrfMkQuery canonPrfMkR canonSaltE castPB fit32VarE mapQueryComp
  pqAuthPrimWireSecW pqPrfHmacWireSecW pqPrfMkWireSecW tightWidths widenAeadDom widenDmkDom widenPBE
  widenSigDom widenSpqrRecvDom zero32E)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (CanonDom1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCkR canonAuHmR canonAuMkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded CkInHonest
  IntAnsHonest MkAnsHonest PrimAnsHonest UnitInHonest authNIO intChalPreds isGameKind
  isQueryBoundP_mono_pred liftChalPred mkChalPreds pqChalAnsBudget pqPrimAnsBudget primChalPreds)

/-! ## 1. `ShortAnsAt` ↔ `nativeAnsA` Bridge (`AnsBudgetFitsCap`), `AuthQueryBudgetShort`, & Honest Bounds -/

section AnsBridge

/-- Query-indexed cap condition: the abstract per-query answer budget `ansW` on `B.toQ g x` fits
within the compiled `pqLenGuardBlk cap` ceiling `cap`. -/
@[expose] def AnsBudgetFitsCap {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : PqIfaceAnsBridge I W) (ansW : W.Domain → ℕ) (cap : ℕ)
    (g : I.Tag) (x : (I.dom g).denote) : Prop :=
  ansW (B.toQ g x) ≤ cap

/-- Under any `WireSec` whose `(toQ, ansFwd)` match `B : PqIfaceAnsBridge J W`, pull-back
`ShortAnsAt` at `ansW ∘ B_ws.wireIso.toQ` equals `(layEnc sEnc (B.codLay g) y).length ≤ ansW (B.toQ g x)`. -/
theorem shortAnsAt_wireSec_iff_layEnc {ιT ιW : Type} {T : OracleSpec ιT} {J : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B_ws : WireSec W T J) (B : PqIfaceAnsBridge J W)
    (hPair : ∀ g x y,
      BitCodec.encode (⟨B_ws.toQ g x, B_ws.ansFwd g x y⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode (⟨B.toQ g x, B.ansFwd g x y⟩ : Σ q : W.Domain, W.Range q))
    (hDom : ∀ g x, B_ws.toQ g x = B.toQ g x)
    (ansW : W.Domain → ℕ) (g : J.Tag) (x : (J.dom g).denote) (y : (J.cod g).denote) :
    letI := B_ws.domCodec
    letI := B_ws.pairCodec
    ShortAnsAt (wireSpec J) (ansW ∘ B_ws.wireIso.toQ) ⟨g, x⟩ y ↔
      (layEnc sEnc (B.codLay g) y).length ≤ ansW (B.toQ g x) :=
  letI := B_ws.domCodec
  letI := B_ws.pairCodec
  by
  change (BitCodec.encode (⟨B_ws.toQ g x, B_ws.ansFwd g x y⟩ : Σ q : W.Domain, W.Range q)).length ≤
      (BitCodec.encode (B_ws.toQ g x)).length + ansW (B_ws.toQ g x) ↔ _
  rw [hPair g x y, B.pair_encode_split g x y, hDom g x, List.length_append]
  omega

/-- Generic `hPA` bridge: `AnsBudgetFitsCap B ansW cap g x` + pull-back `ShortAnsAt` imply
`B.nativeAnsA cap g x y`. -/
theorem nativeAnsA_of_shortAnsAt_wireSec {ιT ιW : Type} {T : OracleSpec ιT}
    {J : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B_ws : WireSec W T J) (B : PqIfaceAnsBridge J W)
    (hPair : ∀ g x y,
      BitCodec.encode (⟨B_ws.toQ g x, B_ws.ansFwd g x y⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode (⟨B.toQ g x, B.ansFwd g x y⟩ : Σ q : W.Domain, W.Range q))
    (hDom : ∀ g x, B_ws.toQ g x = B.toQ g x)
    {ansW : W.Domain → ℕ} {cap : ℕ} {g : J.Tag} {x : (J.dom g).denote} {y : (J.cod g).denote}
    (hFit : (layEnc sEnc (B.codLay g) y).length ≤ ansW (B.toQ g x) → ansW (B.toQ g x) ≤ cap)
    (hShort : letI := B_ws.domCodec; letI := B_ws.pairCodec
      ShortAnsAt (wireSpec J) (ansW ∘ B_ws.wireIso.toQ) ⟨g, x⟩ y) :
    B.nativeAnsA cap g x y := by
  have hLen := (shortAnsAt_wireSec_iff_layEnc B_ws B hPair hDom ansW g x y).mp hShort
  exact hLen.trans (hFit hLen)

/-- Ready-to-pass `hPA` for `pqPrfHmacIface` (`reSampI` at `pqPrfHmacWireSecW W`). -/
theorem prfHmac_hPA (W : CanonWidths) (f : SampFn pqPrfHmacIface) {cap : ℕ}
    (g : pqPrfHmacIface.Tag) (x : (pqPrfHmacIface.dom g).denote) (y : (pqPrfHmacIface.cod g).denote)
    (hCap : AnsBudgetFitsCap pqPrfHmacAnsBridge pqChalAnsBudget cap g x)
    (hShort : letI := ((pqPrfHmacWireSecW W).reSamp f).domCodec
      letI := ((pqPrfHmacWireSecW W).reSamp f).pairCodec
      ShortAnsAt (wireSpec (reSampI pqPrfHmacIface f))
        (pqChalAnsBudget ∘ ((pqPrfHmacWireSecW W).reSamp f).wireIso.toQ) ⟨g, x⟩ y) :
    pqPrfHmacAnsBridge.nativeAnsA cap g x y :=
  nativeAnsA_of_shortAnsAt_wireSec ((pqPrfHmacWireSecW W).reSamp f)
    (ansBridgeReSamp pqPrfHmacAnsBridge f)
    (fun g' _ _ => by rcases g' with _ | _ <;> rfl)
    (fun g' _ => by rcases g' with _ | _ <;> rfl)
    (fun _ => hCap) hShort

/-- Query byte-length precondition refining `AuthDomShort` with `(32, 32, 16)`-byte `MessageKeys`
and `B_ad`-byte `ad` bounds so `pqPrimAnsBudget (g.enc x)` is bounded purely in terms of
`(B_spqr, B_ad, B_pt, B_ct)`. -/
@[expose] def AuthQueryBudgetShort (B_spqr B_ad B_pt B_ct : ℕ) :
    (g : AuthPTag) → (AuthPTag.dom g).denote → Prop
  | .inr (.spqrInitSend _ _), (k, r) => k.length ≤ 32 ∧ r.length ≤ 32
  | .inr (.spqrInitRecv _ _), (k, m) => k.length ≤ 32 ∧ m.length ≤ B_spqr
  | .inr (.aeadEnc _ _ _), (mk, ad, pt) =>
      mk.1.length ≤ 32 ∧ mk.2.1.length ≤ 32 ∧ mk.2.2.length ≤ 16 ∧
      ad.length ≤ B_ad ∧ pt.length ≤ B_pt
  | .inr (.aeadDec _ _ _), (mk, ad, ct) =>
      mk.1.length ≤ 32 ∧ mk.2.1.length ≤ 32 ∧ mk.2.2.length ≤ 16 ∧
      ad.length ≤ B_ad ∧ ct.length ≤ B_ct
  | _, _ => True

@[expose] def AuthMkQueryBudgetShort (B_spqr B_ad B_pt B_ct : ℕ) :
    (g : pqPrfMkIface.Tag) → (pqPrfMkIface.dom g).denote → Prop
  | .inl t, x => AuthQueryBudgetShort B_spqr B_ad B_pt B_ct t x
  | .inr _, _ => True

@[expose] def AuthHmQueryBudgetShort (B_spqr B_ad B_pt B_ct : ℕ) :
    (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop
  | .inl t, x => AuthQueryBudgetShort B_spqr B_ad B_pt B_ct t x
  | .inr _, _ => True

theorem AuthQueryBudgetShort.toAuthDomShort {B_spqr B_ad B_pt B_ct : ℕ}
    {g : AuthPTag} {x : (AuthPTag.dom g).denote}
    (h : AuthQueryBudgetShort B_spqr B_ad B_pt B_ct g x) :
    AuthDomShort B_spqr B_pt B_ct g x := by
  rcases g with t | t
  · trivial
  · cases t with
    | spqrInitSend _ _ => exact h
    | spqrInitRecv _ _ => exact h
    | aeadEnc _ _ _ => exact h.2.2.2.2
    | aeadDec _ _ _ => exact h.2.2.2.2
    | _ => trivial

private theorem encode_nat_14_len_le : (BitCodec.encode (14 : ℕ)).length ≤ 10 := by
  have h1 := encode_nat_len_le 14
  have h2 : Nat.log 2 (14 + 1) < 4 := Nat.log_lt_of_lt_pow (by positivity) (by decide : 14 + 1 < 2 ^ 4)
  omega

private theorem encode_nat_15_len_le : (BitCodec.encode (15 : ℕ)).length ≤ 12 := by
  have h1 := encode_nat_len_le 15
  have h2 : Nat.log 2 (15 + 1) < 5 := Nat.log_lt_of_lt_pow (by positivity) (by decide : 15 + 1 < 2 ^ 5)
  omega

private theorem encode_nat_17_len_le : (BitCodec.encode (17 : ℕ)).length ≤ 12 := by
  have h1 := encode_nat_len_le 17
  have h2 : Nat.log 2 (17 + 1) < 5 := Nat.log_lt_of_lt_pow (by positivity) (by decide : 17 + 1 < 2 ^ 5)
  omega

private theorem encode_nat_18_len_le : (BitCodec.encode (18 : ℕ)).length ≤ 12 := by
  have h1 := encode_nat_len_le 18
  have h2 : Nat.log 2 (18 + 1) < 5 := Nat.log_lt_of_lt_pow (by positivity) (by decide : 18 + 1 < 2 ^ 5)
  omega

/-- Parametric `AnsBudgetFitsCap` discharger from `AuthQueryBudgetShort`. -/
theorem AuthQueryBudgetShort.toAnsBudgetFitsCap {B_spqr B_ad B_pt B_ct cap : ℕ}
    (h17 : 2 ^ 17 ≤ cap)
    (hSend : 263320 ≤ cap)
    (hRecv : 18 * B_spqr + 262748 ≤ cap)
    (hEnc : 18 * (B_ad + B_pt) + 263618 ≤ cap)
    (hDec : 18 * (B_ad + B_ct) + 263618 ≤ cap)
    {g : AuthPTag} {x : (AuthPTag.dom g).denote}
    (hx : AuthQueryBudgetShort B_spqr B_ad B_pt B_ct g x) :
    AnsBudgetFitsCap pqAuthPrimAnsBridge pqPrimAnsBudget cap g x := by
  unfold AnsBudgetFitsCap pqAuthPrimAnsBridge
  dsimp only
  rcases g with t | t
  · cases t <;> exact h17
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ => exact h17
      | spqrInitSend _ _ =>
        rcases x with ⟨k, r⟩
        obtain ⟨hk, hr⟩ := hx
        change 2 * (enc (14 : ℕ) ++ enc k ++ enc r).length + 2 ^ 18 ≤ cap
        simp only [enc, List.length_append]
        rw [encode_bytes_len k, encode_bytes_len r]
        have := encode_nat_14_len_le
        omega
    | spqrInitRecv _ _ =>
        rcases x with ⟨k, m⟩
        obtain ⟨hk, hm⟩ := hx
        change 2 * (enc (15 : ℕ) ++ enc k ++ enc m).length + 2 ^ 18 ≤ cap
        simp only [enc, List.length_append]
        rw [encode_bytes_len k, encode_bytes_len m]
        have := encode_nat_15_len_le
        omega
    | aeadEnc _ _ _ =>
        rcases x with ⟨mk, ad, pt⟩
        obtain ⟨hmk1, hmk2, hmk3, had, hpt⟩ := hx
        have hmk : (BitCodec.encode (msgKeysOfV mk)).length ≤ 723 :=
          encode_msgKeys_len_le ⟨hmk1, hmk2, hmk3⟩
        change 2 * (enc (17 : ℕ) ++ enc (msgKeysOfV mk) ++ enc ad ++ enc pt).length + 2 ^ 18 ≤ cap
        simp only [enc, List.length_append]
        rw [encode_bytes_len ad, encode_bytes_len pt]
        have := encode_nat_17_len_le
        omega
    | aeadDec _ _ _ =>
        rcases x with ⟨mk, ad, ct⟩
        obtain ⟨hmk1, hmk2, hmk3, had, hct⟩ := hx
        have hmk : (BitCodec.encode (msgKeysOfV mk)).length ≤ 723 :=
          encode_msgKeys_len_le ⟨hmk1, hmk2, hmk3⟩
        change 2 * (enc (18 : ℕ) ++ enc (msgKeysOfV mk) ++ enc ad ++ enc ct).length + 2 ^ 18 ≤ cap
        simp only [enc, List.length_append]
        rw [encode_bytes_len ad, encode_bytes_len ct]
        have := encode_nat_18_len_le
        omega

theorem AuthMkQueryBudgetShort.toAnsBudgetFitsCap {B_spqr B_ad B_pt B_ct cap : ℕ}
    (h17 : 2 ^ 17 ≤ cap) (hSend : 263320 ≤ cap)
    (hRecv : 18 * B_spqr + 262748 ≤ cap)
    (hEnc : 18 * (B_ad + B_pt) + 263618 ≤ cap)
    (hDec : 18 * (B_ad + B_ct) + 263618 ≤ cap)
    {g : pqPrfMkIface.Tag} {x : (pqPrfMkIface.dom g).denote}
    (hx : AuthMkQueryBudgetShort B_spqr B_ad B_pt B_ct g x) :
    AnsBudgetFitsCap pqPrfMkAnsBridge pqChalAnsBudget cap g x := by
  rcases g with t | _
  · exact AuthQueryBudgetShort.toAnsBudgetFitsCap h17 hSend hRecv hEnc hDec hx
  · exact h17

theorem AuthHmQueryBudgetShort.toAnsBudgetFitsCap {B_spqr B_ad B_pt B_ct cap : ℕ}
    (h17 : 2 ^ 17 ≤ cap) (hSend : 263320 ≤ cap)
    (hRecv : 18 * B_spqr + 262748 ≤ cap)
    (hEnc : 18 * (B_ad + B_pt) + 263618 ≤ cap)
    (hDec : 18 * (B_ad + B_ct) + 263618 ≤ cap)
    {g : pqPrfHmacIface.Tag} {x : (pqPrfHmacIface.dom g).denote}
    (hx : AuthHmQueryBudgetShort B_spqr B_ad B_pt B_ct g x) :
    AnsBudgetFitsCap pqPrfHmacAnsBridge pqChalAnsBudget cap g x := by
  rcases g with t | _
  · exact AuthQueryBudgetShort.toAnsBudgetFitsCap h17 hSend hRecv hEnc hDec hx
  · exact h17

/-- Specialization at `(2 ^ 17, 2 ^ 17, 2 ^ 17, 2 ^ 17)` for any `2 ^ 23 ≤ cap` (`authAnsCap = 2 ^ 23`
in L5's normalized `Auth` compilation). -/
theorem authQueryBudgetShort_17_fits_23 {cap : ℕ} (hcap : 2 ^ 23 ≤ cap)
    {g : AuthPTag} {x : (AuthPTag.dom g).denote}
    (hx : AuthQueryBudgetShort (2 ^ 17) (2 ^ 17) (2 ^ 17) (2 ^ 17) g x) :
    AnsBudgetFitsCap pqAuthPrimAnsBridge pqPrimAnsBudget cap g x :=
  hx.toAnsBudgetFitsCap (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Honest `primSpec` answers satisfy `ShortAnsAt primSpec pqPrimAnsBudget`. -/
theorem primAnsHonest_shortAnsAt (q : PrimQuery) (u : primSpec.Range q)
    (h : PrimAnsHonest q u) :
    ShortAnsAt primSpec pqPrimAnsBudget q u := by
  obtain ⟨P, hP, hSpqr, hu⟩ := h
  have h0 := primImpl_shortAnsAt hP hSpqr q u hu
  have hEq : SignalPqxdh.Security.Abstract.primAnsBudget = pqPrimAnsBudget := by
    funext q'; cases q' <;> rfl
  rwa [hEq] at h0

/-- Honest `primSpec + prfMsgKeysSpec` answers satisfy `ShortAnsAt _ pqChalAnsBudget`. -/
theorem mkAnsHonest_shortAnsAt (q : (primSpec + prfMsgKeysSpec).Domain)
    (u : (primSpec + prfMsgKeysSpec).Range q) (h : MkAnsHonest q u) :
    ShortAnsAt (primSpec + prfMsgKeysSpec) pqChalAnsBudget q u :=
  letI : ∀ q' : prfMsgKeysSpec.Domain, BitCodec (prfMsgKeysSpec.Range q') :=
    fun ⟨_⟩ => inferInstance
  by
    have hSum : (pqChalAnsBudget : (primSpec + prfMsgKeysSpec).Domain → ℕ) =
        MainSecurity.ansBudgetSum pqPrimAnsBudget (fun _ => 2 ^ 17) := by
      funext x; rcases x with _ | _ <;> rfl
    rw [hSum]
    rcases q with q0 | q1
    · rw [shortAnsAt_sum_inl_iff]
      exact primAnsHonest_shortAnsAt q0 u h
    · rw [shortAnsAt_sum_inr_iff, shortAnsAt_sigmaCodec_iff]
      exact (encode_msgKeys_len_le ⟨h.1.le, h.2.1.le, h.2.2.le⟩).trans (by decide)

/-- Honest `primSpec + prfHmacSpec` answers satisfy `ShortAnsAt _ pqChalAnsBudget`. -/
theorem intAnsHonest_shortAnsAt (q : (primSpec + prfHmacSpec).Domain)
    (u : (primSpec + prfHmacSpec).Range q) (h : IntAnsHonest q u) :
    ShortAnsAt (primSpec + prfHmacSpec) pqChalAnsBudget q u :=
  letI : ∀ q' : prfHmacSpec.Domain, BitCodec (prfHmacSpec.Range q') :=
    fun _ => inferInstanceAs (BitCodec Bytes)
  by
    have hSum : (pqChalAnsBudget : (primSpec + prfHmacSpec).Domain → ℕ) =
        MainSecurity.ansBudgetSum pqPrimAnsBudget (fun _ => 2 ^ 17) := by
      funext x; rcases x with _ | _ <;> rfl
    rw [hSum]
    rcases q with q0 | q1
    · rw [shortAnsAt_sum_inl_iff]
      exact primAnsHonest_shortAnsAt q0 u h
    · rw [shortAnsAt_sum_inr_iff, shortAnsAt_sigmaCodec_iff]
      cases q1
      rw [encode_bytes_len u, h]
      decide

/-- Honest `PrfChainKey` challenge inputs `(a, c)` (`32 × 32` bytes) encode in `≤ 578 ≤ authNIO n`. -/
theorem ckInHonest_encode_le_authNIO {S : Setup} (n : ℕ) (x : Bytes × Bytes) (hx : CkInHonest x) :
    ((ckWire (authGame S)).cIn.encode x).length ≤ authNIO n := by
  have hlen : ((ckWire (authGame S)).cIn.encode x).length =
      (BitCodec.encode x.1 ++ BitCodec.encode x.2).length := rfl
  rw [hlen, List.length_append, encode_bytes_len, encode_bytes_len]
  have hx1 := hx.1
  have hx2 := hx.2
  unfold authNIO
  omega

theorem unitInHonest_mk_encode_le_authNIO {S : Setup} (n : ℕ) (u : Unit) (_ : UnitInHonest u) :
    ((mkWire (authGame S)).cIn.encode u).length ≤ authNIO n := by
  change ([] : List Bool).length ≤ authNIO n
  exact Nat.zero_le _

theorem unitInHonest_int_encode_le_authNIO {S : Setup} (n : ℕ) (u : Unit) (_ : UnitInHonest u) :
    ((intWire (authGame S)).cIn.encode u).length ≤ authNIO n := by
  change ([] : List Bool).length ≤ authNIO n
  exact Nat.zero_le _

end AnsBridge

/-! ## 2. `NoDhSecretsAuth` Across `canon*C` + `reSampC`, Static Query Caps, & 1-Stage Closer -/

section NoDhAndPhases

@[simp] theorem compNoDhB_reSampC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) :
    compNoDhB (reSampC f c) = compNoDhB c := by
  induction c <;> simp_all [reSampC, compNoDhB, reSampI]

private theorem castPB_exprNoDhB {Γ : List (Ty pqAtomicSig)} {a b : ℕ+} (h : a = b)
    (e : Expr pqAtomicOps Γ (ReductionDsl.PB a)) :
    exprNoDhB (castPB h e) = exprNoDhB e := by
  cases h; rfl

private theorem widenPBE_exprNoDhB (k M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (ReductionDsl.PB k)) :
    exprNoDhB (widenPBE k M e) = exprNoDhB e := by
  unfold widenPBE
  split_ifs with h hlt
  · exact castPB_exprNoDhB h e
  · rw [castPB_exprNoDhB]; rfl
  · rfl

private theorem widenSigDom_exprNoDhB (m M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (ReductionDsl.PB 32)
      (.prod (ReductionDsl.PB m) (ReductionDsl.PB 64)))) :
    exprNoDhB (widenSigDom m M e) = exprNoDhB e := by
  unfold widenSigDom
  split_ifs with h
  · cases h; rfl
  · have hd2 : isDhSecretsTy (.prod (ReductionDsl.PB M) (ReductionDsl.PB 64)) = false := rfl
    have hd3 : isDhSecretsTy (.prod (ReductionDsl.PB 32)
        (.prod (ReductionDsl.PB M) (ReductionDsl.PB 64))) = false := rfl
    simp [exprNoDhB, widenPBE_exprNoDhB, hd2, hd3]

private theorem widenSpqrRecvDom_exprNoDhB (c M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (ReductionDsl.PB 32) (ReductionDsl.PB c))) :
    exprNoDhB (widenSpqrRecvDom c M e) = exprNoDhB e := by
  unfold widenSpqrRecvDom
  split_ifs with h
  · cases h; rfl
  · have hd : isDhSecretsTy (.prod (ReductionDsl.PB 32) (ReductionDsl.PB M)) = false := rfl
    simp [exprNoDhB, widenPBE_exprNoDhB, hd]

private theorem widenDmkDom_exprNoDhB (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (ReductionDsl.PB 32) (.opt (ReductionDsl.PB s)))) :
    exprNoDhB (widenDmkDom s M e) = exprNoDhB e := by
  unfold widenDmkDom
  split_ifs with h
  · cases h; rfl
  · have hd : isDhSecretsTy (.prod (ReductionDsl.PB 32) (.opt (ReductionDsl.PB M))) = false := rfl
    simp [exprNoDhB, widenPBE_exprNoDhB, hd]

private theorem widenAeadDom_exprNoDhB (a b A B : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ
      (.prod SignalPqxdh.Costed.msgKeysT (.prod (ReductionDsl.PB a) (ReductionDsl.PB b)))) :
    exprNoDhB (widenAeadDom a b A B e) = exprNoDhB e := by
  unfold widenAeadDom
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · have hd1 : isDhSecretsTy (.prod (ReductionDsl.PB A) (ReductionDsl.PB B)) = false := rfl
    have hd2 : isDhSecretsTy
        (.prod SignalPqxdh.Costed.msgKeysT (.prod (ReductionDsl.PB A) (ReductionDsl.PB B))) =
        false := rfl
    simp [exprNoDhB, widenPBE_exprNoDhB, hd1, hd2]

private theorem canonSaltE_exprNoDhB (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.opt (ReductionDsl.PB s))) :
    exprNoDhB (canonSaltE s M e) = exprNoDhB e := by
  have hd : isDhSecretsTy (.prod (ReductionDsl.PB s) (ReductionDsl.PB 32)) = false := rfl
  simp [canonSaltE, fit32VarE, zero32E, exprNoDhB, widenPBE_exprNoDhB, hd]

private theorem canonAuthPTagQuery_compNoDhB {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom),
      compNoDhB (inj t e) = exprNoDhB e)
    (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom) :
    compNoDhB (canonAuthPTagQuery W inj t e) = exprNoDhB e := by
  rcases t with t0 | t0
  · cases t0 with
    | sigSign m => simp [canonAuthPTagQuery, hinj, widenSigDom_exprNoDhB]
    | sigVerify m => simp [canonAuthPTagQuery, hinj, widenSigDom_exprNoDhB]
    | hkdfDerive96 m => simp [canonAuthPTagQuery, hinj, widenPBE_exprNoDhB]
    | _ => exact hinj _ e
  · cases t0 with
    | spqrInitSend p c =>
        unfold canonAuthPTagQuery
        dsimp only
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; exact hinj _ e
        · have hd1 : isDhSecretsTy (.prod (.opt (ReductionDsl.PB 32)) (ReductionDsl.PB c)) =
              false := rfl
          have hd2 : isDhSecretsTy (.prod (ReductionDsl.PB p)
              (.prod (.opt (ReductionDsl.PB 32)) (ReductionDsl.PB c))) = false := rfl
          simp [compNoDhB, exprNoDhB, hinj, widenPBE_exprNoDhB, hd1, hd2]
    | spqrInitRecv p c =>
        unfold canonAuthPTagQuery
        dsimp only
        split_ifs with hp
        · subst hp; simp [hinj, widenSpqrRecvDom_exprNoDhB]
        · have hd : isDhSecretsTy (.prod (ReductionDsl.PB p) (.opt (ReductionDsl.PB 32))) =
              false := rfl
          simp [compNoDhB, exprNoDhB, hinj, widenSpqrRecvDom_exprNoDhB, widenPBE_exprNoDhB, hd]
    | deriveMsgKeys s => simp [canonAuthPTagQuery, hinj, widenDmkDom_exprNoDhB]
    | aeadEnc a m c =>
        unfold canonAuthPTagQuery
        dsimp only
        split_ifs with hc
        · subst hc; simp [hinj, widenAeadDom_exprNoDhB]
        · simp [compNoDhB, exprNoDhB, hinj, widenAeadDom_exprNoDhB, widenPBE_exprNoDhB]
    | aeadDec a c m =>
        unfold canonAuthPTagQuery
        dsimp only
        split_ifs with hm
        · subst hm; simp [hinj, widenAeadDom_exprNoDhB]
        · simp [compNoDhB, exprNoDhB, hinj, widenAeadDom_exprNoDhB, widenPBE_exprNoDhB]
    | _ => exact hinj _ e

private theorem mapQueryComp_compNoDhB {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      compNoDhB (fQ g e) = exprNoDhB e) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compNoDhB (mapQueryComp @fQ c) = compNoDhB c
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query g e => hfQ g e
  | _, _, .bind c k => by
      simp [mapQueryComp, compNoDhB, mapQueryComp_compNoDhB fQ hfQ c,
        mapQueryComp_compNoDhB fQ hfQ k]
  | _, _, .ite _ c d => by
      simp [mapQueryComp, compNoDhB, mapQueryComp_compNoDhB fQ hfQ c,
        mapQueryComp_compNoDhB fQ hfQ d]
  | _, _, .caseOpt _ n s => by
      simp [mapQueryComp, compNoDhB, mapQueryComp_compNoDhB fQ hfQ n,
        mapQueryComp_compNoDhB fQ hfQ s]
  | _, _, .caseSum _ l r => by
      simp [mapQueryComp, compNoDhB, mapQueryComp_compNoDhB fQ hfQ l,
        mapQueryComp_compNoDhB fQ hfQ r]
  | _, _, .iter _ _ body => by
      simp [mapQueryComp, compNoDhB, mapQueryComp_compNoDhB fQ hfQ body]
  | _, _, .findM _ _ p => by
      simp [mapQueryComp, compNoDhB, mapQueryComp_compNoDhB fQ hfQ p]
  | _, _, .anyM _ _ p => by
      simp [mapQueryComp, compNoDhB, mapQueryComp_compNoDhB fQ hfQ p]
  | _, _, .mapM _ _ f => by
      simp [mapQueryComp, compNoDhB, mapQueryComp_compNoDhB fQ hfQ f]
  | _, _, .consumeFirstM _ _ p _ => by
      simp [mapQueryComp, compNoDhB, mapQueryComp_compNoDhB fQ hfQ p]
  | _, _, .foldM _ _ _ f => by
      simp [mapQueryComp, compNoDhB, mapQueryComp_compNoDhB fQ hfQ f]

@[simp] theorem canonAuthPrimC_compNoDhB (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    compNoDhB (canonAuthPrimC W c) = compNoDhB c :=
  mapQueryComp_compNoDhB _
    (fun g e => canonAuthPTagQuery_compNoDhB W _ (fun _ _ => rfl) g e) c

@[simp] theorem canonPrfMkC_compNoDhB (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfMkIface Γ t) :
    compNoDhB (canonPrfMkC W c) = compNoDhB c :=
  mapQueryComp_compNoDhB _ (fun g e => by
    rcases g with t0 | s
    · exact canonAuthPTagQuery_compNoDhB W
        (fun t' e' => Comp.query (I := pqPrfMkIface) (.inl t') e') (fun _ _ => rfl) t0 e
    · exact canonSaltE_exprNoDhB s W.prfMk e) c

@[simp] theorem canonPrfHmacC_compNoDhB (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfHmacIface Γ t) :
    compNoDhB (canonPrfHmacC W c) = compNoDhB c :=
  mapQueryComp_compNoDhB _ (fun g e => by
    rcases g with t0 | m
    · exact canonAuthPTagQuery_compNoDhB W
        (fun t' e' => Comp.query (I := pqPrfHmacIface) (.inl t') e') (fun _ _ => rfl) t0 e
    · exact widenPBE_exprNoDhB m W.hmac e) c

private theorem authPTag_cod_noDh (g : AuthPTag) :
    containsDhSecretsB g.cod = false := by
  rcases g with t | t <;> cases t <;> rfl

private theorem prfMk_cod_noDh (g : pqPrfMkIface.Tag) :
    containsDhSecretsB (pqPrfMkIface.cod g) = false := by
  rcases g with t | _
  · exact authPTag_cod_noDh t
  · rfl

private theorem prfHmac_cod_noDh (g : pqPrfHmacIface.Tag) :
    containsDhSecretsB (pqPrfHmacIface.cod g) = false := by
  rcases g with t | _
  · exact authPTag_cod_noDh t
  · rfl

private theorem authQT_noDh {S : Setup} :
    containsDhSecretsB (authCodec S).Q = false := rfl

private theorem ckSt_noDh :
    containsDhSecretsB (.prod (.prod (embedTy SignalPqxdh.Security.ReductionDsl.AuthPrf.prfCkStTy)
      roBothAvlTy) shA) = false := rfl

private theorem mkSt_noDh :
    containsDhSecretsB (.prod (.prod (embedTy SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy)
      roBothAvlTy) shA) = false := rfl

private theorem hmSt_noDh :
    containsDhSecretsB (.prod (.prod (embedTy SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmStTy)
      roBothAvlTy) shA) = false := rfl

/-- Every `gsupp` handle output of `canonAuCkR S b w hw` satisfies `NoDhSecretsAuth v.1`
unconditionally (no state invariant required). -/
theorem canonAuCk_handle_noDhSecrets (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw)))
    (s : (canonAuCkR S b w hw).σ.denote) (q : (authCodec S).Q.denote)
    (v : ((authCodec S).R.denote × (canonAuCkR S b w hw).σ.denote))
    (hv : v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) A
      (wireEval (canonAuCkR S b w hw).handle (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth v.1 := by
  let J := reSampI pqAuthPrimIface (pqBaseSampFn w hw)
  have hEnv : EnvAvoidsDh (.cons s (.cons q .nil)) :=
    ⟨avoidsDhSecrets_of_not_contains _ ckSt_noDh s,
     avoidsDhSecrets_of_not_contains _ authQT_noDh q, trivial⟩
  have hB : compNoDhB (canonAuCkR S b w hw).handle = true := by
    change compNoDhB (reSampC (pqBaseSampFn w hw)
      (canonAuthPrimC tightWidths (prfCk1KeyKindProgH S b).handle)) = true
    rw [compNoDhB_reSampC, canonAuthPrimC_compNoDhB]
    exact ckH_noDh_handle S b
  have hAv := compNoDhB_sound (I := J) (fun s0 => by cases s0 <;> rfl)
    (fun g => authPTag_cod_noDh g) A (canonAuCkR S b w hw).handle
    (.cons s (.cons q .nil)) hEnv hB v hv
  exact noDhSecretsAuth_of_avoidsDh v.1 hAv.2.1

/-- Every `gsupp` handle output of `canonAuMkR S b w hw` satisfies `NoDhSecretsAuth v.1`. -/
theorem canonAuMk_handle_noDhSecrets (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (reSampI pqPrfMkIface (pqBaseSampFn w hw)))
    (s : (canonAuMkR S b w hw).σ.denote) (q : (authCodec S).Q.denote)
    (v : ((authCodec S).R.denote × (canonAuMkR S b w hw).σ.denote))
    (hv : v ∈ gsupp (reSampI pqPrfMkIface (pqBaseSampFn w hw)) A
      (wireEval (canonAuMkR S b w hw).handle (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth v.1 := by
  let J := reSampI pqPrfMkIface (pqBaseSampFn w hw)
  have hEnv : EnvAvoidsDh (.cons s (.cons q .nil)) :=
    ⟨avoidsDhSecrets_of_not_contains _ mkSt_noDh s,
     avoidsDhSecrets_of_not_contains _ authQT_noDh q, trivial⟩
  have hB : compNoDhB (canonAuMkR S b w hw).handle = true := by
    change compNoDhB (reSampC (pqBaseSampFn w hw)
      (canonPrfMkC tightWidths (prfMsgKeys1KeyKindProgH S b).handle)) = true
    rw [compNoDhB_reSampC, canonPrfMkC_compNoDhB]
    exact mkH_noDh_handle S b
  have hAv := compNoDhB_sound (I := J) (fun s0 => by cases s0 <;> rfl)
    (fun g => prfMk_cod_noDh g) A (canonAuMkR S b w hw).handle
    (.cons s (.cons q .nil)) hEnv hB v hv
  exact noDhSecretsAuth_of_avoidsDh v.1 hAv.2.1

/-- Every `gsupp` handle output of `canonAuHmR S b w hw` satisfies `NoDhSecretsAuth v.1`. -/
theorem canonAuHm_handle_noDhSecrets (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (reSampI pqPrfHmacIface (pqBaseSampFn w hw)))
    (s : (canonAuHmR S b w hw).σ.denote) (q : (authCodec S).Q.denote)
    (v : ((authCodec S).R.denote × (canonAuHmR S b w hw).σ.denote))
    (hv : v ∈ gsupp (reSampI pqPrfHmacIface (pqBaseSampFn w hw)) A
      (wireEval (canonAuHmR S b w hw).handle (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth v.1 := by
  let J := reSampI pqPrfHmacIface (pqBaseSampFn w hw)
  have hEnv : EnvAvoidsDh (.cons s (.cons q .nil)) :=
    ⟨avoidsDhSecrets_of_not_contains _ hmSt_noDh s,
     avoidsDhSecrets_of_not_contains _ authQT_noDh q, trivial⟩
  have hB : compNoDhB (canonAuHmR S b w hw).handle = true := by
    change compNoDhB (reSampC (pqBaseSampFn w hw)
      (canonPrfHmacC tightWidths (prfHmac1KeyKindProgH S b).handle)) = true
    rw [compNoDhB_reSampC, canonPrfHmacC_compNoDhB]
    exact hmH_noDh_handle S b
  have hAv := compNoDhB_sound (I := J) (fun s0 => by cases s0 <;> rfl)
    (fun g => prfHmac_cod_noDh g) A (canonAuHmR S b w hw).handle
    (.cons s (.cons q .nil)) hEnv hB v hv
  exact noDhSecretsAuth_of_avoidsDh v.1 hAv.2.1

/-- Every `.query` node of any `Comp` contributes at most `cm.cost` to `cm.queries (fun _ => 1) 0`
whenever every tag has `1 ≤ I.qCost g` (true for all PQXDH interfaces since `qCost ≥ 1`). -/
theorem queries_unit_le_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (hq : ∀ g : I.Tag, 1 ≤ I.qCost g) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t),
      cm.queries (fun _ => 1) (fun _ => 0) ≤ cm.cost
  | _, _, .ret _ | _, _, .sample _ _ => Nat.zero_le _
  | _, _, .query g _ => by have := hq g; dsimp only [Comp.queries, Comp.cost]; omega
  | _, _, .bind c k => by
      have h1 := queries_unit_le_cost hq c
      have h2 := queries_unit_le_cost hq k
      simp only [Comp.queries, Comp.cost]; omega
  | _, _, .ite _ c d => by
      have h1 := queries_unit_le_cost hq c
      have h2 := queries_unit_le_cost hq d
      simp only [Comp.queries, Comp.cost]; omega
  | _, _, .caseOpt _ n s => by
      have h1 := queries_unit_le_cost hq n
      have h2 := queries_unit_le_cost hq s
      simp only [Comp.queries, Comp.cost]; omega
  | _, _, .caseSum _ l r => by
      have h1 := queries_unit_le_cost hq l
      have h2 := queries_unit_le_cost hq r
      simp only [Comp.queries, Comp.cost]; omega
  | _, _, .iter n _ body => by
      have hb := queries_unit_le_cost hq body
      have hm : n * body.queries (fun _ => 1) (fun _ => 0) ≤ n * (body.cost + 1) :=
        Nat.mul_le_mul_left n (by omega)
      simp only [Comp.queries, Comp.cost]; omega
  | _, _, .findM K _ p => by
      have hp := queries_unit_le_cost hq p
      have hm : K * p.queries (fun _ => 1) (fun _ => 0) ≤ K * (p.cost + 1) :=
        Nat.mul_le_mul_left K (by omega)
      simp only [Comp.queries, Comp.cost]; omega
  | _, _, .anyM K _ p => by
      have hp := queries_unit_le_cost hq p
      have hm : K * p.queries (fun _ => 1) (fun _ => 0) ≤ K * (p.cost + 1) :=
        Nat.mul_le_mul_left K (by omega)
      simp only [Comp.queries, Comp.cost]; omega
  | _, _, .mapM K _ f => by
      have hf := queries_unit_le_cost hq f
      have hm : K * f.queries (fun _ => 1) (fun _ => 0) ≤ K * (f.cost + 1) :=
        Nat.mul_le_mul_left K (by omega)
      simp only [Comp.queries, Comp.cost]; omega
  | _, _, .consumeFirstM K _ p mk => by
      have hp := queries_unit_le_cost hq p
      have hm : K * p.queries (fun _ => 1) (fun _ => 0) ≤ K * (p.cost + mk.cost + 1) :=
        Nat.mul_le_mul_left K (by omega)
      simp only [Comp.queries, Comp.cost]; omega
  | _, _, .foldM K _ _ f => by
      have hf := queries_unit_le_cost hq f
      have hm : K * f.queries (fun _ => 1) (fun _ => 0) ≤ K * (f.cost + 1) :=
        Nat.mul_le_mul_left K (by omega)
      simp only [Comp.queries, Comp.cost]; omega

end NoDhAndPhases

/-! ## 3. `evalKernel` under `restrictAnsAt` & Closed `queryCaps` for `ck`, `mk`, and `int` -/

section QueryCaps

/-- Stateless `AnswersInQ` for `restrictAnsAt ansW ∘ₛ (B_ws.reSamp f).wireIso.impl` whenever
`Q g x` + `ShortAnsAt W ansW (B_ws.toQ g x) a` imply `Ans g x (B_ws.ansBack g x a)`. -/
theorem answersInQ_restrictAnsAt_wireSec {ιW ιT : Type} {W : OracleSpec.{0, 0} ιW}
    {T : OracleSpec.{0, 0} ιT} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B_ws : WireSec W T I) (f : SampFn I)
    (Ans : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (ansW : W.Domain → ℕ)
    (hAns : ∀ g x (a : W.Range (B_ws.toQ g x)), Q g x →
      ShortAnsAt W ansW (B_ws.toQ g x) a → Ans g x (B_ws.ansBack g x a)) :
    letI := (B_ws.reSamp f).domCodec
    letI := (B_ws.reSamp f).pairCodec
    AnswersInQ (I := reSampI I f)
      (restrictAnsAt (spec := W) ansW ∘ₛ (B_ws.reSamp f).wireIso.impl) Q Ans :=
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  by
  intro g x hqx y hy
  change y ∈ support (simulateQ (restrictAnsAt (spec := W) ansW)
    (B_ws.ansBack g x <$>
      (query (spec := unifSpec + W) (.inr (B_ws.toQ g x)) :
        OracleComp (unifSpec + W) (W.Range (B_ws.toQ g x))))) at hy
  rw [simulateQ_map, support_map] at hy
  obtain ⟨a0, ha0, rfl⟩ := hy
  have hsim : simulateQ (restrictAnsAt (spec := W) ansW)
      (query (spec := unifSpec + W) (.inr (B_ws.toQ g x)) :
        OracleComp (unifSpec + W) (W.Range (B_ws.toQ g x))) =
      Subtype.val <$>
        (query (spec := unifSpec + specAnsAt W ansW) (.inr (B_ws.toQ g x)) :
          OracleComp (unifSpec + specAnsAt W ansW)
            { a : W.Range (B_ws.toQ g x) // ShortAnsAt W ansW (B_ws.toQ g x) a }) := by
    change simulateQ (restrictAnsAt (spec := W) ansW)
      (liftM ((unifSpec + W).query (.inr (B_ws.toQ g x)))) = _
    simp [restrictAnsAt]
  rw [hsim, support_map] at ha0
  obtain ⟨⟨a, haShort⟩, -, rfl⟩ := ha0
  exact hAns g x a hqx haShort

/-- **Generic 1-stage `evalKernel` reduction under `restrictAnsAt ansW`**: rewrites the compiled
word-RAM transducer's `evalKernel` directly to `wireRedR (reSampR f Rd)` under `KernelSim1` +
`CanonDom1` (with zero `AnswerMeasure` requirement on `specAnsAt W ansW`). -/
theorem evalKernel_restrictAnsAt_eq_of_kernelSim1_q {ιG ιW ιT : Type}
    {G : OracleSpec.{0, 0} ιG} {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B_ws : WireSec W T I) (f : SampFn I)
    (Ans : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (ansW : W.Domain → ℕ)
    {Cd : ReductionDsl.GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote)
    (R : OracleRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hAns : ∀ g x' (a : W.Range (B_ws.toQ g x')), Q g x' →
      ShortAnsAt W ansW (B_ws.toQ g x') a → Ans g x' (B_ws.ansBack g x' a))
    (hSim : KernelSim1 B_ws f Ans Rd wire R w qFuel oa x)
    (hDom : CanonDom1 f Ans Q Rd oa x) :
    letI := (B_ws.reSamp f).domCodec
    letI := (B_ws.reSamp f).pairCodec
    simulateQ (restrictAnsAt (spec := W) ansW)
        (R.evalKernel w RAMMacros.none wire (fun _ => oa) x qFuel) =
      simulateQ (restrictAnsAt (spec := W) ansW ∘ₛ (B_ws.reSamp f).wireIso.impl)
        (wireRedR (reSampR f Rd) (fun _ => oa) x) :=
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  by
  rw [simulateQ_evalKernel_transport (B_ws.reSamp f).wireIso R w RAMMacros.none wire
    (wireBridgeT (reSampI I f)) (fun _ => oa) x qFuel]
  exact eq_of_implA_q (I := reSampI I f) Ans Q (fun _ => 0) 0
    (restrictAnsAt (spec := W) ansW ∘ₛ (B_ws.reSamp f).wireIso.impl)
    (answersInQ_restrictAnsAt_wireSec B_ws f Ans Q ansW hAns)
    wire.cOut.defaultVal hSim hDom.out

/-- Classifier on `unifSpec + wireSpec J` pulling back `p : W.Domain → Bool` along `toQ`. -/
@[expose] def wirePred {ιW ιT : Type} {W : OracleSpec ιW} {T : OracleSpec ιT}
    {J : Iface pqAtomicSig T} (B_ws : WireSec W T J) (p : W.Domain → Bool) :
    (unifSpec + wireSpec J).Domain → Bool
  | .inl _ => false
  | .inr gx => p (B_ws.toQ gx.1 gx.2)

/-- `IsQueryBoundP` transfers from `wirePred` on `oa` to `liftChalPred p` after
`simulateQ (restrictAnsAt ansW ∘ₛ B_ws.wireIso.impl)`. -/
theorem isQueryBoundP_simulateQ_restrictAnsAt_wireSec {ιW ιT : Type}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {J : Iface pqAtomicSig T} (B_ws : WireSec W T J) (ansW : W.Domain → ℕ)
    (p : W.Domain → Bool) {α : Type} (oa : OracleComp (unifSpec + wireSpec J) α) {m : ℕ}
    (h : IsQueryBoundP oa (fun q => wirePred B_ws p q = true) m) :
    letI := B_ws.domCodec
    letI := B_ws.pairCodec
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := W) ansW ∘ₛ B_ws.wireIso.impl) oa)
      (fun q => liftChalPred (W := specAnsAt W ansW) p q = true) m :=
  letI := B_ws.domCodec
  letI := B_ws.pairCodec
  by
    induction oa using OracleComp.inductionOn generalizing m with
    | pure a =>
        simp only [simulateQ_pure]
        exact isQueryBoundP_pure _ _ _
    | query_bind t mx ih =>
        rw [isQueryBoundP_query_bind_iff] at h
        rcases t with u | ⟨g, x⟩
        · have hsim : simulateQ (restrictAnsAt (spec := W) ansW ∘ₛ B_ws.wireIso.impl)
              (liftM ((unifSpec + wireSpec J).query (.inl u)) >>= mx) =
              (liftM ((unifSpec + specAnsAt W ansW).query (.inl u)) :
                OracleComp (unifSpec + specAnsAt W ansW) (unifSpec.Range u)) >>=
                fun v => simulateQ (restrictAnsAt (spec := W) ansW ∘ₛ B_ws.wireIso.impl) (mx v) := by
            simp [QueryImpl.compose, WireIso.impl, WireSec.wireIso, restrictAnsAt]
          rw [hsim, isQueryBoundP_query_bind_iff]
          have hf : liftChalPred (W := specAnsAt W ansW) p (.inl u) = false := rfl
          have hf0 : wirePred B_ws p (.inl u) = false := rfl
          simp only [hf, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
          simp only [hf0, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at h
          exact fun v => ih v (h v)
        · have hsim : simulateQ (restrictAnsAt (spec := W) ansW ∘ₛ B_ws.wireIso.impl)
              (liftM ((unifSpec + wireSpec J).query (.inr ⟨g, x⟩)) >>= mx) =
              (liftM ((unifSpec + specAnsAt W ansW).query (.inr (B_ws.toQ g x))) :
                OracleComp (unifSpec + specAnsAt W ansW)
                  { a : W.Range (B_ws.toQ g x) // ShortAnsAt W ansW (B_ws.toQ g x) a }) >>=
                fun a => simulateQ (restrictAnsAt (spec := W) ansW ∘ₛ B_ws.wireIso.impl)
                  (mx (B_ws.ansBack g x a.1)) := by
            have h1 : simulateQ (restrictAnsAt (spec := W) ansW)
                (B_ws.ansBack g x <$>
                  (liftM ((unifSpec + W).query (.inr (B_ws.toQ g x))) :
                    OracleComp (unifSpec + W) (W.Range (B_ws.toQ g x)))) =
                (fun a : { a : W.Range (B_ws.toQ g x) // ShortAnsAt W ansW (B_ws.toQ g x) a } =>
                  B_ws.ansBack g x a.1) <$>
                  (liftM ((unifSpec + specAnsAt W ansW).query (.inr (B_ws.toQ g x))) :
                    OracleComp (unifSpec + specAnsAt W ansW) _) := by
              rw [simulateQ_map]
              simp [restrictAnsAt, Functor.map_map]
            exact (simulateQ_query_bind (restrictAnsAt (spec := W) ansW ∘ₛ B_ws.wireIso.impl)
              ((unifSpec + wireSpec J).query (.inr ⟨g, x⟩)) mx).trans
              ((congrArg (· >>= fun y =>
                  simulateQ (restrictAnsAt (spec := W) ansW ∘ₛ B_ws.wireIso.impl) (mx y)) h1).trans
                (bind_map_left _ _ _))
          rw [hsim, isQueryBoundP_query_bind_iff]
          by_cases hp : p (B_ws.toQ g x) = true
          · have hl : liftChalPred (W := specAnsAt W ansW) p (.inr (B_ws.toQ g x)) = true := hp
            have hw : wirePred B_ws p (.inr ⟨g, x⟩) = true := hp
            simp only [hl, not_true_eq_false, false_or, ↓reduceIte]
            simp only [hw, not_true_eq_false, false_or, ↓reduceIte] at h
            exact ⟨h.1, fun a => ih _ (h.2 (B_ws.ansBack g x a.1))⟩
          · have hpf : p (B_ws.toQ g x) = false := Bool.eq_false_iff.mpr hp
            have hl : liftChalPred (W := specAnsAt W ansW) p (.inr (B_ws.toQ g x)) = false := hpf
            have hw : wirePred B_ws p (.inr ⟨g, x⟩) = false := hpf
            simp only [hl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
            simp only [hw, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at h
            exact fun a => ih _ (h (B_ws.ansBack g x a.1))

/-- **Combined 1-stage `IsQueryBoundP` transport from `wireRedR (reSampR f Rd)` to
`simulateQ (restrictAnsAt ansW) (R.evalKernel ...)`** under `KernelSim1` + `CanonDom1` (keeps
`domCodec`/`pairCodec` completely internal so callers have zero `letI` wrappers). -/
theorem isQueryBoundP_evalKernel_restrictAnsAt_of_kernelSim1_q {ιG ιW ιT : Type}
    {G : OracleSpec.{0, 0} ιG} {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B_ws : WireSec W T I) (f : SampFn I)
    (Ans : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (ansW : W.Domain → ℕ)
    (p : W.Domain → Bool) {m : ℕ}
    {Cd : ReductionDsl.GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote)
    (R : OracleRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hAns : ∀ g x' (a : W.Range (B_ws.toQ g x')), Q g x' →
      ShortAnsAt W ansW (B_ws.toQ g x') a → Ans g x' (B_ws.ansBack g x' a))
    (hSim : KernelSim1 B_ws f Ans Rd wire R w qFuel oa x)
    (hDom : CanonDom1 f Ans Q Rd oa x)
    (hBound : IsQueryBoundP (wireRedR (reSampR f Rd) (fun _ => oa) x)
      (fun q => wirePred (B_ws.reSamp f) p q = true) m) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := W) ansW)
        (R.evalKernel w RAMMacros.none wire (fun _ => oa) x qFuel))
      (fun q => liftChalPred (W := specAnsAt W ansW) p q = true) m :=
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  by
    have hEq := evalKernel_restrictAnsAt_eq_of_kernelSim1_q B_ws f Ans Q ansW Rd wire R w qFuel oa x
      hAns hSim hDom
    exact (congrArg (fun m' => IsQueryBoundP m'
      (fun q => liftChalPred (W := specAnsAt W ansW) p q = true) m) hEq).mpr
      (isQueryBoundP_simulateQ_restrictAnsAt_wireSec (B_ws.reSamp f) ansW p
        (wireRedR (reSampR f Rd) (fun _ => oa) x) hBound)

private theorem isQueryBoundP_bind_le' {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : ι → Prop} [DecidablePred P] {oa : OracleComp spec α} {ob : α → OracleComp spec β}
    {n₁ n₂ n : ℕ} (h₁ : IsQueryBoundP oa P n₁)
    (h₂ : ∀ a ∈ support oa, IsQueryBoundP (ob a) P n₂) (hle : n₁ + n₂ ≤ n) :
    IsQueryBoundP (oa >>= ob) P n :=
  (isQueryBoundP_bind h₁ h₂).mono hle

private theorem isQueryBoundP_map_iff' {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : ι → Prop} [DecidablePred P] (f : α → β) (oa : OracleComp spec α) (m : ℕ) :
    IsQueryBoundP (f <$> oa) P m ↔ IsQueryBoundP oa P m := by
  induction oa using OracleComp.inductionOn generalizing m with
  | pure a => simp [isQueryBoundP_pure]
  | query_bind t mx ih =>
      rw [map_eq_bind_pure_comp, bind_assoc]
      simp only [← map_eq_bind_pure_comp, isQueryBoundP_query_bind_iff]
      exact and_congr_right fun _ => forall_congr' fun u => ih u _

private theorem wireCoins_queryBound_zero {ι : Type} {T : OracleSpec ι} {J : Iface pqAtomicSig T}
    {P : (unifSpec + wireSpec J).Domain → Prop} [DecidablePred P]
    (hInl : ∀ u, ¬P (.inl u))
    (s : J.smp.Samp) (x : (J.smp.sDom s).denote) :
    IsQueryBoundP (simulateQ (wireCoins J) (J.smp.samp s x)) P 0 := by
  generalize J.smp.samp s x = c
  induction c using OracleComp.inductionOn with
  | pure a =>
      simp only [simulateQ_pure]
      exact isQueryBoundP_pure _ _ _
  | query_bind u mx ih =>
      have hsim : simulateQ (wireCoins J) (liftM (unifSpec.query u) >>= mx) =
          (liftM ((unifSpec + wireSpec J).query (.inl u)) :
            OracleComp (unifSpec + wireSpec J) (unifSpec.Range u)) >>=
            fun v => simulateQ (wireCoins J) (mx v) := by
        simp [wireCoins]
      rw [hsim, isQueryBoundP_query_bind_iff]
      simp only [hInl u, not_false_eq_true, true_or, ↓reduceIte, true_and]
      exact ih

/-- Static weighted `IsQueryBoundP` on `wireEval cm ρ` for any `wt : J.Tag → ℕ`. -/
theorem wireEval_weighted_queryBound {ι : Type} {T : OracleSpec ι} {J : Iface pqAtomicSig T}
    {P : (unifSpec + wireSpec J).Domain → Prop} [DecidablePred P]
    (wt : J.Tag → ℕ) (hInl : ∀ u, ¬P (.inl u))
    (hWt : ∀ g x, P (.inr ⟨g, x⟩) → 1 ≤ wt g) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps J Γ t) (ρ : Env Γ),
      IsQueryBoundP (wireEval cm ρ) P (cm.queries wt (fun _ => 0))
  | _, _, .ret _, _ => isQueryBoundP_pure _ _ _
  | _, _, .sample s e, ρ => (wireCoins_queryBound_zero hInl s (e.eval ρ)).mono (Nat.zero_le _)
  | _, _, .query g e, ρ => by
      change IsQueryBoundP (liftM ((unifSpec + wireSpec J).query (.inr ⟨g, e.eval ρ⟩))) P (wt g)
      rw [isQueryBoundP_query_iff]
      intro hp; exact hWt g (e.eval ρ) hp
  | _, _, .bind c k, ρ =>
      isQueryBoundP_bind_le' (wireEval_weighted_queryBound wt hInl hWt c ρ)
        (fun x _ => wireEval_weighted_queryBound wt hInl hWt k (.cons x ρ)) le_rfl
  | _, _, .ite b c d, ρ => by
      simp only [wireEval, Comp.queries]
      split
      · exact (wireEval_weighted_queryBound wt hInl hWt c ρ).mono (le_max_left _ _)
      · exact (wireEval_weighted_queryBound wt hInl hWt d ρ).mono (le_max_right _ _)
  | _, _, .caseOpt e n s, ρ => by
      simp only [wireEval, Comp.queries]
      rcases e.eval ρ with _ | x
      · exact (wireEval_weighted_queryBound wt hInl hWt n ρ).mono (le_max_left _ _)
      · exact (wireEval_weighted_queryBound wt hInl hWt s (.cons x ρ)).mono (le_max_right _ _)
  | _, _, .caseSum e l r, ρ => by
      simp only [wireEval, Comp.queries]
      rcases e.eval ρ with x | y
      · exact (wireEval_weighted_queryBound wt hInl hWt l (.cons x ρ)).mono (le_max_left _ _)
      · exact (wireEval_weighted_queryBound wt hInl hWt r (.cons y ρ)).mono (le_max_right _ _)
  | _, _, .iter n e body, ρ => by
      simp only [wireEval, Comp.queries]
      have hIt : ∀ m (a : _),
          IsQueryBoundP (iterM (fun a' => wireEval body (.cons a' ρ)) m a) P
            (m * body.queries wt (fun _ => 0)) := by
        intro m
        induction m with
        | zero => intro a; exact isQueryBoundP_pure _ _ _
        | succ m ihm =>
            intro a
            simp only [iterM, Nat.succ_mul]
            exact isQueryBoundP_bind_le'
              (wireEval_weighted_queryBound wt hInl hWt body (.cons a ρ))
              (fun a' _ => ihm a') (by omega)
      exact hIt n (e.eval ρ)
  | _, _, .findM K l p, ρ => by
      simp only [wireEval, Comp.queries]
      have hF : ∀ (xs : List _),
          IsQueryBoundP (findML (fun x => wireEval p (.cons x ρ)) xs) P
            (xs.length * p.queries wt (fun _ => 0)) := by
        intro xs
        induction xs with
        | nil => exact isQueryBoundP_pure _ _ _
        | cons x xs ih =>
            simp only [findML, List.length_cons, Nat.succ_mul]
            exact isQueryBoundP_bind_le'
              (wireEval_weighted_queryBound wt hInl hWt p (.cons x ρ))
              (fun b _ => by cases b <;> [exact ih; exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)])
              (by omega)
      exact (hF ((l.eval ρ).take K)).mono
        (Nat.mul_le_mul_right _ (List.length_take_le K (l.eval ρ)))
  | _, _, .anyM K l p, ρ => by
      simp only [wireEval, Comp.queries]
      have hF : ∀ (xs : List _),
          IsQueryBoundP (anyML (fun x => wireEval p (.cons x ρ)) xs) P
            (xs.length * p.queries wt (fun _ => 0)) := by
        intro xs
        induction xs with
        | nil => exact isQueryBoundP_pure _ _ _
        | cons x xs ih =>
            simp only [anyML, List.length_cons, Nat.succ_mul]
            exact isQueryBoundP_bind_le'
              (wireEval_weighted_queryBound wt hInl hWt p (.cons x ρ))
              (fun b _ => by cases b <;> [exact ih; exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)])
              (by omega)
      exact (hF ((l.eval ρ).take K)).mono
        (Nat.mul_le_mul_right _ (List.length_take_le K (l.eval ρ)))
  | _, _, .mapM K l f, ρ => by
      simp only [wireEval, Comp.queries]
      have hF : ∀ (xs : List _),
          IsQueryBoundP (mapML (fun x => wireEval f (.cons x ρ)) xs) P
            (xs.length * f.queries wt (fun _ => 0)) := by
        intro xs
        induction xs with
        | nil => exact isQueryBoundP_pure _ _ _
        | cons x xs ih =>
            simp only [mapML, List.length_cons, Nat.succ_mul]
            exact isQueryBoundP_bind_le'
              (wireEval_weighted_queryBound wt hInl hWt f (.cons x ρ))
              (fun y _ => isQueryBoundP_bind_le' ih
                (fun _ _ => isQueryBoundP_pure _ _ _) (Nat.add_zero _).le)
              (by omega)
      exact (hF ((l.eval ρ).take K)).mono
        (Nat.mul_le_mul_right _ (List.length_take_le K (l.eval ρ)))
  | _, _, .consumeFirstM K l p mk, ρ => by
      simp only [wireEval, Comp.queries]
      have hF : ∀ (xs : List _),
          IsQueryBoundP
            (consumeFirstML (fun x => wireEval p (.cons x ρ))
              (fun x => mk.eval (.cons x ρ)) xs) P
            (xs.length * p.queries wt (fun _ => 0)) := by
        intro xs
        induction xs with
        | nil => exact isQueryBoundP_pure _ _ _
        | cons x xs ih =>
            simp only [consumeFirstML, List.length_cons, Nat.succ_mul]
            exact isQueryBoundP_bind_le'
              (wireEval_weighted_queryBound wt hInl hWt p (.cons x ρ))
              (fun b _ => by
                cases b
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact isQueryBoundP_bind_le' ih
                    (fun _ _ => isQueryBoundP_pure _ _ _) (Nat.add_zero _).le
                · simp only [↓reduceIte]
                  exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _))
              (by omega)
      exact (hF ((l.eval ρ).take K)).mono
        (Nat.mul_le_mul_right _ (List.length_take_le K (l.eval ρ)))
  | _, _, .foldM K l z f, ρ => by
      simp only [wireEval, Comp.queries]
      have hF : ∀ (xs : List _) (acc : _),
          IsQueryBoundP (foldML (fun x b => wireEval f (.cons x (.cons b ρ))) acc xs) P
            (xs.length * f.queries wt (fun _ => 0)) := by
        intro xs
        induction xs with
        | nil => intro acc; exact isQueryBoundP_pure _ _ _
        | cons x xs ih =>
            intro acc
            simp only [foldML, List.length_cons, Nat.succ_mul]
            exact isQueryBoundP_bind_le'
              (wireEval_weighted_queryBound wt hInl hWt f (.cons x (.cons acc ρ)))
              (fun acc' _ => ih acc') (by omega)
      exact (hF ((l.eval ρ).take K) (z.eval ρ)).mono
        (Nat.mul_le_mul_right _ (List.length_take_le K (l.eval ρ)))

/-- Static weighted `IsQueryBoundP` on `wireRedR Rd (fun _ => oa) x` from `Rd.totalQueries`. -/
theorem wireRedR_weighted_queryBound {ιG ι : Type} {G : OracleSpec ιG} {T : OracleSpec ι}
    {J : Iface pqAtomicSig T} {Cd : ReductionDsl.GameCodec pqAtomicSig G}
    {rIn out : Ty pqAtomicSig}
    {P : (unifSpec + wireSpec J).Domain → Prop} [DecidablePred P]
    (wt : J.Tag → ℕ) (hInl : ∀ u, ¬P (.inl u))
    (hWt : ∀ g x, P (.inr ⟨g, x⟩) → 1 ≤ wt g)
    (Rd : CostedReduction pqAtomicOps J G Cd rIn .unit .bool out)
    (oa : OracleComp (unifSpec + G) Bool) (qFuel : ℕ)
    (hTot : IsQueryBoundP oa (fun q => q.isRight = true) qFuel)
    (x : rIn.denote) :
    IsQueryBoundP (wireRedR Rd (fun _ => oa) x) P (Rd.totalQueries wt (fun _ => 0) qFuel) := by
  have hLoop : ∀ (m : OracleComp (unifSpec + G) Bool) (N : ℕ),
      IsQueryBoundP m (fun q => q.isRight = true) N → ∀ s : Rd.σ.denote,
        IsQueryBoundP ((simulateQ (wireHandlerImpl Rd.handle) m).run s) P
          (N * Rd.handle.queries wt (fun _ => 0)) := by
    intro m
    induction m using OracleComp.inductionOn with
    | pure b =>
        intro N _ s
        simp only [simulateQ_pure, StateT.run_pure]
        exact isQueryBoundP_pure _ _ _
    | query_bind q mx ih =>
        intro N hN s
        rw [isQueryBoundP_query_bind_iff] at hN
        rcases q with u | t
        · have hrun : ((simulateQ (wireHandlerImpl Rd.handle)
              (liftM ((unifSpec + G).query (.inl u)) >>= mx)).run s) =
              (liftM ((unifSpec + wireSpec J).query (.inl u)) :
                OracleComp (unifSpec + wireSpec J) (unifSpec.Range u)) >>=
                fun v => (simulateQ (wireHandlerImpl Rd.handle) (mx v)).run s := by
            simp [wireHandlerImpl, StateT.run_bind, StateT.run_lift]
          rw [hrun, isQueryBoundP_query_bind_iff]
          have hf0 : ((Sum.inl u : (unifSpec + G).Domain).isRight) = false := rfl
          simp only [hf0, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hN
          simp only [hInl u, not_false_eq_true, true_or, ↓reduceIte, true_and]
          exact fun v => ih v N (hN v) s
        · have ht : ((Sum.inr t : (unifSpec + G).Domain).isRight = true) := rfl
          simp only [ht, not_true_eq_false, false_or, ↓reduceIte] at hN
          have hrun : ((simulateQ (wireHandlerImpl Rd.handle)
              (liftM ((unifSpec + G).query (.inr t)) >>= mx)).run s) =
              ((fun p => (Cd.rdec t p.1, p.2)) <$>
                wireEval Rd.handle (.cons s (.cons (Cd.qenc t) .nil))) >>=
                fun v => (simulateQ (wireHandlerImpl Rd.handle) (mx v.1)).run v.2 := by
            simp [wireHandlerImpl, StateT.run_bind, StateT.run_mk]
          rw [hrun]
          refine isQueryBoundP_bind_le'
            ((isQueryBoundP_map_iff' _ _ _).mpr
              (wireEval_weighted_queryBound wt hInl hWt Rd.handle _))
            (fun v _ => ih v.1 (N - 1) (hN.2 v.1) v.2) ?_
          have hPos := hN.1
          calc Rd.handle.queries wt (fun _ => 0) + (N - 1) * Rd.handle.queries wt (fun _ => 0)
            _ = (1 + (N - 1)) * Rd.handle.queries wt (fun _ => 0) := by ring
            _ = N * Rd.handle.queries wt (fun _ => 0) := by rw [Nat.add_sub_of_le hPos]
            _ ≤ N * Rd.handle.queries wt (fun _ => 0) := le_rfl
  unfold wireRedR wireRed CostedReduction.totalQueries
  exact isQueryBoundP_bind_le'
    (wireEval_weighted_queryBound wt hInl hWt Rd.init (.cons x .nil))
    (fun p _ => isQueryBoundP_bind_le'
      (hLoop oa qFuel hTot p.2)
      (fun r _ => wireEval_weighted_queryBound wt hInl hWt Rd.finish (.cons r.2 (.cons r.1 .nil)))
      le_rfl)
    (by omega)

/-- **`Ans`/`Q`/`R`-independent `wireRedR` query-cap bound for `Auth.ck` (`#7`):** parametric in
`kProg` (covers both `prfCk1KeyKindProgH S b` and `clampIn1 (prfCk1KeyKindProgH S b)`). -/
theorem au_ck_wireRedR_queryCaps {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 0 < w)
    (kProg : CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      (.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32)) .unit .bool .bool)
    (hQPrim : kProg.totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hTot : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (x : Bytes × Bytes) :
    ∀ j : Fin 1,
      IsQueryBoundP
        (wireRedR (reSampR (pqBaseSampFn w hw) (canonAuthPrimR tightWidths kProg))
          (fun _ => oa) x)
        (fun q => wirePred ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w hw))
          (primChalPreds j) q = true)
        (![primQueryBudget S b] j) := by
  intro j; fin_cases j
  let B_ws := pqAuthPrimWireSecW tightWidths
  let fp := pqBaseSampFn w hw
  let RdC := canonAuthPrimR tightWidths kProg
  have hTotEq : (reSampR fp RdC).totalQueries authPrimIfacePrimQueryWeight
      samplerZeroQueryWeight b.q_total =
      kProg.totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total := by
    have hw1 : ∀ t, authPrimIfacePrimQueryWeight (canonAuthPTag tightWidths t) =
        authPrimIfacePrimQueryWeight t := fun _ => rfl
    refine (totalQueries_reSampR fp RdC authPrimIfacePrimQueryWeight
      samplerZeroQueryWeight b.q_total).trans ?_
    show (canonAuthPrimC tightWidths kProg.init).queries
          authPrimIfacePrimQueryWeight samplerZeroQueryWeight +
        b.q_total * (canonAuthPrimC tightWidths kProg.handle).queries
          authPrimIfacePrimQueryWeight samplerZeroQueryWeight +
        (canonAuthPrimC tightWidths kProg.finish).queries
          authPrimIfacePrimQueryWeight samplerZeroQueryWeight = _
    rw [CanonComp.canonAuthPrimC_queries tightWidths hw1,
      CanonComp.canonAuthPrimC_queries tightWidths hw1,
      CanonComp.canonAuthPrimC_queries tightWidths hw1]
    rfl
  exact (wireRedR_weighted_queryBound
    (P := fun q => wirePred (B_ws.reSamp fp) (primChalPreds 0) q = true)
    authPrimIfacePrimQueryWeight
    (fun _ => by simp [wirePred]) (fun _ _ _ => le_rfl)
    (reSampR fp RdC) oa b.q_total hTot x).mono (hTotEq.le.trans hQPrim)

/-! ### Generic `QueriesLeave` helper for state-budgeted query caps (`mk` & `int` `j = 0`) -/

/-- Branch-sensitive query-budget tracker on `OracleComp spec α`: every execution path issues
`P`-queries within `rem`, reaching leaves `a` whose remaining budget `rem'` satisfies `Post a rem'`
(with `Post` upward-monotone in `rem'`). -/
@[expose] def QueriesLeave {ι : Type} {spec : OracleSpec ι} {α : Type}
    (P : ι → Bool) (Post : α → ℕ → Prop) (oa : OracleComp spec α) : ℕ → Prop :=
  OracleComp.construct
    (C := fun _ => ℕ → Prop)
    (fun a rem => Post a rem)
    (fun q _ r rem =>
      if P q then 1 ≤ rem ∧ ∀ u, r u (rem - 1)
      else ∀ u, r u rem)
    oa


private theorem chal_prim_queryBound_of_prog {S : Setup} {b : QueryBudget}
    {C : SignalPqxdh.Costed.ChallengerOracle} {ιW : Type} {W : OracleSpec.{0, 0} ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B_ws : WireSec W (SignalPqxdh.PrimBaseSpec + C.spec) (SignalPqxdh.Costed.pqAuthChalIface C))
    (pred1 : W.Domain → Bool)
    (hPred : ∀ (g : (SignalPqxdh.Costed.pqAuthChalIface C).Tag)
      (x : ((SignalPqxdh.Costed.pqAuthChalIface C).dom g).denote),
      pred1 (B_ws.toQ g x) = true →
      1 ≤ authChalIfacePrimQueryWeight (ChalTag := C.Tag) g)
    (canonC : ∀ {Γ t}, Comp pqAtomicOps (SignalPqxdh.Costed.pqAuthChalIface C) Γ t →
      Comp pqAtomicOps (SignalPqxdh.Costed.pqAuthChalIface C) Γ t)
    (hCanonQ : ∀ {Γ t} (c : Comp pqAtomicOps (SignalPqxdh.Costed.pqAuthChalIface C) Γ t),
      (canonC c).queries (authChalIfacePrimQueryWeight (ChalTag := C.Tag)) samplerZeroQueryWeight =
        c.queries (authChalIfacePrimQueryWeight (ChalTag := C.Tag)) samplerZeroQueryWeight)
    (fp : SampFn (SignalPqxdh.Costed.pqAuthChalIface C))
    (kProg : CostedReduction pqAtomicOps (SignalPqxdh.Costed.pqAuthChalIface C) (authSpec S) (authCodec S)
      .unit .unit .bool .bool)
    (hQPrim : kProg.totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hTot : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total) (u : Unit) :
    let canonR : CostedReduction pqAtomicOps (SignalPqxdh.Costed.pqAuthChalIface C) (authSpec S)
        (authCodec S) .unit .unit .bool .bool :=
      { σ := kProg.σ, init := canonC kProg.init, handle := canonC kProg.handle, finish := canonC kProg.finish }
    IsQueryBoundP
      (wireRedR (reSampR fp canonR) (fun _ => oa) u)
      (fun q => wirePred (B_ws.reSamp fp) pred1 q = true)
      (primQueryBudget S b) := by
  intro canonR
  have hTotEq : (reSampR fp canonR).totalQueries authChalIfacePrimQueryWeight (fun _ => 0) b.q_total =
      kProg.totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total := by
    have hSz : (fun _ : (reSampI (SignalPqxdh.Costed.pqAuthChalIface C) fp).smp.Samp => 0) =
        samplerZeroQueryWeight := rfl
    rw [hSz]
    refine (totalQueries_reSampR fp canonR authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total).trans ?_
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (hCanonQ kProg.init) (congrArg (b.q_total * ·) (hCanonQ kProg.handle)))
      (hCanonQ kProg.finish)
  exact (wireRedR_weighted_queryBound
    (P := fun q => wirePred (B_ws.reSamp fp) pred1 q = true)
    authChalIfacePrimQueryWeight (fun _ => by simp [wirePred])
    (fun g x h => hPred g x (by simpa [wirePred, WireSec.reSamp] using h))
    (reSampR fp canonR) oa b.q_total hTot u).mono (hTotEq.le.trans hQPrim)

/-- Generic `prim` (`j = 1`) `wireRedR` query bound for any `pqPrfMkIface` 1-stage reduction `kProg`. -/
theorem mk_prim_queryBound_of_prog {S : Setup} {b : QueryBudget} (fp : SampFn pqPrfMkIface)
    (kProg : CostedReduction pqAtomicOps pqPrfMkIface (authSpec S) (authCodec S) .unit .unit .bool .bool)
    (hQPrim : kProg.totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hTot : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total) (u : Unit) :
    IsQueryBoundP (wireRedR (reSampR fp (canonPrfMkR tightWidths kProg)) (fun _ => oa) u)
      (fun q => wirePred ((pqPrfMkWireSecW tightWidths).reSamp fp) (mkChalPreds 1) q = true)
      (primQueryBudget S b) :=
  chal_prim_queryBound_of_prog (pqPrfMkWireSecW tightWidths) (mkChalPreds 1)
    (fun g _ h => by rcases g with _ | _ <;> [exact le_rfl; simp [pqPrfMkWireSecW, mkChalPreds] at h])
    (canonPrfMkC tightWidths)
    (fun c => CanonComp.canonPrfMkC_queries tightWidths (ws := samplerZeroQueryWeight) (fun _ => rfl) (fun _ => rfl) c)
    fp kProg hQPrim oa hTot u


/-- Generic `prim` (`j = 1`) `wireRedR` query bound for any `pqPrfHmacIface` 1-stage reduction `kProg`. -/
theorem hm_prim_queryBound_of_prog {S : Setup} {b : QueryBudget} (fp : SampFn pqPrfHmacIface)
    (kProg : CostedReduction pqAtomicOps pqPrfHmacIface (authSpec S) (authCodec S) .unit .unit .bool .bool)
    (hQPrim : kProg.totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hTot : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total) (u : Unit) :
    IsQueryBoundP (wireRedR (reSampR fp (canonPrfHmacR tightWidths kProg)) (fun _ => oa) u)
      (fun q => wirePred ((pqPrfHmacWireSecW tightWidths).reSamp fp) (intChalPreds 1) q = true)
      (primQueryBudget S b) :=
  chal_prim_queryBound_of_prog (pqPrfHmacWireSecW tightWidths) (intChalPreds 1)
    (fun g _ h => by rcases g with _ | _ <;> [exact le_rfl; simp [pqPrfHmacWireSecW, intChalPreds] at h])
    (canonPrfHmacC tightWidths)
    (fun c => CanonComp.canonPrfHmacC_queries tightWidths (ws := samplerZeroQueryWeight) (fun _ => rfl) (fun _ => rfl) c)
    fp kProg hQPrim oa hTot u


end QueryCaps

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes
