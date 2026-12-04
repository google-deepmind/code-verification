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
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfCpaPrimBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost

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
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost (avlInsertAtPathC_queries
  avlSearchB192C_queries avlSearchPair32C_queries)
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
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfCpaPrimBoundsH (prfHmac1KeyKindProgH_q_prim
  prfMsgKeys1KeyKindProgH_q_prim)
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

private theorem queriesLeave_to_isQueryBoundP {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : ι → Bool} {Post : α → ℕ → Prop} {oa : OracleComp spec α} {rem : ℕ}
    (h : QueriesLeave P Post oa rem) :
    IsQueryBoundP oa (fun q => P q = true) rem := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind q mx ih =>
      simp only [QueriesLeave, construct_query_bind] at h
      rw [isQueryBoundP_query_bind_iff]
      by_cases hp : P q = true
      · simp only [hp, not_true_eq_false, false_or, ↓reduceIte] at h ⊢
        exact ⟨h.1, fun u => ih u (h.2 u)⟩
      · have hpf : P q = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at h ⊢
        exact fun u => ih u (h u)

private theorem queriesLeave_pure {ι : Type} {spec : OracleSpec ι} {α : Type}
    (P : ι → Bool) {Post : α → ℕ → Prop} {a : α} {rem : ℕ} (ha : Post a rem) :
    QueriesLeave P Post (pure a : OracleComp spec α) rem := ha

private theorem queriesLeave_inl_query_bind {ι : Type} {W : OracleSpec ι} {α : Type}
    {P : (unifSpec + W).Domain → Bool} {Post : α → ℕ → Prop}
    (u0 : ℕ) (mx : unifSpec.Range u0 → OracleComp (unifSpec + W) α) {rem : ℕ}
    (hpf : P (.inl u0) = false)
    (h : ∀ v, QueriesLeave P Post (mx v) rem) :
    QueriesLeave P Post
      ((liftM ((unifSpec + W).query (.inl u0)) :
        OracleComp (unifSpec + W) (unifSpec.Range u0)) >>= mx) rem := by
  change OracleComp.construct _ _ (liftM (OracleSpec.query (spec := unifSpec + W) (.inl u0)) >>= mx) rem
  rw [construct_query_bind]
  simp only [hpf, Bool.false_eq_true, ↓reduceIte]
  exact h

private theorem queriesLeave_bind {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : ι → Bool} {Mid : α → ℕ → Prop} {Post : β → ℕ → Prop}
    {oa : OracleComp spec α} {ob : α → OracleComp spec β} {rem : ℕ}
    (ha : QueriesLeave P Mid oa rem)
    (hb : ∀ a r, Mid a r → QueriesLeave P Post (ob a) r) :
    QueriesLeave P Post (oa >>= ob) rem := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a =>
      simp only [pure_bind]
      exact hb a rem ha
  | query_bind q mx ih =>
      simp only [QueriesLeave, construct_query_bind] at ha
      rw [bind_assoc]
      simp only [QueriesLeave, construct_query_bind]
      split_ifs at ha ⊢
      · exact ⟨ha.1, fun u => ih u (ha.2 u)⟩
      · exact fun u => ih u (ha u)

private theorem queriesLeave_map {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : ι → Bool} {Mid : α → ℕ → Prop} {Post : β → ℕ → Prop}
    (f : α → β) {oa : OracleComp spec α} {rem : ℕ}
    (ha : QueriesLeave P Mid oa rem)
    (hf : ∀ a r, Mid a r → Post (f a) r) :
    QueriesLeave P Post (f <$> oa) rem := by
  rw [map_eq_bind_pure_comp]
  exact queriesLeave_bind ha fun a r hm => hf a r hm

private theorem queriesLeave_of_zero {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : ι → Bool} {Post : α → ℕ → Prop} {oa : OracleComp spec α} {rem : ℕ}
    (h0 : IsQueryBoundP oa (fun q => P q = true) 0)
    (hSupp : ∀ a ∈ support oa, Post a rem) :
    QueriesLeave P Post oa rem := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact hSupp a (by simp)
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h0
      simp only [QueriesLeave, construct_query_bind]
      by_cases hp : P q = true
      · simp only [hp, not_true_eq_false, false_or, ↓reduceIte] at h0
        omega
      · have hpf : P q = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at h0 ⊢
        intro u
        exact ih u (h0 u) fun a ha =>
          hSupp a (by rw [mem_support_bind_iff]; exact ⟨u, by simp, ha⟩)

private theorem queriesLeave_of_bound {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : ι → Bool} {Post : α → ℕ → Prop} {oa : OracleComp spec α} {k rem : ℕ}
    (hk : IsQueryBoundP oa (fun q => P q = true) k) (hle : k ≤ rem)
    (hMono : ∀ a r₁ r₂, r₁ ≤ r₂ → Post a r₁ → Post a r₂)
    (hSupp : ∀ a ∈ support oa, Post a (rem - k)) :
    QueriesLeave P Post oa rem := by
  induction oa using OracleComp.inductionOn generalizing k rem with
  | pure a => exact hMono a (rem - k) rem (Nat.sub_le rem k) (hSupp a (by simp))
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hk
      simp only [QueriesLeave, construct_query_bind]
      by_cases hp : P q = true
      · simp only [hp, not_true_eq_false, false_or, ↓reduceIte] at hk ⊢
        refine ⟨by omega, fun u => ih u (hk.2 u) (by omega) fun a ha => ?_⟩
        have hsub : rem - 1 - (k - 1) = rem - k := by have := hk.1; omega
        rw [hsub]
        exact hSupp a (by rw [mem_support_bind_iff]; exact ⟨u, by simp, ha⟩)
      · have hpf : P q = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hk ⊢
        intro u
        exact ih u (hk u) hle fun a ha =>
          hSupp a (by rw [mem_support_bind_iff]; exact ⟨u, by simp, ha⟩)

attribute [local irreducible] QueriesLeave

private theorem queriesLeave_to_isQueryBoundP' {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P Q : ι → Bool} {Post : α → ℕ → Prop} {oa : OracleComp spec α} {rem : ℕ}
    (hQP : ∀ q, Q q = true → P q = true) (h : QueriesLeave P Post oa rem) :
    IsQueryBoundP oa (fun q => Q q = true) rem :=
  isQueryBoundP_mono_pred _ hQP (queriesLeave_to_isQueryBoundP h)

private theorem queriesLeave_bind3 {ι : Type} {spec : OracleSpec ι} {α β γ : Type}
    {P : ι → Bool} {Mid₁ : α → ℕ → Prop} {Mid₂ : β → ℕ → Prop} {Post : γ → ℕ → Prop}
    {m₁ : OracleComp spec α} {m₂ : α → OracleComp spec β} {m₃ : β → OracleComp spec γ} {rem : ℕ}
    (h₁ : QueriesLeave P Mid₁ m₁ rem)
    (h₂ : ∀ a r, Mid₁ a r → QueriesLeave P Mid₂ (m₂ a) r)
    (h₃ : ∀ b r, Mid₂ b r → QueriesLeave P Post (m₃ b) r) :
    QueriesLeave P Post (m₁ >>= fun a => m₂ a >>= fun b => m₃ b) rem :=
  queriesLeave_bind h₁ fun a r hr => queriesLeave_bind (h₂ a r hr) h₃

private theorem shadowPost_queriesLeave_zero {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {f : SampFn I}
    (P : (unifSpec + wireSpec (reSampI I f)).Domain → Bool)
    (wt : (reSampI I f).Tag → ℕ)
    (hInl : ∀ u0, ¬(P (.inl u0) = true))
    (hWt : ∀ g x, P (.inr ⟨g, x⟩) = true → 1 ≤ wt g)
    {t a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (postC : Comp pqAtomicOps (reSampI I f) (t :: a :: σR :: Γ) (.prod r σR))
    (hq0 : postC.queries wt (fun _ => 0) = 0)
    (ρ : Env (t :: a :: σR :: Γ)) (shV : sh.denote) (rem : ℕ)
    {Post : (r.denote × (σR.denote × sh.denote)) → ℕ → Prop}
    (hSupp : ∀ q0 ∈ support (wireEval postC ρ), Post (q0.1, (q0.2, shV)) rem) :
    QueriesLeave P Post
      (wireEval postC ρ >>= fun (q0 : r.denote × σR.denote) => pure (q0.1, (q0.2, shV))) rem := by
  refine queriesLeave_of_zero ?_ ?_
  · exact isQueryBoundP_bind_le'
      ((wireEval_weighted_queryBound (P := fun q => P q = true) wt hInl hWt postC ρ).mono hq0.le)
      (fun _ _ => isQueryBoundP_pure _ _ 0) (Nat.add_zero 0).le
  · intro p hp
    rw [mem_support_bind_iff] at hp
    obtain ⟨q0, hq0', hp⟩ := hp
    simp only [support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact hSupp q0 hq0'

private theorem comp_queriesLeave_of_zero {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T}
    (P : (unifSpec + wireSpec I).Domain → Bool)
    (wt : I.Tag → ℕ)
    (hInl : ∀ u0, ¬(P (.inl u0) = true))
    (hWt : ∀ g x, P (.inr ⟨g, x⟩) = true → 1 ≤ wt g)
    {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ τ)
    (hq0 : c.queries wt (fun _ => 0) = 0)
    (ρ : Env Γ) (rem : ℕ)
    {Post : τ.denote → ℕ → Prop}
    (hSupp : ∀ p ∈ support (wireEval c ρ), Post p rem) :
    QueriesLeave P Post (wireEval c ρ) rem :=
  queriesLeave_of_zero
    ((wireEval_weighted_queryBound (P := fun q => P q = true) wt hInl hWt c ρ).mono hq0.le)
    hSupp

/-! ### `au_mk_queryCaps` (`#8`, `Auth.mk`) -/

private abbrev wtMkPrf : AuthPTag ⊕ ℕ+ → ℕ
  | .inl _ => 0
  | .inr _ => 1

private theorem env_get_zero {S₀ : Sig} {Γ : List (Ty S₀)} {t : Ty S₀}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

private theorem env_get_succ {S₀ : Sig} {Γ : List (Ty S₀)} {t u : Ty S₀}
    (x : u.denote) (ρ : Env Γ) (v : Var Γ t) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

private theorem wireEval_compRename {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ Δ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp O I Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    wireEval (compRename ξ c) ρ' = wireEval c ρ := by
  induction c generalizing Δ with
  | ret e => simp [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
  | bind c k ihc ihk =>
    simp only [compRename, wireEval, ihc ξ ρ ρ' hρ]
    congr 1; ext x
    refine ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') ?_
    intro a v; cases v <;> simp [liftRen, Env.get, hρ]
  | ite b c d ihc ihd =>
    simp [compRename, wireEval, exprRename_eval b ξ ρ ρ' hρ, ihc ξ ρ ρ' hρ, ihd ξ ρ ρ' hρ]
  | caseOpt e n s ihn ihs =>
    simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | none => exact ihn ξ ρ ρ' hρ
    | some x =>
      refine ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') ?_
      intro a v; cases v <;> simp [liftRen, Env.get, hρ]
  | caseSum e l r ihl ihr =>
    simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | inl x =>
      refine ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') ?_
      intro a v; cases v <;> simp [liftRen, Env.get, hρ]
    | inr y =>
      refine ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') ?_
      intro a v; cases v <;> simp [liftRen, Env.get, hρ]
  | sample s e => dsimp [compRename, wireEval]; rw [exprRename_eval e ξ ρ ρ' hρ]
  | query g e => dsimp [compRename, wireEval]; rw [exprRename_eval e ξ ρ ρ' hρ]
  | iter n e body ihb =>
    simp only [compRename, wireEval, exprRename_eval e ξ ρ ρ' hρ]
    congr 1; ext x
    refine ihb (liftRen ξ) (.cons x ρ) (.cons x ρ') ?_
    intro a v; cases v <;> simp [liftRen, Env.get, hρ]
  | findM K l p ihp =>
    simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ]
    congr 1; ext x
    refine ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') ?_
    intro a v; cases v <;> simp [liftRen, Env.get, hρ]
  | anyM K l p ihp =>
    simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ]
    congr 1; ext x
    refine ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') ?_
    intro a v; cases v <;> simp [liftRen, Env.get, hρ]
  | mapM K l f ihf =>
    simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ]
    congr 1; ext x
    refine ihf (liftRen ξ) (.cons x ρ) (.cons x ρ') ?_
    intro a v; cases v <;> simp [liftRen, Env.get, hρ]
  | consumeFirstM K l p mk ihp =>
    simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ]
    congr 1
    · ext x
      refine ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') ?_
      intro a v; cases v <;> simp [liftRen, Env.get, hρ]
    · ext x
      refine exprRename_eval mk (liftRen ξ) (.cons x ρ) (.cons x ρ') ?_
      intro a v; cases v <;> simp [liftRen, Env.get, hρ]
  | foldM K l z f ihf =>
    simp only [compRename, wireEval, exprRename_eval l ξ ρ ρ' hρ, exprRename_eval z ξ ρ ρ' hρ]
    congr 1; ext x acc
    refine ihf (liftRen (liftRen ξ)) (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ')) ?_
    intro a v; cases v with
    | zero => rfl
    | succ v => cases v <;> simp [liftRen, Env.get, hρ]

private theorem wireEval_swapShadowRen {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {a σR σH : Ty S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp O I (a :: σR :: Γ) t) (sR : σR.denote) (x : a.denote) (sH : σH.denote) (ρ : Env Γ) :
    wireEval (compRename
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.swapShadowRen c)
      (.cons sR (.cons x (.cons sH ρ))) =
      wireEval c (.cons x (.cons sR ρ)) :=
  wireEval_compRename c _ _ _ fun v => by
    cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ _ => rfl

private theorem wireEval_skipShadowRen {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {σR σH : Ty S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp O I (σR :: Γ) t) (sR : σR.denote) (sH : σH.denote) (ρ : Env Γ) :
    wireEval (compRename
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.skipShadowRen c)
      (.cons sR (.cons sH ρ)) =
      wireEval c (.cons sR ρ) :=
  wireEval_compRename c _ _ _ fun v => by
    cases v with
    | zero => rfl
    | succ _ => rfl

private theorem wireEval_shPreRen {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {a σR sh σH : Ty S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp O I (a :: σR :: sh :: Γ) t)
    (shV : sh.denote) (sR : σR.denote) (x : a.denote) (sH : σH.denote) (ρ : Env Γ) :
    wireEval (compRename
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shPreRen c)
      (.cons shV (.cons sR (.cons x (.cons sH ρ)))) =
      wireEval c (.cons x (.cons sR (.cons shV ρ))) :=
  wireEval_compRename c _ _ _ fun v => by
    cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ _ => rfl

private theorem wireEval_shPostRen {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {u a σR p sh σH : Ty S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp O I (u :: a :: σR :: Γ) t)
    (uV : u.denote) (pV : p.denote) (shV : sh.denote) (sR : σR.denote) (x : a.denote)
    (sH : σH.denote) (ρ : Env Γ) :
    wireEval (compRename
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shPostRen c)
      (.cons uV (.cons pV (.cons shV (.cons sR (.cons x (.cons sH ρ)))))) =
      wireEval c (.cons uV (.cons x (.cons sR ρ))) :=
  wireEval_compRename c _ _ _ fun v => by
    cases v with
    | zero => rfl
    | succ v => cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ _ => rfl

private theorem wireEval_dropShadow0 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I [a] t) (x : a.denote) (ρ : Env Γ) :
    wireEval (compRename dropShadow0 c) (.cons x ρ) = wireEval c (.cons x .nil) :=
  wireEval_compRename c _ _ _ fun v => by
    cases v with
    | zero => rfl
    | succ w => nomatch w

private theorem wireEval_dropShadow1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {s : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I (s :: Γ) t) (x : s.denote) (y : (Ty.prod s roBothAvlTy).denote)
    (ρ : Env Γ) :
    wireEval (compRename dropShadow1 c) (.cons x (.cons y ρ)) = wireEval c (.cons x ρ) :=
  wireEval_compRename c _ _ _ fun v => by
    cases v with
    | zero => rfl
    | succ _ => rfl

local macro "dsimp_eval" : tactic =>
  `(tactic| dsimp only [mapExpr, embedVar, Expr.eval, env_get_zero, env_get_succ,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk])

local macro "dsimp_eval_at" h:ident : tactic =>
  `(tactic| dsimp only [mapExpr, embedVar, Expr.eval, env_get_zero, env_get_succ,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk] at $h:ident)

private theorem reSampC_queries_wtPrf {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (wt : I.Tag → ℕ) (f : SampFn I) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) :
    (reSampC f c).queries (I := reSampI I f) wt (fun _ => 0) = c.queries wt (fun _ => 0) :=
  queries_reSampC (f := f) wt (fun _ => 0) c

private theorem canonPrfMkC_queries_wtMkPrf (W : CanonWidths)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) :
    (canonPrfMkC W c).queries wtMkPrf (fun _ => 0) = c.queries wtMkPrf (fun _ => 0) :=
  CanonComp.canonPrfMkC_queries W (fun _ => rfl) (fun _ => rfl) c

private theorem mapComp_liftPrim_wtPrf_zero {C : SignalPqxdh.LegacyCosted.ChallengerOracle}
    {I₁ : Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface (SignalPqxdh.PrimBaseSpec + C.spec)}
    (tl : Computational.Proofs.SignalPqxdh.AtomicLift.TagLift
      (SignalPqxdh.LegacyCosted.pqChalIface C) I₁)
    (wt : I₁.toIface.Tag → ℕ)
    (hQ : ∀ {Γ'} (g : SignalPqxdh.LegacyCosted.PTag) (e : Expr pqAtomicOps Γ' (embedTy g.dom)),
      (tl.mapQuery (Sum.inl g) e).queries (I := I₁.toIface) wt (fun _ => 0) = 0)
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t) :
    (mapComp tl (SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp (C := C) c)).queries
      (I := I₁.toIface) wt (fun _ => 0) = 0 := by
  induction c with
  | ret _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp [SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, mapComp, Comp.queries, ih1, ih2]
  | sample s _ =>
      dsimp only [SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, mapComp, mapSampCast]
      cases s <;> rfl
  | query g e => exact hQ g (mapExpr e)
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp [SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, mapComp, Comp.queries, ih]

private theorem mapComp_tlAuthPrim_wtMkPrf_zero {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (mapComp tlPrfMk (SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp c)).queries
      wtMkPrf (fun _ => 0) = 0 :=
  mapComp_liftPrim_wtPrf_zero tlPrfMk wtMkPrf (fun g _ => by cases g <;> rfl) c

private theorem mapComp_tlPrfHmac_liftPrim_wtHmPrf_zero {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (mapComp tlPrfHmac (SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp c)).queries
      wtMkPrf (fun _ => 0) = 0 :=
  mapComp_liftPrim_wtPrf_zero tlPrfHmac wtMkPrf (fun g _ => by cases g <;> rfl) c

private theorem castPB_exprRename {a b : ℕ+} (h : a = b) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t) (e : Expr pqAtomicOps Δ₁ (CanonComp.PBT a)) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.castPB h e) =
      CanonComp.castPB h (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  cases h; rfl

private theorem widenPBE_exprRename (k M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t) (e : Expr pqAtomicOps Δ₁ (CanonComp.PBT k)) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenPBE k M e) =
      CanonComp.widenPBE k M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenPBE
  split_ifs with h hlt
  · exact castPB_exprRename h ξ e
  · exact castPB_exprRename (CanonComp.k_add_pnatSub hlt) ξ _
  · rfl

private theorem widenSigDom_exprRename (m M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : Expr pqAtomicOps Δ₁ (.prod (CanonComp.PBT 32) (.prod (CanonComp.PBT m) (CanonComp.PBT 64)))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenSigDom m M e) =
      CanonComp.widenSigDom m M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenSigDom
  split_ifs with h
  · cases h; rfl
  · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
    rw [widenPBE_exprRename]; rfl

private theorem widenSpqrRecvDom_exprRename (c M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : Expr pqAtomicOps Δ₁ (.prod (CanonComp.PBT 32) (CanonComp.PBT c))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenSpqrRecvDom c M e) =
      CanonComp.widenSpqrRecvDom c M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenSpqrRecvDom
  split_ifs with h
  · cases h; rfl
  · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
    rw [widenPBE_exprRename]; rfl

private theorem widenDmkDom_exprRename (s M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : Expr pqAtomicOps Δ₁ (.prod (CanonComp.PBT 32) (.opt (CanonComp.PBT s)))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenDmkDom s M e) =
      CanonComp.widenDmkDom s M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenDmkDom
  split_ifs with h
  · cases h; rfl
  · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
    rw [widenPBE_exprRename]; rfl

private theorem widenAeadDom_exprRename (a b A B : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : Expr pqAtomicOps Δ₁
      (.prod SignalPqxdh.Costed.msgKeysT (.prod (CanonComp.PBT a) (CanonComp.PBT b)))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenAeadDom a b A B e) =
      CanonComp.widenAeadDom a b A B (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenAeadDom
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
    rw [widenPBE_exprRename, widenPBE_exprRename]; rfl

private theorem canonSaltE_exprRename (s M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t) (e : Expr pqAtomicOps Δ₁ (.opt (CanonComp.PBT s))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.canonSaltE s M e) =
      CanonComp.canonSaltE s M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  dsimp only [CanonComp.canonSaltE, Computational.Proofs.SignalPqxdh.AtomicLift.exprRename]
  rw [widenPBE_exprRename, widenPBE_exprRename]
  rfl

private theorem reSampC_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c0 : Comp pqAtomicOps I Δ₁ τ) :
    reSampC f (compRename ξ c0) = compRename ξ (reSampC f c0) := by
  induction c0 generalizing Δ₂ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => exact congrArg₂ Comp.bind (ih1 _) (ih2 _)
  | ite _ _ _ ih1 ih2 => exact congrArg₂ (Comp.ite _) (ih1 _) (ih2 _)
  | caseOpt _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseOpt _) (ih1 _) (ih2 _)
  | caseSum _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseSum _) (ih1 _) (ih2 _)
  | iter n _ _ ih => exact congrArg (Comp.iter n _) (ih _)
  | findM K _ _ ih => exact congrArg (Comp.findM K _) (ih _)
  | anyM K _ _ ih => exact congrArg (Comp.anyM K _) (ih _)
  | mapM K _ _ ih => exact congrArg (Comp.mapM K _) (ih _)
  | consumeFirstM K _ _ _ ih => exact congrArg (fun q => Comp.consumeFirstM K _ q _) (ih _)
  | foldM K _ _ _ ih => exact congrArg (Comp.foldM K _ _) (ih _)

private theorem canonAuthPTagQuery_chal_compRename (C : SignalPqxdh.Costed.ChallengerOracle)
    (W : CanonWidths) {Δ₁ Δ₂ : List (Ty pqAtomicSig)} (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (t0 : AuthPTag) (e : Expr pqAtomicOps Δ₁ t0.dom) :
    CanonComp.canonAuthPTagQuery W
      (fun t' e' => Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C) (Sum.inl t') e')
      t0 (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) =
    compRename ξ (CanonComp.canonAuthPTagQuery W
      (fun t' e' => Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C) (Sum.inl t') e')
      t0 e) := by
  rcases t0 with t1 | t1
  · cases t1 with
    | sigSign m =>
        exact congrArg (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
          (Sum.inl (.inl (.sigSign W.sig)))) (widenSigDom_exprRename m W.sig ξ e).symm
    | sigVerify m =>
        exact congrArg (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
          (Sum.inl (.inl (.sigVerify W.sig)))) (widenSigDom_exprRename m W.sig ξ e).symm
    | hkdfDerive96 m =>
        exact congrArg (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
          (Sum.inl (.inl (.hkdfDerive96 W.hkdf)))) (widenPBE_exprRename m W.hkdf ξ e).symm
    | _ => rfl
  · cases t1 with
    | rootCreateChain | chainKdfSeed | chainKdfNext => rfl
    | spqrInitSend p c =>
        dsimp only [CanonComp.canonAuthPTagQuery]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; rfl
        · refine congrArg
            (Comp.bind (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
              (Sum.inl (.inr (.spqrInitSend W.spqrP W.spqrC))) _))
            (congrArg Comp.ret ?_)
          dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
          rw [widenPBE_exprRename, widenPBE_exprRename]; rfl
    | spqrInitRecv p c =>
        dsimp only [CanonComp.canonAuthPTagQuery]
        split_ifs with hp
        · subst hp
          exact congrArg (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
            (Sum.inl (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))))
            (widenSpqrRecvDom_exprRename c W.spqrRecvC ξ e).symm
        · refine congrArg₂ Comp.bind
            (congrArg (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
              (Sum.inl (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))))
              (widenSpqrRecvDom_exprRename c W.spqrRecvC ξ e).symm)
            (congrArg Comp.ret ?_)
          dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
          rw [widenPBE_exprRename]; rfl
    | deriveMsgKeys s =>
        exact congrArg (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
          (Sum.inl (.inr (.deriveMsgKeys W.dmk)))) (widenDmkDom_exprRename s W.dmk ξ e).symm
    | aeadEnc a m c =>
        dsimp only [CanonComp.canonAuthPTagQuery]
        split_ifs with hc
        · subst hc
          exact congrArg (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
            (Sum.inl (.inr (.aeadEnc W.encA W.encM W.encC))))
            (widenAeadDom_exprRename a m W.encA W.encM ξ e).symm
        · refine congrArg₂ Comp.bind
            (congrArg (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
              (Sum.inl (.inr (.aeadEnc W.encA W.encM W.encC))))
              (widenAeadDom_exprRename a m W.encA W.encM ξ e).symm)
            (congrArg Comp.ret ?_)
          rw [widenPBE_exprRename]; rfl
    | aeadDec a c m =>
        dsimp only [CanonComp.canonAuthPTagQuery]
        split_ifs with hm
        · subst hm
          exact congrArg (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
            (Sum.inl (.inr (.aeadDec W.decA W.decC W.decM))))
            (widenAeadDom_exprRename a c W.decA W.decC ξ e).symm
        · refine congrArg₂ Comp.bind
            (congrArg (Comp.query (I := SignalPqxdh.Costed.pqAuthChalIface C)
              (Sum.inl (.inr (.aeadDec W.decA W.decC W.decM))))
              (widenAeadDom_exprRename a c W.decA W.decC ξ e).symm)
            (congrArg Comp.ret ?_)
          dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, liftRen]
          rw [widenPBE_exprRename]; rfl

private theorem mapQueryComp_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Δ₁ Δ₂ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a)
      (g : I.Tag) (e : Expr pqAtomicOps Δ₁ (I.dom g)),
      fQ g (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) = compRename ξ (fQ g e))
    {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c0 : Comp pqAtomicOps I Δ₁ τ) :
    mapQueryComp @fQ (compRename ξ c0) = compRename ξ (mapQueryComp @fQ c0) := by
  induction c0 generalizing Δ₂ with
  | ret _ | sample _ _ => rfl
  | query g e => exact hfQ ξ g e
  | bind _ _ ih1 ih2 => exact congrArg₂ Comp.bind (ih1 _) (ih2 _)
  | ite _ _ _ ih1 ih2 => exact congrArg₂ (Comp.ite _) (ih1 _) (ih2 _)
  | caseOpt _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseOpt _) (ih1 _) (ih2 _)
  | caseSum _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseSum _) (ih1 _) (ih2 _)
  | iter n _ _ ih => exact congrArg (Comp.iter n _) (ih _)
  | findM K _ _ ih => exact congrArg (Comp.findM K _) (ih _)
  | anyM K _ _ ih => exact congrArg (Comp.anyM K _) (ih _)
  | mapM K _ _ ih => exact congrArg (Comp.mapM K _) (ih _)
  | consumeFirstM K _ _ _ ih => exact congrArg (fun q => Comp.consumeFirstM K _ q _) (ih _)
  | foldM K _ _ _ ih => exact congrArg (Comp.foldM K _ _) (ih _)

private theorem reSampC_mapQ_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Δ₁ Δ₂ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a)
      (g : I.Tag) (e : Expr pqAtomicOps Δ₁ (I.dom g)),
      fQ g (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) = compRename ξ (fQ g e))
    (f : SampFn I) {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c0 : Comp pqAtomicOps I Δ₁ τ) :
    reSampC f (mapQueryComp @fQ (compRename ξ c0)) =
      compRename ξ (reSampC f (mapQueryComp @fQ c0)) :=
  (congrArg (reSampC f) (mapQueryComp_compRename @fQ hfQ ξ c0)).trans
    (reSampC_compRename f ξ (mapQueryComp @fQ c0))

private theorem canonPrfMkQ_compRename {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (g : pqPrfMkIface.Tag) (e : Expr pqAtomicOps Δ₁ (pqPrfMkIface.dom g)) :
    CanonComp.canonPrfMkQuery tightWidths g (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) =
      compRename ξ (CanonComp.canonPrfMkQuery tightWidths g e) := by
  rcases g with t0 | s0
  · exact canonAuthPTagQuery_chal_compRename SignalPqxdh.Costed.msgKeyPrfOracle tightWidths ξ t0 e
  · exact congrArg (Comp.query (I := pqPrfMkIface) (Sum.inr tightWidths.prfMk))
      (canonSaltE_exprRename s0 tightWidths.prfMk ξ e).symm

private theorem canonPrfHmacQ_compRename {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (g : pqPrfHmacIface.Tag) (e : Expr pqAtomicOps Δ₁ (pqPrfHmacIface.dom g)) :
    CanonComp.canonPrfHmacQuery tightWidths g (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) =
      compRename ξ (CanonComp.canonPrfHmacQuery tightWidths g e) := by
  rcases g with t0 | m0
  · exact canonAuthPTagQuery_chal_compRename SignalPqxdh.Costed.hmacPrfOracle tightWidths ξ t0 e
  · exact congrArg (Comp.query (I := pqPrfHmacIface) (Sum.inr tightWidths.hmac))
      (widenPBE_exprRename m0 tightWidths.hmac ξ e).symm

private theorem wireEval_mapQ_shadowFstC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Δ₁ Δ₂ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a)
      (g : I.Tag) (e : Expr pqAtomicOps Δ₁ (I.dom g)),
      fQ g (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) = compRename ξ (fQ g e))
    (f : SampFn I) {σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps I (σR :: Γ) r) (st : (Ty.prod σR sh).denote) (ρ : Env Γ) :
    wireEval (reSampC f (mapQueryComp @fQ (shadowFstC c))) (.cons st ρ) =
      wireEval (reSampC f (mapQueryComp @fQ c)) (.cons st.1 ρ) := by
  dsimp only [shadowFstC, mapQueryComp, reSampC, wireEval, Expr.eval, env_get_zero]
  simp only [pure_bind]
  exact (congrArg (fun k => wireEval k (.cons st.1 (.cons st ρ)))
    (reSampC_mapQ_compRename @fQ hfQ f _ c)).trans
    (wireEval_skipShadowRen (reSampC f (mapQueryComp @fQ c)) st.1 st ρ)

private theorem wireEval_mapQ_dropShadow1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Δ₁ Δ₂ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a)
      (g : I.Tag) (e : Expr pqAtomicOps Δ₁ (I.dom g)),
      fQ g (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) = compRename ξ (fQ g e))
    (f : SampFn I) {s : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I (s :: Γ) t) (x : s.denote) (y : (Ty.prod s roBothAvlTy).denote) (ρ : Env Γ) :
    wireEval (reSampC f (mapQueryComp @fQ (compRename dropShadow1 c))) (.cons x (.cons y ρ)) =
      wireEval (reSampC f (mapQueryComp @fQ c)) (.cons x ρ) :=
  (congrArg (fun k => wireEval k (.cons x (.cons y ρ)))
    (reSampC_mapQ_compRename @fQ hfQ f (@dropShadow1 s Γ) c)).trans
    (wireEval_dropShadow1 (reSampC f (mapQueryComp @fQ c)) x y ρ)

private theorem wireEval_mapQ_shadowArmC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Δ₁ Δ₂ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a)
      (g : I.Tag) (e : Expr pqAtomicOps Δ₁ (I.dom g)),
      fQ g (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) = compRename ξ (fQ g e))
    (f : SampFn I) {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR))
    (xv : a.denote) (st : (Ty.prod σR sh).denote) (ρ : Env Γ) :
    wireEval (reSampC f (mapQueryComp @fQ (shadowArmC arm))) (.cons xv (.cons st ρ)) =
      (wireEval (reSampC f (mapQueryComp @fQ arm)) (.cons xv (.cons st.1 ρ)) >>=
        fun (r0 : r.denote × σR.denote) => pure (r0.1, (r0.2, st.2))) := by
  dsimp only [shadowArmC, mapQueryComp, reSampC, wireEval, Expr.eval, env_get_zero, env_get_succ]
  simp only [pure_bind]
  exact congrArg (fun m => m >>= fun (r0 : r.denote × σR.denote) => pure (r0.1, (r0.2, st.2)))
    ((congrArg (fun k => wireEval k (.cons st.1 (.cons xv (.cons st ρ))))
      (reSampC_mapQ_compRename @fQ hfQ f _ arm)).trans
      (wireEval_swapShadowRen (reSampC f (mapQueryComp @fQ arm)) st.1 xv st ρ))

private theorem wireEval_mapQ_shadowBindC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Δ₁ Δ₂ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a)
      (g : I.Tag) (e : Expr pqAtomicOps Δ₁ (I.dom g)),
      fQ g (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) = compRename ξ (fQ g e))
    (f : SampFn I) {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR))
    (xv : a.denote) (st : (Ty.prod σR sh).denote) (ρ : Env Γ) :
    wireEval (reSampC f (mapQueryComp @fQ (shadowBindC pre post))) (.cons xv (.cons st ρ)) =
      (wireEval (reSampC f (mapQueryComp @fQ pre)) (.cons xv (.cons st.1 (.cons st.2 ρ))) >>=
        fun (p : t.denote × sh.denote) =>
          wireEval (reSampC f (mapQueryComp @fQ post)) (.cons p.1 (.cons xv (.cons st.1 ρ))) >>=
            fun (q0 : r.denote × σR.denote) => pure (q0.1, (q0.2, p.2))) := by
  dsimp only [shadowBindC, mapQueryComp, reSampC, wireEval, Expr.eval, env_get_zero, env_get_succ]
  simp only [pure_bind]
  have hPre := (congrArg (fun k => wireEval k (.cons st.2 (.cons st.1 (.cons xv (.cons st ρ)))))
    (reSampC_mapQ_compRename @fQ hfQ f _ pre)).trans
    (wireEval_shPreRen (reSampC f (mapQueryComp @fQ pre)) st.2 st.1 xv st ρ)
  refine (congrArg (fun m => m >>= _) hPre).trans ?_
  congr 1; ext p
  exact congrArg (fun m => m >>= fun (q0 : r.denote × σR.denote) => pure (q0.1, (q0.2, p.2)))
    ((congrArg (fun k => wireEval k (.cons p.1 (.cons p (.cons st.2 (.cons st.1 (.cons xv (.cons st ρ)))))))
      (reSampC_mapQ_compRename @fQ hfQ f _ post)).trans
      (wireEval_shPostRen (reSampC f (mapQueryComp @fQ post)) p.1 p st.2 st.1 xv st ρ))

private theorem wireEval_mapQ_lift1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Δ₁ Δ₂ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a)
      (g : I.Tag) (e : Expr pqAtomicOps Δ₁ (I.dom g)),
      fQ g (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) = compRename ξ (fQ g e))
    (f : SampFn I) {a r : Ty pqAtomicSig} (c : Comp pqAtomicOps I [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ a) (ρ : Env Γ) :
    wireEval (reSampC f (mapQueryComp @fQ (.bind (.ret e) (compRename dropShadow0 c)))) ρ =
      wireEval (reSampC f (mapQueryComp @fQ c)) (.cons (e.eval ρ) .nil) := by
  dsimp only [mapQueryComp, reSampC, wireEval]; simp only [pure_bind]
  exact (congrArg (fun k => wireEval k (.cons (e.eval ρ) ρ))
    (reSampC_mapQ_compRename @fQ hfQ f (@dropShadow0 a Γ) c)).trans
    (wireEval_dropShadow0 (reSampC f (mapQueryComp @fQ c)) (e.eval ρ) ρ)

private theorem authQenc_inl4_kind0 {S : Setup} {t0 : AuthQuery S}
    {x : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authSendQAtomicTy.denote}
    (h : (authCodec S).qenc t0 = .inr (.inr (.inr (.inr (.inl x))))) :
    isGameKind (authGame S) 0 (.inr t0) = true := by (cases t0 <;> cases h); rfl

private theorem authQenc_inl5_kind0 {S : Setup} {t0 : AuthQuery S}
    {x : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authSendQAtomicTy.denote}
    (h : (authCodec S).qenc t0 = .inr (.inr (.inr (.inr (.inr (.inl x)))))) :
    isGameKind (authGame S) 0 (.inr t0) = true := by (cases t0 <;> cases h); rfl

private theorem authQenc_inl6_recv {S : Setup} {t0 : AuthQuery S}
    {x : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRecvQAtomicTy.denote}
    (h : (authCodec S).qenc t0 = .inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) :
    SignalPqxdh.isAuthRecvQuery (.inr t0) := by (cases t0 <;> cases h); trivial

private theorem authQenc_inl7_recv {S : Setup} {t0 : AuthQuery S}
    {x : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRecvQAtomicTy.denote}
    (h : (authCodec S).qenc t0 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) :
    SignalPqxdh.isAuthRecvQuery (.inr t0) := by (cases t0 <;> cases h); trivial

private noncomputable def dispatchMapQMatch {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (f : SampFn I) {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} (ρ : Env Γ)
    (a0 a1 : Comp pqAtomicOps I (.nat :: Γ) out)
    (a2 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (a3 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a4 a5 : Comp pqAtomicOps I (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authSendQAtomicTy :: Γ) out)
    (a6 a7 : Comp pqAtomicOps I (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRecvQAtomicTy :: Γ) out)
    (a8 : Comp pqAtomicOps I (ReductionDsl.PB 192 :: Γ) out)
    (a9 : Comp pqAtomicOps I (.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32) :: Γ) out)
    (a10 : Comp pqAtomicOps I (.unit :: Γ) out)
    (a11 : Comp pqAtomicOps I (ReductionDsl.PB 32 :: Γ) out)
    (qv : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy.denote) :
    OracleComp (unifSpec + wireSpec (reSampI I f)) out.denote :=
  match qv with
  | .inl u0 => wireEval (reSampC f (mapQueryComp @fQ a0)) (.cons u0 ρ)
  | .inr (.inl u1) => wireEval (reSampC f (mapQueryComp @fQ a1)) (.cons u1 ρ)
  | .inr (.inr (.inl x2)) => wireEval (reSampC f (mapQueryComp @fQ a2)) (.cons x2 ρ)
  | .inr (.inr (.inr (.inl x3))) => wireEval (reSampC f (mapQueryComp @fQ a3)) (.cons x3 ρ)
  | .inr (.inr (.inr (.inr (.inl x4)))) => wireEval (reSampC f (mapQueryComp @fQ a4)) (.cons x4 ρ)
  | .inr (.inr (.inr (.inr (.inr (.inl x5))))) => wireEval (reSampC f (mapQueryComp @fQ a5)) (.cons x5 ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl x6)))))) => wireEval (reSampC f (mapQueryComp @fQ a6)) (.cons x6 ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x7))))))) => wireEval (reSampC f (mapQueryComp @fQ a7)) (.cons x7 ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x8)))))))) => wireEval (reSampC f (mapQueryComp @fQ a8)) (.cons x8 ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x9))))))))) => wireEval (reSampC f (mapQueryComp @fQ a9)) (.cons x9 ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x10)))))))))) => wireEval (reSampC f (mapQueryComp @fQ a10)) (.cons x10 ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x11)))))))))) => wireEval (reSampC f (mapQueryComp @fQ a11)) (.cons x11 ρ)

private theorem queriesLeave_dispatchMapQ {S : Setup} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Δ₁ Δ₂ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a)
      (g : I.Tag) (e : Expr pqAtomicOps Δ₁ (I.dom g)),
      fQ g (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) = compRename ξ (fQ g e))
    (f : SampFn I) {σ out : Ty pqAtomicSig}
    {P : (unifSpec + wireSpec (reSampI I f)).Domain → Bool} {Post : out.denote → ℕ → Prop}
    (st : σ.denote) (t0 : AuthQuery S) (q0 qv : (authCodec S).Q.denote)
    (hqv : q0 = qv) (htq : (authCodec S).qenc t0 = qv) (rem : ℕ)
    (hComp : Comp pqAtomicOps I [σ, (authCodec S).Q] out)
    (a0 a1 : Comp pqAtomicOps I [.nat, σ, (authCodec S).Q] out)
    (a2 : Comp pqAtomicOps I [.prod .nat .nat, σ, (authCodec S).Q] out)
    (a3 : Comp pqAtomicOps I [.prod .nat (.prod .nat .nat), σ, (authCodec S).Q] out)
    (a4 a5 : Comp pqAtomicOps I [embedTy SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy, σ, (authCodec S).Q] out)
    (a6 a7 : Comp pqAtomicOps I [embedTy SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy, σ, (authCodec S).Q] out)
    (a8 : Comp pqAtomicOps I [ReductionDsl.PB 192, σ, (authCodec S).Q] out)
    (a9 : Comp pqAtomicOps I [.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32), σ, (authCodec S).Q] out)
    (a10 : Comp pqAtomicOps I [.unit, σ, (authCodec S).Q] out)
    (a11 : Comp pqAtomicOps I [ReductionDsl.PB 32, σ, (authCodec S).Q] out)
    (hDisp : hComp = dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
    (h0 : ∀ x, QueriesLeave P Post (wireEval (reSampC f (mapQueryComp @fQ a0)) (.cons x (.cons st (.cons q0 .nil)))) rem)
    (h1 : ∀ x, QueriesLeave P Post (wireEval (reSampC f (mapQueryComp @fQ a1)) (.cons x (.cons st (.cons q0 .nil)))) rem)
    (h2 : ∀ x, QueriesLeave P Post (wireEval (reSampC f (mapQueryComp @fQ a2)) (.cons x (.cons st (.cons q0 .nil)))) rem)
    (h3 : ∀ x, QueriesLeave P Post (wireEval (reSampC f (mapQueryComp @fQ a3)) (.cons x (.cons st (.cons q0 .nil)))) rem)
    (h4 : isGameKind (authGame S) 0 (.inr t0) = true → ∀ x, QueriesLeave P Post (wireEval (reSampC f (mapQueryComp @fQ a4)) (.cons x (.cons st (.cons q0 .nil)))) rem)
    (h5 : isGameKind (authGame S) 0 (.inr t0) = true → ∀ x, QueriesLeave P Post (wireEval (reSampC f (mapQueryComp @fQ a5)) (.cons x (.cons st (.cons q0 .nil)))) rem)
    (h6 : SignalPqxdh.isAuthRecvQuery (.inr t0) → ∀ x, QueriesLeave P Post (wireEval (reSampC f (mapQueryComp @fQ a6)) (.cons x (.cons st (.cons q0 .nil)))) rem)
    (h7 : SignalPqxdh.isAuthRecvQuery (.inr t0) → ∀ x, QueriesLeave P Post (wireEval (reSampC f (mapQueryComp @fQ a7)) (.cons x (.cons st (.cons q0 .nil)))) rem)
    (h8 : ∀ x, QueriesLeave P Post (wireEval (reSampC f (mapQueryComp @fQ a8)) (.cons x (.cons st (.cons q0 .nil)))) rem)
    (h9 : ∀ x, QueriesLeave P Post (wireEval (reSampC f (mapQueryComp @fQ a9)) (.cons x (.cons st (.cons q0 .nil)))) rem)
    (h10 : ∀ x, QueriesLeave P Post (wireEval (reSampC f (mapQueryComp @fQ a10)) (.cons x (.cons st (.cons q0 .nil)))) rem)
    (h11 : ∀ x, QueriesLeave P Post (wireEval (reSampC f (mapQueryComp @fQ a11)) (.cons x (.cons st (.cons q0 .nil)))) rem) :
    QueriesLeave P Post (wireEval (reSampC f (mapQueryComp @fQ hComp)) (.cons st (.cons q0 .nil))) rem := by
  rw [hDisp]
  have hEq : wireEval (reSampC f (mapQueryComp @fQ
      (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))
      (.cons st (.cons q0 .nil)) =
      dispatchMapQMatch @fQ f (.cons st (.cons q0 .nil)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 qv := by
    have hD : wireEval (reSampC f (mapQueryComp @fQ
        (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)))
        (.cons st (.cons q0 .nil)) =
        dispatchMapQMatch @fQ f (.cons st (.cons q0 .nil)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 q0 := by
      dsimp only [dispatchAuthQ, dispatchMapQMatch, mapQueryComp, reSampC, wireEval, Expr.eval, Env.get]
      rcases q0 with u0 | u1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11
      · rfl
      all_goals
        dsimp only [wireEval, Expr.eval, Env.get, ReductionDsl.Expr.v0]
        exact (congrArg (fun k => wireEval k _) (reSampC_mapQ_compRename @fQ hfQ f _ _)).trans
          (wireEval_compRename _ _ _ _ (fun v => by cases v <;> rfl))
    exact hD.trans (congrArg _ hqv)
  refine (congrArg (fun m => QueriesLeave P Post m rem) hEq).mpr ?_
  clear hqv hEq hDisp
  rcases qv with u0 | u1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11
  · exact h0 u0
  · exact h1 u1
  · exact h2 x2
  · exact h3 x3
  · exact h4 (authQenc_inl4_kind0 htq) x4
  · exact h5 (authQenc_inl5_kind0 htq) x5
  · exact h6 (authQenc_inl6_recv htq) x6
  · exact h7 (authQenc_inl7_recv htq) x7
  · exact h8 x8
  · exact h9 x9
  · exact h10 x10
  · exact h11 x11

private theorem support_wireEval_mapQ_bind {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (f : SampFn I) {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ a} {k : Comp pqAtomicOps I (a :: Γ) b} {ρ : Env Γ} {y : b.denote}
    (hy : y ∈ support (wireEval (reSampC f (mapQueryComp @fQ (.bind c k))) ρ)) :
    ∃ x ∈ support (wireEval (reSampC f (mapQueryComp @fQ c)) ρ),
      y ∈ support (wireEval (reSampC f (mapQueryComp @fQ k)) (.cons x ρ)) := by
  change y ∈ support (wireEval (reSampC f (mapQueryComp @fQ c)) ρ >>= fun x =>
    wireEval (reSampC f (mapQueryComp @fQ k)) (.cons x ρ)) at hy
  rwa [mem_support_bind_iff] at hy

private theorem support_wireEval_mapQ_ret {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (f : SampFn I) {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {ρ : Env Γ} {y : a.denote}
    (hy : y ∈ support (wireEval (reSampC f (mapQueryComp @fQ (.ret e))) ρ)) :
    y = e.eval ρ := by
  change y ∈ support (pure (e.eval ρ)) at hy; rwa [support_pure, Set.mem_singleton_iff] at hy

private theorem wireEval_canonMk_map_letV (f : SampFn pqPrfMkIface) {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (e : Expr pqxdhOps Γ a) (k : Var (a :: Γ) a → Comp pqxdhOps SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) :
    wireEval (reSampC f (mapQueryComp (CanonComp.canonPrfMkQuery tightWidths) (mapComp tlPrfMk
      (SignalPqxdh.Security.ReductionDsl.AuthPrf.letV e k)))) ρ =
    wireEval (reSampC f (mapQueryComp (CanonComp.canonPrfMkQuery tightWidths) (mapComp tlPrfMk (k .zero))))
      (.cons ((mapExpr e).eval ρ) ρ) :=
  pure_bind _ _

private theorem wireEval_canonHm_map_letV (f : SampFn pqPrfHmacIface) {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (e : Expr pqxdhOps Γ a) (k : Var (a :: Γ) a → Comp pqxdhOps SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) :
    wireEval (reSampC f (mapQueryComp (CanonComp.canonPrfHmacQuery tightWidths) (mapComp tlPrfHmac
      (SignalPqxdh.Security.ReductionDsl.AuthPrf.letV e k)))) ρ =
    wireEval (reSampC f (mapQueryComp (CanonComp.canonPrfHmacQuery tightWidths) (mapComp tlPrfHmac (k .zero))))
      (.cons ((mapExpr e).eval ρ) ρ) :=
  pure_bind _ _

private theorem syncRoBothC_queries_zero {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (wt : I.Tag → ℕ) (K : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roE : Expr pqAtomicOps Γ roListAtomicTy) (rootE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (avlE : Expr pqAtomicOps Γ roBothAvlTy) :
    (syncRoBothC (I := I) K roE rootE avlE).queries wt (fun _ => 0) = 0 := by
  simp [syncRoBothC, syncRoHeadB192C, syncRoHeadPair32C, avlSearchB192C_queries,
    avlSearchPair32C_queries, avlInsertAtPathC_queries, Comp.queries]

private theorem roFixedShadowArmC_wtPrf_zero {ι : Type} {T : OracleSpec ι}
    (ai : Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface T) (wt : ai.toIface.Tag → ℕ)
    (K : ℕ) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ authFixedShadowStTy) (secE : Expr pqAtomicOps Γ (ReductionDsl.PB 192)) :
    (roFixedShadowArmC ai K stE secE).queries (I := ai.toIface) wt (fun _ => 0) = 0 := by
  dsimp only [roFixedShadowArmC, roShadowStepC]
  simp only [Comp.queries, avlSearchB192C_queries, avlInsertAtPathC_queries]; rfl

private theorem roRootFixedShadowArmC_wtPrf_zero {ι : Type} {T : OracleSpec ι}
    (ai : Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface T) (wt : ai.toIface.Tag → ℕ)
    (K : ℕ) {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ authFixedShadowStTy)
    (argE : Expr pqAtomicOps Γ (.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32))) :
    (roRootFixedShadowArmC ai K stE argE).queries (I := ai.toIface) wt (fun _ => 0) = 0 := by
  dsimp only [roRootFixedShadowArmC, roRootShadowStepC]
  simp only [Comp.queries, avlSearchPair32C_queries, avlInsertAtPathC_queries]; rfl

private theorem shadowSyncRet_queriesLeave {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (fp : SampFn I) (P : (unifSpec + wireSpec (reSampI I fp)).Domain → Bool) (wt : I.Tag → ℕ)
    (hInl : ∀ u, ¬(P (.inl u) = true)) (hWt : ∀ g x, P (.inr ⟨g, x⟩) = true → 1 ≤ wt g)
    (hQEq : ∀ {Γ t} (c : Comp pqAtomicOps I Γ t), (mapQueryComp @fQ c).queries wt (fun _ => 0) = c.queries wt (fun _ => 0))
    {t a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (syncC : Comp pqAtomicOps I (t :: a :: σR :: Γ) roBothAvlTy)
    (hq0 : syncC.queries wt (fun _ => 0) = 0)
    (retE : Expr pqAtomicOps (roBothAvlTy :: t :: a :: σR :: Γ) (.prod r σR))
    (ρ : Env (t :: a :: σR :: Γ)) (shV : sh.denote) (rem : ℕ)
    {Post : (r.denote × (σR.denote × sh.denote)) → ℕ → Prop}
    (hRet : ∀ avl : roBothAvlTy.denote, let q0 := retE.eval (.cons avl ρ); Post (q0.1, (q0.2, shV)) rem) :
    QueriesLeave P Post
      (wireEval (reSampC fp (mapQueryComp @fQ (.bind syncC (.ret retE)))) ρ >>=
        fun (q0 : r.denote × σR.denote) => pure (q0.1, (q0.2, shV))) rem := by
  refine shadowPost_queriesLeave_zero P wt hInl hWt _ ?_ ρ shV rem ?_
  · refine (reSampC_queries_wtPrf wt fp _).trans ((hQEq _).trans ?_)
    dsimp only [Comp.queries]; rw [Nat.add_zero]; exact hq0
  · intro q0 hq0'
    obtain ⟨avl, -, hq0''⟩ := support_wireEval_mapQ_bind @fQ fp hq0'
    have hq0Eq := support_wireEval_mapQ_ret @fQ fp hq0''
    subst hq0Eq; exact hRet avl

private theorem zeroShadowArm_queriesLeave {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Δ₁ Δ₂ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a)
      (g : I.Tag) (e : Expr pqAtomicOps Δ₁ (I.dom g)),
      fQ g (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) = compRename ξ (fQ g e))
    (fp : SampFn I) (P : (unifSpec + wireSpec (reSampI I fp)).Domain → Bool) (wt : I.Tag → ℕ)
    (hInl : ∀ u, ¬(P (.inl u) = true)) (hWt : ∀ g x, P (.inr ⟨g, x⟩) = true → 1 ≤ wt g)
    (hQEq : ∀ {Γ t} (c : Comp pqAtomicOps I Γ t), (mapQueryComp @fQ c).queries wt (fun _ => 0) = c.queries wt (fun _ => 0))
    {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR))
    (hq0 : arm.queries wt (fun _ => 0) = 0) (xv : a.denote) (st : (Ty.prod σR sh).denote)
    (ρ : Env Γ) (rem : ℕ) {Post : (r.denote × (σR.denote × sh.denote)) → ℕ → Prop}
    (hPost : ∀ r0 ∈ support (wireEval (reSampC fp (mapQueryComp @fQ arm)) (.cons xv (.cons st.1 ρ))),
      Post (r0.1, (r0.2, st.2)) rem) :
    QueriesLeave P Post
      (wireEval (reSampC fp (mapQueryComp @fQ (shadowArmC (sh := sh) arm))) (.cons xv (.cons st ρ))) rem := by
  rw [wireEval_mapQ_shadowArmC @fQ hfQ fp]
  refine queriesLeave_of_zero ?_ ?_
  · have hq' : (reSampC fp (mapQueryComp @fQ arm)).queries (I := reSampI I fp) wt (fun _ => 0) = 0 :=
      (reSampC_queries_wtPrf wt fp _).trans ((hQEq _).trans hq0)
    exact isQueryBoundP_bind_le'
      ((wireEval_weighted_queryBound (P := fun q => P q = true) wt hInl hWt _ _).mono hq'.le)
      (fun _ _ => isQueryBoundP_pure _ _ 0) (by omega)
  · intro p hp; rw [mem_support_bind_iff] at hp
    obtain ⟨r0, hr0, hp⟩ := hp; simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp
    exact hPost r0 hr0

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

private abbrev MkSt : Ty pqAtomicSig :=
  .prod (.prod (embedTy SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy) roBothAvlTy) shA

private noncomputable abbrev mkBud (st : MkSt.denote) : ℕ := st.1.1.1

private noncomputable def mkP0 (f : SampFn pqPrfMkIface) :
    (unifSpec + wireSpec (reSampI pqPrfMkIface f)).Domain → Bool :=
  wirePred ((pqPrfMkWireSecW tightWidths).reSamp f) (mkChalPreds 0)

private theorem mkP0_inl (f : SampFn pqPrfMkIface) (u0 : ℕ) : ¬(mkP0 f (.inl u0) = true) := by
  simp [mkP0, wirePred]

private theorem mkP0_wt (f : SampFn pqPrfMkIface) (g : (reSampI pqPrfMkIface f).Tag)
    (x : ((reSampI pqPrfMkIface f).dom g).denote) (h : mkP0 f (.inr ⟨g, x⟩) = true) :
    1 ≤ wtMkPrf g := by
  rcases g with _ | _
  · simp [mkP0, wirePred, WireSec.reSamp, pqPrfMkWireSecW, mkChalPreds] at h
  · exact le_rfl

private theorem mkBaseArm_queriesLeave {S : Setup} (fp : SampFn pqPrfMkIface) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)}
      [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      Var Γ₁ SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy → Var Γ₂ arg →
      Comp pqxdhOps pqPrimIface Δ SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF)
    (st : MkSt.denote) (q : (authCodec S).Q.denote) (rem : ℕ) (hbud : mkBud st ≤ rem)
    (xv : (embedTy arg).denote) :
    QueriesLeave (mkP0 fp) (fun (p : ((authCodec S).R.prod MkSt).denote) r => mkBud p.2 ≤ r)
      (wireEval (reSampC fp (canonPrfMkC tightWidths (shadowArmC (sh := shA) (mkBaseArmC S step))))
        (.cons xv (.cons st (.cons q .nil)))) rem := by
  refine zeroShadowArm_queriesLeave (CanonComp.canonPrfMkQuery tightWidths) canonPrfMkQ_compRename
    fp (mkP0 fp) wtMkPrf (mkP0_inl fp) (mkP0_wt fp) (canonPrfMkC_queries_wtMkPrf tightWidths) _ ?_
    xv st (.cons q .nil) rem ?_
  · dsimp only [mkBaseArmC, liftPrfMk1, Comp.queries]; rw [Nat.zero_add, Nat.add_zero]
    exact (compRename_queries (I := pqPrfMkIface) wtMkPrf (fun _ => 0) dropShadow0 _).trans
      (mapComp_tlAuthPrim_wtMkPrf_zero _)
  · intro r0 hr0; dsimp only [mkBaseArmC] at hr0
    obtain ⟨_, -, hr1⟩ := support_wireEval_mapQ_bind (CanonComp.canonPrfMkQuery tightWidths) fp hr0
    have hEq := support_wireEval_mapQ_ret (CanonComp.canonPrfMkQuery tightWidths) fp hr1
    subst hEq; exact hbud

private def prfMkOnlineArmC (S : Setup) (F : AuthKindFuels) {arg : Ty pqSig}
    (preStep : ∀ {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
      [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
      [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ],
      Var Γ₁ SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkCoreTy →
      Var Γ₂ arg → Var Γ₃ SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy →
      Comp pqxdhOps pqPrimIface Δ
        (.prod SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStepPreTy
          SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)) :
    Comp pqAtomicOps pqPrfMkIface [embedTy arg, MkSt, (authCodec S).Q] (.prod (authCodec S).R MkSt) :=
  shadowBindC (t := embedTy (.prod SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy
      SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy))
    (liftPrfMk1
      (SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun s =>
       SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
       SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)) fun _bud =>
       SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)) fun core =>
       SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
         (SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp (preStep core x sh)) fun preSh =>
       SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (SignalPqxdh.Security.ReductionDsl.AuthPrf.v preSh)) fun _pre =>
       SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (SignalPqxdh.Security.ReductionDsl.AuthPrf.v preSh)) fun _sh1 =>
       mkPostRunC S F.K_on (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero)))
         (.succ .zero) .zero)
      (.pair (.pair (.fst .v1) .v0) .v2))
    (.bind (syncRoBothC F.K_cap
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.fixedRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.fixedRootRoCacheE (.snd (.snd (.snd (.snd (.snd .v0))))))
        (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))

private theorem mkOnline_queriesLeave {S : Setup} (b : QueryBudget) (fp : SampFn pqPrfMkIface)
    {arg : Ty pqSig}
    (preStep : ∀ {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
      [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
      [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ],
      Var Γ₁ SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkCoreTy →
      Var Γ₂ arg → Var Γ₃ SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy →
      Comp pqxdhOps pqPrimIface Δ
        (.prod SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStepPreTy
          SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy))
    (st : MkSt.denote) (q : (authCodec S).Q.denote) (rem : ℕ) (hbud : mkBud st ≤ rem)
    (xv : (embedTy arg).denote) :
    QueriesLeave (mkP0 fp) (fun (p : ((authCodec S).R.prod MkSt).denote) r => mkBud p.2 ≤ r)
      (wireEval (reSampC fp (canonPrfMkC tightWidths (prfMkOnlineArmC S (AuthKindFuels.ofBudget S b) preStep)))
        (.cons xv (.cons st (.cons q .nil)))) rem := by
  dsimp only [prfMkOnlineArmC]
  let bud : ℕ := st.1.1.1
  change bud ≤ rem at hbud
  let PostM : ((authCodec S).R.prod MkSt).denote → ℕ → Prop := fun p r => mkBud p.2 ≤ r
  let MidM : ((embedTy (.prod SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy
      SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMkStTy)).prod shA).denote → ℕ → Prop :=
    fun v1 r => (v1.1.2.1 : ℕ) ≤ r
  refine (congrArg (fun m => QueriesLeave (mkP0 fp) PostM m rem)
    (wireEval_mapQ_shadowBindC (CanonComp.canonPrfMkQuery tightWidths) canonPrfMkQ_compRename fp _ _ xv st (.cons q .nil))).mpr ?_
  refine queriesLeave_bind (Mid := MidM) ?_ ?_
  · refine (congrArg (fun m => QueriesLeave (mkP0 fp) MidM m rem)
      (wireEval_mapQ_lift1 (CanonComp.canonPrfMkQuery tightWidths) canonPrfMkQ_compRename fp _ _ _)).mpr ?_
    dsimp only [Expr.eval, env_get_zero, env_get_succ, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2]
    iterate 5 rw [wireEval_canonMk_map_letV fp]
    dsimp_eval
    refine queriesLeave_bind (Mid := fun _ r => bud ≤ r)
      (queriesLeave_of_zero
        ((wireEval_weighted_queryBound (P := fun q => mkP0 fp q = true) wtMkPrf (mkP0_inl fp) (mkP0_wt fp) _ _).mono
          ((reSampC_queries_wtPrf wtMkPrf fp _).trans
            ((canonPrfMkC_queries_wtMkPrf tightWidths _).trans (mapComp_tlAuthPrim_wtMkPrf_zero _))).le)
        (fun _ _ => hbud))
      fun preSh r hr => ?_
    iterate 2 rw [wireEval_canonMk_map_letV fp]
    dsimp_eval
    simp only [mkPostRunC, SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV,
      mapComp, mapQueryComp, reSampC, wireEval,
      mapExpr, embedVar, Expr.eval, env_get_zero, env_get_succ,
      SignalPqxdh.Security.ReductionDsl.AuthPrf.v, SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk]
    rcases preSh.1 with d | req
    · exact queriesLeave_pure (mkP0 fp) hr
    · dsimp only [SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq, mapExpr, embedTy, embedVar, Expr.eval,
        Ty.denote, env_get_zero, env_get_succ]
      change QueriesLeave (mkP0 fp) _ (if decide (bud = 0) = true then _ else _) r
      by_cases hb0 : bud = 0
      · simp only [hb0, decide_true, ↓reduceIte]; exact queriesLeave_pure (mkP0 fp) (Nat.zero_le _)
      · have hbPos : 1 ≤ bud := Nat.pos_of_ne_zero hb0
        simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte,
          SignalPqxdh.Security.ReductionDsl.AuthPrf.letV, SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
          SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV, SignalPqxdh.Security.ReductionDsl.AuthPrf.queryDeriveMk,
          mapComp, mapQueryComp, reSampC, wireEval, pure_bind]
        refine queriesLeave_bind (Mid := fun _ r' => bud - 1 ≤ r') ?_ ?_
        · refine queriesLeave_of_bound (k := 1) ?_ (by omega)
            (fun _ _ _ h12 h => le_trans h h12) (fun _ _ => by omega)
          exact wireEval_weighted_queryBound (P := fun q => mkP0 fp q = true) wtMkPrf (mkP0_inl fp) (mkP0_wt fp)
            (Comp.query (I := reSampI pqPrfMkIface fp) (Sum.inr tightWidths.prfMk) _) _
        · intro _ r' hr'
          refine queriesLeave_bind (Mid := fun _ r'' => bud - 1 ≤ r'')
            (queriesLeave_of_zero
              ((wireEval_weighted_queryBound (P := fun q => mkP0 fp q = true) wtMkPrf (mkP0_inl fp) (mkP0_wt fp) _ _).mono
                ((reSampC_queries_wtPrf (I := pqPrfMkIface) wtMkPrf fp _).trans
                  ((canonPrfMkC_queries_wtMkPrf tightWidths _).trans (mapComp_tlAuthPrim_wtMkPrf_zero _))).le)
              (fun _ _ => hr'))
            fun _ _ hr'' => queriesLeave_pure (mkP0 fp) hr''
  · intro _ _ hr
    exact shadowSyncRet_queriesLeave (CanonComp.canonPrfMkQuery tightWidths) fp (mkP0 fp) wtMkPrf
      (mkP0_inl fp) (mkP0_wt fp) (canonPrfMkC_queries_wtMkPrf tightWidths) _
      (syncRoBothC_queries_zero (I := pqPrfMkIface) wtMkPrf _ _ _ _) _ _ _ _ fun _ => hr

private theorem mkHandle_queriesLeave {S : Setup} (b : QueryBudget) (fp : SampFn pqPrfMkIface)
    (st : MkSt.denote) (t0 : AuthQuery S) (rem : ℕ) (hbud : mkBud st ≤ rem) :
    QueriesLeave (mkP0 fp) (fun (p : ((authCodec S).R.prod MkSt).denote) r => mkBud p.2 ≤ r)
      (wireEval (reSampC fp (canonPrfMkC tightWidths (prfMkKindHandleC S (AuthKindFuels.ofBudget S b))))
        (.cons st (.cons ((authCodec S).qenc t0) .nil))) rem := by
  let F := AuthKindFuels.ofBudget S b
  refine queriesLeave_dispatchMapQ (CanonComp.canonPrfMkQuery tightWidths) canonPrfMkQ_compRename
    fp st t0 ((authCodec S).qenc t0) ((authCodec S).qenc t0) rfl rfl rem
    (prfMkKindHandleC S F) _ _ _ _
    (prfMkOnlineArmC S F (fun core x sh => Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.authMkSendPreKB S F.K_on F.K_ro true core x sh))
    (prfMkOnlineArmC S F (fun core x sh => Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.authMkSendPreKB S F.K_on F.K_ro false core x sh))
    (prfMkOnlineArmC S F (fun core x sh => SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.authMkRecvPreKB S F.K_on F.K_ro true core x sh) fun r => .ret (.pair (SignalPqxdh.Security.ReductionDsl.AuthPrf.v r) (SignalPqxdh.Security.ReductionDsl.AuthPrf.v sh))))
    (prfMkOnlineArmC S F (fun core x sh => SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.authMkRecvPreKB S F.K_on F.K_ro false core x sh) fun r => .ret (.pair (SignalPqxdh.Security.ReductionDsl.AuthPrf.v r) (SignalPqxdh.Security.ReductionDsl.AuthPrf.v sh))))
    _ _ _ _ rfl
    (mkBaseArm_queriesLeave (arg := .nat) fp _ st _ rem hbud)
    (mkBaseArm_queriesLeave (arg := .nat) fp _ st _ rem hbud)
    (mkBaseArm_queriesLeave (arg := .prod .nat .nat) fp _ st _ rem hbud)
    (mkBaseArm_queriesLeave (arg := .prod .nat (.prod .nat .nat)) fp _ st _ rem hbud)
    (fun _ => mkOnline_queriesLeave b fp _ st _ rem hbud)
    (fun _ => mkOnline_queriesLeave b fp _ st _ rem hbud)
    (fun _ => mkOnline_queriesLeave b fp _ st _ rem hbud)
    (fun _ => mkOnline_queriesLeave b fp _ st _ rem hbud)
    ?_ ?_ ?_
    (mkBaseArm_queriesLeave (arg := SignalPqxdh.LegacyCosted.B 32) fp _ st _ rem hbud)
  · intro xv; refine zeroShadowArm_queriesLeave (CanonComp.canonPrfMkQuery tightWidths) canonPrfMkQ_compRename
      fp (mkP0 fp) wtMkPrf (mkP0_inl fp) (mkP0_wt fp) (canonPrfMkC_queries_wtMkPrf tightWidths) _ ?_ xv st _ rem ?_
    · dsimp only [Comp.queries]; rw [Nat.add_zero]; exact roFixedShadowArmC_wtPrf_zero aiPrfMk wtMkPrf _ _ _
    · intro r0 hr0; obtain ⟨_, -, hr1⟩ := support_wireEval_mapQ_bind (CanonComp.canonPrfMkQuery tightWidths) fp hr0
      have hEq := support_wireEval_mapQ_ret (CanonComp.canonPrfMkQuery tightWidths) fp hr1; subst hEq; exact hbud
  · intro xv; refine zeroShadowArm_queriesLeave (CanonComp.canonPrfMkQuery tightWidths) canonPrfMkQ_compRename
      fp (mkP0 fp) wtMkPrf (mkP0_inl fp) (mkP0_wt fp) (canonPrfMkC_queries_wtMkPrf tightWidths) _ ?_ xv st _ rem ?_
    · dsimp only [Comp.queries]; rw [Nat.add_zero]; exact roRootFixedShadowArmC_wtPrf_zero aiPrfMk wtMkPrf _ _ _
    · intro r0 hr0; obtain ⟨_, -, hr1⟩ := support_wireEval_mapQ_bind (CanonComp.canonPrfMkQuery tightWidths) fp hr0
      have hEq := support_wireEval_mapQ_ret (CanonComp.canonPrfMkQuery tightWidths) fp hr1; subst hEq; exact hbud
  · intro xv; refine zeroShadowArm_queriesLeave (CanonComp.canonPrfMkQuery tightWidths) canonPrfMkQ_compRename
      fp (mkP0 fp) wtMkPrf (mkP0_inl fp) (mkP0_wt fp) (canonPrfMkC_queries_wtMkPrf tightWidths) _ rfl xv st _ rem ?_
    intro r0 hr0; have hEq := support_wireEval_mapQ_ret (CanonComp.canonPrfMkQuery tightWidths) fp hr0
    subst hEq; exact hbud

private theorem mkInit_queriesLeave {S : Setup} (b : QueryBudget) (fp : SampFn pqPrfMkIface) (u : Unit) :
    QueriesLeave (mkP0 fp) (fun (p : (Ty.unit.prod MkSt).denote) r => mkBud p.2 ≤ r)
      (wireEval (reSampC fp (canonPrfMkC tightWidths (shadowInitC (sh := shA) (prfMkKindInitC S b) .nil)))
        (.cons u .nil)) (S.N_recv_tot + 1) := by
  refine comp_queriesLeave_of_zero (mkP0 fp) wtMkPrf (mkP0_inl fp) (mkP0_wt fp)
    (reSampC fp (canonPrfMkC tightWidths (shadowInitC (sh := shA) (prfMkKindInitC S b) .nil)))
    ((reSampC_queries_wtPrf (I := pqPrfMkIface) wtMkPrf fp _).trans ((canonPrfMkC_queries_wtMkPrf tightWidths _).trans rfl))
    (.cons u .nil) (S.N_recv_tot + 1) ?_
  intro p hp
  simp only [shadowInitC, prfMkKindInitC, SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMsgKeysInitDslK,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV, SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal,
    mapComp, mapSampCast, Computational.Proofs.SignalPqxdh.AtomicLift.mapSampH,
    Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, Computational.Proofs.SignalPqxdh.AtomicLift.castLegacySamp,
    canonPrfMkC, mapQueryComp, reSampC, wireEval, bind_assoc, pure_bind] at hp
  obtain ⟨_, -, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
  obtain ⟨_, -, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
  have hpEq : p = _ := (Set.mem_singleton_iff.mp ((support_pure _).subset hp)); subst hpEq
  exact Nat.succ_le_succ (Nat.min_le_right b.q_total S.N_recv_tot)

private theorem mkFinish_queriesLeave {S : Setup} (b : QueryBudget) (fp : SampFn pqPrfMkIface)
    (r0 : Bool × MkSt.denote) (r' : ℕ) :
    QueriesLeave (mkP0 fp) (fun _ _ => True)
      (wireEval (reSampC fp (canonPrfMkC tightWidths (shadowFstC (sh := shA) (prfMkKindFinishC S (AuthKindFuels.ofBudget S b)))))
        (.cons r0.2 (.cons r0.1 .nil))) r' := by
  refine comp_queriesLeave_of_zero (mkP0 fp) wtMkPrf (mkP0_inl fp) (mkP0_wt fp)
    (reSampC fp (canonPrfMkC tightWidths (shadowFstC (sh := shA) (prfMkKindFinishC S (AuthKindFuels.ofBudget S b))))) ?_
    (.cons r0.2 (.cons r0.1 .nil)) r' (fun _ _ => trivial)
  refine (reSampC_queries_wtPrf (I := pqPrfMkIface) wtMkPrf fp _).trans ((canonPrfMkC_queries_wtMkPrf tightWidths _).trans ?_)
  dsimp only [shadowFstC, prfMkKindFinishC, Comp.queries]; rw [Nat.zero_add]
  refine (compRename_queries (I := pqPrfMkIface) wtMkPrf (fun _ => 0) _ _).trans ?_
  dsimp only [Comp.queries]; rw [Nat.zero_add]
  refine (compRename_queries (I := pqPrfMkIface) wtMkPrf (fun _ => 0) dropShadow1 _).trans ?_
  unfold SignalPqxdh.Security.ReductionDsl.AuthPrf.prfMsgKeysFinishDsl
  exact mapComp_tlAuthPrim_wtMkPrf_zero _

private theorem fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ j : Fin 2, P j
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨_ + 2, h⟩ => absurd h (by omega)

private theorem mkLoop_queriesLeave {S : Setup} (b : QueryBudget) (fp : SampFn pqPrfMkIface)
    (m : OracleComp (unifSpec + authSpec S) Bool) (st : MkSt.denote) (rem : ℕ) (hbud : mkBud st ≤ rem) :
    QueriesLeave (mkP0 fp) (fun (p : Bool × MkSt.denote) r => mkBud p.2 ≤ r)
      ((simulateQ (wireHandlerImpl
        (reSampC fp (canonPrfMkC tightWidths (prfMkKindHandleC S (AuthKindFuels.ofBudget S b))))) m).run st) rem := by
  let mkHandleC := reSampC fp (canonPrfMkC tightWidths (prfMkKindHandleC S (AuthKindFuels.ofBudget S b)))
  show QueriesLeave (mkP0 fp) (fun (p : Bool × MkSt.denote) r => mkBud p.2 ≤ r)
    ((simulateQ (wireHandlerImpl mkHandleC) m).run st) rem
  induction m using OracleComp.inductionOn generalizing st rem with
  | pure _ => simp only [simulateQ_pure]; exact queriesLeave_pure (mkP0 fp) hbud
  | query_bind q0 mx ih =>
      rcases q0 with u0 | t0
      · have hrun : ((simulateQ (wireHandlerImpl mkHandleC)
            (liftM ((unifSpec + authSpec S).query (.inl u0)) >>= mx)).run st) =
            (liftM ((unifSpec + wireSpec (reSampI pqPrfMkIface fp)).query (.inl u0)) : OracleComp _ _) >>=
              fun v => (simulateQ (wireHandlerImpl mkHandleC) (mx v)).run st := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_lift]
        rw [hrun]; exact queriesLeave_inl_query_bind u0 _ rfl (fun v => ih v st rem hbud)
      · have hrun : ((simulateQ (wireHandlerImpl mkHandleC)
            (liftM ((unifSpec + authSpec S).query (.inr t0)) >>= mx)).run st) =
            ((fun p => ((authCodec S).rdec t0 p.1, p.2)) <$>
              wireEval mkHandleC (.cons st (.cons ((authCodec S).qenc t0) .nil))) >>=
              fun v => (simulateQ (wireHandlerImpl mkHandleC) (mx v.1)).run v.2 := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_mk]
        rw [hrun]
        exact queriesLeave_bind (Mid := fun (v : authSpec S t0 × MkSt.denote) r => mkBud v.2 ≤ r)
          (queriesLeave_map (Post := fun (v : authSpec S t0 × MkSt.denote) r => mkBud v.2 ≤ r)
            (fun (p : ((authCodec S).R.prod MkSt).denote) => ((authCodec S).rdec t0 p.1, p.2))
            (mkHandle_queriesLeave b fp st t0 rem hbud) (fun _ _ hr => hr))
          (fun v r hr => ih v.1 v.2 r hr)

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

/-- **`Ans`/`Q`/`R`-independent `wireRedR` query-cap bound for `PQ-AU-RES-mk` (`#8`, `Auth.mk`):**
holds for ALL `oa` satisfying `AdvGameBounded` (`![S.N_recv_tot + 1, primQueryBudget S b]`, zero
`AuthAdvOK` needed, and independent of `Ans` / `Q` so downstream callers using `nativeAnsAG` or
`guardRun_and` can transport directly). -/
theorem au_mk_wireRedR_queryCaps {S : Setup} {b : QueryBudget} {w n : ℕ} (hw : 0 < w)
    {u : Unit} {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa) :
    ∀ j : Fin 2,
      IsQueryBoundP
        (wireRedR (reSampR (pqBaseSampFn w hw) (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b))) (fun _ => oa) u)
        (fun q => wirePred ((pqPrfMkWireSecW tightWidths).reSamp (pqBaseSampFn w hw)) (mkChalPreds j) q = true)
        (![S.N_recv_tot + 1, primQueryBudget S b] j) := by
  refine fin2_cases ?_ ?_
  · refine (queriesLeave_to_isQueryBoundP' (P := mkP0 (pqBaseSampFn w hw))
      (Post := fun _ _ => True) (fun _ h => h) ?_).mono le_rfl
    exact queriesLeave_bind3
      (mkInit_queriesLeave b (pqBaseSampFn w hw) u)
      (fun p r hr => mkLoop_queriesLeave b (pqBaseSampFn w hw) oa p.2 r hr)
      (fun r0 r' _ => mkFinish_queriesLeave b (pqBaseSampFn w hw) r0 r')
  · exact (mk_prim_queryBound_of_prog (pqBaseSampFn w hw) (prfMsgKeys1KeyKindProgH S b)
      (prfMsgKeys1KeyKindProgH_q_prim S b) oa hAdv.1 u).mono le_rfl

/-! ### `au_int_queryCaps` (`#10`, `Auth.int`) -/

private abbrev wtHmPrf : AuthPTag ⊕ ℕ+ → ℕ := wtMkPrf

private theorem canonPrfHmacC_queries_wtHmPrf (W : CanonWidths)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t) :
    (canonPrfHmacC W c).queries wtHmPrf (fun _ => 0) = c.queries wtHmPrf (fun _ => 0) :=
  CanonComp.canonPrfHmacC_queries W (fun _ => rfl) (fun _ => rfl) c

/-- Structural invariant on `muKeys` (`List (muKeyId × ℕ × msgKeys)`): every entry's index
`e.2.1 < muKeys.length` and distinct identifiers receive distinct indices (`e₁.2.1 = e₂.2.1 → e₁.1 = e₂.1`). -/
private def MuKeysOK
    (ks : (embedTy SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeysTy).denote) : Prop :=
  (∀ e ∈ ks, e.2.1 < ks.length) ∧
  (∀ e₁ ∈ ks, ∀ e₂ ∈ ks, e₁.2.1 = e₂.2.1 → e₁.1 = e₂.1)

private theorem muKeysOK_nil : MuKeysOK [] := ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem muKeysOK_cons
    {ks : (embedTy SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeysTy).denote}
    (h : MuKeysOK ks) (i : (embedTy SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeyIdTy).denote)
    (mk : (embedTy SignalPqxdh.Security.ReductionDsl.AuthPrf.msgKeysTy).denote) :
    MuKeysOK ((i, (ks.length, mk)) :: ks) := by
  refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ heq => ?_⟩
  · rcases List.mem_cons.mp he with rfl | hm
    · simp
    · simp only [List.length_cons]; exact Nat.lt_succ_of_lt (h.1 e hm)
  · rcases List.mem_cons.mp he₁ with rfl | hm₁ <;> rcases List.mem_cons.mp he₂ with rfl | hm₂
    · rfl
    · exact absurd heq (Nat.ne_of_gt (h.1 e₂ hm₂))
    · exact absurd heq (Nat.ne_of_lt (h.1 e₁ hm₁))
    · exact h.2 e₁ hm₁ e₂ hm₂ heq

private theorem dec_true_iff {p : Prop} (h : Decidable p) : @decide p h = true ↔ p :=
  ⟨@of_decide_eq_true p h, @decide_eq_true p h⟩

private theorem muKeyIdEq_eval_iff {Γ : List (Ty pqSig)}
    (e₁ e₂ : Expr pqxdhOps Γ SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeyIdTy)
    (env : Env (embedCtx Γ)) :
    (mapExpr (SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeyIdEq e₁ e₂)).eval env = true ↔
      (mapExpr e₁).eval env = (mapExpr e₂).eval env := by
  dsimp [SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeyIdEq,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2, SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseSum, SignalPqxdh.Security.ReductionDsl.AuthPrf.sidEq,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.nat3Eq, SignalPqxdh.Security.ReductionDsl.AuthPrf.nat2Eq,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq, SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk, mapExpr, embedTy, embedVar, Expr.eval,
    Ty.denote, env_get_zero, env_get_succ]
  generalize (mapExpr e₁).eval env = x; generalize (mapExpr e₂).eval env = y
  rcases x with (⟨ax, bx⟩ | (⟨ax, bx⟩ | (⟨ax, bx, cx⟩ | ⟨ax, bx, cx⟩))) | nx <;>
    rcases y with (⟨ay, by_⟩ | (⟨ay, by_⟩ | (⟨ay, by_, cy⟩ | ⟨ay, by_, cy⟩))) | ny <;> simp
  · exact and_congr (dec_true_iff _) (dec_true_iff _)
  · exact and_congr (dec_true_iff _) (dec_true_iff _)
  · exact and_congr (dec_true_iff _) (and_congr (dec_true_iff _) (dec_true_iff _))
  · exact and_congr (dec_true_iff _) (and_congr (dec_true_iff _) (dec_true_iff _))
  · exact dec_true_iff _

private theorem foldr_ite_cons_length_le {α : Type} (p : α → List α → Bool) :
    ∀ (xs : List α),
      (xs.foldr (fun x acc => if p x acc then acc else x :: acc) []).length ≤ xs.length
  | [] => le_rfl
  | x :: xs => by
      have ih := foldr_ite_cons_length_le p xs
      simp only [List.foldr_cons, List.length_cons]
      split_ifs <;> simp [List.length_cons] <;> omega

private theorem support_hmKeyIdC (K : ℕ) {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)}
    (a : Expr pqxdhOps Γ (.prod SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeyIdTy
      SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy))
    (ρ : Env (embedCtx Γ))
    (v : (embedTy (.prod (.prod .nat SignalPqxdh.Security.ReductionDsl.AuthPrf.msgKeysTy)
      SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy)).denote)
    (hv : v ∈ support (wireEval (reSampC (pqBaseSampFn w hw)
      (canonPrfHmacC tightWidths (mapComp tlPrfHmac
        (SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
          (SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmKeyIdC K a))))) ρ)) :
    let av := (mapExpr a).eval ρ; let i := av.1; let st := av.2
    MuKeysOK st.1 →
      MuKeysOK v.2.1 ∧ (∀ e ∈ st.1, e ∈ v.2.1) ∧ (i, v.1) ∈ v.2.1 ∧
      v.2.2.1 = st.2.1 ∧ v.2.2.2.1 = st.2.2.1 := by
  intro av i st hOK
  unfold SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmKeyIdC at hv
  simp only [SignalPqxdh.Security.ReductionDsl.AuthPrf.letV, SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV, SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, mapComp, canonPrfHmacC, mapQueryComp,
    reSampC, wireEval, pure_bind] at hv
  split at hv
  · rw [mem_support_bind_iff] at hv; obtain ⟨mk, -, hv1⟩ := hv
    simp only [support_pure, Set.mem_singleton_iff] at hv1; subst hv1
    dsimp only [SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muMk, SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeys,
      SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muChal, SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muPend]
    dsimp_eval
    exact ⟨muKeysOK_cons hOK i mk, fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self, rfl, rfl⟩
  · next e' he' =>
    simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv
    dsimp only [SignalPqxdh.Security.ReductionDsl.AuthPrf.eFind,
      SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeys] at he' ⊢
    dsimp_eval_at he'; dsimp_eval
    have hmem : e' ∈ st.1 := List.mem_of_mem_take (List.mem_of_find?_eq_some he')
    have hpred := List.find?_some he'
    have heq : e'.1 = i := by
      have h0 := (muKeyIdEq_eval_iff _ _ _).mp hpred
      dsimp only [mapExpr, embedVar, Expr.eval, env_get_zero, env_get_succ] at h0; exact h0
    exact ⟨hOK, fun _ h => h, heq ▸ hmem, rfl, rfl⟩

private theorem support_hmForgeIdC (K : ℕ) {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)}
    (a : Expr pqxdhOps Γ (.prod .nat (.prod SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeyIdTy
      (.prod (SignalPqxdh.LegacyCosted.B 8318) (.prod (SignalPqxdh.LegacyCosted.B authMaxWireLen)
        SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy)))))
    (ρ : Env (embedCtx Γ)) (mst' : (embedTy SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy).denote)
    (hv : mst' ∈ support (wireEval (reSampC (pqBaseSampFn w hw)
      (canonPrfHmacC tightWidths (mapComp tlPrfHmac
        (SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
          (SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmForgeIdC K a))))) ρ)) :
    let st0 := ((mapExpr a).eval ρ).2.2.2.2
    MuKeysOK st0.1 →
      MuKeysOK mst'.1 ∧ (∀ e ∈ st0.1, e ∈ mst'.1) ∧
      mst'.2.1 = st0.2.1 ∧ mst'.2.2.1.length ≤ st0.2.2.1.length + 1 := by
  intro st0 hOK
  unfold SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmForgeIdC at hv
  simp only [SignalPqxdh.Security.ReductionDsl.AuthPrf.letV, SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV, SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp,
    mapComp, canonPrfHmacC, mapQueryComp, reSampC, wireEval, pure_bind] at hv
  split at hv
  · simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv; dsimp_eval
    exact ⟨hOK, fun _ h => h, rfl, Nat.le_succ _⟩
  · rw [mem_support_bind_iff] at hv; obtain ⟨kr, hkr, hv⟩ := hv
    have hK := support_hmKeyIdC K hw _ _ kr hkr (by dsimp_eval; exact hOK)
    dsimp_eval_at hK
    split at hv
    · split at hv
      · simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv
        dsimp only [SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muMk, SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeys,
          SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muChal, SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muPend,
          List.length_cons]; dsimp_eval
        exact ⟨hK.1, hK.2.1, hK.2.2.2.1, by rw [hK.2.2.2.2]; exact le_rfl⟩
      · rw [mem_support_bind_iff] at hv; obtain ⟨_, -, hv⟩ := hv
        simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv
        dsimp only [SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muMk, SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeys,
          SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muChal, SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muPend]
        dsimp_eval
        exact ⟨hK.1, hK.2.1, hK.2.2.2.1, by rw [hK.2.2.2.2]; exact Nat.le_succ _⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv; dsimp_eval
      exact ⟨hK.1, hK.2.1, hK.2.2.2.1, by rw [hK.2.2.2.2]; exact Nat.le_succ _⟩

private theorem support_hmEncPreIdC (K : ℕ) {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)}
    (a : Expr pqxdhOps Γ (.prod .nat (.prod SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeyIdTy
      (.prod (SignalPqxdh.LegacyCosted.B 8318) (.prod (SignalPqxdh.LegacyCosted.B authMaxMsgLen)
        SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy)))))
    (ρ : Env (embedCtx Γ)) (e : (embedTy SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encPreTy).denote)
    (hv : e ∈ support (wireEval (reSampC (pqBaseSampFn w hw)
      (canonPrfHmacC tightWidths (mapComp tlPrfHmac
        (SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
          (SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmEncPreIdC K a))))) ρ)) :
    let av := (mapExpr a).eval ρ; let jt := av.1; let st0 := av.2.2.2.2
    MuKeysOK st0.1 → st0.2.1.length < K →
      match e with
      | .inl (_, mst') =>
          MuKeysOK mst'.1 ∧ (∀ ek ∈ st0.1, ek ∈ mst'.1) ∧ (∀ ec ∈ st0.2.1, ec ∈ mst'.2.1) ∧
          mst'.2.1.length ≤ st0.2.1.length + 1 ∧ mst'.2.2.1 = st0.2.2.1
      | .inr ((i', r', _, _, st1), tag?) =>
          MuKeysOK st1.1 ∧ (∀ ek ∈ st0.1, ek ∈ st1.1) ∧ (∃ mk, (i', (r', mk)) ∈ st1.1) ∧
          (∀ ec ∈ st0.2.1, ec.1 ≠ i') ∧ st1.2.1 = st0.2.1 ∧ st1.2.2.1 = st0.2.2.1 ∧
          (tag? = none → r' = jt) := by
  intro av jt st0 hOK hChalLt
  unfold SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmEncPreIdC at hv
  simp only [SignalPqxdh.Security.ReductionDsl.AuthPrf.letV, SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV, SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, mapComp, canonPrfHmacC, mapQueryComp,
    reSampC, wireEval, pure_bind] at hv
  split at hv
  · next hfind =>
    have hNoChal : ∀ ec ∈ st0.2.1, ec.1 ≠ av.2.1 := by
      intro ec hec heq
      dsimp only [SignalPqxdh.Security.ReductionDsl.AuthPrf.eFind,
        SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muChal] at hfind
      dsimp_eval_at hfind
      rw [List.take_of_length_le hChalLt.le] at hfind
      exact List.find?_eq_none.mp hfind ec hec ((muKeyIdEq_eval_iff _ _ _).mpr (by dsimp_eval; exact heq))
    rw [mem_support_bind_iff] at hv; obtain ⟨kr, hkr, hv⟩ := hv
    have hK := support_hmKeyIdC K hw _ _ kr hkr (by dsimp_eval; exact hOK)
    dsimp_eval_at hK
    rw [mem_support_bind_iff] at hv; obtain ⟨ct, -, hv⟩ := hv
    split at hv
    · rw [mem_support_bind_iff] at hv; obtain ⟨_, -, hv⟩ := hv
      simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv; dsimp_eval
      exact ⟨hK.1, hK.2.1, ⟨kr.1.2, hK.2.2.1⟩, hNoChal, hK.2.2.2.1, hK.2.2.2.2, fun h => nomatch h⟩
    · split at hv
      · next hreq =>
        simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv
        have hrjt : kr.1.1 = jt := by
          dsimp only [SignalPqxdh.Security.ReductionDsl.AuthPrf.natEq] at hreq; dsimp_eval_at hreq
          exact of_decide_eq_true hreq
        dsimp_eval
        exact ⟨hK.1, hK.2.1, ⟨kr.1.2, hK.2.2.1⟩, hNoChal, hK.2.2.2.1, hK.2.2.2.2, fun _ => hrjt⟩
      · simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv
        dsimp only [SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muMk, SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeys,
          SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muChal, SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muPend,
          List.length_cons]; dsimp_eval
        exact ⟨hK.1, hK.2.1, fun _ h => List.mem_cons_of_mem _ (hK.2.2.2.1 ▸ h), by rw [hK.2.2.2.1]; exact le_rfl, hK.2.2.2.2⟩
  · next e' _ =>
    simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv; dsimp_eval
    exact ⟨hOK, fun _ h => h, fun _ h => h, Nat.le_succ _, rfl⟩

/-- Closed evaluator for `Comp pqxdhOps pqPrimIface` lifted into `reSampC fp (canonPrfHmacC ...)`:
stepping through `letV` / `bindV` / `ite` / `caseOptV` / `caseSumV` / `ret` avoids unfolding `tlPrfHmac`. -/
private noncomputable def evalHmPrim {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (ρ : Env (embedCtx Γ)) :
    OracleComp (unifSpec + wireSpec (reSampI pqPrfHmacIface (pqBaseSampFn w hw))) (embedTy t).denote :=
  wireEval (reSampC (pqBaseSampFn w hw)
    (canonPrfHmacC tightWidths (mapComp tlPrfHmac (SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp c)))) ρ

private theorem support_evalHmPrim_ret {w : ℕ} {hw : 0 < w} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {e : Expr pqxdhOps Γ t} {ρ : Env (embedCtx Γ)} {y : (embedTy t).denote}
    (hy : y ∈ support (evalHmPrim hw (.ret e) ρ)) : y = (mapExpr e).eval ρ := by
  have h0 : evalHmPrim hw (.ret e) ρ = pure ((mapExpr e).eval ρ) := rfl
  rwa [h0, support_pure, Set.mem_singleton_iff] at hy

private theorem support_evalHmPrim_letV_keep {w : ℕ} {hw : 0 < w} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote}
    (hy : y ∈ support (evalHmPrim hw (SignalPqxdh.Security.ReductionDsl.AuthPrf.letV e k) ρ)) :
    ∃ x : (embedTy a).denote, x = (mapExpr e).eval ρ ∧ y ∈ support (evalHmPrim hw (k .zero) (.cons x ρ)) := by
  have h0 : evalHmPrim hw (SignalPqxdh.Security.ReductionDsl.AuthPrf.letV e k) ρ =
      (pure ((mapExpr e).eval ρ) >>= fun x => evalHmPrim hw (k .zero) (.cons x ρ)) := rfl
  exact ⟨(mapExpr e).eval ρ, rfl, (h0.trans (pure_bind _ _)) ▸ hy⟩

private theorem support_evalHmPrim_bindV {w : ℕ} {hw : 0 < w} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote}
    (hy : y ∈ support (evalHmPrim hw (SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV c k) ρ)) :
    ∃ x ∈ support (evalHmPrim hw c ρ), y ∈ support (evalHmPrim hw (k .zero) (.cons x ρ)) :=
  (mem_support_bind_iff _ _ _).mp (show y ∈ support (evalHmPrim hw c ρ >>= fun x => evalHmPrim hw (k .zero) (.cons x ρ)) from hy)

private theorem support_evalHmPrim_ite {w : ℕ} {hw : 0 < w} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {b : Expr pqxdhOps Γ .bool} {c d : Comp pqxdhOps pqPrimIface Γ t}
    {ρ : Env (embedCtx Γ)} {y : (embedTy t).denote}
    (hy : y ∈ support (evalHmPrim hw (.ite b c d) ρ)) :
    ((mapExpr b).eval ρ = true ∧ y ∈ support (evalHmPrim hw c ρ)) ∨
      ((mapExpr b).eval ρ = false ∧ y ∈ support (evalHmPrim hw d ρ)) := by
  have hy' : y ∈ support (if (mapExpr b).eval ρ = true then evalHmPrim hw c ρ else evalHmPrim hw d ρ) := hy
  cases hb : (mapExpr b).eval ρ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hy'
  · exact Or.inr ⟨rfl, hy'⟩
  · exact Or.inl ⟨rfl, hy'⟩

private theorem support_evalHmPrim_caseOptV {w : ℕ} {hw : 0 < w} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ (.opt a)} {n : Comp pqxdhOps pqPrimIface Γ b}
    {s : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {y : (embedTy b).denote}
    (hy : y ∈ support (evalHmPrim hw (SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV e n s) ρ)) :
    ((mapExpr e).eval ρ = none ∧ y ∈ support (evalHmPrim hw n ρ)) ∨
      ∃ v, (mapExpr e).eval ρ = some v ∧ y ∈ support (evalHmPrim hw (s .zero) (.cons v ρ)) := by
  dsimp only [evalHmPrim, SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, mapComp, canonPrfHmacC, mapQueryComp,
    reSampC, wireEval] at hy
  rcases he : (mapExpr e).eval ρ with _ | v <;> simp only [he] at hy
  · exact Or.inl ⟨rfl, hy⟩
  · exact Or.inr ⟨v, rfl, hy⟩

private theorem support_evalHmPrim_caseSumV {w : ℕ} {hw : 0 < w} {Γ : List (Ty pqSig)} {a b c : Ty pqSig}
    {e : Expr pqxdhOps Γ (.sum a b)} {l : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) c}
    {r : Var (b :: Γ) b → Comp pqxdhOps pqPrimIface (b :: Γ) c}
    {ρ : Env (embedCtx Γ)} {y : (embedTy c).denote}
    (hy : y ∈ support (evalHmPrim hw (SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV e l r) ρ)) :
    (∃ v, (mapExpr e).eval ρ = .inl v ∧ y ∈ support (evalHmPrim hw (l .zero) (.cons v ρ))) ∨
      (∃ v, (mapExpr e).eval ρ = .inr v ∧ y ∈ support (evalHmPrim hw (r .zero) (.cons v ρ))) := by
  dsimp only [evalHmPrim, SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, mapComp, canonPrfHmacC, mapQueryComp,
    reSampC, wireEval] at hy
  rcases he : (mapExpr e).eval ρ with v | v <;> simp only [he] at hy
  · exact Or.inl ⟨v, rfl, hy⟩
  · exact Or.inr ⟨v, rfl, hy⟩

private abbrev HmSt : Ty pqAtomicSig :=
  .prod (.prod (embedTy SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmStTy) roBothAvlTy) shA

private noncomputable def hmP0 (f : SampFn pqPrfHmacIface) :
    (unifSpec + wireSpec (reSampI pqPrfHmacIface f)).Domain → Bool :=
  wirePred ((pqPrfHmacWireSecW tightWidths).reSamp f) (intChalPreds 0)

private theorem hmP0_inl (f : SampFn pqPrfHmacIface) (u0 : ℕ) : ¬(hmP0 f (.inl u0) = true) := by
  simp [hmP0, wirePred]

private theorem hmP0_wt (f : SampFn pqPrfHmacIface) (g : (reSampI pqPrfHmacIface f).Tag)
    (x : ((reSampI pqPrfHmacIface f).dom g).denote) (h : hmP0 f (.inr ⟨g, x⟩) = true) :
    1 ≤ wtHmPrf g := by
  rcases g with _ | _
  · simp [hmP0, wirePred, WireSec.reSamp, pqPrfHmacWireSecW, intChalPreds] at h
  · exact le_rfl

private def HmStateInv (onUsed recvUsed chalRem : ℕ) (st : HmSt.denote) : Prop :=
  let jt := st.1.1.1; let mst := st.1.1.2.2
  chalRem ≤ 1 ∧ MuKeysOK mst.1 ∧ mst.2.1.length ≤ onUsed ∧ mst.2.2.1.length ≤ recvUsed ∧
  (chalRem = 0 → ∃ ek ∈ mst.1, ek.2.1 = jt ∧ ∃ ec ∈ mst.2.1, ec.1 = ek.1)

private noncomputable def hmPendLen (st : HmSt.denote) : ℕ := st.1.1.2.2.2.2.1.length
attribute [local irreducible] hmPendLen

private theorem evalHmPrim_eq {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (ρ : Env (embedCtx Γ)) :
    evalHmPrim hw c ρ = wireEval (reSampC (pqBaseSampFn w hw)
      (canonPrfHmacC tightWidths (mapComp tlPrfHmac (SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp c)))) ρ := rfl

private theorem wireEval_canonHm_map_bindV_liftPrim {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps SignalPqxdh.LegacyCosted.pqPrfHmacIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) :
    wireEval (reSampC (pqBaseSampFn w hw) (mapQueryComp (CanonComp.canonPrfHmacQuery tightWidths)
      (mapComp tlPrfHmac (SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
        (SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp c) k)))) ρ =
    (evalHmPrim hw c ρ >>= fun x =>
      wireEval (reSampC (pqBaseSampFn w hw) (mapQueryComp (CanonComp.canonPrfHmacQuery tightWidths)
        (mapComp tlPrfHmac (k .zero)))) (.cons x ρ)) := rfl

private theorem wireEval_canonHm_hmPostRunC_inl {w : ℕ} (hw : 0 < w) (K_on : ℕ) {Δ : List (Ty pqSig)}
    (jt : Var Δ .nat) (pre : Var Δ SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy)
    (sh : Var Δ SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) (ρ : Env (embedCtx Δ))
    (r0 : (embedTy (.prod SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmResTy
      SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)).denote)
    (hpre : ρ.get (embedVar pre) = .inl r0) :
    wireEval (reSampC (pqBaseSampFn w hw) (mapQueryComp (CanonComp.canonPrfHmacQuery tightWidths)
      (mapComp tlPrfHmac (hmPostRunC K_on jt pre sh)))) ρ =
    pure ((r0.1.1.1, (ρ.get (embedVar jt), (r0.1.1.2, r0.1.2))), r0.2) := by
  dsimp only [hmPostRunC, SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.v, SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk,
    mapComp, mapQueryComp, reSampC, wireEval, mapExpr, embedVar, Expr.eval]
  rw [hpre]; rfl

private theorem wireEval_canonHm_hmPostRunC_inr_none {w : ℕ} (hw : 0 < w) (K_on : ℕ) {Δ : List (Ty pqSig)}
    (jt : Var Δ .nat) (pre : Var Δ SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy)
    (sh : Var Δ SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) (ρ : Env (embedCtx Δ))
    (c0 : (embedTy SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmSendContTy).denote)
    (hpre : ρ.get (embedVar pre) = .inr (c0, none)) :
    let Ctx1 : List (Ty pqSig) :=
      .prod SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmSendContTy (.opt (SignalPqxdh.LegacyCosted.B 32)) :: Δ
    let pNone : (embedTy (.prod SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmSendContTy
      (.opt (SignalPqxdh.LegacyCosted.B 32)))).denote := (c0, none)
    wireEval (reSampC (pqBaseSampFn w hw) (mapQueryComp (CanonComp.canonPrfHmacQuery tightWidths)
      (mapComp tlPrfHmac (hmPostRunC K_on jt pre sh)))) ρ =
    (wireEval (Comp.query (I := reSampI pqPrfHmacIface (pqBaseSampFn w hw)) (Γ := embedCtx Ctx1)
        (Sum.inr tightWidths.hmac)
        (CanonComp.widenPBE (Γ := embedCtx Ctx1) 24839 tightWidths.hmac
          (mapExpr (SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmContX0E
            (.fst (SignalPqxdh.Security.ReductionDsl.AuthPrf.v (Var.zero : Var Ctx1 _)))))))
      (.cons pNone ρ) >>= fun (tVal : (embedTy (SignalPqxdh.LegacyCosted.B 32)).denote) =>
      evalHmPrim hw (SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPostHC K_on sh
          (.pair (.fst (.var (.succ .zero))) (.var .zero))) (.cons tVal (.cons pNone ρ)) >>= fun r0 =>
        pure ((r0.1.1.1, (ρ.get (embedVar jt), (r0.1.1.2, r0.1.2))), r0.2)) := by
  intro Ctx1 pNone
  dsimp only [hmPostRunC, SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV, SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.queryHmacEval, mapComp, mapQueryComp,
    canonPrfHmacQuery, reSampC, wireEval]; dsimp_eval; rw [hpre]; rfl

private theorem wireEval_canonHm_hmPostRunC_inr_some {w : ℕ} (hw : 0 < w) (K_on : ℕ) {Δ : List (Ty pqSig)}
    (jt : Var Δ .nat) (pre : Var Δ SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy)
    (sh : Var Δ SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy) (ρ : Env (embedCtx Δ))
    (c0 : (embedTy SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmSendContTy).denote)
    (tSome : (embedTy (SignalPqxdh.LegacyCosted.B 32)).denote)
    (hpre : ρ.get (embedVar pre) = .inr (c0, some tSome)) :
    let pSome : (embedTy (.prod SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmSendContTy
      (.opt (SignalPqxdh.LegacyCosted.B 32)))).denote := (c0, some tSome)
    wireEval (reSampC (pqBaseSampFn w hw) (mapQueryComp (CanonComp.canonPrfHmacQuery tightWidths)
      (mapComp tlPrfHmac (hmPostRunC K_on jt pre sh)))) ρ =
    (evalHmPrim hw (SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPostHC K_on sh
        (.pair (.fst (.var (.succ .zero))) (.var .zero))) (.cons tSome (.cons pSome ρ)) >>= fun r0 =>
      pure ((r0.1.1.1, (ρ.get (embedVar jt), (r0.1.1.2, r0.1.2))), r0.2)) := by
  intro pSome
  dsimp only [hmPostRunC, SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV, SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
    mapComp, mapQueryComp, reSampC, wireEval]; dsimp_eval; rw [hpre]; exact pure_bind _ _

private theorem evalHmPrim_queriesLeave_zero {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (ρ : Env (embedCtx Γ)) (rem : ℕ) :
    QueriesLeave (hmP0 (pqBaseSampFn w hw)) (fun x r => r = rem ∧ x ∈ support (evalHmPrim hw c ρ))
      (evalHmPrim hw c ρ) rem :=
  queriesLeave_of_zero
    ((wireEval_weighted_queryBound (P := fun q => hmP0 (pqBaseSampFn w hw) q = true) wtHmPrf
      (hmP0_inl _) (hmP0_wt _) _ _).mono
      ((reSampC_queries_wtPrf (I := pqPrfHmacIface) wtHmPrf (pqBaseSampFn w hw) _).trans
        ((canonPrfHmacC_queries_wtHmPrf tightWidths _).trans (mapComp_tlPrfHmac_liftPrim_wtHmPrf_zero c))).le)
    (fun _ hx => ⟨rfl, hx⟩)

attribute [local irreducible] evalHmPrim

private theorem hmFinish_queryBound {S : Setup} {b : QueryBudget} (fp : SampFn pqPrfHmacIface)
    (st : HmSt.denote) (b' : Bool) :
    IsQueryBoundP (wireEval (reSampC fp (canonPrfHmacC tightWidths
        (shadowFstC (sh := shA) (prfHmacKindFinishC (AuthKindFuels.ofBudget S b)))))
        (.cons st (.cons b' .nil)))
      (fun q => hmP0 fp q = true) st.1.1.2.2.2.2.1.length := by
  have hStep1 := wireEval_mapQ_shadowFstC (CanonComp.canonPrfHmacQuery tightWidths) canonPrfHmacQ_compRename
    fp (prfHmacKindFinishC (AuthKindFuels.ofBudget S b)) st (.cons b' .nil)
  have hStep2 : wireEval (reSampC fp (canonPrfHmacC tightWidths
      (prfHmacKindFinishC (AuthKindFuels.ofBudget S b)))) (.cons st.1 (.cons b' .nil)) =
    wireEval (reSampC fp (canonPrfHmacC tightWidths (compRename dropShadow1 (mapComp tlPrfHmac
        (SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmFinishC (AuthKindFuels.ofBudget S b).K_on)))))
      (.cons st.1.1 (.cons st.1 (.cons b' .nil))) := by
    dsimp only [prfHmacKindFinishC, canonPrfHmacC, mapQueryComp, reSampC, wireEval, Expr.eval,
      env_get_zero, ReductionDsl.Expr.v0]; exact pure_bind _ _
  have hStep3 := wireEval_mapQ_dropShadow1 (CanonComp.canonPrfHmacQuery tightWidths) canonPrfHmacQ_compRename
    fp (mapComp tlPrfHmac (SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmFinishC
      (AuthKindFuels.ofBudget S b).K_on)) st.1.1 st.1 (.cons b' .nil)
  refine (congrArg (fun m => IsQueryBoundP m (fun q => hmP0 fp q = true) st.1.1.2.2.2.2.1.length)
    (hStep1.trans (hStep2.trans hStep3))).mpr ?_
  simp only [SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmFinishC, SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.mapMV, mapComp, mapQueryComp,
    reSampC, wireEval, pure_bind]
  have hMap : ∀ (α β : Type) (xs : List α)
      (body : α → OracleComp (unifSpec + wireSpec (reSampI pqPrfHmacIface fp)) β),
      (∀ x, IsQueryBoundP (body x) (fun q => hmP0 fp q = true) 1) →
      IsQueryBoundP (mapML body xs) (fun q => hmP0 fp q = true) xs.length := by
    intro α β xs body hB
    induction xs with
    | nil => exact isQueryBoundP_pure _ _ _
    | cons x xs ih =>
        simp only [mapML, List.length_cons]
        exact isQueryBoundP_bind_le' (hB x)
          (fun _ _ => isQueryBoundP_bind_le' ih (fun _ _ => isQueryBoundP_pure _ _ _) (Nat.add_zero _).le) (by omega)
  refine isQueryBoundP_bind_le' ((hMap _ _ _ _ fun _ => isQueryBoundP_bind_le'
    (by
      split
      · exact (wireEval_weighted_queryBound (P := fun q => hmP0 fp q = true) wtHmPrf (hmP0_inl fp) (hmP0_wt fp) _ _).mono (Nat.zero_le 1)
      · exact wireEval_weighted_queryBound (P := fun q => hmP0 fp q = true) wtHmPrf (hmP0_inl fp) (hmP0_wt fp)
          (Comp.query (I := reSampI pqPrfHmacIface fp) (Sum.inr tightWidths.hmac) _) _)
    (fun _ _ => isQueryBoundP_pure _ _ 0) (Nat.add_zero _).le).mono ?_)
    (fun _ _ => isQueryBoundP_pure _ _ 0) (Nat.add_zero _).le
  refine (List.length_take_le' _ _).trans ?_
  simp only [SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.dedupE, SignalPqxdh.Security.ReductionDsl.AuthPrf.eMap,
    SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muPend, mapExpr, embedVar, Expr.eval, Env.get,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.v, SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk]
  refine (foldr_ite_cons_length_le _ _).trans ((List.length_take_le' _ _).trans ?_)
  rw [List.length_map]; exact List.length_take_le' _ _

private theorem hmZeroArm_queriesLeave {S : Setup} (fp : SampFn pqPrfHmacIface) {arg : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqPrfHmacIface
      [arg, .prod (embedTy SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmStTy) roBothAvlTy, (authCodec S).Q]
      (.prod (authCodec S).R (.prod (embedTy SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmStTy) roBothAvlTy)))
    (hq0 : arm.queries wtHmPrf (fun _ => 0) = 0)
    (onUsed recvUsed chalRem rem : ℕ) (st : HmSt.denote) (t0 : AuthQuery S)
    (hInv : HmStateInv onUsed recvUsed chalRem st) (hRem : S.N_recv_tot + chalRem ≤ rem)
    (hpres : ∀ (xv : arg.denote) p,
      p ∈ support (wireEval (reSampC fp (canonPrfHmacC tightWidths arm)) (.cons xv (.cons st.1 (.cons ((authCodec S).qenc t0) .nil)))) →
      p.2.1.1 = st.1.1.1 ∧ p.2.1.2.2 = st.1.1.2.2)
    (xv : arg.denote) :
    QueriesLeave (hmP0 fp)
      (fun (p : ((authCodec S).R.prod HmSt).denote) r => ∃ chalRem',
        HmStateInv (onUsed + if isGameKind (authGame S) 0 (.inr t0) then 1 else 0)
          (recvUsed + if isAuthRecvQuery (.inr t0) then 1 else 0) chalRem' p.2 ∧ S.N_recv_tot + chalRem' ≤ r)
      (wireEval (reSampC fp (canonPrfHmacC tightWidths (shadowArmC (sh := shA) arm)))
        (.cons xv (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem :=
  zeroShadowArm_queriesLeave (CanonComp.canonPrfHmacQuery tightWidths) canonPrfHmacQ_compRename
    fp (hmP0 fp) wtHmPrf (hmP0_inl fp) (hmP0_wt fp) (canonPrfHmacC_queries_wtHmPrf tightWidths)
    arm hq0 xv st (.cons ((authCodec S).qenc t0) .nil) rem fun r0 hr0 => by
      obtain ⟨hj, hm⟩ := hpres xv r0 hr0
      obtain ⟨hc1, hk, hcl, hpl, hch⟩ := hInv
      refine ⟨chalRem, ?_, hRem⟩
      dsimp only [HmStateInv] at *; rw [hj, hm]
      exact ⟨hc1, hk, hcl.trans (Nat.le_add_right _ _), hpl.trans (Nat.le_add_right _ _), hch⟩

private theorem hmBaseArm_queriesLeave {S : Setup} (fp : SampFn pqPrfHmacIface) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)}
      [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      Var Γ₁ SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy → Var Γ₂ arg →
      Comp pqxdhOps pqPrimIface Δ SignalPqxdh.Security.ReductionDsl.AuthPrf.RSF)
    (onUsed recvUsed chalRem rem : ℕ) (st : HmSt.denote) (t0 : AuthQuery S)
    (hInv : HmStateInv onUsed recvUsed chalRem st) (hRem : S.N_recv_tot + chalRem ≤ rem)
    (xv : (embedTy arg).denote) :
    QueriesLeave (hmP0 fp)
      (fun (p : ((authCodec S).R.prod HmSt).denote) r => ∃ chalRem',
        HmStateInv (onUsed + if isGameKind (authGame S) 0 (.inr t0) then 1 else 0)
          (recvUsed + if isAuthRecvQuery (.inr t0) then 1 else 0) chalRem' p.2 ∧ S.N_recv_tot + chalRem' ≤ r)
      (wireEval (reSampC fp (canonPrfHmacC tightWidths (shadowArmC (sh := shA) (hmBaseArmC S step))))
        (.cons xv (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem := by
  refine hmZeroArm_queriesLeave fp _ ?_ onUsed recvUsed chalRem rem st t0 hInv hRem ?_ xv
  · dsimp only [hmBaseArmC, liftPrfHmac1, Comp.queries]; rw [Nat.zero_add, Nat.add_zero]
    exact (compRename_queries (I := pqPrfHmacIface) wtHmPrf (fun _ => 0) dropShadow0 _).trans
      (mapComp_tlPrfHmac_liftPrim_wtHmPrf_zero _)
  · intro _ p hp; dsimp only [hmBaseArmC] at hp
    obtain ⟨_, -, hp1⟩ := support_wireEval_mapQ_bind (CanonComp.canonPrfHmacQuery tightWidths) fp hp
    have hpEq := support_wireEval_mapQ_ret (CanonComp.canonPrfHmacQuery tightWidths) fp hp1
    subst hpEq; exact ⟨rfl, rfl⟩

private def prfHmOnlineArmC (S : Setup) (F : AuthKindFuels) {arg : Ty pqSig}
    (preStep : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
      [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
      [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
      [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₄ Δ]
      [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₅ Δ],
      Var Γ₁ .nat → Var Γ₂ SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy →
      Var Γ₃ SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy →
      Var Γ₄ arg → Var Γ₅ SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy →
      Comp pqxdhOps pqPrimIface Δ SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy) :
    Comp pqAtomicOps pqPrfHmacIface
      [embedTy arg, HmSt, (authCodec S).Q]
      (.prod (authCodec S).R HmSt) :=
  shadowBindC (t := embedTy (.prod SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy
      SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmStTy))
    (liftPrfHmac1
      (SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.fst (.var .zero))) fun s =>
       SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
       SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)) fun jt =>
       SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.fst (.snd (SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))) fun fhst =>
       SignalPqxdh.Security.ReductionDsl.AuthPrf.letV (.snd (.snd (SignalPqxdh.Security.ReductionDsl.AuthPrf.v s))) fun mst =>
       SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
         (SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
           (preStep jt fhst mst x sh)) fun _pre =>
       hmPostRunC F.K_on (.succ (.succ (.succ .zero))) .zero
         (.succ (.succ (.succ (.succ .zero)))))
      (.pair (.pair (.fst .v1) .v0) .v2))
    (.bind (syncRoBothC F.K_cap
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.fixedRoCacheE (.fst (.snd (.snd .v0))))
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.fixedRootRoCacheE (.fst (.snd (.snd .v0))))
        (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))

private theorem hmSendArm_queriesLeave {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 0 < w)
    (opk : Bool) (onUsed recvUsed chalRem rem : ℕ) (st : HmSt.denote) (t0 : AuthQuery S)
    (hInv : HmStateInv onUsed recvUsed chalRem st)
    (hOnLt : isGameKind (authGame S) 0 (.inr t0) = true → onUsed < min b.q_on b.q_total)
    (hRem : S.N_recv_tot + chalRem ≤ rem)
    (xv : (embedTy SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy).denote)
    (hKind0 : isGameKind (authGame S) 0 (.inr t0) = true) :
    let F := AuthKindFuels.ofBudget S b
    QueriesLeave (hmP0 (pqBaseSampFn w hw))
      (fun (p : ((authCodec S).R.prod HmSt).denote) r => ∃ chalRem',
        HmStateInv (onUsed + if isGameKind (authGame S) 0 (.inr t0) then 1 else 0)
          (recvUsed + if isAuthRecvQuery (.inr t0) then 1 else 0) chalRem' p.2 ∧ S.N_recv_tot + chalRem' ≤ r)
      (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths
        (prfHmOnlineArmC S F (fun jt fhst mst x sh => hmSendKC S F.K_on F.K_ro opk jt fhst mst x sh))))
        (.cons xv (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem := by
  intro F; dsimp only [prfHmOnlineArmC]
  have hOnK : st.1.1.2.2.2.1.length < F.K_on := by
    have := hInv.2.2.1; have := hOnLt hKind0; have : F.K_on = min b.q_on b.q_total := by dsimp only [F, AuthKindFuels.ofBudget]; omega
    omega
  let PostArm : ((authCodec S).R.prod HmSt).denote → ℕ → Prop := fun p r => ∃ chalRem',
    HmStateInv (onUsed + if isGameKind (authGame S) 0 (.inr t0) then 1 else 0)
      (recvUsed + if isAuthRecvQuery (.inr t0) then 1 else 0) chalRem' p.2 ∧ S.N_recv_tot + chalRem' ≤ r
  let MidPre : ((embedTy (.prod SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy
      SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmStTy)).prod shA).denote → ℕ → Prop :=
    fun v1 r => ∃ chalRem', chalRem' ≤ 1 ∧ MuKeysOK v1.1.2.2.2.1 ∧
      v1.1.2.2.2.2.1.length ≤ onUsed + 1 ∧ v1.1.2.2.2.2.2.1.length ≤ recvUsed ∧
      (chalRem' = 0 → ∃ ek ∈ v1.1.2.2.2.1, ek.2.1 = v1.1.2.1 ∧ ∃ ec ∈ v1.1.2.2.2.2.1, ec.1 = ek.1) ∧
      S.N_recv_tot + chalRem' ≤ r
  refine (congrArg (fun m => QueriesLeave (hmP0 (pqBaseSampFn w hw)) PostArm m rem)
    (wireEval_mapQ_shadowBindC (CanonComp.canonPrfHmacQuery tightWidths) canonPrfHmacQ_compRename
      (pqBaseSampFn w hw) _ _ xv st (.cons ((authCodec S).qenc t0) .nil))).mpr ?_
  refine queriesLeave_bind (Mid := MidPre) ?_ ?_
  · refine (congrArg (fun m => QueriesLeave (hmP0 (pqBaseSampFn w hw)) MidPre m rem)
      (wireEval_mapQ_lift1 (CanonComp.canonPrfHmacQuery tightWidths) canonPrfHmacQ_compRename
        (pqBaseSampFn w hw) _ _ _)).mpr ?_
    dsimp only [Expr.eval, env_get_zero, env_get_succ, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2]
    iterate 6 rw [wireEval_canonHm_map_letV (pqBaseSampFn w hw)]
    rw [wireEval_canonHm_map_bindV_liftPrim]; dsimp_eval
    refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ rem) fun pre r_pre ⟨hrEq, hpre⟩ => ?_
    subst r_pre
    have hPreRel : match pre with
        | .inl (((_, _), mst'), _) =>
            MuKeysOK mst'.1 ∧ (∀ ek ∈ st.1.1.2.2.1, ek ∈ mst'.1) ∧ (∀ ec ∈ st.1.1.2.2.2.1, ec ∈ mst'.2.1) ∧
            mst'.2.1.length ≤ st.1.1.2.2.2.1.length + 1 ∧ mst'.2.2.1 = st.1.1.2.2.2.2.1
        | .inr ((_, _, _, _, _, (i', r', _, _, st1)), tag?) =>
            MuKeysOK st1.1 ∧ (∀ ek ∈ st.1.1.2.2.1, ek ∈ st1.1) ∧ (∃ mk, (i', (r', mk)) ∈ st1.1) ∧
            (∀ ec ∈ st.1.1.2.2.2.1, ec.1 ≠ i') ∧ st1.2.1 = st.1.1.2.2.2.1 ∧
            st1.2.2.1 = st.1.1.2.2.2.2.1 ∧ (tag? = none → r' = st.1.1.1) := by
      unfold hmSendKC at hpre
      rcases support_evalHmPrim_ite hpre with ⟨_, hpre⟩ | ⟨_, hpre⟩
      · have h := support_evalHmPrim_ret hpre; subst h
        exact ⟨hInv.2.1, fun _ h => h, fun _ h => h, Nat.le_succ _, rfl⟩
      · obtain ⟨p?, _, hpre⟩ := support_evalHmPrim_bindV hpre
        rcases support_evalHmPrim_caseOptV hpre with ⟨_, hpre⟩ | ⟨p0, _, hpre⟩
        · have h := support_evalHmPrim_ret hpre; subst h
          exact ⟨hInv.2.1, fun _ h => h, fun _ h => h, Nat.le_succ _, rfl⟩
        · unfold SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmSendTailHC at hpre
          iterate 5 (obtain ⟨_, -, hpre⟩ := support_evalHmPrim_letV_keep hpre)
          rcases support_evalHmPrim_ite hpre with ⟨_, hpre⟩ | ⟨_, hpre⟩
          · obtain ⟨e0, he0, hpre⟩ := support_evalHmPrim_bindV hpre
            have hEnc := support_hmEncPreIdC F.K_on hw _ _ e0 (evalHmPrim_eq hw _ _ ▸ he0)
              (by dsimp_eval; exact hInv.2.1) (by dsimp_eval; exact hOnK)
            dsimp_eval_at hEnc
            rcases support_evalHmPrim_caseSumV hpre with ⟨l0, hl0, hpre⟩ | ⟨c0, hc0, hpre⟩
            · dsimp_eval_at hl0; subst hl0
              obtain ⟨_, -, hpre⟩ := support_evalHmPrim_bindV hpre
              have h := support_evalHmPrim_ret hpre; subst h; dsimp_eval; exact hEnc
            · dsimp_eval_at hc0; subst hc0
              have h := support_evalHmPrim_ret hpre; subst h
              rcases c0 with ⟨⟨i', r', ad', ct', st1⟩, tag?⟩; dsimp_eval; exact hEnc
          · iterate 3 (obtain ⟨_, -, hpre⟩ := support_evalHmPrim_bindV hpre)
            have h := support_evalHmPrim_ret hpre; subst h; dsimp_eval
            exact ⟨hInv.2.1, fun _ h => h, fun _ h => h, Nat.le_succ _, rfl⟩
    rcases pre with ⟨⟨⟨resp, fhst'⟩, mst'⟩, sh'⟩ | ⟨⟨sid, bu, m01, p0, fhst', i', r', ad', ct', st1⟩, tag?⟩
    · refine (congrArg (fun m => QueriesLeave (hmP0 (pqBaseSampFn w hw)) MidPre m rem)
        (wireEval_canonHm_hmPostRunC_inl hw F.K_on _ _ _ _ _ rfl)).mpr ?_
      dsimp only [embedVar, env_get_zero, env_get_succ]
      refine queriesLeave_pure (hmP0 (pqBaseSampFn w hw)) ⟨chalRem, hInv.1, hPreRel.1, ?_, ?_, ?_, hRem⟩
      · show mst'.2.1.length ≤ onUsed + 1; have := hInv.2.2.1; have := hPreRel.2.2.2.1; omega
      · rw [hPreRel.2.2.2.2]; exact hInv.2.2.2.1
      · intro hc0; obtain ⟨ek, hek, hrk, ec, hec, heq⟩ := hInv.2.2.2.2 hc0
        exact ⟨ek, hPreRel.2.1 ek hek, hrk, ec, hPreRel.2.2.1 ec hec, heq⟩
    · have hPostStep : ∀ (tVal : (embedTy (SignalPqxdh.LegacyCosted.B 32)).denote)
          (optTag : (embedTy (.opt (SignalPqxdh.LegacyCosted.B 32))).denote)
          (chalRem' rBudget : ℕ),
          let pOpt : (embedTy (.prod SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmSendContTy
            (.opt (SignalPqxdh.LegacyCosted.B 32)))).denote :=
            ((sid, bu, m01, p0, fhst', i', r', ad', ct', st1), optTag)
          let preVal : (embedTy SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy).denote :=
            .inr ((sid, bu, m01, p0, fhst', i', r', ad', ct', st1), tag?)
          chalRem' ≤ 1 → S.N_recv_tot + chalRem' ≤ rBudget →
          (chalRem' = 0 → ∃ ek ∈ st1.1, ek.2.1 = st.1.1.1 ∧ (ek.1 = i' ∨ ∃ ec ∈ st1.2.1, ec.1 = ek.1)) →
          QueriesLeave (hmP0 (pqBaseSampFn w hw)) MidPre
            (evalHmPrim hw (SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPostHC
                (Γ₁ := [SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy,
                  SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy,
                  SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy, .nat,
                  SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy,
                  SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy,
                  SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmStTy,
                  .prod (.prod SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmStTy
                    SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy)
                    SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy])
                (Δ := [SignalPqxdh.LegacyCosted.B 32,
                  .prod SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmSendContTy
                    (.opt (SignalPqxdh.LegacyCosted.B 32)),
                  SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPreHTy,
                  SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy,
                  SignalPqxdh.Security.ReductionDsl.AuthPrf.authHybridStateFixedTy, .nat,
                  SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy,
                  SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy,
                  SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmStTy,
                  .prod (.prod SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmStTy
                    SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy)
                    SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy])
                F.K_on (.succ (.succ (.succ (.succ .zero)))) (.pair (.fst (.var (.succ .zero))) (.var .zero)))
              (.cons tVal (.cons pOpt (.cons preVal (.cons st.1.1.2.2 (.cons st.1.1.2.1 (.cons st.1.1.1
                (.cons st.2 (.cons xv (.cons st.1.1 (.cons (t := embedTy (.prod (.prod
                  SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmStTy SignalPqxdh.Security.ReductionDsl.AuthPrf.sendQTy)
                  SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)) ((st.1.1, xv), st.2) .nil))))))))))
              >>= fun r0 => pure ((r0.1.1.1, (st.1.1.1, (r0.1.1.2, r0.1.2))), r0.2)) rBudget := by
        intro tVal optTag chalRem' rBudget pOpt preVal hcr1 hcrB hcr0
        refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ rBudget) fun r0 r_post ⟨hr'Eq, hr0⟩ => ?_
        subst r_post
        unfold SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmPostHC at hr0
        obtain ⟨va, hva, hr0⟩ := support_evalHmPrim_letV_keep hr0
        obtain ⟨vc, hvc, hr0⟩ := support_evalHmPrim_letV_keep hr0
        iterate 6 (obtain ⟨_, -, hr0⟩ := support_evalHmPrim_letV_keep hr0)
        obtain ⟨venc, hvenc, hr0⟩ := support_evalHmPrim_letV_keep hr0
        have hvenc_eq : venc = (i', r', ad', ct', st1) := by
          dsimp only [pOpt] at hva hvc hvenc; dsimp_eval_at hva; dsimp_eval_at hvc; dsimp_eval_at hvenc; rw [hvenc, hvc, hva]
        obtain ⟨ep, hep, hr0⟩ := support_evalHmPrim_bindV hr0
        unfold SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.encPostC at hep
        obtain ⟨ea, hea, hep⟩ := support_evalHmPrim_letV_keep hep
        obtain ⟨ec, hec, hep⟩ := support_evalHmPrim_letV_keep hep
        obtain ⟨_, -, hep⟩ := support_evalHmPrim_letV_keep hep
        obtain ⟨ei, hei, hep⟩ := support_evalHmPrim_letV_keep hep
        iterate 3 (obtain ⟨_, -, hep⟩ := support_evalHmPrim_letV_keep hep)
        obtain ⟨est, hest, hep⟩ := support_evalHmPrim_letV_keep hep
        iterate 2 (obtain ⟨_, -, hep⟩ := support_evalHmPrim_letV_keep hep)
        obtain ⟨efa, hefa, hep⟩ := support_evalHmPrim_letV_keep hep
        obtain ⟨_, -, hep⟩ := support_evalHmPrim_letV_keep hep
        have hec_eq : ec = (i', r', ad', ct', st1) := by dsimp_eval_at hea; dsimp_eval_at hec; rw [hec, hea, hvenc_eq]
        have hei_eq : ei = i' := by dsimp_eval_at hei; rw [hei, hec_eq]
        have hest_eq : est = st1 := by dsimp_eval_at hest; rw [hest, hec_eq]
        have hefa_eq : efa.1 = st1.2.2.1 := by dsimp only [SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muPend] at hefa; dsimp_eval_at hefa; rw [hefa, hest_eq]
        have hepEq := support_evalHmPrim_ret hep; subst hepEq
        obtain ⟨_, -, hr0⟩ := support_evalHmPrim_bindV hr0
        have hr0Eq := support_evalHmPrim_ret hr0; subst hr0Eq
        dsimp only [SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muMk,
          SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeys,
          SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muChal]; dsimp_eval; rw [hest_eq, hei_eq]
        refine queriesLeave_pure (hmP0 (pqBaseSampFn w hw)) ⟨chalRem', hcr1, hPreRel.1, ?_, ?_, ?_, hcrB⟩
        · dsimp only [List.length_cons]; rw [hPreRel.2.2.2.2.1]; exact Nat.succ_le_succ hInv.2.2.1
        · dsimp only [SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.pendFilterE]; dsimp_eval
          refine (foldr_ite_cons_length_le _ _).trans ((List.length_take_le' F.K_on _).trans ?_)
          rw [hefa_eq, hPreRel.2.2.2.2.2.1]; exact hInv.2.2.2.1
        · intro hc0; obtain ⟨ek, hek, hrk, hOr⟩ := hcr0 hc0; refine ⟨ek, hek, hrk, ?_⟩
          rcases hOr with rfl | ⟨ec', hec', heq⟩
          · exact ⟨(ek.1, _), List.mem_cons_self, rfl⟩
          · exact ⟨ec', List.mem_cons_of_mem _ hec', heq⟩
      rcases tag? with _ | tSome
      · have hrjt : r' = st.1.1.1 := hPreRel.2.2.2.2.2.2 rfl
        obtain ⟨mk, hMemI⟩ := hPreRel.2.2.1
        have hChal1 : chalRem = 1 := by
          by_cases hc0 : chalRem = 0
          · exfalso; obtain ⟨ek, hek0, hrk, ec, hec0, heq⟩ := hInv.2.2.2.2 hc0
            exact hPreRel.2.2.2.1 ec hec0 (heq.trans (hPreRel.1.2 ek (hPreRel.2.1 ek hek0) (i', (r', mk)) hMemI (hrk.trans hrjt.symm)))
          · have := hInv.1; omega
        refine (congrArg (fun m => QueriesLeave (hmP0 (pqBaseSampFn w hw)) MidPre m rem)
          (wireEval_canonHm_hmPostRunC_inr_none hw F.K_on _ _ _ _ _ rfl)).mpr ?_
        dsimp only [embedVar, env_get_zero, env_get_succ]
        refine queriesLeave_bind (Mid := fun _ r' => S.N_recv_tot + 0 ≤ r')
          (queriesLeave_of_bound (k := 1)
            (wireEval_weighted_queryBound (P := fun q => hmP0 (pqBaseSampFn w hw) q = true) wtHmPrf
              (hmP0_inl _) (hmP0_wt _) (Comp.query (I := reSampI pqPrfHmacIface (pqBaseSampFn w hw))
                (Sum.inr tightWidths.hmac) _) _)
            (by omega) (fun _ _ _ h12 h => le_trans h h12) (fun _ _ => by omega))
          fun tVal rBudget hrB => hPostStep tVal none 0 rBudget (Nat.zero_le 1) hrB
            (fun _ => ⟨(i', (r', mk)), hMemI, hrjt, Or.inl rfl⟩)
      · refine (congrArg (fun m => QueriesLeave (hmP0 (pqBaseSampFn w hw)) MidPre m rem)
          (wireEval_canonHm_hmPostRunC_inr_some hw F.K_on _ _ _ _ _ _ rfl)).mpr ?_
        dsimp only [embedVar, env_get_zero, env_get_succ]
        exact hPostStep tSome (some tSome) chalRem rem hInv.1 hRem (fun hc0 => by
          obtain ⟨ek, hek0, hrk, ec, hec0, heq⟩ := hInv.2.2.2.2 hc0
          exact ⟨ek, hPreRel.2.1 ek hek0, hrk, Or.inr ⟨ec, hPreRel.2.2.2.2.1 ▸ hec0, heq⟩⟩)
  · rintro v1 r ⟨cr, hcr1, hk, hcl, hpl, hch, hrB⟩
    refine shadowSyncRet_queriesLeave (CanonComp.canonPrfHmacQuery tightWidths) (pqBaseSampFn w hw)
      (hmP0 _) wtHmPrf (hmP0_inl _) (hmP0_wt _) (canonPrfHmacC_queries_wtHmPrf tightWidths) _
      (syncRoBothC_queries_zero (I := pqPrfHmacIface) wtHmPrf F.K_cap _ _ _) _ _ _ _ fun _ => ?_
    have hKindEq : (if isGameKind (authGame S) 0 (.inr t0) then 1 else 0) = 1 := by simp [hKind0]
    refine ⟨cr, ⟨hcr1, hk, ?_, hpl.trans (Nat.le_add_right _ _), hch⟩, hrB⟩
    dsimp only [Expr.eval, env_get_zero, env_get_succ, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1]; omega

private theorem hmRecvArm_queriesLeave {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 0 < w)
    (opk : Bool) (onUsed recvUsed chalRem rem : ℕ) (st : HmSt.denote) (t0 : AuthQuery S)
    (hInv : HmStateInv onUsed recvUsed chalRem st) (hRem : S.N_recv_tot + chalRem ≤ rem)
    (xv : (embedTy SignalPqxdh.Security.ReductionDsl.AuthPrf.recvQTy).denote)
    (hRecvT : SignalPqxdh.isAuthRecvQuery (.inr t0)) :
    let F := AuthKindFuels.ofBudget S b
    QueriesLeave (hmP0 (pqBaseSampFn w hw))
      (fun (p : ((authCodec S).R.prod HmSt).denote) r => ∃ chalRem',
        HmStateInv (onUsed + if isGameKind (authGame S) 0 (.inr t0) then 1 else 0)
          (recvUsed + if isAuthRecvQuery (.inr t0) then 1 else 0) chalRem' p.2 ∧ S.N_recv_tot + chalRem' ≤ r)
      (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths
        (prfHmOnlineArmC S F (fun jt fhst mst x sh => hmRecvKC S F.K_on F.K_ro opk jt fhst mst x sh))))
        (.cons xv (.cons st (.cons ((authCodec S).qenc t0) .nil)))) rem := by
  intro F; dsimp only [prfHmOnlineArmC]
  let PostArm : ((authCodec S).R.prod HmSt).denote → ℕ → Prop := fun p r => ∃ chalRem',
    HmStateInv (onUsed + if isGameKind (authGame S) 0 (.inr t0) then 1 else 0)
      (recvUsed + if isAuthRecvQuery (.inr t0) then 1 else 0) chalRem' p.2 ∧ S.N_recv_tot + chalRem' ≤ r
  let MidPre : ((embedTy (.prod SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy
      SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmStTy)).prod shA).denote → ℕ → Prop :=
    fun v1 r => MuKeysOK v1.1.2.2.2.1 ∧ (∀ ek ∈ st.1.1.2.2.1, ek ∈ v1.1.2.2.2.1) ∧
      v1.1.2.2.2.2.1 = st.1.1.2.2.2.1 ∧ v1.1.2.2.2.2.2.1.length ≤ recvUsed + 1 ∧
      v1.1.2.1 = st.1.1.1 ∧ r = rem
  refine (congrArg (fun m => QueriesLeave (hmP0 (pqBaseSampFn w hw)) PostArm m rem)
    (wireEval_mapQ_shadowBindC (CanonComp.canonPrfHmacQuery tightWidths) canonPrfHmacQ_compRename
      (pqBaseSampFn w hw) _ _ xv st (.cons ((authCodec S).qenc t0) .nil))).mpr ?_
  refine queriesLeave_bind (Mid := MidPre) ?_ ?_
  · refine (congrArg (fun m => QueriesLeave (hmP0 (pqBaseSampFn w hw)) MidPre m rem)
      (wireEval_mapQ_lift1 (CanonComp.canonPrfHmacQuery tightWidths) canonPrfHmacQ_compRename
        (pqBaseSampFn w hw) _ _ _)).mpr ?_
    dsimp only [Expr.eval, env_get_zero, env_get_succ, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2]
    iterate 6 rw [wireEval_canonHm_map_letV (pqBaseSampFn w hw)]
    rw [wireEval_canonHm_map_bindV_liftPrim]; dsimp_eval
    refine queriesLeave_bind (evalHmPrim_queriesLeave_zero hw _ _ rem) fun pre r_pre ⟨hrEq, hpre⟩ => ?_
    subst r_pre
    unfold hmRecvKC at hpre
    obtain ⟨d?, _, hpre⟩ := support_evalHmPrim_bindV hpre
    rcases support_evalHmPrim_caseOptV hpre with ⟨_, hpre⟩ | ⟨d0, _, hpre⟩
    · have h := support_evalHmPrim_ret hpre; subst h
      refine (congrArg (fun m => QueriesLeave (hmP0 (pqBaseSampFn w hw)) MidPre m rem)
        (wireEval_canonHm_hmPostRunC_inl hw F.K_on _ _ _ _ _ rfl)).mpr ?_
      dsimp_eval
      exact queriesLeave_pure (hmP0 (pqBaseSampFn w hw)) ⟨hInv.2.1, fun _ h => h, rfl, hInv.2.2.2.1.trans (Nat.le_succ _), rfl, rfl⟩
    · obtain ⟨rTail, hrTail, hpre⟩ := support_evalHmPrim_bindV hpre
      have h := support_evalHmPrim_ret hpre; subst h
      refine (congrArg (fun m => QueriesLeave (hmP0 (pqBaseSampFn w hw)) MidPre m rem)
        (wireEval_canonHm_hmPostRunC_inl hw F.K_on _ _ _ _ _ rfl)).mpr ?_
      dsimp_eval; unfold hmRecvTailKC at hrTail
      iterate 9 (obtain ⟨_, -, hrTail⟩ := support_evalHmPrim_letV_keep hrTail)
      obtain ⟨so, hso, hrTail⟩ := support_evalHmPrim_bindV hrTail
      iterate 2 (obtain ⟨_, -, hrTail⟩ := support_evalHmPrim_letV_keep hrTail)
      obtain ⟨vmst', hvmst', hrTail⟩ := support_evalHmPrim_letV_keep hrTail
      obtain ⟨_, -, hrTail⟩ := support_evalHmPrim_letV_keep hrTail
      have hvmst'_eq : vmst' = so.2 := by dsimp_eval_at hvmst'; exact hvmst'
      have hrTailEq := support_evalHmPrim_ret hrTail; subst hrTailEq
      dsimp_eval; rw [hvmst'_eq]; unfold hmSchedKC at hso
      obtain ⟨sa, hsa, hso⟩ := support_evalHmPrim_letV_keep hso
      iterate 4 (obtain ⟨_, -, hso⟩ := support_evalHmPrim_letV_keep hso)
      obtain ⟨smst, hsmst, hso⟩ := support_evalHmPrim_letV_keep hso
      have hsmst_eq : smst = st.1.1.2.2 := by dsimp_eval_at hsa; dsimp_eval_at hsmst; rw [hsmst, hsa]
      obtain ⟨sp?, _, hso⟩ := support_evalHmPrim_bindV hso
      rcases support_evalHmPrim_caseOptV hso with ⟨_, hso⟩ | ⟨sp0, _, hso⟩
      · have hsoEq := support_evalHmPrim_ret hso; subst hsoEq; dsimp_eval; rw [hsmst_eq]
        exact queriesLeave_pure (hmP0 (pqBaseSampFn w hw)) ⟨hInv.2.1, fun _ h => h, rfl, hInv.2.2.2.1.trans (Nat.le_succ _), rfl, rfl⟩
      · unfold SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmSchedFinC at hso
        obtain ⟨fa, hfa, hso⟩ := support_evalHmPrim_letV_keep hso
        iterate 6 (obtain ⟨_, -, hso⟩ := support_evalHmPrim_letV_keep hso)
        obtain ⟨fmst, hfmst, hso⟩ := support_evalHmPrim_letV_keep hso
        iterate 12 (obtain ⟨_, -, hso⟩ := support_evalHmPrim_letV_keep hso)
        obtain ⟨ffc, hffc, hso⟩ := support_evalHmPrim_letV_keep hso
        have hfmst_eq : fmst = st.1.1.2.2 := by dsimp_eval_at hfa; dsimp_eval_at hfmst; rw [hfmst, hfa, hsmst_eq]
        have hffc_eq : ffc.2.2.2 = st.1.1.2.2 := by dsimp_eval_at hffc; rw [hffc, hfmst_eq]
        have hForge : MuKeysOK so.2.1 ∧ (∀ ek ∈ st.1.1.2.2.1, ek ∈ so.2.1) ∧
            so.2.2.1 = st.1.1.2.2.2.1 ∧ so.2.2.2.1.length ≤ st.1.1.2.2.2.2.1.length + 1 := by
          have callForgeRet {Γ₁ Δf : List (Ty pqSig)} [SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δf]
              (fc : Var Γ₁ (.prod .nat (.prod (SignalPqxdh.LegacyCosted.B 8318)
                (.prod (SignalPqxdh.LegacyCosted.B authMaxWireLen) SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muStTy))))
              (idx : Expr pqxdhOps Δf SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.muKeyIdTy)
              (cache' : Expr pqxdhOps Δf SignalPqxdh.Security.ReductionDsl.AuthPrf.authMkSaltCacheTy)
              (ρf : Env (embedCtx Δf))
              (hfr : so ∈ support (evalHmPrim hw (SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.forgeRetIdC F.K_on fc idx cache') ρf))
              (hstEq : ((mapExpr (SignalPqxdh.Security.ReductionDsl.AuthPrf.v fc)).eval ρf).2.2.2 = st.1.1.2.2) :
              MuKeysOK so.2.1 ∧ (∀ ek ∈ st.1.1.2.2.1, ek ∈ so.2.1) ∧
                so.2.2.1 = st.1.1.2.2.2.1 ∧ so.2.2.2.1.length ≤ st.1.1.2.2.2.2.1.length + 1 := by
            unfold SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.forgeRetIdC at hfr
            obtain ⟨_, -, hfr⟩ := support_evalHmPrim_letV_keep hfr
            obtain ⟨mst', hmst', hfr⟩ := support_evalHmPrim_bindV hfr
            have hfrEq := support_evalHmPrim_ret hfr; subst hfrEq
            have hF := support_hmForgeIdC F.K_on hw _ _ mst' (evalHmPrim_eq hw _ _ ▸ hmst')
              (by dsimp_eval_at hstEq; dsimp_eval; rw [hstEq]; exact hInv.2.1)
            dsimp_eval_at hstEq; dsimp_eval_at hF; dsimp_eval; rwa [hstEq] at hF
          rcases support_evalHmPrim_ite hso with ⟨_, hso⟩ | ⟨_, hso⟩
          · rcases support_evalHmPrim_caseOptV hso with ⟨_, hso⟩ | ⟨s0, _, hso⟩
            · exact callForgeRet _ _ _ _ hso (by dsimp_eval; exact hffc_eq)
            · rcases support_evalHmPrim_ite hso with ⟨_, hso⟩ | ⟨_, hso⟩
              · rcases support_evalHmPrim_ite hso with ⟨_, hso⟩ | ⟨_, hso⟩
                · have hsoEq := support_evalHmPrim_ret hso; subst hsoEq; dsimp_eval; rw [hfmst_eq]
                  exact ⟨hInv.2.1, fun _ h => h, rfl, Nat.le_succ _⟩
                · exact callForgeRet _ _ _ _ hso (by dsimp_eval; exact hffc_eq)
              · rcases support_evalHmPrim_ite hso with ⟨_, hso⟩ | ⟨_, hso⟩
                · rcases support_evalHmPrim_caseOptV hso with ⟨_, hso⟩ | ⟨e0, _, hso⟩
                  · exact callForgeRet _ _ _ _ hso (by dsimp_eval; exact hffc_eq)
                  · exact callForgeRet _ _ _ _ hso (by dsimp_eval; exact hffc_eq)
                · exact callForgeRet _ _ _ _ hso (by dsimp_eval; exact hffc_eq)
          · obtain ⟨_, -, hso⟩ := support_evalHmPrim_bindV hso
            obtain ⟨pt?, _, hso⟩ := support_evalHmPrim_bindV hso
            rcases support_evalHmPrim_caseOptV hso with ⟨_, hso⟩ | ⟨pt0, _, hso⟩ <;>
              (have hsoEq := support_evalHmPrim_ret hso; subst hsoEq; dsimp_eval; rw [hfmst_eq]
               exact ⟨hInv.2.1, fun _ h => h, rfl, Nat.le_succ _⟩)
        exact queriesLeave_pure (hmP0 (pqBaseSampFn w hw)) ⟨hForge.1, hForge.2.1, hForge.2.2.1,
          hForge.2.2.2.trans (Nat.succ_le_succ hInv.2.2.2.1), rfl, rfl⟩
  · rintro v1 r ⟨hk, hsub, hclEq, hpl, hjEq, rfl⟩
    refine shadowSyncRet_queriesLeave (CanonComp.canonPrfHmacQuery tightWidths) (pqBaseSampFn w hw)
      (hmP0 _) wtHmPrf (hmP0_inl _) (hmP0_wt _) (canonPrfHmacC_queries_wtHmPrf tightWidths) _
      (syncRoBothC_queries_zero (I := pqPrfHmacIface) wtHmPrf F.K_cap _ _ _) _ _ _ _ fun _ => ?_
    have hRecvEq : (if isAuthRecvQuery (.inr t0) then 1 else 0) = 1 := by simp [hRecvT]
    refine ⟨chalRem, ⟨hInv.1, hk, ?_, ?_, ?_⟩, hRem⟩
    · dsimp only [Expr.eval, env_get_zero, env_get_succ, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1]
      rw [hclEq]; exact hInv.2.2.1.trans (Nat.le_add_right _ _)
    · dsimp only [Expr.eval, env_get_zero, env_get_succ, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1]; omega
    · intro hc0; obtain ⟨ek, hek, hrk, ec, hec, heq⟩ := hInv.2.2.2.2 hc0
      dsimp only [Expr.eval, env_get_zero, env_get_succ, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1]
      rw [hjEq, hclEq]; exact ⟨ek, hsub ek hek, hrk, ec, hec, heq⟩

private theorem hmHandle_queriesLeave {S : Setup} (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (onUsed recvUsed chalRem rem : ℕ) (st : HmSt.denote) (t0 : AuthQuery S)
    (hInv : HmStateInv onUsed recvUsed chalRem st)
    (hOnLt : isGameKind (authGame S) 0 (.inr t0) = true → onUsed < min b.q_on b.q_total)
    (hRem : S.N_recv_tot + chalRem ≤ rem) :
    QueriesLeave (hmP0 (pqBaseSampFn w hw))
      (fun (p : ((authCodec S).R.prod HmSt).denote) r => ∃ chalRem',
        HmStateInv (onUsed + if isGameKind (authGame S) 0 (.inr t0) then 1 else 0)
          (recvUsed + if isAuthRecvQuery (.inr t0) then 1 else 0) chalRem' p.2 ∧ S.N_recv_tot + chalRem' ≤ r)
      (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths
        (prfHmacKindHandleC S (AuthKindFuels.ofBudget S b))))
        (.cons st (.cons ((authCodec S).qenc t0) .nil))) rem := by
  let F := AuthKindFuels.ofBudget S b
  refine queriesLeave_dispatchMapQ (CanonComp.canonPrfHmacQuery tightWidths) canonPrfHmacQ_compRename
    (pqBaseSampFn w hw) st t0 ((authCodec S).qenc t0) ((authCodec S).qenc t0) rfl rfl rem
    (prfHmacKindHandleC S F) _ _ _ _
    (prfHmOnlineArmC S F (fun jt fhst mst x sh => hmSendKC S F.K_on F.K_ro true jt fhst mst x sh))
    (prfHmOnlineArmC S F (fun jt fhst mst x sh => hmSendKC S F.K_on F.K_ro false jt fhst mst x sh))
    (prfHmOnlineArmC S F (fun jt fhst mst x sh => hmRecvKC S F.K_on F.K_ro true jt fhst mst x sh))
    (prfHmOnlineArmC S F (fun jt fhst mst x sh => hmRecvKC S F.K_on F.K_ro false jt fhst mst x sh))
    _ _ _ _ rfl
    (hmBaseArm_queriesLeave (arg := .nat) (pqBaseSampFn w hw) _ onUsed recvUsed chalRem rem st t0 hInv hRem)
    (hmBaseArm_queriesLeave (arg := .nat) (pqBaseSampFn w hw) _ onUsed recvUsed chalRem rem st t0 hInv hRem)
    (hmBaseArm_queriesLeave (arg := .prod .nat .nat) (pqBaseSampFn w hw) _ onUsed recvUsed chalRem rem st t0 hInv hRem)
    (hmBaseArm_queriesLeave (arg := .prod .nat (.prod .nat .nat)) (pqBaseSampFn w hw) _ onUsed recvUsed chalRem rem st t0 hInv hRem)
    (fun hk xv => hmSendArm_queriesLeave (b := b) hw true onUsed recvUsed chalRem rem st t0 hInv hOnLt hRem xv hk)
    (fun hk xv => hmSendArm_queriesLeave (b := b) hw false onUsed recvUsed chalRem rem st t0 hInv hOnLt hRem xv hk)
    (fun hr xv => hmRecvArm_queriesLeave (b := b) hw true onUsed recvUsed chalRem rem st t0 hInv hRem xv hr)
    (fun hr xv => hmRecvArm_queriesLeave (b := b) hw false onUsed recvUsed chalRem rem st t0 hInv hRem xv hr)
    ?_ ?_ ?_
    (hmBaseArm_queriesLeave (arg := SignalPqxdh.LegacyCosted.B 32) (pqBaseSampFn w hw) _ onUsed recvUsed chalRem rem st t0 hInv hRem)
  · refine hmZeroArm_queriesLeave (pqBaseSampFn w hw) _ ?_ onUsed recvUsed chalRem rem st t0 hInv hRem ?_
    · dsimp only [Comp.queries]; rw [Nat.add_zero]; exact roFixedShadowArmC_wtPrf_zero aiPrfHmac wtHmPrf _ _ _
    · intro _ p hp
      obtain ⟨_, -, hp1⟩ := support_wireEval_mapQ_bind (CanonComp.canonPrfHmacQuery tightWidths) (pqBaseSampFn w hw) hp
      have hpEq := support_wireEval_mapQ_ret (CanonComp.canonPrfHmacQuery tightWidths) (pqBaseSampFn w hw) hp1
      subst hpEq; exact ⟨rfl, rfl⟩
  · refine hmZeroArm_queriesLeave (pqBaseSampFn w hw) _ ?_ onUsed recvUsed chalRem rem st t0 hInv hRem ?_
    · dsimp only [Comp.queries]; rw [Nat.add_zero]; exact roRootFixedShadowArmC_wtPrf_zero aiPrfHmac wtHmPrf _ _ _
    · intro _ p hp
      obtain ⟨_, -, hp1⟩ := support_wireEval_mapQ_bind (CanonComp.canonPrfHmacQuery tightWidths) (pqBaseSampFn w hw) hp
      have hpEq := support_wireEval_mapQ_ret (CanonComp.canonPrfHmacQuery tightWidths) (pqBaseSampFn w hw) hp1
      subst hpEq; exact ⟨rfl, rfl⟩
  · refine hmZeroArm_queriesLeave (pqBaseSampFn w hw) _ rfl onUsed recvUsed chalRem rem st t0 hInv hRem ?_
    intro _ p hp
    have hpEq := support_wireEval_mapQ_ret (CanonComp.canonPrfHmacQuery tightWidths) (pqBaseSampFn w hw) hp
    subst hpEq; exact ⟨rfl, rfl⟩

private theorem hmInit_queriesLeave {S : Setup} (b : QueryBudget) (fp : SampFn pqPrfHmacIface) (u : Unit) :
    QueriesLeave (hmP0 fp)
      (fun (p : (Ty.unit.prod HmSt).denote) r => HmStateInv 0 0 1 p.2 ∧ S.N_recv_tot + 1 ≤ r)
      (wireEval (reSampC fp (canonPrfHmacC tightWidths
        (shadowInitC (sh := shA) (prfHmacKindInitC S b) .nil))) (.cons u .nil)) (S.N_recv_tot + 1) := by
  refine comp_queriesLeave_of_zero (hmP0 fp) wtHmPrf (hmP0_inl fp) (hmP0_wt fp)
    (reSampC fp (canonPrfHmacC tightWidths (shadowInitC (sh := shA) (prfHmacKindInitC S b) .nil)))
    ((reSampC_queries_wtPrf (I := pqPrfHmacIface) wtHmPrf fp _).trans ((canonPrfHmacC_queries_wtHmPrf tightWidths _).trans rfl))
    (.cons u .nil) (S.N_recv_tot + 1) fun p hp => ⟨?_, le_rfl⟩
  simp only [shadowInitC, prfHmacKindInitC, SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.hmInitCK,
    SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV, SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal,
    mapComp, mapSampCast, Computational.Proofs.SignalPqxdh.AtomicLift.mapSampH,
    Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, Computational.Proofs.SignalPqxdh.AtomicLift.castLegacySamp,
    canonPrfHmacC, mapQueryComp, reSampC, wireEval, bind_assoc, pure_bind] at hp
  obtain ⟨_, -, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
  obtain ⟨_, -, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
  have hpEq : p = _ := (Set.mem_singleton_iff.mp ((support_pure _).subset hp)); subst hpEq
  dsimp only [HmStateInv, SignalPqxdh.Security.ReductionDsl.AuthPrfHmac.emptyMuE, ReductionDsl.Expr.v0]; dsimp_eval
  exact ⟨le_rfl, muKeysOK_nil, le_rfl, le_rfl, fun h => nomatch h⟩

private theorem hmFinish_queriesLeave {S : Setup} {b : QueryBudget} (fp : SampFn pqPrfHmacIface)
    (r0 : Bool × HmSt.denote) (r' : ℕ) (hr' : hmPendLen r0.2 ≤ r') :
    QueriesLeave (hmP0 fp) (fun _ _ => True)
      (wireEval (reSampC fp (canonPrfHmacC tightWidths
        (shadowFstC (sh := shA) (prfHmacKindFinishC (AuthKindFuels.ofBudget S b)))))
        (.cons r0.2 (.cons r0.1 .nil))) r' := by
  unfold hmPendLen at hr'
  exact queriesLeave_of_bound (hmFinish_queryBound (S := S) (b := b) fp r0.2 r0.1) hr'
    (fun _ _ _ _ _ => trivial) (fun _ _ => trivial)

private theorem hmLoop_queriesLeave {S : Setup} (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (m : OracleComp (unifSpec + authSpec S) Bool)
    (onUsed onRem recvUsed recvRem chalRem rem : ℕ) (st : HmSt.denote)
    (hOnB : IsQueryBoundP m (fun q => isGameKind (authGame S) 0 q = true) onRem)
    (hRecvB : IsQueryBoundP m SignalPqxdh.isAuthRecvQuery recvRem)
    (hOtot : onUsed + onRem ≤ min b.q_on b.q_total) (hRtot : recvUsed + recvRem ≤ S.N_recv_tot)
    (hInv : HmStateInv onUsed recvUsed chalRem st) (hRem : S.N_recv_tot + chalRem ≤ rem) :
    QueriesLeave (hmP0 (pqBaseSampFn w hw)) (fun (p : Bool × HmSt.denote) r => hmPendLen p.2 ≤ r)
      ((simulateQ (wireHandlerImpl (reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths
          (prfHmacKindHandleC S (AuthKindFuels.ofBudget S b))))) m).run st) rem := by
  let hmHandleC0 := reSampC (pqBaseSampFn w hw) (canonPrfHmacC tightWidths
    (prfHmacKindHandleC S (AuthKindFuels.ofBudget S b)))
  show QueriesLeave (hmP0 (pqBaseSampFn w hw)) (fun (p : Bool × HmSt.denote) r => hmPendLen p.2 ≤ r)
    ((simulateQ (wireHandlerImpl hmHandleC0) m).run st) rem
  induction m using OracleComp.inductionOn generalizing onUsed onRem recvUsed recvRem chalRem rem st with
  | pure b' =>
      simp only [simulateQ_pure]
      exact queriesLeave_pure (hmP0 (pqBaseSampFn w hw)) (by unfold hmPendLen; dsimp only; have := hInv.2.2.2.1; omega)
  | query_bind q0 mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hOnB hRecvB
      rcases q0 with u0 | t0
      · have hrun : ((simulateQ (wireHandlerImpl hmHandleC0)
            (liftM ((unifSpec + authSpec S).query (.inl u0)) >>= mx)).run st) =
            (liftM ((unifSpec + wireSpec (reSampI pqPrfHmacIface (pqBaseSampFn w hw))).query (.inl u0)) : OracleComp _ _) >>=
              fun v => (simulateQ (wireHandlerImpl hmHandleC0) (mx v)).run st := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_lift]
        rw [hrun]
        have hfO : isGameKind (authGame S) 0 (.inl u0) = false := rfl
        have hfR : ¬SignalPqxdh.isAuthRecvQuery (S := S) (.inl u0) := by simp [SignalPqxdh.isAuthRecvQuery]
        simp only [hfO, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hOnB
        simp only [hfR, not_false_eq_true, true_or, ↓reduceIte, true_and] at hRecvB
        exact queriesLeave_inl_query_bind u0 _ rfl (fun v =>
          ih v onUsed onRem recvUsed recvRem chalRem rem st (hOnB v) (hRecvB v) hOtot hRtot hInv hRem)
      · have hrun : ((simulateQ (wireHandlerImpl hmHandleC0)
            (liftM ((unifSpec + authSpec S).query (.inr t0)) >>= mx)).run st) =
            ((fun p => ((authCodec S).rdec t0 p.1, p.2)) <$>
              wireEval hmHandleC0 (.cons st (.cons ((authCodec S).qenc t0) .nil))) >>=
              fun v => (simulateQ (wireHandlerImpl hmHandleC0) (mx v.1)).run v.2 := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_mk]
        rw [hrun]
        have hOnPos : isGameKind (authGame S) 0 (.inr t0) = true → 0 < onRem := fun hk => by
          simp only [hk, not_true_eq_false, false_or, ↓reduceIte] at hOnB; exact hOnB.1
        refine queriesLeave_bind
          (Mid := fun (v : authSpec S t0 × HmSt.denote) r => ∃ chalRem',
            HmStateInv (onUsed + if isGameKind (authGame S) 0 (.inr t0) then 1 else 0)
              (recvUsed + if isAuthRecvQuery (.inr t0) then 1 else 0) chalRem' v.2 ∧ S.N_recv_tot + chalRem' ≤ r)
          (queriesLeave_map
            (Post := fun (v : authSpec S t0 × HmSt.denote) r => ∃ chalRem',
              HmStateInv (onUsed + if isGameKind (authGame S) 0 (.inr t0) then 1 else 0)
                (recvUsed + if isAuthRecvQuery (.inr t0) then 1 else 0) chalRem' v.2 ∧ S.N_recv_tot + chalRem' ≤ r)
            (fun (p : ((authCodec S).R.prod HmSt).denote) => ((authCodec S).rdec t0 p.1, p.2))
            (hmHandle_queriesLeave b hw onUsed recvUsed chalRem rem st t0 hInv
              (fun hk => by have := hOnPos hk; omega) hRem)
            (fun _ _ hr => hr))
          fun v r ⟨cr, hInv', hrB⟩ => ?_
        by_cases hk : isGameKind (authGame S) 0 (.inr t0) = true <;>
          by_cases hr : SignalPqxdh.isAuthRecvQuery (.inr t0)
        · simp only [hk, not_true_eq_false, false_or, ↓reduceIte] at hOnB hInv'
          simp only [hr, not_true_eq_false, false_or, ↓reduceIte] at hRecvB hInv'
          have _ := hOnB.1; have _ := hRecvB.1
          exact ih v.1 (onUsed + 1) (onRem - 1) (recvUsed + 1) (recvRem - 1) cr r v.2
            (hOnB.2 v.1) (hRecvB.2 v.1) (by omega) (by omega) hInv' hrB
        · simp only [hk, not_true_eq_false, false_or, ↓reduceIte] at hOnB hInv'
          simp only [hr, not_false_eq_true, true_or, ↓reduceIte, true_and] at hRecvB hInv'
          have _ := hOnB.1
          exact ih v.1 (onUsed + 1) (onRem - 1) recvUsed recvRem cr r v.2
            (hOnB.2 v.1) (hRecvB v.1) (by omega) (by omega) hInv' hrB
        · have hkf : isGameKind (authGame S) 0 (.inr t0) = false := Bool.eq_false_iff.mpr hk
          simp only [hkf, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hOnB
          simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hInv'
          simp only [hr, not_true_eq_false, false_or, ↓reduceIte] at hRecvB hInv'
          have _ := hRecvB.1
          exact ih v.1 onUsed onRem (recvUsed + 1) (recvRem - 1) cr r v.2
            (hOnB v.1) (hRecvB.2 v.1) (by omega) (by omega) hInv' hrB
        · have hkf : isGameKind (authGame S) 0 (.inr t0) = false := Bool.eq_false_iff.mpr hk
          simp only [hkf, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hOnB
          simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hInv'
          simp only [hr, not_false_eq_true, true_or, ↓reduceIte, true_and] at hRecvB hInv'
          exact ih v.1 onUsed onRem recvUsed recvRem cr r v.2
            (hOnB v.1) (hRecvB v.1) (by omega) (by omega) hInv' hrB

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

/-- **`Ans`/`Q`/`R`-independent `wireRedR` query-cap bound for `PQ-AU-RES-int` (`#10`, `Auth.int`):**
`![S.N_recv_tot + 1, primQueryBudget S b]` under `AdvGameBounded` +
`IsQueryBoundP oa isAuthRecvQuery S.N_recv_tot`, independent of `Ans` / `Q` so downstream callers
using `nativeAnsAG` or `guardRun_and` can transport directly. -/
theorem au_int_wireRedR_queryCaps {S : Setup} {b : QueryBudget} {w n : ℕ} (hw : 0 < w)
    {u : Unit} {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa)
    (hRecv : IsQueryBoundP oa SignalPqxdh.isAuthRecvQuery S.N_recv_tot) :
    ∀ j : Fin 2,
      IsQueryBoundP
        (wireRedR (reSampR (pqBaseSampFn w hw)
          (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))) (fun _ => oa) u)
        (fun q => wirePred ((pqPrfHmacWireSecW tightWidths).reSamp (pqBaseSampFn w hw))
          (intChalPreds j) q = true)
        (![S.N_recv_tot + 1, primQueryBudget S b] j) := by
  refine fin2_cases ?_ ?_
  · refine (queriesLeave_to_isQueryBoundP' (P := hmP0 (pqBaseSampFn w hw))
      (Post := fun _ _ => True) (fun _ h => h) ?_).mono le_rfl
    exact queriesLeave_bind3
      (hmInit_queriesLeave (S := S) b (pqBaseSampFn w hw) u)
      (fun p r ⟨hInv0, hr0Le⟩ => hmLoop_queriesLeave b hw oa 0 (authKindCounts b 0)
        0 S.N_recv_tot 1 r p.2 (hAdv.2.1 0) hRecv
        (Nat.zero_add (min b.q_on b.q_total)).le (Nat.zero_add _).le hInv0 hr0Le)
      (fun r0 r' hr' => hmFinish_queriesLeave (S := S) (b := b) (pqBaseSampFn w hw) r0 r' hr')
  · exact (hm_prim_queryBound_of_prog (pqBaseSampFn w hw) (prfHmac1KeyKindProgH S b)
      (prfHmac1KeyKindProgH_q_prim S b) oa hAdv.1 u).mono le_rfl

/-- `QueryBounded` (`AuthAdvOK S b oa`) wrapper for `au_int_wireRedR_queryCaps`. -/
theorem au_int_wireRedR_queryCaps_of_queryBounded {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hw : 0 < w) {u : Unit} {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa)
    (hQB : QueryBounded (⟨oa⟩ : AuthAdversary S) b) :
    ∀ j : Fin 2,
      IsQueryBoundP
        (wireRedR (reSampR (pqBaseSampFn w hw)
          (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))) (fun _ => oa) u)
        (fun q => wirePred ((pqPrfHmacWireSecW tightWidths).reSamp (pqBaseSampFn w hw))
          (intChalPreds j) q = true)
        (![S.N_recv_tot + 1, primQueryBudget S b] j) :=
  au_int_wireRedR_queryCaps hw hAdv hQB.2.2.1

end QueryCaps

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes
