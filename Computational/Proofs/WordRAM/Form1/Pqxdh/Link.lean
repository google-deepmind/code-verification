/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AssemblyKind  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.QueryCapTransferPrimS  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqPrimAnsBg  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqAuthAnsBg  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHLegRefine  -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.ReductionDsl.StepSimUnder
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrBounds
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhPrimBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrPrimBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfCpaPrimBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElimQueryBound
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHProgRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHProgRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndKHQueryCaps
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShcrKHRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkKHRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfHmKHRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimCpa
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimCpaBase

/-!
# Per-challenger RAM-to-DSL advantage links (`KeyIndAdvLink` & `AuthAdvLink`, L5)

Untrusted, proofs only. Connects the capped word-RAM assumption adversaries of `HeadlineRAM.lean`
(`sigAdvOf`, `shcrAdvOf`, `gdhAdvOf`, `ckAdvOf`, `mkAdvOf`, `cpaAdvOf`, `intAdvOf`) to the
per-query-kind `ReductionDsl` families `(pqxdhKeyInd1KeyKindCostedSims S).eval` and
`(auth1KeyKindDslFamily S).R.eval` via `Assembly.KeyIndAdvLink.of_runEqD` and
`Assembly.AuthAdvLink.of_runEqD`:

1. **Macro-free sampler & challenger coin-uniformity (§1):**
   * `pqSampFn` (`atomicBaseRand 0 Empty w hw`) and `pqSampFn_deq` (`=ᵈ atomicBaseSamplers 0 Empty`).
   * `CoinUnif` for all five real challenger implementations (`primBaseImpl`, `gdhReal`, `sigReal`,
     `mkReal`, `intReal`) and their `capChalS` fusions (`QueryCapTransferPrimS.coinUnif_capChalS_*`).
2. **Per-interface answer predicates & `AnswersInSInv` (§2):**
   * `keyIndPrimAnsPred` and `keyIndSigDdhAnsPred` on `pqAuthPrimIface` and `pqAuthSigAndDdhIface`,
     discharged **unconditionally** under `CryptoWellFormedPrimitivesδ P` via `PqPrimAnsBg` (no
     `SpqrOutBounded` needed on `KeyInd` because `PTag` contains only the 11 handshake primitives).
   * `answersInSInv_authPrim_capChalS` and `answersInSInv_authGdhReal_capChalS` complementing L3's
     `PqAuthAnsBg.answersInSInv_{mkReal,intReal,authSigReal}` under the named satisfiable hypothesis
     `SpqrOutBounded P B_spqr` (witnessed by `PqAuthAnsBg.spqrOutBounded_of_echo`).
3. **Discharged query caps & hoisted-to-family (`primElim`) transfers (§3–§4):**
   * **`KeyInd` (`sig`, `gdh`, `shcr`):** `sig` (`sigKeyInd1KeyKindAtomicProgH`) and `gdh`
     (`fgKeyInd1KeyGapDhKindAtomicProgH`) close end-to-end from their `implA` kernel simulation
     equalities alone (`KeyInd1KeyKindSigPrimBoundsH`, `KeyInd1KeyKindGapDhPrimBoundsH`,
     `KeyIndKHQueryCaps`, `KeyIndSigKHProgRefine`, `KeyIndGapDhKHProgRefine`). `shcr` provides both
     the unhoisted path (`shcrKeyInd1KeyKindAtomicProg`, zero auxiliary hypotheses beyond
     `(hK₁, hK₂)`) and the hoisted path (`shcrKeyInd1KeyKindAtomicProgH` + `KeyIndShcrHElim`).
   * **`Auth` (`sig`, `shcr`, `gdh`, `ck`, `mk`, `cpa`, `int`):**
     - `shcr` (`shcrAuth1KeyKindProgH`): primitive caps (`Auth1KeyKindShcrPrimBoundsH`) and
       `primElim0` refinement (`AuthShcrKHRefine`) are both closed unconditionally.
     - `sig` (`a1s2KindProgH`) & `gdh` (`a1g2KindProgH`): challenger `sig`/`ddh` caps and
       `primElimL` refinements are closed unconditionally (`AuthGapDhKHRefine` +
       `Auth1KeyKindBundle`); per-step hoisted primitive caps (`≤ gdhPrimQueryBudget S b`) are
       isolated in the named satisfiable hypothesis `AuthSigGdhHPrimCap`.
     - `ck`, `mk`, `cpa`, `int`: hoisted primitive caps (`≤ primQueryBudget S b`) are closed
       (`Auth1KeyKindPrfCpaPrimBoundsH`), and once program-level `primElim` refinement holds
       (isolated in `AuthPrfCpaHElim`, lifting the arm-level lemmas of `AuthPrfKArmsRefine` and
       `AuthPrfCkKHRefine`), both the `mk`/`int` PRF challenger caps (`≤ S.N_recv_tot + 1`) and all
       four advantage equalities follow automatically.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.Link

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec GameWireCodec OracleRAMTransducer RAMMacros
  RAMTransducerMid TargetWireBridge TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec capQ
  capQ₀)
open _root_.MainSecurity.RAMBound (unifAssocBridge unifBridge)
open _root_.ReductionDsl (AtomicBaseUnif Comp CostedReduction GameCodec Iface Mid
  TwoStageCostedReduction atomicBaseSamplers pqAtomicOps pqAtomicSig pqKeyIndCodec pqPrimIface
  pqSigAndDdhIface)
open _root_.SignalPqxdh (AeadIndCpa AuthAdversary BoundedAdv Bytes CryptoWellFormedPrimitivesδ
  DdhQuery GapDhWithSign GapSigEufCma KemShCr KeyIndAdversary MessageKeys PrfChainKey PrfHmac
  PrfHmacQuery PrfMsgKeys PrfMsgKeysQuery PrimBaseSpec PrimQuery Primitives QueryBudget Setup
  SigQuery authSpec isDdhChalQuery isPrimQuery isPrimQuery₀ isSigChalQuery keyIndSpec prfHmacSpec
  prfMsgKeysSpec primBaseImpl primImpl primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface pqAuthSigAndDdhIface
  pqPrfHmacIface pqPrfMkIface)
open _root_.SignalPqxdh.Security (Auth1KeyReductionFamily authChalIfacePrimQueryWeight
  authGdhQueryBudget authPrimIfacePrimQueryWeight gdhPrimQueryBudget gdhQueryBudget
  primIfacePrimQueryWeight primQueryBudget samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin ckWire cpaWire gdhWire intWire
  keyIndGame mkWire ramWireMin shcrWire sigWire)
open Computational.Proofs.ReductionDsl.StepSimUnder (simulateQ_simulateQ_of_absorb)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (fgKeyInd1KeyGapDhKindAtomicProg pqxdhKeyInd1KeyKindCostedSims shcrKeyInd1KeyKindAtomicProg
   sigKeyInd1KeyKindAtomicProg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH shcrKeyInd1KeyKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrBounds
  (shcrKeyInd1KeyKindAtomicProg_bounded shcrKeyInd1KeyKindAtomicProg_q_prim)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH
  (sigKeyInd1KeyKindAtomicProgH_primBounded_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhPrimBoundsH
  (fgKeyInd1KeyGapDhKindAtomicProgH_primBounded_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle (auth1KeyKindDslFamily)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrPrimBoundsH
  (shcrAuth1KeyKindProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfCpaPrimBoundsH
  (aeadCpa1KeyKindProgH_q_prim prfCk1KeyKindProgH_primBounded prfHmac1KeyKindProgH_primBounded
   prfMsgKeys1KeyKindProgH_primBounded)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
  (a1g2KindProgH_primBounded_gdhPrimQueryBudget a1s2KindProgH_primBounded_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (absorb_primBaseImpl absorb_primBaseImpl_add absorb_primBaseImpl_liftTarget_add primBaseImpl_inr
   primElim0 primElimL primImpl_eq_pure primVal)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElimQueryBound
  (isQueryBoundP_simulateQ_primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHLegRefine
  (CoinDropRel coinImplX)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHProgRefine
  (sigKeyInd1KeyKindAtomicProgH_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHProgRefine
  (fgKeyInd1KeyGapDhKindAtomicProgH_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndKHQueryCaps
  (fgKeyInd1KeyGapDhKindAtomicProgH_ddhCap fgKeyInd1KeyGapDhKindAtomicProgH_sigCap
   sigKeyInd1KeyKindAtomicProgH_ddhCap sigKeyInd1KeyKindAtomicProgH_sigCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms
  (aeadCpa1KeyKindProg prfCk1KeyKindProg prfHmac1KeyKindProg prfMsgKeys1KeyKindProg
   shcrAuth1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH prfCk1KeyKindProgH prfHmac1KeyKindProgH prfMsgKeys1KeyKindProgH
   shcrAuth1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (a1g2KindProg a1s2KindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindProgH a1s2KindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine
  (AuthCoinDropRel a1g2KindProgH_elim a1s2KindProgH_elim isQueryBoundP_of_authCoinDropRel)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShcrKHRefine
  (shcrAuth1KeyKindProgH_eval1_elim shcrAuth1KeyKindProgH_eval2_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkKHRefine
  (prfMsgKeys1KeyKindProgH_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfHmKHRefine
  (prfHmac1KeyKindProgH_elim)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireBridge wireSpec)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup wireRedR)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA)
open Computational.Proofs.WordRAM.Compile.TwoStage (wireEval1 wireEval2)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queries_reSampC reSampI reSampR reSampR2
  totalQueries_reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif DEqS eval_reSampR liftImpl
  run_liftImpl sim_coin)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampR_deq)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.WordRAM.Form1.PqTagCap (fsWordAg)
open Computational.Proofs.WordRAM.Form1.PqTagCapSig (sigBg)
open Computational.Proofs.WordRAM.Form1.PqPrimAnsBg (primBg primBg_default primBg_primBaseImpl
  sigBg_default_all sigBg_gdhReal sigBg_sigReal)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort IntCacheShort MkCacheShort
  SpqrOutBounded aeadEnc_length_le authBg authBg_aeadDec_of authBg_aeadEnc_of authBg_chainKdfNext
  authBg_chainKdfSeed authBg_default authBg_deriveMsgKeys authBg_primVal_inl
  authBg_primVal_of_domShort authBg_rootCreateChain authBg_spqrInitRecv_of authBg_spqrInitSend_of
  authChalBg_hm_default authChalBg_intReal_inr authChalBg_mk_default authChalBg_mkReal_inr
  authHmAnsPred authMkAnsPred authPrimAnsPred authSigDdhAnsPred authSigDdhBg_default
  authSigDdhBg_gdhReal_inr authSigDdhBg_sigReal_inr answersInSInv_authSigReal answersInSInv_intReal
  answersInSInv_mkReal capDefault intCacheShort_nil intReal_preserves_short mkCacheShort_nil
  mkReal_preserves_short)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferS (answersInSInv_capChalS)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferPrim (PrimFree PrimOnly)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferPrimS (coinUnif_capChalS_prim0
  coinUnif_capChalS_primL cpaSplit_cpaAdvOf_choose implS_prim_liftTarget_add runEqD2_reSampR2
  runEqD_capQ_primElim runEqD_of_kernel_wire transducer2_wire_capQ_runEqD2)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD RunEqD2
  aeadIndCpa_eq_of_runEqD2 capChalS cpaSplit gapDhWithSign_eq_of_runEqD
  gapDhWithSign_eq_of_runEqD_base gapSigEufCma_eq_of_runEqD gapSigEufCma_eq_of_runEqD_base
  gdhReal intReal kemShCr_eq_of_runEqD2 mkReal prfChainKey_eq_of_runEqD prfHmac_eq_of_runEqD
  prfMsgKeys_eq_of_runEqD shcrYOK sigReal)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec pqAuthPrimWireSec pqAuthSigDdhWireSec pqPrimToAuthC pqPrimToAuthR2 pqPrimToAuthR2_eval1 pqPrimToAuthR2_eval2 pqPrfHmacWireSec pqPrfMkWireSec pqSigDdhToAuthR pqSigDdhToAuthR_eval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (AuthAdvLink AuthReds AuthSide
  KeyIndAdvLink KeyIndReds Side)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AuthAdvLinkSpqr CkInHonest
  GdhInHonest KeyIndAdvLinkSpqr ShcrIn₁Honest SigInHonest SpqrOutBoundedLinear UnboundedAuthSide
  UnboundedSide authNIO)

/-! ## 1. Macro-free `pqBaseSampFn` and challenger `CoinUnif` -/

/-- Macro-free word-by-word sampler function on `atomicBaseSamplers 0 Empty` (`w > 0`). Because
`pqAuthPrimIface`, `pqAuthSigAndDdhIface`, `pqPrfMkIface`, and `pqPrfHmacIface` all have
`.smp = atomicBaseSamplers 0 Empty` definitionally, `pqBaseSampFn w hw` has type `SampFn I` on all
four interfaces directly. -/
@[expose] def pqBaseSampFn (w : ℕ) (hw : 0 < w) :
    (s : (atomicBaseSamplers 0 Empty).Samp) → ((atomicBaseSamplers 0 Empty).sDom s).denote →
      ProbComp ((atomicBaseSamplers 0 Empty).sTy s).denote :=
  fun s _ => unifSampR AtomicBaseUnif.cost (atomicBaseRand 0 Empty w hw) s

theorem pqBaseSampFn_deq (w : ℕ) (hw : 0 < w) :
    ∀ s x, pqBaseSampFn w hw s x =ᵈ (atomicBaseSamplers 0 Empty).samp s x :=
  atomicSampR_deq w hw

section CoinUnifChallengers

private theorem simulateQ_query_eq {ι : Type} {spec : OracleSpec ι} {M : Type → Type}
    [Monad M] [LawfulMonad M] (impl : QueryImpl spec M) (q : spec.Domain) :
    simulateQ impl (query (spec := spec) q) = impl q := by
  change simulateQ impl (liftM (OracleSpec.query q)) = impl q
  simp

theorem primBaseImpl_inl (P : Primitives) (n : ℕ) :
    primBaseImpl P (Sum.inl n) = $[0..n] := by
  change (QueryImpl.ofLift unifSpec ProbComp + primImpl P) (Sum.inl n) = $[0..n]
  rw [QueryImpl.add_apply_inl]
  rfl

theorem coinUnif_primBaseImpl (P : Primitives) :
    CoinUnif (fun n => query (spec := PrimBaseSpec) (Sum.inl n)) (liftImpl (primBaseImpl P)) := by
  intro n s
  dsimp only
  rw [run_liftImpl, simulateQ_query_eq, primBaseImpl_inl]

theorem coinUnif_gdhReal (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (sc : Bytes) :
    CoinUnif (fun n => query (spec := PrimBaseSpec + sigAndDdhSpec) (Sum.inl (Sum.inl n)))
      (liftImpl (gdhReal P isValidDhTriple sc)) := by
  intro n s
  dsimp only
  rw [run_liftImpl, simulateQ_query_eq]
  change ((fun x => (x, s)) <$> primBaseImpl P (Sum.inl n)) =ᵈ _
  rw [primBaseImpl_inl]
  exact EvalDistEq.refl _

theorem coinUnif_liftTarget_add (P : Primitives) {ιX : Type} {X : OracleSpec.{0, 0} ιX}
    {σ : Type} (Y : QueryImpl X (StateT σ ProbComp)) :
    CoinUnif (fun n => query (spec := PrimBaseSpec + X) (Sum.inl (Sum.inl n)))
      ((primBaseImpl P).liftTarget (StateT σ ProbComp) + Y) := by
  intro n s
  dsimp only
  rw [simulateQ_query_eq, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, primBaseImpl_inl]
  change (StateT.lift ($[0..n] : ProbComp _)).run s =ᵈ _
  rw [StateT.run_lift]
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  exact EvalDistEq.refl _

theorem coinUnif_sigReal (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (sk : Bytes) :
    CoinUnif (fun n => query (spec := PrimBaseSpec + sigAndDdhSpec) (Sum.inl (Sum.inl n)))
      (sigReal P isValidDhTriple sk) :=
  coinUnif_liftTarget_add P _

theorem coinUnif_mkReal (P : Primitives) (b : Bool) (mkSeed : Bytes) :
    CoinUnif (fun n => query (spec := PrimBaseSpec + prfMsgKeysSpec) (Sum.inl (Sum.inl n)))
      (mkReal P b mkSeed) :=
  coinUnif_liftTarget_add P _

theorem coinUnif_intReal (P : Primitives) (b : Bool) (key : Bytes) :
    CoinUnif (fun n => query (spec := PrimBaseSpec + prfHmacSpec) (Sum.inl (Sum.inl n)))
      (intReal P b key) :=
  coinUnif_liftTarget_add P _

end CoinUnifChallengers

/-! ## 2. `KeyInd` and `Auth` answer predicates and `AnswersInSInv` -/

section AnsPreds

/-- `KeyInd` answer predicate on `pqAuthPrimIface`: checks `primBg w nAns` on the 11 handshake
`PTag`s (`.inl t`) and holds vacuously on `.inr _` (never queried by `pqPrimToAuthR2`). -/
@[expose] def keyIndPrimAnsPred (w nAns : ℕ) : AnsPred pqAuthPrimIface
  | .inl t, x, y => fsWordAg w pqPrimIface (primBg w nAns) t x y
  | .inr _, _, _ => True

/-- `KeyInd` answer predicate on `pqAuthSigAndDdhIface`: checks `sigBg w nAns` on `.inl (.inl t)`
and `.inr c`, and holds vacuously on `.inl (.inr _)` (never queried by `pqSigDdhToAuthR`). -/
@[expose] def keyIndSigDdhAnsPred (w nAns : ℕ) : AnsPred pqAuthSigAndDdhIface
  | .inl (.inl t), x, y => fsWordAg w pqSigAndDdhIface (sigBg w nAns) (.inl t) x y
  | .inl (.inr _), _, _ => True
  | .inr (.inl m), x, y => fsWordAg w pqSigAndDdhIface (sigBg w nAns) (.inr (.inl m)) x y
  | .inr (.inr ()), x, y => fsWordAg w pqSigAndDdhIface (sigBg w nAns) (.inr (.inr ())) x y

theorem keyIndPrimAnsPred_default {w nAns : ℕ} (hw : 0 < w) (h12 : 12 * w ≤ nAns)
    (h16 : 2 ^ 16 ≤ nAns) (g : pqAuthPrimIface.Tag) (x : (pqAuthPrimIface.dom g).denote) :
    keyIndPrimAnsPred w nAns g x
      (pqAuthPrimIface.dec g x (capDefault PrimBaseSpec (pqAuthPrimIface.enc g x))) := by
  rcases g with t | _
  · exact primBg_default hw h12 h16 t x
  · trivial

theorem keyIndPrimAnsPred_primBaseImpl {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {w nAns : ℕ} (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (g : pqAuthPrimIface.Tag) (x : (pqAuthPrimIface.dom g).denote)
    (u : PrimBaseSpec.Range (pqAuthPrimIface.enc g x))
    (hu : u ∈ support (primBaseImpl P (pqAuthPrimIface.enc g x))) :
    keyIndPrimAnsPred w nAns g x (pqAuthPrimIface.dec g x u) := by
  rcases g with t | _
  · exact primBg_primBaseImpl hP hw h12 h16 t x u hu
  · trivial

private theorem mem_support_liftImpl_apply {ι : Type} {T' : OracleSpec.{0, 0} ι}
    (impl : QueryImpl T' ProbComp) (q : T'.Domain) (s : Unit) (p : T'.Range q × Unit)
    (hp : p ∈ support ((liftImpl impl q).run s)) :
    ∃ u ∈ support (impl q), (u, s) = p := by
  have h : ∃ i, i ∈ support (impl q) ∧ p = (i, s) := by
    dsimp only [liftImpl] at hp
    rw [StateT.run_lift] at hp
    simpa [map_eq_bind_pure_comp] using hp
  rcases h with ⟨u, hu, rfl⟩
  exact ⟨u, hu, rfl⟩

theorem answersInSInv_keyIndPrim_capChalS {k : ℕ} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {w nAns : ℕ} (hw : 0 < w) (h12 : 12 * w ≤ nAns)
    (h16 : 2 ^ 16 ≤ nAns) (ps : Fin k → ℕ ⊕ PrimQuery → Bool) :
    AnswersInSInv (capChalS ps (capDefault PrimBaseSpec) (liftImpl (primBaseImpl P)) ∘ₛ
      wireBridge pqAuthPrimIface) (keyIndPrimAnsPred w nAns) (fun _ => True) := by
  refine answersInSInv_capChalS ps _ (liftImpl (primBaseImpl P)) _ (fun _ => True)
    (fun _ _ _ _ _ => trivial) (keyIndPrimAnsPred_default hw h12 h16) (fun g x s _ p hp => ?_)
  obtain ⟨u, hu, rfl⟩ := mem_support_liftImpl_apply _ _ _ _ hp
  exact keyIndPrimAnsPred_primBaseImpl hP hw h12 h16 g x u hu

theorem keyIndSigDdhAnsPred_default {w nAns : ℕ} (hw : 0 < w) (h12 : 12 * w ≤ nAns)
    (h16 : 2 ^ 16 ≤ nAns) (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote) :
    keyIndSigDdhAnsPred w nAns g x
      (pqAuthSigAndDdhIface.dec g x
        (capDefault (PrimBaseSpec + sigAndDdhSpec) (pqAuthSigAndDdhIface.enc g x))) := by
  rcases g with (t | _) | (m | ⟨⟩)
  · exact sigBg_default_all hw h12 h16 (.inl t) x
  · trivial
  · exact sigBg_default_all hw h12 h16 (.inr (.inl m)) x
  · exact sigBg_default_all hw h12 h16 (.inr (.inr ())) x

theorem answersInSInv_keyIndSigReal {k : ℕ} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    {w nAns : ℕ} (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ (SigQuery ⊕ DdhQuery) → Bool) :
    AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec))
      (sigReal P isValidDhTriple sk) ∘ₛ wireBridge pqAuthSigAndDdhIface)
      (keyIndSigDdhAnsPred w nAns) (fun _ => True) := by
  refine answersInSInv_capChalS ps _ (sigReal P isValidDhTriple sk) (keyIndSigDdhAnsPred w nAns)
    (fun _ => True) (fun _ _ _ _ _ => trivial) (keyIndSigDdhAnsPred_default hw h12 h16)
    (fun g x s _ p hp => ?_)
  rcases g with (t | _) | (m | ⟨⟩)
  · exact sigBg_sigReal hP isValidDhTriple sk hw h12 h16 (.inl t) x s p hp
  · trivial
  · exact sigBg_sigReal hP isValidDhTriple sk hw h12 h16 (.inr (.inl m)) x s p hp
  · exact sigBg_sigReal hP isValidDhTriple sk hw h12 h16 (.inr (.inr ())) x s p hp

theorem answersInSInv_keyIndGdhReal {k : ℕ} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sc : Bytes)
    {w nAns : ℕ} (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ (SigQuery ⊕ DdhQuery) → Bool) :
    AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec))
      (liftImpl (gdhReal P isValidDhTriple sc)) ∘ₛ wireBridge pqAuthSigAndDdhIface)
      (keyIndSigDdhAnsPred w nAns) (fun _ => True) := by
  refine answersInSInv_capChalS ps _ (liftImpl (gdhReal P isValidDhTriple sc))
    (keyIndSigDdhAnsPred w nAns) (fun _ => True) (fun _ _ _ _ _ => trivial)
    (keyIndSigDdhAnsPred_default hw h12 h16) (fun g x s _ p hp => ?_)
  obtain ⟨u, hu, rfl⟩ := mem_support_liftImpl_apply _ _ _ _ hp
  rcases g with (t | _) | (m | ⟨⟩)
  · exact sigBg_gdhReal hP isValidDhTriple sc hw h12 h16 (.inl t) x u hu
  · trivial
  · exact sigBg_gdhReal hP isValidDhTriple sc hw h12 h16 (.inr (.inl m)) x u hu
  · exact sigBg_gdhReal hP isValidDhTriple sc hw h12 h16 (.inr (.inr ())) x u hu

end AnsPreds

/-! ## 3. Generic 1-stage and 2-stage re-sampled wire + cap helpers -/

section GenericHelpers

/-- `pqPrimToAuthC` preserves primitive query counts (`primIfacePrimQueryWeight` vs
`authPrimIfacePrimQueryWeight`). -/
theorem pqPrimToAuthC_queries {Γ : List (_root_.ReductionDsl.Ty pqAtomicSig)}
    {t : _root_.ReductionDsl.Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrimIface Γ t) :
    (pqPrimToAuthC c).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight =
      c.queries primIfacePrimQueryWeight samplerZeroQueryWeight := by
  induction c <;> simp_all [pqPrimToAuthC, Comp.queries, authPrimIfacePrimQueryWeight,
    primIfacePrimQueryWeight, samplerZeroQueryWeight]

theorem pqPrimToAuthR2_totalQueries {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : _root_.ReductionDsl.Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps pqPrimIface G Cd rIn aIn aOut ch rIn2 out) (q : ℕ) :
    (pqPrimToAuthR2 R).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight q =
      R.totalQueries primIfacePrimQueryWeight samplerZeroQueryWeight q := by
  unfold TwoStageCostedReduction.totalQueries pqPrimToAuthR2
  dsimp only
  rw [pqPrimToAuthC_queries, pqPrimToAuthC_queries, pqPrimToAuthC_queries, pqPrimToAuthC_queries,
    pqPrimToAuthC_queries, pqPrimToAuthC_queries]

/-- Stage-1 and stage-2 `isPrimQuery₀` bounds for `reSampR2 f R` on `pqAuthPrimIface` from
`R.totalQueries ≤ q_prim`. -/
theorem reSampR2_authPrim_primBounded {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : _root_.ReductionDsl.Ty pqAtomicSig}
    (f : SampFn pqAuthPrimIface)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn .unit .bool ch rIn2 out)
    {q q_prim : ℕ}
    (hTot : R.totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight q ≤ q_prim) :
    (∀ (Adv : Unit → OracleComp (unifSpec + G) Bool) (x : rIn.denote),
      ((reSampR2 f R).eval1 Adv x q false).IsQueryBoundP
        (fun i => isPrimQuery₀ i = true) q_prim) ∧
    (∀ m (y : rIn2.denote),
      ((reSampR2 f R).eval2 m y q false).IsQueryBoundP
        (fun i => isPrimQuery₀ i = true) q_prim) := by
  have hTot' : (reSampR2 f R).totalQueries (I := reSampI pqAuthPrimIface f)
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight q ≤ q_prim :=
    (totalQueries_reSampR2 f R authPrimIfacePrimQueryWeight samplerZeroQueryWeight q).le.trans hTot
  unfold TwoStageCostedReduction.totalQueries at hTot'
  have hw : ∀ (g : (reSampI pqAuthPrimIface f).Tag) (x : ((reSampI pqAuthPrimIface f).dom g).denote),
      isPrimQuery₀ ((reSampI pqAuthPrimIface f).enc g x) = true →
        1 ≤ authPrimIfacePrimQueryWeight g := fun _ _ _ => Nat.le_refl 1
  have hU : ∀ n, ((reSampI pqAuthPrimIface f).fwdU n).IsQueryBoundP
      (fun i => isPrimQuery₀ i = true) 0 := fun n =>
    (isQueryBoundP_query_iff (spec := PrimBaseSpec)
      (fun i => isPrimQuery₀ i = true) (Sum.inl n) 0).2 (fun h => by cases h)
  refine ⟨fun Adv x => ?_, fun m y => ?_⟩
  · refine ((reSampR2 f R).eval1_queryBound (fun i => isPrimQuery₀ i = true)
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight hw hU Adv x q false).mono ?_
    generalize (reSampR2 f R).init.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight =
      qInit at hTot' ⊢
    generalize (reSampR2 f R).handlePre.queries authPrimIfacePrimQueryWeight
      samplerZeroQueryWeight = qPre at hTot' ⊢
    generalize (reSampR2 f R).handlePost.queries authPrimIfacePrimQueryWeight
      samplerZeroQueryWeight = qPost at hTot' ⊢
    generalize (reSampR2 f R).chDone.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight =
      qDone at hTot' ⊢
    generalize (reSampR2 f R).resume.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight =
      qRes at hTot' ⊢
    generalize (reSampR2 f R).finish.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight =
      qFin at hTot' ⊢
    have hMaxH : qPre ≤ max qPre qPost := le_max_left _ _
    have hMulH := Nat.mul_le_mul_left q hMaxH
    have hMaxDR : qDone ≤ max qDone qRes := le_max_left _ _
    omega
  · refine ((reSampR2 f R).eval2_queryBound (fun i => isPrimQuery₀ i = true)
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight hw hU m y q false).mono ?_
    generalize (reSampR2 f R).init.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight =
      qInit at hTot' ⊢
    generalize (reSampR2 f R).handlePre.queries authPrimIfacePrimQueryWeight
      samplerZeroQueryWeight = qPre at hTot' ⊢
    generalize (reSampR2 f R).handlePost.queries authPrimIfacePrimQueryWeight
      samplerZeroQueryWeight = qPost at hTot' ⊢
    generalize (reSampR2 f R).chDone.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight =
      qDone at hTot' ⊢
    generalize (reSampR2 f R).resume.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight =
      qRes at hTot' ⊢
    generalize (reSampR2 f R).finish.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight =
      qFin at hTot' ⊢
    have hMaxH : qPost ≤ max qPre qPost := le_max_right _ _
    have hMulH := Nat.mul_le_mul_left q hMaxH
    have hMaxDR : qRes ≤ max qDone qRes := le_max_right _ _
    omega

/-- `RunEqD` from pure primitive-elimination (`primElimL X P`) agreement on any `Good` class
whose implementations absorb `primElimL X P`. -/
theorem runEqD_of_primElimL (P : Primitives) {ιX : Type} {X : OracleSpec.{0, 0} ιX}
    {Good : ImplClass (PrimBaseSpec + X)} {α : Type}
    {oa₁ oa₂ : OracleComp (PrimBaseSpec + X) α}
    (habs : ∀ σ (impl : QueryImpl (PrimBaseSpec + X) (StateT σ ProbComp)) s, Good σ impl s →
      ∀ t, simulateQ impl (primElimL X P t) = impl t)
    (heq : simulateQ (primElimL X P) oa₁ = simulateQ (primElimL X P) oa₂) :
    RunEqD Good oa₁ oa₂ :=
  RunEqD.of_run_eq fun σ impl s hg => by
    rw [← simulateQ_simulateQ_of_absorb (primElimL X P) impl (habs σ impl s hg) oa₁, heq,
      simulateQ_simulateQ_of_absorb (primElimL X P) impl (habs σ impl s hg) oa₂]

private theorem fst_mem_support_of_mem_support_run {ι : Type} {T : OracleSpec.{0, 0} ι}
    {σ α : Type} (impl : QueryImpl T (StateT σ ProbComp)) (c : OracleComp T α) (s : σ)
    {p : α × σ} (hp : p ∈ support ((simulateQ impl c).run s)) : p.1 ∈ support c := by
  induction c using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp; simp
  | query_bind q mx ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
      mem_support_bind_iff] at hp ⊢
    obtain ⟨r, _, hp'⟩ := hp
    exact ⟨r.1, mem_support_query q r.1, ih r.1 r.2 hp'⟩

private theorem evalDistEq_bind_support {α β : Type} (mx : ProbComp α)
    {f g : α → ProbComp β} (hfg : ∀ a ∈ support mx, f a =ᵈ g a) :
    mx >>= f =ᵈ mx >>= g := by
  classical
  have hEq : mx >>= f = mx >>= fun a => if a ∈ support mx then f a else g a :=
    OracleComp.bind_congr_of_forall_mem_support mx fun a ha => by simp [ha]
  rw [hEq]
  refine EvalDistEq.bind_right mx fun a => ?_
  by_cases ha : a ∈ support mx
  · simp [ha, hfg a ha]
  · simp [ha]

theorem coinDropRel_deqS {ιX : Type} {X : OracleSpec.{0, 0} ιX} {α : Type}
    {m₁ m₂ : OracleComp (PrimBaseSpec + X) α} (h : CoinDropRel m₁ m₂) :
    DEqS (coinImplX X) m₁ m₂ := by
  induction h with
  | refl m => exact DEqS.refl m
  | dropUnif u m₁ m₂ _ ih =>
    intro σ impl hc s
    simp only [simulateQ_bind, StateT.run_bind]
    have hdrop : (u >>= fun _ => (simulateQ impl m₂).run s) =ᵈ (simulateQ impl m₂).run s :=
      evalDistEq_iff_evalDist_eq.mpr
        (by let : MeasurableSpace (α × σ) := ⊤; exact OracleComp.evalDist_bind_const u _)
    have hsim :
        ((simulateQ impl (simulateQ (coinImplX X) u)).run s >>=
          fun p => (simulateQ impl m₂).run p.2) =ᵈ
        (u >>= fun _ => (simulateQ impl m₂).run s) := by
      simpa only [bind_map_left] using
        EvalDistEq.bind_left (sim_coin hc u s) (fun p => (simulateQ impl m₂).run p.2)
    exact (ih σ impl hc s).trans (hdrop.symm.trans hsim.symm)
  | bind c k₁ k₂ _ ih =>
    intro σ impl hc s
    simp only [simulateQ_bind, StateT.run_bind]
    exact evalDistEq_bind_support ((simulateQ impl c).run s) fun p hp =>
      ih p.1 (fst_mem_support_of_mem_support_run impl c s hp) σ impl hc p.2
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- `RunEqD` from `CoinDropRel` after pure primitive elimination (`primElimL X P`) on any `Good`
class whose implementations absorb `primElimL X P` and satisfy `CoinUnif (coinImplX X)`. -/
theorem runEqD_of_coinDropRel_primElimL (P : Primitives) {ιX : Type} {X : OracleSpec.{0, 0} ιX}
    {Good : ImplClass (PrimBaseSpec + X)} {α : Type}
    {oa₁ oa₂ : OracleComp (PrimBaseSpec + X) α}
    (habs : ∀ σ (impl : QueryImpl (PrimBaseSpec + X) (StateT σ ProbComp)) s, Good σ impl s →
      ∀ t, simulateQ impl (primElimL X P t) = impl t)
    (hcoin : ∀ σ (impl : QueryImpl (PrimBaseSpec + X) (StateT σ ProbComp)) s, Good σ impl s →
      CoinUnif (coinImplX X) impl)
    (hrel : CoinDropRel (simulateQ (primElimL X P) oa₁) (simulateQ (primElimL X P) oa₂)) :
    RunEqD Good oa₁ oa₂ := by
  intro σ impl s hg
  rw [← simulateQ_simulateQ_of_absorb (primElimL X P) impl (habs σ impl s hg) oa₁,
    ← simulateQ_simulateQ_of_absorb (primElimL X P) impl (habs σ impl s hg) oa₂]
  exact coinDropRel_deqS hrel σ impl (hcoin σ impl s hg) s

/-- `RunEqD` from pure primitive-elimination (`primElim0 P`) agreement on `PrimBaseSpec`. -/
theorem runEqD_of_primElim0 (P : Primitives) {Good : ImplClass PrimBaseSpec} {α : Type}
    {oa₁ oa₂ : OracleComp PrimBaseSpec α}
    (habs : ∀ σ (impl : QueryImpl PrimBaseSpec (StateT σ ProbComp)) s, Good σ impl s →
      ∀ t, simulateQ impl (primElim0 P t) = impl t)
    (heq : simulateQ (primElim0 P) oa₁ = simulateQ (primElim0 P) oa₂) :
    RunEqD Good oa₁ oa₂ :=
  RunEqD.of_run_eq fun σ impl s hg => by
    rw [← simulateQ_simulateQ_of_absorb (primElim0 P) impl (habs σ impl s hg) oa₁, heq,
      simulateQ_simulateQ_of_absorb (primElim0 P) impl (habs σ impl s hg) oa₂]

/-- `capQ₀` is definitionally `MainSecurity.capQ` at `capDefault`. -/
theorem capQ₀_eq_capQ {ι : Type} {T : OracleSpec ι} [∀ i, Inhabited (T.Range i)] {k : ℕ}
    {α : Type} (ps : Fin k → ι → Bool) (b : Fin k → ℕ) (X : OracleComp T α) :
    capQ₀ ps b X = capQ ps b (capDefault T) X := rfl

/-- Typeclass-bound `BridgeCompatJ` wrapper for `B : WireSec W T I` and `br : TargetWireBridge W T`. -/
@[expose] def WireCompat {ιW ιT : Type} {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {I : Iface pqAtomicSig T}
    (B : WireSec W T I) (br : TargetWireBridge W T) : Prop :=
  @BridgeCompatJ _ _ _ I B.domCodec B.pairCodec _ _ _ _ B.wireIso br

/-- Typeclass-bound 1-stage `implA` kernel equality helper (`Rd` first so `Ty` indices unify
syntactically before checking `.denote` types). -/
@[expose] def KernelSim1Aux {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG} {W : OracleSpec.{0, 0} ιW}
    {T : OracleSpec.{0, 0} ιT} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (J : Iface pqAtomicSig T)
    [cD : BitCodec (wireSpec J).Domain]
    [cP : BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    (Ans : AnsPred J) {Cd : GameCodec pqAtomicSig G} {rIn out : _root_.ReductionDsl.Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps J G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G W T rIn.denote (_root_.ReductionDsl.Ty.unit :
        _root_.ReductionDsl.Ty pqAtomicSig).denote
      (_root_.ReductionDsl.Ty.bool : _root_.ReductionDsl.Ty pqAtomicSig).denote out.denote)
    (R : OracleRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote) : Prop :=
  simulateQ (implA J Ans)
      (R.evalKernel w RAMMacros.none (wire.withBridge (wireBridgeT J)) (fun _ => oa) x qFuel) =
    simulateQ (implA J Ans) (wireRedR Rd (fun _ => oa) x)

/-- 1-stage `implA` kernel equality for `R` against `reSampR f Rd` over `B : WireSec W T I`. -/
@[expose] def KernelSim1 {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG} {W : OracleSpec.{0, 0} ιW}
    {T : OracleSpec.{0, 0} ιT} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B : WireSec W T I) (f : SampFn I) (Ans : AnsPred I)
    {Cd : GameCodec pqAtomicSig G} {rIn out : _root_.ReductionDsl.Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote)
    (R : OracleRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote) : Prop :=
  KernelSim1Aux (reSampI I f) (cD := (B.reSamp f).domCodec) (cP := (B.reSamp f).pairCodec)
    Ans (reSampR f Rd) wire R w qFuel oa x

private theorem runEqD_wire_of_kernelSim1Aux {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (J : Iface pqAtomicSig T)
    [cD : BitCodec (wireSpec J).Domain]
    [cP : BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    (e : WireIso (wireSpec J) W)
    (Ans : AnsPred J) {Cd : GameCodec pqAtomicSig G}
    {rIn out : _root_.ReductionDsl.Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps J G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G W T rIn.denote (_root_.ReductionDsl.Ty.unit :
        _root_.ReductionDsl.Ty pqAtomicSig).denote
      (_root_.ReductionDsl.Ty.bool : _root_.ReductionDsl.Ty pqAtomicSig).denote out.denote)
    (hcompat : BridgeCompatJ e wire.bridge)
    (R : OracleRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim1Aux J Ans Rd wire R w qFuel oa x)
    {Good : ImplClass T}
    (hGood : ∀ σ (chal : QueryImpl T (StateT σ ProbComp)) s, Good σ chal s →
      ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge J) Ans Inv ∧ Inv s) :
    RunEqD Good (R.eval w RAMMacros.none wire (fun _ => oa) x qFuel) (Rd.eval (fun _ => oa) x) :=
  runEqD_of_kernel_wire Rd R w RAMMacros.none e wire hcompat Ans (fun _ => oa) x qFuel hSim hGood

/-- 1-stage `RunEqD` from `KernelSim1` over any `B : WireSec W T I` with `WireCompat B br`. -/
theorem runEqD_wire_of_kernelSim1 {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B : WireSec W T I) {br : TargetWireBridge W T}
    (hB : WireCompat B br)
    (f : SampFn I) (Ans : AnsPred I) {Cd : GameCodec pqAtomicSig G}
    {rIn out : _root_.ReductionDsl.Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote)
    (hw_br : wire.bridge = br)
    (R : OracleRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim1 B f Ans Rd wire R w qFuel oa x)
    {Good : ImplClass T}
    (hGood : ∀ σ (chal : QueryImpl T (StateT σ ProbComp)) s, Good σ chal s →
      ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge (reSampI I f)) Ans Inv ∧ Inv s) :
    RunEqD Good (R.eval w RAMMacros.none wire (fun _ => oa) x qFuel)
      ((reSampR f Rd).eval (fun _ => oa) x) :=
  runEqD_wire_of_kernelSim1Aux (reSampI I f) (cD := (B.reSamp f).domCodec)
    (cP := (B.reSamp f).pairCodec) (B.reSamp f).wireIso Ans (reSampR f Rd) wire
    (hw_br ▸ B.reSamp_bridgeCompat f hB) R w qFuel oa x hSim hGood

/-- Typeclass-bound 2-stage `implA` kernel coupling + stage-2 equality helper (`Rd` first so `Ty`
indices unify syntactically before checking `.denote` types). -/
@[expose] def KernelSim2Aux {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG} {W : OracleSpec.{0, 0} ιW}
    {T : OracleSpec.{0, 0} ιT} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (J : Iface pqAtomicSig T)
    [cD : BitCodec (wireSpec J).Domain]
    [cP : BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    (Ans : AnsPred J) {Cd : GameCodec pqAtomicSig G}
    {rIn ch rIn2 out : _root_.ReductionDsl.Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps J G Cd rIn .unit .bool ch rIn2 out)
    (YOK : rIn2.denote → Prop)
    (wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote
      (_root_.ReductionDsl.Ty.unit : _root_.ReductionDsl.Ty pqAtomicSig).denote
      (_root_.ReductionDsl.Ty.bool : _root_.ReductionDsl.Ty pqAtomicSig).denote out.denote)
    (R : TwoStageRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote) : Prop :=
  ∃ RelMid : RAMTransducerMid G (_root_.ReductionDsl.Ty.bool :
        _root_.ReductionDsl.Ty pqAtomicSig).denote R.r →
      Mid G (_root_.ReductionDsl.Ty.bool : _root_.ReductionDsl.Ty pqAtomicSig).denote
        Rd.π.denote Rd.σ.denote ch.denote → Prop,
    Coup (fun p q => p.1 = q.1 ∧ RelMid p.2 q.2)
      (simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.liftImpl (implA J Ans))
        (R.eval1Kernel w RAMMacros.none (wire.withBridges (wireBridgeT J) (wireBridgeT J))
          (fun _ => oa) x qFuel))
      (simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.liftImpl (implA J Ans))
        (wireEval1 Rd (fun _ => oa) x qFuel wire.cAOut.defaultVal)) ∧
    ∀ mid m, RelMid mid m → ∀ y : rIn2.denote, YOK y →
      simulateQ (implA J Ans)
          (R.eval2Kernel w RAMMacros.none (wire.withBridges (wireBridgeT J) (wireBridgeT J))
            mid y qFuel) =
        simulateQ (implA J Ans) (wireEval2 Rd m y qFuel wire.cAOut.defaultVal)

/-- 2-stage `implA` kernel coupling + stage-2 equality for `R` against `reSampR2 f Rd`. -/
@[expose] def KernelSim2 {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG} {W : OracleSpec.{0, 0} ιW}
    {T : OracleSpec.{0, 0} ιT} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B : WireSec W T I) (f : SampFn I) (Ans : AnsPred I)
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : _root_.ReductionDsl.Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps I G Cd rIn .unit .bool ch rIn2 out)
    (YOK : rIn2.denote → Prop)
    (wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote Unit Bool out.denote)
    (R : TwoStageRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote) : Prop :=
  KernelSim2Aux (reSampI I f) (cD := (B.reSamp f).domCodec) (cP := (B.reSamp f).pairCodec)
    Ans (reSampR2 f Rd) YOK wire R w qFuel oa x

private theorem runEqD2_wire_of_kernelSim2Aux {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (J : Iface pqAtomicSig T)
    [cD : BitCodec (wireSpec J).Domain]
    [cP : BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    (e : WireIso (wireSpec J) W)
    (Ans : AnsPred J) {Cd : GameCodec pqAtomicSig G}
    {rIn ch rIn2 out : _root_.ReductionDsl.Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps J G Cd rIn .unit .bool ch rIn2 out)
    (YOK : rIn2.denote → Prop)
    (wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote
      (_root_.ReductionDsl.Ty.unit : _root_.ReductionDsl.Ty pqAtomicSig).denote
      (_root_.ReductionDsl.Ty.bool : _root_.ReductionDsl.Ty pqAtomicSig).denote out.denote)
    (hc₁ : BridgeCompatJ e wire.bridge₁)
    (hc₂ : BridgeCompatJ e wire.bridge₂)
    (R : TwoStageRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim2Aux J Ans Rd YOK wire R w qFuel oa x)
    {k : ℕ} (ps : Fin k → ιT → Bool) (b₁ b₂ : Fin k → ℕ) (d : (i : ιT) → T i)
    {Good₁ : QueryImpl T ProbComp → Prop} {Good₂ : ImplClass T}
    (hd : ∀ g x', Ans g x' (J.dec g x' (d (J.enc g x'))))
    (hG₁ : ∀ impl, Good₁ impl → ∀ g x' u, u ∈ support (impl (J.enc g x')) → Ans g x' (J.dec g x' u))
    (hG₂ : ∀ σ (impl₂ : QueryImpl T (StateT σ ProbComp)) s, Good₂ σ impl₂ s →
      ∃ Inv, AnswersInSInv (capChalS ps d impl₂ ∘ₛ wireBridge J) Ans Inv ∧ Inv (b₂, s))
    (hY₁ : ∀ j, IsQueryBoundP (Rd.eval1 (fun _ => oa) x qFuel wire.cAOut.defaultVal)
      (fun i => ps j i = true) (b₁ j))
    (hY₂ : ∀ m y, YOK y → ∀ j, IsQueryBoundP (Rd.eval2 m y qFuel wire.cAOut.defaultVal)
      (fun i => ps j i = true) (b₂ j)) :
    RunEqD2 Good₁ Good₂ YOK
      (capQ ps b₁ d (R.eval1 w RAMMacros.none wire (fun _ => oa) x qFuel))
      (fun mid y => capQ ps b₂ d (R.eval2 w RAMMacros.none wire mid y qFuel))
      (Rd.eval1 (fun _ => oa) x qFuel wire.cAOut.defaultVal)
      (fun m y => Rd.eval2 m y qFuel wire.cAOut.defaultVal) := by
  obtain ⟨RelMid, hK₁, hK₂⟩ := hSim
  exact transducer2_wire_capQ_runEqD2 Rd R e e wire hc₁ hc₂ RelMid (fun _ => oa) qFuel qFuel x
    hK₁ hK₂ ps b₁ b₂ d hd hG₁ hG₂ hY₁ hY₂

/-- 2-stage `RunEqD2` from `KernelSim2` over any `B : WireSec W T I` with `WireCompat B br`. -/
theorem runEqD2_wire_of_kernelSim2 {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B : WireSec W T I) {br : TargetWireBridge W T}
    (hB : WireCompat B br)
    (f : SampFn I) (Ans : AnsPred I) {Cd : GameCodec pqAtomicSig G}
    {rIn ch rIn2 out : _root_.ReductionDsl.Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps I G Cd rIn .unit .bool ch rIn2 out)
    (YOK : rIn2.denote → Prop)
    (wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote Unit Bool out.denote)
    (hw₁ : wire.bridge₁ = br)
    (hw₂ : wire.bridge₂ = br)
    (R : TwoStageRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim2 B f Ans Rd YOK wire R w qFuel oa x)
    {k : ℕ} (ps : Fin k → ιT → Bool) (b₁ b₂ : Fin k → ℕ) (d : (i : ιT) → T i)
    {Good₁ : QueryImpl T ProbComp → Prop} {Good₂ : ImplClass T}
    (hd : ∀ g x', Ans g x' ((reSampI I f).dec g x' (d ((reSampI I f).enc g x'))))
    (hG₁ : ∀ impl, Good₁ impl → ∀ g x' u,
      u ∈ support (impl ((reSampI I f).enc g x')) → Ans g x' ((reSampI I f).dec g x' u))
    (hG₂ : ∀ σ (impl₂ : QueryImpl T (StateT σ ProbComp)) s, Good₂ σ impl₂ s →
      ∃ Inv, AnswersInSInv (capChalS ps d impl₂ ∘ₛ wireBridge (reSampI I f)) Ans Inv ∧ Inv (b₂, s))
    (hY₁ : ∀ j, IsQueryBoundP ((reSampR2 f Rd).eval1 (fun _ => oa) x qFuel wire.cAOut.defaultVal)
      (fun i => ps j i = true) (b₁ j))
    (hY₂ : ∀ m y, YOK y → ∀ j,
      IsQueryBoundP ((reSampR2 f Rd).eval2 m y qFuel wire.cAOut.defaultVal)
        (fun i => ps j i = true) (b₂ j)) :
    RunEqD2 Good₁ Good₂ YOK
      (capQ ps b₁ d (R.eval1 w RAMMacros.none wire (fun _ => oa) x qFuel))
      (fun mid y => capQ ps b₂ d (R.eval2 w RAMMacros.none wire mid y qFuel))
      ((reSampR2 f Rd).eval1 (fun _ => oa) x qFuel wire.cAOut.defaultVal)
      (fun m y => (reSampR2 f Rd).eval2 m y qFuel wire.cAOut.defaultVal) :=
  runEqD2_wire_of_kernelSim2Aux (reSampI I f) (cD := (B.reSamp f).domCodec)
    (cP := (B.reSamp f).pairCodec) (B.reSamp f).wireIso Ans (reSampR2 f Rd) YOK wire
    (hw₁ ▸ B.reSamp_bridgeCompat f hB) (hw₂ ▸ B.reSamp_bridgeCompat f hB)
    R w qFuel oa x hSim ps b₁ b₂ d hd hG₁ hG₂ hY₁ hY₂

/-- 1-stage `RunEqD` for `reSampR f Rd` on abstract `Rd` (avoids unfolding concrete programs). -/
theorem runEqD_reSampR {ιG ιT : Type} {G : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    {I : Iface pqAtomicSig T} (f : SampFn I) (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    {Cd : GameCodec pqAtomicSig G} {rIn out : _root_.ReductionDsl.Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote) {Good : ImplClass T}
    (hGood : ∀ σ (chal : QueryImpl T (StateT σ ProbComp)) s, Good σ chal s →
      CoinUnif (fun m => (reSampI I f).fwdU m) chal) :
    RunEqD Good ((reSampR f Rd).eval (fun _ => oa) x) (Rd.eval (fun _ => oa) x) :=
  RunEqD.of_DEqS (eval_reSampR f hf Rd (fun _ => oa) x) hGood

/-- 1-stage `RunEqD` for `pqSigDdhToAuthR Rd` on abstract `Rd`. -/
theorem runEqD_pqSigDdhToAuthR {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    {Cd : GameCodec pqAtomicSig G} {rIn out : _root_.ReductionDsl.Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn .unit .bool out)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    {Good : ImplClass (PrimBaseSpec + sigAndDdhSpec)} :
    RunEqD Good ((pqSigDdhToAuthR Rd).eval (fun _ => oa) x) (Rd.eval (fun _ => oa) x) :=
  RunEqD.of_run_eq fun _ _ _ _ => by rw [pqSigDdhToAuthR_eval]

/-- 2-stage `RunEqD2` for `pqPrimToAuthR2 Rd` on abstract `Rd`. -/
theorem runEqD2_pqPrimToAuthR2 {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : _root_.ReductionDsl.Ty pqAtomicSig}
    {Good₁ : QueryImpl PrimBaseSpec ProbComp → Prop} {Good₂ : ImplClass PrimBaseSpec}
    {YOK : rIn2.denote → Prop}
    (Rd : TwoStageCostedReduction pqAtomicOps pqPrimIface G Cd rIn .unit .bool ch rIn2 out)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote) (q₁ q₂ : ℕ) (dflt : Bool) :
    RunEqD2 Good₁ Good₂ YOK
      ((pqPrimToAuthR2 Rd).eval1 (fun _ => oa) x q₁ dflt)
      (fun m y => (pqPrimToAuthR2 Rd).eval2 m y q₂ dflt)
      (Rd.eval1 (fun _ => oa) x q₁ dflt)
      (fun m y => Rd.eval2 m y q₂ dflt) := by
  have h1 := pqPrimToAuthR2_eval1 Rd (fun _ => oa) x q₁ dflt
  have h2 : (fun m y => (pqPrimToAuthR2 Rd).eval2 m y q₂ dflt) =
      (fun m y => Rd.eval2 m y q₂ dflt) :=
    funext fun m => funext fun y => pqPrimToAuthR2_eval2 Rd m y q₂ dflt
  dsimp only [pqPrimToAuthR2] at h1 h2 ⊢
  rw [h1, h2]
  intro _ _ _ _ hΦ
  exact EvalDistEq.bind_right _ fun cm => hΦ cm.1 _ _ fun _ _ =>
    RunEqD.of_run_eq fun _ _ _ _ => rfl

theorem absorb_liftImpl_gdhReal (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sc : Bytes)
    (t : ((ℕ ⊕ PrimQuery) ⊕ (SigQuery ⊕ DdhQuery))) :
    simulateQ (liftImpl (gdhReal P isValidDhTriple sc)) (primElimL sigAndDdhSpec P t) =
      liftImpl (gdhReal P isValidDhTriple sc) t := by
  apply StateT.ext; intro u
  rw [run_liftImpl]
  dsimp only [gdhReal, liftImpl]
  rw [absorb_primBaseImpl_add P _ t, StateT.run_lift]
  simp only [map_eq_bind_pure_comp, Function.comp_def]

theorem implS_prim_liftImpl_gdhReal (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sc : Bytes) (q : PrimQuery) :
    liftImpl (gdhReal P isValidDhTriple sc) (Sum.inl (Sum.inr q)) = pure (primVal P q) := by
  apply StateT.ext; intro u
  dsimp only [liftImpl, gdhReal]
  rw [StateT.run_lift, QueryImpl.add_apply_inl, primBaseImpl_inr]
  simp only [pure_bind]
  rfl

end GenericHelpers

/-! ## 4. `KeyInd` kernel simulation obligations & `KeyIndAdvLink` assembly -/

section KeyIndLink

/-- **Kernel simulation equalities for the three `KeyInd` transducers (`sigH`, `gdhH`, `shcrK`):**
parameterized over pull-back `WireSec` sections `B_sig` and `B_prim` (defaulting to
`pqAuthSigDdhWireSec` and `pqAuthPrimWireSec`, and also accepting L3's `CanonComp` width-capped
sections directly). No `SpqrOutBounded` hypothesis is needed because `KeyInd` queries only the 11
fixed-width handshake `PTag`s. -/
structure KeyIndKernelSim (S : Setup) (b : QueryBudget) (w nAns : ℕ) (hw : 0 < w)
    (R : KeyIndReds) (A : BoundedAdv (KeyIndAdversary S) b)
    (B_sig : WireSec (primSpec + sigAndDdhSpec)
      (PrimBaseSpec + _root_.SignalPqxdh.Costed.sigAndDdhOracle.spec) pqAuthSigAndDdhIface :=
      pqAuthSigDdhWireSec)
    (B_prim : WireSec primSpec PrimBaseSpec pqAuthPrimIface := pqAuthPrimWireSec) : Prop where
  sig_kernel :
    ∀ pk : Bytes, SigInHonest pk →
      KernelSim1 B_sig (pqBaseSampFn w hw) (keyIndSigDdhAnsPred w nAns)
        (pqSigDdhToAuthR (sigKeyInd1KeyKindAtomicProgH S b))
        (sigWire (keyIndGame S)) R.sig w b.q_total A.1.run pk
  gdh_kernel :
    ∀ U V : Bytes, GdhInHonest (U, V) →
      KernelSim1 B_sig (pqBaseSampFn w hw) (keyIndSigDdhAnsPred w nAns)
        (pqSigDdhToAuthR (fgKeyInd1KeyGapDhKindAtomicProgH S b))
        (gdhWire (keyIndGame S)) R.gdh w b.q_total A.1.run (U, V)
  shcr_kernel :
    ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) → ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      KernelSim2 B_prim (pqBaseSampFn w hw) (keyIndPrimAnsPred w nAns)
        (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b)) (shcrYOK P)
        (shcrWire (keyIndGame S)) R.shcr w b.q_total A.1.run (pk, sk)

theorem primOnly_isPrimQuery {ιX : Type} :
    PrimOnly (isPrimQuery (ι := ιX)) := by
  rintro ((_ | q) | _) h
  · cases h
  · exact ⟨q, rfl⟩
  · cases h

theorem sigCap_split :
    ∀ j : Fin 3,
      PrimOnly (![isSigChalQuery, isDdhChalQuery, isPrimQuery] j) ∨
        PrimFree (![isSigChalQuery, isDdhChalQuery, isPrimQuery] j) := by
  intro j
  fin_cases j
  · exact Or.inr fun _ => rfl
  · exact Or.inr fun _ => rfl
  · exact Or.inl primOnly_isPrimQuery

theorem sigCap_coin_false :
    ∀ (j : Fin 3) (n : ℕ),
      (![isSigChalQuery, isDdhChalQuery, isPrimQuery] j)
        (Sum.inl (Sum.inl n) : (ℕ ⊕ PrimQuery) ⊕ (SigQuery ⊕ DdhQuery)) = false := by
  intro j n; fin_cases j <;> rfl

theorem gdhCap_split :
    ∀ j : Fin 3,
      PrimOnly (![isDdhChalQuery, isSigChalQuery, isPrimQuery] j) ∨
        PrimFree (![isDdhChalQuery, isSigChalQuery, isPrimQuery] j) := by
  intro j
  fin_cases j
  · exact Or.inr fun _ => rfl
  · exact Or.inr fun _ => rfl
  · exact Or.inl primOnly_isPrimQuery

theorem gdhCap_coin_false :
    ∀ (j : Fin 3) (n : ℕ),
      (![isDdhChalQuery, isSigChalQuery, isPrimQuery] j)
        (Sum.inl (Sum.inl n) : (ℕ ⊕ PrimQuery) ⊕ (SigQuery ⊕ DdhQuery)) = false := by
  intro j n; fin_cases j <;> rfl

/-- Shared 3-arm `KeyIndAdvLink` assembler from per-arm `RunEqD` / `RunEqD2` simulations. -/
theorem keyIndAdvLink_of_armRunEq {S : Setup} {b : QueryBudget} {w : ℕ}
    {R : KeyIndReds} {A : BoundedAdv (KeyIndAdversary S) b}
    (Good₁ Good₃ : Primitives → ImplClass (PrimBaseSpec + sigAndDdhSpec))
    (hArm1 : ∀ P, CryptoWellFormedPrimitivesδ P → ∀ pk, (∃ sk, pk = P.x25519Base sk) →
      RunEqD (Good₁ P)
        (R.sig.eval w RAMMacros.none (sigWire (keyIndGame S)) (fun _ => A.1.run) pk b.q_total)
        ((sigKeyInd1KeyKindAtomicProgH S b).eval (fun _ => A.1.run) pk))
    (hGood1 : ∀ P, CryptoWellFormedPrimitivesδ P → ∀ sk,
      Good₁ P _
        (capChalS ![isSigChalQuery, isDdhChalQuery, isPrimQuery]
          (capDefault (PrimBaseSpec + sigAndDdhSpec)) (sigReal P P.isValidDhTriple sk))
        (![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b], []))
    (hArm2 : ∀ P, CryptoWellFormedPrimitivesδ P → ∀ pk sk, (pk.length ≤ 1568 ∧ sk.length ≤ 3168) →
      RunEqD2 (fun impl => impl = primBaseImpl P)
        (fun σ impl s => HEq σ Unit ∧ HEq impl (liftImpl (primBaseImpl P)) ∧ HEq s ())
        (shcrYOK P)
        (capQ ![isPrimQuery₀] ![primQueryBudget S b] (capDefault PrimBaseSpec)
          (R.shcr.eval1 w RAMMacros.none (shcrWire (keyIndGame S)) (fun _ => A.1.run)
            (pk, sk) b.q_total))
        (fun st y => capQ ![isPrimQuery₀] ![primQueryBudget S b] (capDefault PrimBaseSpec)
          (R.shcr.eval2 w RAMMacros.none (shcrWire (keyIndGame S)) st y b.q_total))
        ((shcrKeyInd1KeyKindAtomicProg S b).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false)
        (fun m y => (shcrKeyInd1KeyKindAtomicProg S b).eval2 m y b.q_total false))
    (hArm3 : ∀ P, CryptoWellFormedPrimitivesδ P → ∀ U V,
      ((∃ u, U = P.x25519Base u) ∧ (∃ v, V = P.x25519Base v)) →
      RunEqD (Good₃ P)
        (R.gdh.eval w RAMMacros.none (gdhWire (keyIndGame S)) (fun _ => A.1.run) (U, V) b.q_total)
        ((fgKeyInd1KeyGapDhKindAtomicProgH S b).eval (fun _ => A.1.run) (U, V)))
    (hGood3 : ∀ P, CryptoWellFormedPrimitivesδ P → ∀ sc,
      Good₃ P _
        (capChalS ![isDdhChalQuery, isSigChalQuery, isPrimQuery]
          (capDefault (PrimBaseSpec + sigAndDdhSpec))
          (liftImpl (gdhReal P P.isValidDhTriple sc)))
        (![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b], ())) :
    KeyIndAdvLink S (pqxdhKeyInd1KeyKindCostedSims S).eval b w R A := by
  let Gs : Primitives → ImplClass (PrimBaseSpec + sigAndDdhSpec) := fun P σ impl s =>
    ∃ sk, HEq σ (List Bytes) ∧
      HEq impl (sigReal P P.isValidDhTriple sk) ∧ HEq s ([] : List Bytes)
  let Gg : Primitives → ImplClass (PrimBaseSpec + sigAndDdhSpec) := fun P σ impl s =>
    ∃ sc, HEq σ Unit ∧ HEq impl (liftImpl (gdhReal P P.isValidDhTriple sc)) ∧ HEq s ()
  let G2 : Primitives → ImplClass PrimBaseSpec := fun P σ impl s =>
    HEq σ Unit ∧ HEq impl (liftImpl (primBaseImpl P)) ∧ HEq s ()
  refine KeyIndAdvLink.of_runEqD_base Gs Gg G2
    (fun P hP => ⟨fun pk hpk => ?_, fun sk => ⟨sk, .rfl, .rfl, .rfl⟩⟩)
    (fun P hP => ⟨fun pk sk hkp => hArm2 P hP pk sk hkp, ⟨.rfl, .rfl, .rfl⟩⟩)
    (fun P hP => ⟨fun U V hUV => ?_, fun u => ⟨u, .rfl, .rfl, .rfl⟩⟩)
  · dsimp only [KeyIndReds.sigAdv, _root_.SignalPqxdh.Security.RAM.sigAdvOf,
      pqxdhKeyInd1KeyKindCostedSims, _root_.SignalPqxdh.Security.KeyIndCostedReductionFamily.eval]
    rw [capQ₀_eq_capQ]
    refine runEqD_capQ_primElim P ![isSigChalQuery, isDdhChalQuery, isPrimQuery]
      ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
      (capDefault (PrimBaseSpec + sigAndDdhSpec)) (hArm1 P hP pk hpk) ?_ ?_ sigCap_split ?_ ?_ ?_
    · rintro σ impl s ⟨sk, hσ, himpl, hs⟩; cases hσ; cases himpl; cases hs; exact hGood1 P hP sk
    · rintro σ impl s ⟨sk, hσ, himpl, hs⟩; cases hσ; cases himpl; cases hs
      exact implS_prim_liftTarget_add P _
    · intro j hj; fin_cases j
      · rcases hj (.inr (.inl (.sign []))) rfl with ⟨_, h⟩; cases h
      · rcases hj (.inr (.inr ([], [], []))) rfl with ⟨_, h⟩; cases h
      · exact sigKeyInd1KeyKindAtomicProgH_primBounded_gdhPrimQueryBudget S b A pk
    · intro j hj; fin_cases j
      · exact sigKeyInd1KeyKindAtomicProgH_sigCap P S b A hP pk hpk
      · exact sigKeyInd1KeyKindAtomicProgH_ddhCap P S b A hP pk hpk
      · exfalso; exact Bool.noConfusion (hj (.x25519Base []))
    · refine runEqD_of_coinDropRel_primElimL P
        (fun σ impl s ⟨sk, hσ, himpl, hs⟩ => by
          cases hσ; cases himpl; cases hs; exact absorb_primBaseImpl_liftTarget_add P _)
        (fun σ impl s ⟨sk, hσ, himpl, hs⟩ => by
          cases hσ; cases himpl; cases hs; exact coinUnif_sigReal P P.isValidDhTriple sk)
        (sigKeyInd1KeyKindAtomicProgH_elim P S b hP (fun _ => A.1.run) pk hpk)
  · dsimp only [KeyIndReds.gdhAdv, _root_.SignalPqxdh.Security.RAM.gdhAdvOf,
      pqxdhKeyInd1KeyKindCostedSims, _root_.SignalPqxdh.Security.KeyIndCostedReductionFamily.eval]
    rw [capQ₀_eq_capQ]
    refine runEqD_capQ_primElim P ![isDdhChalQuery, isSigChalQuery, isPrimQuery]
      ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (capDefault (PrimBaseSpec + sigAndDdhSpec)) (hArm3 P hP U V hUV) ?_ ?_ gdhCap_split ?_ ?_ ?_
    · rintro σ impl s ⟨sc, hσ, himpl, hs⟩; cases hσ; cases himpl; cases hs; exact hGood3 P hP sc
    · rintro σ impl s ⟨sc, hσ, himpl, hs⟩ q; cases hσ; cases himpl; cases hs
      exact implS_prim_liftImpl_gdhReal P P.isValidDhTriple sc q
    · intro j hj; fin_cases j
      · rcases hj (.inr (.inr ([], [], []))) rfl with ⟨_, h⟩; cases h
      · rcases hj (.inr (.inl (.sign []))) rfl with ⟨_, h⟩; cases h
      · exact fgKeyInd1KeyGapDhKindAtomicProgH_primBounded_gdhPrimQueryBudget S b A (U, V)
    · intro j hj; fin_cases j
      · exact fgKeyInd1KeyGapDhKindAtomicProgH_ddhCap P S b A hP U V hUV
      · exact fgKeyInd1KeyGapDhKindAtomicProgH_sigCap P S b A hP U V hUV
      · exfalso; exact Bool.noConfusion (hj (.x25519Base []))
    · refine runEqD_of_coinDropRel_primElimL P
        (fun σ impl s ⟨sc, hσ, himpl, hs⟩ t => by
          cases hσ; cases himpl; cases hs; exact absorb_liftImpl_gdhReal P P.isValidDhTriple sc t)
        (fun σ impl s ⟨sc, hσ, himpl, hs⟩ => by
          cases hσ; cases himpl; cases hs; exact coinUnif_gdhReal P P.isValidDhTriple sc)
        (fgKeyInd1KeyGapDhKindAtomicProgH_elim P S b hP (fun _ => A.1.run) (U, V) hUV)

end KeyIndLink

/-! ## 5. `Auth` hoisted caps, `primElim` refinements, and `AuthAdvLink` assembly -/

section AuthLink

private theorem fst_mem_support_of_mem_support_run_auth {ι : Type} {T : OracleSpec.{0, 0} ι}
    {σ α : Type} (impl : QueryImpl T (StateT σ ProbComp)) (c : OracleComp T α) (s : σ)
    {p : α × σ} (hp : p ∈ support ((simulateQ impl c).run s)) : p.1 ∈ support c := by
  induction c using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp; simp
  | query_bind q mx ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
      mem_support_bind_iff] at hp ⊢
    obtain ⟨r, _, hp'⟩ := hp
    exact ⟨r.1, mem_support_query q r.1, ih r.1 r.2 hp'⟩

private theorem evalDistEq_bind_support_auth {α β : Type} (mx : ProbComp α)
    {f g : α → ProbComp β} (hfg : ∀ a ∈ support mx, f a =ᵈ g a) :
    mx >>= f =ᵈ mx >>= g := by
  classical
  have hEq : mx >>= f = mx >>= fun a => if a ∈ support mx then f a else g a :=
    OracleComp.bind_congr_of_forall_mem_support mx fun a ha => by simp [ha]
  rw [hEq]
  refine EvalDistEq.bind_right mx fun a => ?_
  by_cases ha : a ∈ support mx
  · simp [ha, hfg a ha]
  · simp [ha]

theorem authCoinDropRel_deqS {ιX : Type} {X : OracleSpec.{0, 0} ιX} {α : Type}
    {m₁ m₂ : OracleComp (PrimBaseSpec + X) α} (h : AuthCoinDropRel m₁ m₂) :
    DEqS
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine.coinImplX X)
      m₁ m₂ := by
  induction h with
  | refl m => exact DEqS.refl m
  | dropUnif u m₁ m₂ _ ih =>
    intro σ impl hc s
    simp only [simulateQ_bind, StateT.run_bind]
    have hdrop : (u >>= fun _ => (simulateQ impl m₂).run s) =ᵈ (simulateQ impl m₂).run s :=
      evalDistEq_iff_evalDist_eq.mpr
        (by let : MeasurableSpace (α × σ) := ⊤; exact OracleComp.evalDist_bind_const u _)
    have hsim :
        ((simulateQ impl
            (simulateQ
              (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine.coinImplX X)
              u)).run s >>=
          fun p => (simulateQ impl m₂).run p.2) =ᵈ
        (u >>= fun _ => (simulateQ impl m₂).run s) := by
      simpa only [bind_map_left] using
        EvalDistEq.bind_left (sim_coin hc u s) (fun p => (simulateQ impl m₂).run p.2)
    exact (ih σ impl hc s).trans (hdrop.symm.trans hsim.symm)
  | bind c k₁ k₂ _ ih =>
    intro σ impl hc s
    simp only [simulateQ_bind, StateT.run_bind]
    exact evalDistEq_bind_support_auth ((simulateQ impl c).run s) fun p hp =>
      ih p.1 (fst_mem_support_of_mem_support_run_auth impl c s hp) σ impl hc p.2
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem runEqD_of_authCoinDropRel_primElimL (P : Primitives) {ιX : Type} {X : OracleSpec.{0, 0} ιX}
    {Good : ImplClass (PrimBaseSpec + X)} {α : Type}
    {oa₁ oa₂ : OracleComp (PrimBaseSpec + X) α}
    (habs : ∀ σ (impl : QueryImpl (PrimBaseSpec + X) (StateT σ ProbComp)) s, Good σ impl s →
      ∀ t, simulateQ impl (primElimL X P t) = impl t)
    (hcoin : ∀ σ (impl : QueryImpl (PrimBaseSpec + X) (StateT σ ProbComp)) s, Good σ impl s →
      CoinUnif
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine.coinImplX X)
        impl)
    (hrel : AuthCoinDropRel (simulateQ (primElimL X P) oa₁) (simulateQ (primElimL X P) oa₂)) :
    RunEqD Good oa₁ oa₂ := by
  intro σ impl s hg
  rw [← simulateQ_simulateQ_of_absorb (primElimL X P) impl (habs σ impl s hg) oa₁,
    ← simulateQ_simulateQ_of_absorb (primElimL X P) impl (habs σ impl s hg) oa₂]
  exact authCoinDropRel_deqS hrel σ impl (hcoin σ impl s hg) s

/-- Challenger `sig` and `ddh` query caps of `a1s2KindProgH` modulo `primElimL`, proved
via `a1s2KindProgH_elim` and `Auth1KeyKindBundle`. -/
theorem a1s2KindProgH_sig_ddh_caps (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (hP : CryptoWellFormedPrimitivesδ P)
    (pk : Bytes) (hpk : ∃ sk, pk = P.x25519Base sk) :
    IsQueryBoundP (simulateQ (primElimL sigAndDdhSpec P)
        ((a1s2KindProgH S b).eval (fun _ => A.1.run) pk))
        (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) ∧
      IsQueryBoundP (simulateQ (primElimL sigAndDdhSpec P)
          ((a1s2KindProgH S b).eval (fun _ => A.1.run) pk))
        (fun q => isDdhChalQuery q = true) (authGdhQueryBudget S b) := by
  have hB := (auth1KeyKindDslFamily S).queryBounds.sig_bounded b A
  have hRel := a1s2KindProgH_elim S b P hP (fun _ => A.1.run) pk hpk
  exact ⟨isQueryBoundP_of_authCoinDropRel _ (fun _ => by simp [isSigChalQuery]) hRel
      (isQueryBoundP_simulateQ_primElimL P _ (fun _ => by simp [isSigChalQuery]) _ _ (hB.1 pk)),
    isQueryBoundP_of_authCoinDropRel _ (fun _ => by simp [isDdhChalQuery]) hRel
      (isQueryBoundP_simulateQ_primElimL P _ (fun _ => by simp [isDdhChalQuery]) _ _ (hB.2.1 pk))⟩

/-- Challenger `ddh` and `sig` query caps of `a1g2KindProgH` modulo `primElimL`, proved
via `a1g2KindProgH_elim` and `Auth1KeyKindBundle`. -/
theorem a1g2KindProgH_ddh_sig_caps (P : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (hP : CryptoWellFormedPrimitivesδ P)
    (U V : Bytes) (hUV : (∃ u, U = P.x25519Base u) ∧ (∃ v, V = P.x25519Base v)) :
    IsQueryBoundP (simulateQ (primElimL sigAndDdhSpec P)
        ((a1g2KindProgH S b).eval (fun _ => A.1.run) (U, V)))
        (fun q => isDdhChalQuery q = true) (authGdhQueryBudget S b) ∧
      IsQueryBoundP (simulateQ (primElimL sigAndDdhSpec P)
          ((a1g2KindProgH S b).eval (fun _ => A.1.run) (U, V)))
        (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) := by
  have hB := (auth1KeyKindDslFamily S).queryBounds.gdh_bounded b A
  have hRel := a1g2KindProgH_elim S b P hP (fun _ => A.1.run) (U, V) hUV
  exact ⟨isQueryBoundP_of_authCoinDropRel _ (fun _ => by simp [isDdhChalQuery]) hRel
      (isQueryBoundP_simulateQ_primElimL P _ (fun _ => by simp [isDdhChalQuery]) _ _ (hB.1 U V)),
    isQueryBoundP_of_authCoinDropRel _ (fun _ => by simp [isSigChalQuery]) hRel
      (isQueryBoundP_simulateQ_primElimL P _ (fun _ => by simp [isSigChalQuery]) _ _ (hB.2.1 U V))⟩

/-- Structural `isPrimQuery` cap at `gdhPrimQueryBudget S b` on `a1s2KindProgH` and
`a1g2KindProgH` (closed unconditionally via A1's `Auth1KeyKindSigGdhBoundsH`). -/
structure AuthSigGdhHPrimCap (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : Prop where
  sig_prim : ∀ pk : Bytes,
    IsQueryBoundP ((a1s2KindProgH S b).eval (fun _ => A.1.run) pk)
      (fun q => isPrimQuery q = true) (gdhPrimQueryBudget S b)
  gdh_prim : ∀ U V : Bytes,
    IsQueryBoundP ((a1g2KindProgH S b).eval (fun _ => A.1.run) (U, V))
      (fun q => isPrimQuery q = true) (gdhPrimQueryBudget S b)

theorem authSigGdhHPrimCap_proved (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    AuthSigGdhHPrimCap S b A :=
  ⟨fun pk => a1s2KindProgH_primBounded_gdhPrimQueryBudget S b A pk,
    fun U V => a1g2KindProgH_primBounded_gdhPrimQueryBudget S b A U V⟩

/-- **Named satisfiable hypothesis (`AuthCkCpaHElim`):** program-level `primElim` equivalence for
the remaining two hoisted `Auth` arms (`prfCk1KeyKindProgH` and `aeadCpa1KeyKindProgH`; `mk` and
`int` are closed unconditionally by `AuthPrfMkKHRefine` and `AuthPrfHmKHRefine`).
Satisfiability: every hoisted online arm maintains `ShElimInv P sh hst.idealSessions` and agrees
with the unhoisted arm after `primElim0 P` (proved at the arm level in `AuthPrfKArmsRefine` and
`AuthPrfCkKHRefine`), while `shadowInitC`, `shadowArmC`, and `shadowFstC` (`AuthShadowWrapH`) pass
the shadow state through without touching `.fst`. -/
structure AuthCkCpaHElim (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : Prop where
  ck_elim : ∀ a c : Bytes,
    simulateQ (primElim0 P) ((prfCk1KeyKindProgH S b).eval (fun _ => A.1.run) (a, c)) =
      simulateQ (primElim0 P) ((prfCk1KeyKindProg S b).eval (fun _ => A.1.run) (a, c))
  cpa_elim :
    RunEqD2 (fun impl => impl = primBaseImpl P)
      (fun σ impl s => HEq σ Unit ∧ HEq impl (liftImpl (primBaseImpl P)) ∧ HEq s ())
      (fun _ => True)
      ((aeadCpa1KeyKindProgH S b).eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => (aeadCpa1KeyKindProgH S b).eval2 m y b.q_total false)
      ((aeadCpa1KeyKindProg S b).eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => (aeadCpa1KeyKindProg S b).eval2 m y b.q_total false)

/-- Legacy 4-field wrapper `AuthPrfCpaHElim` (`mk_elim` and `int_elim` discharged unconditionally
from `AuthCkCpaHElim` via `prfMsgKeys1KeyKindProgH_elim` and `prfHmac1KeyKindProgH_elim`). -/
structure AuthPrfCpaHElim (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : Prop where
  ck_elim : ∀ a c : Bytes,
    simulateQ (primElim0 P) ((prfCk1KeyKindProgH S b).eval (fun _ => A.1.run) (a, c)) =
      simulateQ (primElim0 P) ((prfCk1KeyKindProg S b).eval (fun _ => A.1.run) (a, c))
  mk_elim :
    simulateQ (primElimL prfMsgKeysSpec P) ((prfMsgKeys1KeyKindProgH S b).eval (fun _ => A.1.run) ()) =
      simulateQ (primElimL prfMsgKeysSpec P) ((prfMsgKeys1KeyKindProg S b).eval (fun _ => A.1.run) ())
  cpa_elim :
    RunEqD2 (fun impl => impl = primBaseImpl P)
      (fun σ impl s => HEq σ Unit ∧ HEq impl (liftImpl (primBaseImpl P)) ∧ HEq s ())
      (fun _ => True)
      ((aeadCpa1KeyKindProgH S b).eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => (aeadCpa1KeyKindProgH S b).eval2 m y b.q_total false)
      ((aeadCpa1KeyKindProg S b).eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => (aeadCpa1KeyKindProg S b).eval2 m y b.q_total false)
  int_elim :
    simulateQ (primElimL prfHmacSpec P) ((prfHmac1KeyKindProgH S b).eval (fun _ => A.1.run) ()) =
      simulateQ (primElimL prfHmacSpec P) ((prfHmac1KeyKindProg S b).eval (fun _ => A.1.run) ())

theorem AuthCkCpaHElim.toAuthPrfCpaHElim {S : Setup} {P : Primitives} {b : QueryBudget}
    {A : BoundedAdv (AuthAdversary S) b} (h : AuthCkCpaHElim S P b A) :
    AuthPrfCpaHElim S P b A :=
  ⟨h.ck_elim,
    prfMsgKeys1KeyKindProgH_elim S b P (fun _ => A.1.run) (),
    h.cpa_elim,
    prfHmac1KeyKindProgH_elim S b P (fun _ => A.1.run) ()⟩

/-- Helper: `support (simulateQ impl mx)` pushes a universal `support mx` property when `impl`
maps into `OracleComp`. -/
private theorem support_simulateQ_probComp {ι : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec ProbComp) {α : Type} {P : α → Prop} (mx : OracleComp spec α)
    (h : ∀ a ∈ support mx, P a) : ∀ a ∈ support (simulateQ impl mx), P a := by
  induction mx using OracleComp.inductionOn with
  | pure x =>
    intro z hz
    rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact h z (by simp)
  | query_bind q k ih =>
    intro z hz
    rw [simulateQ_query_bind, mem_support_bind_iff] at hz
    obtain ⟨u, _, hzu⟩ := hz
    exact ih u (fun w hw => h w (by rw [mem_support_bind_iff]; exact ⟨u, by simp; trivial, hw⟩)) z hzu

private theorem bytes_encode_len_ge (bs : Bytes) : 9 * bs.length ≤ (BitCodec.encode bs).length := by
  induction bs with
  | nil => simp [BitCodec.encode, MainSecurity.instBitCodecList.encodeList]
  | cons _ l ih =>
    simp only [BitCodec.encode, MainSecurity.instBitCodecList.encodeList,
      List.length_cons, List.length_append, List.length_ofFn] at ih ⊢
    omega

private theorem sendOPK_msgs_len_le {S : Setup} {n : ℕ} (u : Fin S.N_id) (i : Fin S.N_send_opk)
    (bu : _root_.SignalPqxdh.PreKeyBundleInput) (m0 m1 : Bytes)
    (h : (BitCodec.encode (_root_.SignalPqxdh.AuthQuery.sendOPK u i bu m0 m1)).length ≤ n) :
    9 * m0.length ≤ n ∧ 9 * m1.length ≤ n := by
  have hm0 := bytes_encode_len_ge m0
  have hm1 := bytes_encode_len_ge m1
  change (_root_.SignalPqxdh.NativeCodecs.enc (4 : Nat) ++
    _root_.SignalPqxdh.NativeCodecs.enc u ++
    _root_.SignalPqxdh.NativeCodecs.enc i ++
    _root_.SignalPqxdh.NativeCodecs.enc bu ++
    BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ n at h
  simp only [List.length_append] at h
  omega

private theorem sendNoOPK_msgs_len_le {S : Setup} {n : ℕ} (u : Fin S.N_id)
    (i : Fin S.N_send_no_opk) (bu : _root_.SignalPqxdh.PreKeyBundleInput) (m0 m1 : Bytes)
    (h : (BitCodec.encode (_root_.SignalPqxdh.AuthQuery.sendNoOPK u i bu m0 m1)).length ≤ n) :
    9 * m0.length ≤ n ∧ 9 * m1.length ≤ n := by
  have hm0 := bytes_encode_len_ge m0
  have hm1 := bytes_encode_len_ge m1
  change (_root_.SignalPqxdh.NativeCodecs.enc (5 : Nat) ++
    _root_.SignalPqxdh.NativeCodecs.enc u ++
    _root_.SignalPqxdh.NativeCodecs.enc i ++
    _root_.SignalPqxdh.NativeCodecs.enc bu ++
    BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ n at h
  simp only [List.length_append] at h
  omega

section CpaChoosePlaintextBound

open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext authHybridStateFixedTy sendQTy v)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (aeadCpaRedProg1Key cpaChOutTy cpaPre1KeyC
  cpaSendSlotB cpaSlotSendResTy)
open Computational.Proofs.ReductionDsl.StepSimTwoStage (twoStage_simulateQ_eval_bind_eq_of_forgetSim)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedMid embedVal liftAuth2Stage_eval1 tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
  (aeadCpaOldAtomicProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimCpa
  (aeadCpa1KeyKindProg_twoStageForgetSim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimCpaBase
  (env_get_succ env_get_zero ext_refl_wk ext_step_wk support_prf_bindV_any support_prf_caseOptV
   support_prf_caseSumV support_prf_ite support_prf_letV support_prf_ret)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindCpaEq
  (boundedAdv_isQueryBoundP_auth)

private def CpaSendMsgsEq (m0 m1 : Bytes) : cpaSlotSendResTy.denote → Prop
  | .inl _ => True
  | .inr p => p.1.2.1 = m0 ∧ p.1.2.2 = m1

private theorem cpaSendSlotB_msgs_eq (S : Setup) (Q : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (_root_.ReductionDsl.Ty pqSig)}
    (idx : _root_.ReductionDsl.Var Γ₁ .nat) (ns : _root_.ReductionDsl.Var Γ₂ .nat)
    (fhst : _root_.ReductionDsl.Var Γ₃ authHybridStateFixedTy)
    (x : _root_.ReductionDsl.Var Γ₄ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [h₄ : Ext Γ₄ Δ]
    (env : _root_.ReductionDsl.Env Δ) :
    ∀ out ∈ support ((cpaSendSlotB S Q opk true idx ns fhst x).eval env),
      CpaSendMsgsEq (env.get (h₄.wk x)).2.2.2.1 (env.get (h₄.wk x)).2.2.2.2 out := by
  unfold cpaSendSlotB
  apply support_prf_letV; intro noneDoneVal hNoneDone
  have hAbort : CpaSendMsgsEq (env.get (h₄.wk x)).2.2.2.1 (env.get (h₄.wk x)).2.2.2.2 noneDoneVal := by
    simp [hNoneDone, v, _root_.ReductionDsl.Expr.eval, CpaSendMsgsEq]
  apply support_prf_ite
  · intro _; apply support_prf_ret
    simpa only [v, _root_.ReductionDsl.Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ,
      env_get_zero] using hAbort
  intro _
  iterate 3 (apply support_prf_letV; intro _ _)
  apply support_prf_letV; intro m0Val hm0
  have hm0' : m0Val = (env.get (h₄.wk x)).2.2.2.1 := by
    simpa only [v, _root_.ReductionDsl.Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ,
      env_get_zero] using hm0
  apply support_prf_letV; intro m1Val hm1
  have hm1' : m1Val = (env.get (h₄.wk x)).2.2.2.2 := by
    simpa only [v, _root_.ReductionDsl.Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ,
      env_get_zero] using hm1
  apply support_prf_letV; intro _ _
  apply support_prf_ite
  · intro _; apply support_prf_ret
    simpa only [v, _root_.ReductionDsl.Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ,
      env_get_zero] using hAbort
  intro _
  apply support_prf_ite
  · intro _; apply support_prf_ret
    simpa only [v, _root_.ReductionDsl.Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ,
      env_get_zero] using hAbort
  intro _
  apply support_prf_caseOptV
  · apply support_prf_ret
    simpa only [v, _root_.ReductionDsl.Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ,
      env_get_zero] using hAbort
  intro _
  apply support_prf_letV; intro _ _
  apply support_prf_bindV_any; intro _
  apply support_prf_letV; intro _ _
  apply support_prf_ite
  · intro _; apply support_prf_ret
    simpa only [v, _root_.ReductionDsl.Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ,
      env_get_zero] using hAbort
  intro _
  apply support_prf_bindV_any; intro _
  apply support_prf_ite
  · intro _; apply support_prf_ret
    simpa only [v, _root_.ReductionDsl.Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ,
      env_get_zero] using hAbort
  intro _
  iterate 4 (apply support_prf_bindV_any; intro _)
  apply support_prf_letV; intro _ _
  iterate 2 (apply support_prf_bindV_any; intro _)
  apply support_prf_ite
  · intro _; apply support_prf_ret
    simpa only [v, _root_.ReductionDsl.Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ,
      env_get_zero] using hAbort
  intro _
  apply support_prf_bindV_any; intro _
  apply support_prf_caseOptV
  · apply support_prf_ret
    simpa only [v, _root_.ReductionDsl.Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ,
      env_get_zero] using hAbort
  intro _
  iterate 2 (apply support_prf_letV; intro _ _)
  iterate 3 (apply support_prf_bindV_any; intro _)
  apply support_prf_letV; intro _ _
  iterate 4 (apply support_prf_bindV_any; intro _)
  iterate 2 (apply support_prf_letV; intro _ _)
  iterate 2 (apply support_prf_bindV_any; intro _)
  apply support_prf_bindV_any; intro _
  iterate 2 (apply support_prf_letV; intro _ _)
  apply support_prf_bindV_any; intro _
  iterate 3 (apply support_prf_letV; intro _ _)
  apply support_prf_bindV_any; intro _
  iterate 2 (apply support_prf_letV; intro _ _)
  apply support_prf_bindV_any; intro _
  apply support_prf_caseOptV
  · apply support_prf_ret
    simpa only [v, _root_.ReductionDsl.Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ,
      env_get_zero] using hAbort
  intro _
  iterate 4 (apply support_prf_letV; intro _ _)
  apply support_prf_ite
  · intro _
    apply support_prf_letV; intro _ _
    simp only [↓reduceIte]
    apply support_prf_ite
    · intro _
      apply support_prf_ret
      simp only [v, _root_.ReductionDsl.Expr.eval, ext_step_wk, ext_refl_wk, env_get_succ,
        env_get_zero, CpaSendMsgsEq]
      exact ⟨hm0', hm1'⟩
    · intro _
      iterate 3 (apply support_prf_bindV_any; intro _)
      apply support_prf_ret
      trivial
  · intro _
    iterate 3 (apply support_prf_bindV_any; intro _)
    apply support_prf_ret
    trivial

private theorem support_caseSumV_eq {Γ : List (_root_.ReductionDsl.Ty pqSig)}
    {τ₁ τ₂ τ₃ : _root_.ReductionDsl.Ty pqSig}
    {s : _root_.ReductionDsl.Expr pqxdhOps Γ (.sum τ₁ τ₂)}
    {kl : _root_.ReductionDsl.Var (τ₁ :: Γ) τ₁ →
      _root_.ReductionDsl.Comp pqxdhOps pqPrimIface (τ₁ :: Γ) τ₃}
    {kr : _root_.ReductionDsl.Var (τ₂ :: Γ) τ₂ →
      _root_.ReductionDsl.Comp pqxdhOps pqPrimIface (τ₂ :: Γ) τ₃}
    {ρ : _root_.ReductionDsl.Env Γ} {P : τ₃.denote → Prop}
    (hkl : ∀ x, s.eval ρ = .inl x → ∀ z ∈ support ((kl .zero).eval (.cons x ρ)), P z)
    (hkr : ∀ y, s.eval ρ = .inr y → ∀ z ∈ support ((kr .zero).eval (.cons y ρ)), P z) :
    ∀ z ∈ support ((_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV s kl kr).eval ρ),
      P z := by
  intro z hz
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV,
    _root_.ReductionDsl.Comp.eval] at hz
  cases hs : s.eval ρ with
  | inl x => rw [hs] at hz; exact hkl x hs z hz
  | inr y => rw [hs] at hz; exact hkr y hs z hz

private theorem cpaPre1KeyC_paused_len_le {S : Setup} {K n : ℕ}
    (s : (aeadCpaRedProg1Key S K).σ.denote) (t : _root_.SignalPqxdh.AuthQuery S)
    (ht : (BitCodec.encode t).length ≤ n)
    (c : cpaChOutTy.denote) (p : (aeadCpaRedProg1Key S K).π.denote)
    (s' : (aeadCpaRedProg1Key S K).σ.denote)
    (hmem : Sum.inr (c, p, s') ∈ support
      ((cpaPre1KeyC S K).eval (.cons s (.cons ((_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t) .nil)))) :
    9 * c.2.1.length ≤ n ∧ 9 * c.2.2.length ≤ n := by
  let P : _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaPreTy.denote → Prop :=
    fun z => match z with
      | .inl _ => True
      | .inr cp => 9 * cp.1.2.1.length ≤ n ∧ 9 * cp.1.2.2.length ≤ n
  have hInlP : ∀ {Δ : List (_root_.ReductionDsl.Ty pqSig)}
      (m : _root_.ReductionDsl.Comp pqxdhOps pqPrimIface Δ
        (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy
          _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaStTy))
      (ρ : _root_.ReductionDsl.Env Δ),
      ∀ z ∈ support (((_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV m fun r =>
          .ret (.inl (v r))) :
          _root_.ReductionDsl.Comp pqxdhOps pqPrimIface Δ
            _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaPreTy).eval ρ),
        P z := by
    intro Δ m ρ
    apply support_prf_bindV_any; intro _
    apply support_prf_ret; trivial
  have hSend : ∀ (opk : Bool) {Γ₁ Γ₂ Γ₃ Δ : List (_root_.ReductionDsl.Ty pqSig)}
      (idx : _root_.ReductionDsl.Var Γ₁ .nat) (ns : _root_.ReductionDsl.Var Γ₂ .nat)
      (fhst : _root_.ReductionDsl.Var Γ₃ authHybridStateFixedTy)
      (x : _root_.ReductionDsl.Var Δ sendQTy)
      [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : _root_.ReductionDsl.Env Δ),
      ∀ z ∈ support (((_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
          (cpaSendSlotB S K opk true idx ns fhst x) fun r =>
          _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV (v r)
            (fun d => .ret (.inl (.pair (.fst (v d)) (.pair (v idx) (.snd (v d))))))
            (fun p => .ret (.inr (.pair (.fst (v p)) (.pair (.fst (.snd (v p)))
              (.pair (v idx) (.snd (.snd (v p))))))))) :
          _root_.ReductionDsl.Comp pqxdhOps pqPrimIface Δ
            _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaPreTy).eval ρ),
        match z with
        | .inl _ => True
        | .inr cp => cp.1.2.1 = (ρ.get x).2.2.2.1 ∧ cp.1.2.2 = (ρ.get x).2.2.2.2 := by
    intro opk Γ₁ Γ₂ Γ₃ Δ idx ns fhst x _ _ _ ρ z hz
    rw [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV, _root_.ReductionDsl.Comp.eval,
      mem_support_bind_iff] at hz
    obtain ⟨r, hr, hzr⟩ := hz
    have hmsg := cpaSendSlotB_msgs_eq S K opk idx ns fhst x ρ r hr
    rcases r with d | p0
    · dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV,
        _root_.ReductionDsl.Comp.eval, v, _root_.ReductionDsl.Expr.eval,
        ext_refl_wk, env_get_zero] at hzr
      rw [mem_support_pure_iff] at hzr; subst hzr; trivial
    · dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV,
        _root_.ReductionDsl.Comp.eval, v, _root_.ReductionDsl.Expr.eval,
        ext_refl_wk, env_get_zero] at hzr
      rw [mem_support_pure_iff] at hzr; subst hzr
      simpa [CpaSendMsgsEq, ext_refl_wk] using hmsg
  dsimp only [cpaPre1KeyC, _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaStep1KeyC] at hmem
  iterate 3 rw [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimCpaBase.prf_letV_eval] at hmem
  dsimp only [_root_.ReductionDsl.Expr.eval, _root_.ReductionDsl.Env.get,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaNonSendSlot1KeyC] at hmem
  suffices hAll : ∀ z ∈ support _, P z from hAll (.inr (c, p, s')) hmem
  apply support_caseSumV_eq; · intro _ _; exact hInlP _ _
  intro q1 hq1; apply support_caseSumV_eq; · intro _ _; exact hInlP _ _
  intro q2 hq2; apply support_caseSumV_eq; · intro _ _; exact hInlP _ _
  intro q3 hq3; apply support_caseSumV_eq; · intro _ _; exact hInlP _ _
  intro q4 hq4; apply support_caseSumV_eq
  · intro x hx z hz
    have hq1' : (_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t = .inr q1 := hq1
    have hqt : (_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t =
        .inr (.inr (.inr (.inr (.inl x)))) := by
      dsimp only [v, _root_.ReductionDsl.Expr.eval, ext_refl_wk, env_get_succ,
        env_get_zero] at hq2 hq3 hq4 hx
      rw [hq1', hq2, hq3, hq4, hx]
    cases t with
    | sendOPK u i bu m0 m1 =>
      dsimp only [_root_.SignalPqxdh.LegacyCosted.authCodec,
        _root_.SignalPqxdh.LegacyCosted.authQenc] at hqt
      simp only [Sum.inr.injEq, Sum.inl.injEq] at hqt
      have hm := hSend true _ _ _ .zero _ z hz
      obtain ⟨hm0, hm1⟩ := sendOPK_msgs_len_le u i bu m0 m1 ht
      cases z with
      | inl _ => trivial
      | inr cp =>
        dsimp only [env_get_zero] at hm
        rw [← hqt] at hm
        exact ⟨hm.1 ▸ hm0, hm.2 ▸ hm1⟩
    | _ =>
      dsimp only [_root_.SignalPqxdh.LegacyCosted.authCodec,
        _root_.SignalPqxdh.LegacyCosted.authQenc] at hqt
      simp only [Sum.inr.injEq, reduceCtorEq] at hqt
  intro q5 hq5; apply support_caseSumV_eq
  · intro x hx z hz
    have hq1' : (_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t = .inr q1 := hq1
    have hqt : (_root_.SignalPqxdh.LegacyCosted.authCodec S).qenc t =
        .inr (.inr (.inr (.inr (.inr (.inl x))))) := by
      dsimp only [v, _root_.ReductionDsl.Expr.eval, ext_refl_wk, env_get_succ,
        env_get_zero] at hq2 hq3 hq4 hq5 hx
      rw [hq1', hq2, hq3, hq4, hq5, hx]
    cases t with
    | sendNoOPK u i bu m0 m1 =>
      dsimp only [_root_.SignalPqxdh.LegacyCosted.authCodec,
        _root_.SignalPqxdh.LegacyCosted.authQenc] at hqt
      simp only [Sum.inr.injEq, Sum.inl.injEq] at hqt
      have hm := hSend false _ _ _ .zero _ z hz
      obtain ⟨hm0, hm1⟩ := sendNoOPK_msgs_len_le u i bu m0 m1 ht
      cases z with
      | inl _ => trivial
      | inr cp =>
        dsimp only [env_get_zero] at hm
        rw [← hqt] at hm
        exact ⟨hm.1 ▸ hm0, hm.2 ▸ hm1⟩
    | _ =>
      dsimp only [_root_.SignalPqxdh.LegacyCosted.authCodec,
        _root_.SignalPqxdh.LegacyCosted.authQenc] at hqt
      simp only [Sum.inr.injEq, reduceCtorEq] at hqt
  intro _ _
  apply support_prf_caseSumV; · intro _; exact hInlP _ _
  intro _; apply support_prf_caseSumV; · intro _; exact hInlP _ _
  intro _; apply support_prf_caseSumV; · intro _; exact hInlP _ _
  intro _; apply support_prf_caseSumV; · intro _; exact hInlP _ _
  intro _; apply support_prf_caseSumV; · intro _; exact hInlP _ _
  intro _; exact hInlP _ _

private theorem aeadCpaRedProg1Key_run1_len_le {S : Setup} {K n : ℕ}
    (oa : OracleComp (unifSpec + _root_.SignalPqxdh.authSpec S) Bool)
    (hFit : AllGameQueriesFit n oa) :
    ∀ (fuel : ℕ) (s : (aeadCpaRedProg1Key S K).σ.denote)
      (m : Mid (_root_.SignalPqxdh.authSpec S) Bool (aeadCpaRedProg1Key S K).π.denote
        (aeadCpaRedProg1Key S K).σ.denote cpaChOutTy.denote),
      m ∈ support ((aeadCpaRedProg1Key S K).run1 false oa fuel s) →
      match m with
      | .done _ _ => True
      | .paused _ c _ _ _ => 9 * c.2.1.length ≤ n ∧ 9 * c.2.2.length ≤ n := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro fuel s m hm
    simp only [TwoStageCostedReduction.run1, OracleComp.construct_pure, mem_support_pure_iff] at hm
    subst hm; trivial
  | query_bind q k ih =>
    intro fuel s m hm
    rcases q with u | t
    · simp only [AllGameQueriesFit, OracleComp.construct_query_bind] at hFit
      simp only [TwoStageCostedReduction.run1, OracleComp.construct_query_bind,
        mem_support_bind_iff] at hm
      obtain ⟨v, _, hmv⟩ := hm
      exact ih v (hFit v) fuel s m hmv
    · simp only [AllGameQueriesFit, OracleComp.construct_query_bind] at hFit
      cases fuel with
      | zero =>
        simp only [TwoStageCostedReduction.run1, OracleComp.construct_query_bind,
          mem_support_pure_iff] at hm
        subst hm; trivial
      | succ f =>
        simp only [TwoStageCostedReduction.run1, OracleComp.construct_query_bind,
          mem_support_bind_iff] at hm
        obtain ⟨res, hres, hmres⟩ := hm
        rcases res with ⟨v, s'⟩ | ⟨c, p, s'⟩
        · exact ih _ (hFit.2 _) f s' m hmres
        · rw [mem_support_pure_iff] at hmres
          subst hmres
          exact cpaPre1KeyC_paused_len_le s t hFit.1 c p s' hres

/-- Every Stage-1 challenge `(ad, m₀, m₁)` in the support of `(auth1KeyKindDslFamily S).R.eval.cpa`'s
`.choose` has `9 * m₀.length + 256 ≤ authNIO n` and `9 * m₁.length + 256 ≤ authNIO n` whenever
`AllGameQueriesFit n A.1.run`. -/
theorem aeadCpa1KeyKindProg_choose_len_le {S : Setup} {b : QueryBudget} {n : ℕ}
    {P : Primitives} {A : BoundedAdv (AuthAdversary S) b} (hFit : AllGameQueriesFit n A.1.run) :
    ∀ r ∈ support (simulateQ (primBaseImpl P) (((auth1KeyKindDslFamily S).R.eval.cpa b A).choose)),
      9 * r.2.1.length + 256 ≤ authNIO n ∧ 9 * r.2.2.1.length + 256 ≤ authNIO n := by
  have hNIO : max n 9 + 256 ≤ authNIO n := by unfold authNIO; omega
  have hForget := twoStage_simulateQ_eval_bind_eq_of_forgetSim (primBaseImpl P)
    (aeadCpa1KeyKindProg_twoStageForgetSim S b ()) (fun _ => A.1.run)
    (boundedAdv_isQueryBoundP_auth S b A) b.q_total b.q_total false (fun chOut _ => pure chOut)
  have hLift := liftAuth2Stage_eval1 tlAuthPrim S (fun _ => rfl) (aeadCpaRedProg1Key S b.q_total)
    (fun _ => A.1.run) () b.q_total false
  have hChoose :
      (do
        let r ← simulateQ (primBaseImpl P) (((auth1KeyKindDslFamily S).R.eval.cpa b A).choose)
        pure (r.1, r.2.1, r.2.2.1)) =
      (do
        let z ← simulateQ (primBaseImpl P)
          (Prod.map (embedVal cpaChOutTy) embedMid <$>
            (aeadCpaRedProg1Key S b.q_total).eval1 (fun _ => A.1.run) () b.q_total false)
        pure z.1) := by
    have hLHS :
        (do
          let r ← simulateQ (primBaseImpl P) (((auth1KeyKindDslFamily S).R.eval.cpa b A).choose)
          pure (r.1, r.2.1, r.2.2.1)) =
        (do
          let cm ← simulateQ (primBaseImpl P)
            ((aeadCpa1KeyKindProg S b).eval1 (fun _ => A.1.run) () b.q_total false)
          pure cm.1) := by
      dsimp only [auth1KeyKindDslFamily,
        Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle.auth1KeyKindDslFamily,
        Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindProgs.pqxdhAuth1KeyKindCostedSims,
        _root_.SignalPqxdh.Security.Auth1KeyCostedReductionFamily.eval]
      simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
    have hRHS :
        (do
          let cm ← simulateQ (primBaseImpl P)
            ((aeadCpaOldAtomicProg S b).eval1 (fun _ => A.1.run) () b.q_total false)
          pure cm.1) =
        (do
          let z ← simulateQ (primBaseImpl P)
            (Prod.map (embedVal cpaChOutTy) embedMid <$>
              (aeadCpaRedProg1Key S b.q_total).eval1 (fun _ => A.1.run) () b.q_total false)
          pure z.1) :=
      congrArg (fun m => do let cm ← simulateQ (primBaseImpl P) m; pure cm.1) hLift
    exact hLHS.trans (hForget.trans hRHS)
  intro r hr
  have hr1 : (r.1, r.2.1, r.2.2.1) ∈ support
      (do
        let r' ← simulateQ (primBaseImpl P) (((auth1KeyKindDslFamily S).R.eval.cpa b A).choose)
        pure (r'.1, r'.2.1, r'.2.2.1)) := by
    rw [mem_support_bind_iff]
    exact ⟨r, hr, by simp⟩
  rw [hChoose, mem_support_bind_iff] at hr1
  obtain ⟨z, hz, hrz⟩ := hr1
  rw [mem_support_pure_iff] at hrz
  have hz' := support_simulateQ_probComp (primBaseImpl P) _ (fun _ h => h) z hz
  rw [map_eq_bind_pure_comp, mem_support_bind_iff] at hz'
  obtain ⟨⟨c, m⟩, hcm, hzc⟩ := hz'
  dsimp only [Function.comp_apply] at hzc
  rw [mem_support_pure_iff] at hzc
  subst hzc
  have hc1 : r.2.1 = c.2.1 := congrArg (fun x => x.2.1) hrz
  have hc2 : r.2.2.1 = c.2.2 := congrArg (fun x => x.2.2) hrz
  dsimp only [TwoStageCostedReduction.eval1] at hcm
  rw [mem_support_bind_iff] at hcm
  obtain ⟨⟨_, s₀⟩, _, hcm⟩ := hcm
  rw [mem_support_bind_iff] at hcm
  obtain ⟨m', hm', hcm⟩ := hcm
  have hRun := aeadCpaRedProg1Key_run1_len_le A.1.run hFit b.q_total s₀ m' hm'
  rcases m' with ⟨b', s'⟩ | ⟨t, c', p', s', k⟩
  · change (c, m) ∈ support
        ((aeadCpaRedProg1Key S b.q_total).chDone.eval (.cons s' (.cons b' .nil)) >>=
          fun ch => pure (ch, _root_.ReductionDsl.Mid.done b' s')) at hcm
    rw [mem_support_bind_iff] at hcm
    obtain ⟨ch, hch, hcm'⟩ := hcm
    rw [mem_support_pure_iff] at hcm'
    injection hcm' with hcEq _
    have hDefEval :
        (aeadCpaRedProg1Key S b.q_total).chDone.eval (.cons s' (.cons b' .nil)) =
          pure (([], ([0], [0])) : cpaChOutTy.denote) := rfl
    rw [hDefEval, mem_support_pure_iff] at hch
    rw [hc1, hc2, hcEq, hch]
    dsimp only [List.length_cons, List.length_nil]
    omega
  · rw [mem_support_pure_iff] at hcm
    injection hcm with hcEq _
    rw [hc1, hc2, hcEq]
    omega

end CpaChoosePlaintextBound

/-- **Kernel simulation equalities for the seven hoisted `Auth` transducers (`a1s2H`, `shcrAH`,
`a1g2H`, `ckH`, `mkH`, `cpaH`, `hmH`)** under `RAMMacros.none` and `pqBaseSampFn`
(parameterized over pull-back `WireSec` sections, defaulting to `WireIso` and also accepting L3's
`CanonComp` width-capped sections directly). -/
structure AuthKernelSim (S : Setup) (b : QueryBudget) (w n nAns B_spqr B_pt B_ct : ℕ) (hw : 0 < w)
    (R : AuthReds) (A : BoundedAdv (AuthAdversary S) b)
    (B_sig : WireSec (primSpec + sigAndDdhSpec)
      (PrimBaseSpec + _root_.SignalPqxdh.Costed.sigAndDdhOracle.spec) pqAuthSigAndDdhIface :=
      pqAuthSigDdhWireSec)
    (B_prim : WireSec primSpec PrimBaseSpec pqAuthPrimIface := pqAuthPrimWireSec)
    (B_mk : WireSec (primSpec + prfMsgKeysSpec)
      (PrimBaseSpec + _root_.SignalPqxdh.Costed.msgKeyPrfOracle.spec) pqPrfMkIface :=
      pqPrfMkWireSec)
    (B_hm : WireSec (primSpec + prfHmacSpec)
      (PrimBaseSpec + _root_.SignalPqxdh.Costed.hmacPrfOracle.spec) pqPrfHmacIface :=
      pqPrfHmacWireSec) : Prop where
  sig_kernel :
    ∀ pk : Bytes, SigInHonest pk →
      KernelSim1 B_sig (pqBaseSampFn w hw) (authSigDdhAnsPred w nAns B_spqr B_pt B_ct)
        (a1s2KindProgH S b) (sigWire (authGame S)) R.sig w b.q_total A.1.run pk
  shcr_kernel :
    ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) → ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      KernelSim2 B_prim (pqBaseSampFn w hw) (authPrimAnsPred w nAns B_spqr B_pt B_ct)
        (shcrAuth1KeyKindProgH S b) (shcrYOK P)
        (shcrWire (authGame S)) R.shcr w b.q_total A.1.run (pk, sk)
  gdh_kernel :
    ∀ U V : Bytes, GdhInHonest (U, V) →
      KernelSim1 B_sig (pqBaseSampFn w hw) (authSigDdhAnsPred w nAns B_spqr B_pt B_ct)
        (a1g2KindProgH S b) (gdhWire (authGame S)) R.gdh w b.q_total A.1.run (U, V)
  ck_kernel :
    ∀ a c : Bytes, CkInHonest (a, c) →
      KernelSim1 B_prim (pqBaseSampFn w hw) (authPrimAnsPred w nAns B_spqr B_pt B_ct)
        (prfCk1KeyKindProgH S b) (ckWire (authGame S)) R.ck w b.q_total A.1.run (a, c)
  mk_kernel :
    KernelSim1 B_mk (pqBaseSampFn w hw) (authMkAnsPred w nAns B_spqr B_pt B_ct)
      (prfMsgKeys1KeyKindProgH S b) (mkWire (authGame S)) R.msgk w b.q_total A.1.run ()
  cpa_kernel :
    KernelSim2 B_prim (pqBaseSampFn w hw) (authPrimAnsPred w nAns B_spqr B_pt B_ct)
      (aeadCpa1KeyKindProgH S b) (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaWire (authGame S)) R.cpa w b.q_total A.1.run ()
  int_kernel :
    KernelSim1 B_hm (pqBaseSampFn w hw) (authHmAnsPred w nAns B_spqr B_pt B_ct)
      (prfHmac1KeyKindProgH S b) (intWire (authGame S)) R.int w b.q_total A.1.run ()

end AuthLink

end Computational.Proofs.WordRAM.Form1.Pqxdh.Link

