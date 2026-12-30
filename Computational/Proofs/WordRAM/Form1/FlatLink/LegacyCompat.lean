/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.AbstractInSec
-- proof-setup: allow-public-import ramMPrimCountAt, RAMPhaseMPrimCountAt, KindLoopWithin, KindChainWithin, KindObsLoop, KindObsChain appear in public re-exports
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
-- proof-setup: allow-public-import CompiledHaltedPrefixFlatForNative appears in public compiledHaltedPrefixFlatForNative_tight28_closed signature
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose
-- proof-setup: allow-public-import AdvGameBounded, RAMHandleChainHaltsByKind, RAMPhaseHaltsAt, keyIndNIO, pqChalAnsBudget appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
-- proof-setup: allow-public-import CoinTopEnv appears in public hybCoinTopEnv signature
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers
-- proof-setup: allow-public-import AmbEnv appears in public hybAmbEnv_adv signature
public import Computational.Proofs.WordRAM.Link.BankedChainStep
-- proof-setup: allow-public-import CapMode, clsPredTwoSum, ShortAnsNonemptyAt appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc
-- proof-setup: allow-public-import sessPrimAllCapBudget appears in public hybS0CapBudget signature
public import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.CompLinearReloc
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXOnline
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXShortKeys
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Mathlib.Tactic.Ring

/-!
# Shared Pre-FlatLink Compatibility Definitions & Closers (`LegacyCompat`)

Untrusted, proofs only (`0` imports from `PrefixSessExec`, `KeyIndMPrimLink`, `ModelAdvKLink`,
`ShcrMPrimExec`, `PrefixChainEnvGuard*`, `ModelTightAdviceClosed`, or `HeadlineClose`;
`0` `sorry`, `std3` axioms only).

Re-homes the small shared definitions and lemmas still needed by `FlatLink/` so that the
~100k-line legacy pre-FlatLink nested linkers can be deleted cleanly in Wave 3C Shard S3:

1. **§1. `Kind*` & `ramMPrimCountAt` Re-exports** (definitionally equal to
   `HaltedCompNativeChain.*`, replacing `ModelAdvKLink.{ramMPrimCountAt, RAMPhaseMPrimCountAt,
   KindLoopWithin, KindChainWithin, KindObsLoop, KindObsChain}`):
   eliminates any need for `HeadlineClose.kindChainWithin_to_modelAdvKLink`.
2. **§2. Executed Kernel Query Bounds** (`isQueryBoundP_evalKernel_exec_le`,
   `isQueryBoundP_evalKernel_exec_le_split`): self-contained proofs replacing `KeyIndMPrimLink`.
3. **§3. Hybrid Ambient Spec & `hybImpl`** (`HybDom`, `HybBase`, `HybS0`, `hybBaseBudget`,
   `hybS0CapBudget`, `hybImpl`, `hybAmbEnv_adv`, `hybCoinTopEnv`): self-contained definitions
   replacing `PrefixChainEnvGuardCore`.
4. **§4. Flat `#67` Prefix Closer** (`compiledHaltedPrefixFlatForNative_tight28_closed`):
   self-contained wrapper replacing `ModelTightAdviceClosed`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec
  OracleRAMTransducer RAMCfg RAMInstr RAMMacros RAMProgram RAMSnapshot RAMStep RAMWidthOK
  RAMWordWindow ShortAnsAt TransducerWireSpec ansBudgetSum bitsToNat evalRAMPhase packBits
  ramInstrPreCost ramLoad ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt
  runRAMHandleLoop specAnsAt stepFuel supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery Primitives QueryBudget Setup
  keyIndSpec primImpl primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessGA SessionGroupAndKemOK
  mprimAnsBudget sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind
  modelWireMin)
open SessionPrim (sessPrimSpec)
open _root_.ReductionDsl (Comp Env GameCodec Iface TwoStageCostedReduction Ty atomicE2EOps
  atomicPureOps atomicSig prefixCtxT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bool_len)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.CompLinearReloc
  (haltedPrefixGuarded_raw_len_and_descBits)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXOnline
  (guarded_XS1_online_trackA_le guarded_XS2_online_trackA_le prefix_XF_reach2_trackAInv_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXShortKeys
  (PrefixKeyKiAndShortInv PrefixRed2ShortKeysInvG haltedPurePrefixRed2Guarded_phases_pres_shortKeys)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
  (guardPurePrefixRed2 haltedPurePrefixRed2Guarded)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDClose
  (GuardedPrefixReachTightOKFor PrefixPhasesCompFitsWFor PrefixReach1Tight PrefixReach2Tight
   PrefixReachPTight PrefixReachPTightEx prefixReachTight_reach_ok tight_bundle_qcs)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp
  (prefixHeadroom_of_hyps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy
  haltedPurePrefixRed2Sat_sigma_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose
  (CompiledHaltedPrefixFlatForNative PrefixFits6TightFor PrefixReachTightGenFor
   PrefixTrackATightObligations compiledHaltedPrefixFlatForNative_of_trackATight)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
  (prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn liftPureRed2
  prefixLiftIface)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded
  RAMHandleChainHaltsByKind RAMHandleLoopHaltsByKind RAMPhaseHaltsAt isGameKind keyIndNIO
  pqChalAnsBudget)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (CoinTopEnv coinTopEnv_l3
  shortAnsNonemptyAt_sum)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv ambEnv_l3Adv)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt clsPredTwoSum
  isQueryBoundP_map_iff packBits_getElem packBits_length unpackWords_getElem unpackWords_length)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (pqChalAnsBudget_eq_sigAndDdh
  shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sigAndDdh)
open Computational.Proofs.WordRAM.Link.TransducerCompose (shortAnsAt_sum_inl_iff simPrimAdv)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (mprimAllCapBudget_le_mprimAnsBudget
  sessPrimAllCapBudget shortAnsNonemptyAt_mprimAllCapBudget shortAnsNonemptyAt_sessPrimAllCapBudget)

/-! ## §1. Re-homed `ModelAdvKLink` Chain & MPrim-Count Predicates -/

section KindChainReexports

/-- Step-inductive `MPrimGA` (`false :: _`) `.query` counter `c_rem` along `supportAnsAt ansBudget`
paths within `maxTime` (definitionally equal to `HaltedCompNativeChain.ramMPrimCountAt`). -/
abbrev ramMPrimCountAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime : ℕ)
    (ansBudget : spec.Domain → ℕ) : ℕ → ℕ → RAMCfg r → Prop :=
  Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.ramMPrimCountAt
    spec w p maxTime ansBudget

/-- Phase-level `MPrimGA` (`false :: _`) query counter counterpart of `RAMPhaseMPrimWordsAt`
(definitionally equal to `HaltedCompNativeChain.RAMPhaseMPrimCountAt`). -/
abbrev RAMPhaseMPrimCountAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (T c_mp : ℕ)
    (ansBudget : spec.Domain → ℕ) (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.RAMPhaseMPrimCountAt
    spec w p T c_mp ansBudget snap bs

/-- Dual-tracked (`qFuel` and per-kind `(c0, c1)`) 1-stage native loop certificate for `R_kind`
(definitionally equal to `HaltedCompNativeChain.KindLoopWithin`). -/
abbrev KindLoopWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO S_R : ℕ) (R : OracleRAMTransducer) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop :=
  Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.KindLoopWithin
    (Pt := Pt) S ℓ w nIO S_R R

/-- End-to-end 1-stage native chain certificate (`initP` → `KindLoopWithin`) for `R_kind`
(definitionally equal to `HaltedCompNativeChain.KindChainWithin`). -/
abbrev KindChainWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO qFuel cnt0 cnt1 S_R T_R c_R W_R : ℕ) (R : OracleRAMTransducer) : Prop :=
  Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.KindChainWithin
    (Pt := Pt) S ℓ w nIO qFuel cnt0 cnt1 S_R T_R c_R W_R R

/-- Honest-challenger 1-stage loop response certificate for `R_kind`
(definitionally equal to `HaltedCompNativeChain.KindObsLoop`). -/
abbrev KindObsLoop {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (w nIO : ℕ) (R : OracleRAMTransducer) :
    ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop :=
  Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.KindObsLoop
    S ℓ MP w nIO R

/-- End-to-end honest-challenger 1-stage observation chain (`initP` → `KindObsLoop`)
(definitionally equal to `HaltedCompNativeChain.KindObsChain`). -/
abbrev KindObsChain {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (w nIO qFuel cnt0 cnt1 : ℕ)
    (R : OracleRAMTransducer) : Prop :=
  Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.KindObsChain
    S ℓ MP w nIO qFuel cnt0 cnt1 R

end KindChainReexports

/-! ## §2. Self-Contained Executed Kernel Query Bounds (Re-homed from `KeyIndMPrimLink`) -/

section EvalKernelQueryBounds

private theorem isQueryBoundP_bind_add_lc {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {α β : Type} (P : spec.Domain → Prop) [DecidablePred P]
    {oa : OracleComp spec α} {ob : α → OracleComp spec β} {n m : ℕ}
    (h1 : IsQueryBoundP oa P n)
    (h2 : ∀ x ∈ support oa, IsQueryBoundP (ob x) P m) :
    IsQueryBoundP (oa >>= ob) P (n + m) := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a =>
      simp only [pure_bind]
      exact isQueryBoundP_mono_nat (h2 a (by simp)) (Nat.le_add_left m n)
  | query_bind q mx ih =>
      rw [bind_assoc]
      change IsQueryBoundP (liftM (spec.query q) >>= mx) P n at h1
      rw [isQueryBoundP_query_bind_iff] at h1
      change IsQueryBoundP (liftM (spec.query q) >>= fun u => mx u >>= ob) P (n + m)
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨h1.1.elim Or.inl (fun h => Or.inr (by omega)), fun u => ?_⟩
      have hSub := ih u (h1.2 u) fun x hx =>
        h2 x (by rw [mem_support_bind_iff]; exact ⟨u, by simp, hx⟩)
      by_cases hP : P q
      · simp only [hP, ↓reduceIte] at hSub ⊢
        have hnPos : 0 < n := h1.1.elim (fun h => absurd hP h) id
        have hEq : n - 1 + m = n + m - 1 := by omega
        rwa [hEq] at hSub
      · simpa only [hP, ↓reduceIte] using hSub

private theorem ramStepWithin_queries_ge {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ} {c c' : RAMCfg r}
    (hMem : RAMStep.next c' ∈ supportAnsAt (spec := spec) ansW
      (ramStepWithin (spec := spec) w RAMMacros.none T p c)) :
    c.queries ≤ c'.queries := by
  unfold supportAnsAt ramStepWithin at hMem
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hMem
  · rw [hp] at hMem; dsimp only at hMem
    split_ifs at hMem with hPre
    · rw [simulateQ_bind, mem_support_bind_iff] at hMem
      obtain ⟨st, hSt, hCheck⟩ := hMem
      cases st with
      | fault => simp at hCheck
      | halt _ _ => dsimp only at hCheck; split_ifs at hCheck <;> simp at hCheck
      | next c1 =>
          dsimp only at hCheck
          split_ifs at hCheck with hOk
          · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hCheck
            subst hCheck
            unfold ramStep at hSt; rw [hp] at hSt
            cases instr with
            | const _ _ | bin _ _ _ _ =>
                dsimp only at hSt; split_ifs at hSt <;> simp at hSt; cases hSt; exact le_rfl
            | copy _ _ | load _ _ | store _ _ | jump _ =>
                simp at hSt; cases hSt; exact le_rfl
            | branch cnd _ =>
                cases cnd <;> (dsimp only at hSt; split_ifs at hSt <;> (simp at hSt; cases hSt; exact le_rfl))
            | rand _ _ =>
                dsimp only at hSt; rw [simulateQ_bind, mem_support_bind_iff] at hSt
                obtain ⟨_, _, hv⟩ := hSt; split_ifs at hv <;> simp at hv; cases hv; exact le_rfl
            | query _ _ _ _ =>
                dsimp only at hSt; split_ifs at hSt with hF
                · cases hDec : BitCodec.decode (α := spec.Domain) _ with
                  | none => rw [hDec] at hSt; simp at hSt
                  | some qr =>
                      rw [hDec, simulateQ_bind, mem_support_bind_iff] at hSt
                      obtain ⟨_, _, ha⟩ := hSt; split_ifs at ha <;> simp at ha; cases ha; exact Nat.le_succ _
                · simp at hSt
            | «macro» _ _ _ _ _ =>
                dsimp only at hSt; split_ifs at hSt <;> simp [RAMMacros.none] at hSt
            | halt _ _ =>
                dsimp only at hSt; split_ifs at hSt <;> simp at hSt
          · simp at hCheck
    · simp at hMem

private theorem ramRunWithin_queries_ge {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ} :
    ∀ {fuel : ℕ} {c c' : RAMCfg r} {out : List Bool},
      some (out, c') ∈ supportAnsAt (spec := spec) ansW
        (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c) →
      c.queries ≤ c'.queries
  | 0, _, _, _, h => by simp [supportAnsAt, ramRunWithin] at h
  | fuel + 1, c, c', out, h => by
      unfold supportAnsAt ramRunWithin at h
      rw [simulateQ_bind, mem_support_bind_iff] at h
      obtain ⟨st, hSt, hCont⟩ := h
      cases st with
      | fault => simp at hCont
      | halt out' c1 =>
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq,
            Prod.mk.injEq] at hCont
          rcases hCont with ⟨_, rfl⟩
          unfold ramStepWithin at hSt
          rcases hp : p[c.pc]? with _ | instr
          · simp [hp] at hSt
          · rw [hp] at hSt; dsimp only at hSt
            split_ifs at hSt with hPre
            · rw [simulateQ_bind, mem_support_bind_iff] at hSt
              obtain ⟨st0, hSt0, hCk⟩ := hSt
              cases st0 with
              | fault => simp at hCk
              | next _ => dsimp only at hCk; split_ifs at hCk <;> simp at hCk
              | halt out0 c0 =>
                  dsimp only at hCk
                  split_ifs at hCk with hOk
                  · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff,
                      RAMStep.halt.injEq] at hCk
                    rcases hCk with ⟨_, rfl⟩
                    unfold ramStep at hSt0; rw [hp] at hSt0
                    cases instr with
                    | halt _ _ =>
                        dsimp only at hSt0; split_ifs at hSt0 <;> simp at hSt0; rcases hSt0 with ⟨_, rfl⟩; exact le_rfl
                    | const _ _ | bin _ _ _ _ => dsimp only at hSt0; split_ifs at hSt0 <;> simp at hSt0
                    | copy _ _ | load _ _ | store _ _ | jump _ => simp at hSt0
                    | branch cnd _ => cases cnd <;> (dsimp only at hSt0; split_ifs at hSt0 <;> simp at hSt0)
                    | rand _ _ =>
                        dsimp only at hSt0; rw [simulateQ_bind, mem_support_bind_iff] at hSt0
                        obtain ⟨_, _, hv⟩ := hSt0; split_ifs at hv <;> simp at hv
                    | query _ _ _ _ =>
                        dsimp only at hSt0; split_ifs at hSt0
                        · cases hDec : BitCodec.decode (α := spec.Domain) _ with
                          | none => rw [hDec] at hSt0; simp at hSt0
                          | some _ =>
                              rw [hDec, simulateQ_bind, mem_support_bind_iff] at hSt0
                              obtain ⟨_, _, ha⟩ := hSt0; split_ifs at ha <;> simp at ha
                        · simp at hSt0
                    | «macro» _ _ _ _ _ => dsimp only at hSt0; split_ifs at hSt0 <;> simp [RAMMacros.none] at hSt0
                  · simp at hCk
            · simp at hSt
      | next c1 =>
          exact le_trans (ramStepWithin_queries_ge hSt) (ramRunWithin_queries_ge hCont)

private theorem nonQuery_stepWithin_pure_lc {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r} {instr : RAMInstr r}
    (hp : p[c.pc]? = some instr)
    (hNoRand : ∀ d s, instr ≠ .rand d s)
    (hNoQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) :
    ∃ st : RAMStep r,
      ramStepWithin (spec := spec) w RAMMacros.none T p c = pure st ∧
      ∀ c', st = .next c' → c'.queries = c.queries := by
  unfold ramStepWithin; rw [hp]; dsimp only
  by_cases hPre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T
  · simp only [eq_true hPre, ↓reduceIte]
    unfold ramStep; rw [hp]
    cases instr with
    | rand d s => exact absurd rfl (hNoRand d s)
    | query ptr len outR outLen => exact absurd rfl (hNoQ ptr len outR outLen)
    | const _ _ | bin _ _ _ _ =>
        dsimp only; split_ifs
        · rw [pure_bind]; dsimp only; split_ifs
          · exact ⟨_, rfl, fun _ h => by cases h; rfl⟩
          · exact ⟨_, rfl, fun _ h => by cases h⟩
        · rw [pure_bind]; dsimp only; exact ⟨_, rfl, fun _ h => by cases h⟩
    | copy _ _ | load _ _ | store _ _ | jump _ =>
        dsimp only; rw [pure_bind]; dsimp only; split_ifs
        · exact ⟨_, rfl, fun _ h => by cases h; rfl⟩
        · exact ⟨_, rfl, fun _ h => by cases h⟩
    | branch cnd _ =>
        cases cnd <;>
          (dsimp only; split_ifs <;>
            (rw [pure_bind]; dsimp only; split_ifs
             · exact ⟨_, rfl, fun _ h => by cases h; rfl⟩
             · exact ⟨_, rfl, fun _ h => by cases h⟩))
    | «macro» _ _ _ _ _ =>
        dsimp only; split_ifs <;>
          (simp only [RAMMacros.none, pure_bind]; exact ⟨_, rfl, fun _ h => by cases h⟩)
    | halt _ _ =>
        dsimp only; split_ifs
        · rw [pure_bind]; dsimp only; split_ifs <;> exact ⟨_, rfl, fun _ h => by cases h⟩
        · rw [pure_bind]; dsimp only; exact ⟨_, rfl, fun _ h => by cases h⟩
  · simp only [eq_false hPre, ↓reduceIte]; exact ⟨.fault, rfl, fun _ h => by cases h⟩

private theorem isQueryBoundP_ramRunWithin_of_support_le {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ}
    (hNE : ShortAnsNonemptyAt spec ansW) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      (∀ o ∈ supportAnsAt (spec := spec) ansW
          (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c),
        ∃ out c', o = some (out, c') ∧ c'.queries ≤ Q) →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := spec) ansW)
          (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c))
        (fun q => q.isRight = true) (Q - c.queries)
  | 0, c, hHalts => by
      obtain ⟨_, _, hEq, _⟩ := hHalts none (by simp [supportAnsAt, ramRunWithin])
      cases hEq
  | fuel + 1, c, hHalts => by
      have hStepCont : ∀ st : RAMStep r,
          st ∈ supportAnsAt (spec := spec) ansW
            (ramStepWithin (spec := spec) w RAMMacros.none T p c) →
          IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := spec) ansW)
              (match st with
               | .fault => pure none
               | .halt out c' => pure (some (out, c'))
               | .next c' => ramRunWithin (spec := spec) w RAMMacros.none p T fuel c'))
            (fun q => q.isRight = true)
            (match st with | .next c' => Q - c'.queries | _ => 0) := by
        intro st hst
        cases st with
        | fault => simp
        | halt _ _ => simp
        | next c' =>
            refine isQueryBoundP_ramRunWithin_of_support_le hNE fun o ho => hHalts o ?_
            unfold supportAnsAt ramRunWithin
            rw [simulateQ_bind, mem_support_bind_iff]
            exact ⟨.next c', hst, ho⟩
      unfold ramRunWithin
      rw [simulateQ_bind]
      rcases hp : p[c.pc]? with _ | instr
      · have hF : ramStepWithin (spec := spec) w RAMMacros.none T p c = pure .fault := by
          simp [ramStepWithin, hp]
        rw [hF, simulateQ_pure, pure_bind]; simp
      · cases instr with
        | rand d s =>
            unfold ramStepWithin; rw [hp]; dsimp only
            split_ifs with hPre
            · unfold ramStep; rw [hp]; dsimp only
              rw [bind_assoc, simulateQ_bind, bind_assoc]
              change IsQueryBoundP
                ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansW) (.inl (c.data.regs s)) :
                    OracleComp (unifSpec + specAnsAt spec ansW) (Fin (c.data.regs s + 1))) >>= _) _ _
              rw [isQueryBoundP_query_bind_iff]
              simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or,
                ↓reduceIte, true_and]
              intro v
              let stV : RAMStep r :=
                if Fits w v.val then
                  if c.time + 1 ≤ T then
                    .next ⟨c.pc + 1, c.data.set d v.val, c.time + 1, c.queries, c.touched⟩
                  else .fault
                else .fault
              have hMemV : stV ∈ supportAnsAt (spec := spec) ansW
                  (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
                unfold supportAnsAt ramStepWithin ramStep; rw [hp]; dsimp only
                simp only [eq_true hPre, ↓reduceIte, bind_assoc, simulateQ_bind]
                change stV ∈ support
                  ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansW) (.inl (c.data.regs s)) :
                      OracleComp (unifSpec + specAnsAt spec ansW) (Fin (c.data.regs s + 1))) >>= _)
                rw [mem_support_bind_iff]
                refine ⟨v, by simp, ?_⟩
                dsimp only [stV]
                by_cases h1 : Fits w v.val <;> by_cases h2 : c.time + 1 ≤ T <;>
                  simp [h1, h2]
              have hC := hStepCont stV hMemV
              have hEqQ : (match (generalizing := false) stV with
                  | .next c' => Q - c'.queries | _ => 0) ≤ Q - c.queries := by
                dsimp only [stV]; split_ifs <;> dsimp only <;> omega
              have hSub := isQueryBoundP_mono_nat hC hEqQ
              convert hSub using 2
              by_cases h1 : Fits w v.val <;> by_cases h2 : c.time + 1 ≤ T <;>
                simp [stV, h1, h2]
            · simp
        | query ptr len outR outLen =>
            unfold ramStepWithin; rw [hp]; dsimp only
            split_ifs with hPre
            · unfold ramStep; rw [hp]; dsimp only
              split_ifs with hFitIn
              · rcases hDec : BitCodec.decode (α := spec.Domain)
                    (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨q, rem⟩
                · simp
                · rw [bind_assoc, simulateQ_bind, bind_assoc]
                  change IsQueryBoundP
                    ((Subtype.val <$>
                        (OracleSpec.query (spec := unifSpec + specAnsAt spec ansW) (.inr q) :
                          OracleComp (unifSpec + specAnsAt spec ansW)
                            { a : spec.Range q // ShortAnsAt spec ansW q a })) >>= _) _ _
                  rw [map_eq_bind_pure_comp, bind_assoc]
                  simp only [Function.comp_apply, pure_bind]
                  rw [isQueryBoundP_query_bind_iff]
                  simp only [Sum.isRight_inr, ↓reduceIte, not_true_eq_false, false_or]
                  let mkSt : { a : spec.Range q // ShortAnsAt spec ansW q a } → RAMStep r :=
                    fun ans =>
                      let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q', spec.Range q')
                      let ws := packBits w bits
                      let nw := wordsFor w (c.data.regs len)
                      if Fits w bits.length ∧ Fits w (c.data.regs outR + ws.length) then
                        if c.time + 1 + nw + ws.length ≤ T then
                          .next
                            { pc := c.pc + 1
                              data := ⟨Function.update c.data.regs outLen bits.length,
                                writeWords c.data.mem (c.data.regs outR) ws⟩
                              time := c.time + 1 + nw + ws.length
                              queries := c.queries + 1
                              touched := c.touched ∪
                                Finset.Ico (c.data.regs ptr) (c.data.regs ptr + nw) ∪
                                Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
                        else .fault
                      else .fault
                  have hMemA : ∀ ans : { a : spec.Range q // ShortAnsAt spec ansW q a },
                      mkSt ans ∈ supportAnsAt (spec := spec) ansW
                        (ramStepWithin (spec := spec) w RAMMacros.none T p c) := fun ans => by
                    unfold supportAnsAt ramStepWithin ramStep; rw [hp]; dsimp only
                    simp only [eq_true hPre, eq_true hFitIn, hDec, ↓reduceIte, bind_assoc,
                      simulateQ_bind]
                    change mkSt ans ∈ support
                      ((Subtype.val <$>
                          (OracleSpec.query (spec := unifSpec + specAnsAt spec ansW) (.inr q) :
                            OracleComp (unifSpec + specAnsAt spec ansW)
                              { a : spec.Range q // ShortAnsAt spec ansW q a })) >>= _)
                    rw [map_eq_bind_pure_comp, bind_assoc, mem_support_bind_iff]
                    refine ⟨ans, by simp, ?_⟩
                    simp only [Function.comp_apply, pure_bind]
                    dsimp only [mkSt]
                    by_cases h1 : Fits w (BitCodec.encode (⟨q, ans.1⟩ : Σ q', spec.Range q')).length ∧
                        Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨q, ans.1⟩ : Σ q', spec.Range q'))).length) <;>
                      by_cases h2 : c.time + 1 + wordsFor w (c.data.regs len) +
                        (packBits w (BitCodec.encode (⟨q, ans.1⟩ : Σ q', spec.Range q'))).length ≤ T <;>
                      simp [h1, h2]
                  have hQLt : c.queries < Q := by
                    obtain ⟨a0, ha0⟩ := hNE q
                    let ans0 : { a : spec.Range q // ShortAnsAt spec ansW q a } := ⟨a0, ha0⟩
                    have hM0 := hMemA ans0
                    have hNoFault : mkSt ans0 ≠ .fault := by
                      intro hf
                      have hNone : (none : Option (List Bool × RAMCfg r)) ∈
                          supportAnsAt (spec := spec) ansW
                            (ramRunWithin (spec := spec) w RAMMacros.none p T (fuel + 1) c) := by
                        unfold supportAnsAt ramRunWithin
                        rw [simulateQ_bind, mem_support_bind_iff]
                        exact ⟨.fault, hf ▸ hM0, by simp⟩
                      obtain ⟨_, _, hEq, _⟩ := hHalts none hNone
                      cases hEq
                    cases hSt0 : mkSt ans0 with
                    | fault => exact absurd hSt0 hNoFault
                    | halt _ _ =>
                        dsimp only [mkSt] at hSt0
                        split_ifs at hSt0
                    | next c1 =>
                        have hQ1 : c1.queries = c.queries + 1 := by
                          dsimp only [mkSt] at hSt0
                          split_ifs at hSt0
                          cases hSt0
                          rfl
                        have : ∀ t : (unifSpec + specAnsAt spec ansW).Domain,
                            Nonempty ((unifSpec + specAnsAt spec ansW).Range t) := fun t => by
                          rcases t with u | q'
                          · exact ⟨⟨0, Nat.succ_pos u⟩⟩
                          · obtain ⟨a, ha⟩ := hNE q'; exact ⟨⟨a, ha⟩⟩
                        obtain ⟨o1, ho1⟩ := OracleComp.support_nonempty
                          (simulateQ (restrictAnsAt (spec := spec) ansW)
                            (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c1))
                        have ho1Top : o1 ∈ supportAnsAt (spec := spec) ansW
                            (ramRunWithin (spec := spec) w RAMMacros.none p T (fuel + 1) c) := by
                          unfold supportAnsAt ramRunWithin
                          rw [simulateQ_bind, mem_support_bind_iff]
                          exact ⟨.next c1, hSt0 ▸ hM0, ho1⟩
                        obtain ⟨out1, c_end, rfl, hEndLe⟩ := hHalts o1 ho1Top
                        have hGe := ramRunWithin_queries_ge ho1
                        omega
                  refine ⟨by omega, fun ans => ?_⟩
                  have hC := hStepCont (mkSt ans) (hMemA ans)
                  have hEqQ : (match mkSt ans with | .next c' => Q - c'.queries | _ => 0) ≤
                      Q - c.queries - 1 := by
                    dsimp only [mkSt]
                    split_ifs <;> dsimp only <;> omega
                  have hSub := isQueryBoundP_mono_nat hC hEqQ
                  convert hSub using 2
                  dsimp only [mkSt]
                  by_cases h1 : Fits w (BitCodec.encode (⟨q, ans.1⟩ : Σ q', spec.Range q')).length ∧
                      Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨q, ans.1⟩ : Σ q', spec.Range q'))).length) <;>
                    by_cases h2 : c.time + 1 + wordsFor w (c.data.regs len) +
                      (packBits w (BitCodec.encode (⟨q, ans.1⟩ : Σ q', spec.Range q'))).length ≤ T <;>
                    simp [h1, h2]
              · simp
            · simp
        | const _ _ | bin _ _ _ _ | copy _ _ | load _ _ | store _ _ | jump _ | branch _ _
        | «macro» _ _ _ _ _ | halt _ _ =>
            obtain ⟨st, hPure, hQEq⟩ :=
              nonQuery_stepWithin_pure_lc (spec := spec) (w := w) (T := T) hp (by simp) (by simp)
            rw [hPure, simulateQ_pure, pure_bind]
            cases st with
            | fault => simp
            | halt _ _ => simp
            | next c' =>
                rw [← hQEq c' rfl]
                exact hStepCont (.next c') (by simp [supportAnsAt, hPure])

/-- Executed query bound `Q` for `evalRAMPhase` directly from `RAMPhaseHaltsAt`. -/
theorem isQueryBoundP_evalRAMPhase_of_haltsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S_R : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hNE : ShortAnsNonemptyAt spec ansW)
    (hPhase : RAMPhaseHaltsAt spec w RAMMacros.none p T Q S_R ansW post snap bs) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := spec) ansW)
        (evalRAMPhase (spec := spec) w RAMMacros.none p T snap bs))
      (fun q => q.isRight = true) Q := by
  unfold evalRAMPhase ramRunPhase at *
  unfold RAMPhaseHaltsAt ramRunPhase at hPhase
  rcases hLoad : ramLoad w snap bs with _ | c₀
  · simp
  · rw [hLoad] at hPhase
    dsimp only at hPhase ⊢
    have hq0 : c₀.queries = 0 := by
      unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; rfl
    have hSub := isQueryBoundP_ramRunWithin_of_support_le hNE
      (fun o ho => by
        obtain ⟨out, c', rfl, _, hQ, _, _⟩ := hPhase o ho
        exact ⟨out, c', rfl, hQ⟩)
    rw [hq0, Nat.sub_zero] at hSub
    rw [simulateQ_bind, ← Nat.add_zero Q]
    exact isQueryBoundP_bind_add_lc _ hSub fun o _ => by cases o <;> simp

/-- Support postcondition extraction for `evalRAMPhase` from `RAMPhaseHaltsAt`. -/
theorem evalRAMPhase_mem_supportAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S_R : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hPhase : RAMPhaseHaltsAt spec w RAMMacros.none p T Q S_R ansW post snap bs)
    {res : List Bool × RAMSnapshot r}
    (hMem : res ∈ support
      (simulateQ (restrictAnsAt (spec := spec) ansW)
        (evalRAMPhase (spec := spec) w RAMMacros.none p T snap bs))) :
    post res.1 res.2 := by
  unfold evalRAMPhase at hMem
  rw [simulateQ_bind, mem_support_bind_iff] at hMem
  obtain ⟨o, ho, hRes⟩ := hMem
  obtain ⟨out, c, rfl, _, _, _, hp⟩ := hPhase o ho
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRes
  subst hRes
  exact hp

private theorem shortAnsNonemptyAt_pqChal :
    ShortAnsNonemptyAt (primSpec + sigAndDdhSpec) pqChalAnsBudget := by
  rw [pqChalAnsBudget_eq_sigAndDdh]
  exact shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sigAndDdh

private theorem fin2_eq_zero_or_one_lc (k : Fin 2) : k = 0 ∨ k = 1 := by
  rcases k with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

private theorem advGameBounded_step_inl_lc {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    {game : GameWireCodec G} {qFuel n : ℕ} {counts : Fin 2 → ℕ}
    {u : ℕ} {mx : unifSpec.Range u → OracleComp (unifSpec + G) Bool}
    (hBnd : AdvGameBounded game qFuel counts n
      (OracleComp.queryBind (spec := unifSpec + G) (.inl u) mx))
    (v : unifSpec.Range u) :
    AdvGameBounded game qFuel counts n (mx v) := by
  obtain ⟨hTot, hK, hFit⟩ := hBnd
  change IsQueryBoundP (liftM ((unifSpec + G).query (.inl u)) >>= mx) _ _ at hTot
  rw [isQueryBoundP_query_bind_iff] at hTot
  refine ⟨by simpa using hTot.2 v, fun k => ?_, hFit v⟩
  have hk := hK k
  change IsQueryBoundP (liftM ((unifSpec + G).query (.inl u)) >>= mx) _ _ at hk
  rw [isQueryBoundP_query_bind_iff] at hk
  simpa [isGameKind] using hk.2 v

private theorem advGameBounded_step_inr_lc {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    {game : GameWireCodec G} {qFuel n : ℕ} {counts : Fin 2 → ℕ}
    (hKindLt : ∀ t : G.Domain, game.kind t < 2)
    {t : G.Domain} {mx : G.Range t → OracleComp (unifSpec + G) Bool}
    (hBnd : AdvGameBounded game qFuel counts n
      (OracleComp.queryBind (spec := unifSpec + G) (.inr t) mx)) :
    let k : Fin 2 := ⟨game.kind t, hKindLt t⟩
    0 < qFuel ∧ 0 < counts k ∧ (BitCodec.encode t).length ≤ n ∧
      ∀ r, AdvGameBounded game (qFuel - 1) (Function.update counts k (counts k - 1)) n (mx r) := by
  intro k
  obtain ⟨hTot, hK, hFit⟩ := hBnd
  change IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>= mx) _ _ at hTot
  rw [isQueryBoundP_query_bind_iff] at hTot
  simp only [Sum.isRight_inr, ↓reduceIte, not_true_eq_false, false_or] at hTot
  have hk0 := hK k
  change IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>= mx) _ _ at hk0
  rw [isQueryBoundP_query_bind_iff] at hk0
  have hkTrue : isGameKind game k.val (.inr t) = true := by simp [isGameKind, k]
  simp only [hkTrue, ↓reduceIte, not_true_eq_false, false_or] at hk0
  change (BitCodec.encode t).length ≤ n ∧ ∀ r, AllGameQueriesFit n (mx r) at hFit
  refine ⟨hTot.1, hk0.1, hFit.1, fun r => ⟨hTot.2 r, fun k' => ?_, hFit.2 r⟩⟩
  by_cases hkk : k' = k
  · subst hkk; simpa only [Function.update_self] using hk0.2 r
  · rw [Function.update_of_ne hkk]
    have hk' := hK k'
    change IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>= mx) _ _ at hk'
    rw [isQueryBoundP_query_bind_iff] at hk'
    have hkFalse : isGameKind game k'.val (.inr t) = false := by
      simp only [isGameKind, decide_eq_false_iff_not]
      intro hEq; exact hkk (Fin.ext hEq.symm)
    simpa only [hkFalse, Bool.false_eq_true, ↓reduceIte] using hk'.2 r

private theorem isQueryBoundP_loop_finish_lc {S : Setup}
    {In Out : Type} {ιT : Type} {T : OracleSpec ιT}
    (ws : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec) T In Unit Bool Out)
    (R : OracleRAMTransducer) {w n S_R qFin : ℕ} {qKind : Fin 2 → ℕ}
    (hGameEq : ws.game = keyIndGame S) (hAOutEnc : ws.cAOut.encode = BitCodec.encode)
    (hn1 : 1 ≤ n) (splitMode : Bool) (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      RAMHandleLoopHaltsByKind ws R w RAMMacros.none 2 qKind qFin n S_R pqChalAnsBudget fuel rem snap →
      AdvGameBounded ws.game fuel rem n oa →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget)
          (runRAMHandleLoop (W_chal := primSpec + sigAndDdhSpec) w RAMMacros.none
            R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa fuel snap >>=
            fun (bOut, snap₁) =>
              evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.finishP R.tFin
                snap₁ (ws.cAOut.encode bOut)))
        (fun q => q.isRight = true)
        (if splitMode then rem 0 * qKind 0 + rem 1 * qKind 1 + qFin
         else fuel * max (qKind 0) (qKind 1) + qFin) := by
  have hKindLt : ∀ t : KeyIndQuery S, ws.game.kind t < 2 := fun t => by
    rw [hGameEq]; exact (keyIndQueryKind t).isLt
  induction oa using OracleComp.inductionOn with
  | pure bOut =>
      intro fuel rem snap hLoop _
      dsimp only [runRAMHandleLoop]
      simp only [OracleComp.construct_pure, pure_bind]
      have hEncLen : (ws.cAOut.encode bOut).length ≤ n := by
        rw [hAOutEnc, encode_bool_len]; exact hn1
      have hFin := match fuel, hLoop with | 0, hL => hL bOut hEncLen | _ + 1, hL => hL.1 bOut hEncLen
      refine isQueryBoundP_mono_nat
        (isQueryBoundP_evalRAMPhase_of_haltsAt shortAnsNonemptyAt_pqChal hFin) ?_
      cases splitMode <;> exact Nat.le_add_left qFin _
  | query_bind q mx ih =>
      intro fuel rem snap hLoop hBnd
      rcases q with u | kq
      · have hStep :
            runRAMHandleLoop (W_chal := primSpec + sigAndDdhSpec) w RAMMacros.none
              R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
              (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) >>= mx) fuel snap =
            query (spec := unifSpec + (primSpec + sigAndDdhSpec)) (.inl u) >>=
              fun v => runRAMHandleLoop w RAMMacros.none R.handleP
                (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut (mx v) fuel snap := rfl
        rw [hStep, bind_assoc, simulateQ_bind]
        change IsQueryBoundP
          (liftM ((unifSpec + specAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget).query (.inl u)) >>= _) _ _
        rw [isQueryBoundP_query_bind_iff]
        simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
          true_and]
        exact fun v => ih v fuel rem snap hLoop (advGameBounded_step_inl_lc hBnd v)
      · obtain ⟨hPosFuel, hkPos, hLenKq, hBndNext⟩ := advGameBounded_step_inr_lc hKindLt hBnd
        cases fuel with
        | zero => omega
        | succ fuel' =>
            let k : Fin 2 := ⟨ws.game.kind kq, hKindLt kq⟩
            have hStep :
                runRAMHandleLoop (W_chal := primSpec + sigAndDdhSpec) w RAMMacros.none
                  R.handleP (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
                  (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= mx)
                  (fuel' + 1) snap =
                evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.handleP
                  (stepFuel w R.tStep R.tStepK ws.game kq) snap (ws.game.encQ kq) >>=
                  fun (outBits, snap') =>
                    runRAMHandleLoop w RAMMacros.none R.handleP
                      (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
                      (mx (ws.game.decR kq outBits)) fuel' snap' := rfl
            have hEncEq : ws.game.encQ kq = BitCodec.encode kq := by rw [hGameEq]; rfl
            have hPhaseH := hLoop.2 kq k rfl hkPos (by rwa [hEncEq])
            have hQH_raw := isQueryBoundP_evalRAMPhase_of_haltsAt shortAnsNonemptyAt_pqChal hPhaseH
            rw [hStep, bind_assoc, simulateQ_bind]
            cases splitMode
            · dsimp only
              have hMaxK : qKind k ≤ max (qKind 0) (qKind 1) := by
                rcases fin2_eq_zero_or_one_lc k with hk0 | hk1
                · rw [hk0]; exact Nat.le_max_left _ _
                · rw [hk1]; exact Nat.le_max_right _ _
              have hAddEq : (fuel' + 1) * max (qKind 0) (qKind 1) + qFin =
                  max (qKind 0) (qKind 1) + (fuel' * max (qKind 0) (qKind 1) + qFin) := by ring
              rw [hAddEq]
              refine isQueryBoundP_bind_add_lc _ (isQueryBoundP_mono_nat hQH_raw hMaxK) fun p hp => ?_
              have hPostP := evalRAMPhase_mem_supportAnsAt hPhaseH hp
              exact ih (ws.game.decR kq p.1) fuel' (Function.update rem k (rem k - 1)) p.2
                hPostP.2.2 (hBndNext (ws.game.decR kq p.1))
            · dsimp only
              have hAddEq : rem 0 * qKind 0 + rem 1 * qKind 1 + qFin =
                  qKind k + (Function.update rem k (rem k - 1) 0 * qKind 0 +
                    Function.update rem k (rem k - 1) 1 * qKind 1 + qFin) := by
                have hPos : 0 < rem k := hkPos
                rcases fin2_eq_zero_or_one_lc k with hk0 | hk1
                · rw [hk0] at hPos ⊢
                  simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
                  have hmul : (rem 0 - 1) * qKind 0 + qKind 0 = rem 0 * qKind 0 := by
                    cases h0 : rem 0 with | zero => omega | succ r0 => simp [Nat.succ_mul]
                  omega
                · rw [hk1] at hPos ⊢
                  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
                  have hmul : (rem 1 - 1) * qKind 1 + qKind 1 = rem 1 * qKind 1 := by
                    cases h1 : rem 1 with | zero => omega | succ r1 => simp [Nat.succ_mul]
                  omega
              rw [hAddEq]
              refine isQueryBoundP_bind_add_lc _ hQH_raw fun p hp => ?_
              have hPostP := evalRAMPhase_mem_supportAnsAt hPhaseH hp
              exact ih (ws.game.decR kq p.1) fuel' (Function.update rem k (rem k - 1)) p.2
                hPostP.2.2 (hBndNext (ws.game.decR kq p.1))

private theorem isQueryBoundP_evalKernel_exec_gen {S : Setup} {b : QueryBudget}
    {In Out : Type} {ιT : Type} {T : OracleSpec ιT}
    (ws : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec) T In Unit Bool Out)
    (R : OracleRAMTransducer) {w n S_R qInit qFin : ℕ} {qKind : Fin 2 → ℕ}
    (hGameEq : ws.game = keyIndGame S) (hAOutEnc : ws.cAOut.encode = BitCodec.encode)
    (hn1 : 1 ≤ n)
    (hChainH : RAMHandleChainHaltsByKind ws R w RAMMacros.none 2 b.q_total (keyIndKindCounts b)
      qInit qKind qFin n (keyIndNIO n) S_R pqChalAnsBudget)
    {x : In} (hxIO : (ws.cIn.encode x).length ≤ keyIndNIO n)
    {oa : OracleComp (unifSpec + keyIndSpec S) Bool}
    (hAdvBnd : AdvGameBounded ws.game b.q_total (keyIndKindCounts b) n oa)
    (splitMode : Bool) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget)
        (R.evalKernel w RAMMacros.none ws (fun _ => oa) x b.q_total))
      (fun q => q.isRight = true)
      (qInit + (if splitMode then keyIndKindCounts b 0 * qKind 0 + keyIndKindCounts b 1 * qKind 1 + qFin
        else b.q_total * max (qKind 0) (qKind 1) + qFin)) := by
  have hInitH := hChainH x hxIO
  have hQ_init := isQueryBoundP_evalRAMPhase_of_haltsAt shortAnsNonemptyAt_pqChal hInitH
  unfold OracleRAMTransducer.evalKernel
  have hAssoc :
      (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) (ws.cIn.encode x) >>= fun (_, snap₀) =>
        runRAMHandleLoop w RAMMacros.none R.handleP
          (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa b.q_total snap₀ >>=
          fun (bOut, snap₁) =>
            evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.finishP R.tFin
              snap₁ (ws.cAOut.encode bOut) >>= fun (outBits, _) =>
              pure (ws.cOut.decodeOut outBits)) =
      (fun (outBits, _) => ws.cOut.decodeOut outBits) <$>
        (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) (ws.cIn.encode x) >>= fun (_, snap₀) =>
          runRAMHandleLoop w RAMMacros.none R.handleP
            (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa b.q_total snap₀ >>=
            fun (bOut, snap₁) =>
              evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none R.finishP R.tFin
                snap₁ (ws.cAOut.encode bOut)) := by
    rw [map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr fun (_, snap₀) => ?_
    rw [bind_assoc]; rfl
  dsimp only
  rw [hAssoc, simulateQ_map]
  refine (isQueryBoundP_map_iff _ _ _ _).2 ?_
  rw [simulateQ_bind]
  refine isQueryBoundP_bind_add_lc _ hQ_init fun p₀ hp₀ => ?_
  have hPost0 := evalRAMPhase_mem_supportAnsAt hInitH hp₀
  exact isQueryBoundP_loop_finish_lc ws R hGameEq hAOutEnc hn1 splitMode oa
    b.q_total (keyIndKindCounts b) p₀.2 hPost0.2.2 hAdvBnd

/-- Executed challenger-query bound `≤ qInit + b.q_total * max (qKind 0) (qKind 1) + qFin` on
`R.evalKernel` from `RAMHandleChainHaltsByKind` (re-homed from `KeyIndMPrimLink`). -/
theorem isQueryBoundP_evalKernel_exec_le {S : Setup} {b : QueryBudget}
    {In Out : Type} {ιT : Type} {T : OracleSpec ιT}
    (ws : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec) T In Unit Bool Out)
    (R : OracleRAMTransducer) {w n S_R qInit qFin : ℕ} {qKind : Fin 2 → ℕ}
    (hGameEq : ws.game = keyIndGame S)
    (hAOutEnc : ws.cAOut.encode = BitCodec.encode)
    (hn1 : 1 ≤ n)
    (hChainH : RAMHandleChainHaltsByKind ws R w RAMMacros.none 2 b.q_total (keyIndKindCounts b)
      qInit qKind qFin n (keyIndNIO n) S_R pqChalAnsBudget)
    {x : In} (hxIO : (ws.cIn.encode x).length ≤ keyIndNIO n)
    {oa : OracleComp (unifSpec + keyIndSpec S) Bool}
    (hAdvBnd : AdvGameBounded ws.game b.q_total (keyIndKindCounts b) n oa) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget)
        (R.evalKernel w RAMMacros.none ws (fun _ => oa) x b.q_total))
      (fun q => q.isRight = true)
      (qInit + b.q_total * max (qKind 0) (qKind 1) + qFin) := by
  have h := isQueryBoundP_evalKernel_exec_gen ws R hGameEq hAOutEnc hn1 hChainH hxIO hAdvBnd false
  simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc] using h

/-- Split-aware executed challenger-query bound
`≤ qInit + keyIndKindCounts b 0 * qKind 0 + keyIndKindCounts b 1 * qKind 1 + qFin` on
`R.evalKernel` from `RAMHandleChainHaltsByKind` (re-homed from `KeyIndMPrimLink`). -/
theorem isQueryBoundP_evalKernel_exec_le_split {S : Setup} {b : QueryBudget}
    {In Out : Type} {ιT : Type} {T : OracleSpec ιT}
    (ws : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec) T In Unit Bool Out)
    (R : OracleRAMTransducer) {w n S_R qInit qFin : ℕ} {qKind : Fin 2 → ℕ}
    (hGameEq : ws.game = keyIndGame S)
    (hAOutEnc : ws.cAOut.encode = BitCodec.encode)
    (hn1 : 1 ≤ n)
    (hChainH : RAMHandleChainHaltsByKind ws R w RAMMacros.none 2 b.q_total (keyIndKindCounts b)
      qInit qKind qFin n (keyIndNIO n) S_R pqChalAnsBudget)
    {x : In} (hxIO : (ws.cIn.encode x).length ≤ keyIndNIO n)
    {oa : OracleComp (unifSpec + keyIndSpec S) Bool}
    (hAdvBnd : AdvGameBounded ws.game b.q_total (keyIndKindCounts b) n oa) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget)
        (R.evalKernel w RAMMacros.none ws (fun _ => oa) x b.q_total))
      (fun q => q.isRight = true)
      (qInit + keyIndKindCounts b 0 * qKind 0 + keyIndKindCounts b 1 * qKind 1 + qFin) := by
  have h := isQueryBoundP_evalKernel_exec_gen ws R hGameEq hAOutEnc hn1 hChainH hxIO hAdvBnd true
  have hEq : qInit + (keyIndKindCounts b 0 * qKind 0 + keyIndKindCounts b 1 * qKind 1 + qFin) =
      qInit + keyIndKindCounts b 0 * qKind 0 + keyIndKindCounts b 1 * qKind 1 + qFin := by omega
  simpa only [↓reduceIte, hEq] using h

end EvalKernelQueryBounds

/-! ## §3. Self-Contained Hybrid Ambient Specs & `hybImpl` (Re-homed from `PrefixChainEnvGuardCore`) -/

section HybridAmbientSpecs

/-- Tagged domain wrapper distinguishing Stage-1/Stage-2 `MPrimGA ℓ Pt` queries (`pad = w - 1`
leading `false` bits) from chain-stage `sessPrimSpec ℓ Pt` queries inside `HybS0 w ℓ Pt`. -/
structure HybDom (pad : ℕ) (D : Type) where
  ofVal ::
  val : D
  deriving DecidableEq

instance {pad : ℕ} {D : Type} [Inhabited D] : Inhabited (HybDom pad D) :=
  ⟨⟨default⟩⟩

/-- Prefix-stage `MPrimGA ℓ Pt` oracle spec with `pad`-bit zero header codec. -/
@[expose] def HybBase (pad ℓ : ℕ) (Pt : Type) :
    OracleSpec (HybDom pad (MPrimGA ℓ Pt).Domain) :=
  fun q => (MPrimGA ℓ Pt).Range q.val

instance instBitCodecHybDom {pad : ℕ} {D : Type} [BitCodec D] :
    BitCodec (HybDom pad D) where
  encode q := List.replicate pad false ++ BitCodec.encode q.val
  decode bs :=
    if pad ≤ bs.length ∧ bs.take pad = List.replicate pad false then
      (BitCodec.decode (α := D) (bs.drop pad)).map fun p => (⟨p.1⟩, p.2)
    else
      none

instance instBitCodecHybSigma {pad ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    BitCodec (Σ q : (HybBase pad ℓ Pt).Domain, (HybBase pad ℓ Pt).Range q) where
  encode qa :=
    List.replicate pad false ++
      BitCodec.encode (⟨qa.1.val, qa.2⟩ : Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')
  decode bs :=
    if pad ≤ bs.length ∧ bs.take pad = List.replicate pad false then
      (BitCodec.decode
        (α := Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')
        (bs.drop pad)).map fun p => (⟨⟨p.1.1⟩, p.1.2⟩, p.2)
    else
      none

theorem encode_hybDom {pad : ℕ} {D : Type} [BitCodec D] (x : D) :
    BitCodec.encode (⟨x⟩ : HybDom pad D) = List.replicate pad false ++ BitCodec.encode x := rfl

theorem encode_hybSigma {pad ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (mpq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range mpq) :
    BitCodec.encode (⟨⟨mpq⟩, a⟩ : Σ q : (HybBase pad ℓ Pt).Domain, (HybBase pad ℓ Pt).Range q) =
      List.replicate pad false ++
        BitCodec.encode (⟨mpq, a⟩ : Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q') := rfl

theorem decode_hybDom_replicate_append {pad : ℕ} {D : Type} [BitCodec D] (bs : List Bool) :
    BitCodec.decode (α := HybDom pad D) (List.replicate pad false ++ bs) =
      (BitCodec.decode (α := D) bs).map fun p => (⟨p.1⟩, p.2) := by
  change (if pad ≤ (List.replicate pad false ++ bs).length ∧
      (List.replicate pad false ++ bs).take pad = List.replicate pad false then _ else none) = _
  have hTake : (List.replicate pad false ++ bs).take pad = List.replicate pad false := by simp
  have hDrop : (List.replicate pad false ++ bs).drop pad = bs := by simp
  simp [hTake, hDrop]

@[expose] def hybBaseBudget (ℓ : ℕ) {Pt : Type} [BitCodec Pt] {pad : ℕ}
    (q : (HybBase pad ℓ Pt).Domain) : ℕ :=
  mprimAnsBudget ℓ q.val

theorem shortAnsAt_hybBase_iff {pad ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (mpq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range mpq) :
    ShortAnsAt (HybBase pad ℓ Pt) (hybBaseBudget ℓ) ⟨mpq⟩ a ↔
      ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a := by
  unfold ShortAnsAt hybBaseBudget
  rw [encode_hybSigma, encode_hybDom, List.length_append, List.length_append, List.length_replicate]
  dsimp only
  omega

theorem shortAnsNonemptyAt_hybBase {pad ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) :
    ShortAnsNonemptyAt (HybBase pad ℓ Pt) (hybBaseBudget ℓ) := by
  have hMP := shortAnsNonemptyAt_mprimAllCapBudget (ℓ := ℓ) hPt
  intro ⟨mpq⟩
  obtain ⟨a, ha⟩ := hMP mpq
  have hLe := mprimAllCapBudget_le_mprimAnsBudget ℓ mpq
  exact ⟨a, (shortAnsAt_hybBase_iff mpq a).2 (le_trans ha (Nat.add_le_add_left hLe _))⟩

/-- Combined L3 hybrid ambient spec: `HybBase (w - 1) ℓ Pt + sessPrimSpec ℓ Pt`. -/
abbrev HybS0 (w ℓ : ℕ) (Pt : Type) :
    OracleSpec (HybDom (w - 1) (MPrimGA ℓ Pt).Domain ⊕ (sessPrimSpec ℓ Pt).Domain) :=
  HybBase (w - 1) ℓ Pt + sessPrimSpec ℓ Pt

@[expose] def hybS0CapBudget (w ℓ : ℕ) {Pt : Type} [BitCodec Pt] :
    (HybS0 w ℓ Pt).Domain → ℕ :=
  ansBudgetSum (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ)

theorem shortAnsNonemptyAt_hybS0Cap {w ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) :
    ShortAnsNonemptyAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) :=
  shortAnsNonemptyAt_sum (shortAnsNonemptyAt_hybBase hPt)
    (shortAnsNonemptyAt_sessPrimAllCapBudget hPt)

/-- Real `ProbComp` implementation of `HybS0 w ℓ Pt` (re-homed from `PrefixChainEnvGuardCore`). -/
@[expose] def hybImpl {w ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] (MP : ModelPrimBundle ℓ Pt) : QueryImpl (HybS0 w ℓ Pt) ProbComp where
  toFun
  | .inl ⟨.inl pq₀⟩ => primImpl MP.P pq₀
  | .inl ⟨.inr spq⟩ =>
      SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT
        MP.sP.lam spq
  | .inr spq =>
      SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT
        MP.sP.lam spq

/-- Hybrid `AmbEnv` for Challenger leaves (`CapMode.twoSum`). -/
@[expose] def hybAmbEnv_adv (w ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {ιW : Type} (W_leaf : OracleSpec ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) :
    AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)
      (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)
      (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
      .twoSum clsPredTwoSum :=
  ambEnv_l3Adv (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt) W_leaf
    (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ) bChal

/-- Hybrid `CoinTopEnv` for 64-byte PRG leaves (`CapMode.one`). -/
@[expose] def hybCoinTopEnv (w ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    CoinTopEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)
      (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) :=
  coinTopEnv_l3 (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt)
    (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ)

private theorem bitsToNat_replicate_false :
    ∀ k : ℕ, bitsToNat (List.replicate k false) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, bitsToNat, bitsToNat_replicate_false k]

theorem wordsFor_add_w {w : ℕ} (hw : 0 < w) (n : ℕ) :
    wordsFor w (w + n) = 1 + wordsFor w n := by
  unfold wordsFor
  simp only [Nat.ne_of_gt hw, ↓reduceIte]
  have hEq : w + n + w - 1 = (n + w - 1) + w := by omega
  rw [hEq, Nat.add_div_right _ hw]
  omega

theorem packBits_replicate_false_append {w : ℕ} (hw : 0 < w) (bs : List Bool) :
    packBits w (List.replicate w false ++ bs) = 0 :: packBits w bs := by
  apply List.ext_getElem
  · rw [packBits_length hw, List.length_append, List.length_replicate, wordsFor_add_w hw,
      List.length_cons, packBits_length hw]
    omega
  · intro j hj1 hj2
    rw [packBits_getElem _ j hj1]
    cases j with
    | zero =>
        simp [bitsToNat_replicate_false]
    | succ j' =>
        have hj' : j' < (packBits w bs).length := by simp at hj2; exact hj2
        rw [List.getElem_cons_succ, packBits_getElem bs j' hj']
        let rec dropRep : ∀ (k : ℕ) (xs : List Bool) (m : ℕ),
            (List.replicate k false ++ xs).drop (k + m) = xs.drop m
          | 0, xs, m => by simp
          | k + 1, xs, m => by
              rw [List.replicate_succ, List.cons_append, Nat.succ_add, List.drop_succ_cons]
              exact dropRep k xs m
        rw [Nat.succ_mul, Nat.add_comm _ w, dropRep w bs (j' * w)]

theorem unpackWords_zero_word_cons {w : ℕ} (hw : 0 < w) (mem : ℕ → ℕ) (a n : ℕ)
    (h0 : mem a = 0) :
    unpackWords w mem a (w + n) = List.replicate w false ++ unpackWords w mem (a + 1) n := by
  apply List.ext_getElem
  · rw [unpackWords_length hw, List.length_append, List.length_replicate, unpackWords_length hw]
  · intro i hi1 hi2
    rw [unpackWords_getElem hw mem a (w + n) i (by rw [unpackWords_length hw] at hi1; exact hi1)]
    by_cases hlt : i < w
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
      have hdiv : i / w = 0 := Nat.div_eq_of_lt hlt
      rw [hdiv, Nat.add_zero, h0, Nat.zero_testBit]
    · have hge : w ≤ i := Nat.le_of_not_lt hlt
      have hi_sub : i - w < n := by rw [unpackWords_length hw] at hi1; omega
      rw [List.getElem_append_right (by simp [hge])]
      simp only [List.length_replicate]
      rw [unpackWords_getElem hw mem (a + 1) n (i - w) hi_sub]
      let d := i - w
      have hd : i = d + w := by omega
      have hdiv : i / w = 1 + d / w := by
        rw [hd, Nat.add_div_right _ hw, Nat.add_comm]
      have hmod : i % w = d % w := by
        rw [hd, Nat.add_mod_right]
      dsimp only [d] at hdiv hmod
      rw [hdiv, hmod, ← Nat.add_assoc]

theorem encode_hybCoin_inl {w ℓ : ℕ} {Pt : Type} [BitCodec Pt] (hw : 1 ≤ w)
    (mpq : (MPrimGA ℓ Pt).Domain) :
    BitCodec.encode (.inl ⟨mpq⟩ : (HybS0 w ℓ Pt).Domain) =
      List.replicate w false ++ BitCodec.encode mpq := by
  change false :: (List.replicate (w - 1) false ++ BitCodec.encode mpq) = _
  rw [← List.cons_append, ← List.replicate_succ, Nat.sub_add_cancel hw]

theorem encode_hybCoin_sigma_inl {w ℓ : ℕ} {Pt : Type} [BitCodec Pt] (hw : 1 ≤ w)
    (mpq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range mpq) :
    BitCodec.encode (⟨.inl ⟨mpq⟩, a⟩ : Σ q : (HybS0 w ℓ Pt).Domain, (HybS0 w ℓ Pt).Range q) =
      List.replicate w false ++
        BitCodec.encode (⟨mpq, a⟩ : Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q') := by
  change false :: (List.replicate (w - 1) false ++ _) = _
  rw [← List.cons_append, ← List.replicate_succ, Nat.sub_add_cancel hw]

theorem encode_hybAdv_inl_inl {w ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W_leaf : OracleSpec ιW} [BitCodec W_leaf.Domain] (hw : 1 ≤ w)
    (mpq : (MPrimGA ℓ Pt).Domain) :
    BitCodec.encode (.inl (.inl ⟨mpq⟩) : (HybS0 w ℓ Pt + W_leaf).Domain) =
      List.replicate w false ++ BitCodec.encode (.inl mpq : (MPrimGA ℓ Pt + W_leaf).Domain) := by
  change false :: false :: (List.replicate (w - 1) false ++ BitCodec.encode mpq) =
    List.replicate w false ++ (false :: BitCodec.encode mpq)
  have hRep : false :: List.replicate (w - 1) false = List.replicate w false := by
    rw [← List.replicate_succ, Nat.sub_add_cancel hw]
  calc false :: false :: (List.replicate (w - 1) false ++ BitCodec.encode mpq)
      = false :: (List.replicate (w - 1) false ++ (false :: BitCodec.encode mpq)) := by
          clear * -
          induction (w - 1) with
          | zero => rfl
          | succ k ih => simp [List.replicate_succ, ih]
    _ = (false :: List.replicate (w - 1) false) ++ (false :: BitCodec.encode mpq) := rfl
    _ = List.replicate w false ++ (false :: BitCodec.encode mpq) := by rw [hRep]

theorem encode_hybAdv_sigma_inl_inl {w ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W_leaf : OracleSpec ιW}
    [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)] (hw : 1 ≤ w)
    (mpq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range mpq) :
    BitCodec.encode (⟨.inl (.inl ⟨mpq⟩), a⟩ :
        Σ q : (HybS0 w ℓ Pt + W_leaf).Domain, (HybS0 w ℓ Pt + W_leaf).Range q) =
      List.replicate w false ++
        BitCodec.encode (⟨.inl mpq, a⟩ :
          Σ q' : (MPrimGA ℓ Pt + W_leaf).Domain, (MPrimGA ℓ Pt + W_leaf).Range q') := by
  change false :: false :: (List.replicate (w - 1) false ++ _) =
    List.replicate w false ++ (false :: _)
  have hRep : false :: List.replicate (w - 1) false = List.replicate w false := by
    rw [← List.replicate_succ, Nat.sub_add_cancel hw]
  generalize BitCodec.encode (⟨mpq, a⟩ : Σ q', (MPrimGA ℓ Pt).Range q') = tail
  calc false :: false :: (List.replicate (w - 1) false ++ tail)
      = false :: (List.replicate (w - 1) false ++ (false :: tail)) := by
          clear * -
          induction (w - 1) with
          | zero => rfl
          | succ k ih => simp [List.replicate_succ, ih]
    _ = (false :: List.replicate (w - 1) false) ++ (false :: tail) := rfl
    _ = List.replicate w false ++ (false :: tail) := by rw [hRep]

theorem decode_hybCoin_zero_word {w ℓ : ℕ} {Pt : Type} [BitCodec Pt] (hw : 1 ≤ w)
    (bs : List Bool) :
    BitCodec.decode (α := (HybS0 w ℓ Pt).Domain) (List.replicate w false ++ bs) =
      (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) bs).map fun p => (Sum.inl ⟨p.1⟩, p.2) := by
  have hRep : List.replicate w false ++ bs =
      false :: (List.replicate (w - 1) false ++ bs) := by
    rw [← List.cons_append, ← List.replicate_succ, Nat.sub_add_cancel hw]
  rw [hRep]
  change (BitCodec.decode (α := HybDom (w - 1) (MPrimGA ℓ Pt).Domain)
      (List.replicate (w - 1) false ++ bs)).map (fun p => (Sum.inl p.1, p.2)) = _
  rw [decode_hybDom_replicate_append, Option.map_map]
  rfl

theorem decode_hybAdv_zero_word_false {w ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W_leaf : OracleSpec ιW} [BitCodec W_leaf.Domain] (hw : 1 ≤ w)
    (bs : List Bool) :
    BitCodec.decode (α := (HybS0 w ℓ Pt + W_leaf).Domain)
        (List.replicate w false ++ (false :: bs)) =
      (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) bs).map
        fun p => (Sum.inl (Sum.inl ⟨p.1⟩), p.2) := by
  have hSwap : List.replicate w false ++ (false :: bs) =
      false :: false :: (List.replicate (w - 1) false ++ bs) := by
    have hRep : List.replicate w false = false :: List.replicate (w - 1) false := by
      rw [← List.replicate_succ, Nat.sub_add_cancel hw]
    rw [hRep]
    change false :: (List.replicate (w - 1) false ++ (false :: bs)) = _
    congr 1
    clear * -
    induction (w - 1) with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  rw [hSwap]
  change ((BitCodec.decode (α := HybDom (w - 1) (MPrimGA ℓ Pt).Domain)
      (List.replicate (w - 1) false ++ bs)).map (fun p => (Sum.inl p.1, p.2))).map
      (fun p => (Sum.inl p.1, p.2)) = _
  rw [decode_hybDom_replicate_append, Option.map_map, Option.map_map]
  rfl

/-- Per-query step glue for Stage-1 / Stage-2 `MPrimGA` queries via the hybrid zero-header shim. -/
@[expose] def hybPrimQueryGlue : ℕ := 580

theorem shortAnsAt_hybCoin_inl_iff {w ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (pq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range pq) :
    ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) (.inl ⟨pq⟩) a ↔
      ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a :=
  (shortAnsAt_sum_inl_iff (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ) ⟨pq⟩ a).trans
    (shortAnsAt_hybBase_iff pq a)

theorem shortAnsAt_hybAdv_inl_inl_iff {w ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W_leaf : OracleSpec ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ}
    (pq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range pq) :
    ShortAnsAt (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
        (.inl (.inl ⟨pq⟩)) a ↔
      ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a :=
  (shortAnsAt_sum_inl_iff (hybS0CapBudget w ℓ) bChal (.inl ⟨pq⟩) a).trans
    (shortAnsAt_hybCoin_inl_iff pq a)

/-- Embed Stage-2 `OracleComp` over `MPrimGA ℓ Pt + SessGA ℓ` into `HybS0 w ℓ Pt + SessGA ℓ`
by tagging every `MPrimGA` query into the left summand `.inl ⟨pq⟩` (`HybBase (w - 1) ℓ Pt`). -/
@[expose] def liftMPrimToHybS0 (w ℓ : ℕ) {Pt : Type} {α : Type} :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α →
    OracleComp (unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) α :=
  OracleComp.construct
    (C := fun _ => OracleComp (unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) α)
    (fun a => pure a)
    (fun q _ rec =>
      match q with
      | .inl u => liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) (.inl u)) >>= rec
      | .inr (.inl pq) =>
          liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + SessGA ℓ))
            (.inr (.inl (.inl ⟨pq⟩)))) >>= rec
      | .inr (.inr sq) =>
          liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + SessGA ℓ))
            (.inr (.inr sq))) >>= rec)

theorem simPrimAdv_hybImpl_liftMPrimToHybS0 {w ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :
    simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ)) (liftMPrimToHybS0 w ℓ X) =
      simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X := by
  induction X using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q mx ih =>
      rcases q with u | (pq | sq)
      · have h1 : simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ) (.inl u) =
            (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inl u) :
              OracleComp (unifSpec + SessGA ℓ) _) := rfl
        have h2 : simMPrimAdv ℓ Pt MP (SessGA ℓ) (.inl u) =
            (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inl u) :
              OracleComp (unifSpec + SessGA ℓ) _) := rfl
        simp only [liftMPrimToHybS0, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_spec_query, h1, h2]
        exact bind_congr ih
      · rcases pq with pq₀ | spq
        · have h2 : simMPrimAdv ℓ Pt MP (SessGA ℓ) (.inr (.inl (.inl pq₀))) =
              liftM (primImpl MP.P pq₀) := rfl
          simp only [liftMPrimToHybS0, OracleComp.construct_query_bind, simulateQ_bind,
            simulateQ_spec_query, h2]
          exact bind_congr ih
        · have h2 : simMPrimAdv ℓ Pt MP (SessGA ℓ) (.inr (.inl (.inr spq))) =
              liftM (SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt
                MP.sP.encT MP.sP.decT MP.sP.lam spq) := rfl
          simp only [liftMPrimToHybS0, OracleComp.construct_query_bind, simulateQ_bind,
            simulateQ_spec_query, h2]
          exact bind_congr ih
      · have h1 : simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ) (.inr (.inr sq)) =
            (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inr sq) :
              OracleComp (unifSpec + SessGA ℓ) _) := rfl
        have h2 : simMPrimAdv ℓ Pt MP (SessGA ℓ) (.inr (.inr sq)) =
            (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inr sq) :
              OracleComp (unifSpec + SessGA ℓ) _) := rfl
        simp only [liftMPrimToHybS0, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_spec_query, h1, h2]
        exact bind_congr ih

@[expose] def hybLiftMP_adv {Pt : Type} (w ℓ : ℕ) {ιW : Type} (W_leaf : OracleSpec ιW)
    (pq : (MPrimGA ℓ Pt).Domain) :
    OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) ((MPrimGA ℓ Pt).Range pq) :=
  (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inr (.inl (.inl ⟨pq⟩))) :
    OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) _)

@[expose] def hybLiftMP_coin {Pt : Type} (w ℓ : ℕ)
    (pq : (MPrimGA ℓ Pt).Domain) :
    OracleComp (unifSpec + HybS0 w ℓ Pt) ((MPrimGA ℓ Pt).Range pq) :=
  (OracleSpec.query (spec := unifSpec + HybS0 w ℓ Pt) (.inr (.inl ⟨pq⟩)) :
    OracleComp (unifSpec + HybS0 w ℓ Pt) _)

/-- Zero chain-summand (`.inr spq`) queries in `liftMPrimToHybS0`. -/
theorem liftMPrimToHybS0_zero_inr {w ℓ nAns : ℕ} {Pt : Type} [BitCodec Pt] {α : Type}
    (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
        (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns))) (liftMPrimToHybS0 w ℓ X))
      (fun q => q matches .inr (.inl (.inr _))) 0 := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp [liftMPrimToHybS0]
  | query_bind q mx ih =>
      rcases q with u | (pq | sq)
      · change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns)))
            ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) (.inl u) :
                OracleComp (unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) (Fin (u + 1))) >>=
              fun v => liftMPrimToHybS0 w ℓ (mx v))) _ 0
        have hR : restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns)) (.inl u) =
            (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (HybS0 w ℓ Pt + SessGA ℓ)
              (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns))) (Sum.inl u)) :
              OracleComp _ (Fin (u + 1))) := rfl
        simp only [simulateQ_bind, simulateQ_spec_query, hR]
        exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp), fun v => by simpa using ih v⟩
      · change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns)))
            ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) (.inr (.inl (.inl ⟨pq⟩))) :
                OracleComp (unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) ((MPrimGA ℓ Pt).Range pq)) >>=
              fun a => liftMPrimToHybS0 w ℓ (mx a))) _ 0
        have hR : restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns)) (.inr (.inl (.inl ⟨pq⟩))) =
            Subtype.val <$> (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (HybS0 w ℓ Pt + SessGA ℓ)
              (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns))) (Sum.inr (Sum.inl (Sum.inl ⟨pq⟩)))) :
              OracleComp _ _) := rfl
        simp only [simulateQ_bind, simulateQ_spec_query, hR, map_eq_bind_pure_comp, bind_assoc]
        exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp), fun a => by simpa using ih a.1⟩
      · change IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns)))
            ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) (.inr (.inr sq)) :
                OracleComp (unifSpec + (HybS0 w ℓ Pt + SessGA ℓ)) ((SessGA ℓ).Range sq)) >>=
              fun a => liftMPrimToHybS0 w ℓ (mx a))) _ 0
        have hR : restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns)) (.inr (.inr sq)) =
            Subtype.val <$> (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (HybS0 w ℓ Pt + SessGA ℓ)
              (ansBudgetSum (hybS0CapBudget w ℓ) (fun _ => nAns))) (Sum.inr (Sum.inr sq))) :
              OracleComp _ _) := rfl
        simp only [simulateQ_bind, simulateQ_spec_query, hR, map_eq_bind_pure_comp, bind_assoc]
        exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (by simp), fun a => by simpa using ih a.1⟩

end HybridAmbientSpecs

/-! ## §4. Re-homed Flat `#67` Prefix Closer (`compiledHaltedPrefixFlatForNative_tight28_closed`) -/

section PrefixFlatCloser

private theorem guardPurePrefixRed2_pi_eq_lc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {J : Iface (atomicSig ℓ Pt) (_root_.unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) J
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool) :
    (guardPurePrefixRed2 S ℓ w Rp).π = Rp.π := rfl

private theorem liftPureRed2_pi_eq_lc {ℓ : ℕ} {Pt : Type} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (_root_.unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut ch rIn2 out) :
    (liftPureRed2 MP R).π = R.π := rfl

private theorem haltedPurePrefixRed2Guarded_pi_eq_lc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w : ℕ) (hw0 : 0 < w) (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).π = .opt .nat :=
  (guardPurePrefixRed2_pi_eq_lc S ℓ w
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k)).trans
    (liftPureRed2_pi_eq_lc MP
      (withCodec2Sat w
        (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
          ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
            b qStart qDR qInst).prefixRed k))))

private theorem reachTightGenFor_conj_short_lc {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {w nIO : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {b : QueryBudget} {qStart k qTot : ℕ}
    {Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool}
    {hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt} (hπ : Rp'.π = .opt .nat)
    {cInit cPre cRes cPost}
    (hI : HEq Rp'.init cInit) (hP : HEq Rp'.handlePre cPre)
    (hR : HEq Rp'.resume cRes) (hO : HEq Rp'.handlePost cPost)
    (hShort : PrefixRed2ShortKeysInvG S ℓ w b qStart A Rp' hσ)
    (hTight : GuardedPrefixReachTightOKFor S ℓ MP w nIO hw0 A b qStart k qTot
      cInit cPre cRes cPost) :
    let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
    PrefixReachTightGenFor S ℓ MP w nIO hw0 A qTot
      (fun m s => PrefixReach1Tight S ℓ nIO b qStart qTot k m s ∧ PrefixKeyKiAndShortInv nInst s)
      (fun t pv s => PrefixReachPTight S ℓ nIO b qStart qTot t pv s ∧ PrefixKeyKiAndShortInv nInst s)
      (fun m s => PrefixReach2Tight S ℓ nIO b qStart qTot m s ∧ PrefixKeyKiAndShortInv nInst s)
      cInit cPre cRes cPost := by
  cases Rp'; dsimp only at hσ hπ hI hP hR hO hShort ⊢
  subst hσ; subst hπ
  have eI := eq_of_heq hI; subst eI
  have eP := eq_of_heq hP; subst eP
  have eR := eq_of_heq hR; subst eR
  have eO := eq_of_heq hO; subst eO
  refine ⟨fun v hv => ⟨hTight.1 v hv, hShort.1 v hv⟩,
    fun m s hm h1 t ht v hv => ?_,
    fun m s hm h1 => ⟨hTight.2.2.1 m s hm h1.1, h1.2⟩,
    fun t pv s hp ht hP' y v hv =>
      ⟨hTight.2.2.2.1 t pv s hp ht hP'.1 y v hv, hShort.2.2.1 s pv y hP'.2 v hv⟩,
    fun m s hm h2 t ht v hv =>
      ⟨hTight.2.2.2.2 m s hm h2.1 t ht v hv, hShort.2.2.2 s _ h2.2 v hv⟩⟩
  have hT := hTight.2.1 m s hm h1.1 t ht v hv
  have hS := hShort.2.1 s _ h1.2 v hv
  rcases v with u | u <;> exact ⟨hT, hS⟩

private theorem fits6TightFor_of_phasesCompFitsWFor_lc {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {w nIO : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {b : QueryBudget} {qStart k qTot nInst : ℕ} {cInit cPre cCd cRes cPost cFin}
    (hFits : PrefixPhasesCompFitsWFor S ℓ w nIO hw0 MP A qTot
      (PrefixReach1Tight S ℓ nIO b qStart qTot k)
      (PrefixReachPTightEx S ℓ nIO b qStart qTot)
      (PrefixReach2Tight S ℓ nIO b qStart qTot)
      cInit cPre cCd cRes cPost cFin) :
    PrefixFits6TightFor S ℓ MP w nIO hw0 A qTot
      (fun m s => PrefixReach1Tight S ℓ nIO b qStart qTot k m s ∧ PrefixKeyKiAndShortInv nInst s)
      (fun t pv s => PrefixReachPTight S ℓ nIO b qStart qTot t pv s ∧ PrefixKeyKiAndShortInv nInst s)
      (fun m s => PrefixReach2Tight S ℓ nIO b qStart qTot m s ∧ PrefixKeyKiAndShortInv nInst s)
      cInit cPre cCd cRes cPost cFin :=
  ⟨hFits.1,
    fun m t s ht hm h1 => hFits.2.1 m t s ht hm h1.1,
    fun m s bOut hm h1 => hFits.2.2.1 m s bOut hm h1.1,
    fun t pv s y _ _ hP => hFits.2.2.2.1 pv s y ⟨⟨⟨t, hP.1.1.1⟩, hP.1.1.2⟩, hP.1.2⟩,
    fun m t s ht hm h2 => hFits.2.2.2.2.1 m t s ht hm h2.1,
    fun m s bOut y hm h2 => hFits.2.2.2.2.2 m s bOut y hm h2.1⟩

private theorem exactX_guardPurePrefixRed2_finish_le_lc {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w : ℕ}
    {J : Iface (atomicSig ℓ Pt) (_root_.unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    {A : AnsPred J} {E : ExtCode (atomicPureOps ℓ Pt)} {EC : ExtCodeC (atomicPureOps ℓ Pt) J}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) J
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp.σ = PrefixExecSigmaTy S ℓ Pt)
    {cFinG cFinS : Comp (atomicPureOps ℓ Pt) J [PrefixExecSigmaTy S ℓ Pt, .bool, .bool] .bool}
    (hG : HEq (guardPurePrefixRed2 S ℓ w Rp).finish cFinG)
    (hS : HEq Rp.finish cFinS)
    {ρ : Env [PrefixExecSigmaTy S ℓ Pt, .bool, .bool]} {B : ℕ}
    (h : exactX A E EC cFinS ρ ≤ B) :
    exactX A E EC cFinG ρ ≤ B := by
  cases Rp; dsimp only [guardPurePrefixRed2] at hσ hG hS ⊢
  subst hσ
  have eG := eq_of_heq hG; subst eG
  have eS := eq_of_heq hS; subst eS
  exact h

private def prefixTrackATightObligations_lc {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6) (hnMin : modelWireMin ≤ n)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    PrefixTrackATightObligations S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k :=
  let hw0 := hwPos hWin
  let nIO := sessionIOBound ℓ qep n
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
  let H := prefixHeadroom_of_hyps S ℓ qep w n hS hWin b qStart qs hPtW hW
  let hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ nIO :=
    le_trans (by omega : 18 * ℓ + 2 ^ 26 ≤ 18 * ℓ + 2 ^ 28 + 2 ^ 23) H.hnIO_18
  let hReachT :=
    (prefixReachTight_reach_ok S ℓ MP qep w n nIO hS hWin b qStart qs k hPtW hW hℓ
      hcap8ℓ H.hnIO_fit (A := qcs.A) (fun _ _ _ _ h => h)).1
  let hShort :=
    haltedPurePrefixRed2Guarded_phases_pres_shortKeys S ℓ MP qep w hw0 b qStart qDR qInst k qcs.A
  let hFitsT :=
    tight_bundle_qcs S ℓ MP qep w n hS hWin hLaw hPtW hP hSpqr b qStart qs k hW hℓ
  { Reach1 := fun m s =>
      PrefixReach1Tight S ℓ nIO b qStart qTot k m s ∧ PrefixKeyKiAndShortInv nInst s
    ReachP := fun t pv s =>
      PrefixReachPTight S ℓ nIO b qStart qTot t pv s ∧ PrefixKeyKiAndShortInv nInst s
    Reach2 := fun m s =>
      PrefixReach2Tight S ℓ nIO b qStart qTot m s ∧ PrefixKeyKiAndShortInv nInst s
    B_orig := 22000
    cXF := 2000
    props :=
      { hR1_canon := fun _ _ h => h.1.1
        hRP_canon := fun _ _ _ h => h.1.1
        hR2_canon := fun _ _ h => h.1.1
        hBudget := by decide
        reach_ok := reachTightGenFor_conj_short_lc
          (haltedPurePrefixRed2Guarded_pi_eq_lc S ℓ MP qep w hw0 b qStart qDR qInst k)
          HEq.rfl HEq.rfl HEq.rfl HEq.rfl hShort hReachT
        fits := fits6TightFor_of_phasesCompFitsWFor_lc hFitsT
        exactX_fin_le := fun m s bOut y hm h2 =>
          exactX_guardPurePrefixRed2_finish_le_lc
            (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k)
            (haltedPurePrefixRed2Sat_sigma_eq S ℓ MP qep w hw0 b qStart qDR qInst k)
            HEq.rfl HEq.rfl
            (prefix_XF_reach2_trackAInv_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hnMin
              b qStart qs k m s bOut y hm ⟨h2.1.1.1, ⟨h2.1.1.2, h2.2.2⟩⟩)
        exactX_pre_online_le := fun m t s ht hk0 hm h1 =>
          guarded_XS1_online_trackA_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hℓ
            b qStart qs k hW m t s ht hk0 hm ⟨h1.1.1.1, ⟨h1.1.1.2.1, h1.2.2⟩, h1.1.1.2.2⟩
        exactX_post_online_le := fun m t s ht hk0 hm h2 =>
          guarded_XS2_online_trackA_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hℓ
            b qStart qs k hW m t s ht hk0 hm ⟨h2.1.1.1, ⟨h2.1.1.2, h2.2.2⟩⟩ } }

/-- Unconditional flat-link `#67` B2b native prefix closer (re-homed from
`ModelTightAdviceClosed`, zero legacy linker imports). -/
theorem compiledHaltedPrefixFlatForNative_tight28_closed {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    CompiledHaltedPrefixFlatForNative (Pt := Pt) S ℓ :=
  compiledHaltedPrefixFlatForNative_of_trackATight S ℓ
    (fun hLaw hPtW hS P C K qep decT encT Dh encPt _δ_dh hP hSpqr hSess b qStart qs _hqs
        w n hWin hnMin hW k _hk =>
      prefixTrackATightObligations_lc S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin
        hLaw hPtW hP hSpqr hS hSess.plain_bound hnMin b qStart qs k hW)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨le_rfl, le_rfl⟩)
    (fun hLaw hPtW _hS P C K qep decT encT Dh encPt _δ_dh hP hSpqr _hSess b qStart qs
        w n hWin hW k hk xP xO xF a₁ b₁ a₂ b₂ =>
      let h := haltedPrefixGuarded_raw_len_and_descBits (Pt := Pt) S ℓ P C K qep decT encT Dh encPt
        hLaw hPtW hP hSpqr b qStart qs w n hWin hW k hk xP xO xF a₁ b₁ a₂ b₂
      ⟨h.2.2.2.1, h.2.1, h.2.2.2.2⟩)

end PrefixFlatCloser

/-! ## §5. End-to-End Smoke Verification -/

section SmokeChecks

/-- Smoke check exercising `hybImpl`, `hybAmbEnv_adv`, `hybCoinTopEnv`, and `KindChainWithin`
definitional compatibility with `HaltedCompNativeChain`. -/
theorem legacyCompat_kindChain_defeq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO qFuel cnt0 cnt1 S_R T_R c_R W_R : ℕ) (R : OracleRAMTransducer) :
    KindChainWithin (Pt := Pt) S ℓ w nIO qFuel cnt0 cnt1 S_R T_R c_R W_R R =
      Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.KindChainWithin
        (Pt := Pt) S ℓ w nIO qFuel cnt0 cnt1 S_R T_R c_R W_R R := rfl

theorem legacyCompat_hybImpl_smoke {w ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (MP : ModelPrimBundle ℓ Pt)
    (pq₀ : primSpec.Domain) :
    hybImpl (w := w) MP (.inl ⟨.inl pq₀⟩) = primImpl MP.P pq₀ := rfl

end SmokeChecks

end Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat
