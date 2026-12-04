/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Composition
-- proof-setup: allow-public-import (CompiledHaltedKindWitnessBundle in exported witness signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed
-- proof-setup: allow-public-import (PrefixGuardedStaticClosedCert in exported witness signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose
-- proof-setup: allow-public-import (PrefixWordsSlackClosedCert in exported witness signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose
-- proof-setup: allow-public-import (SessLeafMPrimBoundB in exported sessLeafMPrimBoundB_closed signature)
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink
-- proof-setup: allow-public-import (CompiledHaltedPrefixWordsForNative in exported signature)
public import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExecSlack
-- proof-setup: allow-public-import (Form1KeyIndForAbstract / UnboundedSide in exported witness signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXOnline
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXShortKeys
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HeadlineCloseReduced
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.ModelTightAdviceClosed
import Computational.Proofs.WordRAM.Form1.Composition.ShcrMPrimExec
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInst
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed
import Computational.Proofs.WordRAM.Session.SessionHeadlineClosed

/-!
# Unconditional Zero-Hypothesis Multi-Session Model Composition Headline Closer (Lemma 3)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` option raises, `0` edits to
`Computational/Specifications/` or `Computational/Theorems/`).

Combines:
1. **`HaltedPrefixReachSOKDClose` (`TightAPI`, unconditional ZERO-`h8Q` across all `64 ≤ w ≤ 192`)**:
   `prefixReachTight_reach_ok` and `tight_bundle_qcs` on `(PrefixReach1Tight, PrefixReachPTight,
   PrefixReach2Tight)`,
2. **`HaltedPrefixDynXShortKeys` + `HaltedPrefixDynXOnline`**:
   `haltedPurePrefixRed2Guarded_phases_pres_shortKeys`, `prefix_XF_reach2_trackAInv_le`
   (`cXF = 2000`), `guarded_XS1_online_trackA_le` (`B_orig = 22000`), and
   `guarded_XS2_online_trackA_le` (`B_orig = 22000`),
3. **`HaltedPrefixWordsClose`**: `compiledHaltedPrefixWordsForNative_of_trackATight` (`#67` B2b
   word-slack transducer at `54,610 ≤ 65,536`, `0` `ramWireMax` / `0` `h8Q` caps),
4. **`SessionHeadlineClosed`**: unconditional `0`-hypothesis `sessLeafMPrimBoundB_closed` (`#61` +
   `#22` + `#67` `HaltedPrefixPrologueSub` slacked spine),
5. **`HaltedKindP6Closed`**: unconditional `0`-hypothesis `#66` `advKMPrimLinkBSlack_closed`, and
6. **`CanonKiHeadlineClosed` + `ShcrMPrimExec`**: unconditional `0`-hypothesis Lemma 1a
   `form1KeyIndForAbstract_closed` (`keyIndAdviceBudget = 2 ^ 35`) and
   `keyIndMPrimTransducerLinksSlack`

to export **zero-hypothesis** closures for `#67` (`COMP-SESS-1`) and Lemma 3 (`ModelSecureAbstract`):
- `compiledHaltedPrefixWordsForNative_closed` (`CompiledHaltedPrefixWordsForNative modelAdviceBudget S ℓ`)
- `sessLeafMPrimBoundB_closed` (`SessLeafMPrimBoundB modelAdviceBudget sessionAdviceBudget S ℓ`)
- `modelSecureAbstract_closed` (`ModelSecureAbstract (Pt := Pt) S ℓ`, Check-9 AST-exact match)
- `modelSecureAbstractAt_58_35_60_closed` (`ModelSecureAbstractAt (Pt := Pt) (2 ^ 58) (2 ^ 35) (2 ^ 60) S ℓ`)
- `modelSecureAbstract_x25519_closed` (`ModelSecureAbstract (Pt := X25519Pt) S ℓ`)
- `modelHeadlineClosed_witness_regimeA_w64_lmax` & `modelHeadlineClosed_witness_regimeB_w192_n130_lmax`
  (closed `0`-binder ground `X25519Pt` witnesses at `ℓ = 999999`, including `n = 2 ^ 130 > ramWireMax`).
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open _root_.ReductionDsl (Comp Env GameCodec Iface TwoStageCostedReduction Ty atomicE2EOps
  atomicPureOps atomicSig prefixCtxT)
open MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow ramWireMax)
open SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded keyIndAdviceBudget)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (ModelSecureAbstract ModelSecureAbstractAt SessionGroupAndKemOK
  modelAdviceBudget modelKeyIndPrimAdviceBudget sessionAdviceBudget sessionIOBound)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind
  modelWireMin)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
  (modelSecureAbstractAt_flat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed
  (CompiledHaltedKindWitnessBundle advKMPrimLinkBSlack_closed
   compiledHaltedKind_witness_regimeA_lmax compiledHaltedKind_witness_regimeB_lmax)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXOnline
  (guarded_XS1_online_trackA_le guarded_XS2_online_trackA_le prefix_XF_reach2_trackAInv_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXShortKeys
  (PrefixKeyKiAndShortInv PrefixRed2ShortKeysInvG
   haltedPurePrefixRed2Guarded_phases_pres_shortKeys)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose
  (PrefixGuardedStaticClosedCert haltedPrefixGuardedClose_witness_regimeA_lmax
   haltedPrefixGuardedClose_witness_regimeB_lmax)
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
  (PrefixFits6TightFor PrefixReachTightGenFor PrefixTrackATightObligations
   PrefixWordsSlackClosedCert compiledHaltedPrefixWordsForNative_of_trackATight
   haltedPrefixWordsClose_witness_regimeA_lmax haltedPrefixWordsClose_witness_regimeB_lmax)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
  (prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.HeadlineCloseReduced
  (headlineCloseReduced_regimeA_w64_n20_witness headlineCloseReduced_regimeB_w192_n130_witness)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn liftPureRed2
  prefixLiftIface)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (SessLeafMPrimBoundB)
open Computational.Proofs.WordRAM.Form1.Composition.ModelTightAdviceClosed
  (advKMPrimLinkBSlackSharedRoPureAt_tight28_closed)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessExecSlack
  (CompiledHaltedPrefixWordsForNative)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInst (flatLink_model_clause2_keyInd)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst
  (model_sessLeafMPrimBoundFlat_tight33_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Form1KeyIndForAbstract
  UnboundedSide)

namespace Computational.Proofs.WordRAM.Form1.Composition.ModelHeadlineClosed

/-! ## §1. Unconditional Zero-`h8Q` `#67` Track-A Closer (`CompiledHaltedPrefixWordsForNative`) -/

private theorem guardPurePrefixRed2_pi_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {J : Iface (atomicSig ℓ Pt) (_root_.unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) J
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool) :
    (guardPurePrefixRed2 S ℓ w Rp).π = Rp.π := rfl

private theorem liftPureRed2_pi_eq {ℓ : ℕ} {Pt : Type} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (_root_.unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut ch rIn2 out) :
    (liftPureRed2 MP R).π = R.π := rfl

private theorem haltedPurePrefixRed2Guarded_pi_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w : ℕ) (hw0 : 0 < w) (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).π = .opt .nat :=
  (guardPurePrefixRed2_pi_eq S ℓ w
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k)).trans
    (liftPureRed2_pi_eq MP
      (withCodec2Sat w
        (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
          ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
            b qStart qDR qInst).prefixRed k))))

private theorem reachTightGenFor_conj_short_rp {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {w nIO : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {b : QueryBudget} {qStart k qTot : ℕ}
    {Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool}
    {hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt}
    (hπ : Rp'.π = .opt .nat)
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
  rcases v with u | u
  · exact ⟨hT, hS⟩
  · exact ⟨hT, hS⟩

private theorem fits6TightFor_of_phasesCompFitsWFor {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {w nIO : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {b : QueryBudget} {qStart k qTot nInst : ℕ}
    {cInit cPre cCd cRes cPost cFin}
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

private theorem exactX_guardPurePrefixRed2_finish_le {Pt : Type} [BitCodec Pt]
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

private def prefixTrackATightObligations_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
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
        reach_ok := reachTightGenFor_conj_short_rp
          (haltedPurePrefixRed2Guarded_pi_eq S ℓ MP qep w hw0 b qStart qDR qInst k)
          HEq.rfl HEq.rfl HEq.rfl HEq.rfl hShort hReachT
        fits := fits6TightFor_of_phasesCompFitsWFor hFitsT
        exactX_fin_le := fun m s bOut y hm h2 =>
          exactX_guardPurePrefixRed2_finish_le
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

/-- **Unconditional `0`-hypothesis `#67` B2b native prefix-words closer** (legacy `2 ^ 58` cap)
across all `RAMWordWindow w` (`64 ≤ w ≤ 192`, zero `ramWireMax`, zero `h8Q`). -/
theorem compiledHaltedPrefixWordsForNative_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    CompiledHaltedPrefixWordsForNative (Pt := Pt) (2 ^ 58) S ℓ :=
  compiledHaltedPrefixWordsForNative_of_trackATight S ℓ
    (fun hLaw hPtW hS P C K qep decT encT Dh encPt _δ_dh hP hSpqr hSess b qStart qs _hqs
        w n hWin hnMin hW k _hk =>
      prefixTrackATightObligations_closed S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin
        hLaw hPtW hP hSpqr hS hSess.plain_bound hnMin b qStart qs k hW)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨le_rfl, le_rfl⟩)

/-! ## §2. Unconditional Zero-Hypothesis Lemma 3 (`ModelSecureAbstract`, `0` Open Hypotheses) -/

/-- **Unconditional `0`-hypothesis `#67 COMP-SESS-1` `SessLeafMPrimBoundB` closer** (legacy
`(2 ^ 58, 2 ^ 60)` cap) combining `compiledHaltedPrefixWordsForNative_closed` with
`SessionHeadlineClosed.sessLeafMPrimBoundB_closed`. -/
theorem sessLeafMPrimBoundB_closed {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    SessLeafMPrimBoundB (Pt := Pt) (2 ^ 58) (2 ^ 60) S ℓ :=
  Computational.Proofs.WordRAM.Session.SessionHeadlineClosed.sessLeafMPrimBoundB_closed
    (2 ^ 58) S ℓ (compiledHaltedPrefixWordsForNative_closed S ℓ)

/-- **Unconditional top-level Multi-Session Model Composition Lemma 3
(`ModelSecureAbstract (Pt := Pt) S ℓ`, flat exponent `1` at `(2 ^ 28, 2 ^ 31, 2 ^ 33)` =
`32 MiB / 256 MiB / 1 GiB`, `0` open hypotheses; Check-9 AST-exact match against
`Computational/Specifications/Composition/HeadlineAbstract.lean`).** -/
theorem modelSecureAbstract_closed {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    ModelSecureAbstract (Pt := Pt) S ℓ :=
  modelSecureAbstractAt_flat modelAdviceBudget modelKeyIndPrimAdviceBudget sessionAdviceBudget S ℓ
    (advKMPrimLinkBSlackSharedRoPureAt_tight28_closed S ℓ)
    (flatLink_model_clause2_keyInd S ℓ)
    (model_sessLeafMPrimBoundFlat_tight33_closed S ℓ)

/-- Proof alias for `CryptoVerification.E2E.model_secure_abstract` in
`Computational/Theorems/Lemmas.lean`. -/
theorem model_secure_abstract_proof {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    ModelSecureAbstract (Pt := Pt) S ℓ :=
  modelSecureAbstract_closed S ℓ

/-- **Unconditional Lemma 3 at explicit tight advice budgets `(2 ^ 28, 2 ^ 31, 2 ^ 33)`
(`ModelSecureAbstractAt`).** -/
theorem modelSecureAbstractAt_28_31_33_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    ModelSecureAbstractAt (Pt := Pt) (2 ^ 28) (2 ^ 31) (2 ^ 33) S ℓ :=
  modelSecureAbstract_closed S ℓ

/-- **Unconditional concrete `X25519Pt` Lemma 3 (`ModelSecureAbstract (Pt := X25519Pt) S ℓ`).** -/
theorem modelSecureAbstract_x25519_closed (S : Setup) (ℓ : ℕ) :
    ModelSecureAbstract (Pt := X25519Pt) S ℓ :=
  modelSecureAbstract_closed S ℓ

/-! ## §3. Closed `0`-Binder Ground `X25519Pt` `ℓ = 999999` Regime A (`w = 64, n = 2 ^ 20`) & `ramWireMax`-Free Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

/-- **Closed `0`-binder ground `X25519Pt` Regime A (`w = 64, n = 2 ^ 20, ℓ = 999999`) witness**
combining unconditional flat Lemma 3 (`ModelSecureAbstract` at `(2 ^ 28, 2 ^ 31, 2 ^ 33)`),
unconditional `#67`, L1a, `#66`, and `#67` static & word-slack certificates. -/
theorem modelHeadlineClosed_witness_regimeA_w64_lmax :
    let S0 : Setup :=
      { N_id := 1, N_recv := 1, N_opk := 1, N_no_opk := 1, N_send_opk := 1, N_send_no_opk := 1 }
    let b0 : QueryBudget := { q_ro := 1, q_roRoot := 0, q_total := 1, q_on := 1 }
    let S67 : Setup :=
      { N_id := 16, N_recv := 4, N_opk := 4, N_no_opk := 4, N_send_opk := 4, N_send_no_opk := 4 }
    let b67 : QueryBudget := { q_ro := 8, q_roRoot := 8, q_total := 16, q_on := 16 }
    ModelSecureAbstract (Pt := X25519Pt) S67 999999 ∧
    CompiledHaltedPrefixWordsForNative (Pt := X25519Pt) (2 ^ 58) S67 999999 ∧
    SessLeafMPrimBoundB (Pt := X25519Pt) (2 ^ 58) (2 ^ 60) S67 999999 ∧
    Form1KeyIndForAbstract (2 ^ 35) S0 ∧
    UnboundedSide S0 b0 64 (2 ^ 20) ∧
    CompiledHaltedKindWitnessBundle 999999 64 (2 ^ 20) ∧
    PrefixGuardedStaticClosedCert S67 999999 (adapterBaseMP 999999 : ModelPrimArgs 999999 X25519Pt)
      64 64 (2 ^ 20) ⟨by decide, by decide⟩ b67 4 (fun _ => 4) 2 ∧
    PrefixWordsSlackClosedCert S67 999999 (adapterBaseMP 999999 : ModelPrimArgs 999999 X25519Pt)
      64 64 (2 ^ 20) ⟨by decide, by decide⟩ b67 4 (fun _ => 4) 2 :=
  ⟨modelSecureAbstract_x25519_closed _ 999999,
    compiledHaltedPrefixWordsForNative_closed _ 999999,
    sessLeafMPrimBoundB_closed _ 999999,
    headlineCloseReduced_regimeA_w64_n20_witness.1,
    headlineCloseReduced_regimeA_w64_n20_witness.2.1,
    compiledHaltedKind_witness_regimeA_lmax,
    haltedPrefixGuardedClose_witness_regimeA_lmax.2.2,
    haltedPrefixWordsClose_witness_regimeA_lmax.2.2⟩

/-- **Closed `0`-binder ground `X25519Pt` `ramWireMax`-free Regime B (`w = 192, n = 2 ^ 130 >
ramWireMax, ℓ = 999999`) witness** combining unconditional flat Lemma 3 (`ModelSecureAbstract` at
`(2 ^ 28, 2 ^ 31, 2 ^ 33)`), unconditional `#67`, L1a, `#66`, and `#67` static & word-slack
certificates with zero `ramWireMax` or `h8Q` caps. -/
theorem modelHeadlineClosed_witness_regimeB_w192_n130_lmax :
    let S0 : Setup :=
      { N_id := 1, N_recv := 1, N_opk := 1, N_no_opk := 1, N_send_opk := 1, N_send_no_opk := 1 }
    let b0 : QueryBudget := { q_ro := 1, q_roRoot := 0, q_total := 2 ^ 40, q_on := 1 }
    let S67 : Setup :=
      { N_id := 16, N_recv := 4, N_opk := 4, N_no_opk := 4, N_send_opk := 4, N_send_no_opk := 4 }
    let b67 : QueryBudget := { q_ro := 64, q_roRoot := 64, q_total := 256, q_on := 256 }
    ramWireMax < 2 ^ 130 ∧
    ModelSecureAbstract (Pt := X25519Pt) S67 999999 ∧
    CompiledHaltedPrefixWordsForNative (Pt := X25519Pt) (2 ^ 58) S67 999999 ∧
    SessLeafMPrimBoundB (Pt := X25519Pt) (2 ^ 58) (2 ^ 60) S67 999999 ∧
    Form1KeyIndForAbstract (2 ^ 35) S0 ∧
    UnboundedSide S0 b0 192 (2 ^ 20) ∧
    CompiledHaltedKindWitnessBundle 999999 192 (2 ^ 130) ∧
    PrefixGuardedStaticClosedCert S67 999999 (adapterBaseMP 999999 : ModelPrimArgs 999999 X25519Pt)
      (2 ^ 30) 192 (2 ^ 130) ⟨by decide, by decide⟩ b67 8 (fun _ => 16) 2 ∧
    PrefixWordsSlackClosedCert S67 999999 (adapterBaseMP 999999 : ModelPrimArgs 999999 X25519Pt)
      (2 ^ 30) 192 (2 ^ 130) ⟨by decide, by decide⟩ b67 8 (fun _ => 16) 2 :=
  ⟨by unfold ramWireMax; decide,
    modelSecureAbstract_x25519_closed _ 999999,
    compiledHaltedPrefixWordsForNative_closed _ 999999,
    sessLeafMPrimBoundB_closed _ 999999,
    headlineCloseReduced_regimeB_w192_n130_witness.1,
    headlineCloseReduced_regimeB_w192_n130_witness.2.1,
    compiledHaltedKind_witness_regimeB_lmax,
    haltedPrefixGuardedClose_witness_regimeB_lmax.2.2,
    haltedPrefixWordsClose_witness_regimeB_lmax.2.2⟩

end Computational.Proofs.WordRAM.Form1.Composition.ModelHeadlineClosed
