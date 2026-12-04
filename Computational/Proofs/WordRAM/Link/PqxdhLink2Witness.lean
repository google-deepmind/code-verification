/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import
import Computational.Specifications.Pqxdh.Security.NativeCodecs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Link.TransducerLink2Exec
import Computational.Proofs.WordRAM.Link.TransducerLink2Coupling

/-!
# Concrete Two-Stage PQXDH Native Transducer Linkers (`PqxdhLink2Witness`)

Untrusted, proofs only (`0` `ReductionDsl` imports). Instantiates the generic 2-stage linked native
word-RAM programs `(linkProg1, linkProg2)` from `TransducerLink2` for the three 2-stage PQXDH arms
of Lemma 1 (`KeyIndTransducerLinks.shcr_link`, `AuthTransducerLinks.shcr_link`, and
`AuthTransducerLinks.cpa_link`):

1. **Concrete native 2-stage adversaries (`mkShcrNat`, `mkCpaNat`, §1):**
   * `State := RAMSnapshot (linkRegs R.r (r_A + 2))` (`enc := id`), executing `linkProg1` in Stage 1
     and `linkProg2` in Stage 2 at `T₁ = T_H`, `T₂ = T_H` (`T₁ + T₂ ≤ 2 * T_H = twoStageTimeH T_H`).
   * `mkCpaNat` applies `clampCpa n` (`m_i.take (n / 9)`) on `choose`, unconditionally discharging
     the unrestricted `support A.choose` plaintext cap (`9 * |m_i| ≤ n`) of `AeadCpaNativeRAMWithin`,
     while coinciding with the unclamped `evalRAMPhase` output along all `supportAnsAt primAnsBudget`
     runs via `RAMStage1ChainHaltsByKind ... (cpaChOK n)` (`clampCpa_eq_self`).
2. **Unconditional syntactic `Bounded` & `support A.choose` proofs (§2):**
   * `mkShcrNat_bounded` and `mkCpaNat_bounded` discharge `KemShCrAdv.Bounded` and
     `AeadIndCpaAdv.Bounded` (including **all** snapshots `st : RAMSnapshot _`) unconditionally from
     `isQueryBoundP_linkProg1` and `isQueryBoundP_linkProg2`.
   * `mkCpaNat_support_choose` proves `∀ x ∈ support cpaNat.choose, 9 * |m₀| ≤ n ∧ 9 * |m₁| ≤ n`
     unconditionally.
3. **Unconditional `r_A`-unbounded `ramProgramBits` bound (`linkProg12_ramProgramBits_le_gen`, §3):**
   * Drops `r_A < 2 ^ w` and `(linkProg1/2).length < 2 ^ w`, proving
     `ramProgramBits (linkProg1 ...) + ramProgramBits (linkProg2 ...) + |dChBits| + |dOutBits| ≤
     1024 * ramProgramBits p_A + 250 * R.descBits + 2 ^ 20 ≤ pqxdhDescH D_red D_A` from
     `R.r < 2 ^ 45` and `R.descBits ≤ 2 ^ 40` (`D_red ≤ 2 ^ 48`, satisfied by `keyIndAdviceBudget =
     2 ^ 42` and `authAdviceBudget = 2 ^ 45`).
4. **Proto-1b-safe atomic machine-step correspondence (`Link2ExecSound`) & Lemma-1 arm bridges (§4):**
   * Isolates the mechanical 18-segment step-execution correspondence of `(linkProg1, linkProg2)`
     into a single, Proto-1b-safe predicate `Link2ExecSound` (with explicit satisfiability witness),
     and derives `keyInd_shcr_link_of_exec`, `auth_shcr_link_of_exec`, `auth_cpa_link_of_exec`, and
     combined `keyIndTransducerLinks_of_oneStage` / `authTransducerLinks_of_oneStage`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.PqxdhLink2Witness

open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameAdvRAMWithin GameWireCodec
  LawfulBitCodec OracleRAMTransducer RAMCfg RAMInstr RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMTransducerMid RAMWidthOK RAMWordWindow ShortAnsAt
  TargetRAMWithin2 TwoStageRAMTransducer TwoStageWireSpec capDec capImpl capQ capQ₀ decodeOrDefault
  eqOnAnsAt evalOracleRAM evalRAMPhase linkOverhead natFieldBits natToBits nativeWire packBits
  ramComposeD ramInstrBits ramLinkFactor ramLoad ramProgramBits ramQueryIOK ramRunHaltsAt
  ramRunPhase ramRunWithin ramStepWithin ramTime ramTime0 ramTimeK ramWireMax restrictAnsAt
  specAnsAt supportAnsAt unifBridge wordsFor)
open _root_.SignalPqxdh (AeadIndCpa AeadIndCpaAdv AuthAdversary AuthResponse BoundedAdv Bytes
  CryptoWellFormedPrimitivesδ GapDhWithSign GapDhWithSignAdv GapSigEufCma GapSigEufCmaAdv KemShCr
  KemShCrAdv KeyIndAdversary KeyIndResponse PrfChainKey PrfCkAdv PrfHmac PrfHmacAdv PrfMsgKeys
  PrfMsgKeysAdv PrimBaseSpec Primitives QueryBudget Setup aeadIndCpaExp authSpec gdhPrimQueryBudget
  gdhQueryBudget isPrimQuery₀ kemShCrExp keyIndSpec kyberCtLen kyberPkLen primBaseImpl primImpl
  primQueryBudget primSpec sampleCoins32 sampleKemKeyGen sampleMessageKeys80)
open _root_.SignalPqxdh.Security (authGdhQueryBudget authKindCounts authQueryKind
  keyIndKindCounts keyIndQueryKind stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame ckAdvOf ckWire cpaAdvOf cpaWire gdhAdvOf gdhWire
  intAdvOf intWire keyIndGame mkAdvOf mkWire pqxdhRAMTime pqxdhRAMTimeSplit shcrAdvOf shcrWire
  sigAdvOf sigWire)
open _root_.SignalPqxdh.Security.Abstract (AeadCpaNativeRAMWithin GapDhNativeRAMWithin
  GapSigNativeRAMWithin KemShCrNativeRAMWithin PrfCkNativeRAMWithin PrfHmacNativeRAMWithin
  PrfMsgKeysNativeRAMWithin SetupFits32 SpqrOutBounded authAdviceBudget authWireMin
  keyIndAdviceBudget pqxdhAddrBudget pqxdhDescH pqxdhTimeH primAnsBudget ramWireMin)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (aeadEnc_byte_len_le encode_bytes_len
  encode_option_some_len encode_prod_len primImpl_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_authQuery lawful_keyIndQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded AuthAdvOK
  CkInHonest CpaIn₂Honest GdhInHonest IntAnsHonest KeyIndAdvOK MkAnsHonest PrimAnsHonest
  RAMRed2ForAbstract RAMRedForAbstract RAMStage1ChainHaltsByKind ShcrIn₁Honest ShcrIn₂Honest
  SigDdhAnsHonest SigInHonest UnitInHonest authBoundedAdv_advGameBounded authNIO cpaChOK
  gdhChalPreds intChalPreds isQueryBoundP_mono_pred keyIndBoundedAdv_advGameBounded keyIndNIO
  mkChalPreds pqChalAnsBudget pqPrimAnsBudget primChalPreds sigChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge (AuthTransducerLinks ExtGameAdvRAM
  KeyIndTransducerLinks twoStageTimeH)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred ramExec ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ModeSpec clsPredOne linkRegs
  modeNumClasses modeSpec_one)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AnswersFitAt CoupPure Link2Params
  allQueriesShortUnderAt_of_answersFitAt coupPure_simulateQ_of_ansAt isQueryBoundP_linkProg1
  isQueryBoundP_linkProg2 linkProg1 linkProg12_ramProgramBits_le linkProg2)
open Computational.Proofs.WordRAM.Link.TransducerLink2Exec (PrimLink2Layout PrimStepBudget
  clampGameAns clampGameAns_advGameBounded clampGameAns_eqOnAnsAt clampGameAns_isQueryBoundP
  mkPrimLink2Layout mkPrimStepBudget primLink2Params)
open Computational.Proofs.WordRAM.Link.TransducerLink2Coupling (MidHonestRel MidRel Stage1ExitRel
  Stage2ExitRel TwoStageNativeWire eval1Kernel_honest_coup eval2Kernel_honest_eq
  link12_haltsStepAt simulateQ_unifBridge stage1_exec_coup stage2_exec_coup)

/-! ## 1. Concrete 2-stage native word-RAM adversaries (`mkShcrNat` & `mkCpaNat`) -/

/-- Truncate AEAD Stage-1 challenge plaintexts `(m₀, m₁)` to `≤ n / 9` bytes (`9 * |m_i| ≤ n`). -/
@[expose] def clampCpa (n : ℕ) (ch : Bytes × Bytes × Bytes) : Bytes × Bytes × Bytes :=
  (ch.1, ch.2.1.take (n / 9), ch.2.2.take (n / 9))

theorem clampCpa_cpaChOK (n : ℕ) (ch : Bytes × Bytes × Bytes) : cpaChOK n (clampCpa n ch) := by
  have h1 := List.length_take_le (n / 9) ch.2.1; have h2 := List.length_take_le (n / 9) ch.2.2
  exact ⟨by dsimp [clampCpa]; omega, by dsimp [clampCpa]; omega⟩

theorem clampCpa_eq_self {n : ℕ} {ch : Bytes × Bytes × Bytes} (h : cpaChOK n ch) : clampCpa n ch = ch := by
  rcases ch with ⟨ad, m0, m1⟩; unfold cpaChOK at h; dsimp only at h
  simp only [clampCpa, List.take_of_length_le (show m0.length ≤ n / 9 by omega), List.take_of_length_le (show m1.length ≤ n / 9 by omega)]

/-- `Link2Params` configuration for single-oracle `primSpec` 2-stage games (`KemShCr`, `AeadIndCpa`):
`p_A` runs in bank 0 (`< 2 ^ (w - 4)`), `R` relocates into bank 1 (`bankBase = 2 ^ (w - 4)`), and
in-RAM query capping uses `CapMode.one` at `q_prim`. -/
@[expose] def mkPrimLink2Params (w n nIO qFuel q_prim : ℕ)
    (dAOut : Bool) (dAnsBits dChBits dOutBits : List Bool) : Link2Params where
  w := w
  addrBound := 2 ^ (w - 4)
  bankSize := 2 ^ (w - 4)
  n := n
  nAns := n
  nIO := nIO
  qFuel₁ := qFuel
  qFuel₂ := qFuel
  dAOut := dAOut
  dAnsBits := dAnsBits
  dChBits := dChBits
  dOutBits := dOutBits
  mode₁ := .one
  mode₂ := .one
  caps₁ := ![q_prim, 0, 0, 0]
  caps₂ := ![q_prim, 0, 0, 0]

/-- Stage-1 native word-RAM computation (`State := RAMSnapshot (linkRegs R.r (r_A + 2))`). -/
@[expose] def linkChooseW {ι : Type} {W : OracleSpec ι} {In₁ Ch : Type}
    [BitCodec In₁] [BitCodec Ch] [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (P_lk : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A)
    (dCh : Ch) (T₁ : ℕ) (x₁ : In₁) :
    OracleComp (unifSpec + W) (Ch × RAMSnapshot (linkRegs R.r (r_A + 2))) :=
  (fun o => (decodeOrDefault dCh o.1, o.2)) <$>
    evalRAMPhase (spec := W) P_lk.w RAMMacros.none (linkProg1 P_lk R p_A) T₁
      (RAMSnapshot.empty (linkRegs R.r (r_A + 2))) (BitCodec.encode x₁)

/-- Stage-2 native word-RAM computation resuming from `st : RAMSnapshot (linkRegs R.r (r_A + 2))`. -/
@[expose] def linkFindW {ι : Type} {W : OracleSpec ι} {In₂ Out : Type}
    [BitCodec In₂] [BitCodec Out] [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (P_lk : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A)
    (dOut : Out) (T₂ : ℕ) (st : RAMSnapshot (linkRegs R.r (r_A + 2))) (x₂ : In₂) :
    OracleComp (unifSpec + W) Out :=
  (fun o => decodeOrDefault dOut o.1) <$>
    evalRAMPhase (spec := W) P_lk.w RAMMacros.none (linkProg2 P_lk R p_A) T₂ st
      (BitCodec.encode x₂)

/-- Concrete native 2-stage `KemShCrAdv` built from `(linkProg1 P_lk R p_A, linkProg2 P_lk R p_A)`. -/
@[expose] def mkShcrNat (P_lk : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A) (T_H q_prim : ℕ) : KemShCrAdv where
  State := RAMSnapshot (linkRegs R.r (r_A + 2))
  choosePk pk sk := linkChooseW (W := primSpec) P_lk R p_A ([] : Bytes) T_H (pk, sk)
  findCollision st ss ct := linkFindW (W := primSpec) P_lk R p_A ([] : Bytes) T_H st (ss, ct)
  q_prim := q_prim

/-- Clamped Stage-1 `OracleComp` witness for `AeadCpaNativeRAMWithin`. -/
@[expose] def linkChooseWCpa (P_lk : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A) (n T_H : ℕ) (_ : Unit) :
    OracleComp (unifSpec + primSpec)
      ((Bytes × Bytes × Bytes) × RAMSnapshot (linkRegs R.r (r_A + 2))) :=
  (fun cs => (clampCpa n cs.1, cs.2)) <$>
    linkChooseW (W := primSpec) P_lk R p_A (([] : Bytes), ([] : Bytes), ([] : Bytes)) T_H ()

/-- Concrete native 2-stage `AeadIndCpaAdv` built from `(linkProg1, linkProg2)` + `clampCpa n`. -/
@[expose] def mkCpaNat (P_lk : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A) (n T_H q_prim : ℕ) : AeadIndCpaAdv where
  State := RAMSnapshot (linkRegs R.r (r_A + 2))
  choose := (fun cs => (cs.1.1, cs.1.2.1, cs.1.2.2, cs.2)) <$>
    linkChooseWCpa P_lk R p_A n T_H ()
  dist st c? := linkFindW (W := primSpec) P_lk R p_A false T_H st c?
  q_prim := q_prim

/-! ## 2. Unconditional syntactic `Bounded` & `support A.choose` proofs -/

private theorem isQueryBoundP_linkProg12_prim (w n nIO qFuel q_prim : ℕ) (hw : 1 ≤ w)
    (dAOut : Bool) (dAnsBits dChBits dOutBits : List Bool)
    (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A) (T_H : ℕ) :
    let P_lk := mkPrimLink2Params w n nIO qFuel q_prim dAOut dAnsBits dChBits dOutBits
    (∀ bs, IsQueryBoundP (evalRAMPhase (spec := primSpec) w RAMMacros.none (linkProg1 P_lk R p_A) T_H
        (RAMSnapshot.empty _) bs) (fun q => isPrimQuery₀ q = true) q_prim) ∧
    (∀ st bs, IsQueryBoundP (evalRAMPhase (spec := primSpec) w RAMMacros.none (linkProg2 P_lk R p_A) T_H
        st bs) (fun q => isPrimQuery₀ q = true) q_prim) := by
  intro P_lk
  have hM : ModeSpec P_lk.mode₁ primSpec P_lk.w clsPredOne := modeSpec_one primSpec hw
  have hImp : ∀ q : (unifSpec + primSpec).Domain,
      isPrimQuery₀ q = true → liftPred (clsPredOne (0 : Fin 4)) q = true := by
    rintro (_ | _) hq <;> simp [isPrimQuery₀, liftPred, clsPredOne] at hq ⊢
  exact ⟨fun bs => isQueryBoundP_mono_pred _ hImp (by
      simpa [P_lk, mkPrimLink2Params] using
        isQueryBoundP_linkProg1 primSpec P_lk R p_A hM 0 (by simp [P_lk, mkPrimLink2Params, modeNumClasses]) T_H (RAMSnapshot.empty _) bs),
    fun st bs => isQueryBoundP_mono_pred _ hImp (by
      simpa [P_lk, mkPrimLink2Params] using
        isQueryBoundP_linkProg2 primSpec P_lk R p_A hM 0 (by simp [P_lk, mkPrimLink2Params, modeNumClasses]) T_H st bs)⟩

/-- **`mkShcrNat` is unconditionally `Bounded`** (including on arbitrary unreachable snapshots `st`). -/
theorem mkShcrNat_bounded (w n nIO qFuel q_prim : ℕ) (hw : 1 ≤ w)
    (dAOut : Bool) (dAnsBits dChBits dOutBits : List Bool)
    (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A) (T_H : ℕ) :
    let P_lk := mkPrimLink2Params w n nIO qFuel q_prim dAOut dAnsBits dChBits dOutBits
    (mkShcrNat P_lk R p_A T_H q_prim).Bounded := by
  have ⟨h1, h2⟩ := isQueryBoundP_linkProg12_prim w n nIO qFuel q_prim hw dAOut dAnsBits dChBits dOutBits R p_A T_H
  exact ⟨fun pk sk => by dsimp only [mkShcrNat, linkChooseW]; rw [isQueryBoundP_map_iff]; exact h1 _,
    fun st ss ct => by dsimp only [mkShcrNat, linkFindW]; rw [isQueryBoundP_map_iff]; exact h2 _ _⟩

/-- **`mkCpaNat` is unconditionally `Bounded`** (including on arbitrary unreachable snapshots `st`). -/
theorem mkCpaNat_bounded (w n nIO qFuel q_prim : ℕ) (hw : 1 ≤ w)
    (dAOut : Bool) (dAnsBits dChBits dOutBits : List Bool)
    (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A) (T_H : ℕ) :
    let P_lk := mkPrimLink2Params w n nIO qFuel q_prim dAOut dAnsBits dChBits dOutBits
    (mkCpaNat P_lk R p_A n T_H q_prim).Bounded := by
  have ⟨h1, h2⟩ := isQueryBoundP_linkProg12_prim w n nIO qFuel q_prim hw dAOut dAnsBits dChBits dOutBits R p_A T_H
  exact ⟨by dsimp only [mkCpaNat, linkChooseWCpa, linkChooseW]; simp only [isQueryBoundP_map_iff]; exact h1 _,
    fun st c? => by dsimp only [mkCpaNat, linkFindW]; rw [isQueryBoundP_map_iff]; exact h2 _ _⟩

/-- **`mkCpaNat.choose` unconditionally satisfies `9 * |m_i| ≤ n` across its entire `support`.** -/
theorem mkCpaNat_support_choose (P_lk : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A) (n T_H q_prim : ℕ) :
    ∀ x ∈ support (mkCpaNat P_lk R p_A n T_H q_prim).choose,
      9 * x.2.1.length ≤ n ∧ 9 * x.2.2.1.length ≤ n := by
  intro x hx; simp only [mkCpaNat, linkChooseWCpa, support_map] at hx
  obtain ⟨y, ⟨⟨ch, _⟩, _, hy⟩, rfl⟩ := hx; rw [← hy]; exact clampCpa_cpaChOK n ch

/-! ## 3. Unconditional `r_A`-unbounded `ramProgramBits` bound (`linkProg12_ramProgramBits_le_gen`) -/

/-- Alias for `TransducerLink2.linkProg12_ramProgramBits_le` (`r_A`-unbounded `K = 198` bound). -/
theorem linkProg12_ramProgramBits_le_gen (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A)
    (hw64 : 64 ≤ P.w) (hw192 : P.w ≤ 192)
    (hRr : R.r < 2 ^ 45)
    (hBS2 : 2 ≤ P.bankSize)
    (hMem : P.memTop < 2 ^ 192)
    (hNIO : P.nIO < 2 ^ 192)
    (hNAns : P.nAns + 1 < 2 ^ 192)
    (hQF1 : P.qFuel₁ < 2 ^ 192) (hQF2 : P.qFuel₂ < 2 ^ 192)
    (hDef : P.dChBits.length ≤ 64 ∧ P.dOutBits.length ≤ 64 ∧ P.dAnsBits.length ≤ 64)
    (hDesc40 : R.descBits ≤ 2 ^ 40)
    (hABits : ramProgramBits p_A < 2 ^ 192) :
    ramProgramBits (linkProg1 P R p_A) + ramProgramBits (linkProg2 P R p_A) +
      P.dChBits.length + P.dOutBits.length ≤
      1024 * ramProgramBits p_A + 250 * R.descBits + 2 ^ 20 :=
  linkProg12_ramProgramBits_le P R p_A hw64 hw192 hRr hBS2 hMem hNIO hNAns hQF1 hQF2 hDef
    hDesc40 hABits

/-! ## 3b. Answer-restricted `capQ` stripping & Proto-1b-safe `primBaseImpl` game coupling -/

theorem pqPrimAnsBudget_eq_primAnsBudget : pqPrimAnsBudget = primAnsBudget := by
  funext q; cases q <;> rfl

theorem isQueryBoundP_mono_bound {ι : Type} {T : OracleSpec ι} {α : Type}
    (X : OracleComp T α) {p : ι → Prop} [DecidablePred p] :
    ∀ {b₁ b₂ : ℕ}, b₁ ≤ b₂ → IsQueryBoundP X p b₁ → IsQueryBoundP X p b₂ := by
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _; simp
  | query_bind i _ ih =>
      intro _ _ hle h; obtain ⟨h0, hCont⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨h0.imp id fun _ => by omega, fun u => ih u (by split_ifs <;> omega) (hCont u)⟩

theorem isQueryBoundP_of_bind_left {ι : Type} {T : OracleSpec ι} {α β : Type}
    (M : OracleComp T α) (N : α → OracleComp T β) (p : ι → Prop) [DecidablePred p] :
    ∀ {b : ℕ}, IsQueryBoundP (M >>= N) p b → IsQueryBoundP M p b := by
  induction M using OracleComp.inductionOn with
  | pure _ => intro _ _; simp
  | query_bind _ _ ih =>
      intro _ h; rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
      rw [isQueryBoundP_query_bind_iff]; exact ⟨h.1, fun u => ih u (h.2 u)⟩

theorem isQueryBoundP_of_bind_right_mem_support {ι : Type} {T : OracleSpec ι} {α β : Type}
    (M : OracleComp T α) (N : α → OracleComp T β) (p : ι → Prop) [DecidablePred p] :
    ∀ {b : ℕ} {o : α}, o ∈ support M → IsQueryBoundP (M >>= N) p b → IsQueryBoundP (N o) p b := by
  induction M using OracleComp.inductionOn with
  | pure _ => intro _ _ ho h; simp only [support_pure, Set.mem_singleton_iff] at ho; subst ho; simpa using h
  | query_bind _ _ ih =>
      intro _ o ho h; rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
      rcases (mem_support_bind_iff _ _ _).1 ho with ⟨u, _, hou⟩
      exact isQueryBoundP_mono_bound (N o) (by split_ifs <;> omega) (ih u hou (h.2 u))

private theorem simulateQ_run_capImpl_eq_of_restrictAnsAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {k : ℕ} (ps : Fin k → ℕ ⊕ ι → Bool) (d : (i : ℕ ⊕ ι) → (unifSpec + W).Range i)
    {ansW : W.Domain → ℕ} {impl : QueryImpl W ProbComp}
    (hFit : ∀ (q : W.Domain) (a : W.Range q), a ∈ support (impl q) → ShortAnsAt W ansW q a) {α : Type} :
    ∀ (X : OracleComp (unifSpec + W) α) (b : Fin k → ℕ),
      (∀ j, IsQueryBoundP (simulateQ (restrictAnsAt ansW) X) (fun i => ps j i = true) (b j)) →
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) (Prod.fst <$> (simulateQ (capImpl ps d) X).run b) =
        simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) X := by
  intro X; induction X using OracleComp.inductionOn with
  | pure _ => intro _ _; simp
  | query_bind i mx ih =>
      intro b hb
      have hStep : (simulateQ (capImpl ps d) (liftM ((unifSpec + W).query i) >>= mx)).run b =
          capImpl ps d i b >>= fun p => (simulateQ (capImpl ps d) (mx p.1)).run p.2 := by
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]; rfl
      have mkCap : (∀ j, ¬ ps j i = true ∨ 0 < b j) →
          capImpl ps d i b = (fun r => (r, capDec ps i b)) <$>
            (liftM ((unifSpec + W).query i) : OracleComp (unifSpec + W) ((unifSpec + W).Range i)) := fun h => by
        have hNo : ¬ ∃ j, ps j i = true ∧ b j = 0 := by rintro ⟨j, hj, h0⟩; rcases h j with hnp | hpos; exact hnp hj; omega
        unfold capImpl; simp [hNo]
      rcases i with u | wq
      · have hb' : ∀ j, (¬ ps j (.inl u) = true ∨ 0 < b j) ∧ ∀ r, IsQueryBoundP (simulateQ (restrictAnsAt ansW) (mx r))
            (fun i' => ps j i' = true) (capDec ps (.inl u) b j) := fun j => by
          have hj := hb j; rw [simulateQ_bind, simulateQ_spec_query] at hj
          change IsQueryBoundP (liftM ((unifSpec + specAnsAt W ansW).query (.inl u)) >>= _) _ _ at hj
          rw [isQueryBoundP_query_bind_iff] at hj; exact ⟨hj.1, fun r => by simpa [capDec] using hj.2 r⟩
        rw [hStep, mkCap (fun j => (hb' j).1), bind_map_left, map_bind, simulateQ_bind, simulateQ_bind]
        exact bind_congr fun r => ih r (capDec ps (.inl u) b) fun j => (hb' j).2 r
      · have hb' : ∀ j, (¬ ps j (.inr wq) = true ∨ 0 < b j) ∧ ∀ u : (specAnsAt W ansW).Range wq,
            IsQueryBoundP (simulateQ (restrictAnsAt ansW) (mx u.1)) (fun i' => ps j i' = true) (capDec ps (.inr wq) b j) := fun j => by
          have hj := hb j; rw [simulateQ_bind, simulateQ_spec_query] at hj
          change IsQueryBoundP ((Subtype.val <$> (OracleSpec.query (spec := unifSpec + specAnsAt W ansW) (.inr wq) :
            OracleComp (unifSpec + specAnsAt W ansW) ((specAnsAt W ansW).Range wq))) >>= _) _ _ at hj
          rw [map_eq_bind_pure_comp, bind_assoc] at hj; simp only [Function.comp, pure_bind] at hj
          rw [isQueryBoundP_query_bind_iff] at hj; exact ⟨hj.1, fun u => by simpa [capDec] using hj.2 u⟩
        rw [hStep, mkCap (fun j => (hb' j).1), bind_map_left, map_bind, simulateQ_bind, simulateQ_bind]
        simp only [simulateQ_spec_query, QueryImpl.add_apply_inr]
        exact OracleComp.bind_congr_of_forall_mem_support _ fun a ha => ih a (capDec ps (.inr wq) b) fun j => (hb' j).2 ⟨a, hFit wq a ha⟩

/-- **Answer-restricted `capQ` stripping (`simulateQ_capQ_eq_of_restrictAnsAt`):**
whenever `impl` satisfies `AnswersFitAt ansW impl`, any computation `X` whose
`simulateQ (restrictAnsAt ansW)` tree obeys `IsQueryBoundP` at `b` runs identically with or
without `capQ ps b d` against `impl`. -/
theorem simulateQ_capQ_eq_of_restrictAnsAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {k : ℕ} (ps : Fin k → ℕ ⊕ ι → Bool) (b : Fin k → ℕ)
    (d : (i : ℕ ⊕ ι) → (unifSpec + W).Range i)
    {ansW : W.Domain → ℕ} {impl : QueryImpl W ProbComp}
    (hFit : ∀ (q : W.Domain) (a : W.Range q), a ∈ support (impl q) → ShortAnsAt W ansW q a)
    {α : Type} (X : OracleComp (unifSpec + W) α)
    (hB : ∀ j, IsQueryBoundP (simulateQ (restrictAnsAt ansW) X) (fun i => ps j i = true) (b j)) :
    simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) (capQ ps b d X) =
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) X := by
  unfold capQ; rw [StateT.run'_eq]; exact simulateQ_run_capImpl_eq_of_restrictAnsAt ps d hFit X b hB

private theorem coupPure_attach_supp_right {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {Rel : α → β → Prop} {x : OracleComp spec α} {y : OracleComp spec β} (h : CoupPure Rel x y) :
    CoupPure (fun a b => Rel a b ∧ b ∈ support y) x y :=
  let ⟨J, hJ1, hJ2, hJR⟩ := h
  ⟨J, hJ1, hJ2, fun p hp => ⟨hJR p hp, by rw [← hJ2, support_map]; exact Set.mem_image_of_mem Prod.snd hp⟩⟩

/-- **Proto-1b-safe `KemShCr` equality via `CoupPure` directly on `simulateQ (primBaseImpl P)`.** -/
theorem kemShCr_eq_of_primBaseImpl_coup (P : Primitives) (A₁ A₂ : KemShCrAdv)
    (Rel : Bytes → A₁.State → A₂.State → Prop)
    (hStage1 : ∀ pk sk, (pk, sk) ∈ support (sampleKemKeyGen P) →
      CoupPure (fun x y => x.1 = y.1 ∧ Rel x.1 x.2 y.2)
        (simulateQ (primBaseImpl P) (A₁.choosePk pk sk))
        (simulateQ (primBaseImpl P) (A₂.choosePk pk sk)))
    (hStage2 : ∀ pk sk pk' st₁ st₂ r ss ct,
      (pk, sk) ∈ support (sampleKemKeyGen P) →
      (pk', st₂) ∈ support (simulateQ (primBaseImpl P) (A₂.choosePk pk sk)) →
      Rel pk' st₁ st₂ →
      r ∈ support sampleCoins32 →
      P.kemEncaps pk' r = some (ss, ct) →
      simulateQ (primBaseImpl P) (A₁.findCollision st₁ ss ct) =
        simulateQ (primBaseImpl P) (A₂.findCollision st₂ ss ct)) :
    KemShCr P A₁ = KemShCr P A₂ := by
  suffices hExp : kemShCrExp P A₁ = kemShCrExp P A₂ by unfold KemShCr; rw [hExp]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨pk, sk⟩ hks =>
    CoupPure.eq (CoupPure.bind (coupPure_attach_supp_right (hStage1 pk sk hks))
      fun ⟨pk₁, st₁⟩ ⟨pk₂, st₂⟩ ⟨⟨hpk, hRel⟩, hMem₂⟩ => CoupPure.of_eq (by
        dsimp only at hpk hRel; subst hpk
        refine OracleComp.bind_congr_of_forall_mem_support _ fun r hr => ?_
        cases hEnc : P.kemEncaps pk₁ r with
        | none => rfl
        | some sc => rcases sc with ⟨ss, ct⟩; dsimp only; rw [hStage2 pk sk pk₁ st₁ st₂ r ss ct hks hMem₂ hRel hr hEnc]))

/-- **Proto-1b-safe `AeadIndCpa` equality via `CoupPure` directly on `simulateQ (primBaseImpl P)`.** -/
theorem aeadIndCpa_eq_of_primBaseImpl_coup (P : Primitives) (A₁ A₂ : AeadIndCpaAdv)
    (Rel : Bytes × Bytes × Bytes → A₁.State → A₂.State → Prop)
    (hStage1 :
      CoupPure
        (fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧
          Rel (x.1, x.2.1, x.2.2.1) x.2.2.2 y.2.2.2)
        (simulateQ (primBaseImpl P) A₁.choose)
        (simulateQ (primBaseImpl P) A₂.choose))
    (hStage2 : ∀ (b : Bool) mk ad m0 m1 st₁ st₂,
      mk ∈ support sampleMessageKeys80 →
      (ad, m0, m1, st₂) ∈ support (simulateQ (primBaseImpl P) A₂.choose) →
      m0.length = m1.length →
      Rel (ad, m0, m1) st₁ st₂ →
      let ct := P.aeadEnc mk ad (if b then m1 else m0)
      simulateQ (primBaseImpl P) (A₁.dist st₁ (some ct)) =
        simulateQ (primBaseImpl P) (A₂.dist st₂ (some ct))) :
    AeadIndCpa P A₁ = AeadIndCpa P A₂ := by
  suffices hExp : aeadIndCpaExp P A₁ = aeadIndCpaExp P A₂ by unfold AeadIndCpa; rw [hExp]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun b _ =>
    OracleComp.bind_congr_of_forall_mem_support _ fun mk hmk =>
      CoupPure.eq (CoupPure.bind (coupPure_attach_supp_right hStage1)
        fun ⟨ad₁, m0₁, m1₁, st₁⟩ ⟨ad₂, m0₂, m1₂, st₂⟩ ⟨⟨had, hm0, hm1, hRel⟩, hMem₂⟩ => CoupPure.of_eq (by
          dsimp only at had hm0 hm1 hRel; subst had; subst hm0; subst hm1; dsimp only
          by_cases hLen : m0₁.length = m1₁.length
          · simp only [show (m0₁.length != m1₁.length) = false by simp [hLen], Bool.false_eq_true, ↓reduceIte]
            rw [hStage2 b mk ad₁ m0₁ m1₁ st₁ st₂ hmk hMem₂ hLen hRel]
          · simp only [show (m0₁.length != m1₁.length) = true by simp [hLen], ↓reduceIte]))

/-! ## 4. Halted-phase postcondition extraction & `Link2ExecSound` -/

private theorem ramRunHaltsAt_supportAnsAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w maxT Q Sp : ℕ} {p : RAMProgram r} {ansBudget : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunHaltsAt W w p maxT Q Sp ansBudget memOK post fuel c →
      ∀ res ∈ supportAnsAt (spec := W) ansBudget (ramRunWithin w RAMMacros.none p maxT fuel c),
        ∃ out c', res = some (out, c') ∧ post out ⟨c'.data, c'.touched⟩
  | 0, _, h => False.elim h
  | fuel + 1, c, h => fun res hres => by
      obtain ⟨_, _, _, _, _, hStep⟩ := h
      unfold ramRunWithin at hres; dsimp only [supportAnsAt] at hres hStep ⊢; rw [simulateQ_bind] at hres
      rcases (mem_support_bind_iff _ _ _).1 hres with ⟨st, hst, hcont⟩
      have hst' := hStep st hst
      cases st with
      | fault => exact False.elim hst'
      | halt out c' => simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hcont; exact ⟨out, c', hcont, hst'.2.2.2.2⟩
      | next c' => exact ramRunHaltsAt_supportAnsAt fuel c' hst' res hcont

theorem evalRAMPhase_supportAnsAt_of_halts {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q Sp : ℕ} {p : RAMProgram r} {ansBudget : W.Domain → ℕ}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt W w p T Q Sp ansBudget (fun _ => True) post snap bs) :
    ∀ o ∈ supportAnsAt (spec := W) ansBudget (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs),
      post o.1 o.2 := by
  obtain ⟨c₀, hLoad, hRun⟩ := h; intro o ho
  dsimp only [supportAnsAt, evalRAMPhase, ramRunPhase] at ho; rw [hLoad, simulateQ_bind] at ho
  rcases (mem_support_bind_iff _ _ _).1 ho with ⟨res, hres, hcont⟩
  obtain ⟨out, c', rfl, hPost⟩ := ramRunHaltsAt_supportAnsAt T c₀ hRun res hres
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hcont; subst hcont; exact hPost

/-- **Proto-1b-safe atomic 2-stage machine-execution correspondence (`Link2ExecSound`):**
Packages ONLY the purely mechanical 18-segment step-simulation of `(linkProg1 P_lk R p_A,
linkProg2 P_lk R p_A)` for a certified `RAMRed2ForAbstract` transducer `R` (`R.r < 2 ^ 45`,
`D_red ≤ 2 ^ 48`) and a `GameAdvRAMWithin` witness `(r_A, p_A, dAOut)` of `A.1.run`:
1. **`r_ok`**: `R.r < 2 ^ 45` (every compiled Form-1 PQXDH transducer uses `< 200` registers).
2. **`halts`**: for every Stage-1 input `x₁` (`|encode x₁| ≤ n_in₁ ≤ nIO`), `linkProg1` halts within
   `(T_H, q_prim, Sp)` along `supportAnsAt primAnsBudget` with a valid `chOK`-satisfying `Ch`
   encoding, and from the resulting snapshot `σ` on every Stage-2 input `x₂` (`|encode x₂| ≤ n_in₂ ≤
   nIO`), `linkProg2` halts within `(T_H, q_prim, Sp)` with a valid `Out` encoding.
3. **`shcr_adv_le` / `cpa_adv_le`**: under `CryptoWellFormedPrimitivesδ P` and `SpqrOutBounded P`
   (where `primImpl P` satisfies `PrimAnsHonest` + `AnswersFitAt primAnsBudget`, so `Res2ForAbstract`'s
   `honestResp` guarantees `respBits.length ≤ n` on every query and the Proto-1b `.noneResp`
   fallback in `segPostPre1` / `segPostRes2` / `segPostPost2` never fires), `(mkShcrNat / mkCpaNat)`
   matches `(shcrAdvOf / cpaAdvOf)`.

**Satisfiability witness:**
* `linkProg1_segments` and `linkProg2_segments` in `TransducerLink2.lean` place `R.initP`,
  `R.handlePreP`, `R.chDoneP`, `R.resumeP`, `R.handlePostP`, `R.finishP` via `relocProg` in bank 1
  (`2 * T_red + 16 * q_prim + 64 ≤ pqxdhRAMTime{,Split}`) and `p_A` via `compileAdvUnit` in bank 0
  (`< 2 ^ (w - 4)`), saving/restoring bank 0 at `saveBase` across pause/resume.
* Along `supportAnsAt primAnsBudget`, `segPostPre1` / `segPostRes2` / `segPostPost2` clamp any
  dishonest `respLen > n` response to `dAnsBits` (`encode .noneResp`, 2 bits `≤ n`), keeping `p_A`
  inside `ShortAns G n` so `ramRunHaltsAt` transfers from `RAMStage1ChainHaltsByKind` + `hRunA`,
  while `Res2ForAbstract.queryCaps` bounds total `primSpec` queries by `q_prim`.
* Along `primBaseImpl P`, `PrimAnsHonest` holds (`⟨P, hP, hSpqr, hu⟩`), so `RAMStage1ChainHonestResp`
  yields `respBits.length ≤ n`, `capQ₀` strips via `capQ_eq_self`, and `KemShCr_eq_of_coup_ansAt` /
  `AeadIndCpa_eq_of_coup_ansAt` + `primImpl_shortAnsAt` equate the two experiments. -/
structure Link2ExecSound (S : Setup) : Prop where
  shcr_exec :
    ∀ {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
      [BitCodec (Σ q : G.Domain, G.Range q)]
      {D_red : ℕ} {P : Primitives},
      CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
      ∀ {b : QueryBudget} {w n nIO q_off T_A : ℕ} {counts : Fin 2 → ℕ}
        {g : GameWireCodec G} {oa : OracleComp (unifSpec + G) Bool}
        {advOK : OracleComp (unifSpec + G) Bool → Prop}
        {r_A : ℕ} {p_A : RAMProgram r_A} {dAOut : Bool} {Sp_A : ℕ}
        (dAnsBits : List Bool) {R : TwoStageRAMTransducer},
        LawfulBitCodec G.Domain →
        (∀ t : G.Domain, 1 ≤ (BitCodec.encode t).length) →
        (∀ (q : G.Domain) (a : G.Range q),
          BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a) →
        g.encQ = BitCodec.encode →
        (∀ t : G.Domain, g.kind t < 2) →
        (∃ ans₀ : (t : G.Domain) → G.Range t, ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t)) →
        RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax → n + 2 ^ 18 ≤ nIO →
        q_off ≤ b.q_ro + b.q_roRoot →
        RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO →
        p_A.length < 2 ^ w →
        dAnsBits.length ≤ 8 →
        (RAMPhaseHaltsStepAt G w p_A T_A b.q_total Sp_A (fun _ => n)
          (fun touched => ∀ a ∈ touched, a < 2 ^ (w - 4))
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
          (RAMSnapshot.empty r_A) (BitCodec.encode ()) ∧
         RAMPhaseCanonQueriesWhere G w
          (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
          p_A T_A (fun _ => n) (RAMSnapshot.empty r_A) (BitCodec.encode ()) ∧
         eqOnAnsAt (spec := G) (fun _ => n) (evalOracleRAM w RAMMacros.none p_A dAOut T_A ()) oa ∧
         AdvGameBounded g b.q_total counts n oa ∧
         advOK oa ∧
         (∀ oa' : OracleComp (unifSpec + G) Bool,
           (∀ (p : (unifSpec + G).Domain → Prop) [DecidablePred p] (k : ℕ),
             oa.IsQueryBoundP p k → oa'.IsQueryBoundP p k) →
           advOK oa')) →
        RAMRed2ForAbstract D_red S b w n nIO q_off counts ShcrIn₁Honest ShcrIn₂Honest
          (primQueryBudget S b) (shcrWire g) R (fun _ => True) advOK →
        let T_H := pqxdhTimeH S b q_off T_A nIO
        let P_lk := mkPrimLink2Params w n nIO b.q_total (primQueryBudget S b) dAOut dAnsBits
          (BitCodec.encode ([] : Bytes)) (BitCodec.encode ([] : Bytes))
        (∃ Sp : ℕ, ∀ x₁ : Bytes × Bytes, (BitCodec.encode x₁).length ≤ ramWireMin →
          RAMPhaseHaltsStepAt primSpec w (linkProg1 P_lk R p_A) T_H (primQueryBudget S b) Sp
            primAnsBudget (fun _ => True)
            (fun out σ =>
              (∃ c rem, BitCodec.decode (α := Bytes) out = some (c, rem)) ∧
              ∀ x₂ : Bytes × Bytes, (BitCodec.encode x₂).length ≤ ramWireMin →
                RAMPhaseHaltsStepAt primSpec w (linkProg2 P_lk R p_A) T_H (primQueryBudget S b) Sp
                  primAnsBudget (fun _ => True)
                  (fun out' _ => ∃ y rem, BitCodec.decode (α := Bytes) out' = some (y, rem))
                  σ (BitCodec.encode x₂))
            (RAMSnapshot.empty _) (BitCodec.encode x₁)) ∧
        KemShCr P (shcrAdvOf w R g oa b.q_total (primQueryBudget S b)) ≤
          KemShCr P (mkShcrNat P_lk R p_A T_H (primQueryBudget S b))
  cpa_exec :
    ∀ {D_red : ℕ} {P : Primitives},
      CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
      ∀ {b : QueryBudget} {w n T_A : ℕ}
        {oa : OracleComp (unifSpec + authSpec S) Bool}
        {r_A : ℕ} {p_A : RAMProgram r_A} {dAOut : Bool} {Sp_A : ℕ}
        (dAnsBits : List Bool) {R : TwoStageRAMTransducer},
        let nIO := authNIO n
        (∃ ans₀ : (t : (authSpec S).Domain) → (authSpec S).Range t,
          ∀ t : (authSpec S).Domain, dAnsBits = BitCodec.encode (ans₀ t)) →
        RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
        RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO →
        p_A.length < 2 ^ w →
        dAnsBits.length ≤ 8 →
        (RAMPhaseHaltsStepAt (authSpec S) w p_A T_A b.q_total Sp_A (fun _ => n)
          (fun touched => ∀ a ∈ touched, a < 2 ^ (w - 4))
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
          (RAMSnapshot.empty r_A) (BitCodec.encode ()) ∧
         RAMPhaseCanonQueriesWhere (authSpec S) w
          (fun rawLen bs => rawLen ≤ n ∧ ∃ q : (authSpec S).Domain, bs = BitCodec.encode q)
          p_A T_A (fun _ => n) (RAMSnapshot.empty r_A) (BitCodec.encode ()) ∧
         eqOnAnsAt (spec := authSpec S) (fun _ => n)
          (evalOracleRAM w RAMMacros.none p_A dAOut T_A ()) oa ∧
         AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa ∧
         AuthAdvOK S b oa) →
        RAMRed2ForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
          UnitInHonest CpaIn₂Honest (primQueryBudget S b) (cpaWire (authGame S)) R (cpaChOK n)
          (AuthAdvOK S b) →
        let T_H := pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO
        let P_lk := mkPrimLink2Params w n nIO b.q_total (primQueryBudget S b) dAOut dAnsBits
          (BitCodec.encode (([] : Bytes), ([] : Bytes), ([] : Bytes))) (BitCodec.encode false)
        (∃ Sp : ℕ, ∀ x₁ : Unit, (BitCodec.encode x₁).length ≤ 0 →
          RAMPhaseHaltsStepAt primSpec w (linkProg1 P_lk R p_A) T_H (primQueryBudget S b) Sp
            primAnsBudget (fun _ => True)
            (fun out σ =>
              (∃ c rem, BitCodec.decode (α := Bytes × Bytes × Bytes) out = some (c, rem) ∧
                cpaChOK n c) ∧
              ∀ x₂ : Option Bytes, (BitCodec.encode x₂).length ≤ n + 2 ^ 16 →
                RAMPhaseHaltsStepAt primSpec w (linkProg2 P_lk R p_A) T_H (primQueryBudget S b) Sp
                  primAnsBudget (fun _ => True)
                  (fun out' _ => ∃ y rem, BitCodec.decode (α := Bool) out' = some (y, rem))
                  σ (BitCodec.encode x₂))
            (RAMSnapshot.empty _) (BitCodec.encode x₁)) ∧
        AeadIndCpa P (cpaAdvOf w R (authGame S) oa b.q_total (primQueryBudget S b)) ≤
          AeadIndCpa P (mkCpaNat P_lk R p_A n T_H (primQueryBudget S b))

/-- Program length is strictly bounded by `2 ^ w` whenever `ramProgramBits p_A ≤ D_A < 2 ^ w`. -/
theorem p_length_lt_pow_of_bits {r_A w D_A : ℕ} (p_A : RAMProgram r_A)
    (hDA : Fits w D_A) (hBits : ramProgramBits p_A ≤ D_A) :
    p_A.length < 2 ^ w := by
  have hGe : ∀ ins : RAMInstr r_A, 1 ≤ ramInstrBits ins := fun ins => by
    cases ins with
    | branch c _ => cases c <;> simp only [ramInstrBits, natFieldBits] <;> omega
    | _ => simp only [ramInstrBits, natFieldBits]; omega
  have hSum : ∀ xs : RAMProgram r_A, xs.length ≤ (xs.map ramInstrBits).sum := fun xs => by
    induction xs with
    | nil => simp
    | cons hd tl ih => have := hGe hd; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have := hSum p_A; unfold Fits at hDA; unfold ramProgramBits at hBits; omega

private theorem ramRunHaltsAt_mono_post {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q Sp : ℕ} {p : RAMProgram r} {ansB : W.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post₁ post₂ : List Bool → RAMSnapshot r → Prop} (hImp : ∀ o s, post₁ o s → post₂ o s) :
    ∀ (fuel : ℕ) (cfg : RAMCfg r),
      ramRunHaltsAt W w p T Q Sp ansB memOK post₁ fuel cfg →
      ramRunHaltsAt W w p T Q Sp ansB memOK post₂ fuel cfg
  | 0, _, h => False.elim h
  | fuel + 1, cfg, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun st hst => by
        have hs := h.2.2.2.2.2 st hst
        cases st with
        | fault => exact hs
        | next c' => exact ramRunHaltsAt_mono_post hImp fuel c' hs
        | halt out c' => exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hImp _ _ hs.2.2.2.2⟩⟩

private theorem mkPrimLink2Params_desc_le {S : Setup} {D_red D_A w n nIO T_A : ℕ} {b : QueryBudget}
    {r_A : ℕ} {p_A : RAMProgram r_A} {dAOut : Bool}
    {dAnsBits dChBits dOutBits : List Bool} {R : TwoStageRAMTransducer}
    (hD48 : D_red ≤ 2 ^ 48) (hDesc : 256 * R.descBits ≤ D_red) (hRr : R.r < 2 ^ 45)
    (hw : RAMWordWindow w) (hnMax : n ≤ ramWireMax) (hnIO : nIO ≤ max (n + 2 ^ 18) (2 ^ 20))
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) (hDA : Fits w D_A)
    (hBitsA : ramProgramBits p_A + (BitCodec.encode dAOut).length ≤ D_A)
    (hDef : dChBits.length ≤ 64 ∧ dOutBits.length ≤ 64 ∧ dAnsBits.length ≤ 64) :
    let P_lk := mkPrimLink2Params w n nIO b.q_total (primQueryBudget S b) dAOut dAnsBits dChBits dOutBits
    ramProgramBits (linkProg1 P_lk R p_A) + ramProgramBits (linkProg2 P_lk R p_A) +
      dChBits.length + dOutBits.length ≤ pqxdhDescH D_red D_A := by
  intro P_lk; obtain ⟨hw64, hw192⟩ := hw
  have hPowW : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hABits : ramProgramBits p_A < 2 ^ 192 := by unfold Fits at hDA; omega
  have hW_lt : (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) < 2 ^ w := by
    unfold RAMWidthOK at hOK
    by_cases h0 : (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) = 0
    · have := Nat.two_pow_pos w; omega
    · exact (Nat.log_lt_iff_lt_pow (by decide) h0).1 (by omega)
  have hQ_lt : b.q_total < 2 ^ 192 := by
    have hLO : b.q_total ≤ pqxdhAddrBudget S b T_A nIO := by
      unfold pqxdhAddrBudget pqxdhTimeH linkOverhead; dsimp only
      have : b.q_total ≤ (b.q_total + 1) * (nIO + 1) := by nlinarith
      omega
    have : 16 * pqxdhAddrBudget S b T_A nIO < 2 ^ w := by nlinarith
    omega
  have hnIO32 : nIO ≤ 2 ^ 21 := by unfold ramWireMax at hnMax; omega
  have hBS2 : 2 ≤ P_lk.bankSize := by dsimp [P_lk, mkPrimLink2Params]; have : 2 ^ 60 ≤ 2 ^ (w - 4) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hBankLt : 2 ^ (w - 4) ≤ 2 ^ 188 := Nat.pow_le_pow_right (by decide) (by omega)
  have hSaveLe : P_lk.saveWords ≤ nIO + 3 := by
    dsimp [P_lk, mkPrimLink2Params, Link2Params.saveWords]; unfold wordsFor
    split_ifs with hw0
    · omega
    · have : (nIO + w - 1) / w ≤ nIO + 1 := Nat.div_le_of_le_mul (by have := Nat.mul_le_mul_right nIO (show 1 ≤ w by omega); rw [Nat.mul_add]; omega)
      omega
  have hMem192 : P_lk.memTop < 2 ^ 192 := by
    dsimp [P_lk, mkPrimLink2Params, Link2Params.memTop, Link2Params.abortOutBase, Link2Params.saveBase,
      Link2Params.x2SaveBase, Link2Params.bSaveBase, Link2Params.qSaveBase, Link2Params.ioOutBase, Link2Params.bankBase] at hSaveLe ⊢; omega
  have hCore := linkProg12_ramProgramBits_le_gen P_lk R p_A hw64 hw192 hRr hBS2 hMem192
    (by dsimp [P_lk, mkPrimLink2Params]; omega) (by dsimp [P_lk, mkPrimLink2Params]; unfold ramWireMax at hnMax; omega)
    hQ_lt hQ_lt hDef (by omega) hABits
  have hCh : P_lk.dChBits = dChBits := rfl; have hOut : P_lk.dOutBits = dOutBits := rfl
  rw [hCh, hOut] at hCore; unfold pqxdhDescH ramLinkFactor ramComposeD; omega

private theorem clampGameAns_authAdvOK {S : Setup} {b : QueryBudget} {n : ℕ}
    {ans₀ : (t : (authSpec S).Domain) → (authSpec S).Range t} {dAnsBits : List Bool}
    (hAns₀ : ∀ t : (authSpec S).Domain, dAnsBits = BitCodec.encode (ans₀ t))
    (hdAnsN : dAnsBits.length ≤ n)
    {oa₁ oa₂ : OracleComp (unifSpec + authSpec S) Bool}
    (hEq : eqOnAnsAt (spec := authSpec S) (fun _ => n) oa₁ oa₂)
    (hB : AuthAdvOK S b oa₂) :
    AuthAdvOK S b (clampGameAns n ans₀ oa₁) :=
  ⟨clampGameAns_isQueryBoundP (fun _ _ => rfl) hAns₀ hdAnsN _ oa₁ oa₂ hEq hB.1,
   clampGameAns_isQueryBoundP (fun _ _ => rfl) hAns₀ hdAnsN _ oa₁ oa₂ hEq hB.2.1,
   clampGameAns_isQueryBoundP (fun _ _ => rfl) hAns₀ hdAnsN _ oa₁ oa₂ hEq hB.2.2.1,
   clampGameAns_isQueryBoundP (fun _ _ => rfl) hAns₀ hdAnsN _ oa₁ oa₂ hEq hB.2.2.2.1,
   clampGameAns_isQueryBoundP (fun _ _ => rfl) hAns₀ hdAnsN _ oa₁ oa₂ hEq hB.2.2.2.2.1,
   clampGameAns_isQueryBoundP (fun _ _ => rfl) hAns₀ hdAnsN _ oa₁ oa₂ hEq hB.2.2.2.2.2⟩

private theorem shcr_link_of_exec_gen {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)]
    {S : Setup} {D_red : ℕ} (hExec : Link2ExecSound S) (hD48 : D_red ≤ 2 ^ 48)
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {b : QueryBudget} {w n nIO q_off T_A D_A : ℕ} {counts : Fin 2 → ℕ}
    {g : GameWireCodec G} {oa : OracleComp (unifSpec + G) Bool}
    {advOK : OracleComp (unifSpec + G) Bool → Prop}
    (dAnsBits : List Bool) (hLawG : LawfulBitCodec G.Domain)
    (hEncPos : ∀ t : G.Domain, 1 ≤ (BitCodec.encode t).length)
    (hSigG : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hEncQ : g.encQ = BitCodec.encode) (hKindLt : ∀ t : G.Domain, g.kind t < 2)
    (hAns0 : ∃ ans₀ : (t : G.Domain) → G.Range t, ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t))
    (hw : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hnIO_lo : n + 2 ^ 18 ≤ nIO) (hnIO_hi : nIO ≤ max (n + 2 ^ 18) (2 ^ 20))
    (hqOff : q_off ≤ b.q_ro + b.q_roRoot)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) (hDA : Fits w D_A)
    (hdAns8 : dAnsBits.length ≤ 8)
    (hA : ExtGameAdvRAM G w n T_A b.q_total D_A oa)
    (hBnd : AdvGameBounded g b.q_total counts n oa) (hAdvOK : advOK oa)
    (hAdvMono : ∀ oa' : OracleComp (unifSpec + G) Bool,
      (∀ (p : (unifSpec + G).Domain → Prop) [DecidablePred p] (k : ℕ),
        oa.IsQueryBoundP p k → oa'.IsQueryBoundP p k) → advOK oa')
    {R_shcr : TwoStageRAMTransducer}
    (hOK_shcr : RAMRed2ForAbstract D_red S b w n nIO q_off counts ShcrIn₁Honest ShcrIn₂Honest
      (primQueryBudget S b) (shcrWire g) R_shcr (fun _ => True) advOK) :
    ∃ shcrNat : KemShCrAdv,
      (shcrNat.Bounded ∧ shcrNat.q_prim ≤ primQueryBudget S b) ∧
      KemShCrNativeRAMWithin w (twoStageTimeH (pqxdhTimeH S b q_off T_A nIO))
        (pqxdhDescH D_red D_A) shcrNat ∧
      KemShCr P (shcrAdvOf w R_shcr g oa b.q_total (primQueryBudget S b)) ≤
        KemShCr P shcrNat := by
  obtain ⟨⟨Sp_A, r_A, p_A, dAOut, hBitsA, hRunA0⟩, _⟩ := hA
  have hRunA := hRunA0 () (by decide)
  let dCh : Bytes := []; let dOut : Bytes := []
  let T_H := pqxdhTimeH S b q_off T_A nIO
  let P_lk := mkPrimLink2Params w n nIO b.q_total (primQueryBudget S b) dAOut dAnsBits
    (BitCodec.encode dCh) (BitCodec.encode dOut)
  have hPLen : p_A.length < 2 ^ w := p_length_lt_pow_of_bits p_A hDA (by omega)
  obtain ⟨⟨Sp, hHalts⟩, hAdvLe⟩ := hExec.shcr_exec hP hSpqr dAnsBits hLawG hEncPos hSigG hEncQ
    hKindLt hAns0 hw hnMin hnMax hnIO_lo hqOff hOK hPLen hdAns8
    ⟨hRunA.1, hRunA.2.1, hRunA.2.2, hBnd, hAdvOK, hAdvMono⟩ hOK_shcr
  refine ⟨mkShcrNat P_lk R_shcr p_A T_H (primQueryBudget S b),
    ⟨mkShcrNat_bounded w n nIO b.q_total (primQueryBudget S b) (by have := hw.1; omega)
      dAOut dAnsBits (BitCodec.encode dCh) (BitCodec.encode dOut) R_shcr p_A T_H, le_rfl⟩,
    ⟨linkChooseW P_lk R_shcr p_A dCh T_H, linkFindW P_lk R_shcr p_A dOut T_H,
      ⟨linkRegs R_shcr.r (r_A + 2), linkProg1 P_lk R_shcr p_A, linkProg2 P_lk R_shcr p_A,
        dCh, dOut, id, T_H, T_H, Sp, by unfold twoStageTimeH; omega,
        mkPrimLink2Params_desc_le hD48 hOK_shcr.res.desc
          (Nat.lt_of_le_of_lt hOK_shcr.res.r_le (by decide)) hw hnMax hnIO_hi hOK hDA hBitsA
          ⟨by decide, by decide, le_trans hdAns8 (by decide)⟩,
        fun x₁ hx₁ => ⟨hHalts x₁ hx₁, by unfold eqOnAnsAt; dsimp only [mkShcrNat, linkChooseW, P_lk, mkPrimLink2Params]; rw [Functor.map_map]; rfl⟩,
        fun _ _ _ => rfl⟩,
      fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩, hAdvLe⟩

/-- **`KeyIndTransducerLinks.shcr_link` derived from `Link2ExecSound` (for `D_red ≤ 2 ^ 48`).** -/
theorem keyInd_shcr_link_of_exec {S : Setup} {D_red : ℕ}
    (hExec : Link2ExecSound S) (hD48 : D_red ≤ 2 ^ 48) :
    SetupFits32 S → D_red < 2 ^ 80 →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := keyIndNIO n
      RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (KeyIndAdversary S) b),
        ExtGameAdvRAM (keyIndSpec S) w n T_A b.q_total D_A A.1.run →
        ∀ R_shcr : TwoStageRAMTransducer,
          RAMRed2ForAbstract D_red S b w n nIO b.q_ro (keyIndKindCounts b) ShcrIn₁Honest
            ShcrIn₂Honest (primQueryBudget S b) (shcrWire (keyIndGame S)) R_shcr
            (fun _ => True) (KeyIndAdvOK S b) →
          let shcr := shcrAdvOf w R_shcr (keyIndGame S) A.1.run b.q_total (primQueryBudget S b)
          shcr.Bounded →
          ∃ shcrNat : KemShCrAdv,
            (shcrNat.Bounded ∧ shcrNat.q_prim ≤ primQueryBudget S b) ∧
            KemShCrNativeRAMWithin w (twoStageTimeH (pqxdhTimeH S b b.q_ro T_A nIO))
              (pqxdhDescH D_red D_A) shcrNat ∧
            KemShCr P shcr ≤ KemShCr P shcrNat := by
  intro _ _ P hP hSpqr b w n T_A D_A nIO hw hn hnMax hOK hDA A hA R_shcr hOK_shcr _ _
  exact shcr_link_of_exec_gen hExec hD48 hP hSpqr (BitCodec.encode KeyIndResponse.noneResp)
    (lawful_keyIndQuery S)
    (fun t => by cases t <;> (simp only [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, List.length_append, List.length_cons, List.length_nil]; omega))
    (fun _ _ => rfl) rfl (fun t => (keyIndQueryKind t).isLt) ⟨fun _ => .noneResp, fun _ => rfl⟩
    hw hn hnMax le_rfl (Nat.le_max_left _ _) (Nat.le_add_right b.q_ro b.q_roRoot) hOK hDA
    (by simp [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, natToBits])
    hA (keyIndBoundedAdv_advGameBounded A hA.2) A.2
    (fun _ hM => ⟨hM _ _ A.2.1, hM _ _ A.2.2.1, hM _ _ A.2.2.2.1, hM _ _ A.2.2.2.2.1, hM _ _ A.2.2.2.2.2⟩)
    hOK_shcr

/-- **`AuthTransducerLinks.shcr_link` derived from `Link2ExecSound` (for `D_red ≤ 2 ^ 48`).** -/
theorem auth_shcr_link_of_exec {S : Setup} {D_red : ℕ}
    (hExec : Link2ExecSound S) (hD48 : D_red ≤ 2 ^ 48) :
    SetupFits32 S → D_red < 2 ^ 80 →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := authNIO n
      RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (AuthAdversary S) b),
        ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run →
        ∀ R_shcr : TwoStageRAMTransducer,
          RAMRed2ForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
            ShcrIn₁Honest ShcrIn₂Honest (primQueryBudget S b) (shcrWire (authGame S)) R_shcr
            (fun _ => True) (AuthAdvOK S b) →
          let shcr := shcrAdvOf w R_shcr (authGame S) A.1.run b.q_total (primQueryBudget S b)
          shcr.Bounded →
          ∃ shcrNat : KemShCrAdv,
            (shcrNat.Bounded ∧ shcrNat.q_prim ≤ primQueryBudget S b) ∧
            KemShCrNativeRAMWithin w (twoStageTimeH (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO))
              (pqxdhDescH D_red D_A) shcrNat ∧
            KemShCr P shcr ≤ KemShCr P shcrNat := by
  intro _ _ P hP hSpqr b w n T_A D_A nIO hw hn hnMax hOK hDA A hA R_shcr hOK_shcr _ _
  have hnMin : ramWireMin ≤ n := by unfold ramWireMin; unfold authWireMin at hn; omega
  exact shcr_link_of_exec_gen hExec hD48 hP hSpqr (BitCodec.encode AuthResponse.noneResp)
    (lawful_authQuery S)
    (fun t => by cases t <;> (simp only [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, List.length_append, List.length_cons, List.length_nil]; omega))
    (fun _ _ => rfl) rfl (fun t => (authQueryKind t).isLt) ⟨fun _ => .noneResp, fun _ => rfl⟩
    hw hnMin hnMax (Nat.le_max_left _ _) le_rfl le_rfl hOK hDA
    (by simp [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, natToBits])
    hA (authBoundedAdv_advGameBounded A hA.2) A.2
    (fun _ hM => ⟨hM _ _ A.2.1, hM _ _ A.2.2.1, hM _ _ A.2.2.2.1, hM _ _ A.2.2.2.2.1, hM _ _ A.2.2.2.2.2.1, hM _ _ A.2.2.2.2.2.2⟩)
    hOK_shcr

/-- **`AuthTransducerLinks.cpa_link` derived from `Link2ExecSound` (for `D_red ≤ 2 ^ 48`).** -/
theorem auth_cpa_link_of_exec {S : Setup} {D_red : ℕ}
    (hExec : Link2ExecSound S) (hD48 : D_red ≤ 2 ^ 48) :
    SetupFits32 S → D_red < 2 ^ 80 →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
      let nIO := authNIO n
      RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
      ∀ (A : BoundedAdv (AuthAdversary S) b),
        ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run →
        ∀ R_cpa : TwoStageRAMTransducer,
          RAMRed2ForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
            UnitInHonest CpaIn₂Honest (primQueryBudget S b) (cpaWire (authGame S)) R_cpa
            (cpaChOK n) (AuthAdvOK S b) →
          let cpa := cpaAdvOf w R_cpa (authGame S) A.1.run b.q_total (primQueryBudget S b)
          cpa.Bounded →
          ∃ cpaNat : AeadIndCpaAdv,
            (cpaNat.Bounded ∧ cpaNat.q_prim ≤ primQueryBudget S b) ∧
            AeadCpaNativeRAMWithin w n (twoStageTimeH (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO))
              (pqxdhDescH D_red D_A) cpaNat ∧
            AeadIndCpa P cpa ≤ AeadIndCpa P cpaNat := by
  intro _ _ P hP hSpqr b w n T_A D_A nIO hw hn hnMax hOK hDA A hA R_cpa hOK_cpa _ _
  obtain ⟨⟨Sp_A, r_A, p_A, dAOut, hBitsA, hRunA0⟩, hFitA⟩ := hA; have hRunA := hRunA0 () (by decide)
  let dAnsBits := BitCodec.encode AuthResponse.noneResp; let dCh : Bytes × Bytes × Bytes := ([], [], []); let dOut : Bool := false
  let T_H := pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO
  let P_lk := mkPrimLink2Params w n nIO b.q_total (primQueryBudget S b) dAOut dAnsBits (BitCodec.encode dCh) (BitCodec.encode dOut)
  have hdAns8 : dAnsBits.length ≤ 8 := by dsimp [dAnsBits]; simp [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, natToBits]
  obtain ⟨⟨Sp, hHalts⟩, hAdvLe⟩ := hExec.cpa_exec hP hSpqr dAnsBits ⟨fun _ => AuthResponse.noneResp, fun _ => rfl⟩
    hw hn hnMax hOK (p_length_lt_pow_of_bits p_A hDA (by omega)) hdAns8
    ⟨hRunA.1, hRunA.2.1, hRunA.2.2, authBoundedAdv_advGameBounded A hFitA, A.2⟩ hOK_cpa
  refine ⟨mkCpaNat P_lk R_cpa p_A n T_H (primQueryBudget S b),
    ⟨mkCpaNat_bounded w n nIO b.q_total (primQueryBudget S b) (by have := hw.1; omega)
      dAOut dAnsBits (BitCodec.encode dCh) (BitCodec.encode dOut) R_cpa p_A T_H, le_rfl⟩,
    ⟨mkCpaNat_support_choose P_lk R_cpa p_A n T_H (primQueryBudget S b),
      linkChooseWCpa P_lk R_cpa p_A n T_H, linkFindW P_lk R_cpa p_A dOut T_H,
      ⟨linkRegs R_cpa.r (r_A + 2), linkProg1 P_lk R_cpa p_A, linkProg2 P_lk R_cpa p_A, dCh, dOut, id, T_H, T_H, Sp,
        by unfold twoStageTimeH; omega,
        mkPrimLink2Params_desc_le hD48 hOK_cpa.res.desc (Nat.lt_of_le_of_lt hOK_cpa.res.r_le (by decide))
          hw hnMax le_rfl hOK hDA hBitsA ⟨by decide, by decide, le_trans hdAns8 (by decide)⟩,
        fun () hx₁ => let hH0 := hHalts () hx₁; ⟨let ⟨c₀, hLoad, hRun⟩ := hH0
            ⟨c₀, hLoad, ramRunHaltsAt_mono_post (fun _ _ hp => ⟨let ⟨c, rem, hD, _⟩ := hp.1; ⟨c, rem, hD⟩, hp.2⟩) T_H c₀ hRun⟩, by
            have hSupp := evalRAMPhase_supportAnsAt_of_halts hH0
            unfold eqOnAnsAt; dsimp only [mkCpaNat, linkChooseWCpa, linkChooseW, P_lk, mkPrimLink2Params, dCh]
            rw [Functor.map_map, Functor.map_map, simulateQ_map, simulateQ_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
            refine OracleComp.bind_congr_of_forall_mem_support _ fun o ho => ?_
            obtain ⟨⟨c, rem, hDec, hChOK⟩, _⟩ := hSupp o ho
            dsimp only [Function.comp, id_eq]; rw [show decodeOrDefault (([] : Bytes), ([] : Bytes), ([] : Bytes)) o.1 = c by simp [decodeOrDefault, hDec], clampCpa_eq_self hChOK]⟩,
        fun _ _ _ => rfl⟩,
      by dsimp only [mkCpaNat, linkChooseWCpa]; rw [Functor.map_map, Functor.map_map], fun _ _ _ => rfl⟩, hAdvLe⟩

/-! ## 5. Combined `KeyIndTransducerLinks` & `AuthTransducerLinks` assemblers at `2 ^ 42` / `2 ^ 45` -/

/-- Assemble `KeyIndTransducerLinks S keyIndAdviceBudget` (`2 ^ 42`) from SC1's `sig_link` +
`gdh_link` and `Link2ExecSound S`. -/
theorem keyIndTransducerLinks_of_oneStage {S : Setup}
    (hExec : Link2ExecSound S)
    (hSig : SetupFits32 S → keyIndAdviceBudget < 2 ^ 80 →
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
      ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
        let nIO := keyIndNIO n
        RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
        RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
        ∀ (A : BoundedAdv (KeyIndAdversary S) b),
          ExtGameAdvRAM (keyIndSpec S) w n T_A b.q_total D_A A.1.run →
          ∀ R_sig : OracleRAMTransducer,
            RAMRedForAbstract keyIndAdviceBudget S b w n nIO b.q_ro (keyIndKindCounts b)
              pqChalAnsBudget SigInHonest SigDdhAnsHonest sigChalPreds
              ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
              (sigWire (keyIndGame S)) R_sig (KeyIndAdvOK S b) →
            let sig := sigAdvOf w R_sig (keyIndGame S) A.1.run b.q_total
              (2 * min S.N_spk_tot S.N_recv) (gdhQueryBudget S b) (gdhPrimQueryBudget S b)
            sig.Bounded →
            ∃ sigNat : GapSigEufCmaAdv,
              (sigNat.Bounded ∧ sigNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
                sigNat.q_ddh ≤ gdhQueryBudget S b ∧ sigNat.q_prim ≤ gdhPrimQueryBudget S b) ∧
              GapSigNativeRAMWithin w (pqxdhTimeH S b b.q_ro T_A nIO)
                (pqxdhDescH keyIndAdviceBudget D_A) sigNat ∧
              GapSigEufCma P P.isValidDhTriple sig ≤ GapSigEufCma P P.isValidDhTriple sigNat)
    (hGdh : SetupFits32 S → keyIndAdviceBudget < 2 ^ 80 →
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
      ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
        let nIO := keyIndNIO n
        RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
        RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
        ∀ (A : BoundedAdv (KeyIndAdversary S) b),
          ExtGameAdvRAM (keyIndSpec S) w n T_A b.q_total D_A A.1.run →
          ∀ R_gdh : OracleRAMTransducer,
            RAMRedForAbstract keyIndAdviceBudget S b w n nIO b.q_ro (keyIndKindCounts b)
              pqChalAnsBudget GdhInHonest SigDdhAnsHonest gdhChalPreds
              ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
              (gdhWire (keyIndGame S)) R_gdh (KeyIndAdvOK S b) →
            let gdh := gdhAdvOf w R_gdh (keyIndGame S) A.1.run b.q_total
              (gdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)
            gdh.Bounded →
            ∃ gdhNat : GapDhWithSignAdv,
              (gdhNat.Bounded ∧ gdhNat.q_ddh ≤ gdhQueryBudget S b ∧
                gdhNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
                gdhNat.q_prim ≤ gdhPrimQueryBudget S b) ∧
              GapDhNativeRAMWithin w (pqxdhTimeH S b b.q_ro T_A nIO)
                (pqxdhDescH keyIndAdviceBudget D_A) gdhNat ∧
              GapDhWithSign P P.isValidDhTriple P.pow8 gdh ≤
                GapDhWithSign P P.isValidDhTriple P.pow8 gdhNat) :
    KeyIndTransducerLinks S keyIndAdviceBudget :=
  ⟨hSig, hGdh, keyInd_shcr_link_of_exec hExec (by decide)⟩

/-- Assemble `AuthTransducerLinks S authAdviceBudget` (`2 ^ 45`) from SC1's 5 single-stage arms and
`Link2ExecSound S`. -/
theorem authTransducerLinks_of_oneStage {S : Setup}
    (hExec : Link2ExecSound S)
    (hSig : SetupFits32 S → authAdviceBudget < 2 ^ 80 →
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
      ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
        let nIO := authNIO n
        RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
        RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
        ∀ (A : BoundedAdv (AuthAdversary S) b),
          ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run →
          ∀ R_sig : OracleRAMTransducer,
            RAMRedForAbstract authAdviceBudget S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
              pqChalAnsBudget SigInHonest SigDdhAnsHonest sigChalPreds
              ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b]
              (sigWire (authGame S)) R_sig (AuthAdvOK S b) →
            let sig := sigAdvOf w R_sig (authGame S) A.1.run b.q_total
              (2 * min S.N_spk_tot S.N_recv) (authGdhQueryBudget S b) (gdhPrimQueryBudget S b)
            sig.Bounded →
            ∃ sigNat : GapSigEufCmaAdv,
              (sigNat.Bounded ∧ sigNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
                sigNat.q_ddh ≤ authGdhQueryBudget S b ∧ sigNat.q_prim ≤ gdhPrimQueryBudget S b) ∧
              GapSigNativeRAMWithin w (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO)
                (pqxdhDescH authAdviceBudget D_A) sigNat ∧
              GapSigEufCma P P.isValidDhTriple sig ≤ GapSigEufCma P P.isValidDhTriple sigNat)
    (hGdh : SetupFits32 S → authAdviceBudget < 2 ^ 80 →
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
      ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
        let nIO := authNIO n
        RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
        RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
        ∀ (A : BoundedAdv (AuthAdversary S) b),
          ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run →
          ∀ R_gdh : OracleRAMTransducer,
            RAMRedForAbstract authAdviceBudget S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
              pqChalAnsBudget GdhInHonest SigDdhAnsHonest gdhChalPreds
              ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
              (gdhWire (authGame S)) R_gdh (AuthAdvOK S b) →
            let gdh := gdhAdvOf w R_gdh (authGame S) A.1.run b.q_total
              (authGdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)
            gdh.Bounded →
            ∃ gdhNat : GapDhWithSignAdv,
              (gdhNat.Bounded ∧ gdhNat.q_ddh ≤ authGdhQueryBudget S b ∧
                gdhNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
                gdhNat.q_prim ≤ gdhPrimQueryBudget S b) ∧
              GapDhNativeRAMWithin w (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO)
                (pqxdhDescH authAdviceBudget D_A) gdhNat ∧
              GapDhWithSign P P.isValidDhTriple P.pow8 gdh ≤
                GapDhWithSign P P.isValidDhTriple P.pow8 gdhNat)
    (hCk : SetupFits32 S → authAdviceBudget < 2 ^ 80 →
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
      ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
        let nIO := authNIO n
        RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
        RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
        ∀ (A : BoundedAdv (AuthAdversary S) b),
          ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run →
          ∀ R_ck : OracleRAMTransducer,
            RAMRedForAbstract authAdviceBudget S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
              pqPrimAnsBudget CkInHonest PrimAnsHonest primChalPreds ![primQueryBudget S b]
              (ckWire (authGame S)) R_ck (AuthAdvOK S b) →
            let ck := ckAdvOf w R_ck (authGame S) A.1.run b.q_total (primQueryBudget S b)
            ck.Bounded →
            ∃ ckNat : PrfCkAdv,
              (ckNat.Bounded ∧ ckNat.q_prim ≤ primQueryBudget S b) ∧
              PrfCkNativeRAMWithin w (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO)
                (pqxdhDescH authAdviceBudget D_A) ckNat ∧
              PrfChainKey P ck ≤ PrfChainKey P ckNat)
    (hMk : SetupFits32 S → authAdviceBudget < 2 ^ 80 →
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
      ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
        let nIO := authNIO n
        RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
        RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
        ∀ (A : BoundedAdv (AuthAdversary S) b),
          ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run →
          ∀ R_mk : OracleRAMTransducer,
            RAMRedForAbstract authAdviceBudget S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
              pqChalAnsBudget UnitInHonest MkAnsHonest mkChalPreds
              ![S.N_recv_tot + 1, primQueryBudget S b] (mkWire (authGame S)) R_mk
              (AuthAdvOK S b) →
            let mk := mkAdvOf w R_mk (authGame S) A.1.run b.q_total (S.N_recv_tot + 1)
              (primQueryBudget S b)
            mk.Bounded →
            ∃ mkNat : PrfMsgKeysAdv,
              (mkNat.Bounded ∧ mkNat.q_prf ≤ S.N_recv_tot + 1 ∧
                mkNat.q_prim ≤ primQueryBudget S b) ∧
              PrfMsgKeysNativeRAMWithin w (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO)
                (pqxdhDescH authAdviceBudget D_A) mkNat ∧
              PrfMsgKeys P mk ≤ PrfMsgKeys P mkNat)
    (hInt : SetupFits32 S → authAdviceBudget < 2 ^ 80 →
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
      ∀ (b : QueryBudget) (w n T_A D_A : ℕ),
        let nIO := authNIO n
        RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
        RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → Fits w D_A →
        ∀ (A : BoundedAdv (AuthAdversary S) b),
          ExtGameAdvRAM (authSpec S) w n T_A b.q_total D_A A.1.run →
          ∀ R_int : OracleRAMTransducer,
            RAMRedForAbstract authAdviceBudget S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
              pqChalAnsBudget UnitInHonest IntAnsHonest intChalPreds
              ![S.N_recv_tot + 1, primQueryBudget S b] (intWire (authGame S)) R_int
              (AuthAdvOK S b) →
            let int := intAdvOf w R_int (authGame S) A.1.run b.q_total (S.N_recv_tot + 1)
              (primQueryBudget S b)
            int.Bounded →
            ∃ hmNat : PrfHmacAdv,
              (hmNat.Bounded ∧ hmNat.q_prf ≤ S.N_recv_tot + 1 ∧
                hmNat.q_prim ≤ primQueryBudget S b) ∧
              PrfHmacNativeRAMWithin w (pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO)
                (pqxdhDescH authAdviceBudget D_A) hmNat ∧
              PrfHmac P int ≤ PrfHmac P hmNat) :
    AuthTransducerLinks S authAdviceBudget :=
  ⟨hSig, auth_shcr_link_of_exec hExec (by decide), hGdh, hCk, hMk,
    auth_cpa_link_of_exec hExec (by decide), hInt⟩

/-! ## 6. Unconditional discharge of `Link2ExecSound` (`link2ExecSound`) -/

private theorem CoupPure.exists_left_of_mem_right {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {α β : Type} {Rel : α → β → Prop} {x : OracleComp spec α} {y : OracleComp spec β}
    (h : CoupPure Rel x y) {b : β} (hb : b ∈ support y) : ∃ a ∈ support x, Rel a b := by
  obtain ⟨J, rfl, rfl, hJR⟩ := h; rw [support_map, Set.mem_image] at hb
  obtain ⟨⟨a, _⟩, hp, rfl⟩ := hb; exact ⟨a, by rw [support_map]; exact Set.mem_image_of_mem Prod.fst hp, hJR _ hp⟩

private theorem w_mul_pqxdhTimeH_lt_pow {S : Setup} {b : QueryBudget} {w q_off T_A nIO : ℕ}
    (hqOff : q_off ≤ b.q_ro + b.q_roRoot)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) : w * pqxdhTimeH S b q_off T_A nIO < 2 ^ w := by
  have hW_lt : (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) < 2 ^ w := by
    unfold RAMWidthOK at hOK
    by_cases h0 : (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) = 0
    · have := Nat.two_pow_pos w; omega
    · exact (Nat.log_lt_iff_lt_pow (by decide) h0).1 (by omega)
  have hTimeLe : pqxdhTimeH S b q_off T_A nIO ≤ pqxdhAddrBudget S b T_A nIO :=
    Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge.pqxdhTimeH_le_addrBudget
      S b hqOff T_A nIO
  calc w * pqxdhTimeH S b q_off T_A nIO ≤ (w + 1) * pqxdhAddrBudget S b T_A nIO := Nat.mul_le_mul (Nat.le_succ w) hTimeLe
    _ ≤ (w + 1) * (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) := Nat.mul_le_mul_left _ (by omega)
    _ = (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) := Nat.mul_comm _ _
    _ < 2 ^ w := hW_lt

private theorem support_primBaseImpl_subset_restrictAnsAt {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) {α : Type} (M : OracleComp (unifSpec + primSpec) α) :
    support (simulateQ (primBaseImpl P) M) ⊆ support (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) M) := by
  have hFit : ∀ (q : primSpec.Domain) (a : primSpec.Range q), a ∈ support (primImpl P q) → ShortAnsAt primSpec pqPrimAnsBudget q a := by
    rw [pqPrimAnsBudget_eq_primAnsBudget]; exact primImpl_shortAnsAt hP hSpqr
  induction M using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind i _ ih =>
      intro y hy; dsimp only [primBaseImpl] at hy; rw [simulateQ_bind, mem_support_bind_iff] at hy
      obtain ⟨u, hu, hyu⟩ := hy; rw [simulateQ_bind, mem_support_bind_iff]
      rcases i with _ | pq
      · exact ⟨u, by simp [restrictAnsAt], ih u hyu⟩
      · rw [show simulateQ (QueryImpl.ofLift unifSpec ProbComp + primImpl P) (liftM ((unifSpec + primSpec).query (.inr pq))) = primImpl P pq by simp] at hu
        exact ⟨u, by rw [simulateQ_spec_query]; dsimp only [restrictAnsAt]; rw [support_map]; exact ⟨⟨u, hFit pq u hu⟩, by simp, rfl⟩, ih u hyu⟩

private theorem simulateQ_capQ0_prim_eq {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) {q_prim : ℕ} {α : Type}
    (X : OracleComp (unifSpec + primSpec) α)
    (hB : IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) X) (fun q => q.isRight = true) q_prim) :
    simulateQ (primBaseImpl P) (capQ₀ ![isPrimQuery₀] ![q_prim] X) = simulateQ (primBaseImpl P) X := by
  have hFit : ∀ (q : primSpec.Domain) (a : primSpec.Range q), a ∈ support (primImpl P q) → ShortAnsAt primSpec pqPrimAnsBudget q a := by
    rw [pqPrimAnsBudget_eq_primAnsBudget]; exact primImpl_shortAnsAt hP hSpqr
  exact simulateQ_capQ_eq_of_restrictAnsAt ![isPrimQuery₀] ![q_prim] (fun _ => default) hFit X fun ⟨k, hk⟩ => by
    cases k; exact isQueryBoundP_mono_pred _ (fun i hi => by cases i <;> exact hi) hB; omega

private theorem evalRAMPhase_eq_map_ramExec {r w T : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀) :
    evalRAMPhase (spec := primSpec) w RAMMacros.none p T snap bs =
      (fun o : Option (List Bool × RAMCfg r) => match o with | some (out, c') => (out, ⟨c'.data, c'.touched⟩) | none => ([], RAMSnapshot.empty r)) <$>
      ramExec (spec := primSpec) w p T c₀ := by
  unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad]; dsimp only; rw [map_eq_bind_pure_comp]
  exact bind_congr fun o => by rcases o with _ | ⟨_, _⟩ <;> rfl

private theorem linkChooseW_primBaseImpl_coup {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    {P_prim : Primitives} (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    {P_lk : Link2Params} {R : TwoStageRAMTransducer} {r_A : ℕ} {p_A : RAMProgram r_A}
    {T_A Sp_A T_H : ℕ} {counts : Fin 2 → ℕ}
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {dCh : Ch} {dOut : Out} {dIn₂ : In₂} {ans₀ : (t : G.Domain) → G.Range t} {chOK : Ch → Prop}
    {qInit qCD qRes qFin S_R : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    (Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2) (hL : PrimLink2Layout P_lk p_A)
    (hW : TwoStageNativeWire P_lk wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P_lk.w P_lk.n P_lk.nIO T_A T_H P_lk.bankSize P_lk.qFuel₁
      counts qInit qCD qRes qFin qPreK qPostK S_R) (hWT : P_lk.w * T_H < 2 ^ P_lk.w)
    (hHaltsA : RAMPhaseHaltsStepAt G P_lk.w p_A T_A P_lk.qFuel₁ Sp_A (fun _ => P_lk.n)
      (fun touched => ∀ a ∈ touched, a < P_lk.bankBase) (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hCanonA : RAMPhaseCanonQueriesWhere G P_lk.w (fun rawLen bs => rawLen ≤ P_lk.n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
      p_A T_A (fun _ => P_lk.n) (RAMSnapshot.empty r_A) (BitCodec.encode ()))
    (hChain : RAMStage1ChainHaltsByKind wire R P_lk.w RAMMacros.none 2 P_lk.qFuel₁ P_lk.qFuel₂
      counts qInit qCD qRes qFin qPreK qPostK P_lk.n P_lk.nIO S_R pqPrimAnsBudget pqPrimAnsBudget chOK)
    (hB_oaC : AdvGameBounded wire.game P_lk.qFuel₁ counts P_lk.n (clampGameAns P_lk.n ans₀ (evalOracleRAM P_lk.w RAMMacros.none p_A P_lk.dAOut T_A ())))
    {x₁ : In₁} (hx₁ : (BitCodec.encode x₁).length ≤ P_lk.nIO)
    (hQCapAll : ∀ x₂ : In₂, (BitCodec.encode x₂).length ≤ P_lk.nIO →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
          let (_, mid) ← R.eval1Kernel P_lk.w RAMMacros.none wire (fun _ => clampGameAns P_lk.n ans₀ (evalOracleRAM P_lk.w RAMMacros.none p_A P_lk.dAOut T_A ())) x₁ P_lk.qFuel₁
          R.eval2Kernel P_lk.w RAMMacros.none wire mid x₂ P_lk.qFuel₂) (fun q => q.isRight = true) (P_lk.caps₁ 0)) :
    CoupPure (fun (cm : Ch × RAMTransducerMid G Bool R.r) (cs : Ch × RAMSnapshot (linkRegs R.r (r_A + 2))) =>
        cm.1 = cs.1 ∧ chOK cm.1 ∧ MidRel P_lk R p_A T_A Sp_A counts wire ans₀ qRes qFin S_R qPostK cs.2 cm.2)
      (simulateQ (primBaseImpl P_prim) (R.eval1Kernel P_lk.w RAMMacros.none wire (fun _ => clampGameAns P_lk.n ans₀ (evalOracleRAM P_lk.w RAMMacros.none p_A P_lk.dAOut T_A ())) x₁ P_lk.qFuel₁))
      (simulateQ (primBaseImpl P_prim) (linkChooseW (W := primSpec) P_lk R p_A dCh T_H x₁)) := by
  obtain ⟨c₀, hLoad1, hCoup1⟩ := stage1_exec_coup Rk2 hL hW hSB hWT hHaltsA hCanonA hChain hB_oaC hx₁ hQCapAll
  have hFit : AnswersFitAt pqPrimAnsBudget (primImpl P_prim) := by rw [pqPrimAnsBudget_eq_primAnsBudget]; exact primImpl_shortAnsAt hP hSpqr
  have hSimCoup := coupPure_simulateQ_of_ansAt (primImpl P_prim) hCoup1 (allQueriesShortUnderAt_of_answersFitAt hFit _)
  let fChoose : Option (List Bool × RAMCfg (linkRegs R.r (r_A + 2))) → Ch × RAMSnapshot (linkRegs R.r (r_A + 2)) :=
    fun o => match o with | some (out, c') => (decodeOrDefault dCh out, ⟨c'.data, c'.touched⟩) | none => (decodeOrDefault dCh [], RAMSnapshot.empty _)
  have hChooseEq : simulateQ (primBaseImpl P_prim) (linkChooseW (W := primSpec) P_lk R p_A dCh T_H x₁) =
      fChoose <$> simulateQ (primBaseImpl P_prim) (ramExec (spec := primSpec) P_lk.w (linkProg1 P_lk R p_A) T_H c₀) := by
    unfold linkChooseW; rw [evalRAMPhase_eq_map_ramExec hLoad1, Functor.map_map, simulateQ_map]
    exact congrArg (· <$> _) (funext fun o => by rcases o with _ | ⟨_, _⟩ <;> rfl)
  rw [hChooseEq]; unfold primBaseImpl
  simpa only [id_map] using CoupPure.map id fChoose hSimCoup.symm fun cm res hRel => by
    obtain ⟨out_L, c_end, rfl, _, _, _, ⟨ch, tail, hDecCh, hChEq, hChOK⟩, hMid⟩ := hRel
    dsimp only [fChoose, id_eq]; rw [show decodeOrDefault dCh out_L = ch by simp [decodeOrDefault, hDecCh], hChEq]
    exact ⟨rfl, hChEq ▸ hChOK, hMid⟩

private theorem linkFindW_primBaseImpl_eq {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]
    {In₁ Ch In₂ Out : Type} [BitCodec In₁] [BitCodec Ch] [BitCodec In₂] [BitCodec Out]
    {P_prim : Primitives} (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    {P_lk : Link2Params} {R : TwoStageRAMTransducer} {r_A : ℕ} {p_A : RAMProgram r_A}
    {T_A Sp_A T_H : ℕ} {counts : Fin 2 → ℕ}
    {wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec In₁ Ch In₂ Unit Bool Out}
    {dCh : Ch} {dOut : Out} {dIn₂ : In₂} {ans₀ : (t : G.Domain) → G.Range t}
    {qInit qCD qRes qFin S_R : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    (Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2) (hL : PrimLink2Layout P_lk p_A)
    (hW : TwoStageNativeWire P_lk wire dCh dOut dIn₂ ans₀)
    (hSB : PrimStepBudget wire.game R P_lk.w P_lk.n P_lk.nIO T_A T_H P_lk.bankSize P_lk.qFuel₁
      counts qInit qCD qRes qFin qPreK qPostK S_R)
    {snap₁ : RAMSnapshot (linkRegs R.r (r_A + 2))} {mid : RAMTransducerMid G Bool R.r}
    (hMid : MidRel P_lk R p_A T_A Sp_A counts wire ans₀ qRes qFin S_R qPostK snap₁ mid)
    {x₂ : In₂} (hx₂ : (BitCodec.encode x₂).length ≤ P_lk.nIO) :
    simulateQ (primBaseImpl P_prim) (R.eval2Kernel P_lk.w RAMMacros.none wire mid x₂ P_lk.qFuel₂) =
      simulateQ (primBaseImpl P_prim) (linkFindW (W := primSpec) P_lk R p_A dOut T_H snap₁ x₂) := by
  obtain ⟨c₀, hLoad2, hCoup2⟩ := stage2_exec_coup Rk2 hL hW hSB hMid hx₂
  have hFit : AnswersFitAt pqPrimAnsBudget (primImpl P_prim) := by rw [pqPrimAnsBudget_eq_primAnsBudget]; exact primImpl_shortAnsAt hP hSpqr
  have hSimCoup := coupPure_simulateQ_of_ansAt (primImpl P_prim) hCoup2 (allQueriesShortUnderAt_of_answersFitAt hFit _)
  let fFind : Option (List Bool × RAMCfg (linkRegs R.r (r_A + 2))) → Out :=
    fun o => match o with | some (out, _) => decodeOrDefault dOut out | none => decodeOrDefault dOut []
  have hFindEq : simulateQ (primBaseImpl P_prim) (linkFindW (W := primSpec) P_lk R p_A dOut T_H snap₁ x₂) =
      fFind <$> simulateQ (primBaseImpl P_prim) (ramExec (spec := primSpec) P_lk.w (linkProg2 P_lk R p_A) T_H c₀) := by
    unfold linkFindW; rw [evalRAMPhase_eq_map_ramExec hLoad2, Functor.map_map, simulateQ_map]
    exact congrArg (· <$> _) (funext fun o => by rcases o with _ | ⟨_, _⟩ <;> rfl)
  rw [hFindEq]; unfold primBaseImpl; refine CoupPure.eq ?_
  simpa only [id_map] using CoupPure.map id fFind hSimCoup.symm fun out res hRel => by
    obtain ⟨out_L, _, rfl, _, _, _, y, _, hDecOut, hyEq⟩ := hRel
    dsimp only [fFind, id_eq]; rw [show decodeOrDefault dOut out_L = y by simp [decodeOrDefault, hDecOut], hyEq]

private def shcrUncapped {ι : Type} {G : OracleSpec ι} (w : ℕ) (R : TwoStageRAMTransducer) (g : GameWireCodec G)
    (oa : OracleComp (unifSpec + G) Bool) (q q_prim : ℕ) : KemShCrAdv where
  State := RAMTransducerMid G Bool R.r
  choosePk pk sk := R.eval1Kernel w RAMMacros.none (shcrWire g) (fun _ => oa) (pk, sk) q
  findCollision st ss ct := R.eval2Kernel w RAMMacros.none (shcrWire g) st (ss, ct) q
  q_prim := q_prim

private def cpaUncapped {ι : Type} {G : OracleSpec ι} (w : ℕ) (R : TwoStageRAMTransducer) (g : GameWireCodec G)
    (oa : OracleComp (unifSpec + G) Bool) (q q_prim : ℕ) : AeadIndCpaAdv where
  State := RAMTransducerMid G Bool R.r
  choose := (fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)) <$> R.eval1Kernel w RAMMacros.none (cpaWire g) (fun _ => oa) () q
  dist st c? := R.eval2Kernel w RAMMacros.none (cpaWire g) st c? q
  q_prim := q_prim

private theorem shcr_in1_honest_and_len {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) {pk sk : Bytes}
    (hks : (pk, sk) ∈ support (sampleKemKeyGen P)) : ShcrIn₁Honest (pk, sk) ∧ (BitCodec.encode (pk, sk)).length ≤ ramWireMin := by
  unfold sampleKemKeyGen at hks; rcases (mem_support_bind_iff _ _ _).1 hks with ⟨seed, _, hEq⟩
  simp only [support_pure, Set.mem_singleton_iff] at hEq; have hk := hP.kemKeyGen_valid seed
  have hpk : pk.length = kyberPkLen := by have h1 := congrArg Prod.fst hEq; dsimp only at h1; rw [h1]; exact hk.1
  have hsk : sk.length = 3168 := by have h2 := congrArg Prod.snd hEq; dsimp only at h2; rw [h2]; exact hk.2
  dsimp only [kyberPkLen] at hpk; refine ⟨⟨hpk.le, hsk.le⟩, ?_⟩
  rw [encode_prod_len, encode_bytes_len, encode_bytes_len, hpk, hsk]; decide

private theorem shcr_in2_honest_and_len {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) {pk' r ss ct : Bytes}
    (hEnc : P.kemEncaps pk' r = some (ss, ct)) : ShcrIn₂Honest pk' (ss, ct) ∧ (BitCodec.encode (ss, ct)).length ≤ ramWireMin := by
  have hk := hP.kemEncaps_len pk' r ss ct hEnc
  exact ⟨⟨hk.1, hk.2⟩, by rw [encode_prod_len, encode_bytes_len, encode_bytes_len, hk.1, hk.2]; decide⟩

private theorem simQ_capQ0_bridge_eq {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P) {k : ℕ} {α : Type} (c : OracleComp (unifSpec + primSpec) α)
    (hB : IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) c) (fun q => q.isRight = true) k) :
    simulateQ (primBaseImpl P) (capQ₀ ![isPrimQuery₀] ![k]
      (simulateQ (unifBridge primSpec).toQueryImpl c)) = simulateQ (primBaseImpl P) c := by
  rw [simulateQ_unifBridge]; exact simulateQ_capQ0_prim_eq hP hSpqr _ hB

private theorem shcr_exec_thm (S : Setup) :
    ∀ {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
      [BitCodec (Σ q : G.Domain, G.Range q)] {D_red : ℕ} {P : Primitives},
      CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
      ∀ {b : QueryBudget} {w n nIO q_off T_A : ℕ} {counts : Fin 2 → ℕ}
        {g : GameWireCodec G} {oa : OracleComp (unifSpec + G) Bool}
        {advOK : OracleComp (unifSpec + G) Bool → Prop}
        {r_A : ℕ} {p_A : RAMProgram r_A} {dAOut : Bool} {Sp_A : ℕ}
        (dAnsBits : List Bool) {R : TwoStageRAMTransducer},
        LawfulBitCodec G.Domain → (∀ t : G.Domain, 1 ≤ (BitCodec.encode t).length) →
        (∀ (q : G.Domain) (a : G.Range q),
          BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a) →
        g.encQ = BitCodec.encode → (∀ t : G.Domain, g.kind t < 2) →
        (∃ ans₀ : (t : G.Domain) → G.Range t, ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t)) →
        RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax → n + 2 ^ 18 ≤ nIO →
        q_off ≤ b.q_ro + b.q_roRoot →
        RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → p_A.length < 2 ^ w → dAnsBits.length ≤ 8 →
        (RAMPhaseHaltsStepAt G w p_A T_A b.q_total Sp_A (fun _ => n)
          (fun touched => ∀ a ∈ touched, a < 2 ^ (w - 4))
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
          (RAMSnapshot.empty r_A) (BitCodec.encode ()) ∧
         RAMPhaseCanonQueriesWhere G w
          (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
          p_A T_A (fun _ => n) (RAMSnapshot.empty r_A) (BitCodec.encode ()) ∧
         eqOnAnsAt (spec := G) (fun _ => n) (evalOracleRAM w RAMMacros.none p_A dAOut T_A ()) oa ∧
         AdvGameBounded g b.q_total counts n oa ∧ advOK oa ∧
         (∀ oa' : OracleComp (unifSpec + G) Bool,
           (∀ (p : (unifSpec + G).Domain → Prop) [DecidablePred p] (k : ℕ),
             oa.IsQueryBoundP p k → oa'.IsQueryBoundP p k) → advOK oa')) →
        RAMRed2ForAbstract D_red S b w n nIO q_off counts ShcrIn₁Honest ShcrIn₂Honest
          (primQueryBudget S b) (shcrWire g) R (fun _ => True) advOK →
        let T_H := pqxdhTimeH S b q_off T_A nIO
        let P_lk := mkPrimLink2Params w n nIO b.q_total (primQueryBudget S b) dAOut dAnsBits
          (BitCodec.encode ([] : Bytes)) (BitCodec.encode ([] : Bytes))
        (∃ Sp : ℕ, ∀ x₁ : Bytes × Bytes, (BitCodec.encode x₁).length ≤ ramWireMin →
          RAMPhaseHaltsStepAt primSpec w (linkProg1 P_lk R p_A) T_H (primQueryBudget S b) Sp
            primAnsBudget (fun _ => True)
            (fun out σ =>
              (∃ c rem, BitCodec.decode (α := Bytes) out = some (c, rem)) ∧
              ∀ x₂ : Bytes × Bytes, (BitCodec.encode x₂).length ≤ ramWireMin →
                RAMPhaseHaltsStepAt primSpec w (linkProg2 P_lk R p_A) T_H (primQueryBudget S b) Sp
                  primAnsBudget (fun _ => True)
                  (fun out' _ => ∃ y rem, BitCodec.decode (α := Bytes) out' = some (y, rem))
                  σ (BitCodec.encode x₂))
            (RAMSnapshot.empty _) (BitCodec.encode x₁)) ∧
        KemShCr P (shcrAdvOf w R g oa b.q_total (primQueryBudget S b)) ≤
          KemShCr P (mkShcrNat P_lk R p_A T_H (primQueryBudget S b)) := by
  intro ιG G _ _ _ D_red P hP hSpqr b w n nIO q_off T_A counts g oa advOK r_A p_A dAOut Sp_A
    dAnsBits R hLawG hEncPos hSigG hEncQ hKindLt ⟨ans₀, hAns0⟩ hw hnMin hnMax hnIO hqOff hOK hPLen
    hdAns8 ⟨hHaltsA, hCanonA, hEqOA, hBoundedOA, hAdvOK_oa, hAdvOK_mono⟩ hOK_red T_H P_lk
  obtain ⟨T_unif, T_split, qInit, qCD, qRes, qFin, qPreK, qPostK,
    hUnifB, hSplitB, htPreLe, _, hTotUnif, hKind2, hChain⟩ := hOK_red.res.budgetAndChain
  have Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2 := ⟨hKind2.1, hKind2.2.1⟩
  have hL : PrimLink2Layout P_lk p_A :=
    mkPrimLink2Layout p_A hw hnMin hnMax hnIO hOK hPLen hdAns8 (by decide) (by decide)
  have hSB := mkPrimStepBudget (wire := shcrWire g) hw hnMin hnIO hqOff hOK hUnifB hSplitB htPreLe hTotUnif hKind2
  have hdIn2 : (BitCodec.encode (([] : Bytes), ([] : Bytes))).length ≤ P_lk.nIO :=
    le_trans (by decide : (BitCodec.encode (([] : Bytes), ([] : Bytes))).length ≤ ramWireMin)
      (by dsimp [P_lk, mkPrimLink2Params]; omega)
  have hW : TwoStageNativeWire P_lk (shcrWire g) ([] : Bytes) ([] : Bytes) (([] : Bytes), ([] : Bytes)) ans₀ :=
    ⟨hLawG, hEncPos, hSigG, hEncQ, hKindLt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdIn2, hAns0⟩
  have hWT : P_lk.w * T_H < 2 ^ P_lk.w := w_mul_pqxdhTimeH_lt_pow hqOff hOK
  have hdAnsN : dAnsBits.length ≤ n := by unfold ramWireMin at hnMin; omega
  let oa_C := clampGameAns n ans₀ (evalOracleRAM w RAMMacros.none p_A dAOut T_A ())
  have hEqOAC := clampGameAns_eqOnAnsAt hSigG (ans₀ := ans₀) _ oa hEqOA
  have hB_oaC : AdvGameBounded (shcrWire g).game b.q_total counts n oa_C :=
    clampGameAns_advGameBounded hSigG hAns0 hdAnsN hEqOA hBoundedOA
  have hOK_oaC : advOK oa_C := hAdvOK_mono oa_C fun p _ k h =>
    clampGameAns_isQueryBoundP hSigG hAns0 hdAnsN p _ _ hEqOA h
  have hHaltsA' : RAMPhaseHaltsStepAt G P_lk.w p_A T_A P_lk.qFuel₁ Sp_A (fun _ => P_lk.n)
      (fun touched => ∀ a ∈ touched, a < P_lk.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()) := by rwa [hL.hBankBaseEq]
  have hWireLeNIO : ∀ {bs : List Bool}, bs.length ≤ ramWireMin → bs.length ≤ nIO := fun h => by omega
  refine ⟨⟨P_lk.memTop, fun x₁ hx₁ => ?_⟩, le_of_eq ?_⟩
  · obtain ⟨c₀, hLoad1, hRun1⟩ := link12_haltsStepAt Rk2 hL hW hSB hWT hHaltsA' hCanonA hChain hB_oaC
      (hWireLeNIO hx₁) (fun x₂ hx₂ => hOK_red.res.queryCaps x₁ x₂ (hWireLeNIO hx₁) hx₂ oa_C hB_oaC hOK_oaC)
    exact ⟨c₀, hLoad1, ramRunHaltsAt_mono_post
      (fun _ _ hp => ⟨let ⟨c, rem, hD, _⟩ := hp.1; ⟨c, rem, hD⟩, fun x₂ hx₂ => hp.2 x₂ (hWireLeNIO hx₂)⟩)
      T_H c₀ hRun1⟩
  · have hEq1 : KemShCr P (shcrAdvOf w R g oa b.q_total (primQueryBudget S b)) =
        KemShCr P (shcrUncapped w R g oa b.q_total (primQueryBudget S b)) := by
      refine kemShCr_eq_of_primBaseImpl_coup P _ _ (fun _ s₁ s₂ => s₁ = s₂) (fun pk sk hks => ?_)
        (fun pk sk _ st₁ st₂ _ ss ct hks hMem₂ hStEq _ hEnc => ?_)
      · have hCap12 := hOK_red.res.queryCaps (pk, sk) (([], []) : Bytes × Bytes)
          (hWireLeNIO (shcr_in1_honest_and_len hP hks).2) hdIn2 oa hBoundedOA hAdvOK_oa
        rw [simulateQ_bind] at hCap12
        refine CoupPure.mono (CoupPure.of_eq ?_) (fun _ _ h => by subst h; exact ⟨rfl, rfl⟩)
        exact simQ_capQ0_bridge_eq hP hSpqr _ (isQueryBoundP_of_bind_left _ _ _ hCap12)
      · subst hStEq
        have hCap12 := hOK_red.res.queryCaps (pk, sk) (ss, ct)
          (hWireLeNIO (shcr_in1_honest_and_len hP hks).2) (hWireLeNIO (shcr_in2_honest_and_len hP hEnc).2)
          oa hBoundedOA hAdvOK_oa
        rw [simulateQ_bind] at hCap12
        have hCap2 := isQueryBoundP_of_bind_right_mem_support _ _ _
          (support_primBaseImpl_subset_restrictAnsAt hP hSpqr _ hMem₂) hCap12
        exact simQ_capQ0_bridge_eq hP hSpqr _ hCap2
    have hEq2 : KemShCr P (shcrUncapped w R g oa_C b.q_total (primQueryBudget S b)) =
        KemShCr P (shcrUncapped w R g oa b.q_total (primQueryBudget S b)) :=
      kemShCr_eq_of_primBaseImpl_coup P _ _ (MidHonestRel (shcrWire g) R w b.q_total n ShcrIn₂Honest)
        (fun pk sk hks => eval1Kernel_honest_coup hP hSpqr hSigG hEncQ hKindLt hEqOAC hBoundedOA
          hOK_red.res.honestResp (shcr_in1_honest_and_len hP hks).1)
        (fun _ _ _ _ _ _ _ _ _ _ hMid _ hEnc =>
          eval2Kernel_honest_eq hP hSpqr hSigG hEncQ hKindLt (shcr_in2_honest_and_len hP hEnc).1 hMid)
    have hEq3 : KemShCr P (shcrUncapped w R g oa_C b.q_total (primQueryBudget S b)) =
        KemShCr P (mkShcrNat P_lk R p_A T_H (primQueryBudget S b)) :=
      kemShCr_eq_of_primBaseImpl_coup P _ _
        (fun _ mid snap₁ => MidRel P_lk R p_A T_A Sp_A counts (shcrWire g) ans₀ qRes qFin
          (min T_unif T_split + nIO + 2) qPostK snap₁ mid)
        (fun pk sk hks => CoupPure.mono (linkChooseW_primBaseImpl_coup hP hSpqr Rk2 hL hW hSB hWT
          hHaltsA' hCanonA hChain hB_oaC (hWireLeNIO (shcr_in1_honest_and_len hP hks).2)
          (fun x₂ hx₂ => hOK_red.res.queryCaps (pk, sk) x₂ (hWireLeNIO (shcr_in1_honest_and_len hP hks).2) hx₂ oa_C hB_oaC hOK_oaC))
          fun _ _ h => ⟨h.1, h.2.2⟩)
        (fun _ _ _ _ _ _ _ _ _ _ hMid _ hEnc =>
          linkFindW_primBaseImpl_eq hP hSpqr Rk2 hL hW hSB hMid (hWireLeNIO (shcr_in2_honest_and_len hP hEnc).2))
    exact hEq1.trans (hEq2.symm.trans hEq3)

private theorem cpa_exec_thm (S : Setup) :
    ∀ {D_red : ℕ} {P : Primitives},
      CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
      ∀ {b : QueryBudget} {w n T_A : ℕ}
        {oa : OracleComp (unifSpec + authSpec S) Bool}
        {r_A : ℕ} {p_A : RAMProgram r_A} {dAOut : Bool} {Sp_A : ℕ}
        (dAnsBits : List Bool) {R : TwoStageRAMTransducer},
        let nIO := authNIO n
        (∃ ans₀ : (t : (authSpec S).Domain) → (authSpec S).Range t,
          ∀ t : (authSpec S).Domain, dAnsBits = BitCodec.encode (ans₀ t)) →
        RAMWordWindow w → authWireMin ≤ n → n ≤ ramWireMax →
        RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO → p_A.length < 2 ^ w → dAnsBits.length ≤ 8 →
        (RAMPhaseHaltsStepAt (authSpec S) w p_A T_A b.q_total Sp_A (fun _ => n)
          (fun touched => ∀ a ∈ touched, a < 2 ^ (w - 4))
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
          (RAMSnapshot.empty r_A) (BitCodec.encode ()) ∧
         RAMPhaseCanonQueriesWhere (authSpec S) w
          (fun rawLen bs => rawLen ≤ n ∧ ∃ q : (authSpec S).Domain, bs = BitCodec.encode q)
          p_A T_A (fun _ => n) (RAMSnapshot.empty r_A) (BitCodec.encode ()) ∧
         eqOnAnsAt (spec := authSpec S) (fun _ => n) (evalOracleRAM w RAMMacros.none p_A dAOut T_A ()) oa ∧
         AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa ∧ AuthAdvOK S b oa) →
        RAMRed2ForAbstract D_red S b w n nIO (b.q_ro + b.q_roRoot) (authKindCounts b)
          UnitInHonest CpaIn₂Honest (primQueryBudget S b) (cpaWire (authGame S)) R (cpaChOK n)
          (AuthAdvOK S b) →
        let T_H := pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO
        let P_lk := mkPrimLink2Params w n nIO b.q_total (primQueryBudget S b) dAOut dAnsBits
          (BitCodec.encode (([] : Bytes), ([] : Bytes), ([] : Bytes))) (BitCodec.encode false)
        (∃ Sp : ℕ, ∀ x₁ : Unit, (BitCodec.encode x₁).length ≤ 0 →
          RAMPhaseHaltsStepAt primSpec w (linkProg1 P_lk R p_A) T_H (primQueryBudget S b) Sp
            primAnsBudget (fun _ => True)
            (fun out σ =>
              (∃ c rem, BitCodec.decode (α := Bytes × Bytes × Bytes) out = some (c, rem) ∧ cpaChOK n c) ∧
              ∀ x₂ : Option Bytes, (BitCodec.encode x₂).length ≤ n + 2 ^ 16 →
                RAMPhaseHaltsStepAt primSpec w (linkProg2 P_lk R p_A) T_H (primQueryBudget S b) Sp
                  primAnsBudget (fun _ => True)
                  (fun out' _ => ∃ y rem, BitCodec.decode (α := Bool) out' = some (y, rem))
                  σ (BitCodec.encode x₂))
            (RAMSnapshot.empty _) (BitCodec.encode x₁)) ∧
        AeadIndCpa P (cpaAdvOf w R (authGame S) oa b.q_total (primQueryBudget S b)) ≤
          AeadIndCpa P (mkCpaNat P_lk R p_A n T_H (primQueryBudget S b)) := by
  intro D_red P hP hSpqr b w n T_A oa r_A p_A dAOut Sp_A dAnsBits R nIO ⟨ans₀, hAns0⟩
    hw hnAuth hnMax hOK hPLen hdAns8 ⟨hHaltsA, hCanonA, hEqOA, hBoundedOA, hAdvOK_oa⟩ hOK_red T_H P_lk
  have hnMin : ramWireMin ≤ n := by unfold ramWireMin; unfold authWireMin at hnAuth; omega
  have hnIO : n + 2 ^ 18 ≤ nIO := Nat.le_max_left (n + 2 ^ 18) (2 ^ 20)
  have hEncPos : ∀ t : (authSpec S).Domain, 1 ≤ (BitCodec.encode t).length := fun t => by
    cases t <;> (simp only [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, List.length_append, List.length_cons, List.length_nil]; omega)
  have hSigG : ∀ (q : (authSpec S).Domain) (a : (authSpec S).Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', (authSpec S).Range q') = BitCodec.encode q ++ BitCodec.encode a := fun _ _ => rfl
  have hKindLt : ∀ t : (authSpec S).Domain, (authGame S).kind t < 2 := fun t => (authQueryKind t).isLt
  obtain ⟨T_unif, T_split, qInit, qCD, qRes, qFin, qPreK, qPostK,
    hUnifB, hSplitB, htPreLe, _, hTotUnif, hKind2, hChain⟩ := hOK_red.res.budgetAndChain
  have Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2 := ⟨hKind2.1, hKind2.2.1⟩
  let dCh : Bytes × Bytes × Bytes := ([], [], [])
  have hL : PrimLink2Layout P_lk p_A :=
    mkPrimLink2Layout p_A hw hnMin hnMax hnIO hOK hPLen hdAns8 (by decide) (by decide)
  have hSB := mkPrimStepBudget (wire := cpaWire (authGame S)) hw hnMin hnIO le_rfl hOK hUnifB hSplitB htPreLe hTotUnif hKind2
  have hdIn2 : (BitCodec.encode (none : Option Bytes)).length ≤ P_lk.nIO := by change 1 ≤ nIO; omega
  have hW : TwoStageNativeWire P_lk (cpaWire (authGame S)) dCh false (none : Option Bytes) ans₀ :=
    ⟨lawful_authQuery S, hEncPos, hSigG, rfl, hKindLt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdIn2, hAns0⟩
  have hWT : P_lk.w * T_H < 2 ^ P_lk.w := w_mul_pqxdhTimeH_lt_pow le_rfl hOK
  have hdAnsN : dAnsBits.length ≤ n := by unfold ramWireMin at hnMin; omega
  let oa_C := clampGameAns n ans₀ (evalOracleRAM w RAMMacros.none p_A dAOut T_A ())
  have hEqOAC := clampGameAns_eqOnAnsAt hSigG (ans₀ := ans₀) _ oa hEqOA
  have hB_oaC : AdvGameBounded (cpaWire (authGame S)).game b.q_total (authKindCounts b) n oa_C :=
    clampGameAns_advGameBounded hSigG hAns0 hdAnsN hEqOA hBoundedOA
  have hOK_oaC : AuthAdvOK S b oa_C := clampGameAns_authAdvOK hAns0 hdAnsN hEqOA hAdvOK_oa
  have hHaltsA' : RAMPhaseHaltsStepAt (authSpec S) P_lk.w p_A T_A P_lk.qFuel₁ Sp_A (fun _ => P_lk.n)
      (fun touched => ∀ a ∈ touched, a < P_lk.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()) := by rwa [hL.hBankBaseEq]
  have hx1_0 : (BitCodec.encode ()).length ≤ P_lk.nIO := Nat.zero_le _
  have hIn2LeNIO : ∀ {bs : List Bool}, bs.length ≤ n + 2 ^ 16 → bs.length ≤ nIO := fun h => by omega
  refine ⟨⟨P_lk.memTop, fun x₁ _ => ?_⟩, le_of_eq ?_⟩
  · cases x₁
    obtain ⟨c₀, hLoad1, hRun1⟩ := link12_haltsStepAt Rk2 hL hW hSB hWT hHaltsA' hCanonA hChain hB_oaC hx1_0
      (fun x₂ hx₂ => hOK_red.res.queryCaps () x₂ hx1_0 hx₂ oa_C hB_oaC hOK_oaC)
    exact ⟨c₀, hLoad1, ramRunHaltsAt_mono_post (fun _ _ hp => ⟨hp.1, fun x₂ hx₂ => hp.2 x₂ (hIn2LeNIO hx₂)⟩) T_H c₀ hRun1⟩
  · have hCoupExec1 := linkChooseW_primBaseImpl_coup hP hSpqr Rk2 hL hW hSB hWT hHaltsA' hCanonA
      hChain hB_oaC hx1_0 (fun x₂ hx₂ => hOK_red.res.queryCaps () x₂ hx1_0 hx₂ oa_C hB_oaC hOK_oaC)
    have hCoupHon1 := eval1Kernel_honest_coup (x₁ := ()) hP hSpqr hSigG rfl hKindLt hEqOAC hBoundedOA
      hOK_red.res.honestResp trivial
    have hCtLen : ∀ (bBit : Bool) mk ad m0 m1,
        (P.aeadEnc mk ad (if bBit then m1 else m0)).length ≤ (if bBit then m1 else m0).length + 24 :=
      fun bBit mk ad m0 m1 => aeadEnc_byte_len_le hP mk ad (if bBit then m1 else m0)
    have hCtEncLe : ∀ (bBit : Bool) mk ad m0 m1, cpaChOK n (ad, m0, m1) →
        (BitCodec.encode (some (P.aeadEnc mk ad (if bBit then m1 else m0)))).length ≤ nIO := by
      intro bBit mk ad m0 m1 ⟨hm0, hm1⟩
      rw [encode_option_some_len, encode_bytes_len]; have := hCtLen bBit mk ad m0 m1; cases bBit <;> dsimp at * <;> omega
    have hEq3 : AeadIndCpa P (cpaUncapped w R (authGame S) oa_C b.q_total (primQueryBudget S b)) =
        AeadIndCpa P (mkCpaNat P_lk R p_A n T_H (primQueryBudget S b)) := by
      refine aeadIndCpa_eq_of_primBaseImpl_coup P _ _
        (fun _ mid snap₁ => MidRel P_lk R p_A T_A Sp_A (authKindCounts b) (cpaWire (authGame S)) ans₀ qRes qFin
          (min T_unif T_split + nIO + 2) qPostK snap₁ mid) ?_
        (fun bBit mk ad m0 m1 _ _ _ hMemNat _ hMid => ?_)
      · dsimp only [cpaUncapped, mkCpaNat, linkChooseWCpa]; rw [simulateQ_map, Functor.map_map, simulateQ_map]
        refine CoupPure.map (fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2))
          (fun cs => let ch' := clampCpa n cs.1; (ch'.1, ch'.2.1, ch'.2.2, cs.2)) hCoupExec1 ?_
        intro r cs ⟨hChEq, hChOK, hMid⟩
        dsimp only; rw [← hChEq, clampCpa_eq_self hChOK]; exact ⟨rfl, rfl, rfl, hMid⟩
      · have hChOK : cpaChOK n (ad, m0, m1) := by
          have hMemNat' : (ad, m0, m1, (_ : RAMSnapshot (linkRegs R.r (r_A + 2)))) ∈ support
              (simulateQ (primBaseImpl P) ((fun cs => (cs.1.1, cs.1.2.1, cs.1.2.2, cs.2)) <$>
                linkChooseWCpa P_lk R p_A n T_H ())) := hMemNat
          rw [simulateQ_map, support_map, Set.mem_image] at hMemNat'
          obtain ⟨⟨⟨ad', m0', m1'⟩, _⟩, hMemW, hT⟩ := hMemNat'
          dsimp only [linkChooseWCpa] at hMemW
          rw [simulateQ_map, support_map, Set.mem_image] at hMemW
          obtain ⟨⟨ch₀, _⟩, _, hCl⟩ := hMemW
          have hEq : clampCpa n ch₀ = (ad, m0, m1) := by
            dsimp only at hCl hT; rcases Prod.mk.inj hT with ⟨rfl, h2⟩
            rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, _⟩; exact (Prod.mk.inj hCl).1
          rw [← hEq]; exact clampCpa_cpaChOK n ch₀
        exact linkFindW_primBaseImpl_eq hP hSpqr Rk2 hL hW hSB hMid (hCtEncLe bBit mk ad m0 m1 hChOK)
    have hEq2 : AeadIndCpa P (cpaUncapped w R (authGame S) oa_C b.q_total (primQueryBudget S b)) =
        AeadIndCpa P (cpaUncapped w R (authGame S) oa b.q_total (primQueryBudget S b)) := by
      refine aeadIndCpa_eq_of_primBaseImpl_coup P _ _
        (MidHonestRel (cpaWire (authGame S)) R w b.q_total n CpaIn₂Honest) ?_
        (fun bBit mk ad m0 m1 _ _ _ _ _ hMid => ?_)
      · dsimp only [cpaUncapped]; rw [simulateQ_map, simulateQ_map]
        refine CoupPure.map (fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2))
          (fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)) hCoupHon1 ?_
        rintro ⟨⟨ad₁, m0₁, m1₁⟩, mid₁⟩ ⟨⟨ad₂, m0₂, m1₂⟩, mid₂⟩ ⟨hChEq, hMid⟩
        rcases Prod.mk.inj hChEq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl, hMid⟩
      · refine eval2Kernel_honest_eq hP hSpqr hSigG rfl hKindLt (fun ct hSome => ?_) hMid
        injection hSome with hEqCt; subst hEqCt; have := hCtLen bBit mk ad m0 m1; cases bBit <;> dsimp at * <;> omega
    have hEq1 : AeadIndCpa P (cpaAdvOf w R (authGame S) oa b.q_total (primQueryBudget S b)) =
        AeadIndCpa P (cpaUncapped w R (authGame S) oa b.q_total (primQueryBudget S b)) := by
      refine aeadIndCpa_eq_of_primBaseImpl_coup P _ _ (fun _ s₁ s₂ => s₁ = s₂) ?_
        (fun bBit mk ad m0 m1 st₁ st₂ _ hMem₂ _ hStEq => ?_)
      · have hCap12 := hOK_red.res.queryCaps () (none : Option Bytes) hx1_0 hdIn2 oa hBoundedOA hAdvOK_oa
        rw [simulateQ_bind] at hCap12
        refine CoupPure.mono (CoupPure.of_eq ?_) (fun _ _ h => by subst h; exact ⟨rfl, rfl, rfl, rfl⟩)
        dsimp only [cpaAdvOf, cpaUncapped]; rw [map_eq_bind_pure_comp, simulateQ_bind, simulateQ_bind]
        exact congrArg (· >>= _) (simQ_capQ0_bridge_eq hP hSpqr _ (isQueryBoundP_of_bind_left _ _ _ hCap12))
      · have hMemK : ((ad, m0, m1), (st₂ : RAMTransducerMid (authSpec S) Bool R.r)) ∈ support
            (simulateQ (primBaseImpl P) (R.eval1Kernel w RAMMacros.none (cpaWire (authGame S)) (fun _ => oa) () b.q_total)) := by
          have hMem₂' : (ad, m0, m1, (st₂ : RAMTransducerMid (authSpec S) Bool R.r)) ∈ support
              (simulateQ (primBaseImpl P) ((fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)) <$>
                R.eval1Kernel w RAMMacros.none (cpaWire (authGame S)) (fun _ => oa) () b.q_total)) := hMem₂
          rw [simulateQ_map, support_map, Set.mem_image] at hMem₂'
          obtain ⟨⟨⟨ad', m0', m1'⟩, st₂'⟩, hK, hT⟩ := hMem₂'
          rcases Prod.mk.inj hT with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩; exact hK
        subst hStEq
        obtain ⟨cm_C, hMemOAC, hChEqC, _⟩ := CoupPure.exists_left_of_mem_right hCoupHon1 hMemK
        obtain ⟨_, _, _, hChOKC, _⟩ := CoupPure.exists_left_of_mem_right hCoupExec1.symm hMemOAC
        have hChOK : cpaChOK n (ad, m0, m1) := by dsimp only at hChEqC; rwa [← hChEqC]
        have hCap12 := hOK_red.res.queryCaps () (some (P.aeadEnc mk ad (if bBit then m1 else m0)))
          hx1_0 (hCtEncLe bBit mk ad m0 m1 hChOK) oa hBoundedOA hAdvOK_oa
        rw [simulateQ_bind] at hCap12
        have hCap2 := isQueryBoundP_of_bind_right_mem_support _ _ _
          (support_primBaseImpl_subset_restrictAnsAt hP hSpqr _ hMemK) hCap12
        exact simQ_capQ0_bridge_eq hP hSpqr _ hCap2
    exact hEq1.trans (hEq2.symm.trans hEq3)

/-- **Unconditional two-stage native linker soundness (`link2ExecSound`):**
discharges `Link2ExecSound S` for all `Setup`s using `std3` axioms only (`propext`,
`Classical.choice`, `Quot.sound`), closing all three 2-stage arms of Lemma 1 (`KeyInd.shcr_link`,
`Auth.shcr_link`, and `Auth.cpa_link`). -/
theorem link2ExecSound (S : Setup) : Link2ExecSound S :=
  ⟨shcr_exec_thm S, cpa_exec_thm S⟩

end Computational.Proofs.WordRAM.Link.PqxdhLink2Witness
