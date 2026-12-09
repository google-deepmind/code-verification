/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompiledHaltedAssembly  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Session.WireBijIso

/-!
# Concrete Hole Discharges & Query-Codec Specifications for `redsHalted` (`HaltedNativeHolesInst`)

Untrusted, proofs only (`Computational/Proofs/`). Provides `RAMWidthOK`/`sessionIOBound` helpers,
`SpqrSplitInlineOp` / `TwoUncoveredInlineOps` / `extraTblOfTwoOps`, and `CompKindQueryCodecSpec` /
`PrefixLiftQueryCodecSpec` with honest-answer bridges.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMMacros RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum
  restrictAnsAt)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded keyIndAnsBudget)
open _root_.CryptoGames.SM (RecvResult)
open CryptoVerification.E2E (bhModelSmDefault)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle sessionAnsSlack sessionGameAnsBound
  sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs SessG modelDflt)
open _root_.ReductionDsl (Iface Sig atomicPureOps atomicSig recvResultDec)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprimTightBudget mprim_tightShortAnsAt
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (genW_mono_L)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW)
open Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord (encodeSessionRecordOp
  encodeSessionRecordOp_OK genW_encodeSessionRecord)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (restrictAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompiledHaltedAssembly (wireBij_impl_to_ans)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (QueryLOn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst (simMPrimAdv_eq_sim)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface compKindIso
  e2eActiveTag hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (ExtraPureMFTblOK prefixLiftIface
  prefixWireBij stageOneModelImpl)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (MPrimSessHonest
  SessHonestAns)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compUncoveredOp)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)

/-! ## §1. Arithmetic, `RAMWidthOK`, & 2-Op `extraTbl` Combiner -/

section ArithmeticAndExtraTbl

theorem fits_and_succ_le_193_of_ramWidthOK {w T nIO : ℕ}
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w T nIO) :
    Fits w nIO ∧ nIO + 1 ≤ 2 ^ 193 := by
  have hw64 := hWin.1; have hw192 := hWin.2
  have hlt : (T + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).mp (Nat.lt_of_succ_le hW)
  have hpow : 2 ^ w ≤ (2 : ℕ) ^ 193 := Nat.pow_le_pow_right (by decide) (by omega)
  have : nIO + 1 ≤ (T + nIO + 1) * (w + 1) := by nlinarith
  exact ⟨by unfold Fits; omega, by omega⟩

theorem nine_ell_add_23_le_sessionIOBound (ℓ qep n : ℕ) :
    9 * ℓ + 2 ^ 23 ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega

theorem eight_ell_add_1024_le_sessionIOBound (ℓ qep n : ℕ) :
    8 * ℓ + 1024 ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega

theorem eighteen_ell_add_26_le_sessionIOBound (ℓ qep n : ℕ) :
    18 * ℓ + 2 ^ 26 ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega

theorem queryLOn_of_queryL {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {C₁ C₂ : ℕ} {U : I.Tag → Prop} {qc : QueryCode I}
    (hle : C₁ ≤ C₂) (h : QueryL C₁ qc) : QueryLOn C₂ U qc :=
  fun g _ => (h.len_le g).trans hle

structure SpqrSplitInlineOp (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) where
  opSpqrSplit : InlineOp (atomicPureOps ℓ Pt) .spqrStateSplit
  okSpqrSplit : opSpqrSplit.OK w (@sEnc (atomicSig ℓ Pt) _) 35
  reqSpqrSplit : ∀ ra, opSpqrSplit.req ra ≤ ra + 7
  lenSpqrSplit :
    ∀ la, opSpqrSplit.len la ≤ la + 8192 + (atomicPureOps ℓ Pt).opSize .spqrStateSplit
  wSpqrSplit :
    ∀ ga la ra La, GenW (2 ^ 193) ga la ra La →
      GenW (2 ^ 193) (opSpqrSplit.code ga la) (opSpqrSplit.len la) (opSpqrSplit.req ra)
        ((190000 + 54 * (atomicPureOps ℓ Pt).opSize .spqrStateSplit) + La)

structure TwoUncoveredInlineOps (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) where
  opSpqrSplit : InlineOp (atomicPureOps ℓ Pt) .spqrStateSplit
  opEncSR : InlineOp (atomicPureOps ℓ Pt) .encodeSessionRecord
  okSpqrSplit : opSpqrSplit.OK w (@sEnc (atomicSig ℓ Pt) _) 35
  okEncSR : opEncSR.OK w (@sEnc (atomicSig ℓ Pt) _) 35
  reqSpqrSplit : ∀ ra, opSpqrSplit.req ra ≤ ra + 7
  reqEncSR : ∀ ra, opEncSR.req ra ≤ ra + 7
  lenSpqrSplit :
    ∀ la, opSpqrSplit.len la ≤ la + 8192 + (atomicPureOps ℓ Pt).opSize .spqrStateSplit
  lenEncSR :
    ∀ la, opEncSR.len la ≤ la + 8192 + (atomicPureOps ℓ Pt).opSize .encodeSessionRecord
  wSpqrSplit :
    ∀ ga la ra La, GenW (2 ^ 193) ga la ra La →
      GenW (2 ^ 193) (opSpqrSplit.code ga la) (opSpqrSplit.len la) (opSpqrSplit.req ra)
        ((190000 + 54 * (atomicPureOps ℓ Pt).opSize .spqrStateSplit) + La)
  wEncSR :
    ∀ ga la ra La, GenW (2 ^ 193) ga la ra La →
      GenW (2 ^ 193) (opEncSR.code ga la) (opEncSR.len la) (opEncSR.req ra)
        ((190000 + 54 * (atomicPureOps ℓ Pt).opSize .encodeSessionRecord) + La)

@[expose] def twoUncoveredOfSpqrSplit {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ}
    (hWin : RAMWordWindow w) (sp : SpqrSplitInlineOp ℓ Pt w) :
    TwoUncoveredInlineOps ℓ Pt w where
  opSpqrSplit := sp.opSpqrSplit
  opEncSR := encodeSessionRecordOp ℓ Pt w
  okSpqrSplit := sp.okSpqrSplit
  okEncSR := encodeSessionRecordOp_OK ℓ Pt w 35 hWin.1
  reqSpqrSplit := sp.reqSpqrSplit
  reqEncSR := fun ra => by show max 2 (ra + 1) ≤ ra + 7; omega
  lenSpqrSplit := sp.lenSpqrSplit
  lenEncSR := fun la => by show la + 4171 ≤ la + 8192 + (atomicPureOps ℓ Pt).opSize .encodeSessionRecord; omega
  wSpqrSplit := sp.wSpqrSplit
  wEncSR := fun ga la ra La hA =>
    genW_mono_L (genW_encodeSessionRecord (N := 2 ^ 193) (w := w) (by norm_num) (hWin.2.trans (by norm_num)) ga la ra La hA) (by omega)

@[expose] def extraTblOfTwoOps {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ}
    (T : TwoUncoveredInlineOps ℓ Pt w) : InlineTbl (atomicPureOps ℓ Pt)
  | .spqrStateSplit => some T.opSpqrSplit
  | .encodeSessionRecord => some T.opEncSR
  | _ => none

theorem extraTblOfTwoOps_ok {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ}
    (T : TwoUncoveredInlineOps ℓ Pt w) : ExtraPureMFTblOK ℓ w (extraTblOfTwoOps T) := by
  refine ⟨fun o io h => ?_, fun o ho => ?_⟩
  · cases o <;> simp only [extraTblOfTwoOps, reduceCtorEq, Option.some.injEq] at h
    · subst h; exact T.okSpqrSplit
    · subst h; exact T.okEncSR
  · cases o <;> simp [compUncoveredOp, compMFOpB, InlineTbl.Covers, extraTblOfTwoOps] at ho ⊢

theorem extraTblOfTwoOps_req {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ}
    (T : TwoUncoveredInlineOps ℓ Pt w) :
    ∀ o io, extraTblOfTwoOps T o = some io → ∀ ra, io.req ra ≤ ra + 7 := by
  intro o io h ra; cases o <;> simp only [extraTblOfTwoOps, reduceCtorEq, Option.some.injEq] at h
  · subst h; exact T.reqSpqrSplit ra
  · subst h; exact T.reqEncSR ra

theorem extraTblOfTwoOps_len {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ}
    (T : TwoUncoveredInlineOps ℓ Pt w) :
    ∀ o io, extraTblOfTwoOps T o = some io →
      ∀ la, io.len la ≤ la + 8192 + (atomicPureOps ℓ Pt).opSize o := by
  intro o io h la; cases o <;> simp only [extraTblOfTwoOps, reduceCtorEq, Option.some.injEq] at h
  · subst h; exact T.lenSpqrSplit la
  · subst h; exact T.lenEncSR la

theorem extraTblOfTwoOps_w {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ}
    (T : TwoUncoveredInlineOps ℓ Pt w) :
    ∀ o io, extraTblOfTwoOps T o = some io → ∀ ga la ra La,
      GenW (2 ^ 193) ga la ra La →
      GenW (2 ^ 193) (io.code ga la) (io.len la) (io.req ra)
        ((190000 + 54 * (atomicPureOps ℓ Pt).opSize o) + La) := by
  intro o io h ga la ra La hA; cases o <;> simp only [extraTblOfTwoOps, reduceCtorEq, Option.some.injEq] at h
  · subst h; exact T.wSpqrSplit ga la ra La hA
  · subst h; exact T.wEncSR ga la ra La hA

end ArithmeticAndExtraTbl

/-! ## §2. Honest-Challenger Bridges & Post-`LAns` Query-Codec Specifications -/

section QueryCodecSpecs

private theorem support_sim_liftM {ι ι' α : Type} {W : OracleSpec ι} {W' : OracleSpec ι'}
    (f : QueryImpl (unifSpec + W) (OracleComp (unifSpec + W')))
    (hf : ∀ u, f (.inl u) = (liftM ((unifSpec + W').query (.inl u)) : OracleComp (unifSpec + W') _))
    (pc : ProbComp α) : support (simulateQ f (liftM pc : OracleComp (unifSpec + W) α)) = support pc := by
  have hInl : ∀ {ι₀ : Type} (W₀ : OracleSpec ι₀) (p : ProbComp α),
      simulateQ (fun n => (liftM ((unifSpec + W₀).query (.inl n)) : OracleComp (unifSpec + W₀) _) : QueryImpl unifSpec _) p =
        (liftM p : OracleComp (unifSpec + W₀) α) := fun W₀ p => by
    induction p using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind _ _ ih => simp only [simulateQ_bind, simulateQ_spec_query]; exact bind_congr ih
  rw [← hInl W pc]
  induction pc using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n _ ih => simp only [simulateQ_bind, simulateQ_spec_query, hf n, support_bind, support_query, ih]

private theorem simMPrimAdv_restrict_support {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {ℓ : ℕ} {ιW : Type} {W : OracleSpec ιW}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (P : (q : W.Domain) → W.Range q → Prop)
    (q : (MPrimG ℓ Pt + W).Domain) (a : (MPrimG ℓ Pt + W).Range q)
    (ha : a ∈ support ((restrictAnsPred (spec := W) P ∘ₛ simMPrimAdv ℓ Pt MP W) (.inr q))) :
    match q, a with
    | .inl mp, a => ShortAnsAt (MPrimGA ℓ Pt) (mprimTightBudget ℓ) mp a
    | .inr wq, a => P wq a := by
  rw [QueryImpl.apply_compose] at ha
  have hFit := mprim_tightShortAnsAt ℓ Pt hPt MP hP hSpqr
  rcases q with (pq | sq) | wq
  · dsimp only [simMPrimAdv] at ha; rw [support_sim_liftM _ (fun _ => rfl)] at ha; exact hFit (.inl pq) a ha
  · dsimp only [simMPrimAdv] at ha; rw [support_sim_liftM _ (fun _ => rfl)] at ha; exact hFit (.inr sq) a ha
  · dsimp only [simMPrimAdv] at ha
    change a ∈ support (simulateQ (restrictAnsPred (spec := W) P) (liftM ((unifSpec + W).query (.inr wq)))) at ha
    rw [simulateQ_spec_query] at ha
    simp only [restrictAnsPred, support_map, Set.mem_image] at ha
    obtain ⟨⟨_, ha'⟩, _, rfl⟩ := ha; exact ha'

structure CompKindQueryCodecSpec {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (cap : ℕ) where
  A : AnsPred (compKindIface S ℓ Pt MP_args w hw0)
  qc : QueryCode (compKindIface S ℓ Pt MP_args w hw0)
  qc_ok : QueryCodeOKOn (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
    A 35 e2eActiveTag qc
  qc_r : QueryR 7 qc
  qc_w : ∀ N, 512 ≤ N → w ≤ N → cap + 1 ≤ N → 8 * ℓ ≤ N → QueryW N qc
  qc_l : QueryL 16000 qc
  A_of_shortAnsAt :
    9 * ℓ + 2 ^ 23 ≤ cap →
    ∀ g x y,
      ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimTightBudget ℓ) (keyIndAnsBudget S))
        ((compKindBij S ℓ Pt MP_args w hw0).toQ g x)
        ((compKindBij S ℓ Pt MP_args w hw0).ansFwd g x y) →
      A g x y

structure PrefixLiftQueryCodecSpec {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (cap : ℕ) where
  A : AnsPred (prefixLiftIface ℓ Pt MP_args w hw0)
  qc : QueryCode (prefixLiftIface ℓ Pt MP_args w hw0)
  qc_ok : QueryCodeOKOn (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
    A 35 e2eActiveTag qc
  qc_r : QueryR 7 qc
  qc_w : ∀ N, 512 ≤ N → w ≤ N → cap + 1 ≤ N → 8 * ℓ ≤ N → QueryW N qc
  qc_l : QueryL 6000 qc
  A_dflt :
    8 * ℓ + 1024 ≤ cap →
    ∀ g z, A g z ((prefixLiftIface ℓ Pt MP_args w hw0).dec g z
      (modelDflt ℓ Pt (SessG ℓ) bhModelSmDefault ((prefixLiftIface ℓ Pt MP_args w hw0).enc g z)))
  A_stage1 :
    9 * ℓ + 2 ^ 23 ≤ cap →
    ∀ g z u, u ∈ support (stageOneModelImpl MP_args ((prefixLiftIface ℓ Pt MP_args w hw0).enc g z)) →
      A g z ((prefixLiftIface ℓ Pt MP_args w hw0).dec g z u)
  A_of_shortAnsAt_lt33 :
    9 * ℓ + 2 ^ 23 ≤ cap →
    ∀ bSess, bSess ≤ cap →
    ∀ g x y,
      ShortAnsAt (MPrimG ℓ Pt + SessG ℓ)
        (ansBudgetSum (mprimTightBudget ℓ) (fun _ => bSess))
        ((prefixWireBij ℓ Pt MP_args w hw0).toQ g x)
        ((prefixWireBij ℓ Pt MP_args w hw0).ansFwd g x y) →
      (match g with
        | .inl (.inr (.inr .dl)) =>
            ∀ t i m, y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)) =
              some (RecvResult.accepted t i m) → t < 2 ^ 32 ∧ i < 2 ^ 33
        | .inl (.inr (.inr .ij)) =>
            ∀ t i m, y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)) =
              some (RecvResult.accepted t i m) → t < 2 ^ 32 ∧ i < 2 ^ 33
        | _ => True) →
      A g x y

theorem CompKindQueryCodecSpec.honest_to_A_sessionIO {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ qep w n : ℕ} {MP : ModelPrimBundle ℓ Pt} (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n)) :
    let e := compKindIso S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
    let implObs := restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) ∘ₛ
      simMPrimAdv ℓ Pt MP (keyIndSpec S)
    ∀ g z a, a ∈ support (implObs (.inr (e.toQ ⟨g, z⟩))) → qcs.A g z (e.ansBack ⟨g, z⟩ a) := by
  intro e implObs g z a ha
  let B := compKindBij S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
  have hS : ∀ (q : (MPrimG ℓ Pt + keyIndSpec S).Domain) (a : (MPrimG ℓ Pt + keyIndSpec S).Range q),
      a ∈ support ((restrictAnsPred (spec := keyIndSpec S) (ShortAnsAt (keyIndSpec S) (keyIndAnsBudget S)) ∘ₛ
        simMPrimAdv ℓ Pt MP (keyIndSpec S)) (.inr q)) →
      ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimTightBudget ℓ) (keyIndAnsBudget S)) q a := by
    intro q a' ha'
    have h0 := simMPrimAdv_restrict_support hPt MP hP hSpqr (ShortAnsAt (keyIndSpec S) (keyIndAnsBudget S)) q a' ha'
    cases q with
    | inl mp => exact (shortAnsAt_sum_inl_iff (MPrimG ℓ Pt) (keyIndSpec S) (mprimTightBudget ℓ) (keyIndAnsBudget S) mp a').2 h0
    | inr kq => exact (shortAnsAt_sum_inr_iff (MPrimG ℓ Pt) (keyIndSpec S) (mprimTightBudget ℓ) (keyIndAnsBudget S) kq a').2 h0
  dsimp only [implObs] at ha; rw [AbstractBridge.restrictAnsAt_eq_restrictAnsPred] at ha
  refine qcs.A_of_shortAnsAt (nine_ell_add_23_le_sessionIOBound ℓ qep n) g z (B.ansBack g z a) ?_
  rw [B.fwd_back g z a]; exact hS (B.toQ g z) a ha

theorem PrefixLiftQueryCodecSpec.honest_to_A_sessionIO {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ qep w n : ℕ} {MP_args : ModelPrimArgs ℓ Pt} (hw0 : 0 < w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP_args w hw0 (sessionIOBound ℓ qep n)) :
    let e := WireIso.ofBij (prefixWireBij ℓ Pt MP_args w hw0)
    ∀ g z a, MPrimSessHonest ℓ (e.toQ ⟨g, z⟩) a → qcs.A g z (e.ansBack ⟨g, z⟩ a) := by
  intro e g z a hHon
  let B := prefixWireBij ℓ Pt MP_args w hw0
  have hShort : ShortAnsAt (MPrimG ℓ Pt + SessG ℓ)
      (ansBudgetSum (mprimTightBudget ℓ) (fun _ => 18 * ℓ + 2 ^ 26))
      (B.toQ g z) (B.ansFwd g z (B.ansBack g z a)) := by
    rw [B.fwd_back g z a]
    rcases g with (⟨_, _⟩ | (s | _)) | _
    · exact (shortAnsAt_sum_inl_iff (MPrimG ℓ Pt) (SessG ℓ) (mprimTightBudget ℓ) (fun _ => 18 * ℓ + 2 ^ 26) _ a).2 hHon
    · nomatch s
    · exact (shortAnsAt_sum_inr_iff (MPrimG ℓ Pt) (SessG ℓ) (mprimTightBudget ℓ) (fun _ => 18 * ℓ + 2 ^ 26) _ a).2
        (le_trans hHon.1 (Nat.add_le_add_left (ModelSessLeafLink.sessHonestAnsBudget_le ℓ _) _))
    · exact (shortAnsAt_sum_inl_iff (MPrimG ℓ Pt) (SessG ℓ) (mprimTightBudget ℓ) (fun _ => 18 * ℓ + 2 ^ 26) _ a).2 hHon
  refine qcs.A_of_shortAnsAt_lt33 (nine_ell_add_23_le_sessionIOBound ℓ qep n)
    (18 * ℓ + 2 ^ 26) (eighteen_ell_add_26_le_sessionIOBound ℓ qep n) g z (B.ansBack g z a) hShort ?_
  rcases g with (⟨_, _⟩ | (s | gS)) | _
  · trivial
  · nomatch s
  · rcases gS with _ | _ | _ | _ | _ <;> try trivial
    · intro t i m hm; rw [show (B.ansBack (.inl (.inr (.inr .dl))) z a).map (recvResultDec (ℓ := ℓ) (Pt := Pt)) = a from B.fwd_back _ z a] at hm; exact hHon.2 t i m hm
    · intro t i m hm; rw [show (B.ansBack (.inl (.inr (.inr .ij))) z a).map (recvResultDec (ℓ := ℓ) (Pt := Pt)) = a from B.fwd_back _ z a] at hm; exact hHon.2 t i m hm
  · trivial

theorem PrefixLiftQueryCodecSpec.simHonest_sessionIO {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ qep w n : ℕ} {MP_args : ModelPrimArgs ℓ Pt} (hw0 : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP_args w hw0 (sessionIOBound ℓ qep n)) :
    let J := prefixLiftIface ℓ Pt MP_args w hw0
    ∀ g z u,
      u ∈ support ((restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ) ∘ₛ MP_args.sim (SessG ℓ))
        (J.enc g z)) → qcs.A g z (J.dec g z u) := by
  let MP : ModelPrimBundle ℓ Pt :=
    ⟨MP_args.P, ⟨MP_args.sp.C, MP_args.sp.K, MP_args.sp.Dh, MP_args.sp.encPt, MP_args.sp.encT,
      MP_args.sp.decT, MP_args.sp.lam⟩⟩
  refine wireBij_impl_to_ans (prefixWireBij ℓ Pt MP_args w hw0) _ qcs.A fun g z a ha => ?_
  rw [(simMPrimAdv_eq_sim MP (SessG ℓ)).symm] at ha
  have hM : ∀ (q : (MPrimG ℓ Pt + SessG ℓ).Domain) (a : (MPrimG ℓ Pt + SessG ℓ).Range q),
      a ∈ support ((restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ) ∘ₛ simMPrimAdv ℓ Pt MP (SessG ℓ)) (.inr q)) →
      MPrimSessHonest ℓ q a := fun q a' ha' => by
    have h0 := simMPrimAdv_restrict_support hPt MP hP hSpqr (SessHonestAns ℓ) q a' ha'
    cases q <;> exact h0
  exact qcs.honest_to_A_sessionIO hw0 g z a (hM _ a ha)

end QueryCodecSpecs

end Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
