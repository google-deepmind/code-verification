/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessionRedsPhaseSpecs, Step1Spec, Step2Spec, Coin1Spec, Coin2Spec appear in public bridge theorems
public import Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard -- proof-setup: allow-public-import CompGuardBudget, abortOnceCost, sessPrimAllCapBudget appear in public bridge theorems
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap

/-!
# Session Chain Target-Guard Bridge (`SessChainGuardBridge`)

**Not trusted.** Upstream helper module wiring `SessPrimCapTargetGuard` (`guardCloseAdvSub`,
`guardCloseCoin1`, `guardCloseCoin2`) into `BankedSessionChain`:

1. **Order-Preserving Register Compression (`§1`)**:
   * Compresses any `p_A : RAMProgram r_A` to `compressRAMProgram p_A : RAMProgram (compressedRegs p_A)`
     with `compressedRegs p_A ≤ 4 * p_A.length` (so `compressedRegs p_A + 4096 < immCapC` whenever
     `ramProgramBits p_A ≤ D_A < 2 ^ 192`), `ramProgramBits (compressRAMProgram p_A) ≤ ramProgramBits p_A`,
     and exact `ramStepWithin` functorial coupling from `RAMSnapshot.empty`, preserving
     `RAMPhaseHaltsStepAt`, `RAMPhaseCanonQueriesWhere`, and `evalOracleRAM`.
2. **Downward `bPrim` Antitonicity on `SessionRedsPhaseSpecs` (`§2`)**:
   * Narrows `SessionRedsPhaseSpecs` from any `bPrim₂` to any `bPrim₁ ≤ bPrim₂` (in particular
     from `fun pq => sessAllPrimCap ℓ pq.1` to `sessPrimAllCapBudget ℓ`).
3. **Ambient Class-0 Word-Count Propagation (`AmbPrimWords` → `CompGuardBudget`, `§3`)**:
   * Propagates per-query and excess-word bounds across `liftGameToPrim`, `ambEval1`,
     `ambEval2Shared`, `ambCoinEval1`, `ambCoinEval2`, and `capInrChal`, converting directly into
     `CompGuardBudget` at `2885 * qP + 3 * wEx`.
4. **Universal Guard Fit & Time-Slack Closer (`§4`)**:
   * Discharges `26 * ℓ + 20000 < 2 ^ w`, `hAbortFit`, and `B₀ + abortOnceCost ≤ sessGuardTimeSlack`
     across `64 ≤ w ≤ 192` and unbounded `n` under `RAMWidthOK w (16 * sessionTimeH …) nIO`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.LibsignalSession (maxForwardJumps)
open CryptoVerification.E2E.Abstract (fsRatchetCostBudgetA ratchetCostBudgetA
  ratchetFsAdapterBudgetA sessionAnsSlack sessionCostSum sessionGameAnsBound sessionIOBound
  sessionPrimCap sessionStepTimeMax sessionTimeH spkHopBudgetA spkLeakRedUBudgetA)
open CryptoVerification.E2E.RAM (SessionRAMReds)
open MainSecurity (BitCodec Fits OracleRAMTransducer OracleRangeCodec RAMCfg RAMCond RAMData
  RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep
  RAMWidthOK RAMWordWindow ShortAnsAt TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec
  ansBudgetSum evalOracleRAM evalRAMPhase linkOverhead natFieldBits natToBits packBits
  ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramLoad ramProgramBits ramQueryPreOK
  ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt specAnsAt stepFuel
  supportAnsAt unpackWords wordsFor writeWords)
open MainSecurity.RAMBound (ramQueryIOK ramTime ramTime0 ramTimeK)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom bankSz immCapC liftGameToPrim)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv PassAInMode StageInMode)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere AllGameQueriesShortWhere
  PhaseQSpec SplitQWithin StagePhaseQBound Step1Spec Step2Spec ambEval1 ambEval2Shared
  ambHandleLoop ambPostCont ambStage1LoopShared ambStage2Cont primCallWords
  shortAnsAt_of_pair_encode_append support_restrictAnsAt_evalRAMPhase_of_halts)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (Coin1Spec Coin2Spec CoinPhaseQBound
  CoinPhaseQSpec CoinQWithin CoinTopEnv ambCoinEval1 ambCoinEval2 ambCoinEval2Cont
  ambCoinHandleLoop ambCoinStage1Loop capInrChal ramPhaseHaltsStepAt_mono)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode clsPredOne clsPredTwoSum
  wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec SessAdv2Spec
  SessCoin1Spec SessCoin2Spec SessionRedsPhaseSpecs)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (sessPrimAllCapBudget
  sessPrimAllCapBudget_le_allCap)
open Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard (CompGuardBudget abortOnceCost
  compGuardBudget_mono guardStepCost wordsFor_le_div64_add_two)

namespace Computational.Proofs.WordRAM.Session.SessChainGuardBridge

/-! ## §1. Order-Preserving Register Compression (`compressRAMProgram`) -/

section RegisterCompression

private theorem natToBits_length_mono :
    ∀ {m n : ℕ}, m ≤ n → (natToBits m).length ≤ (natToBits n).length := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro n hle
      cases m with
      | zero => simp [natToBits]
      | succ m' =>
          cases n with
          | zero => omega
          | succ n' =>
              simp only [natToBits, List.length_cons]
              exact Nat.add_le_add_right
                (ih ((m' + 1) / 2) (Nat.div_lt_self (by omega) (by decide))
                  (Nat.div_le_div_right hle)) 1

theorem natFieldBits_mono {m n : ℕ} (h : m ≤ n) : natFieldBits m ≤ natFieldBits n := by
  unfold natFieldBits
  have := natToBits_length_mono h
  omega

/-- Registers referenced by a single `RAMInstr r` (at most `4`). -/
@[expose] def instrRegs {r : ℕ} : RAMInstr r → List (Fin r)
  | .const d _ => [d]
  | .copy d s => [d, s]
  | .bin _ d i j => [d, i, j]
  | .load d a => [d, a]
  | .store a s => [a, s]
  | .jump _ => []
  | .branch (.eq i j) _ => [i, j]
  | .branch (.lt i j) _ => [i, j]
  | .rand d s => [d, s]
  | .query p l o n => [p, l, o, n]
  | .macro _ p l o n => [p, l, o, n]
  | .halt p l => [p, l]

private theorem instrRegs_length_le {r : ℕ} (instr : RAMInstr r) :
    (instrRegs instr).length ≤ 4 := by
  cases instr with
  | branch c _ => cases c <;> simp [instrRegs]
  | «macro» _ _ _ _ _ => simp [instrRegs]
  | _ => simp [instrRegs]

private theorem flatMap_instrRegs_length_le {r : ℕ} :
    ∀ (p : RAMProgram r), (p.flatMap instrRegs).length ≤ 4 * p.length
  | [] => by simp
  | i :: tl => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hi := instrRegs_length_le i
      have htl := flatMap_instrRegs_length_le tl
      omega

private theorem length_le_ramInstrBits_sum' {r : ℕ} :
    ∀ (p : RAMProgram r), p.length ≤ (p.map ramInstrBits).sum
  | [] => by simp
  | i :: tl => by
      have hi : 1 ≤ ramInstrBits i := by
        cases i with
        | branch c _ => cases c <;> (dsimp only [ramInstrBits]; omega)
        | «macro» _ _ _ _ _ => dsimp only [ramInstrBits]; omega
        | _ => dsimp only [ramInstrBits]; omega
      have htl := length_le_ramInstrBits_sum' tl
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

/-- Strictly sorted list of distinct registers appearing in `p`. -/
@[expose] def usedRegList {r : ℕ} (p : RAMProgram r) : List (Fin r) :=
  ((p.flatMap instrRegs).toFinset).sort (· ≤ ·)

/-- Compressed register count of `p`. -/
abbrev compressedRegs {r : ℕ} (p : RAMProgram r) : ℕ :=
  (usedRegList p).length

private theorem pairwise_lt_of_le_of_nodup {α : Type} [LinearOrder α] :
    ∀ {l : List α}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | hd :: tl, hle, hnd => by
      obtain ⟨hHdLe, hTlLe⟩ := List.pairwise_cons.1 hle
      obtain ⟨hNotMem, hTlNd⟩ := List.nodup_cons.1 hnd
      exact List.pairwise_cons.2
        ⟨fun x hx => lt_of_le_of_ne (hHdLe x hx) (fun heq => hNotMem (heq ▸ hx)),
         pairwise_lt_of_le_of_nodup hTlLe hTlNd⟩

private theorem usedRegList_nodup {r : ℕ} (p : RAMProgram r) : (usedRegList p).Nodup :=
  Finset.sort_nodup _ _

private theorem usedRegList_pairwise_lt {r : ℕ} (p : RAMProgram r) :
    (usedRegList p).Pairwise (· < ·) :=
  pairwise_lt_of_le_of_nodup (Finset.pairwise_sort _ _) (usedRegList_nodup p)

private theorem mem_usedRegList {r : ℕ} {p : RAMProgram r} {instr : RAMInstr r} {rg : Fin r}
    (hi : instr ∈ p) (hrg : rg ∈ instrRegs instr) : rg ∈ usedRegList p := by
  unfold usedRegList
  rw [Finset.mem_sort, List.mem_toFinset, List.mem_flatMap]
  exact ⟨instr, hi, hrg⟩

theorem compressedRegs_le_r {r : ℕ} (p : RAMProgram r) : compressedRegs p ≤ r := by
  unfold compressedRegs usedRegList
  rw [Finset.length_sort]
  exact le_trans (Finset.card_le_univ _) (by simp)

theorem compressedRegs_le_four_mul {r : ℕ} (p : RAMProgram r) :
    compressedRegs p ≤ 4 * p.length := by
  unfold compressedRegs usedRegList
  rw [Finset.length_sort]
  exact le_trans (List.toFinset_card_le _) (flatMap_instrRegs_length_le p)

private theorem pairwise_lt_val_ge {r : ℕ} :
    ∀ {l : List (Fin r)} (lb : ℕ),
      (∀ x ∈ l, lb ≤ x.val) → l.Pairwise (· < ·) →
      ∀ (i : Fin l.length), lb + i.val ≤ (l[i.val]).val
  | [], _, _, _, i => Fin.elim0 i
  | hd :: tl, lb, hLb, hPw, ⟨0, _⟩ => by
      simpa using hLb hd List.mem_cons_self
  | hd :: tl, lb, hLb, hPw, ⟨j + 1, hj⟩ => by
      obtain ⟨hHdLt, hTlPw⟩ := List.pairwise_cons.1 hPw
      have hLb' : ∀ x ∈ tl, (lb + 1) ≤ x.val := fun x hx => by
        have h1 := hLb hd List.mem_cons_self
        have h2 : hd.val < x.val := hHdLt x hx
        omega
      have hRec := pairwise_lt_val_ge (lb + 1) hLb' hTlPw ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      dsimp only at hRec ⊢
      rw [List.getElem_cons_succ]
      omega

private def idxIn {r : ℕ} (us : List (Fin r)) (rg : Fin r) (h : rg ∈ us) : Fin us.length :=
  ⟨us.idxOf rg, List.idxOf_lt_length_of_mem h⟩

private theorem getElem_idxIn {r : ℕ} (us : List (Fin r)) (rg : Fin r) (h : rg ∈ us) :
    us[(idxIn us rg h).val] = rg :=
  List.getElem_idxOf (idxIn us rg h).isLt

private theorem idxIn_val_le {r : ℕ} {us : List (Fin r)} (hpw : us.Pairwise (· < ·))
    (rg : Fin r) (h : rg ∈ us) : (idxIn us rg h).val ≤ rg.val := by
  have h0 := pairwise_lt_val_ge 0 (fun _ _ => Nat.zero_le _) hpw (idxIn us rg h)
  rw [Nat.zero_add, getElem_idxIn] at h0
  exact h0

private def compressInstr {r : ℕ} (us : List (Fin r)) (instr : RAMInstr r)
    (h : ∀ rg ∈ instrRegs instr, rg ∈ us) : RAMInstr us.length :=
  let ix := fun (rg : Fin r) (hrg : rg ∈ instrRegs instr) => idxIn us rg (h rg hrg)
  match instr, ix with
  | .const d v, ix => .const (ix d (by simp [instrRegs])) v
  | .copy d s, ix => .copy (ix d (by simp [instrRegs])) (ix s (by simp [instrRegs]))
  | .bin f d i j, ix => .bin f (ix d (by simp [instrRegs])) (ix i (by simp [instrRegs])) (ix j (by simp [instrRegs]))
  | .load d a, ix => .load (ix d (by simp [instrRegs])) (ix a (by simp [instrRegs]))
  | .store a s, ix => .store (ix a (by simp [instrRegs])) (ix s (by simp [instrRegs]))
  | .jump t, _ => .jump t
  | .branch (.eq i j) t, ix => .branch (.eq (ix i (by simp [instrRegs])) (ix j (by simp [instrRegs]))) t
  | .branch (.lt i j) t, ix => .branch (.lt (ix i (by simp [instrRegs])) (ix j (by simp [instrRegs]))) t
  | .rand d s, ix => .rand (ix d (by simp [instrRegs])) (ix s (by simp [instrRegs]))
  | .query p l o n, ix => .query (ix p (by simp [instrRegs])) (ix l (by simp [instrRegs])) (ix o (by simp [instrRegs])) (ix n (by simp [instrRegs]))
  | .macro id p l o n, ix => .macro id (ix p (by simp [instrRegs])) (ix l (by simp [instrRegs])) (ix o (by simp [instrRegs])) (ix n (by simp [instrRegs]))
  | .halt p l, ix => .halt (ix p (by simp [instrRegs])) (ix l (by simp [instrRegs]))

private theorem ramInstrBits_compressInstr_le {r : ℕ} {us : List (Fin r)}
    (hpw : us.Pairwise (· < ·)) (instr : RAMInstr r)
    (h : ∀ rg ∈ instrRegs instr, rg ∈ us) :
    ramInstrBits (compressInstr us instr h) ≤ ramInstrBits instr := by
  have hb : ∀ (rg : Fin r) (hrg : rg ∈ us),
      natFieldBits (idxIn us rg hrg).val ≤ natFieldBits rg.val :=
    fun rg hrg => natFieldBits_mono (idxIn_val_le hpw rg hrg)
  cases instr with
  | jump _ => exact le_rfl
  | const d _ => dsimp only [compressInstr, ramInstrBits]; have := hb d (h d (by simp [instrRegs])); omega
  | bin _ d i j =>
      dsimp only [compressInstr, ramInstrBits]
      have := hb d (h d (by simp [instrRegs])); have := hb i (h i (by simp [instrRegs])); have := hb j (h j (by simp [instrRegs])); omega
  | branch c _ =>
      cases c with
      | eq i j | lt i j =>
          dsimp only [compressInstr, ramInstrBits]
          have := hb i (h i (by simp [instrRegs])); have := hb j (h j (by simp [instrRegs])); omega
  | query p l o n | «macro» _ p l o n =>
      dsimp only [compressInstr, ramInstrBits]
      have := hb p (h p (by simp [instrRegs])); have := hb l (h l (by simp [instrRegs]))
      have := hb o (h o (by simp [instrRegs])); have := hb n (h n (by simp [instrRegs])); omega
  | copy a b | load a b | store a b | rand a b | halt a b =>
      dsimp only [compressInstr, ramInstrBits]
      have := hb a (h a (by simp [instrRegs])); have := hb b (h b (by simp [instrRegs])); omega

private def compressProgAux {r : ℕ} (us : List (Fin r)) :
    (q : RAMProgram r) → (∀ instr ∈ q, ∀ rg ∈ instrRegs instr, rg ∈ us) → RAMProgram us.length
  | [], _ => []
  | instr :: tl, h =>
      compressInstr us instr (h instr List.mem_cons_self) ::
        compressProgAux us tl (fun i hi => h i (List.mem_cons_of_mem _ hi))

private theorem compressProgAux_length {r : ℕ} (us : List (Fin r)) :
    ∀ (q : RAMProgram r) (h : ∀ instr ∈ q, ∀ rg ∈ instrRegs instr, rg ∈ us),
      (compressProgAux us q h).length = q.length
  | [], _ => rfl
  | _ :: tl, h =>
      congrArg Nat.succ (compressProgAux_length us tl (fun i hi => h i (List.mem_cons_of_mem _ hi)))

private theorem compressProgAux_bits_sum_le {r : ℕ} {us : List (Fin r)} (hpw : us.Pairwise (· < ·)) :
    ∀ (q : RAMProgram r) (h : ∀ instr ∈ q, ∀ rg ∈ instrRegs instr, rg ∈ us),
      ((compressProgAux us q h).map ramInstrBits).sum ≤ (q.map ramInstrBits).sum
  | [], _ => le_rfl
  | instr :: tl, h =>
      Nat.add_le_add (ramInstrBits_compressInstr_le hpw instr (h instr List.mem_cons_self))
        (compressProgAux_bits_sum_le hpw tl (fun i hi => h i (List.mem_cons_of_mem _ hi)))

private theorem getElem?_compressProgAux {r : ℕ} (us : List (Fin r)) :
    ∀ (q : RAMProgram r) (h : ∀ instr ∈ q, ∀ rg ∈ instrRegs instr, rg ∈ us) (pc : ℕ),
      (pc ≥ q.length ∧ (compressProgAux us q h)[pc]? = none ∧ q[pc]? = none) ∨
      ∃ (instr : RAMInstr r) (hi : ∀ rg ∈ instrRegs instr, rg ∈ us),
        (compressProgAux us q h)[pc]? = some (compressInstr us instr hi) ∧
        q[pc]? = some instr
  | [], _, pc => Or.inl ⟨Nat.zero_le pc, rfl, rfl⟩
  | instr :: tl, h, 0 => Or.inr ⟨instr, h instr List.mem_cons_self, rfl, rfl⟩
  | _ :: tl, h, pc + 1 => by
      rcases getElem?_compressProgAux us tl (fun i hi => h i (List.mem_cons_of_mem _ hi)) pc with
        ⟨hge, hn1, hn2⟩ | ⟨i', hi', hs1, hs2⟩
      · exact Or.inl ⟨Nat.succ_le_succ hge, hn1, hn2⟩
      · exact Or.inr ⟨i', hi', hs1, hs2⟩

/-- Order-preserving register-compressed copy of `p : RAMProgram r`. -/
def compressRAMProgram {r : ℕ} (p : RAMProgram r) : RAMProgram (compressedRegs p) :=
  compressProgAux (usedRegList p) p (fun _ hi _ hrg => mem_usedRegList hi hrg)

theorem compressRAMProgram_length {r : ℕ} (p : RAMProgram r) :
    (compressRAMProgram p).length = p.length := by
  unfold compressRAMProgram
  exact compressProgAux_length (usedRegList p) p (fun _ hi _ hrg => mem_usedRegList hi hrg)

theorem compressRAMProgram_bits_le {r : ℕ} (p : RAMProgram r) :
    ramProgramBits (compressRAMProgram p) ≤ ramProgramBits p := by
  unfold ramProgramBits
  rw [compressRAMProgram_length]
  have hr := natFieldBits_mono (compressedRegs_le_r p)
  unfold compressRAMProgram
  exact Nat.add_le_add (Nat.add_le_add_right hr _)
    (compressProgAux_bits_sum_le (usedRegList_pairwise_lt p) p
      (fun _ hi _ hrg => mem_usedRegList hi hrg))

theorem compressedRegs_lt_immCapC {r D_A : ℕ} (p : RAMProgram r)
    (hSum : (p.map ramInstrBits).sum ≤ D_A) (hDA : D_A < 2 ^ 192) :
    compressedRegs p + 4096 < immCapC := by
  have h1 := compressedRegs_le_four_mul p
  have h2 := length_le_ramInstrBits_sum' p
  unfold immCapC
  omega

private def expandRegs {r : ℕ} (us : List (Fin r)) (regs₁ : Fin us.length → ℕ) (rg : Fin r) : ℕ :=
  if h : rg ∈ us then regs₁ (idxIn us rg h) else 0

private def expandCfg {r : ℕ} (us : List (Fin r)) (c₁ : RAMCfg us.length) : RAMCfg r :=
  { pc := c₁.pc
    data := ⟨expandRegs us c₁.data.regs, c₁.data.mem⟩
    time := c₁.time
    queries := c₁.queries
    touched := c₁.touched }

private def expandStep {r : ℕ} (us : List (Fin r)) : RAMStep us.length → RAMStep r
  | .next c₁ => .next (expandCfg us c₁)
  | .halt out c₁ => .halt out (expandCfg us c₁)
  | .fault => .fault

private theorem expandRegs_at_mem {r : ℕ} (us : List (Fin r)) (regs₁ : Fin us.length → ℕ)
    (rg : Fin r) (h : rg ∈ us) :
    expandRegs us regs₁ rg = regs₁ (idxIn us rg h) := by
  unfold expandRegs; simp [h]

private theorem expandRegs_update {r : ℕ} {us : List (Fin r)} (_hnd : us.Nodup)
    (regs₁ : Fin us.length → ℕ) (d : Fin r) (hd : d ∈ us) (v : ℕ) :
    expandRegs us (Function.update regs₁ (idxIn us d hd) v) =
      Function.update (expandRegs us regs₁) d v := by
  funext rg
  by_cases hEq : rg = d
  · subst hEq
    simp [expandRegs, hd]
  · rw [Function.update_of_ne hEq]
    by_cases hMem : rg ∈ us
    · have hNeIdx : idxIn us rg hMem ≠ idxIn us d hd := by
        intro hIdx
        apply hEq
        have h1 := getElem_idxIn us rg hMem
        have h2 := getElem_idxIn us d hd
        have hVal : (idxIn us rg hMem).val = (idxIn us d hd).val := congrArg Fin.val hIdx
        have hGet : us[(idxIn us rg hMem).val] = us[(idxIn us d hd).val] := by
          simp only [hVal]
        exact h1.symm.trans (hGet.trans h2)
      simp [expandRegs, hMem, Function.update_of_ne hNeIdx]
    · simp [expandRegs, hMem]

private theorem expandRegs_zero {r : ℕ} (us : List (Fin r)) :
    expandRegs us (fun _ => 0) = (fun _ : Fin r => 0) := by
  funext rg; unfold expandRegs; split_ifs <;> rfl

private theorem ramStepWithin_compress {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r) (c₁ : RAMCfg (compressedRegs p)) :
    expandStep (usedRegList p) <$>
        ramStepWithin (spec := spec) w RAMMacros.none maxTime (compressRAMProgram p) c₁ =
      ramStepWithin (spec := spec) w RAMMacros.none maxTime p (expandCfg (usedRegList p) c₁) := by
  let us := usedRegList p; have hnd : us.Nodup := usedRegList_nodup p
  change expandStep us <$> ramStepWithin (spec := spec) w RAMMacros.none maxTime
      (compressProgAux us p (fun _ hi _ hrg => mem_usedRegList hi hrg)) c₁ =
    ramStepWithin (spec := spec) w RAMMacros.none maxTime p (expandCfg us c₁)
  unfold ramStepWithin; have hpcEq : (expandCfg us c₁).pc = c₁.pc := rfl; rw [hpcEq]
  rcases getElem?_compressProgAux us p (fun _ hi _ hrg => mem_usedRegList hi hrg) c₁.pc with
    ⟨_, hn1, hn2⟩ | ⟨instr, hi, hs1, hs2⟩
  · rw [hn1, hn2]; simp [expandStep]
  · rw [hs1, hs2]
    have hPreEq : ramInstrPreCost w RAMMacros.none (compressInstr us instr hi) c₁.data.regs =
        ramInstrPreCost w RAMMacros.none instr (expandCfg us c₁).data.regs := by
      cases instr with
      | query _ len _ _ | «macro» _ _ len _ _ | halt _ len =>
          dsimp only [compressInstr, ramInstrPreCost, expandCfg]
          rw [expandRegs_at_mem us c₁.data.regs len (hi len (by simp [instrRegs]))]
      | branch c _ => cases c <;> rfl
      | _ => rfl
    have hTimeEq : (expandCfg us c₁).time = c₁.time := rfl
    dsimp only; rw [hTimeEq, ← hPreEq]
    by_cases hPre : c₁.time + ramInstrPreCost w RAMMacros.none (compressInstr us instr hi) c₁.data.regs ≤ maxTime
    · simp only [hPre, ↓reduceIte]
      have hStep : expandStep us <$> ramStep (spec := spec) w RAMMacros.none
            (compressProgAux us p (fun _ hi _ hrg => mem_usedRegList hi hrg)) c₁ =
          ramStep (spec := spec) w RAMMacros.none p (expandCfg us c₁) := by
        unfold ramStep; rw [hpcEq, hs1, hs2]
        have hAt := fun rg (h : rg ∈ us) => expandRegs_at_mem us c₁.data.regs rg h
        have hUp := fun d (hd : d ∈ us) v => expandRegs_update hnd c₁.data.regs d hd v
        cases instr with
        | const d v => dsimp only [compressInstr]; split_ifs <;> simp [expandStep, expandCfg, RAMData.set, hUp d (hi d (by simp [instrRegs]))]
        | copy d s => dsimp only [compressInstr]; simp [expandStep, expandCfg, RAMData.set, hAt s (hi s (by simp [instrRegs])), hUp d (hi d (by simp [instrRegs]))]
        | bin f d i j =>
            dsimp only [compressInstr]
            have hiR := hAt i (hi i (by simp [instrRegs])); have hjR := hAt j (hi j (by simp [instrRegs]))
            by_cases hF : Fits w (f.eval (c₁.data.regs (idxIn us i (hi i (by simp [instrRegs])))) (c₁.data.regs (idxIn us j (hi j (by simp [instrRegs])))))
            · simp [expandStep, expandCfg, RAMData.set, hiR, hjR, hF, hUp d (hi d (by simp [instrRegs]))]
            · simp [expandStep, expandCfg, hiR, hjR, hF]
        | load d a => dsimp only [compressInstr]; simp [expandStep, expandCfg, RAMData.set, hAt a (hi a (by simp [instrRegs])), hUp d (hi d (by simp [instrRegs]))]
        | store a s => dsimp only [compressInstr]; simp [expandStep, expandCfg, hAt a (hi a (by simp [instrRegs])), hAt s (hi s (by simp [instrRegs]))]
        | jump _ => simp [compressInstr, expandStep, expandCfg]
        | branch c _ =>
            cases c with
            | eq i j | lt i j => dsimp only [compressInstr]; simp [expandStep, expandCfg, hAt i (hi i (by simp [instrRegs])), hAt j (hi j (by simp [instrRegs]))]
        | rand d s =>
            dsimp only [compressInstr, expandCfg]
            have hsR := hAt s (hi s (by simp [instrRegs]))
            generalize expandRegs us c₁.data.regs s = sv at hsR ⊢; subst hsR; rw [map_bind]
            refine bind_congr fun v => ?_
            split_ifs <;> simp [expandStep, expandCfg, RAMData.set, hUp d (hi d (by simp [instrRegs]))]
        | query ptr len out outLen =>
            dsimp only [compressInstr, expandCfg]
            rw [hAt ptr (hi ptr (by simp [instrRegs])), hAt len (hi len (by simp [instrRegs])), hAt out (hi out (by simp [instrRegs]))]
            split_ifs with hFA
            · cases BitCodec.decode (α := spec.Domain) _ with
              | none => simp [expandStep]
              | some qrem =>
                  rw [map_bind]; refine bind_congr fun ans => ?_
                  split_ifs <;> simp [expandStep, expandCfg, hUp outLen (hi outLen (by simp [instrRegs]))]
            · simp [expandStep]
        | «macro» _ ptr len _ _ =>
            dsimp only [compressInstr, expandCfg, RAMMacros.none]
            rw [hAt ptr (hi ptr (by simp [instrRegs])), hAt len (hi len (by simp [instrRegs]))]; split_ifs <;> simp [expandStep]
        | halt ptr len =>
            dsimp only [compressInstr, expandCfg]
            rw [hAt ptr (hi ptr (by simp [instrRegs])), hAt len (hi len (by simp [instrRegs]))]; split_ifs <;> simp [expandStep, expandCfg]
      rw [← hStep, map_bind, bind_map_left]
      refine bind_congr fun st₁ => ?_
      cases st₁ with
      | next c₁' => dsimp only [expandStep]; have ht : (expandCfg us c₁').time = c₁'.time := rfl; rw [ht]; split_ifs <;> simp [expandStep]
      | halt _ c₁' => dsimp only [expandStep]; have ht : (expandCfg us c₁').time = c₁'.time := rfl; rw [ht]; split_ifs <;> simp [expandStep]
      | fault => simp [expandStep]
    · simp only [hPre, ↓reduceIte, map_pure, expandStep]

private theorem supportAnsAt_map {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansB : spec.Domain → ℕ) {α β : Type} (f : α → β) (oa : OracleComp (unifSpec + spec) α) :
    supportAnsAt (spec := spec) ansB (f <$> oa) = f '' supportAnsAt (spec := spec) ansB oa := by
  unfold supportAnsAt; rw [simulateQ_map, support_map]

private theorem ramRunWithin_compress_fst {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r) :
    ∀ (fuel : ℕ) (c₁ : RAMCfg (compressedRegs p)),
      Option.map Prod.fst <$> ramRunWithin (spec := spec) w RAMMacros.none (compressRAMProgram p) maxTime fuel c₁ =
        Option.map Prod.fst <$> ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel (expandCfg (usedRegList p) c₁)
  | 0, _ => by simp [ramRunWithin]
  | fuel + 1, c₁ => by
      simp only [ramRunWithin]; rw [← ramStepWithin_compress w maxTime p c₁, bind_map_left, map_bind, map_bind]
      refine bind_congr fun st₁ => ?_
      cases st₁ with
      | next c₁' => exact ramRunWithin_compress_fst w maxTime p fuel c₁'
      | halt _ _ | fault => simp [expandStep]

private theorem ramRunHaltsAt_compress {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w maxTime Q S : ℕ) (ansB : spec.Domain → ℕ) (memOK : Finset ℕ → Prop)
    (postOut : List Bool → Prop) (p : RAMProgram r) :
    ∀ (fuel : ℕ) (c₁ : RAMCfg (compressedRegs p)),
      ramRunHaltsAt spec w p maxTime Q S ansB memOK (fun out _ => postOut out) fuel (expandCfg (usedRegList p) c₁) →
      ramRunHaltsAt spec w (compressRAMProgram p) maxTime Q S ansB memOK (fun out _ => postOut out) fuel c₁
  | 0, _, h => h
  | fuel + 1, c₁, ⟨hT, hQ, hSp, hM, hPre, hStep⟩ => by
      let us := usedRegList p
      have hPre₁ : ramQueryPreOK w (compressRAMProgram p) Q S memOK c₁ := by
        unfold ramQueryPreOK at hPre ⊢; unfold compressRAMProgram
        rcases getElem?_compressProgAux us p (fun _ hi _ hrg => mem_usedRegList hi hrg) c₁.pc with
          ⟨_, hn1, _⟩ | ⟨instr, hi, hs1, hs2⟩
        · rw [hn1]; trivial
        · rw [hs1]; have hpcEq : (expandCfg us c₁).pc = c₁.pc := rfl; rw [hpcEq, hs2] at hPre
          cases instr with
          | query ptr len _ _ =>
              dsimp only [compressInstr]; dsimp only [expandCfg] at hPre
              rwa [expandRegs_at_mem us c₁.data.regs ptr (hi ptr (by simp [instrRegs])),
                   expandRegs_at_mem us c₁.data.regs len (hi len (by simp [instrRegs]))] at hPre
          | branch c _ => cases c <;> trivial
          | «macro» _ _ _ _ _ => trivial
          | _ => trivial
      refine ⟨hT, hQ, hSp, hM, hPre₁, fun st₁ hst₁ => ?_⟩
      have hCont := hStep (expandStep us st₁)
        (by rw [← ramStepWithin_compress w maxTime p c₁, supportAnsAt_map]; exact ⟨st₁, hst₁, rfl⟩)
      cases st₁ with
      | next c₁' => exact ramRunHaltsAt_compress w maxTime Q S ansB memOK postOut p fuel c₁' hCont
      | fault | halt _ _ => exact hCont

private theorem ramCanonQueriesWhere_compress {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w maxTime : ℕ) (qBufOK : ℕ → List Bool → Prop) (ansB : spec.Domain → ℕ)
    (p : RAMProgram r) :
    ∀ (fuel : ℕ) (c₁ : RAMCfg (compressedRegs p)),
      ramCanonQueriesWhere spec w qBufOK p maxTime ansB fuel (expandCfg (usedRegList p) c₁) →
      ramCanonQueriesWhere spec w qBufOK (compressRAMProgram p) maxTime ansB fuel c₁
  | 0, _, _ => trivial
  | fuel + 1, c₁, ⟨hCur, hStep⟩ => by
      let us := usedRegList p
      refine ⟨?_, fun st₁ hst₁ => ?_⟩
      · unfold compressRAMProgram
        rcases getElem?_compressProgAux us p (fun _ hi _ hrg => mem_usedRegList hi hrg) c₁.pc with
          ⟨_, hn1, _⟩ | ⟨instr, hi, hs1, hs2⟩
        · rw [hn1]; trivial
        · rw [hs1]; have hpcEq : (expandCfg us c₁).pc = c₁.pc := rfl; rw [hpcEq, hs2] at hCur
          cases instr with
          | query ptr len _ _ =>
              dsimp only [compressInstr]; dsimp only [expandCfg] at hCur
              rwa [expandRegs_at_mem us c₁.data.regs ptr (hi ptr (by simp [instrRegs])),
                   expandRegs_at_mem us c₁.data.regs len (hi len (by simp [instrRegs]))] at hCur
          | branch c _ => cases c <;> trivial
          | «macro» _ _ _ _ _ => trivial
          | _ => trivial
      · have hCont := hStep (expandStep us st₁)
          (by rw [← ramStepWithin_compress w maxTime p c₁, supportAnsAt_map]; exact ⟨st₁, hst₁, rfl⟩)
        cases st₁ with
        | next c₁' => exact ramCanonQueriesWhere_compress w maxTime qBufOK ansB p fuel c₁' hCont
        | _ => trivial

/-- **Master Register-Compression Transfer (`compressAdvProg_spec`):**
transfers `ramProgramBits`, `RAMPhaseHaltsStepAt`, `RAMPhaseCanonQueriesWhere`, and `evalOracleRAM`
from `p_A : RAMProgram r_A` to `compressRAMProgram p_A : RAMProgram (compressedRegs p_A)` with
`compressedRegs p_A + 4096 < immCapC`. -/
theorem compressAdvProg_spec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {In Out : Type} [BitCodec In] [BitCodec Out]
    {r_A w T_A q Sp_A D_A : ℕ}
    (p_A : RAMProgram r_A) (dOut : Out) (x : In)
    {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {postOut : List Bool → Prop}
    (hDA : D_A < 2 ^ 192)
    (hBits : ramProgramBits p_A + (BitCodec.encode dOut).length ≤ D_A)
    (hHalts : RAMPhaseHaltsStepAt spec w p_A T_A q Sp_A ansB memOK
      (fun out _ => postOut out) (RAMSnapshot.empty r_A) (BitCodec.encode x))
    (hCanon : RAMPhaseCanonQueriesWhere spec w qBufOK p_A T_A ansB
      (RAMSnapshot.empty r_A) (BitCodec.encode x)) :
    let p_A' := compressRAMProgram p_A
    compressedRegs p_A + 4096 < immCapC ∧
    ramProgramBits p_A' + (BitCodec.encode dOut).length ≤ D_A ∧
    RAMPhaseHaltsStepAt spec w p_A' T_A q Sp_A ansB memOK
      (fun out _ => postOut out) (RAMSnapshot.empty (compressedRegs p_A)) (BitCodec.encode x) ∧
    RAMPhaseCanonQueriesWhere spec w qBufOK p_A' T_A ansB
      (RAMSnapshot.empty (compressedRegs p_A)) (BitCodec.encode x) ∧
    evalOracleRAM (spec := spec) w RAMMacros.none p_A' dOut T_A x =
      evalOracleRAM (spec := spec) w RAMMacros.none p_A dOut T_A x := by
  intro p_A'; let bs := BitCodec.encode x
  let c₁ : RAMCfg (compressedRegs p_A) :=
    { pc := 0, data := ⟨fun _ => 0, writeWords (fun _ => 0) 0 (bs.length :: packBits w bs)⟩,
      time := 0, queries := 0, touched := ∅ ∪ Finset.range ((packBits w bs).length + 1) }
  have hLoadIff : ∀ hF : Fits w bs.length ∧ Fits w ((packBits w bs).length + 1),
      ramLoad w (RAMSnapshot.empty (compressedRegs p_A)) bs = some c₁ ∧
      ramLoad w (RAMSnapshot.empty r_A) bs = some (expandCfg (usedRegList p_A) c₁) := fun hF => by
    simp [ramLoad, RAMSnapshot.empty, RAMData.zero, hF, expandCfg, expandRegs_zero, c₁]
  have hLoadEq : ∀ c, ramLoad w (RAMSnapshot.empty (compressedRegs p_A)) bs = some c →
      ramLoad w (RAMSnapshot.empty r_A) bs = some (expandCfg (usedRegList p_A) c) := fun c hL => by
    unfold ramLoad RAMSnapshot.empty RAMData.zero at hL ⊢; dsimp only at hL ⊢
    split_ifs at hL with hF; simp only [Option.some.injEq] at hL; simp [hF, ← hL, expandCfg, expandRegs_zero]
  refine ⟨compressedRegs_lt_immCapC p_A (by unfold ramProgramBits at hBits; omega) hDA,
    le_trans (Nat.add_le_add_right (compressRAMProgram_bits_le p_A) _) hBits, ?_,
    fun c hL => ramCanonQueriesWhere_compress w T_A qBufOK ansB p_A T_A c (hCanon _ (hLoadEq c hL)), ?_⟩
  · obtain ⟨c₂, hL₂, hRun₂⟩ := hHalts
    change ramLoad w (RAMSnapshot.empty r_A) bs = some c₂ at hL₂
    have hF : Fits w bs.length ∧ Fits w ((packBits w bs).length + 1) := by
      unfold ramLoad RAMSnapshot.empty RAMData.zero at hL₂; dsimp only at hL₂; split_ifs at hL₂ with h; exact h
    obtain ⟨hL₁, hL₂'⟩ := hLoadIff hF; rw [hL₂'] at hL₂; cases hL₂
    exact ⟨c₁, hL₁, ramRunHaltsAt_compress w T_A q Sp_A ansB memOK postOut p_A T_A c₁ hRun₂⟩
  · let decodeOpt : Option (List Bool) → OracleComp (unifSpec + spec) Out
      | some out => match BitCodec.decode (α := Out) out with | some (y, _) => pure y | none => pure dOut
      | none => pure dOut
    have hEqF : ∀ {r₀ : ℕ} (p₀ : RAMProgram r₀), evalOracleRAM (spec := spec) w RAMMacros.none p₀ dOut T_A x =
        (Option.map Prod.fst <$> ramRunPhase (spec := spec) w RAMMacros.none p₀ T_A (RAMSnapshot.empty r₀) bs) >>= decodeOpt :=
      fun p₀ => by unfold evalOracleRAM; rw [bind_map_left]; exact bind_congr fun res => by cases res <;> rfl
    rw [hEqF p_A', hEqF p_A]; refine congrArg (· >>= decodeOpt) ?_
    unfold ramRunPhase
    by_cases hF : Fits w bs.length ∧ Fits w ((packBits w bs).length + 1)
    · obtain ⟨hL₁, hL₂⟩ := hLoadIff hF; rw [hL₁, hL₂]; exact ramRunWithin_compress_fst w T_A p_A T_A c₁
    · have hN : ∀ r₀, ramLoad w (RAMSnapshot.empty r₀) bs = none := fun r₀ => by
        unfold ramLoad RAMSnapshot.empty RAMData.zero; simp [hF]
      rw [hN _, hN _]; rfl

end RegisterCompression

/-! ## §2. Downward `bPrim` Antitonicity on `SessionRedsPhaseSpecs` -/

section PhaseSpecsAntitone

private theorem supportAnsAt_mono_budget {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {b₁ b₂ : spec.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q) {α : Type}
    (oa : OracleComp (unifSpec + spec) α) :
    supportAnsAt (spec := spec) b₁ oa ⊆ supportAnsAt (spec := spec) b₂ oa := by
  unfold supportAnsAt
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t mx ih =>
      rcases t with u | q
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        intro x hx
        rw [mem_support_bind_iff] at hx ⊢
        obtain ⟨v, _, hv⟩ := hx
        exact ⟨v, by simp, ih v hv⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        intro x hx
        rw [mem_support_bind_iff] at hx ⊢
        obtain ⟨a₁, _, hx'⟩ := hx
        have ha₂ : ShortAnsAt spec b₂ q a₁.1 := by
          have h1 := a₁.2; unfold ShortAnsAt at h1 ⊢; have := hb q; omega
        exact ⟨⟨a₁.1, ha₂⟩, by simp, ih a₁.1 hx'⟩

private theorem ramCanonQueriesWhere_antitone {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r}
    {b₁ b₂ : spec.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramCanonQueriesWhere spec w qBufOK p maxTime b₂ fuel c →
      ramCanonQueriesWhere spec w qBufOK p maxTime b₁ fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, ⟨hCur, hStep⟩ =>
      ⟨hCur, fun st hst => by
        have hCont := hStep st (supportAnsAt_mono_budget hb _ hst)
        cases st with
        | next c' => exact ramCanonQueriesWhere_antitone hb fuel c' hCont
        | _ => trivial⟩

theorem ramPhaseCanonQueriesWhere_antitone {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T : ℕ} {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r}
    {b₁ b₂ : spec.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q)
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseCanonQueriesWhere spec w qBufOK p T b₂ snap bs) :
    RAMPhaseCanonQueriesWhere spec w qBufOK p T b₁ snap bs :=
  fun c₀ hL => ramCanonQueriesWhere_antitone hb T c₀ (h c₀ hL)

theorem ramPhaseHaltsStepAt_antitone {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T Q S : ℕ} {p : RAMProgram r}
    {b₁ b₂ : spec.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt spec w p T Q S b₂ memOK post snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q S b₁ memOK post snap bs := by
  let rec go : ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunHaltsAt spec w p T Q S b₂ memOK post fuel c →
      ramRunHaltsAt spec w p T Q S b₁ memOK post fuel c
    | 0, _, hc => hc
    | fuel + 1, c, ⟨h1, h2, h3, h4, h5, hStep⟩ =>
        ⟨h1, h2, h3, h4, h5, fun st hst => by
          have hCont := hStep st (supportAnsAt_mono_budget hb _ hst)
          cases st with
          | fault => exact hCont
          | next c' => exact go fuel c' hCont
          | halt out c' => exact hCont⟩
  obtain ⟨c₀, hL, hRun⟩ := h
  exact ⟨c₀, hL, go T c₀ hRun⟩

private theorem splitQWithin_mono_wEx {ιP ιG : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {w bW : ℕ} {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {α : Type}
    {t : OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) α}
    {qP wEx₁ wEx₂ qG : ℕ} (hw : wEx₁ ≤ wEx₂)
    (h : SplitQWithin w bPrim ansG bW t qP wEx₁ qG) :
    SplitQWithin w bPrim ansG bW t qP wEx₂ qG := by
  induction t using OracleComp.inductionOn generalizing qP wEx₁ wEx₂ qG with
  | pure _ => trivial
  | query_bind q mx ih =>
      simp only [SplitQWithin, OracleComp.construct_query_bind] at h ⊢
      rcases q with u | (pq | gq)
      · exact fun v => ih v hw (h v)
      · exact ⟨h.1, by omega, fun a => ih a (by omega) (h.2.2 a)⟩
      · exact ⟨h.1, fun a => ih a hw (h.2 a)⟩

theorem stagePhaseQBound_antitone_bPrim {ιP ιG : Type} {Prim : OracleSpec.{0, 0} ιP}
    {G_out : OracleSpec.{0, 0} ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {r₀ w T₀ : ℕ} {bPrim₁ bPrim₂ : Prim.Domain → ℕ} (hb : ∀ pq, bPrim₁ pq ≤ bPrim₂ pq)
    {ansG_out : G_out.Domain → ℕ} {p₀ : RAMProgram r₀} {qs : PhaseQSpec}
    {snap : RAMSnapshot r₀} {bs : List Bool}
    (h : StagePhaseQBound Prim G_out w bPrim₂ ansG_out p₀ T₀ qs snap bs) :
    StagePhaseQBound Prim G_out w bPrim₁ ansG_out p₀ T₀ qs snap bs := by
  unfold StagePhaseQBound at h ⊢
  let S₁ := unifSpec + specAnsAt (Prim + G_out) (ansBudgetSum bPrim₁ ansG_out)
  let S₂ := unifSpec + specAnsAt (Prim + G_out) (ansBudgetSum bPrim₂ ansG_out)
  have hGen : ∀ (oa : OracleComp (unifSpec + (Prim + G_out)) (List Bool × RAMSnapshot r₀))
      {qP wEx qG : ℕ},
      SplitQWithin w bPrim₂ ansG_out qs.bPrimWords
        (simulateQ (restrictAnsAt (spec := Prim + G_out) (ansBudgetSum bPrim₂ ansG_out)) oa)
        qP wEx qG →
      SplitQWithin w bPrim₁ ansG_out qs.bPrimWords
        (simulateQ (restrictAnsAt (spec := Prim + G_out) (ansBudgetSum bPrim₁ ansG_out)) oa)
        qP wEx qG := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _ _; simp [SplitQWithin]
    | query_bind q mx ih =>
        intro qP wEx qG h
        rcases q with u | (pq | gq)
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at h ⊢
          change SplitQWithin w bPrim₂ ansG_out qs.bPrimWords
            ((OracleSpec.query (spec := S₂) (.inl u) : OracleComp S₂ _) >>= _) qP wEx qG at h
          change SplitQWithin w bPrim₁ ansG_out qs.bPrimWords
            ((OracleSpec.query (spec := S₁) (.inl u) : OracleComp S₁ _) >>= _) qP wEx qG
          simp only [SplitQWithin, OracleComp.construct_query_bind] at h ⊢
          exact fun v => ih v (h v)
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at h ⊢
          change SplitQWithin w bPrim₂ ansG_out qs.bPrimWords
            ((OracleSpec.query (spec := S₂) (.inr (.inl pq)) : OracleComp S₂ _) >>= _) qP wEx qG at h
          change SplitQWithin w bPrim₁ ansG_out qs.bPrimWords
            ((OracleSpec.query (spec := S₁) (.inr (.inl pq)) : OracleComp S₁ _) >>= _) qP wEx qG
          simp only [SplitQWithin, OracleComp.construct_query_bind] at h ⊢
          have hcw : primCallWords w bPrim₁ pq ≤ primCallWords w bPrim₂ pq := by
            unfold primCallWords
            exact Nat.add_le_add_left (wordsFor_mono w (by have := hb pq; omega)) _
          refine ⟨h.1, by omega, fun a₁ => ?_⟩
          have hSh₁ : ShortAnsAt Prim bPrim₁ pq a₁.1 :=
            (shortAnsAt_sum_inl_iff _ _ bPrim₁ ansG_out pq a₁.1).1 a₁.2
          have hSh₂ : ShortAnsAt Prim bPrim₂ pq a₁.1 := by
            unfold ShortAnsAt at hSh₁ ⊢; have := hb pq; omega
          let a₂ : (specAnsAt (Prim + G_out) (ansBudgetSum bPrim₂ ansG_out)).Range (.inl pq) :=
            ⟨a₁.1, (shortAnsAt_sum_inl_iff _ _ bPrim₂ ansG_out pq a₁.1).2 hSh₂⟩
          have hSub := ih a₁.1 (h.2.2 a₂)
          exact splitQWithin_mono_wEx (by omega) hSub
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at h ⊢
          change SplitQWithin w bPrim₂ ansG_out qs.bPrimWords
            ((OracleSpec.query (spec := S₂) (.inr (.inr gq)) : OracleComp S₂ _) >>= _) qP wEx qG at h
          change SplitQWithin w bPrim₁ ansG_out qs.bPrimWords
            ((OracleSpec.query (spec := S₁) (.inr (.inr gq)) : OracleComp S₁ _) >>= _) qP wEx qG
          simp only [SplitQWithin, OracleComp.construct_query_bind] at h ⊢
          refine ⟨h.1, fun a₁ => ?_⟩
          have hShG : ShortAnsAt G_out ansG_out gq a₁.1 :=
            (shortAnsAt_sum_inr_iff _ _ bPrim₁ ansG_out gq a₁.1).1 a₁.2
          let a₂ : (specAnsAt (Prim + G_out) (ansBudgetSum bPrim₂ ansG_out)).Range (.inr gq) :=
            ⟨a₁.1, (shortAnsAt_sum_inr_iff _ _ bPrim₂ ansG_out gq a₁.1).2 hShG⟩
          exact ih a₁.1 (h.2 a₂)
  exact hGen (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none p₀ T₀ snap bs) h

private theorem coinQWithin_mono_wEx {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {w bW : ℕ} {bPrim : Prim.Domain → ℕ} {α : Type}
    {t : OracleComp (unifSpec + specAnsAt Prim bPrim) α}
    {qP wEx₁ wEx₂ : ℕ} (hw : wEx₁ ≤ wEx₂)
    (h : CoinQWithin w bPrim bW t qP wEx₁) :
    CoinQWithin w bPrim bW t qP wEx₂ := by
  induction t using OracleComp.inductionOn generalizing qP wEx₁ wEx₂ with
  | pure _ => trivial
  | query_bind q mx ih =>
      simp only [CoinQWithin, OracleComp.construct_query_bind] at h ⊢
      rcases q with u | pq
      · exact fun v => ih v hw (h v)
      · exact ⟨h.1, by omega, fun a => ih a (by omega) (h.2.2 a)⟩

theorem coinPhaseQBound_antitone_bPrim {ιP : Type} {Prim : OracleSpec.{0, 0} ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {r₀ w T₀ : ℕ} {bPrim₁ bPrim₂ : Prim.Domain → ℕ} (hb : ∀ pq, bPrim₁ pq ≤ bPrim₂ pq)
    {p₀ : RAMProgram r₀} {qs : CoinPhaseQSpec}
    {snap : RAMSnapshot r₀} {bs : List Bool}
    (h : CoinPhaseQBound Prim w bPrim₂ p₀ T₀ qs snap bs) :
    CoinPhaseQBound Prim w bPrim₁ p₀ T₀ qs snap bs := by
  unfold CoinPhaseQBound at h ⊢
  let S₁ := unifSpec + specAnsAt Prim bPrim₁
  let S₂ := unifSpec + specAnsAt Prim bPrim₂
  have hGen : ∀ (oa : OracleComp (unifSpec + Prim) (List Bool × RAMSnapshot r₀))
      {qP wEx : ℕ},
      CoinQWithin w bPrim₂ qs.bPrimWords
        (simulateQ (restrictAnsAt (spec := Prim) bPrim₂) oa) qP wEx →
      CoinQWithin w bPrim₁ qs.bPrimWords
        (simulateQ (restrictAnsAt (spec := Prim) bPrim₁) oa) qP wEx := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _; simp [CoinQWithin]
    | query_bind q mx ih =>
        intro qP wEx h
        rcases q with u | pq
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at h ⊢
          change CoinQWithin w bPrim₂ qs.bPrimWords
            ((OracleSpec.query (spec := S₂) (.inl u) : OracleComp S₂ _) >>= _) qP wEx at h
          change CoinQWithin w bPrim₁ qs.bPrimWords
            ((OracleSpec.query (spec := S₁) (.inl u) : OracleComp S₁ _) >>= _) qP wEx
          simp only [CoinQWithin, OracleComp.construct_query_bind] at h ⊢
          exact fun v => ih v (h v)
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at h ⊢
          change CoinQWithin w bPrim₂ qs.bPrimWords
            ((OracleSpec.query (spec := S₂) (.inr pq) : OracleComp S₂ _) >>= _) qP wEx at h
          change CoinQWithin w bPrim₁ qs.bPrimWords
            ((OracleSpec.query (spec := S₁) (.inr pq) : OracleComp S₁ _) >>= _) qP wEx
          simp only [CoinQWithin, OracleComp.construct_query_bind] at h ⊢
          have hcw : primCallWords w bPrim₁ pq ≤ primCallWords w bPrim₂ pq := by
            unfold primCallWords
            exact Nat.add_le_add_left (wordsFor_mono w (by have := hb pq; omega)) _
          refine ⟨h.1, by omega, fun a₁ => ?_⟩
          have hSh₂ : ShortAnsAt Prim bPrim₂ pq a₁.1 := by
            have h1 := a₁.2; unfold ShortAnsAt at h1 ⊢; have := hb pq; omega
          have hSub := ih a₁.1 (h.2.2 ⟨a₁.1, hSh₂⟩)
          exact coinQWithin_mono_wEx (by omega) hSub
  exact hGen (evalRAMPhase (spec := Prim) w RAMMacros.none p₀ T₀ snap bs) h

private theorem ansBudgetSum_mono_left {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    {b₁ b₂ : S₁.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q) (ansG : S₂.Domain → ℕ) :
    ∀ q : (S₁ + S₂).Domain, ansBudgetSum b₁ ansG q ≤ ansBudgetSum b₂ ansG q
  | .inl pq => hb pq
  | .inr _ => le_rfl

private theorem stageTriple_antitone {ιP ιG : Type} {Prim : OracleSpec.{0, 0} ιP}
    {G_out : OracleSpec.{0, 0} ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {r₀ w T₀ Q S : ℕ} {bPrim₁ bPrim₂ : Prim.Domain → ℕ} (hb : ∀ pq, bPrim₁ pq ≤ bPrim₂ pq)
    {ansG_out : G_out.Domain → ℕ} {qBufOK : ℕ → List Bool → Prop} {p₀ : RAMProgram r₀}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r₀ → Prop}
    {qs : PhaseQSpec} {snap : RAMSnapshot r₀} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt (Prim + G_out) w p₀ T₀ Q S (ansBudgetSum bPrim₂ ansG_out) memOK post snap bs ∧
         RAMPhaseCanonQueriesWhere (Prim + G_out) w qBufOK p₀ T₀ (ansBudgetSum bPrim₂ ansG_out) snap bs ∧
         StagePhaseQBound Prim G_out w bPrim₂ ansG_out p₀ T₀ qs snap bs) :
    RAMPhaseHaltsStepAt (Prim + G_out) w p₀ T₀ Q S (ansBudgetSum bPrim₁ ansG_out) memOK post snap bs ∧
    RAMPhaseCanonQueriesWhere (Prim + G_out) w qBufOK p₀ T₀ (ansBudgetSum bPrim₁ ansG_out) snap bs ∧
    StagePhaseQBound Prim G_out w bPrim₁ ansG_out p₀ T₀ qs snap bs :=
  let hbSum := ansBudgetSum_mono_left hb ansG_out
  ⟨ramPhaseHaltsStepAt_antitone hbSum h.1, ramPhaseCanonQueriesWhere_antitone hbSum h.2.1,
   stagePhaseQBound_antitone_bPrim hb h.2.2⟩

private theorem coinTriple_antitone {ιP : Type} {Prim : OracleSpec.{0, 0} ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {r₀ w T₀ Q S : ℕ} {bPrim₁ bPrim₂ : Prim.Domain → ℕ} (hb : ∀ pq, bPrim₁ pq ≤ bPrim₂ pq)
    {qBufOK : ℕ → List Bool → Prop} {p₀ : RAMProgram r₀}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r₀ → Prop}
    {qs : CoinPhaseQSpec} {snap : RAMSnapshot r₀} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt Prim w p₀ T₀ Q S bPrim₂ memOK post snap bs ∧
         RAMPhaseCanonQueriesWhere Prim w qBufOK p₀ T₀ bPrim₂ snap bs ∧
         CoinPhaseQBound Prim w bPrim₂ p₀ T₀ qs snap bs) :
    RAMPhaseHaltsStepAt Prim w p₀ T₀ Q S bPrim₁ memOK post snap bs ∧
    RAMPhaseCanonQueriesWhere Prim w qBufOK p₀ T₀ bPrim₁ snap bs ∧
    CoinPhaseQBound Prim w bPrim₁ p₀ T₀ qs snap bs :=
  ⟨ramPhaseHaltsStepAt_antitone hb h.1, ramPhaseCanonQueriesWhere_antitone hb h.2.1,
   coinPhaseQBound_antitone_bPrim hb h.2.2⟩

theorem sessAdv1Spec_antitone_bPrim {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {ansG_out : G_out.Domain → ℕ} {n_out : ℕ}
    {In aIn : Type} [BitCodec In] [BitCodec aIn] {dA : aIn} {paMode : PassAInMode}
    {w n_red qF qOut c_map tBudget : ℕ} {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {R : OracleRAMTransducer} {qPredIn : G_in.Domain → Prop} {qPredOut : G_out.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {bPrim₁ bPrim₂ : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hb : ∀ pq, bPrim₁ pq ≤ bPrim₂ pq)
    (S : SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In aIn dA paMode
      w n_red qF qOut c_map tBudget primImpl R qPredIn qPredOut ansPredIn bPrim₂) :
    SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In aIn dA paMode
      w n_red qF qOut c_map tBudget primImpl R qPredIn qPredOut ansPredIn bPrim₁ where
  hr_lo := S.hr_lo; hr_hi := S.hr_hi; hProgBits := S.hProgBits; hProgLen := S.hProgLen
  hQOutSem hShort := S.hQOutSem fun pq a ha => by have h1 := hShort pq a ha; unfold ShortAnsAt at h1 ⊢; have := hb pq; omega
  hPhases := by
    obtain ⟨tI, tS, tF, QI, QS, QF, Inv, htI, htS, htF, hTB, hQP, hQGI, hQGS, hQGF,
        hbI, hbS, hbF, hwEx, hPh⟩ := S.hPhases
    refine ⟨tI, tS, tF, QI, QS, QF, Inv, htI, htS, htF, hTB, hQP, hQGI, hQGS, hQGF,
      hbI, hbS, hbF, hwEx, fun x hx => ?_⟩
    obtain ⟨hInit, hStep, hFin⟩ := hPh x hx
    exact ⟨stageTriple_antitone hb hInit, fun fuel snap hInv gq hqP hgq => stageTriple_antitone hb (hStep fuel snap hInv gq hqP hgq),
      fun fuel snap hInv b => stageTriple_antitone hb (hFin fuel snap hInv b)⟩

theorem sessAdv2Spec_antitone_bPrim {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {ansG_out : G_out.Domain → ℕ} {n_out : ℕ}
    {In : Type} [BitCodec In] {w n_red qF qOut c_map tBudget : ℕ}
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {R : TwoStageRAMTransducer} {qPredIn : G_in.Domain → Prop} {qPredOut : G_out.Domain → Prop}
    {bPrim₁ bPrim₂ : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hb : ∀ pq, bPrim₁ pq ≤ bPrim₂ pq)
    (S : SessAdv2Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In
      w n_red qF qOut c_map tBudget primImpl R qPredIn qPredOut bPrim₂) :
    SessAdv2Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out In
      w n_red qF qOut c_map tBudget primImpl R qPredIn qPredOut bPrim₁ where
  hr_lo := S.hr_lo; hr_hi := S.hr_hi; hProgBits := S.hProgBits; hProgLen := S.hProgLen
  hQOutSem hShort := S.hQOutSem fun pq a ha => by have h1 := hShort pq a ha; unfold ShortAnsAt at h1 ⊢; have := hb pq; omega
  hPhases := by
    have hbSum := ansBudgetSum_mono_left hb ansG_out
    obtain ⟨tI, tPr, tR, tPo, tC, tF, QI, QPr, QR, QPo, QC, QF, InvPre, InvPost, InvFin,
        htI, htPr, htR, htPo, htC, htF, hTB, hQP, hQGI, hQGPr, hQGR, hQGPo, hQGC, hQGF,
        hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx, hPh⟩ := S.hPhases
    refine ⟨tI, tPr, tR, tPo, tC, tF, QI, QPr, QR, QPo, QC, QF, InvPre, InvPost, InvFin,
      htI, htPr, htR, htPo, htC, htF, hTB, hQP, hQGI, hQGPr, hQGR, hQGPo, hQGC, hQGF,
      hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx, fun x hx => ?_⟩
    obtain ⟨hInit, hPre, hPost, hCD, hPF, hFin⟩ := hPh x hx
    refine ⟨stageTriple_antitone hb hInit, fun f₁ snap hIP gq hqP hgq => ?_,
      fun f₂ snap hIPo gq hqP hgq => stageTriple_antitone hb (hPost f₂ snap hIPo gq hqP hgq),
      fun f₁ snap hIP b => stageTriple_antitone hb (hCD f₁ snap hIP b), hPF,
      fun snap hIF b => stageTriple_antitone hb (hFin snap hIF b)⟩
    obtain ⟨hH, hC, hQ⟩ := hPre f₁ snap hIP gq hqP hgq
    exact ⟨ramPhaseHaltsStepAt_mono (ramPhaseHaltsStepAt_antitone hbSum hH) le_rfl le_rfl le_rfl (fun _ h => h)
        (fun outB sn hOut => by rcases outB with _ | ⟨_ | _, tl⟩; exact hOut; exact hOut; exact stageTriple_antitone hb hOut),
      ramPhaseCanonQueriesWhere_antitone hbSum hC, stagePhaseQBound_antitone_bPrim hb hQ⟩

theorem sessCoin1Spec_antitone_bPrim {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {In : Type} [BitCodec In]
    {w n_red qF c_map tBudget : ℕ} {R : OracleRAMTransducer}
    {qPredIn : G_in.Domain → Prop} {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {bPrim₁ bPrim₂ : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hb : ∀ pq, bPrim₁ pq ≤ bPrim₂ pq)
    (S : SessCoin1Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map tBudget R
      qPredIn ansPredIn bPrim₂) :
    SessCoin1Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map tBudget R
      qPredIn ansPredIn bPrim₁ where
  hr_lo := S.hr_lo; hr_hi := S.hr_hi; hProgBits := S.hProgBits; hProgLen := S.hProgLen
  hPhases := by
    obtain ⟨tI, tS, tF, QI, QS, QF, Inv, htI, htS, htF, hTB, hQP, hbI, hbS, hbF, hwEx, hPh⟩ := S.hPhases
    refine ⟨tI, tS, tF, QI, QS, QF, Inv, htI, htS, htF, hTB, hQP, hbI, hbS, hbF, hwEx, fun x hx => ?_⟩
    obtain ⟨hInit, hStep, hFin⟩ := hPh x hx
    exact ⟨coinTriple_antitone hb hInit, fun fuel snap hInv gq hqP hgq => coinTriple_antitone hb (hStep fuel snap hInv gq hqP hgq),
      fun fuel snap hInv b => coinTriple_antitone hb (hFin fuel snap hInv b)⟩

theorem sessCoin2Spec_antitone_bPrim {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {In : Type} [BitCodec In]
    {w n_red qF c_map tBudget : ℕ} {R : TwoStageRAMTransducer}
    {qPredIn : G_in.Domain → Prop}
    {bPrim₁ bPrim₂ : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hb : ∀ pq, bPrim₁ pq ≤ bPrim₂ pq)
    (S : SessCoin2Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map tBudget R qPredIn bPrim₂) :
    SessCoin2Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map tBudget R qPredIn bPrim₁ where
  hr_lo := S.hr_lo; hr_hi := S.hr_hi; hProgBits := S.hProgBits; hProgLen := S.hProgLen
  hPhases := by
    obtain ⟨tI, tPr, tR, tPo, tC, tF, QI, QPr, QR, QPo, QC, QF, InvPre, InvPost, InvFin,
        htI, htPr, htR, htPo, htC, htF, hTB, hQP, hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx, hPh⟩ := S.hPhases
    refine ⟨tI, tPr, tR, tPo, tC, tF, QI, QPr, QR, QPo, QC, QF, InvPre, InvPost, InvFin,
      htI, htPr, htR, htPo, htC, htF, hTB, hQP, hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx, fun x hx => ?_⟩
    obtain ⟨hInit, hPre, hPost, hCD, hPF, hFin⟩ := hPh x hx
    refine ⟨coinTriple_antitone hb hInit, fun f₁ snap hIP gq hqP hgq => ?_,
      fun f₂ snap hIPo gq hqP hgq => coinTriple_antitone hb (hPost f₂ snap hIPo gq hqP hgq),
      fun f₁ snap hIP b => coinTriple_antitone hb (hCD f₁ snap hIP b), hPF,
      fun snap hIF b => coinTriple_antitone hb (hFin snap hIF b)⟩
    obtain ⟨hH, hC, hQ⟩ := hPre f₁ snap hIP gq hqP hgq
    exact ⟨ramPhaseHaltsStepAt_mono (ramPhaseHaltsStepAt_antitone hb hH) le_rfl le_rfl le_rfl (fun _ h => h)
        (fun outB sn hOut => by rcases outB with _ | ⟨_ | _, tl⟩; exact hOut; exact hOut; exact coinTriple_antitone hb hOut),
      ramPhaseCanonQueriesWhere_antitone hb hC, coinPhaseQBound_antitone_bPrim hb hQ⟩

theorem sessionRedsPhaseSpecs_antitone_bPrim {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {w n_red qep q : ℕ} {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {D : SessionRAMReds} {nAns_sess : ℕ}
    {bPrim₁ bPrim₂ : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hb : ∀ pq, bPrim₁ pq ≤ bPrim₂ pq)
    (h : SessionRedsPhaseSpecs ℓ Pt w n_red qep q primImpl D nAns_sess bPrim₂) :
    SessionRedsPhaseSpecs ℓ Pt w n_red qep q primImpl D nAns_sess bPrim₁ where
  spkLeakRed := sessAdv1Spec_antitone_bPrim hb h.spkLeakRed
  spkLeakRedU := sessAdv1Spec_antitone_bPrim hb h.spkLeakRedU
  hop2PrgRedK j hj := sessCoin1Spec_antitone_bPrim hb (h.hop2PrgRedK j hj)
  hop2PrfRedK j hj := sessAdv1Spec_antitone_bPrim hb (h.hop2PrfRedK j hj)
  challSim := sessAdv1Spec_antitone_bPrim hb h.challSim
  privRedB i hi := sessAdv1Spec_antitone_bPrim hb (h.privRedB i hi)
  redCKAAuth tL htL := sessAdv1Spec_antitone_bPrim hb (h.redCKAAuth tL htL)
  redPRNGAuth tL t htL ht := sessAdv1Spec_antitone_bPrim hb (h.redPRNGAuth tL t htL ht)
  redFSAuth st la j tL t htL ht hj :=
    sessAdv1Spec_antitone_bPrim hb (h.redFSAuth st la j tL t htL ht hj)
  redCKAPriv tL i hi htL := sessAdv1Spec_antitone_bPrim hb (h.redCKAPriv tL i hi htL)
  redCKAPrivU tL i hi htL := sessAdv1Spec_antitone_bPrim hb (h.redCKAPrivU tL i hi htL)
  redPRNGPriv tL i hi htL := sessAdv1Spec_antitone_bPrim hb (h.redPRNGPriv tL i hi htL)
  redFSPriv i hi := sessAdv1Spec_antitone_bPrim hb (h.redFSPriv i hi)
  redFSPrivCoin i hi := sessAdv1Spec_antitone_bPrim hb (h.redFSPrivCoin i hi)
  pubRed := sessAdv1Spec_antitone_bPrim hb h.pubRed
  prgRedZero m hm := sessCoin2Spec_antitone_bPrim hb (h.prgRedZero m hm)
  multiRed la := sessAdv2Spec_antitone_bPrim hb (h.multiRed la)
  slotSaltRed m hm := sessAdv1Spec_antitone_bPrim hb (h.slotSaltRed m hm)
  lSaltRed := sessAdv1Spec_antitone_bPrim hb h.lSaltRed
  slotWireRed m hm := sessAdv1Spec_antitone_bPrim hb (h.slotWireRed m hm)
  lWireRed := sessAdv1Spec_antitone_bPrim hb h.lWireRed
  prgRedAuth m hm := sessCoin2Spec_antitone_bPrim hb (h.prgRedAuth m hm)
  multiRedAuth la := sessAdv2Spec_antitone_bPrim hb (h.multiRedAuth la)
  simFig8 := sessAdv1Spec_antitone_bPrim hb h.simFig8
  simDeliverForge := sessAdv1Spec_antitone_bPrim hb h.simDeliverForge
  epoch0Red := sessCoin1Spec_antitone_bPrim hb h.epoch0Red
  uniformStartRed := sessCoin1Spec_antitone_bPrim hb h.uniformStartRed
  challSimDF := sessAdv1Spec_antitone_bPrim hb h.challSimDF
  B_cka tL t ht hcond := sessAdv1Spec_antitone_bPrim hb (h.B_cka tL t ht hcond)
  B_prng tL t ht hcond := sessAdv1Spec_antitone_bPrim hb (h.B_prng tL t ht hcond)
  B_fs st la j tL t hj ht hcond :=
    sessAdv1Spec_antitone_bPrim hb (h.B_fs st la j tL t hj ht hcond)
  B_cka_u tL par htL := sessAdv1Spec_antitone_bPrim hb (h.B_cka_u tL par htL)
  B_prng_u tL par t htL ht := sessAdv1Spec_antitone_bPrim hb (h.B_prng_u tL par t htL ht)
  B_fs_u st la j tL par t htL ht hj :=
    sessAdv1Spec_antitone_bPrim hb (h.B_fs_u st la j tL par t htL ht hj)

private theorem specsAllCap_eq_sessionAllPrimCap (ℓ : ℕ) :
    ∀ o, Computational.Proofs.WordRAM.Session.BankedSessionSpecs.sessAllPrimCap ℓ o =
      Computational.Proofs.WordRAM.Session.SessionAllPrimCap.sessAllPrimCap ℓ o := by
  rintro (symOp | grpOp | spqrOp | _ | _ | curveOp | _)
  · cases symOp <;> rfl
  · cases grpOp <;> rfl
  · cases spqrOp <;> rfl
  all_goals rfl

theorem sessPrimAllCapBudget_le_specsAllCap (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (pq : (sessPrimSpec ℓ Pt).Domain) :
    sessPrimAllCapBudget ℓ pq ≤
      Computational.Proofs.WordRAM.Session.BankedSessionSpecs.sessAllPrimCap ℓ pq.1 := by
  rw [specsAllCap_eq_sessionAllPrimCap]
  exact sessPrimAllCapBudget_le_allCap ℓ pq

theorem sessionRedsPhaseSpecs_to_allCapBudget {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {w n_red qep q : ℕ} {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {D : SessionRAMReds} {nAns_sess : ℕ}
    (h : SessionRedsPhaseSpecs ℓ Pt w n_red qep q primImpl D nAns_sess) :
    SessionRedsPhaseSpecs ℓ Pt w n_red qep q primImpl D nAns_sess (sessPrimAllCapBudget ℓ) :=
  sessionRedsPhaseSpecs_antitone_bPrim (sessPrimAllCapBudget_le_specsAllCap ℓ) h

end PhaseSpecsAntitone

/-! ## §3. Ambient Class-0 Word-Count Propagation (`AmbPrimWords` → `CompGuardBudget`) -/

section AmbPrimWordsPropagation

/-- Class-0 query-count and excess-word budget along an answer-restricted computation
`t : OracleComp (unifSpec + specAnsAt S_out ansOut) α`. -/
@[expose] def AmbPrimWords {ι₀ ιOut : Type} {S₀ : OracleSpec.{0, 0} ι₀}
    {S_out : OracleSpec.{0, 0} ιOut}
    [BitCodec S₀.Domain] [BitCodec S_out.Domain] [BitCodec (Σ q : S_out.Domain, S_out.Range q)]
    (s0Of : S_out.Domain → Option S₀.Domain) (ansOut : S_out.Domain → ℕ)
    (w qWordsMax : ℕ) {α : Type}
    (t : OracleComp (unifSpec + specAnsAt S_out ansOut) α) : ℕ → ℕ → Prop :=
  OracleComp.construct
    (C := fun _ => ℕ → ℕ → Prop)
    (fun _ _ _ => True)
    (fun q _ r qP wEx =>
      match q with
      | .inl _ => ∀ u, r u qP wEx
      | .inr sq =>
          match s0Of sq with
          | none => ∀ a, r a qP wEx
          | some pa =>
              let qw := wordsFor w ((BitCodec.encode pa).length + 1)
              1 ≤ qP ∧ qw ≤ qWordsMax ∧ 2 * qw ≤ 514 + wEx ∧
                ∀ a, r a (qP - 1) (wEx - (2 * qw - 514)))
    t

@[expose] def s0OfSum {ι₀ ιG : Type} {S₀ : OracleSpec.{0, 0} ι₀} {G : OracleSpec.{0, 0} ιG} :
    (S₀ + G).Domain → Option S₀.Domain
  | .inl pa => some pa
  | .inr _ => none

@[expose] def s0OfId {ι₀ : Type} {S₀ : OracleSpec.{0, 0} ι₀} :
    S₀.Domain → Option S₀.Domain := some

theorem ambPrimWords_mono {ι₀ ιOut : Type} {S₀ : OracleSpec.{0, 0} ι₀}
    {S_out : OracleSpec.{0, 0} ιOut}
    [BitCodec S₀.Domain] [BitCodec S_out.Domain] [BitCodec (Σ q : S_out.Domain, S_out.Range q)]
    {s0Of : S_out.Domain → Option S₀.Domain} {ansOut : S_out.Domain → ℕ}
    {w qWordsMax qP₁ qP₂ wEx₁ wEx₂ : ℕ} {α : Type}
    {t : OracleComp (unifSpec + specAnsAt S_out ansOut) α}
    (hq : qP₁ ≤ qP₂) (hw : wEx₁ ≤ wEx₂)
    (h : AmbPrimWords s0Of ansOut w qWordsMax t qP₁ wEx₁) :
    AmbPrimWords s0Of ansOut w qWordsMax t qP₂ wEx₂ := by
  induction t using OracleComp.inductionOn generalizing qP₁ qP₂ wEx₁ wEx₂ with
  | pure _ => trivial
  | query_bind q mx ih =>
      simp only [AmbPrimWords, OracleComp.construct_query_bind] at h ⊢
      rcases q with u | sq
      · exact fun v => ih v hq hw (h v)
      · cases hS0 : s0Of sq with
        | none =>
            simp only [hS0] at h ⊢
            exact fun a => ih a hq hw (h a)
        | some pa =>
            simp only [hS0] at h ⊢
            exact ⟨by omega, h.2.1, by omega,
              fun a => ih a (by omega) (by omega) (h.2.2.2 a)⟩

theorem ambPrimWords_bind_add {ι₀ ιOut : Type} {S₀ : OracleSpec.{0, 0} ι₀}
    {S_out : OracleSpec.{0, 0} ιOut}
    [BitCodec S₀.Domain] [BitCodec S_out.Domain] [BitCodec (Σ q : S_out.Domain, S_out.Range q)]
    {s0Of : S_out.Domain → Option S₀.Domain} {ansOut : S_out.Domain → ℕ}
    {w qWordsMax qP₁ qP₂ wEx₁ wEx₂ : ℕ} {α β : Type}
    {t : OracleComp (unifSpec + specAnsAt S_out ansOut) α}
    {k : α → OracleComp (unifSpec + specAnsAt S_out ansOut) β}
    (h₁ : AmbPrimWords s0Of ansOut w qWordsMax t qP₁ wEx₁)
    (h₂ : ∀ x ∈ support t, AmbPrimWords s0Of ansOut w qWordsMax (k x) qP₂ wEx₂) :
    AmbPrimWords s0Of ansOut w qWordsMax (t >>= k) (qP₁ + qP₂) (wEx₁ + wEx₂) := by
  induction t using OracleComp.inductionOn generalizing qP₁ wEx₁ with
  | pure a =>
      rw [pure_bind]
      exact ambPrimWords_mono (Nat.le_add_left _ _) (Nat.le_add_left _ _) (h₂ a (by simp))
  | query_bind q mx ih =>
      rw [bind_assoc]
      simp only [AmbPrimWords, OracleComp.construct_query_bind] at h₁ ⊢
      rcases q with u | sq
      · exact fun v => ih v (h₁ v) fun x hx =>
          h₂ x ((mem_support_bind_iff _ _ _).2 ⟨v, by simp, hx⟩)
      · cases hS0 : s0Of sq with
        | none =>
            simp only [hS0] at h₁ ⊢
            exact fun a => ih a (h₁ a) fun x hx =>
              h₂ x ((mem_support_bind_iff _ _ _).2 ⟨a, by simp, hx⟩)
        | some pa =>
            simp only [hS0] at h₁ ⊢
            obtain ⟨hq0, hqw, h2qw, hCont⟩ := h₁
            refine ⟨by omega, hqw, by omega, fun a => ?_⟩
            have hRec := ih a (hCont a) fun x hx =>
              h₂ x ((mem_support_bind_iff _ _ _).2 ⟨a, by simp, hx⟩)
            exact ambPrimWords_mono (by omega) (by omega) hRec

private theorem ambPrimWords_simulateQ_bind_pure {ι₁ ι₀ ιOut : Type}
    {S₁ : OracleSpec.{0, 0} ι₁} {S₀ : OracleSpec.{0, 0} ι₀} {S_out : OracleSpec.{0, 0} ιOut}
    [BitCodec S₀.Domain] [BitCodec S_out.Domain] [BitCodec (Σ q : S_out.Domain, S_out.Range q)]
    {s0Of : S_out.Domain → Option S₀.Domain} {ansOut : S_out.Domain → ℕ}
    {w qWordsMax qP wEx : ℕ} {α γ : Type}
    (so : QueryImpl S₁ (OracleComp (unifSpec + specAnsAt S_out ansOut)))
    {oa : OracleComp S₁ α}
    (h : AmbPrimWords s0Of ansOut w qWordsMax (simulateQ so oa) qP wEx)
    (g : α → γ) :
    AmbPrimWords s0Of ansOut w qWordsMax
      (simulateQ so (oa >>= fun r => pure (g r))) qP wEx := by
  rw [simulateQ_bind]
  have hB := ambPrimWords_bind_add (qP₂ := 0) (wEx₂ := 0)
    (k := fun r => simulateQ so (pure (g r))) h
    (fun _ _ => by simp only [simulateQ_pure]; trivial)
  exact ambPrimWords_mono (by omega) (by omega) hB

/-- Lifting predicate ensuring `AE.liftComp` transports `SplitQWithin` (`bW ≤ 512`) to
`AmbPrimWords` whenever `258 + wEx / 2 ≤ qWordsMax`. -/
@[expose] def AmbEnvLiftWords {ιP ιA ιOut : Type}
    {Prim : OracleSpec.{0, 0} ιP} {Prim_amb : OracleSpec.{0, 0} ιA}
    {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP)
    (w qWordsMax : ℕ) : Prop :=
  ∀ {ιW : Type} {W : OracleSpec.{0, 0} ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} {bW qP wEx qG : ℕ}
    (X : OracleComp (unifSpec + (Prim + W)) α),
    bW ≤ 512 →
    258 + wEx / 2 ≤ qWordsMax →
    SplitQWithin w bPrim ansW bW
      (simulateQ (restrictAnsAt (spec := Prim + W) (ansBudgetSum bPrim ansW)) X) qP wEx qG →
    AmbPrimWords (s0OfSum (S₀ := Prim_amb) (G := W)) (ansBudgetSum bAmb ansW) w qWordsMax
      (simulateQ (restrictAnsAt (spec := Prim_amb + W) (ansBudgetSum bAmb ansW))
        (AE.liftComp W X)) qP wEx

/-- Lifting predicate ensuring `CE.liftCoin` transports `CoinQWithin` (`bW ≤ 512`) to
`AmbPrimWords` whenever `258 + wEx / 2 ≤ qWordsMax`. -/
@[expose] def CoinTopEnvLiftWords {ιP ι₀ : Type}
    {Prim : OracleSpec.{0, 0} ιP} {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (w qWordsMax : ℕ) : Prop :=
  ∀ {α : Type} {bW qP wEx : ℕ}
    (X : OracleComp (unifSpec + Prim) α),
    bW ≤ 512 →
    258 + wEx / 2 ≤ qWordsMax →
    CoinQWithin w bPrim bW (simulateQ (restrictAnsAt (spec := Prim) bPrim) X) qP wEx →
    AmbPrimWords (s0OfId (S₀ := S₀)) bS₀ w qWordsMax
      (simulateQ (restrictAnsAt (spec := S₀) bS₀) (CE.liftCoin X)) qP wEx

private theorem ambPrimWords_of_splitQWithin {ιP ιW : Type}
    {Prim : OracleSpec.{0, 0} ιP} {W : OracleSpec.{0, 0} ιW}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansW : W.Domain → ℕ} {w qWordsMax bW qP wEx qG : ℕ} {α : Type}
    (hbW : bW ≤ 512) (hqMax : 258 + wEx / 2 ≤ qWordsMax)
    {Y : OracleComp (unifSpec + specAnsAt (Prim + W) (ansBudgetSum bPrim ansW)) α}
    (hSplit : SplitQWithin w bPrim ansW bW Y qP wEx qG) :
    AmbPrimWords (s0OfSum (S₀ := Prim) (G := W)) (ansBudgetSum bPrim ansW) w qWordsMax Y qP wEx := by
  induction Y using OracleComp.inductionOn generalizing qP wEx qG with
  | pure _ => trivial
  | query_bind q mx ih =>
      simp only [SplitQWithin, AmbPrimWords, OracleComp.construct_query_bind] at hSplit ⊢
      rcases q with u | (pq | gq)
      · exact fun v => ih v hqMax (hSplit v)
      · dsimp only [s0OfSum]; obtain ⟨hq0, hcw, hCont⟩ := hSplit
        have h2qw : 2 * wordsFor w ((BitCodec.encode pq).length + 1) ≤ primCallWords w bPrim pq := by
          unfold primCallWords
          have := wordsFor_mono w (show (BitCodec.encode pq).length + 1 ≤ (BitCodec.encode pq).length + bPrim pq + 1 by omega)
          omega
        exact ⟨hq0, by omega, by omega, fun a => ambPrimWords_mono le_rfl (by omega) (ih a (by omega) (hCont a))⟩
      · dsimp only [s0OfSum]; exact fun a => ih a hqMax (hSplit.2 a)

theorem ambEnvLiftWords_l2Adv {ιP ιW₀ : Type} (Prim : OracleSpec.{0, 0} ιP)
    (W_leaf : OracleSpec.{0, 0} ιW₀)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bPrim : Prim.Domain → ℕ) (bChal : W_leaf.Domain → ℕ) (w qWordsMax : ℕ) :
    AmbEnvLiftWords (Computational.Proofs.WordRAM.Link.BankedChainStep.ambEnv_l2Adv
      Prim W_leaf bPrim bChal) w qWordsMax :=
  fun _ hbW hqMax hSplit => ambPrimWords_of_splitQWithin hbW hqMax hSplit

theorem ambEnvLiftWords_l2Coin {ιP : Type} (Prim : OracleSpec.{0, 0} ιP)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bPrim : Prim.Domain → ℕ) (w qWordsMax : ℕ) :
    AmbEnvLiftWords (Computational.Proofs.WordRAM.Link.BankedChainStep.ambEnv_l2Coin Prim bPrim)
      w qWordsMax :=
  fun _ hbW hqMax hSplit => ambPrimWords_of_splitQWithin hbW hqMax hSplit

theorem coinTopEnvLiftWords_l2 {ιP : Type} (Prim : OracleSpec.{0, 0} ιP)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bPrim : Prim.Domain → ℕ) (w qWordsMax : ℕ) :
    CoinTopEnvLiftWords
      (Computational.Proofs.WordRAM.Link.BankedChainLinkers.coinTopEnv_l2 Prim bPrim)
      w qWordsMax := by
  intro α bW qP wEx X hbW hqMax hCoin
  dsimp only [Computational.Proofs.WordRAM.Link.BankedChainLinkers.coinTopEnv_l2]
  generalize simulateQ (restrictAnsAt (spec := Prim) bPrim) X = Y at hCoin ⊢
  induction Y using OracleComp.inductionOn generalizing qP wEx with
  | pure _ => trivial
  | query_bind q mx ih =>
      simp only [CoinQWithin, AmbPrimWords, OracleComp.construct_query_bind] at hCoin ⊢
      rcases q with u | pq
      · exact fun v => ih v hqMax (hCoin v)
      · dsimp only [s0OfId]; obtain ⟨hq0, hcw, hCont⟩ := hCoin
        have h2qw : 2 * wordsFor w ((BitCodec.encode pq).length + 1) ≤ primCallWords w bPrim pq := by
          unfold primCallWords
          have := wordsFor_mono w (show (BitCodec.encode pq).length + 1 ≤ (BitCodec.encode pq).length + bPrim pq + 1 by omega)
          omega
        exact ⟨hq0, by omega, by omega, fun a => ambPrimWords_mono le_rfl (by omega) (ih a (by omega) (hCont a))⟩

private theorem apw_unif_iff {ι₀ ιOut : Type} {S₀ : OracleSpec.{0, 0} ι₀}
    {S_out : OracleSpec.{0, 0} ιOut}
    [BitCodec S₀.Domain] [BitCodec S_out.Domain] [BitCodec (Σ q : S_out.Domain, S_out.Range q)]
    {s0Of : S_out.Domain → Option S₀.Domain} {ansOut : S_out.Domain → ℕ}
    {w qWordsMax qP wEx : ℕ} {α : Type} (u : unifSpec.Domain)
    (mx : unifSpec.Range u → OracleComp (unifSpec + S_out) α) :
    AmbPrimWords s0Of ansOut w qWordsMax
      (simulateQ (restrictAnsAt (spec := S_out) ansOut) ((liftM ((unifSpec + S_out).query (.inl u)) : OracleComp _ _) >>= mx)) qP wEx ↔
    ∀ r, AmbPrimWords s0Of ansOut w qWordsMax (simulateQ (restrictAnsAt (spec := S_out) ansOut) (mx r)) qP wEx := by
  let S' := unifSpec + specAnsAt S_out ansOut
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
  change AmbPrimWords s0Of ansOut w qWordsMax ((liftM (S'.query (.inl u)) : OracleComp S' _) >>= _) qP wEx ↔ _
  simp only [AmbPrimWords, OracleComp.construct_query_bind]; exact Iff.rfl

private theorem apw_inr_iff {ι₀ ιOut : Type} {S₀ : OracleSpec.{0, 0} ι₀}
    {S_out : OracleSpec.{0, 0} ιOut}
    [BitCodec S₀.Domain] [BitCodec S_out.Domain] [BitCodec (Σ q : S_out.Domain, S_out.Range q)]
    {s0Of : S_out.Domain → Option S₀.Domain} {ansOut : S_out.Domain → ℕ}
    {w qWordsMax qP wEx : ℕ} {α : Type} (sq : S_out.Domain)
    (mx : S_out.Range sq → OracleComp (unifSpec + S_out) α) :
    AmbPrimWords s0Of ansOut w qWordsMax
      (simulateQ (restrictAnsAt (spec := S_out) ansOut) ((liftM ((unifSpec + S_out).query (.inr sq)) : OracleComp _ _) >>= mx)) qP wEx ↔
    match s0Of sq with
    | none => ∀ a : (specAnsAt S_out ansOut).Range sq,
        AmbPrimWords s0Of ansOut w qWordsMax (simulateQ (restrictAnsAt (spec := S_out) ansOut) (mx a.1)) qP wEx
    | some pa =>
        let qw := wordsFor w ((BitCodec.encode pa).length + 1)
        1 ≤ qP ∧ qw ≤ qWordsMax ∧ 2 * qw ≤ 514 + wEx ∧
        ∀ a : (specAnsAt S_out ansOut).Range sq,
          AmbPrimWords s0Of ansOut w qWordsMax (simulateQ (restrictAnsAt (spec := S_out) ansOut) (mx a.1))
            (qP - 1) (wEx - (2 * qw - 514)) := by
  let S' := unifSpec + specAnsAt S_out ansOut
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
  change AmbPrimWords s0Of ansOut w qWordsMax ((liftM (S'.query (.inr sq)) : OracleComp S' _) >>= _) qP wEx ↔ _
  simp only [AmbPrimWords, OracleComp.construct_query_bind]; exact Iff.rfl

theorem ambPrimWords_liftGameToPrim {ι₀ ιG : Type}
    (S₀ : OracleSpec.{0, 0} ι₀) (G : OracleSpec.{0, 0} ιG)
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (bS₀ : S₀.Domain → ℕ) (ansG : G.Domain → ℕ) (w qWordsMax : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + G) α) :
    AmbPrimWords (s0OfSum (S₀ := S₀) (G := G)) (ansBudgetSum bS₀ ansG) w qWordsMax
      (simulateQ (restrictAnsAt (spec := S₀ + G) (ansBudgetSum bS₀ ansG))
        (simulateQ (liftGameToPrim S₀ G) oa)) 0 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AmbPrimWords]
  | query_bind q mx ih =>
      rcases q with u | gq
      · rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [liftGameToPrim]; exact (apw_unif_iff u _).2 fun r => ih r
      · rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [liftGameToPrim]
        exact (apw_inr_iff (s0Of := s0OfSum (S₀ := S₀) (G := G)) (.inr gq) _).2 fun a => ih a.1

private theorem apw_handleLoop_gen {ι₀ ιG ιOut : Type}
    {S₀ : OracleSpec.{0, 0} ι₀} {G_in : OracleSpec.{0, 0} ιG} {S_out : OracleSpec.{0, 0} ιOut}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec S_out.Domain] [BitCodec (Σ q : S_out.Domain, S_out.Range q)]
    {s0Of : S_out.Domain → Option S₀.Domain} {bS₀ : S₀.Domain → ℕ}
    {ansG_in : G_in.Domain → ℕ} {ansOut : S_out.Domain → ℕ}
    {w qWordsMax n_in r qStep wStep qFin wFin : ℕ}
    {qPredIn : G_in.Domain → Prop} {Inv : ℕ → RAMSnapshot r → Prop}
    (run : OracleComp (unifSpec + (S₀ + G_in)) Bool → ℕ → RAMSnapshot r → OracleComp (unifSpec + S_out) Bool)
    (hPure : ∀ b fuel f_inv snap, Inv f_inv snap →
      AmbPrimWords s0Of ansOut w qWordsMax (simulateQ (restrictAnsAt (spec := S_out) ansOut) (run (pure b) fuel snap)) qFin wFin)
    (hUnif : ∀ u mx fuel snap,
      run ((liftM ((unifSpec + (S₀ + G_in)).query (.inl u)) : OracleComp _ _) >>= mx) fuel snap =
        (liftM ((unifSpec + S_out).query (.inl u)) : OracleComp _ _) >>= fun v => run (mx v) fuel snap)
    (hPrim : ∀ pa mx fuel snap qP wEx,
      (let qw := wordsFor w ((BitCodec.encode pa).length + 1)
       1 ≤ qP ∧ qw ≤ qWordsMax ∧ 2 * qw ≤ 514 + wEx ∧
       ∀ a : S₀.Range pa, ShortAnsAt S₀ bS₀ pa a →
         AmbPrimWords s0Of ansOut w qWordsMax
           (simulateQ (restrictAnsAt (spec := S_out) ansOut) (run (mx a) fuel snap))
           (qP - 1) (wEx - (2 * qw - 514))) →
      AmbPrimWords s0Of ansOut w qWordsMax
        (simulateQ (restrictAnsAt (spec := S_out) ansOut)
          (run ((liftM ((unifSpec + (S₀ + G_in)).query (.inr (.inl pa))) : OracleComp _ _) >>= mx) fuel snap))
        qP wEx)
    (hZero : ∀ gq mx f_inv snap, Inv f_inv snap →
      AmbPrimWords s0Of ansOut w qWordsMax
        (simulateQ (restrictAnsAt (spec := S_out) ansOut)
          (run ((liftM ((unifSpec + (S₀ + G_in)).query (.inr (.inr gq))) : OracleComp _ _) >>= mx) 0 snap))
        qFin wFin)
    (hStep : ∀ gq mx q_rem w_rem fuel' f_inv' snap,
      fuel' ≤ f_inv' → Inv (f_inv' + 1) snap →
      qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      (∀ a, ShortAnsAt G_in ansG_in gq a → AllGameQueriesShortWhere S₀ G_in bS₀ ansG_in n_in qPredIn (mx a)) →
      (∀ a, ShortAnsAt G_in ansG_in gq a →
        AmbPrimWords (s0OfSum (S₀ := S₀) (G := G_in)) (ansBudgetSum bS₀ ansG_in) w qWordsMax
          (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) (mx a)) q_rem w_rem) →
      (∀ a snap', ShortAnsAt G_in ansG_in gq a → Inv f_inv' snap' →
        AmbPrimWords s0Of ansOut w qWordsMax
          (simulateQ (restrictAnsAt (spec := S_out) ansOut) (run (mx a) fuel' snap'))
          (q_rem + fuel' * qStep + qFin) (w_rem + fuel' * wStep + wFin)) →
      AmbPrimWords s0Of ansOut w qWordsMax
        (simulateQ (restrictAnsAt (spec := S_out) ansOut)
          (run ((liftM ((unifSpec + (S₀ + G_in)).query (.inr (.inr gq))) : OracleComp _ _) >>= mx) (fuel' + 1) snap))
        (q_rem + (fuel' + 1) * qStep + qFin) (w_rem + (fuel' + 1) * wStep + wFin)) :
    ∀ (oa : OracleComp (unifSpec + (S₀ + G_in)) Bool) (q_rem w_rem fuel f_inv : ℕ) (snap : RAMSnapshot r),
      fuel ≤ f_inv → AllGameQueriesShortWhere S₀ G_in bS₀ ansG_in n_in qPredIn oa →
      AmbPrimWords (s0OfSum (S₀ := S₀) (G := G_in)) (ansBudgetSum bS₀ ansG_in) w qWordsMax
        (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) oa) q_rem w_rem →
      Inv f_inv snap →
      AmbPrimWords s0Of ansOut w qWordsMax
        (simulateQ (restrictAnsAt (spec := S_out) ansOut) (run oa fuel snap))
        (q_rem + fuel * qStep + qFin) (w_rem + fuel * wStep + wFin) := by
  intro oa; induction oa using OracleComp.inductionOn with
  | pure b => intro _ _ _ _ snap _ _ _ hInv; exact ambPrimWords_mono (by omega) (by omega) (hPure b _ _ snap hInv)
  | query_bind q mx ih =>
      intro q_rem w_rem fuel f_inv snap hLe hSh hAW hInv
      rcases q with u | (pa | gq)
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        rw [hUnif]; exact (apw_unif_iff u _).2 fun r => ih r q_rem w_rem fuel f_inv snap hLe (hSh r) ((apw_unif_iff u mx).1 hAW r) hInv
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        obtain ⟨hq0, hqw, h2qw, rAW⟩ := (apw_inr_iff (s0Of := s0OfSum (S₀ := S₀) (G := G_in)) (.inl pa) mx).1 hAW
        refine hPrim pa mx fuel snap _ _ ⟨by omega, hqw, by omega, fun a hShA =>
          ambPrimWords_mono (by omega) (by omega)
            (ih a (q_rem - 1) _ fuel f_inv snap hLe (hSh a hShA)
              (rAW ⟨a, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in pa a).2 hShA⟩) hInv)⟩
      · cases fuel with
        | zero => exact ambPrimWords_mono (by simp) (by simp) (hZero gq mx f_inv snap hInv)
        | succ fuel' =>
            obtain ⟨f_inv', rfl⟩ : ∃ f_inv', f_inv = f_inv' + 1 := ⟨f_inv - 1, by omega⟩
            simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
            obtain ⟨hqP, hgqFit, hShNext⟩ := hSh
            have hAW0 := (apw_inr_iff (s0Of := s0OfSum (S₀ := S₀) (G := G_in)) (.inr gq) mx).1 hAW
            dsimp only [s0OfSum] at hAW0
            have hAW' : ∀ a, ShortAnsAt G_in ansG_in gq a →
                AmbPrimWords (s0OfSum (S₀ := S₀) (G := G_in)) (ansBudgetSum bS₀ ansG_in) w qWordsMax
                  (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) (mx a)) q_rem w_rem :=
              fun a hShA => hAW0 ⟨a, (shortAnsAt_sum_inr_iff _ _ bS₀ ansG_in gq a).2 hShA⟩
            exact hStep gq mx q_rem w_rem fuel' f_inv' snap (by omega) hInv hqP hgqFit hShNext hAW'
              (fun a snap' hShA hInv' => ih a q_rem w_rem fuel' f_inv' snap' (by omega) (hShNext a hShA) (hAW' a hShA) hInv')

private theorem ambHandleLoop_ambPrimWords {ιP ιA ιG ιW ιOut : Type}
    {Prim : OracleSpec.{0, 0} ιP} {Prim_amb : OracleSpec.{0, 0} ιA}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {w qWordsMax : ℕ} (hLiftW : AmbEnvLiftWords AE w qWordsMax)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {r : ℕ}
    {hdlP : RAMProgram r} {tStep : G_in.Domain → ℕ} {game : MainSecurity.GameWireCodec G_in} {cAOut : MainSecurity.WireCodec Bool}
    {cont : Bool × RAMSnapshot r → OracleComp (unifSpec + (Prim_amb + G_out)) Bool}
    {qFuel : ℕ} {Q_step : PhaseQSpec} {qFin wFin : ℕ} {Inv : ℕ → RAMSnapshot r → Prop}
    (hbS : Q_step.bPrimWords ≤ 512) (hqMaxS : 258 + qFuel * Q_step.wPrimExtra / 2 ≤ qWordsMax)
    (hLiftSupp : ∀ {α : Type} (X : OracleComp (unifSpec + (Prim + G_out)) α),
      support (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)) (AE.liftComp G_out X)) ⊆
      support (simulateQ (restrictAnsAt (spec := Prim + G_out) (ansBudgetSum bPrim ansG_out)) X))
    (hFinW : ∀ f_inv snap, Inv f_inv snap → ∀ b,
      AmbPrimWords (s0OfSum (S₀ := Prim_amb) (G := G_out)) (ansBudgetSum bAmb ansG_out)
        w qWordsMax (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)) (cont (b, snap))) qFin wFin)
    (hStep : ∀ f_inv' snap, Inv (f_inv' + 1) snap → ∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      ∃ Q S memOK,
        RAMPhaseHaltsStepAt (Prim + G_out) w hdlP (tStep gq) Q S (ansBudgetSum bPrim ansG_out) memOK
          (fun outBits snap' => outBits.length ≤ ansG_in gq ∧
            BitCodec.encode (⟨gq, game.decR gq outBits⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ outBits ∧ Inv f_inv' snap')
          snap (game.encQ gq) ∧
        StagePhaseQBound Prim G_out w bPrim ansG_out hdlP (tStep gq) Q_step snap (game.encQ gq)) :
    ∀ (oa : OracleComp (unifSpec + (Prim_amb + G_in)) Bool) (q_rem w_rem fuel f_inv : ℕ) (snap : RAMSnapshot r),
      fuel ≤ f_inv → f_inv ≤ qFuel →
      AllGameQueriesShortWhere Prim_amb G_in bAmb ansG_in n_in qPredIn oa →
      AmbPrimWords (s0OfSum (S₀ := Prim_amb) (G := G_in)) (ansBudgetSum bAmb ansG_in) w qWordsMax
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)) oa) q_rem w_rem →
      Inv f_inv snap →
      AmbPrimWords (s0OfSum (S₀ := Prim_amb) (G := G_out)) (ansBudgetSum bAmb ansG_out) w qWordsMax
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
          (ambHandleLoop AE.liftComp w RAMMacros.none hdlP tStep game cAOut oa fuel snap >>= cont))
        (q_rem + fuel * Q_step.qPrim + qFin) (w_rem + fuel * Q_step.wPrimExtra + wFin) := fun oa q_rem w_rem fuel f_inv snap hLe hInvF hSh hAW hInv =>
  apw_handleLoop_gen (Inv := fun f s => f ≤ qFuel ∧ Inv f s)
    (qStep := Q_step.qPrim) (wStep := Q_step.wPrimExtra) (qFin := qFin) (wFin := wFin)
    (fun oa fuel snap => ambHandleLoop AE.liftComp w RAMMacros.none hdlP tStep game cAOut oa fuel snap >>= cont)
    (fun b _ _ snap hI => by simp only [ambHandleLoop, OracleComp.construct_pure, pure_bind]; exact hFinW _ snap hI.2 b)
    (fun _ _ _ _ => by simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc])
    (fun pa _ _ _ _ _ ⟨h1, h2, h3, h4⟩ => by
      simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc]
      exact (apw_inr_iff (s0Of := s0OfSum (S₀ := Prim_amb) (G := G_out)) (.inl pa) _).2
        ⟨h1, h2, h3, fun a => h4 a.1 ((shortAnsAt_sum_inl_iff _ _ bAmb ansG_out pa a.1).1 a.2)⟩)
    (fun _ _ _ snap hI => by simp only [ambHandleLoop, OracleComp.construct_query_bind, pure_bind]; exact hFinW _ snap hI.2 cAOut.defaultVal)
    (fun gq mx q_rem w_rem fuel' f_inv' snap _ ⟨hIF, hInv⟩ hqP hgqFit _ _ hRec => by
      obtain ⟨_, _, _, hHS, hQS⟩ := hStep f_inv' snap hInv gq hqP hgqFit
      have hSWMax : 258 + Q_step.wPrimExtra / 2 ≤ qWordsMax := by
        have := (Nat.le_mul_of_pos_left Q_step.wPrimExtra (by omega : 0 < f_inv' + 1)).trans (Nat.mul_le_mul_right _ hIF); omega
      simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc]; rw [simulateQ_bind]
      have hB := ambPrimWords_bind_add (hLiftW _ hbS hSWMax hQS) fun p hp => by
        obtain ⟨hLen, hSig, hInv'⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHS p (hLiftSupp _ hp)
        exact hRec _ p.2 (shortAnsAt_of_pair_encode_append hLen hSig) ⟨by omega, hInv'⟩
      exact ambPrimWords_mono (by rw [Nat.add_mul, Nat.one_mul]; omega) (by rw [Nat.add_mul, Nat.one_mul]; omega) hB)
    oa q_rem w_rem fuel f_inv snap hLe hSh hAW ⟨hInvF, hInv⟩

/-- **1-Stage `ambEval1` `AmbPrimWords` propagation along `restrictAnsAt`.** -/
theorem step1_ambPrimWords_restrictAnsAt {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec.{0, 0} ιP} {Prim_amb : OracleSpec.{0, 0} ιA}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    {spec_out : OracleSpec.{0, 0} ιOut} {T : OracleSpec.{0, 0} ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {w qWordsMax : ℕ} (hLiftW : AmbEnvLiftWords AE w qWordsMax)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool}
    {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
    {qFuel : ℕ} {Q_init Q_step Q_fin : PhaseQSpec} {Inv : ℕ → RAMSnapshot R.r → Prop}
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel Q_init Q_step Q_fin Inv)
    (hbI : Q_init.bPrimWords ≤ 512) (hbS : Q_step.bPrimWords ≤ 512) (hbF : Q_fin.bPrimWords ≤ 512)
    (hqMax : 258 + (Q_init.wPrimExtra + qFuel * Q_step.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤ qWordsMax)
    {qP_sub wEx_sub : ℕ}
    (hSubW : ∀ a : aIn,
      AmbPrimWords (s0OfSum (S₀ := Prim_amb) (G := G_in)) (ansBudgetSum bAmb ansG_in) w qWordsMax
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)) (sub.comp a)) qP_sub wEx_sub)
    (x_out : outIn) :
    AmbPrimWords (s0OfSum (S₀ := Prim_amb) (G := G_out)) (ansBudgetSum bAmb ansG_out) w qWordsMax
      (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
        (ambEval1 AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel))
      (qP_sub + (Q_init.qPrim + qFuel * Q_step.qPrim + Q_fin.qPrim))
      (wEx_sub + (Q_init.wPrimExtra + qFuel * Q_step.wPrimExtra + Q_fin.wPrimExtra)) := by
  have hLoop := ambHandleLoop_ambPrimWords hLiftW (hdlP := R.handleP) (tStep := stepFuel w R.tStep R.tStepK ws.game)
    (game := ws.game) (cAOut := ws.cAOut)
    (cont := fun (b, snap₁) => AE.liftComp G_out (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.finishP R.tFin snap₁ (ws.cAOut.encode b)) >>=
      fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
    (qFuel := qFuel) (Q_step := Q_step) (qFin := Q_fin.qPrim) (wFin := Q_fin.wPrimExtra) (Inv := Inv)
    hbS (by omega) (fun X => S.hLiftSupp.1 X)
    (fun f snap hInv b => by obtain ⟨_, _, hQF⟩ := S.hFin f snap hInv b; exact ambPrimWords_simulateQ_bind_pure _ (hLiftW _ hbF (by omega) hQF) (fun p => ws.cOut.decodeOut p.1))
    (fun f' snap hInv gq hqP hgqFit => by obtain ⟨hHS, _, hQS⟩ := S.hStep f' snap hInv gq hqP hgqFit; exact ⟨_, _, _, hHS, hQS⟩)
  obtain ⟨hHI, _, hQI⟩ := S.hInit x_out; dsimp only [ambEval1]; rw [simulateQ_bind]
  exact ambPrimWords_mono (by omega) (by omega)
    (ambPrimWords_bind_add (hLiftW _ hbI (by omega) hQI) fun p₀ hp₀ =>
      hLoop (sub.comp (ws.cAIn.decodeOut p₀.1)) qP_sub wEx_sub qFuel qFuel p₀.2 le_rfl le_rfl (sub.hShort _) (hSubW _)
        (support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (S.hLiftSupp.1 _ hp₀)).2)

/-- **Shared-Fuel 2-Stage `ambEval2Shared` `AmbPrimWords` propagation along `restrictAnsAt`.** -/
theorem step2Shared_ambPrimWords_restrictAnsAt {ιP ιA ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec.{0, 0} ιP} {Prim_amb : OracleSpec.{0, 0} ιA}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    {spec_out : OracleSpec.{0, 0} ιOut} {T : OracleSpec.{0, 0} ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    {w qWordsMax : ℕ} (hLiftW : AmbEnvLiftWords AE w qWordsMax)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val}
    {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool}
    {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
    {qFuel : ℕ} {Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec}
    {InvPre InvPost : ℕ → RAMSnapshot R.r → Prop} {InvFin : RAMSnapshot R.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (hbI : Q_init.bPrimWords ≤ 512) (hbPr : Q_pre.bPrimWords ≤ 512)
    (hbR : Q_res.bPrimWords ≤ 512) (hbPo : Q_post.bPrimWords ≤ 512)
    (hbC : Q_cd.bPrimWords ≤ 512) (hbF : Q_fin.bPrimWords ≤ 512)
    (hqMax : 258 + (Q_init.wPrimExtra + qFuel * Q_pre.wPrimExtra + Q_res.wPrimExtra +
      qFuel * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤ qWordsMax)
    {qP_sub wEx_sub : ℕ}
    (hSubW : ∀ a : aIn,
      AmbPrimWords (s0OfSum (S₀ := Prim_amb) (G := G_in)) (ansBudgetSum bAmb ansG_in) w qWordsMax
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)) (sub.comp a)) qP_sub wEx_sub)
    (x_out : outIn) :
    AmbPrimWords (s0OfSum (S₀ := Prim_amb) (G := G_out)) (ansBudgetSum bAmb ansG_out) w qWordsMax
      (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
        (ambEval2Shared AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel))
      (qP_sub + (Q_init.qPrim + qFuel * Q_pre.qPrim + Q_res.qPrim + qFuel * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim))
      (wEx_sub + (Q_init.wPrimExtra + qFuel * Q_pre.wPrimExtra + Q_res.wPrimExtra + qFuel * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra)) := by
  have hFinW : ∀ snap, InvFin snap → ∀ b : Bool,
      AmbPrimWords (s0OfSum (S₀ := Prim_amb) (G := G_out)) (ansBudgetSum bAmb ansG_out) w qWordsMax
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
          (ambPostCont AE.liftComp R w RAMMacros.none ws (b, snap))) Q_fin.qPrim Q_fin.wPrimExtra := fun snap hIF b => by
    dsimp only [ambPostCont]; obtain ⟨_, _, hQF⟩ := S.hFin snap hIF b
    exact ambPrimWords_simulateQ_bind_pure _ (hLiftW _ hbF (by omega) hQF) (fun r => ws.cOut.decodeOut r.1)
  have hCDFinW : ∀ f_cd fuel₁ snap, InvPre fuel₁ snap → ∀ b : Bool,
      AmbPrimWords (s0OfSum (S₀ := Prim_amb) (G := G_out)) (ansBudgetSum bAmb ansG_out) w qWordsMax
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
          ((AE.liftComp G_out (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none R.chDoneP R.tCD snap (ws.cAOut.encode b)) >>=
            fun p => pure (f_cd, (ws.cCh.decodeOut p.1, .done b p.2))) >>=
            fun fr => ambStage2Cont AE.liftComp R w RAMMacros.none ws fr.1 fr.2))
        (Q_cd.qPrim + Q_fin.qPrim) (Q_cd.wPrimExtra + Q_fin.wPrimExtra) := fun f_cd fuel₁ snap hIPre b => by
    obtain ⟨hHC, _, hQC⟩ := S.hCD fuel₁ snap hIPre b; rw [bind_assoc, simulateQ_bind]
    exact ambPrimWords_bind_add (hLiftW _ hbC (by omega) hQC) fun p hp => by
      simp only [pure_bind, ambStage2Cont]; exact hFinW p.2 (support_restrictAnsAt_evalRAMPhase_of_halts hHC p (S.hLiftSupp.1 _ hp)) b
  have hPostLoop := ambHandleLoop_ambPrimWords hLiftW (hdlP := R.handlePostP) (tStep := stepFuel w R.tPost R.tPostK ws.game)
    (game := ws.game) (cAOut := ws.cAOut) (cont := ambPostCont AE.liftComp R w RAMMacros.none ws)
    (qFuel := qFuel) (Q_step := Q_post) (qFin := Q_fin.qPrim) (wFin := Q_fin.wPrimExtra) (Inv := InvPost)
    hbPo (by omega) (fun X => S.hLiftSupp.1 X) (fun f snap hIP b => hFinW snap (S.hPostFin f snap hIP) b)
    (fun f' snap hIP gq hqP hgqFit => by obtain ⟨hHP, _, hQP0⟩ := S.hPost f' snap hIP gq hqP hgqFit; exact ⟨_, _, _, hHP, hQP0⟩)
  have hPreLoop := apw_handleLoop_gen (S_out := Prim_amb + G_out)
    (s0Of := s0OfSum (S₀ := Prim_amb) (G := G_out)) (bS₀ := bAmb) (ansG_in := ansG_in)
    (ansOut := ansBudgetSum bAmb ansG_out) (w := w) (qWordsMax := qWordsMax) (n_in := n_in)
    (qPredIn := qPredIn) (Inv := fun f s => f ≤ qFuel ∧ InvPre f s)
    (qStep := Q_pre.qPrim) (wStep := Q_pre.wPrimExtra)
    (qFin := Q_res.qPrim + qFuel * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim)
    (wFin := Q_res.wPrimExtra + qFuel * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra)
    (fun oa fuel₁ snap => ambStage1LoopShared AE.liftComp w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK ws.game)
      R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa fuel₁ snap >>= fun fr => ambStage2Cont AE.liftComp R w RAMMacros.none ws fr.1 fr.2)
    (fun b fuel₁ _ snap hI => by simp only [ambStage1LoopShared, OracleComp.construct_pure]; exact ambPrimWords_mono (by omega) (by omega) (hCDFinW fuel₁ _ snap hI.2 b))
    (fun _ _ _ _ => by simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc])
    (fun pa _ _ _ _ _ ⟨h1, h2, h3, h4⟩ => by
      simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc]
      exact (apw_inr_iff (s0Of := s0OfSum (S₀ := Prim_amb) (G := G_out)) (.inl pa) _).2
        ⟨h1, h2, h3, fun a => h4 a.1 ((shortAnsAt_sum_inl_iff _ _ bAmb ansG_out pa a.1).1 a.2)⟩)
    (fun _ _ _ snap hI => by simp only [ambStage1LoopShared, OracleComp.construct_query_bind]; exact ambPrimWords_mono (by omega) (by omega) (hCDFinW 0 _ snap hI.2 ws.cAOut.defaultVal))
    (fun gq mx q_rem w_rem fuel₁' _ snap hLe ⟨hIF, hIPre⟩ hqP hgqFit hShNext hAW' hRec => by
      obtain ⟨hHPre, _, hQPre⟩ := S.hPre _ snap hIPre gq hqP hgqFit
      have hPrMax : 258 + Q_pre.wPrimExtra / 2 ≤ qWordsMax := by
        have := (Nat.le_mul_of_pos_left Q_pre.wPrimExtra (by omega : 0 < _ + 1)).trans (Nat.mul_le_mul_right _ hIF); omega
      simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc]; rw [simulateQ_bind]
      refine ambPrimWords_mono
        (qP₁ := Q_pre.qPrim + (q_rem + fuel₁' * Q_pre.qPrim + (Q_res.qPrim + qFuel * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim)))
        (wEx₁ := Q_pre.wPrimExtra + (w_rem + fuel₁' * Q_pre.wPrimExtra + (Q_res.wPrimExtra + qFuel * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra)))
        (by rw [Nat.add_mul, Nat.one_mul]; omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
        (ambPrimWords_bind_add (hLiftW _ hbPr hPrMax hQPre) fun p hp => ?_)
      have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts hHPre p (S.hLiftSupp.1 _ hp)
      rcases p with ⟨_ | ⟨hd, tl⟩, snap'⟩
      · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
        exact hRec _ snap' (shortAnsAt_of_pair_encode_append hLen (by simpa using hSig)) ⟨by omega, hInv'⟩
      · cases hd
        · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
          exact hRec _ snap' (shortAnsAt_of_pair_encode_append hLen hSig) ⟨by omega, hInv'⟩
        · obtain ⟨hHRes, _, hQRes⟩ := hPostP; rw [S.hIn2Enc] at hHRes hQRes
          simp only [pure_bind, ambStage2Cont, S.hIn2Enc]; rw [simulateQ_bind]
          have hMulQ := Nat.mul_le_mul_right Q_post.qPrim (by omega : fuel₁' ≤ qFuel)
          have hMulW := Nat.mul_le_mul_right Q_post.wPrimExtra (by omega : fuel₁' ≤ qFuel)
          have hB := ambPrimWords_bind_add (hLiftW _ hbR (by omega) hQRes) fun pr hpr => by
            obtain ⟨hLen, hSig, hIPost₁⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHRes pr (S.hLiftSupp.1 _ hpr)
            have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
            exact hPostLoop _ q_rem w_rem fuel₁' qFuel pr.2 (by omega) le_rfl (hShNext _ hShAns) (hAW' _ hShAns) hIPost₁
          exact ambPrimWords_mono (by omega) (by omega) hB)
  obtain ⟨hHI, _, hQI⟩ := S.hInit x_out; dsimp only [ambEval2Shared]; rw [simulateQ_bind]
  have hB := ambPrimWords_bind_add (hLiftW _ hbI (by omega) hQI) fun p₀ hp₀ =>
    hPreLoop (sub.comp (ws.cAIn.decodeOut p₀.1)) qP_sub wEx_sub qFuel qFuel p₀.2 le_rfl (sub.hShort _) (hSubW _)
      ⟨le_rfl, (support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (S.hLiftSupp.1 _ hp₀)).2⟩
  exact ambPrimWords_mono (by omega) (by omega) hB

private theorem support_restrictAnsAt_liftCoin_subset' {ιP ι₀ : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀) {α : Type} (X : OracleComp (unifSpec + Prim) α) :
    support (simulateQ (restrictAnsAt (spec := S₀) bS₀) (CE.liftCoin X)) ⊆
      support (simulateQ (restrictAnsAt (spec := Prim) bPrim) X) := by
  rw [CE.restrict_liftCoin_eq X]; generalize simulateQ (restrictAnsAt (spec := Prim) bPrim) X = Y
  induction Y using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      intro z hz; rw [simulateQ_bind, mem_support_bind_iff] at hz
      obtain ⟨r, _, hz'⟩ := hz; exact (mem_support_bind_iff _ _ _).2 ⟨r, by simp, ih r hz'⟩

private theorem ambCoinHandleLoop_ambPrimWords {ιP ι₀ ιG : Type}
    {Prim : OracleSpec.{0, 0} ιP} {S₀ : OracleSpec.{0, 0} ι₀} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    {CE : CoinTopEnv Prim bPrim S₀ bS₀}
    {w qWordsMax : ℕ} (hLiftW : CoinTopEnvLiftWords CE w qWordsMax)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop} {r : ℕ}
    {hdlP : RAMProgram r} {tStep : G_in.Domain → ℕ} {game : MainSecurity.GameWireCodec G_in} {cAOut : MainSecurity.WireCodec Bool}
    {cont : Bool × RAMSnapshot r → OracleComp (unifSpec + S₀) Bool}
    {qFuel : ℕ} {Q_step : CoinPhaseQSpec} {qFin wFin : ℕ} {Inv : ℕ → RAMSnapshot r → Prop}
    (hbS : Q_step.bPrimWords ≤ 512) (hqMaxS : 258 + qFuel * Q_step.wPrimExtra / 2 ≤ qWordsMax)
    (hFinW : ∀ fuel snap, Inv fuel snap → ∀ b,
      AmbPrimWords (s0OfId (S₀ := S₀)) bS₀ w qWordsMax
        (simulateQ (restrictAnsAt (spec := S₀) bS₀) (cont (b, snap))) qFin wFin)
    (hStep : ∀ fuel' snap, Inv (fuel' + 1) snap → ∀ gq, (BitCodec.encode gq).length ≤ n_in → qPredIn gq →
      ∃ Q S memOK,
        RAMPhaseHaltsStepAt Prim w hdlP (tStep gq) Q S bPrim memOK
          (fun outBits snap' => outBits.length ≤ ansG_in gq ∧
            BitCodec.encode (⟨gq, game.decR gq outBits⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ outBits ∧ Inv fuel' snap')
          snap (game.encQ gq) ∧
        CoinPhaseQBound Prim w bPrim hdlP (tStep gq) Q_step snap (game.encQ gq)) :
    ∀ (oa : OracleComp (unifSpec + (S₀ + G_in)) Bool) (q_rem w_rem fuel : ℕ) (snap : RAMSnapshot r),
      fuel ≤ qFuel → AllGameQueriesShortWhere S₀ G_in bS₀ ansG_in n_in qPredIn oa →
      AmbPrimWords (s0OfSum (S₀ := S₀) (G := G_in)) (ansBudgetSum bS₀ ansG_in) w qWordsMax
        (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) oa) q_rem w_rem →
      Inv fuel snap →
      AmbPrimWords (s0OfId (S₀ := S₀)) bS₀ w qWordsMax
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (ambCoinHandleLoop CE.liftCoin w RAMMacros.none hdlP tStep game cAOut oa fuel snap >>= cont))
        (q_rem + fuel * Q_step.qPrim + qFin) (w_rem + fuel * Q_step.wPrimExtra + wFin) := fun oa q_rem w_rem fuel snap hFLe hSh hAW hInv =>
  apw_handleLoop_gen (s0Of := s0OfId (S₀ := S₀)) (Inv := fun f s => f ≤ qFuel ∧ Inv f s)
    (qStep := Q_step.qPrim) (wStep := Q_step.wPrimExtra) (qFin := qFin) (wFin := wFin)
    (fun oa fuel snap => ambCoinHandleLoop CE.liftCoin w RAMMacros.none hdlP tStep game cAOut oa fuel snap >>= cont)
    (fun b _ _ snap hI => by simp only [ambCoinHandleLoop, OracleComp.construct_pure, pure_bind]; exact hFinW _ snap hI.2 b)
    (fun _ _ _ _ => by simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc])
    (fun pa _ _ _ _ _ ⟨h1, h2, h3, h4⟩ => by
      simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc]
      exact (apw_inr_iff (s0Of := s0OfId (S₀ := S₀)) pa _).2 ⟨h1, h2, h3, fun a => h4 a.1 a.2⟩)
    (fun _ _ _ snap hI => by simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, pure_bind]; exact hFinW _ snap hI.2 cAOut.defaultVal)
    (fun gq mx q_rem w_rem fuel' _ snap _ ⟨hIF, hInv⟩ hqP hgqFit _ _ hRec => by
      obtain ⟨_, _, _, hHS, hQS⟩ := hStep _ snap hInv gq hgqFit hqP
      have hSMax : 258 + Q_step.wPrimExtra / 2 ≤ qWordsMax := by
        have := (Nat.le_mul_of_pos_left Q_step.wPrimExtra (by omega : 0 < _ + 1)).trans (Nat.mul_le_mul_right _ hIF); omega
      simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc]; rw [simulateQ_bind]
      have hB := ambPrimWords_bind_add (hLiftW _ hbS hSMax hQS) fun p hp => by
        obtain ⟨hLen, hSig, hInv'⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHS p (support_restrictAnsAt_liftCoin_subset' CE _ hp)
        exact hRec _ p.2 (shortAnsAt_of_pair_encode_append hLen hSig) ⟨by omega, hInv'⟩
      exact ambPrimWords_mono (by rw [Nat.add_mul, Nat.one_mul]; omega) (by rw [Nat.add_mul, Nat.one_mul]; omega) hB)
    oa q_rem w_rem fuel fuel snap le_rfl hSh hAW ⟨hFLe, hInv⟩

/-- **1-Stage `ambCoinEval1` `AmbPrimWords` propagation along `restrictAnsAt`.** -/
theorem coin1_ambPrimWords_restrictAnsAt {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec.{0, 0} ιP} {S₀ : OracleSpec.{0, 0} ι₀}
    {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    {CE : CoinTopEnv Prim bPrim S₀ bS₀}
    {w qWordsMax : ℕ} (hLiftW : CoinTopEnvLiftWords CE w qWordsMax)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in Prim T In Unit Bool Bool}
    {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}
    {qFuel : ℕ} {Q_init Q_step Q_fin : CoinPhaseQSpec}
    {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in j G_geom
      R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin Inv)
    (hbI : Q_init.bPrimWords ≤ 512) (hbS : Q_step.bPrimWords ≤ 512) (hbF : Q_fin.bPrimWords ≤ 512)
    (hqMax : 258 + (Q_init.wPrimExtra + qFuel * Q_step.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤ qWordsMax)
    (o : Ctx) {qP_sub wEx_sub : ℕ}
    (hSubW : AmbPrimWords (s0OfSum (S₀ := S₀) (G := G_in)) (ansBudgetSum bS₀ ansG_in) w qWordsMax
      (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) ((sub o).comp ())) qP_sub wEx_sub)
    (rc : BitVec 256 × BitVec 256) :
    AmbPrimWords (s0OfId (S₀ := S₀)) bS₀ w qWordsMax
      (simulateQ (restrictAnsAt (spec := S₀) bS₀)
        (ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel))
      (qP_sub + (Q_init.qPrim + qFuel * Q_step.qPrim + Q_fin.qPrim))
      (wEx_sub + (Q_init.wPrimExtra + qFuel * Q_step.wPrimExtra + Q_fin.wPrimExtra)) := by
  have hLoop := ambCoinHandleLoop_ambPrimWords hLiftW (hdlP := R.handleP) (tStep := stepFuel w R.tStep R.tStepK ws.game)
    (game := ws.game) (cAOut := ws.cAOut)
    (cont := fun (b, snap₁) => CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap₁ (ws.cAOut.encode b)) >>=
      fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
    (qFuel := qFuel) (Q_step := Q_step) (qFin := Q_fin.qPrim) (wFin := Q_fin.wPrimExtra) (Inv := Inv o) hbS (by omega)
    (fun fuel snap hInv b => by dsimp only; rw [S.hAOutEnc b]; obtain ⟨_, _, hQF⟩ := S.hFin o fuel snap hInv b; exact ambPrimWords_simulateQ_bind_pure _ (hLiftW _ hbF (by omega) hQF) (fun p => ws.cOut.decodeOut p.1))
    (fun fuel' snap hInv gq hgqFit hqP => by obtain ⟨hHS, _, hQS⟩ := S.hStep o fuel' snap hInv gq hgqFit hqP; exact ⟨_, _, _, hHS, hQS⟩)
  obtain ⟨hHI, _, hQI⟩ := S.hInit o rc; dsimp only [ambCoinEval1]; rw [simulateQ_bind]
  exact ambPrimWords_mono (by omega) (by omega)
    (ambPrimWords_bind_add (hLiftW _ hbI (by omega) hQI) fun p₀ hp₀ =>
      hLoop _ qP_sub wEx_sub qFuel p₀.2 le_rfl ((sub o).hShort ()) hSubW
        (support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (support_restrictAnsAt_liftCoin_subset' CE _ hp₀)))

/-- **2-Stage `ambCoinEval2` `AmbPrimWords` propagation along `restrictAnsAt`.** -/
theorem coin2_ambPrimWords_restrictAnsAt {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec.{0, 0} ιP} {S₀ : OracleSpec.{0, 0} ι₀}
    {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    {CE : CoinTopEnv Prim bPrim S₀ bS₀}
    {w qWordsMax : ℕ} (hLiftW : CoinTopEnvLiftWords CE w qWordsMax)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val}
    {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool}
    {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}
    {qFuel₁ qFuel₂ : ℕ} {Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec}
    {InvPre InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop} {InvFin : Ctx → RAMSnapshot R.r → Prop}
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
      G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (hbI : Q_init.bPrimWords ≤ 512) (hbPr : Q_pre.bPrimWords ≤ 512)
    (hbR : Q_res.bPrimWords ≤ 512) (hbPo : Q_post.bPrimWords ≤ 512)
    (hbC : Q_cd.bPrimWords ≤ 512) (hbF : Q_fin.bPrimWords ≤ 512)
    (hqMax : 258 + (Q_init.wPrimExtra + qFuel₁ * Q_pre.wPrimExtra + Q_res.wPrimExtra +
      qFuel₂ * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤ qWordsMax)
    (o : Ctx) {qP_sub wEx_sub : ℕ}
    (hSubW : AmbPrimWords (s0OfSum (S₀ := S₀) (G := G_in)) (ansBudgetSum bS₀ ansG_in) w qWordsMax
      (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) ((sub o).comp ())) qP_sub wEx_sub)
    (rc : BitVec 256 × BitVec 256) :
    AmbPrimWords (s0OfId (S₀ := S₀)) bS₀ w qWordsMax
      (simulateQ (restrictAnsAt (spec := S₀) bS₀)
        (ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel₁ qFuel₂))
      (qP_sub + (Q_init.qPrim + qFuel₁ * Q_pre.qPrim + Q_res.qPrim + qFuel₂ * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim))
      (wEx_sub + (Q_init.wPrimExtra + qFuel₁ * Q_pre.wPrimExtra + Q_res.wPrimExtra + qFuel₂ * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra)) := by
  have hFinW : ∀ snap, InvFin o snap → ∀ b : Bool,
      AmbPrimWords (s0OfId (S₀ := S₀)) bS₀ w qWordsMax
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>=
            fun (outBits, _) => pure (ws.cOut.decodeOut outBits))) Q_fin.qPrim Q_fin.wPrimExtra := fun snap hIF b => by
    rw [S.hAOutEnc b, S.hIn2Enc, List.append_nil]; obtain ⟨_, _, hQF⟩ := S.hFin o snap hIF b
    exact ambPrimWords_simulateQ_bind_pure _ (hLiftW _ hbF (by omega) hQF) (fun p => ws.cOut.decodeOut p.1)
  have hCDFinW : ∀ fuel₁ snap, InvPre o fuel₁ snap → ∀ b : Bool,
      AmbPrimWords (s0OfId (S₀ := S₀)) bS₀ w qWordsMax
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          ((CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.chDoneP R.tCD snap (ws.cAOut.encode b)) >>=
            fun p => pure (ws.cCh.decodeOut p.1, .done b p.2)) >>= ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂))
        (Q_cd.qPrim + Q_fin.qPrim) (Q_cd.wPrimExtra + Q_fin.wPrimExtra) := fun fuel₁ snap hIPre b => by
    rw [S.hAOutEnc b]; obtain ⟨hHC, _, hQC⟩ := S.hCD o fuel₁ snap hIPre b; rw [bind_assoc, simulateQ_bind]
    exact ambPrimWords_bind_add (hLiftW _ hbC (by omega) hQC) fun p hp => by
      simp only [pure_bind, ambCoinEval2Cont]
      exact hFinW p.2 (support_restrictAnsAt_evalRAMPhase_of_halts hHC p (support_restrictAnsAt_liftCoin_subset' CE _ hp)) b
  have hPostLoop := ambCoinHandleLoop_ambPrimWords hLiftW (hdlP := R.handlePostP) (tStep := stepFuel w R.tPost R.tPostK ws.game)
    (game := ws.game) (cAOut := ws.cAOut)
    (cont := fun (b, snap₂) => CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap₂
      (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits))
    (qFuel := qFuel₂) (Q_step := Q_post) (qFin := Q_fin.qPrim) (wFin := Q_fin.wPrimExtra) (Inv := InvPost o) hbPo (by omega)
    (fun fuel₂ snap hIP b => hFinW snap (S.hPostFin o fuel₂ snap hIP) b)
    (fun fuel₂' snap hIP gq hgqFit hqP => by obtain ⟨hHP, _, hQP0⟩ := S.hPost o fuel₂' snap hIP gq hgqFit hqP; exact ⟨_, _, _, hHP, hQP0⟩)
  have hPreLoop := apw_handleLoop_gen (S_out := S₀) (s0Of := s0OfId (S₀ := S₀))
    (bS₀ := bS₀) (ansG_in := ansG_in) (ansOut := bS₀) (w := w) (qWordsMax := qWordsMax) (n_in := n_in)
    (qPredIn := qPredIn) (Inv := fun f s => f ≤ qFuel₁ ∧ InvPre o f s)
    (qStep := Q_pre.qPrim) (wStep := Q_pre.wPrimExtra)
    (qFin := Q_res.qPrim + qFuel₂ * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim)
    (wFin := Q_res.wPrimExtra + qFuel₂ * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra)
    (fun oa fuel₁ snap => ambCoinStage1Loop CE.liftCoin w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK ws.game)
      R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa fuel₁ snap >>= ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂)
    (fun b _ _ snap hI => by simp only [ambCoinStage1Loop, OracleComp.construct_pure]; exact ambPrimWords_mono (by omega) (by omega) (hCDFinW _ snap hI.2 b))
    (fun _ _ _ _ => by simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc])
    (fun pa _ _ _ _ _ ⟨h1, h2, h3, h4⟩ => by
      simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc]
      exact (apw_inr_iff (s0Of := s0OfId (S₀ := S₀)) pa _).2 ⟨h1, h2, h3, fun a => h4 a.1 a.2⟩)
    (fun _ _ _ snap hI => by simp only [ambCoinStage1Loop, OracleComp.construct_query_bind]; exact ambPrimWords_mono (by omega) (by omega) (hCDFinW _ snap hI.2 ws.cAOut.defaultVal))
    (fun gq mx q_rem w_rem fuel₁' _ snap _ ⟨hIF, hIPre⟩ hqP hgqFit hShNext hAW' hRec => by
      obtain ⟨hHPre, _, hQPre⟩ := S.hPre o _ snap hIPre gq hgqFit hqP
      have hPrMax : 258 + Q_pre.wPrimExtra / 2 ≤ qWordsMax := by
        have := (Nat.le_mul_of_pos_left Q_pre.wPrimExtra (by omega : 0 < _ + 1)).trans (Nat.mul_le_mul_right _ hIF); omega
      simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc]; rw [simulateQ_bind]
      refine ambPrimWords_mono
        (qP₁ := Q_pre.qPrim + (q_rem + fuel₁' * Q_pre.qPrim + (Q_res.qPrim + qFuel₂ * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim)))
        (wEx₁ := Q_pre.wPrimExtra + (w_rem + fuel₁' * Q_pre.wPrimExtra + (Q_res.wPrimExtra + qFuel₂ * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra)))
        (by rw [Nat.add_mul, Nat.one_mul]; omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
        (ambPrimWords_bind_add (hLiftW _ hbPr hPrMax hQPre) fun p hp => ?_)
      have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts hHPre p (support_restrictAnsAt_liftCoin_subset' CE _ hp)
      rcases p with ⟨_ | ⟨hd, tl⟩, snap'⟩
      · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
        exact hRec _ snap' (shortAnsAt_of_pair_encode_append hLen (by simpa using hSig)) ⟨by omega, hInv'⟩
      · cases hd
        · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
          exact hRec _ snap' (shortAnsAt_of_pair_encode_append hLen hSig) ⟨by omega, hInv'⟩
        · obtain ⟨hHRes, _, hQRes⟩ := hPostP
          simp only [pure_bind, ambCoinEval2Cont]; rw [simulateQ_bind]
          have hB := ambPrimWords_bind_add (hLiftW _ hbR (by omega) hQRes) fun pr hpr => by
            obtain ⟨hLen, hSig, hIPost₁⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHRes pr (support_restrictAnsAt_liftCoin_subset' CE _ hpr)
            have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
            exact hPostLoop _ q_rem w_rem qFuel₂ pr.2 le_rfl (hShNext _ hShAns) (hAW' _ hShAns) hIPost₁
          exact ambPrimWords_mono (by omega) (by omega) hB)
  obtain ⟨hHI, _, hQI⟩ := S.hInit o rc; dsimp only [ambCoinEval2]; rw [simulateQ_bind]
  have hB := ambPrimWords_bind_add (hLiftW _ hbI (by omega) hQI) fun p₀ hp₀ =>
    hPreLoop _ qP_sub wEx_sub qFuel₁ qFuel₁ p₀.2 le_rfl ((sub o).hShort ()) hSubW
      ⟨le_rfl, support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (support_restrictAnsAt_liftCoin_subset' CE _ hp₀)⟩
  exact ambPrimWords_mono (by omega) (by omega) hB

/-- `capInrChal` preserves `AmbPrimWords` (replacing halted challenger branches by `pure false`). -/
theorem ambPrimWords_capInrChal {ι₀ ιW : Type} {S₀ : OracleSpec.{0, 0} ι₀}
    {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bS₀ : S₀.Domain → ℕ} {bChal : W_leaf.Domain → ℕ}
    {w qWordsMax qP wEx : ℕ}
    (q_chal : ℕ) (X : OracleComp (unifSpec + (S₀ + W_leaf)) Bool)
    (h : AmbPrimWords (s0OfSum (S₀ := S₀) (G := W_leaf)) (ansBudgetSum bS₀ bChal) w qWordsMax
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) X) qP wEx) :
    AmbPrimWords (s0OfSum (S₀ := S₀) (G := W_leaf)) (ansBudgetSum bS₀ bChal) w qWordsMax
      (simulateQ (restrictAnsAt (spec := S₀ + W_leaf) (ansBudgetSum bS₀ bChal))
        (capInrChal q_chal X)) qP wEx := by
  induction X using OracleComp.inductionOn generalizing q_chal qP wEx with
  | pure _ => dsimp only [capInrChal]; simp only [OracleComp.construct_pure, simulateQ_pure]; trivial
  | query_bind q mx ih =>
      rcases q with u | (pa | wq)
      · simp only [capInrChal, OracleComp.construct_query_bind]
        exact (apw_unif_iff u _).2 fun r => ih r q_chal ((apw_unif_iff u mx).1 h r)
      · simp only [capInrChal, OracleComp.construct_query_bind]
        obtain ⟨h1, h2, h3, h4⟩ := (apw_inr_iff (s0Of := s0OfSum (S₀ := S₀) (G := W_leaf)) (.inl pa) mx).1 h
        exact (apw_inr_iff (s0Of := s0OfSum (S₀ := S₀) (G := W_leaf)) (.inl pa) _).2 ⟨h1, h2, h3, fun a => ih a.1 q_chal (h4 a)⟩
      · cases q_chal with
        | zero => dsimp only [capInrChal]; simp only [OracleComp.construct_query_bind, simulateQ_pure]; trivial
        | succ q' =>
            simp only [capInrChal, OracleComp.construct_query_bind]
            exact (apw_inr_iff (s0Of := s0OfSum (S₀ := S₀) (G := W_leaf)) (.inr wq) _).2 fun a =>
              ih a.1 q' ((apw_inr_iff (s0Of := s0OfSum (S₀ := S₀) (G := W_leaf)) (.inr wq) mx).1 h a)

private theorem len_le_mul_of_wordsFor_le {w L K : ℕ} (hw : 0 < w) (h : wordsFor w L ≤ K) :
    L ≤ w * K := by
  unfold wordsFor at h; simp only [show ¬ w = 0 by omega, ↓reduceIte] at h
  have h2 := Nat.div_add_mod (L + w - 1) w; have h3 := Nat.mod_lt (L + w - 1) hw
  have h4 := Nat.mul_le_mul_left w h; omega

private theorem compGuardBudget_of_ambPrimWords_gen {ι₀ ιOut : Type}
    {S₀ : OracleSpec.{0, 0} ι₀} {S_out : OracleSpec.{0, 0} ιOut}
    [BitCodec S₀.Domain] [BitCodec S_out.Domain] [BitCodec (Σ q : S_out.Domain, S_out.Range q)]
    {s0Of : S_out.Domain → Option S₀.Domain} {ansOut : S_out.Domain → ℕ}
    (clsP isScanned : S_out.Domain → Bool)
    (hCls : ∀ sq, match s0Of sq with
      | none => clsP sq = false
      | some pa => clsP sq = true ∧ (BitCodec.encode sq).length ≤ (BitCodec.encode pa).length + 1)
    {w qWordsMax qP wEx : ℕ} (hw : 0 < w) {α : Type}
    {t : OracleComp (unifSpec + specAnsAt S_out ansOut) α}
    (h : AmbPrimWords s0Of ansOut w qWordsMax t qP wEx) :
    CompGuardBudget clsP isScanned (w * qWordsMax) w t (2885 * qP + 3 * wEx) := by
  induction t using OracleComp.inductionOn generalizing qP wEx with
  | pure _ => trivial
  | query_bind q mx ih =>
      simp only [AmbPrimWords, CompGuardBudget, OracleComp.construct_query_bind] at h ⊢
      rcases q with u | sq
      · exact fun v => ih v (h v)
      · have hc := hCls sq
        cases hS : s0Of sq with
        | none => simp only [hS] at h hc; simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact fun a => ih a (h a)
        | some pa =>
            simp only [hS] at h hc; simp only [hc.1, ↓reduceIte]
            obtain ⟨hq0, hqw, h2qw, hCont⟩ := h
            have hQLen : (BitCodec.encode sq).length ≤ w * qWordsMax := hc.2.trans (len_le_mul_of_wordsFor_le hw hqw)
            have hWfLe := wordsFor_mono w hc.2
            have hStepLe : guardStepCost isScanned w sq ≤ 2885 + 3 * (2 * wordsFor w ((BitCodec.encode pa).length + 1) - 514) := by
              unfold guardStepCost; split_ifs <;> omega
            exact ⟨hQLen, by omega, fun a => compGuardBudget_mono (by omega) (ih a (hCont a))⟩

theorem compGuardBudget_of_ambPrimWords_adv {ι₀ ιW : Type}
    {S₀ : OracleSpec.{0, 0} ι₀} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bS₀ : S₀.Domain → ℕ} {bChal : W_leaf.Domain → ℕ}
    (isScanned : (S₀ + W_leaf).Domain → Bool)
    {w qWordsMax qP wEx : ℕ} (hw : 0 < w) {α : Type}
    {t : OracleComp (unifSpec + specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ bChal)) α}
    (h : AmbPrimWords (s0OfSum (S₀ := S₀) (G := W_leaf)) (ansBudgetSum bS₀ bChal) w qWordsMax t qP wEx) :
    CompGuardBudget (clsPredTwoSum 0) isScanned (w * qWordsMax) w t (2885 * qP + 3 * wEx) :=
  compGuardBudget_of_ambPrimWords_gen (clsPredTwoSum 0) isScanned
    (fun sq => by rcases sq with pa | _; exact ⟨rfl, by change (false :: BitCodec.encode pa).length ≤ _; simp⟩; rfl) hw h

theorem compGuardBudget_of_ambPrimWords_coin {ι₀ : Type}
    {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ} (isScanned : S₀.Domain → Bool)
    {w qWordsMax qP wEx : ℕ} (hw : 0 < w) {α : Type}
    {t : OracleComp (unifSpec + specAnsAt S₀ bS₀) α}
    (h : AmbPrimWords (s0OfId (S₀ := S₀)) bS₀ w qWordsMax t qP wEx) :
    CompGuardBudget (clsPredOne 0) isScanned (w * qWordsMax) w t (2885 * qP + 3 * wEx) :=
  compGuardBudget_of_ambPrimWords_gen (clsPredOne 0) isScanned (fun pa => by dsimp only [s0OfId]; exact ⟨rfl, Nat.le_succ _⟩) hw h

end AmbPrimWordsPropagation

/-! ## §4. Universal Guard Fit & Time-Slack Closer -/

section GuardBudgetArithmetic

@[expose] def guardQWordsMax (ℓ qep qInst n : ℕ) : ℕ :=
  258 + 32 * sessionCostSum ℓ qep qInst + 3 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1))

@[expose] def guardQLenMax (w ℓ qep qInst n : ℕ) : ℕ :=
  w * guardQWordsMax ℓ qep qInst n

@[expose] def guardChainB0 (ℓ qep qInst n B_exec : ℕ) : ℕ :=
  B_exec + (2885 * (3 * sessionCostSum ℓ qep qInst) +
    3 * (192 * sessionCostSum ℓ qep qInst + 32 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1))))

private theorem wordsFor_mul_self_eq {w K : ℕ} (hw : 0 < w) :
    wordsFor w (w * K) = K := by
  unfold wordsFor
  simp only [show ¬ w = 0 by omega, ↓reduceIte]
  have hEq : w * K + w - 1 = (w - 1) + K * w := by rw [Nat.mul_comm w K]; omega
  rw [hEq, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt (by omega), Nat.zero_add]

private theorem wordsFor_mul_add_le {w M R : ℕ} (hw : 0 < w) :
    wordsFor w (w * M + R) ≤ M + wordsFor w R := by
  unfold wordsFor
  simp only [show ¬ w = 0 by omega, ↓reduceIte]
  have hEq : w * M + R + w - 1 = (R + w - 1) + M * w := by rw [Nat.mul_comm w M]; omega
  rw [hEq, Nat.add_mul_div_right _ _ hw]
  omega

/-- **Universal Guard Fit & Slack Theorem (`chainGuard_fits_and_slack_le`):**
discharges `qWordsMax` phase sufficiency, `26 * ℓ + 20000 < 2 ^ w`, `hAbortFit` across all
`o < 15 * bankSz w`, and `guardChainB0 + abortOnceCost ≤ 16384 * C_S + 150 * X + 2 ^ 21`. -/
theorem chainGuard_fits_and_slack_le {w ℓ qep q qInst T_base n B_exec : ℕ}
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hqInst : q ≤ qInst)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_base n) (sessionIOBound ℓ qep n))
    (hBExec : B_exec ≤ 6800 * sessionCostSum ℓ qep qInst +
      25 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1))) :
    let K_q := guardQWordsMax ℓ qep qInst n
    let qLen := guardQLenMax w ℓ qep qInst n
    (∀ {c_map qF n_red : ℕ}, c_map ≤ sessionCostSum ℓ qep qInst →
      qF ≤ q + 2 → n_red ≤ sessionIOBound ℓ qep n →
      258 + (64 * c_map + 4 * ((qF + 1) * (n_red + 1))) / 2 ≤ K_q) ∧
    26 * ℓ + 20000 < 2 ^ w ∧
    (∀ o < 15 * bankSz w,
      Fits w (3 * qLen + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * qLen + 9 * ℓ + 2 ^ 23 + 8))) ∧
    guardChainB0 ℓ qep qInst n B_exec + abortOnceCost w ℓ qLen ≤
      16384 * sessionCostSum ℓ qep qInst +
        150 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 2 ^ 21 := by
  intro K_q qLen; obtain ⟨hw64, hw192⟩ := hWin; have hw0 : 0 < w := by omega
  have hℓ1 : ℓ < 1000000 := by norm_num at hℓ; exact hℓ
  have h23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have h21 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
  have hTHParts : 1572864 * sessionCostSum ℓ qep qInst + 16384 * ((qInst + 3) * (sessionIOBound ℓ qep n + 1)) + 8192 ≤
      sessionTimeH ℓ qep qInst T_base n := by
    unfold sessionTimeH sessionStepTimeMax sessionPrimCap ramTime linkOverhead ramTimeK ramQueryIOK ramTime0
    dsimp only; rw [show qInst + 2 + 1 = qInst + 3 by omega]
    generalize sessionCostSum ℓ qep qInst = C_S; generalize (qInst + 3) * (sessionIOBound ℓ qep n + 1) = X; clear * -; omega
  have hBankPow : 16 * bankSz w = 2 ^ w := by
    unfold bankSz; calc 16 * 2 ^ (w - 4) = 2 ^ 4 * 2 ^ (w - 4) := by norm_num
      _ = 2 ^ (4 + (w - 4)) := (pow_add 2 4 (w - 4)).symm
      _ = 2 ^ w := congrArg (2 ^ ·) (by omega)
  have hTHLtBank : sessionTimeH ℓ qep qInst T_base n < bankSz w := by
    have hPowW : (16 * sessionTimeH ℓ qep qInst T_base n + sessionIOBound ℓ qep n + 1) * (w + 1) < 2 ^ w :=
      lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _) (Nat.pow_le_pow_right (by norm_num) hW)
    have h1 : 16 * sessionTimeH ℓ qep qInst T_base n < 16 * bankSz w := by
      rw [hBankPow]; refine lt_trans ?_ hPowW
      exact lt_of_lt_of_le (by omega : 16 * sessionTimeH ℓ qep qInst T_base n < 16 * sessionTimeH ℓ qep qInst T_base n + sessionIOBound ℓ qep n + 1)
        (Nat.le_mul_of_pos_right _ (by omega))
    omega
  clear hW hℓ
  have hWfQLen : wordsFor w qLen = K_q := wordsFor_mul_self_eq hw0
  have hWf3 : wordsFor w (3 * qLen + 9 * ℓ + 2 ^ 23 + 8) ≤ 3 * K_q + 300000 := by
    rw [show 3 * qLen + 9 * ℓ + 2 ^ 23 + 8 = w * (3 * K_q) + (9 * ℓ + 2 ^ 23 + 8) by dsimp only [qLen, K_q]; unfold guardQLenMax; ring]
    have h1 := wordsFor_mul_add_le (w := w) (M := 3 * K_q) (R := 9 * ℓ + 2 ^ 23 + 8) hw0
    have h2 := wordsFor_le_div64_add_two hw64 (9 * ℓ + 2 ^ 23 + 8)
    have hDivLt : (9 * ℓ + 2 ^ 23 + 8) / 64 < 299998 := by rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 64), h23]; omega
    exact h1.trans (Nat.add_le_add_left (h2.trans (by omega)) (3 * K_q))
  have hCSBig : 900000000 ≤ sessionCostSum ℓ qep qInst := by
    have hR : 102404096 * (qInst + 3) ^ 2 ≤ ratchetCostBudgetA (qInst + 2) (qep + 1) := by
      unfold ratchetCostBudgetA; calc _ = 2 ^ 12 * (qInst + 2 + 1) ^ 2 * 25001 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by unfold maxForwardJumps; exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) 25000)
    have hA : 1024 * (qInst + 3) ^ 2 ≤ ratchetFsAdapterBudgetA (qInst + 2) (qep + 1) := by
      unfold ratchetFsAdapterBudgetA; calc _ = 2 ^ 10 * (qInst + 2 + 1) ^ 2 := by ring
        _ ≤ _ := le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    have hCSPos : 102405120 * (qInst + 3) ^ 2 ≤ sessionCostSum ℓ qep qInst :=
      calc _ = 102404096 * (qInst + 3) ^ 2 + 1024 * (qInst + 3) ^ 2 := by ring
        _ ≤ _ := Nat.add_le_add hR hA
        _ ≤ _ := by unfold sessionCostSum; exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hMul9 := Nat.mul_le_mul_left 102405120 (show 9 ≤ (qInst + 3) ^ 2 by calc 9 = 3 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by omega) 2)
    exact le_trans (by norm_num) (hMul9.trans hCSPos)
  have hW3 : 3 * qLen ≤ 576 * K_q := by
    dsimp only [qLen, K_q]; unfold guardQLenMax
    calc _ = (3 * w) * guardQWordsMax ℓ qep qInst n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  refine ⟨fun {c_map qF n_red} hc hqF hnR => ?_, ?_, fun o ho => ?_, ?_⟩
  · have hMul := Nat.mul_le_mul (show qF + 1 ≤ qInst + 3 by omega) (show n_red + 1 ≤ sessionIOBound ℓ qep n + 1 by omega)
    dsimp only [K_q]; unfold guardQWordsMax
    generalize sessionCostSum ℓ qep qInst = C_S at hc ⊢
    generalize (qInst + 3) * (sessionIOBound ℓ qep n + 1) = X at hMul ⊢
    clear * - hc hMul; omega
  · refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) hw64)
    have : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
    omega
  · dsimp only [K_q] at hW3 hWf3; unfold guardQWordsMax at hW3 hWf3
    unfold Fits; rw [← hBankPow]; rw [h23]
    generalize sessionCostSum ℓ qep qInst = C_S at hTHParts hCSBig hW3 hWf3 ⊢
    generalize (qInst + 3) * (sessionIOBound ℓ qep n + 1) = X at hTHParts hW3 hWf3 ⊢
    clear * - hℓ1 hTHParts hTHLtBank ho hCSBig hW3 hWf3 h23; rw [h23] at hWf3; omega
  · unfold abortOnceCost guardChainB0; rw [hWfQLen]; dsimp only [K_q] at hWf3 ⊢; unfold guardQWordsMax at hWf3 ⊢; rw [h21]
    generalize sessionCostSum ℓ qep qInst = C_S at hBExec hWf3 ⊢
    generalize (qInst + 3) * (sessionIOBound ℓ qep n + 1) = X at hBExec hWf3 ⊢
    clear * - hBExec hWf3; omega

end GuardBudgetArithmetic

end Computational.Proofs.WordRAM.Session.SessChainGuardBridge
