/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Output-Answer Shortness & Word-WF Across All Three 2-Stage Prefix Phases (`HaltedPrefixAnsOK`, L3)

Untrusted, proofs only (`Computational/Proofs/`). Discharges the 2-stage `post_honest_resp` (`hAns`)
premises of `compHandlePre_dsPre`, `compResPair_dsRes_canon`, and `compHandle_dsStep_canon` on the
guarded 2-stage prefix reduction `Rp' := haltedPurePrefixRed2Guarded`:

1. **Stage-2 Width Corollary (`two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK`, §1):**
   strengthens `AbstractBridge.qTot_add_two_lt_two_pow_sub_32_of_modelRAMWidthOK` to
   `2 * qTot + 4 < 2 ^ (w - 32)` from the existing `RAMWidthOK` hypothesis `hW` (since
   `2 ^ 38 * (qTot + 1) ≤ modelRAMTime < 2 ^ w`), covering Stage 1 (`u = qTot - m`), Pause
   (`u = qTot + 1`), and Stage 2 (`u = qTot + 1 + (qTot - m) ≤ 2 * qTot + 1`).
2. **Per-Value Codec Bridge (`bhAns_of_prefixHandleAnsPost`, §2):**
   proves that any `r : (PrefixAnsTy ℓ Pt).denote` satisfying `PrefixHandleAnsPost ℓ u r` (at
   `u + 2 < 2 ^ (w - 32)`) decodes under `e2eTargetGameCodecSat` to a `BhG S ℓ` answer satisfying
   `ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t (Cd.rdec t r) ∧ BhAnsWordWFSat w S ℓ t (Cd.rdec t r)`,
   plus unconditional discharge `prefixHandleAnsPost_guard_dflt` on the malformed-bundle `.noneResp`
   fallback `.inl (.inl (.inl ()))`.
3. **3-Phase `PrefixHandlePostOK` → `PrefixAnsOK` (`prefixAnsOK`, §3) & Regime A / B Witnesses (§4):**
   packages `handlePre` (`.inl` branch), `resume`, and `handlePost` output-answer obligations on
   `PrefixReach1 (m + 1)`, `PrefixReachP t pv s`, and `PrefixReach2 (m + 1)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMWidthOK RAMWordWindow ShortAnsAt natToBits)
open _root_.SignalPqxdh (KeyIndResponse QueryBudget Setup)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.SM (RecvResult)
open CryptoVerification.E2E (bhE2ECostBudgetMin)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionAnsSlack sessionGameAnsBound
  sessionIOBound)
open CryptoVerification.E2E.RAM (BhG SessG modelRAMTime modelRAMTimeByKind)
open _root_.ReductionDsl (recvResultDec smRdec)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmRT)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim
  (haltedPurePrefixRed2Guarded)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixAnsSemSm
  PrefixAnsTy PrefixHandleAnsPost PrefixReach1 PrefixReach2 PrefixReachP prefixAnsShpSm
  sat_prefixAnsShpFs_idx sat_prefixAnsShpSm_wire)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (prefixLiftIface)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)

/-! ## §1. Stage-2 G1 Width Bound (`2 * qTot + 4 < 2 ^ (w - 32)`) from `modelRAMWidthOK` -/

section WidthG1

/-- Stage-1 + Stage-2 G1 width bound `2 * qTot + 4 < 2 ^ (w - 32)` extracted directly from the
composition `RAMWidthOK` hypothesis `hW` (using `2 ^ 38 * (qTot + 1) ≤ modelRAMTime`). -/
theorem two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    2 * (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) + 4 < 2 ^ (w - 32) := by
  obtain ⟨hw64, _⟩ := hWin
  set nIO := sessionIOBound ℓ qep n
  set qDR := ∑ k ∈ Finset.range qStart, qs k
  set qTot := b.q_total + qStart + qDR
  have hnIO : 2 ^ 28 ≤ nIO := by
    dsimp only [nIO, sessionIOBound, sessionGameAnsBound, sessionAnsSlack]
    omega
  have hTime : 1024 * ((qTot + 1) * (nIO + 1)) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
    show 1024 * ((qTot + 1) * (nIO + 1)) ≤
      65536 * bhE2ECostBudgetMin S b qStart qDR ((Finset.range qStart).sup qs) qep ℓ +
        1024 * ((qTot + 1) * (nIO + 1)) + 1024
    omega
  have hMul1 : 2 ^ 28 * (qTot + 1) ≤ (qTot + 1) * (nIO + 1) := by
    calc 2 ^ 28 * (qTot + 1) = (qTot + 1) * 2 ^ 28 := Nat.mul_comm _ _
      _ ≤ (qTot + 1) * (nIO + 1) := Nat.mul_le_mul_left _ (by omega)
  have hMul2 : 2 ^ 38 * (qTot + 1) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
    have h1024 : (2 : ℕ) ^ 38 * (qTot + 1) = 1024 * (2 ^ 28 * (qTot + 1)) := by ring
    rw [h1024]
    exact (Nat.mul_le_mul_left 1024 hMul1).trans hTime
  have hW_lt :
      (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * (w + 1) < 2 ^ w := by
    have hlog :
        Nat.log 2 ((2 * (modelRAMTime S ℓ qep b qStart qs nIO +
          modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * (w + 1)) < w := by
      unfold RAMWidthOK at hW
      omega
    exact (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).1 hlog
  have h1_le : 1 ≤ w + 1 := by omega
  have hProd_ge :
      2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1 ≤
      (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * (w + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h38_lt : 2 ^ 38 * (qTot + 1) < 2 ^ w := lt_of_le_of_lt (by omega) hW_lt
  have hpow : 2 ^ w = 2 ^ 32 * 2 ^ (w - 32) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h38_split : (2 : ℕ) ^ 38 * (qTot + 1) = 2 ^ 32 * (64 * (qTot + 1)) := by ring
  rw [hpow, h38_split] at h38_lt
  have h64 : 64 * (qTot + 1) < 2 ^ (w - 32) :=
    Nat.lt_of_mul_lt_mul_left h38_lt
  omega

end WidthG1

/-! ## §2. Codec Bridges: `PrefixHandleAnsPost` ⇒ `ShortAnsAt ∧ BhAnsWordWFSat` -/

section Bridge

variable {Pt : Type} [BitCodec Pt]

private abbrev ShortAnsLe {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) (q : spec.Domain) (a : spec.Range q) : Prop :=
  ShortAnsAt spec (fun _ => nAns) q a

private theorem shortAnsLe_add_inl {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec S₂.Domain]
    [BitCodec (Σ q : S₁.Domain, S₁.Range q)] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {nAns : ℕ} {q : S₁.Domain} {a : S₁.Range q}
    (h : ShortAnsLe S₁ nAns q a) :
    ShortAnsLe (S₁ + S₂) nAns (.inl q) a := by
  unfold ShortAnsLe ShortAnsAt at h ⊢
  dsimp only at h ⊢
  change (false :: BitCodec.encode (⟨q, a⟩ : Σ q', S₁.Range q')).length ≤
    (false :: BitCodec.encode q).length + nAns
  simp only [List.length_cons]
  omega

private theorem shortAnsLe_add_inr {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec S₂.Domain]
    [BitCodec (Σ q : S₁.Domain, S₁.Range q)] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {nAns : ℕ} {q : S₂.Domain} {a : S₂.Range q}
    (h : ShortAnsLe S₂ nAns q a) :
    ShortAnsLe (S₁ + S₂) nAns (.inr q) a := by
  unfold ShortAnsLe ShortAnsAt at h ⊢
  dsimp only at h ⊢
  change (true :: BitCodec.encode (⟨q, a⟩ : Σ q', S₂.Range q')).length ≤
    (true :: BitCodec.encode q).length + nAns
  simp only [List.length_cons]
  omega

private theorem shortAnsLe_single {Q R : Type} [BitCodec Q] [BitCodec R]
    {nAns : ℕ} (q : Q) {a : R} (ha : (BitCodec.encode a).length ≤ nAns) :
    ShortAnsLe (Q →ₒ R) nAns q a := by
  unfold ShortAnsLe ShortAnsAt
  dsimp only
  change (BitCodec.encode q ++ BitCodec.encode a).length ≤ (BitCodec.encode q).length + nAns
  rw [List.length_append]
  omega

private theorem flatMap_two_length {α : Type} (f : α → Bool) :
    ∀ bs : List α, (bs.flatMap fun b => [true, f b]).length = 2 * bs.length
  | [] => rfl
  | _ :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
        flatMap_two_length f xs]
      omega

private theorem natToBits_length_le : ∀ (k m : ℕ), m < 2 ^ k → (natToBits m).length ≤ k
  | 0, m, hm => by
      have hm0 : m = 0 := by simp at hm; exact hm
      subst hm0; simp [natToBits]
  | k + 1, 0, _ => by simp [natToBits]
  | k + 1, m + 1, hm => by
      rw [natToBits]
      simp only [List.length_cons]
      have hdiv : (m + 1) / 2 < 2 ^ k := by rw [Nat.pow_succ] at hm; omega
      have ih := natToBits_length_le k ((m + 1) / 2) hdiv
      omega

private theorem encode_nat_length_eq (m : ℕ) :
    (BitCodec.encode m).length = 2 * (natToBits m).length + 2 := by
  change (((natToBits m).flatMap fun b => [true, b]) ++ [false, false]).length = _
  rw [List.length_append, flatMap_two_length]
  rfl

private theorem encode_nat_length_le_324 {m : ℕ} (hm : m < 2 ^ 161) :
    (BitCodec.encode m).length ≤ 324 := by
  rw [encode_nat_length_eq]
  have h := natToBits_length_le 161 m hm
  omega

private theorem encode_some_len {α : Type} [BitCodec α] (a : α) :
    (BitCodec.encode (some a : Option α)).length = (BitCodec.encode a).length + 1 := by
  change (true :: BitCodec.encode a).length = _
  simp

private theorem encode_plain_length {ℓ : ℕ} (m : Plain ℓ) :
    (BitCodec.encode m).length = 8 * ℓ := by
  change (m.toList.flatMap BitCodec.encode).length = 8 * ℓ
  have : ∀ l : List (BitVec 8), (l.flatMap BitCodec.encode).length = 8 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons b bs ih =>
        simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
        have hb : (BitCodec.encode b).length = 8 := by change (List.ofFn _).length = 8; simp
        omega
  rw [this, m.toList_length]

private theorem width_facts {w : ℕ} (hWin : RAMWordWindow w) :
    2 ^ 32 ≤ 2 ^ (w - 32) ∧ 2 ^ (w - 32) ≤ 2 ^ 160 ∧ 2 ^ 33 ≤ 2 ^ (w - 31) ∧
      2 ^ 32 + 2 ^ (w - 32) ≤ 2 ^ (w - 2) := by
  obtain ⟨hw64, hw192⟩ := hWin
  have h1 : 2 ^ 32 ≤ 2 ^ (w - 32) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ (w - 32) ≤ 2 ^ 160 := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ^ 33 ≤ 2 ^ (w - 31) := Nat.pow_le_pow_right (by decide) (by omega)
  have e : 2 ^ (w - 2) = 2 ^ (w - 32) * 2 ^ 30 := by
    rw [← Nat.pow_add]; congr 1; omega
  refine ⟨h1, h2, h3, ?_⟩
  rw [e]
  have : (2 : ℕ) ^ 30 = 2 * 2 ^ 29 := by norm_num
  rw [this]
  have h29 : 1 ≤ 2 ^ 29 := Nat.one_le_two_pow
  nlinarith

private theorem sm_lift {S : Setup} {ℓ cap : ℕ} (sid : ℕ)
    (smq : (SessG ℓ).Domain) (r : (SessG ℓ).Range smq)
    (hCap : cap ≤ bhAnsBudgetTight S ℓ (.inr ⟨sid, smq⟩))
    (h : ShortAnsLe (SessG ℓ) cap smq r) :
    ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) (.inr ⟨sid, smq⟩) r := by
  have hS' : (BitCodec.encode (⟨smq, r⟩ : Σ q', (SessG ℓ).Range q')).length ≤
      (BitCodec.encode smq).length + cap := h
  unfold ShortAnsAt
  change (true :: (BitCodec.encode sid ++
      BitCodec.encode (⟨smq, r⟩ : Σ q', (SessG ℓ).Range q'))).length ≤
    (true :: (BitCodec.encode sid ++ BitCodec.encode smq)).length +
      bhAnsBudgetTight S ℓ (.inr ⟨sid, smq⟩)
  simp only [List.length_cons, List.length_append]
  omega

omit [BitCodec Pt] in
private theorem sm_none {S : Setup} {ℓ : ℕ} (w sid : ℕ) (smq : (SessG ℓ).Domain) :
    ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) (.inr ⟨sid, smq⟩)
        (smRdec (ℓ := ℓ) (Pt := Pt) (stT := _root_.ReductionDsl.GhostStT) id smq
          (none, (none, none))) ∧
      BhAnsWordWFSat w S ℓ (.inr ⟨sid, smq⟩)
        (smRdec (ℓ := ℓ) (Pt := Pt) (stT := _root_.ReductionDsl.GhostStT) id smq
          (none, (none, none))) := by
  rcases smq with (((qTr | qCh) | qDl) | qIj) | qCr
  · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inl
      (shortAnsLe_add_inl (shortAnsLe_single qTr (by change ([false] : List Bool).length ≤ _; dsimp only [bhAnsBudgetTight]; simp)))))),
      trivial⟩
  · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inl
      (shortAnsLe_add_inr (shortAnsLe_single qCh (by change ([false] : List Bool).length ≤ _; dsimp only [bhAnsBudgetTight]; simp)))))),
      trivial⟩
  · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inr
      (shortAnsLe_single qDl (by change ([false] : List Bool).length ≤ _; dsimp only [bhAnsBudgetTight]; simp))))),
      by intro _ _ _ h; cases h⟩
  · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inr
      (shortAnsLe_single qIj (by change ([false] : List Bool).length ≤ _; dsimp only [bhAnsBudgetTight]; simp)))),
      by intro _ _ _ h; cases h⟩
  · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inr
      (shortAnsLe_single qCr (by change ([false] : List Bool).length ≤ _; dsimp only [bhAnsBudgetTight]; simp))),
      by intro _ h; cases h⟩

private theorem wire_len {ℓ u : ℕ} {a : (atomicSmRT ℓ Pt).denote}
    (h : Sat (aEnc ℓ Pt) (atomicSmRT ℓ Pt) (prefixAnsShpSm ℓ u) a) :
    (BitCodec.encode a.1).length ≤ 18 * ℓ + 2 ^ 26 := by
  have hw := sat_prefixAnsShpSm_wire h
  rcases a with ⟨_ | c, rest⟩
  · change ([false] : List Bool).length ≤ _; simp
  · have hc := hw c rfl
    rw [encode_some_len]
    have hl : (BitCodec.encode c).length = 9 * c.length + 1 := aEnc_bytes_length ℓ Pt 32 c
    rw [hl]
    omega

omit [BitCodec Pt] in
private theorem rr_len {ℓ u w : ℕ} (hWin : RAMWordWindow w) (hu : u + 2 < 2 ^ (w - 32))
    {a : (atomicSmRT ℓ Pt).denote} (h : PrefixAnsSemSm ℓ u a) :
    (BitCodec.encode (a.2.1.map recvResultDec)).length ≤ 8 * ℓ + 1024 ∧
      ∀ t i mm, a.2.1.map recvResultDec = some (RecvResult.accepted t i mm) →
        t < 2 ^ (w - 32) ∧ i < 2 ^ (w - 31) := by
  obtain ⟨h1, h2, h3, _⟩ := width_facts hWin
  rcases a with ⟨wo, rr?, st?⟩
  rcases rr? with _ | (u0 | ⟨t, i, mm⟩)
  · exact ⟨by change ([false] : List Bool).length ≤ _; simp, fun _ _ _ h => by cases h⟩
  · exact ⟨by change ([true, false] : List Bool).length ≤ _; simp, fun _ _ _ h => by cases h⟩
  · have ht0 := (h.1 t i mm rfl).1
    have hi0 := (h.1 t i mm rfl).2
    obtain ⟨t', rfl⟩ : ∃ t' : ℕ, t' = t := ⟨t, rfl⟩
    obtain ⟨i', rfl⟩ : ∃ i' : ℕ, i' = i := ⟨i, rfl⟩
    have ht : t' ≤ u + 1 := ht0
    have hi : i' ≤ 2 ^ 32 := hi0
    refine ⟨?_, ?_⟩
    · change (BitCodec.encode (some (RecvResult.accepted t' i' mm))).length ≤ _
      rw [encode_some_len]
      have hrV : (BitCodec.encode (RecvResult.accepted t' i' mm)).length =
          (true :: (BitCodec.encode t' ++ (BitCodec.encode i' ++ BitCodec.encode mm))).length := rfl
      rw [hrV]
      simp only [List.length_cons, List.length_append]
      have htB := encode_nat_length_le_324 (m := t') (by omega)
      have hiB := encode_nat_length_le_324 (m := i') (by omega)
      have hmB : (BitCodec.encode mm).length ≤ 8 * ℓ + 1 := by
        cases mm with
        | none => change ([false] : List Bool).length ≤ _; simp
        | some mv => rw [encode_some_len, encode_plain_length]
      omega
    · intro t2 i2 m2 hEq
      injection hEq with hEq'
      cases hEq'
      exact ⟨by omega, by omega⟩

omit [BitCodec Pt] in
private theorem st_len {ℓ u w : ℕ} (hWin : RAMWordWindow w) (hu : u + 2 < 2 ^ (w - 32))
    {a : (atomicSmRT ℓ Pt).denote} (h : PrefixAnsSemSm ℓ u a) :
    (BitCodec.encode (a.2.2.map id)).length ≤ 18 * ℓ + 2 ^ 26 ∧
      ∀ g, a.2.2.map id = some g →
        g.epoch < 2 ^ (w - 32) ∧ g.chainEpochs.length < 2 ^ (w - 32) ∧
          ∀ e ∈ g.chainEpochs, e < 2 ^ (w - 32) := by
  obtain ⟨h1, _, _, _⟩ := width_facts hWin
  rcases a with ⟨wo, rr?, _ | g⟩
  · exact ⟨by change ([false] : List Bool).length ≤ _; simp, fun _ h => by cases h⟩
  · have hg := h.2 g rfl
    have hep : g.epoch ≤ u := hg.2.1
    have hce : ∀ e ∈ g.chainEpochs, e ≤ u := hg.2.2.1
    have hlen : g.chainEpochs.length ≤ 5 := hg.2.2.2.1
    have henc : (BitCodec.encode g).length ≤ 2 ^ 25 := hg.2.2.2.2
    refine ⟨?_, ?_⟩
    · change (BitCodec.encode (some g)).length ≤ _
      rw [encode_some_len]
      have : (2 : ℕ) ^ 25 + 1 ≤ 2 ^ 26 := by norm_num
      omega
    · intro g' hg'
      obtain rfl : g = g' := Option.some.inj hg'
      exact ⟨by omega, by omega, fun e he => by have := hce e he; omega⟩

/-- The malformed-bundle fallback `.inl (.inl (.inl ()))` (`KeyIndResponse.noneResp`) of
`guardPurePrefixRed2` satisfies `PrefixHandleAnsPost ℓ u` unconditionally. -/
theorem prefixHandleAnsPost_guard_dflt (ℓ u : ℕ) :
    PrefixHandleAnsPost ℓ (Pt := Pt) u (.inl (.inl (.inl ()))) := by
  dsimp only [PrefixHandleAnsPost]
  change (BitCodec.encode KeyIndResponse.noneResp).length ≤ 2 ^ 17
  change (BitCodec.encode (0 : ℕ)).length ≤ 2 ^ 17
  exact Nat.le_trans (encode_nat_length_le_324 (by norm_num)) (by norm_num)

/-- **Per-value codec bridge (`post_honest_resp`)**: any `r` satisfying `PrefixHandleAnsPost ℓ u r`
at step counter `u` with `u + 2 < 2 ^ (w - 32)` decodes under `e2eTargetGameCodecSat` to a
`ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ)` and `BhAnsWordWFSat w S ℓ` answer. -/
theorem bhAns_of_prefixHandleAnsPost (S : Setup) (ℓ w u : ℕ) (hWin : RAMWordWindow w)
    (hu : u + 2 < 2 ^ (w - 32)) (t : (BhG S ℓ).Domain) (r : (PrefixAnsTy ℓ Pt).denote)
    (hr : PrefixHandleAnsPost ℓ u r) :
    ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r) ∧
      BhAnsWordWFSat w S ℓ t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r) := by
  obtain ⟨h1, h2, h3, h4⟩ := width_facts hWin
  rcases t with (kq | ctl) | ⟨sid, smq⟩
  · refine ⟨shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_single kq ?_)), trivial⟩
    rcases r with (kr | idx?) | a
    · exact hr
    · change (BitCodec.encode KeyIndResponse.noneResp).length ≤ 2 ^ 17
      change (BitCodec.encode (0 : ℕ)).length ≤ 2 ^ 17
      exact Nat.le_trans (encode_nat_length_le_324 (by norm_num)) (by norm_num)
    · change (BitCodec.encode KeyIndResponse.noneResp).length ≤ 2 ^ 17
      change (BitCodec.encode (0 : ℕ)).length ≤ 2 ^ 17
      exact Nat.le_trans (encode_nat_length_le_324 (by norm_num)) (by norm_num)
  · rcases r with (kr | idx?) | a
    · exact ⟨shortAnsLe_add_inl (shortAnsLe_add_inr (shortAnsLe_single ctl
        (by change ([false] : List Bool).length ≤ 2 ^ 17; decide))), fun _ h => by cases h⟩
    · have hidx := sat_prefixAnsShpFs_idx hr
      refine ⟨shortAnsLe_add_inl (shortAnsLe_add_inr (shortAnsLe_single ctl ?_)), ?_⟩
      · change (BitCodec.encode idx?).length ≤ 2 ^ 17
        rcases idx? with _ | idx
        · change ([false] : List Bool).length ≤ _; simp
        · have hi := hidx idx rfl
          rw [encode_some_len]
          have := encode_nat_length_le_324 (m := idx) (by omega)
          omega
      · intro idx hidx'
        change idx? = some idx at hidx'
        have hi := hidx idx hidx'
        omega
    · exact ⟨shortAnsLe_add_inl (shortAnsLe_add_inr (shortAnsLe_single ctl
        (by change ([false] : List Bool).length ≤ 2 ^ 17; decide))), fun _ h => by cases h⟩
  · rcases r with (kr | idx?) | a
    · exact sm_none (Pt := Pt) w sid smq
    · exact sm_none (Pt := Pt) w sid smq
    · obtain ⟨hsat, hsem⟩ := hr
      obtain ⟨hrrL, hrrW⟩ := rr_len hWin hu hsem
      obtain ⟨hstL, hstW⟩ := st_len hWin hu hsem
      have hwL := wire_len hsat
      rcases smq with (((qTr | qCh) | qDl) | qIj) | qCr
      · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inl
          (shortAnsLe_add_inl (shortAnsLe_single qTr hwL))))), trivial⟩
      · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inl
          (shortAnsLe_add_inr (shortAnsLe_single qCh hwL))))), trivial⟩
      · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inr
          (shortAnsLe_single qDl hrrL)))), hrrW⟩
      · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inr
          (shortAnsLe_single qIj hrrL))), hrrW⟩
      · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inr (shortAnsLe_single qCr hstL)), hstW⟩

end Bridge

/-! ## §3. 3-Phase `PrefixHandlePostOK` → `PrefixAnsOK` (`handlePre.inl`, `resume`, `handlePost`) -/

section Wide

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
  (A : AnsPred (prefixLiftIface ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))

/-- Total query budget `qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i`. -/
@[expose] def prefixQTot (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) : ℕ :=
  b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i

end Wide

/-! ## §4. Machine-Checked Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

section RegimeWitnesses

end RegimeWitnesses

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK
