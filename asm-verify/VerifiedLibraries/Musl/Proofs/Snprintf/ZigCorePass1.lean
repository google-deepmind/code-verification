/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEnv
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEpilogue
import ProofLib.Arm64.Sep.Tactics

/-!
# Shared `printf_core` Parser Building Blocks & Pass-1 (`f = 0`) Proof
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigCorePass1`)

Proves the `Arm64EnvCtx`-polymorphic (`CoreAnyWpBlk`) prologue, exit, literal/`%%` scan, flag loop,
fixed width/precision decimal loops, and `states[]` length-modifier loop for Zig 0.17.1 / musl 1.2.5
`printf_core`, and closes the complete Pass-1 (`f = 0`) `AbiCallOk` theorem
`zig_printf_core_pass1_ok`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.Musl
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4

/-! ## 1. Polymorphic `CoreAnyWpBlk` & Pure Format-String Scanning/Parsing Lemmas -/

public section

/-- `Arm64EnvCtx`-polymorphic `wpBlockTerm` for `zigPrintfCore_l2`: definitionally equal to both
    `CoreWpBlk` (at `printfCoreEnvCtx`) and `CorePass1WpBlk` (at `printfCorePass1EnvCtx`). -/
abbrev CoreAnyWpBlk (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased printfCoreProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased ext { tlsBase := 0#64 } zigPrintfCore_l2 ab post post (fun o _ => onExit o) blk args

/-- Peel all leading `.lit` items into one concatenated byte run. -/
@[expose] def peelLeadingLits : List FmtItem → List (BitVec 8) × List FmtItem
  | .lit bs :: rest =>
    let (bs', r) := peelLeadingLits rest
    (bs ++ bs', r)
  | rest => ([], rest)

/-- Peel all leading `%%` (`.spec s` with `s.conv = .percent`) and empty `.lit []` items. -/
@[expose] def peelLeadingPcts : List FmtItem → Nat × List FmtItem
  | .lit [] :: rest => peelLeadingPcts rest
  | .spec s :: rest =>
    if s.conv = .percent then
      let (k, r) := peelLeadingPcts rest
      (k + 1, r)
    else (0, .spec s :: rest)
  | rest => (0, rest)

/-- Peel one maximal musl `bLitScan` run: leading non-`%`/non-NUL literals followed by consecutive
    `%%` pairs (skipping empty `.lit []` items). -/
@[expose] def peelLitPctRun (items : List FmtItem) : List (BitVec 8) × Nat × List FmtItem :=
  let (litBs, rest1) := peelLeadingLits items
  let (pctCount, rest2) := peelLeadingPcts rest1
  (litBs, pctCount, rest2)

/-- Accumulate decimal ASCII digits into a `Nat`. -/
@[expose] def parseDecAcc (acc : Nat) : List (BitVec 8) → Nat
  | [] => acc
  | b :: rest => parseDecAcc (10 * acc + (b.toNat - 48)) rest

/-- Accumulate musl flag bytes into a 32-bit `fl` bitmask. -/
@[expose] def parseFlagsAcc (fl : BitVec 32) : List (BitVec 8) → BitVec 32
  | [] => fl
  | b :: rest => parseFlagsAcc (fl ||| (1#32 <<< (b.zeroExtend 32 - 0x20#32))) rest

/-- Predicate characterizing ASCII decimal digits `'0'..'9'`. -/
@[expose] def isAsciiDigit (b : BitVec 8) : Prop :=
  0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39

/-- Predicate characterizing bytes in `FmtFlags.toBytes` (`-`, `+`, ` `, `#`, `0`). -/
@[expose] def isSpecFlagByte (b : BitVec 8) : Prop :=
  b = 0x20#8 ∨ b = 0x23#8 ∨ b = 0x2b#8 ∨ b = 0x2d#8 ∨ b = 0x30#8

end

/-! ### Pure Properties of `peelLitPctRun` -/

theorem peelLeadingLits_props :
    ∀ (items : List FmtItem),
      FmtItemsSyntaxValid items →
      let (bs, rest) := peelLeadingLits items
      (0#8 ∉ bs ∧ 0x25#8 ∉ bs) ∧
      fmtItemsFmtBytes items = bs ++ fmtItemsFmtBytes rest ∧
      (∀ args, fmtItemsBytes items args = bs ++ fmtItemsBytes rest args) ∧
      fmtItemsArgCount items = fmtItemsArgCount rest ∧
      FmtItemsSyntaxValid rest ∧
      (∀ mems, FmtItemsMemValid items mems → FmtItemsMemValid rest mems) ∧
      rest.length ≤ items.length ∧
      (bs ≠ [] → rest.length < items.length) ∧
      (∀ bs' tl, rest = .lit bs' :: tl → False)
  | [], _ => by
    simp [peelLeadingLits, fmtItemsFmtBytes, fmtItemsBytes, fmtItemsArgCount, FmtItemsSyntaxValid]
  | .lit bs :: tail, hSyn => by
    have hHead : 0#8 ∉ bs ∧ 0x25#8 ∉ bs := hSyn (.lit bs) (List.mem_cons_self ..)
    have hTail : FmtItemsSyntaxValid tail := fun it h => hSyn it (List.mem_cons_of_mem _ h)
    have ih := peelLeadingLits_props tail hTail
    rcases hp : peelLeadingLits tail with ⟨bs', rest⟩
    rw [hp] at ih
    obtain ⟨⟨h0, h25⟩, hFmt, hOut, hArg, hRestSyn, hMem, hLen, _, hNoLit⟩ := ih
    simp only [peelLeadingLits, hp]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, hRestSyn, ?_, by simp only [List.length_cons]; omega,
      fun _ => by simp only [List.length_cons]; omega, hNoLit⟩
    · simp only [List.mem_append, not_or]; exact ⟨hHead.1, h0⟩
    · simp only [List.mem_append, not_or]; exact ⟨hHead.2, h25⟩
    · simp only [fmtItemsFmtBytes, List.flatMap_cons, FmtItem.toFmtBytes, List.append_assoc]
      rw [← fmtItemsFmtBytes, hFmt]; rfl
    · intro args; simp only [fmtItemsBytes_lit, hOut, List.append_assoc]
    · simp only [fmtItemsArgCount, FmtItem.argCount, Nat.zero_add, hArg]
    · intro mems hm; exact hMem mems hm
  | .spec s :: tail, hSyn => by
    simp only [peelLeadingLits, List.not_mem_nil, not_false_eq_true, and_self, List.nil_append,
      Nat.le_refl, ne_eq, not_true_eq_false, false_implies, implies_true, true_and, hSyn]
    exact ⟨fun _ h => h, fun _ _ h => by cases h⟩

theorem peelLeadingPcts_props :
    ∀ (items : List FmtItem),
      FmtItemsSyntaxValid items →
      let (k, rest) := peelLeadingPcts items
      fmtItemsFmtBytes items = List.replicate (2 * k) 0x25#8 ++ fmtItemsFmtBytes rest ∧
      (∀ args, fmtItemsBytes items args = List.replicate k 0x25#8 ++ fmtItemsBytes rest args) ∧
      fmtItemsArgCount items = fmtItemsArgCount rest ∧
      FmtItemsSyntaxValid rest ∧
      (∀ mems, FmtItemsMemValid items mems → FmtItemsMemValid rest mems) ∧
      rest.length ≤ items.length ∧
      (0 < k → rest.length < items.length) ∧
      (∀ tl, rest = .lit [] :: tl → False) ∧
      (∀ s tl, rest = .spec s :: tl → s.conv ≠ .percent)
  | [], _ => by
    simp [peelLeadingPcts, fmtItemsFmtBytes, fmtItemsBytes, fmtItemsArgCount, FmtItemsSyntaxValid]
  | .lit [] :: tail, hSyn => by
    have hTail : FmtItemsSyntaxValid tail := fun it h => hSyn it (List.mem_cons_of_mem _ h)
    have ih := peelLeadingPcts_props tail hTail
    rcases hp : peelLeadingPcts tail with ⟨k, rest⟩
    rw [hp] at ih
    obtain ⟨hFmt, hOut, hArg, hRestSyn, hMem, hLen, _, hNoEmpty, hNoPct⟩ := ih
    simp only [peelLeadingPcts, hp]
    refine ⟨?_, ?_, ?_, hRestSyn, ?_, by simp only [List.length_cons]; omega,
      fun _ => by simp only [List.length_cons]; omega, hNoEmpty, hNoPct⟩
    · simp only [fmtItemsFmtBytes, List.flatMap_cons, FmtItem.toFmtBytes, List.nil_append]
      exact hFmt
    · intro args; simp only [fmtItemsBytes_lit, List.nil_append, hOut]
    · simp only [fmtItemsArgCount, FmtItem.argCount, Nat.zero_add, hArg]
    · intro mems hm; exact hMem mems hm
  | .lit (b :: bs) :: tail, hSyn => by
    dsimp only [peelLeadingPcts, Nat.mul_zero, List.replicate_zero, List.nil_append]
    exact ⟨rfl, fun _ => rfl, rfl, hSyn, fun _ h => h, Nat.le_refl _, (fun h => by omega),
      (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | .spec s :: tail, hSyn => by
    by_cases hc : s.conv = .percent
    · have hTail : FmtItemsSyntaxValid tail := fun it h => hSyn it (List.mem_cons_of_mem _ h)
      have ih := peelLeadingPcts_props tail hTail
      rcases hp : peelLeadingPcts tail with ⟨k, rest⟩
      rw [hp] at ih
      obtain ⟨hFmt, hOut, hArg, hRestSyn, hMem, hLen, _, hNoEmpty, hNoPct⟩ := ih
      simp only [peelLeadingPcts, hc, ↓reduceIte, hp]
      have hSpecBytes : s.toBytes = [0x25#8, 0x25#8] := by unfold FmtSpec.toBytes; rw [hc]
      have hSpecArg : s.argCount = 0 := by unfold FmtSpec.argCount; rw [hc]
      have hSpecOut : ∀ args, fmtSpecConsume s args = ([0x25#8], args) := by
        intro args; unfold fmtSpecConsume; simp [hc]
      have hRep2 : List.replicate (2 * (k + 1)) 0x25#8 = [0x25#8, 0x25#8] ++ List.replicate (2 * k) 0x25#8 := by
        rw [show 2 * (k + 1) = (2 * k) + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
        rfl
      have hRep1 : List.replicate (k + 1) 0x25#8 = [0x25#8] ++ List.replicate k 0x25#8 := by
        rw [List.replicate_succ]; rfl
      refine ⟨?_, ?_, ?_, hRestSyn, ?_, by simp only [List.length_cons]; omega,
        fun _ => by simp only [List.length_cons]; omega, hNoEmpty, hNoPct⟩
      · simp only [fmtItemsFmtBytes, List.flatMap_cons, FmtItem.toFmtBytes, hSpecBytes]
        rw [← fmtItemsFmtBytes, hFmt, hRep2, List.append_assoc]; rfl
      · intro args
        simp only [fmtItemsBytes, hSpecOut, hOut, hRep1, List.append_assoc]
      · simp only [fmtItemsArgCount, FmtItem.argCount, hSpecArg, Nat.zero_add, hArg]
      · intro mems hm
        have hm' := hm.2
        rw [hSpecArg, List.drop_zero] at hm'
        exact hMem mems hm'
    · dsimp only [peelLeadingPcts]
      rw [ite_eq_right_iff.2 fun h => absurd h hc]
      dsimp only [Nat.mul_zero, List.replicate_zero, List.nil_append]
      exact ⟨rfl, fun _ => rfl, rfl, hSyn, fun _ h => h, Nat.le_refl _, (fun h => by omega),
        (fun _ h => by cases h), (fun s' _ h => by cases h; exact hc)⟩

public theorem peelLitPctRun_props (items : List FmtItem) (hSyn : FmtItemsSyntaxValid items) :
    let (litBs, pctCount, rest) := peelLitPctRun items
    (0#8 ∉ litBs ∧ 0x25#8 ∉ litBs) ∧
    fmtItemsFmtBytesZ items = litBs ++ List.replicate (2 * pctCount) 0x25#8 ++ fmtItemsFmtBytesZ rest ∧
    (∀ args, fmtItemsBytes items args = litBs ++ List.replicate pctCount 0x25#8 ++ fmtItemsBytes rest args) ∧
    fmtItemsArgCount items = fmtItemsArgCount rest ∧
    FmtItemsSyntaxValid rest ∧
    (∀ mems, FmtItemsMemValid items mems → FmtItemsMemValid rest mems) ∧
    (0 < litBs.length + pctCount → rest.length < items.length) ∧
    (litBs.length + pctCount = 0 →
      rest = [] ∨ ∃ s tail, rest = .spec s :: tail ∧ s.conv ≠ .percent) ∧
    (rest = [] ∨
     (∃ b bs tail, rest = .lit (b :: bs) :: tail ∧ b ≠ 0#8 ∧ b ≠ 0x25#8) ∨
     (∃ s tail, rest = .spec s :: tail ∧ s.conv ≠ .percent)) := by
  have h1 := peelLeadingLits_props items hSyn
  rcases hl : peelLeadingLits items with ⟨litBs, rest1⟩
  rw [hl] at h1
  obtain ⟨hNoNulPct, hFmt1, hOut1, hArg1, hSyn1, hMem1, hLen1, hLt1, hNoLit1⟩ := h1
  have h2 := peelLeadingPcts_props rest1 hSyn1
  rcases hp : peelLeadingPcts rest1 with ⟨pctCount, rest2⟩
  rw [hp] at h2
  obtain ⟨hFmt2, hOut2, hArg2, hSyn2, hMem2, hLen2, hLt2, hNoEmpty2, hNoPct2⟩ := h2
  simp only [peelLitPctRun, hl, hp]
  refine ⟨hNoNulPct, ?_, ?_, hArg1.trans hArg2, hSyn2, fun mems hm => hMem2 mems (hMem1 mems hm),
    ?_, ?_, ?_⟩
  · simp only [fmtItemsFmtBytesZ, hFmt1, hFmt2, List.append_assoc]
  · intro args; simp only [hOut1, hOut2, List.append_assoc]
  · intro hPos
    by_cases hL : litBs = []
    · have hP : 0 < pctCount := by rw [hL] at hPos; simp at hPos; exact hPos
      exact Nat.lt_of_lt_of_le (hLt2 hP) hLen1
    · exact Nat.lt_of_le_of_lt hLen2 (hLt1 hL)
  · intro hZero
    have hP0 : pctCount = 0 := by omega
    have hL0 : litBs = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases hR : rest2 with
    | nil => exact Or.inl rfl
    | cons it tl =>
      cases it with
      | lit bs =>
        exfalso
        -- If pctCount = 0 and rest1 has no leading .lit, rest2 cannot start with .lit
        cases hR1 : rest1 with
        | nil =>
          rw [hR1] at hp; simp [peelLeadingPcts] at hp
          rw [hp.2] at hR; cases hR
        | cons it1 tl1 =>
          cases it1 with
          | lit bs1 => exact hNoLit1 bs1 tl1 hR1
          | spec s1 =>
            rw [hR1] at hp; simp only [peelLeadingPcts] at hp
            split at hp
            · cases hp; omega
            · cases hp; cases hR
      | spec s =>
        exact Or.inr ⟨s, tl, rfl, hNoPct2 s tl hR⟩
  · cases hR : rest2 with
    | nil => exact Or.inl rfl
    | cons it tl =>
      cases it with
      | lit bs =>
        cases bs with
        | nil => exact absurd hR (hNoEmpty2 tl)
        | cons b bs' =>
          have hItem : FmtItemSyntaxValid (.lit (b :: bs')) := hSyn2 (.lit (b :: bs')) (by rw [hR]; simp)
          refine Or.inr (Or.inl ⟨b, bs', tl, rfl, ?_, ?_⟩)
          · intro hb; exact hItem.1 (by rw [hb]; simp)
          · intro hb; exact hItem.2 (by rw [hb]; simp)
      | spec s =>
        exact Or.inr (Or.inr ⟨s, tl, rfl, hNoPct2 s tl hR⟩)

/-! ### Pure Properties of Decimal & Flag Parsing -/

theorem parseDecAcc_append (acc : Nat) (xs ys : List (BitVec 8)) :
    parseDecAcc acc (xs ++ ys) = parseDecAcc (parseDecAcc acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b bs ih => exact ih _

theorem fmtDecDigitsFuel_all_digits :
    ∀ (k n : Nat) (b : BitVec 8), b ∈ fmtDecDigitsFuel k n → isAsciiDigit b
  | 0, _, _, hb => by simp [fmtDecDigitsFuel] at hb
  | k + 1, n, b, hb => by
    unfold fmtDecDigitsFuel at hb
    split at hb
    · simp at hb
    · simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact fmtDecDigitsFuel_all_digits k (n / 10) b hb
      · unfold decDigitByte isAsciiDigit
        have hmod : n % 10 < 10 := Nat.mod_lt n (by decide)
        simp only [BitVec.toNat_ofNat]; omega

theorem fmtDecDigits_all_digits (n : Nat) (b : BitVec 8) (hb : b ∈ fmtDecDigits n) :
    isAsciiDigit b := by
  unfold fmtDecDigits at hb
  split at hb
  · simp at hb; subst hb; exact ⟨by decide, by decide⟩
  · exact fmtDecDigitsFuel_all_digits 20 n b hb

private theorem fmtDecDigitsFuel_step (k n : Nat) (h0 : n ≠ 0) :
    fmtDecDigitsFuel (k + 1) n = fmtDecDigitsFuel k (n / 10) ++ [decDigitByte (n % 10)] := by
  conv => lhs; unfold fmtDecDigitsFuel
  simp only [h0, ↓reduceIte]

theorem parseDecAcc_fmtDecDigitsFuel (k : Nat) :
    ∀ n : Nat, n < 10 ^ k → parseDecAcc 0 (fmtDecDigitsFuel k n) = n := by
  induction k with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0; rfl
  | succ k ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; rw [fmtDecDigitsFuel_zero]; rfl
    · rw [fmtDecDigitsFuel_step k n h0, parseDecAcc_append]
      have hdiv : n / 10 < 10 ^ k :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (Nat.pow_succ 10 k ▸ hn)
      rw [ih (n / 10) hdiv]
      dsimp only [parseDecAcc, decDigitByte]
      have hmod : n % 10 < 10 := Nat.mod_lt n (by decide)
      have h1 : (BitVec.ofNat 8 (48 + n % 10)).toNat = 48 + n % 10 := by
        rw [BitVec.toNat_ofNat]; omega
      rw [h1, Nat.add_sub_cancel_left]
      exact Nat.div_add_mod n 10

theorem parseDecAcc_fmtDecDigits {n : Nat} (hn : n < 10 ^ 20) :
    parseDecAcc 0 (fmtDecDigits n) = n := by
  by_cases h0 : n = 0
  · subst h0; rfl
  · unfold fmtDecDigits; simp only [h0, ↓reduceIte]
    exact parseDecAcc_fmtDecDigitsFuel 20 n hn

theorem fmtDecDigits_ne_nil {n : Nat} (hn : n < 10 ^ 20) : fmtDecDigits n ≠ [] := by
  by_cases h0 : n = 0
  · subst h0; decide
  · unfold fmtDecDigits; simp only [h0, ↓reduceIte]
    rw [fmtDecDigitsRaw_pos_step (by omega) hn]
    simp

private theorem fmtDecDigitsFuel_head_ne_zero (k : Nat) :
    ∀ m : Nat, 0 < m → m < 10 ^ k →
      ∀ c tl, fmtDecDigitsFuel k m = c :: tl → c ≠ 0x30#8 := by
  induction k with
  | zero => intro m hm hlt; omega
  | succ k ih =>
    intro m hm hlt c tl hfuel
    have hne : m ≠ 0 := by omega
    rw [fmtDecDigitsFuel_step k m hne] at hfuel
    by_cases h10 : m < 10
    · have hdiv : m / 10 = 0 := Nat.div_eq_of_lt h10
      rw [hdiv, fmtDecDigitsFuel_zero, List.nil_append] at hfuel
      cases hfuel
      unfold decDigitByte
      intro heq
      have hnat := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat] at hnat
      have h48 : (0x30#8 : BitVec 8).toNat = 48 := rfl
      rw [h48] at hnat; omega
    · have hdiv_pos : 0 < m / 10 := by omega
      have hdiv_lt : m / 10 < 10 ^ k :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (Nat.pow_succ 10 k ▸ hlt)
      have hprevNe : fmtDecDigitsFuel k (m / 10) ≠ [] := by
        intro hnil
        have h0 := parseDecAcc_fmtDecDigitsFuel k (m / 10) hdiv_lt
        rw [hnil] at h0; dsimp only [parseDecAcc] at h0; omega
      generalize hprev : fmtDecDigitsFuel k (m / 10) = prev at hfuel hprevNe
      cases prev with
      | nil => exact absurd rfl hprevNe
      | cons c' tl' =>
        rw [List.cons_append] at hfuel
        cases hfuel
        exact ih (m / 10) hdiv_pos hdiv_lt c tl' hprev

theorem fmtDecDigitsRaw_head_ne_zero {n : Nat} (hpos : 0 < n) (hn : n < 10 ^ 20) :
    ∀ b rest, fmtDecDigitsRaw n = b :: rest → b ≠ 0x30#8 :=
  fmtDecDigitsFuel_head_ne_zero 20 n hpos hn

theorem parseFlagsAcc_toBytes (f : FmtFlags) : parseFlagsAcc 0#32 f.toBytes = f.toMask := by
  cases f with
  | mk l a z p s => cases l <;> cases a <;> cases z <;> cases p <;> cases s <;> decide

/-! ## 2. Entry (`bEntry` -> `bLoop`) & Exit (`bRet`, `bExitZero`, `bExitPass1`) -/

/-- Initial `v8` register value (`0x41b0000000000000`) established by `bEntry` (`b0`). -/
@[expose] public def coreInitV8 : BitVec 128 :=
  BitVec.zeroExtend 128 0x41b0000000000000#64

/-- Prologue `bEntry` (`b0`) → `bLoop` (`b1`), establishing `CoreFrameLoop` for any `Arm64EnvCtx`. -/
public theorem core_entry_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fAddr fmtAddr apAddr nlArgAddr nlTypeAddr : BitVec 64} {F : SepProp}
    (hLoop :
      (printfCoreRodataMem ext.symAddr ∗ CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ∗ F) ⊢
        CoreAnyWpBlk onExit ext ab post bLoop
          (coreLoopArgs 0 fAddr fmtAddr 0 (ab 0 + 7856#64) coreInitV8)) :
    (printfCoreRodataMem ext.symAddr ∗ allocaRes zigPrintfCore_l2.allocas ab ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post bEntry
        [Val.int .w64 fAddr, Val.int .w64 fmtAddr, Val.int .w64 apAddr,
         Val.int .w64 nlArgAddr, Val.int .w64 nlTypeAddr] := by
  rw [allocaRes_printfCore_eq]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(ab 0).toNat + 7840 ≤ 2 ^ 64⌝ ∗ ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
    printfCoreRodataMem ext.symAddr ∗ ptsToUninit (ab 0) 7840 ∗ ptsToUninit (ab 1) 8 ∗ F) ?_
  refine pure_sepConj_elim_left fun hAb0 => pure_sepConj_elim_left fun hAb1 => ?_
  refine Entails.trans (sepConj_mono (Entails.refl _)
    (sepConj_mono (coreAlloca0_split (ab 0)) (Entails.refl _))) ?_
  unfold printfCoreRodataMem
  prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128]
  refine Entails.trans ?_ hLoop
  unfold printfCoreRodataMem CoreFrameLoop CoreFrameStatic CoreFrameDead
  dsimp only [ptsToU32, ptsToU64, ptsToU128, nullStrBytes]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ext.symAddr symCst16Off0) .discarded (leBytes128 zigCst16Off0Val) ∗
     ptsTo (ext.symAddr symCst16Off10) .discarded (leBytes128 zigCst16Off10Val) ∗
     ptsTo (ext.symAddr symCst16Off20) .discarded (leBytes128 zigCst16Off20Val) ∗
     ptsTo (ext.symAddr symCst16Off30) .discarded (leBytes128 zigCst16Off30Val) ∗
     ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗
     ptsTo (ext.symAddr symPrintfCoreTab) .discarded zigPrintfCoreTabAtom.bytes ∗
     ptsTo (ext.symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗
     ptsTo (ext.symAddr symLStr) .discarded zigLStrAtom.bytes ∗
     ptsTo (ext.symAddr symNullStr) .discarded ([0x28#8, 0x6e#8, 0x75#8, 0x6c#8, 0x6c#8, 0x29#8] ++ [0#8])) ∗
    (ptsTo (ab 0 + 208#64) .full (leBytes64 (ab 0 + 383#64)) ∗
     ptsTo (ab 0 + 224#64) .full (leBytes64 (ab 0 + 384#64)) ∗
     ptsTo (ab 0 + 256#64) .full (leBytes64 apAddr) ∗
     ptsTo (ab 0 + 268#64) .full (leBytes32 0#32) ∗
     ptsToUninit (ab 0) 104 ∗ ptsToUninit (ab 0 + 108#64) 28 ∗
     ptsTo (ab 0 + 136#64) .full (leBytes64 (ab 0 + 464#64 - 0x10000#64)) ∗
     ptsTo (ab 0 + 144#64) .full (leBytes128 zigCst16Off30Val) ∗
     ptsTo (ab 0 + 160#64) .full (leBytes128 zigCst16Off20Val) ∗
     ptsTo (ab 0 + 176#64) .full (leBytes128 zigCst16Off10Val) ∗
     ptsToUninit (ab 0 + 192#64) 4 ∗ ptsTo (ab 0 + 196#64) .full (leBytes32 1000000000#32) ∗
     ptsTo (ab 0 + 200#64) .full (leBytes64 (ab 0 + 426#64)) ∗
     ptsTo (ab 0 + 216#64) .full (leBytes64 (ab 0 + 427#64)) ∗
     ptsTo (ab 0 + 232#64) .full (leBytes64 nlTypeAddr) ∗
     ptsTo (ab 0 + 240#64) .full (leBytes64 (ab 0 + 436#64)) ∗
     ptsTo (ab 0 + 248#64) .full (leBytes64 nlArgAddr) ∗
     ptsToUninit (ab 0 + 264#64) 4 ∗ ptsTo (ab 0 + 272#64) .full (leBytes128 zigCst16Off0Val) ∗
     ptsToUninit (ab 0 + 288#64) 72 ∗ ptsToUninit (ab 0 + 392#64) 7448 ∗
     ptsToUninit (ab 1) 8) ∗
    (ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
     ptsToUninit (ab 0 + 384#64) 8 ∗ F)) ?_
  refine sepConj_mono (Entails.refl _) ?_
  refine Entails.trans (sepConj_mono (pure_sepConj_intro_left (And.intro hAb0 hAb1) (Entails.refl _)) (Entails.refl _)) ?_
  sep_perm

/-- Shared return block `bRet` (`b380`): satisfies `post [(retVal.truncate 32).zeroExtend 64]`. -/
public theorem core_ret_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {retVal : BitVec 64} {F : SepProp}
    (hPost : F ⊢ post [Val.int .w64 ((retVal.truncate 32).zeroExtend 64)]) :
    F ⊢ CoreAnyWpBlk onExit ext ab post bRet [Val.int .w64 retVal] := by
  prog_steps_block
  exact hPost

/-- Shared `bExitZero` (`b387`) → `bRet` (`b380`) returning `0#64`. -/
public theorem core_exit_zero_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    (hPost : F ⊢ post [Val.int .w64 0#64]) :
    F ⊢ CoreAnyWpBlk onExit ext ab post bExitZero [] := by
  prog_steps_block
  exact core_ret_any_ok (retVal := 0#64) hPost

/-- Exit from `bLoop` (`b1`) on NUL (`*sPtr = 0#8`): Pass 2 (`fAddr ≠ 0`) returns `cnt + l`,
    Pass 1 (`fAddr = 0`, `l10n = 0`) returns `0`. -/
public theorem core_exit_at_nul_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fAddr fmtAddr apAddr nlArgAddr nlTypeAddr fp : BitVec 64} {fmtDq : Dfrac}
    {v8 : BitVec 128} {cnt l off : Nat} {allFmtZ : List (BitVec 8)} {F : SepProp}
    (hNoOvf : cnt + l < 2 ^ 31)
    (hOff : off < allFmtZ.length)
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hNul : allFmtZ[off]'hOff = 0#8)
    (hPost : (CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
      post [Val.int .w64 (if fAddr = 0#64 then 0#64 else BitVec.ofNat 64 (cnt + l))]) :
    (CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post bLoop
        (coreLoopArgs cnt fAddr (fmtAddr + BitVec.ofNat 64 off) l fp v8) := by
  have hCntRem := cntRem_ofNat_eq (cnt := cnt) (by omega)
  have hSplit : ptsTo fmtAddr fmtDq allFmtZ =
      (ptsTo fmtAddr fmtDq (allFmtZ.take off) ∗
       ptsTo (fmtAddr + BitVec.ofNat 64 off) fmtDq [0#8] ∗
       ptsTo (fmtAddr + BitVec.ofNat 64 (off + 1)) fmtDq (allFmtZ.drop (off + 1))) := by
    have h := AtomSep.ptsTo_split_byte (base := fmtAddr)
      (dq := fmtDq) (bs := allFmtZ) hOff hFmtLen
    simpa only [hNul] using h
  have hRejoin :
      (ptsTo fmtAddr fmtDq (allFmtZ.take off) ∗
       ptsTo (fmtAddr + BitVec.ofNat 64 off) fmtDq [0#8] ∗
       ptsTo (fmtAddr + BitVec.ofNat 64 (off + 1)) fmtDq (allFmtZ.drop (off + 1))) ⊢
      ptsTo fmtAddr fmtDq allFmtZ := Entails.of_eq hSplit.symm
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.of_eq hSplit) (Entails.refl _))) ?_
  dsimp only [coreLoopArgs]
  prog_steps_block
  prog_branch
  -- b2: loads 0#8 -> b381 (bExitCheck)
  prog_steps_block
  prog_branch
  -- b381: fAddr != 0 -> bRet; fAddr == 0 -> b382 -> b387 -> bRet
  prog_steps_block
  by_cases hf : fAddr = 0#64
  · subst hf
    prog_branch_false
    unfold CoreFrameLoop CoreFrameStatic
    prog_steps_block
    refine Entails.trans ?_ (core_exit_zero_any_ok (by simpa only [↓reduceIte] using hPost))
    unfold CoreFrameLoop CoreFrameStatic
    refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepConj_mono hRejoin (Entails.refl _)))
    sep_perm
  · prog_branch_true
    have hRetEq :
        ((((BitVec.ofNat 64 l).truncate 32 + (BitVec.ofNat 64 cnt).truncate 32).zeroExtend 64).truncate 32).zeroExtend 64 =
          BitVec.ofNat 64 (cnt + l) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine Entails.trans ?_ (core_ret_any_ok
      (F := CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗ F) ?_)
    · refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepConj_mono hRejoin (Entails.refl _)))
      sep_perm
    · rw [hRetEq]; simpa only [hf, ↓reduceIte] using hPost

/-! ## 3. Format-Byte Focusing Helpers & Literal/`%%` Scanner (`b1..b11`) -/

public theorem bv64_add_off_add (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Expose byte `off` of `ptsTo fmtAddr fmtDq allFmtZ` with a magic wand to restore the full slice. -/
public theorem with_fmt_byte {fmtAddr : BitVec 64} {fmtDq : Dfrac}
    {allFmtZ : List (BitVec 8)} {off : Nat} {b : BitVec 8} {P Q : SepProp}
    (hOff : off < allFmtZ.length) (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hByte : allFmtZ[off]'hOff = b)
    (hStep : (ptsTo (fmtAddr + BitVec.ofNat 64 off) fmtDq [b] ∗
      (ptsTo (fmtAddr + BitVec.ofNat 64 off) fmtDq [b] -∗ ptsTo fmtAddr fmtDq allFmtZ) ∗ P) ⊢ Q) :
    (ptsTo fmtAddr fmtDq allFmtZ ∗ P) ⊢ Q := by
  have hSplit : ptsTo fmtAddr fmtDq allFmtZ ⊢
      ptsTo (fmtAddr + BitVec.ofNat 64 off) fmtDq [b] ∗
      (ptsTo (fmtAddr + BitVec.ofNat 64 off) fmtDq [b] -∗ ptsTo fmtAddr fmtDq allFmtZ) := by
    have h := AtomSep.ptsTo_split_byte (base := fmtAddr) (dq := fmtDq) (bs := allFmtZ) hOff hFmtLen
    rw [hByte] at h
    refine Entails.trans (Entails.of_eq h) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (fmtAddr + BitVec.ofNat 64 off) fmtDq [b] ∗
      (ptsTo fmtAddr fmtDq (allFmtZ.take off) ∗
       ptsTo (fmtAddr + BitVec.ofNat 64 (off + 1)) fmtDq (allFmtZ.drop (off + 1)))) ?_
    refine sepConj_mono (Entails.refl _) (sepImp_intro ?_)
    exact Entails.trans (by sep_perm : _ ⊢
      ptsTo fmtAddr fmtDq (allFmtZ.take off) ∗
      ptsTo (fmtAddr + BitVec.ofNat 64 off) fmtDq [b] ∗
      ptsTo (fmtAddr + BitVec.ofNat 64 (off + 1)) fmtDq (allFmtZ.drop (off + 1))) (Entails.of_eq h.symm)
  exact Entails.trans (sepConj_mono hSplit (Entails.refl _)) (Entails.trans (by sep_perm) hStep)

/-- Close the byte wand exposed by `with_fmt_byte`. -/
public theorem close_fmt_byte {A B P Q : SepProp}
    (h : (B ∗ P) ⊢ Q) : (A ∗ (A -∗ B) ∗ P) ⊢ Q :=
  Entails.trans (by sep_perm : A ∗ (A -∗ B) ∗ P ⊢ ((A -∗ B) ∗ A) ∗ P)
    (Entails.trans (sepConj_mono (sepImp_mp A B) (Entails.refl _)) h)

/-- `b1 → b2 → b3 → b4` when `*sPtr = b ≠ 0#8`. -/
theorem core_loop_to_b4_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fAddr fmtAddr fp : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt l off : Nat} {allFmtZ : List (BitVec 8)} {b : BitVec 8} {F : SepProp}
    (hNoOvf : cnt + l < 2 ^ 31)
    (hOff : off < allFmtZ.length)
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hByte : allFmtZ[off]'hOff = b)
    (hNe0 : b ≠ 0#8)
    (hB4 : (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 4
        [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 (cnt + l)),
         Val.int .w64 fAddr, Val.int .w64 (fmtAddr + BitVec.ofNat 64 off),
         Val.int .w64 fp, Val.v128 v8, Val.int .w64 (b.zeroExtend 64),
         Val.int .w64 (fmtAddr + BitVec.ofNat 64 off)]) :
    (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post bLoop
        (coreLoopArgs cnt fAddr (fmtAddr + BitVec.ofNat 64 off) l fp v8) := by
  have hCntRem := cntRem_ofNat_eq (cnt := cnt) (by omega)
  refine with_fmt_byte hOff hFmtLen hByte ?_
  dsimp only [coreLoopArgs]
  prog_steps_block
  prog_branch
  prog_steps_block
  have hBne : (b.zeroExtend 32) ≠ 0#32 := by
    intro h; apply hNe0; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    have := b.isLt; simp [BitVec.toNat_ofNat]; omega
  prog_branch
  prog_steps_block
  prog_branch
  have hCntAdd : (((BitVec.ofNat 64 l).truncate 32 + (BitVec.ofNat 64 cnt).truncate 32).zeroExtend 64) =
      BitVec.ofNat 64 (cnt + l) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hCntAdd]
  exact close_fmt_byte hB4

/-- Exact 8-value argument list for `b10` (`off=0x0128`: `l = z - a`, overflow check). -/
public abbrev coreB10Args (cnt : Nat) (fAddr sPtr fp : BitVec 64) (v8 : BitVec 128)
    (zPtr aPtr : BitVec 64) : List Val :=
  [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
   Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8, Val.int .w64 zPtr, Val.int .w64 aPtr]

/-- Exact 9-value argument list for `b11` (`off=0x0138`: `cbz fAddr`). -/
public abbrev coreB11Args (cnt : Nat) (fAddr sPtr fp : BitVec 64) (v8 : BitVec 128)
    (cntRem : BitVec 64) (l : Nat) (aPtr : BitVec 64) : List Val :=
  [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
   Val.int .w64 sPtr, Val.int .w64 (BitVec.ofNat 64 l), Val.int .w64 fp, Val.v128 v8,
   Val.int .w64 cntRem, Val.int .w64 aPtr]

public theorem bv8_zext32_ne {a b : BitVec 8} (h : a ≠ b) :
    a.zeroExtend 32 ≠ b.zeroExtend 32 := by
  intro heq; apply h; apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_setWidth] at this
  have ha := a.isLt; have hb := b.isLt; omega

public theorem bv32_trunc_zext64_bv8 (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b) = b.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]; omega

/-- Literal character scan loop `b4 → b5 → {b4, b6→b10, b7→b8}` over `remLit` followed by `stopB ∈ {0, '%'}`. -/
theorem core_lit_loop_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fAddr fmtAddr fp aPtr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt : Nat} {allFmtZ : List (BitVec 8)} {stopB : BitVec 8} {F : SepProp}
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hStop : stopB = 0#8 ∨ stopB = 0x25#8) :
    ∀ (remLit : List (BitVec 8)) (off : Nat) (curB : BitVec 8),
      (0#8 ∉ remLit ∧ 0x25#8 ∉ remLit) →
      (hRange : off + remLit.length < allFmtZ.length) →
      (∀ i (hi : i < remLit.length), allFmtZ[off + i]'(by omega) = remLit[i]'hi) →
      allFmtZ[off + remLit.length]'hRange = stopB →
      (match remLit with | [] => curB = 0x25#8 ∧ stopB = 0x25#8 | b :: _ => curB = b) →
      (stopB = 0#8 →
        (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
          CoreAnyWpBlk onExit ext ab post 10
            (coreB10Args cnt fAddr (fmtAddr + BitVec.ofNat 64 (off + remLit.length)) fp v8
              (fmtAddr + BitVec.ofNat 64 (off + remLit.length)) aPtr)) →
      (stopB = 0x25#8 →
        (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
          CoreAnyWpBlk onExit ext ab post 8
            [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
             Val.int .w64 (fmtAddr + BitVec.ofNat 64 (off + remLit.length)), Val.int .w64 fp,
             Val.v128 v8, Val.int .w64 (fmtAddr + BitVec.ofNat 64 (off + remLit.length)),
             Val.int .w64 aPtr]) →
      (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
        CoreAnyWpBlk onExit ext ab post 4
          [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
           Val.int .w64 (fmtAddr + BitVec.ofNat 64 off), Val.int .w64 fp, Val.v128 v8,
           Val.int .w64 (curB.zeroExtend 64), Val.int .w64 aPtr] := by
  intro remLit
  induction remLit with
  | nil =>
    intro off curB _ hRange _ _ hCur _ hPct
    rcases hCur with ⟨rfl, rfl⟩
    prog_steps_block
    prog_branch
    prog_steps_block
    simpa only [List.length_nil, Nat.add_zero] using hPct rfl
  | cons b tl ih =>
    intro off curB ⟨h0, h25⟩ hRange hBytes hStopByte hCur hEndNul hEndPct
    dsimp only at hCur; rw [hCur]
    have hbNe25 : b ≠ 0x25#8 := fun h => h25 (by rw [h]; simp)
    have hbNe25_32 : b.zeroExtend 32 ≠ 0x25#32 := bv8_zext32_ne hbNe25
    prog_steps_block
    prog_branch
    -- b5: load next byte at off + 1
    cases tl with
    | nil =>
      have hNextOff : off + 1 < allFmtZ.length := by simpa using hRange
      have hNextByte : allFmtZ[off + 1]'hNextOff = stopB := by simpa using hStopByte
      refine with_fmt_byte hNextOff hFmtLen hNextByte ?_
      rw [← bv64_add_off_add fmtAddr off 1]
      prog_steps_block
      rcases hStop with rfl | rfl
      · prog_branch
        prog_steps_block
        rw [bv64_add_off_add fmtAddr off 1]
        exact close_fmt_byte (by simpa using hEndNul rfl)
      · prog_branch
        rw [bv64_add_off_add fmtAddr off 1]
        exact close_fmt_byte (by
          have h := ih (off + 1) 0x25#8 ⟨by simp, by simp⟩ (by simpa using hRange)
            (fun i hi => by simp at hi) (by simpa using hStopByte) ⟨rfl, rfl⟩
            (fun hc => by cases hc) (by simpa [Nat.add_assoc] using hEndPct)
          exact h)
    | cons b2 tl2 =>
      have hNextOff : off + 1 < allFmtZ.length := by simp at hRange; omega
      have hNextByte : allFmtZ[off + 1]'hNextOff = b2 := hBytes 1 (by simp)
      have hb2Ne0 : b2 ≠ 0#8 := fun h => h0 (by rw [h]; simp)
      have hb2Ne0_32 : b2.zeroExtend 32 ≠ 0#32 := by
        intro h; apply hb2Ne0; apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
        have := b2.isLt; simp [BitVec.toNat_ofNat]; omega
      refine with_fmt_byte hNextOff hFmtLen hNextByte ?_
      rw [← bv64_add_off_add fmtAddr off 1]
      prog_steps_block
      prog_branch
      rw [bv64_add_off_add fmtAddr off 1]
      refine close_fmt_byte ?_
      have hSub := ih (off + 1) b2
        ⟨fun h => h0 (List.mem_cons_of_mem _ h), fun h => h25 (List.mem_cons_of_mem _ h)⟩
        (by simp only [List.length_cons] at hRange ⊢; omega)
        (fun i hi => by
          have := hBytes (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
        (by simp only [List.length_cons] at hStopByte ⊢; simpa [Nat.add_assoc, Nat.add_comm 1] using hStopByte)
        rfl
        (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hEndNul)
        (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hEndPct)
      exact hSub

/-- Consecutive `%%` pair scan loop `b8 → b9 → {b8, b10}` over `pctCount` pairs starting at `off`. -/
theorem core_pct_loop_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fAddr fmtAddr fp aPtr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt : Nat} {allFmtZ : List (BitVec 8)} {F : SepProp}
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64) :
    ∀ (pctCount off zOff : Nat),
      (hEndRange : off + 2 * pctCount < allFmtZ.length) →
      (∀ i (hi : i < 2 * pctCount), allFmtZ[off + i]'(by omega) = 0x25#8) →
      (allFmtZ[off + 2 * pctCount]'hEndRange ≠ 0x25#8 ∨
       ∃ hNext : off + 2 * pctCount + 1 < allFmtZ.length,
         allFmtZ[off + 2 * pctCount + 1]'hNext ≠ 0x25#8) →
      (pctCount = 0 →
        ∃ hNext : off + 1 < allFmtZ.length, allFmtZ[off + 1]'hNext ≠ 0x25#8) →
      ((ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
        CoreAnyWpBlk onExit ext ab post 10
          (coreB10Args cnt fAddr (fmtAddr + BitVec.ofNat 64 (off + 2 * pctCount)) fp v8
            (fmtAddr + BitVec.ofNat 64 (zOff + pctCount)) aPtr)) →
      (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
        CoreAnyWpBlk onExit ext ab post 8
          [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
           Val.int .w64 (fmtAddr + BitVec.ofNat 64 off), Val.int .w64 fp, Val.v128 v8,
           Val.int .w64 (fmtAddr + BitVec.ofNat 64 zOff), Val.int .w64 aPtr] := by
  intro pctCount
  induction pctCount with
  | zero =>
    intro off zOff _ _ _ hZero hB10
    obtain ⟨hNext, hNe25⟩ := hZero rfl
    have hNe25_32 : (allFmtZ[off + 1]'hNext).zeroExtend 32 ≠ 0x25#32 := by
      intro h; apply hNe25; apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      have := (allFmtZ[off + 1]'hNext).isLt; simp [BitVec.toNat_ofNat]; omega
    refine with_fmt_byte hNext hFmtLen rfl ?_
    rw [← bv64_add_off_add fmtAddr off 1]
    prog_steps_block
    prog_branch
    exact close_fmt_byte (by simpa only [Nat.mul_zero, Nat.add_zero] using hB10)
  | succ k ih =>
    intro off zOff hEndRange hPcts hTail _ hB10
    have h1 : off + 1 < allFmtZ.length := by omega
    have hB1 : allFmtZ[off + 1]'h1 = 0x25#8 := hPcts 1 (by omega)
    refine with_fmt_byte h1 hFmtLen hB1 ?_
    rw [← bv64_add_off_add fmtAddr off 1]
    prog_steps_block
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    refine close_fmt_byte ?_
    have h2 : off + 2 < allFmtZ.length := by omega
    refine with_fmt_byte h2 hFmtLen rfl ?_
    rw [← bv64_add_off_add fmtAddr off 2]
    prog_steps_block
    rw [bv64_add_off_add fmtAddr off 2, bv64_add_off_add fmtAddr zOff 1]
    cases k with
    | zero =>
      rcases hTail with hNe25 | ⟨hNext, hNextNe25⟩
      · have hNe25' : allFmtZ[off + 2]'h2 ≠ 0x25#8 := by simpa using hNe25
        have hNe25_32 : (allFmtZ[off + 2]'h2).zeroExtend 32 ≠ 0x25#32 := bv8_zext32_ne hNe25'
        rw [ite_eq_right_iff.2 (by simp [hNe25_32])]
        exact close_fmt_byte (by simpa using hB10)
      · by_cases hEq25 : allFmtZ[off + 2]'h2 = 0x25#8
        · rw [hEq25, ite_eq_left_iff.2 (fun h => absurd (by decide) h)]
          refine close_fmt_byte ?_
          exact ih (off + 2) (zOff + 1) (by omega) (fun i hi => by omega)
            (Or.inr ⟨by simpa [Nat.add_assoc] using hNext, by simpa [Nat.add_assoc] using hNextNe25⟩)
            (fun _ => ⟨by simpa [Nat.add_assoc] using hNext, by simpa [Nat.add_assoc] using hNextNe25⟩)
            (by simpa [Nat.add_assoc] using hB10)
        · have hNe25_32 : (allFmtZ[off + 2]'h2).zeroExtend 32 ≠ 0x25#32 := bv8_zext32_ne hEq25
          rw [ite_eq_right_iff.2 (by simp [hNe25_32])]
          exact close_fmt_byte (by simpa using hB10)
    | succ k' =>
      have hEq25 : allFmtZ[off + 2]'h2 = 0x25#8 := hPcts 2 (by omega)
      rw [hEq25, ite_eq_left_iff.2 (fun h => absurd (by decide) h)]
      refine close_fmt_byte ?_
      have hSub := ih (off + 2) (zOff + 1) (by omega)
        (fun i hi => by
          have := hPcts (i + 2) (by omega)
          simpa [Nat.add_assoc, Nat.add_comm 2 i] using this)
        (by
          have heq : off + 2 + 2 * (k' + 1) = off + 2 * (k' + 1 + 1) := by omega
          simpa only [heq] using hTail)
        (fun h => by omega)
        (by
          have heq1 : off + 2 + 2 * (k' + 1) = off + 2 * (k' + 1 + 1) := by omega
          have heq2 : zOff + 1 + (k' + 1) = zOff + (k' + 1 + 1) := by omega
          simpa only [heq1, heq2] using hB10)
      exact hSub

/-- `b10 → b11`: computes `l = z - a` and `cntRem = cnt ^ 0x7fffffff`, checks `l ≤ cntRem`. -/
theorem core_b10_to_b11_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fAddr fmtAddr sPtr fp : BitVec 64} {v8 : BitVec 128}
    {cnt off l : Nat} {F : SepProp}
    (hNoOvf : cnt + l < 2 ^ 31)
    (hB11 : F ⊢ CoreAnyWpBlk onExit ext ab post 11
      (coreB11Args cnt fAddr sPtr fp v8 (BitVec.ofNat 64 (0x7fffffff - cnt)) l
        (fmtAddr + BitVec.ofNat 64 off))) :
    F ⊢ CoreAnyWpBlk onExit ext ab post 10
      (coreB10Args cnt fAddr sPtr fp v8
        (fmtAddr + BitVec.ofNat 64 (off + l)) (fmtAddr + BitVec.ofNat 64 off)) := by
  have hCntRem := cntRem_ofNat_eq (cnt := cnt) (by omega)
  have hDiff : (fmtAddr + BitVec.ofNat 64 (off + l)) - (fmtAddr + BitVec.ofNat 64 off) =
      BitVec.ofNat 64 l := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; bv_omega
  dsimp only [coreB10Args]
  prog_steps_block
  rw [hDiff]
  have hTrunc : (BitVec.ofNat 64 cnt).truncate 32 = BitVec.ofNat 32 cnt := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  rw [hTrunc, hCntRem]
  prog_branch
  exact hB11

/-- End-to-end literal + `%%` scan (`bLoop → b11`) over a maximal `peelLitPctRun` prefix. -/
public theorem core_scan_lit_pct_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fAddr fmtAddr fp : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt lPrev off : Nat} {allFmtZ litBs : List (BitVec 8)} {pctCount : Nat} {F : SepProp}
    (hNoOvf1 : cnt + lPrev < 2 ^ 31)
    (hNoOvf2 : cnt + lPrev + (litBs.length + pctCount) < 2 ^ 31)
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hLitValid : 0#8 ∉ litBs ∧ 0x25#8 ∉ litBs)
    (hEndRange : off + litBs.length + 2 * pctCount < allFmtZ.length)
    (hLitBytes : ∀ i (hi : i < litBs.length), allFmtZ[off + i]'(by omega) = litBs[i]'hi)
    (hPctBytes : ∀ i (hi : i < 2 * pctCount), allFmtZ[off + litBs.length + i]'(by omega) = 0x25#8)
    (hAfter :
      (litBs ≠ [] ∧ pctCount = 0 ∧ allFmtZ[off + litBs.length]'(by omega) = 0#8) ∨
      (pctCount > 0 ∧
        (allFmtZ[off + litBs.length + 2 * pctCount]'hEndRange ≠ 0x25#8 ∨
         ∃ hNext : off + litBs.length + 2 * pctCount + 1 < allFmtZ.length,
           allFmtZ[off + litBs.length + 2 * pctCount + 1]'hNext ≠ 0x25#8)) ∨
      (pctCount = 0 ∧
        allFmtZ[off + litBs.length]'(by omega) = 0x25#8 ∧
        ∃ hNext : off + litBs.length + 1 < allFmtZ.length,
          allFmtZ[off + litBs.length + 1]'hNext ≠ 0x25#8))
    (hB11 : (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 11
        (coreB11Args (cnt + lPrev) fAddr (fmtAddr + BitVec.ofNat 64 (off + litBs.length + 2 * pctCount))
          fp v8 (BitVec.ofNat 64 (0x7fffffff - (cnt + lPrev))) (litBs.length + pctCount)
          (fmtAddr + BitVec.ofNat 64 off))) :
    (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post bLoop
        (coreLoopArgs cnt fAddr (fmtAddr + BitVec.ofNat 64 off) lPrev fp v8) := by
  have hB10 : (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 10
        (coreB10Args (cnt + lPrev) fAddr
          (fmtAddr + BitVec.ofNat 64 (off + litBs.length + 2 * pctCount)) fp v8
          (fmtAddr + BitVec.ofNat 64 (off + (litBs.length + pctCount)))
          (fmtAddr + BitVec.ofNat 64 off)) :=
    core_b10_to_b11_any_ok hNoOvf2 hB11
  rcases hAfter with ⟨hLitNe, rfl, hNul⟩ | ⟨hPctPos, hTail⟩ | ⟨rfl, hPctStart, hNext, hNextNe⟩
  · -- Case 1: non-empty literal run terminated directly by NUL (pctCount = 0)
    cases hL : litBs with
    | nil => exact absurd hL hLitNe
    | cons b0 tl =>
      have hOff0 : off < allFmtZ.length := by rw [hL] at hEndRange; simp at hEndRange; omega
      have hByte0 : allFmtZ[off]'hOff0 = b0 := by simpa [hL] using hLitBytes 0 (by rw [hL]; simp)
      have hb0Ne0 : b0 ≠ 0#8 := fun h => hLitValid.1 (by rw [hL, h]; simp)
      refine core_loop_to_b4_any_ok hNoOvf1 hOff0 hFmtLen hByte0 hb0Ne0 ?_
      refine core_lit_loop_any_ok (stopB := 0#8) hFmtLen (Or.inl rfl) (b0 :: tl) off b0
        (hL ▸ hLitValid) (by rw [hL] at hEndRange; simpa using hEndRange)
        (fun i hi => by simpa [hL] using hLitBytes i (by rw [hL]; exact hi))
        (by simpa [hL] using hNul) rfl
        (fun _ => by simpa [hL] using hB10) (fun hc => by cases hc)
  · -- Case 2: optional literal run followed by pctCount > 0 pairs of "%%"
    have hPct0 : allFmtZ[off + litBs.length]'(by omega) = 0x25#8 := hPctBytes 0 (by omega)
    have hRunPct : (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
        CoreAnyWpBlk onExit ext ab post 8
          [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 (cnt + lPrev)),
           Val.int .w64 fAddr, Val.int .w64 (fmtAddr + BitVec.ofNat 64 (off + litBs.length)),
           Val.int .w64 fp, Val.v128 v8,
           Val.int .w64 (fmtAddr + BitVec.ofNat 64 (off + litBs.length)),
           Val.int .w64 (fmtAddr + BitVec.ofNat 64 off)] :=
      core_pct_loop_any_ok hFmtLen pctCount (off + litBs.length) (off + litBs.length)
        hEndRange hPctBytes hTail (fun h => by omega)
        (by simpa [Nat.add_assoc] using hB10)
    cases hL : litBs with
    | nil =>
      have hOff0 : off < allFmtZ.length := by rw [hL] at hEndRange; simp at hEndRange; omega
      have hByte0 : allFmtZ[off]'hOff0 = 0x25#8 := by simpa [hL] using hPct0
      refine core_loop_to_b4_any_ok hNoOvf1 hOff0 hFmtLen hByte0 (by decide) ?_
      refine core_lit_loop_any_ok (stopB := 0x25#8) hFmtLen (Or.inr rfl) [] off 0x25#8
        ⟨by simp, by simp⟩ hOff0 (fun i hi => by simp at hi) hByte0 ⟨rfl, rfl⟩
        (fun hc => by cases hc) (fun _ => by simpa [hL] using hRunPct)
    | cons b0 tl =>
      have hOff0 : off < allFmtZ.length := by rw [hL] at hEndRange; simp at hEndRange; omega
      have hByte0 : allFmtZ[off]'hOff0 = b0 := by simpa [hL] using hLitBytes 0 (by rw [hL]; simp)
      have hb0Ne0 : b0 ≠ 0#8 := fun h => hLitValid.1 (by rw [hL, h]; simp)
      refine core_loop_to_b4_any_ok hNoOvf1 hOff0 hFmtLen hByte0 hb0Ne0 ?_
      refine core_lit_loop_any_ok (stopB := 0x25#8) hFmtLen (Or.inr rfl) (b0 :: tl) off b0
        (hL ▸ hLitValid) (by rw [hL] at hEndRange; omega)
        (fun i hi => by simpa [hL] using hLitBytes i (by rw [hL]; exact hi))
        (by simpa [hL] using hPct0) rfl
        (fun hc => by cases hc) (fun _ => by simpa [hL] using hRunPct)
  · -- Case 3: optional literal run followed directly by a non-"%%" directive ('%' followed by c1 != '%')
    have hRunPct : (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
        CoreAnyWpBlk onExit ext ab post 8
          [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 (cnt + lPrev)),
           Val.int .w64 fAddr, Val.int .w64 (fmtAddr + BitVec.ofNat 64 (off + litBs.length)),
           Val.int .w64 fp, Val.v128 v8,
           Val.int .w64 (fmtAddr + BitVec.ofNat 64 (off + litBs.length)),
           Val.int .w64 (fmtAddr + BitVec.ofNat 64 off)] :=
      core_pct_loop_any_ok hFmtLen 0 (off + litBs.length) (off + litBs.length)
        hEndRange (fun i hi => by omega) (Or.inr ⟨by simpa using hNext, by simpa using hNextNe⟩)
        (fun _ => ⟨hNext, hNextNe⟩) (by simpa [Nat.add_assoc] using hB10)
    cases hL : litBs with
    | nil =>
      have hOff0 : off < allFmtZ.length := by rw [hL] at hEndRange; simp at hEndRange; omega
      have hByte0 : allFmtZ[off]'hOff0 = 0x25#8 := by simpa [hL] using hPctStart
      refine core_loop_to_b4_any_ok hNoOvf1 hOff0 hFmtLen hByte0 (by decide) ?_
      refine core_lit_loop_any_ok (stopB := 0x25#8) hFmtLen (Or.inr rfl) [] off 0x25#8
        ⟨by simp, by simp⟩ hOff0 (fun i hi => by simp at hi) hByte0 ⟨rfl, rfl⟩
        (fun hc => by cases hc) (fun _ => by simpa [hL] using hRunPct)
    | cons b0 tl =>
      have hOff0 : off < allFmtZ.length := by rw [hL] at hEndRange; simp at hEndRange; omega
      have hByte0 : allFmtZ[off]'hOff0 = b0 := by simpa [hL] using hLitBytes 0 (by rw [hL]; simp)
      have hb0Ne0 : b0 ≠ 0#8 := fun h => hLitValid.1 (by rw [hL, h]; simp)
      refine core_loop_to_b4_any_ok hNoOvf1 hOff0 hFmtLen hByte0 hb0Ne0 ?_
      refine core_lit_loop_any_ok (stopB := 0x25#8) hFmtLen (Or.inr rfl) (b0 :: tl) off b0
        (hL ▸ hLitValid) (by rw [hL] at hEndRange; omega)
        (fun i hi => by simpa [hL] using hLitBytes i (by rw [hL]; exact hi))
        (by simpa [hL] using hPctStart) rfl
        (fun hc => by cases hc) (fun _ => by simpa [hL] using hRunPct)

/-! ## 4. Pure `FmtSpec.toBytes` Character-Class Lemmas -/

public theorem isAsciiDigit_iff_sub_le9 (b : BitVec 8) :
    isAsciiDigit b ↔ ¬ ((9#32).ult (b.zeroExtend 32 - 0x30#32) = true) := by
  have hb := b.isLt
  have hze : (b.zeroExtend 32).toNat = b.toNat := by simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  simp only [isAsciiDigit, BitVec.ult, BitVec.toNat_sub, hze, BitVec.toNat_ofNat, decide_eq_true_eq]
  omega

public theorem isAsciiDigit_iff_sub_lt10 (b : BitVec 8) :
    isAsciiDigit b ↔ (b.zeroExtend 32 - 0x30#32).ult 10#32 = true := by
  have hb := b.isLt
  have hze : (b.zeroExtend 32).toNat = b.toNat := by simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  simp only [isAsciiDigit, BitVec.ult, BitVec.toNat_sub, hze, BitVec.toNat_ofNat, decide_eq_true_eq]
  omega

public theorem fmtFlags_all_flag_bytes (f : FmtFlags) (b : BitVec 8) (hb : b ∈ f.toBytes) :
    isSpecFlagByte b := by
  cases f with
  | mk l a z p s =>
    cases l <;> cases a <;> cases z <;> cases p <;> cases s <;>
      simp [FmtFlags.toBytes] at hb <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl <;> unfold isSpecFlagByte <;> decide

public theorem fmtLength_byte_props (len : FmtLength) (b : BitVec 8) (hb : b ∈ len.toBytes) :
    b ≠ 0x24#8 ∧ b ≠ 0x25#8 ∧ b ≠ 0x2a#8 ∧ b ≠ 0x2e#8 ∧ ¬ isAsciiDigit b ∧ ¬ isSpecFlagByte b ∧
      b ≠ 0x27#8 := by
  cases len <;> simp [FmtLength.toBytes] at hb <;> rcases hb with rfl | rfl <;>
    unfold isAsciiDigit isSpecFlagByte <;> decide

public theorem fmtConv_byte_props (conv : FmtConv) (hnp : conv ≠ .percent) :
    let b := conv.toByte
    b ≠ 0x24#8 ∧ b ≠ 0x25#8 ∧ b ≠ 0x2a#8 ∧ b ≠ 0x2e#8 ∧ ¬ isAsciiDigit b ∧ ¬ isSpecFlagByte b ∧
      b ≠ 0x27#8 := by
  cases conv <;> first | exact absurd rfl hnp | (unfold FmtConv.toByte isAsciiDigit isSpecFlagByte; decide)

public theorem fmtSpec_toBytes_ne_dollar (s : FmtSpec) (hnp : s.conv ≠ .percent) :
    ∀ b ∈ s.toBytes, b ≠ 0x24#8 := by
  have hBody : s.toBytes =
      [0x25#8] ++ s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes ++
        s.length.toBytes ++ [s.conv.toByte] := by
    unfold FmtSpec.toBytes; cases hc : s.conv <;> simp_all
  rw [hBody]; intro b hb
  simp only [List.mem_append, List.mem_singleton] at hb
  rcases hb with ((((rfl | hfl) | hw) | hp) | hl) | rfl
  · decide
  · rcases fmtFlags_all_flag_bytes s.flags b hfl with rfl | rfl | rfl | rfl | rfl <;> decide
  · cases hw' : s.width with
    | none => simp [hw', FmtWidth.toBytes] at hw
    | star => simp [hw', FmtWidth.toBytes] at hw; subst hw; decide
    | fixed w =>
      simp only [hw', FmtWidth.toBytes] at hw
      split at hw
      · simp at hw
      · have hd := fmtDecDigits_all_digits w b hw
        intro heq; subst heq; exact absurd hd.1 (by decide)
  · cases hp' : s.prec with
    | none => simp [hp', FmtPrec.toBytes] at hp
    | star => simp [hp', FmtPrec.toBytes] at hp; rcases hp with rfl | rfl <;> decide
    | fixed p =>
      simp only [hp', FmtPrec.toBytes, List.mem_cons] at hp
      rcases hp with rfl | hd
      · decide
      · have hd' := fmtDecDigits_all_digits p b hd
        intro heq; subst heq; exact absurd hd'.1 (by decide)
  · exact (fmtLength_byte_props s.length b hl).1
  · exact (fmtConv_byte_props s.conv hnp).1

public theorem fmtSpec_head_after_pct_ne_pct (s : FmtSpec) (hnp : s.conv ≠ .percent) :
    ∃ c rest, s.toBytes = 0x25#8 :: c :: rest ∧ c ≠ 0x25#8 := by
  have hBody : s.toBytes =
      0x25#8 :: (s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes ++
        s.length.toBytes ++ [s.conv.toByte]) := by
    unfold FmtSpec.toBytes; cases hc : s.conv <;> simp_all
  generalize hTail : s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes ++
    s.length.toBytes ++ [s.conv.toByte] = tail at hBody
  cases tail with
  | nil =>
    have hLen : 0 < (s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes ++
        s.length.toBytes ++ [s.conv.toByte]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [hTail] at hLen; simp at hLen
  | cons c rest =>
    refine ⟨c, rest, hBody, ?_⟩
    have hcMem : c ∈ s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes ++
        s.length.toBytes ++ [s.conv.toByte] := by rw [hTail]; simp
    simp only [List.mem_append, List.mem_singleton] at hcMem
    rcases hcMem with (((hfl | hw) | hp) | hl) | rfl
    · rcases fmtFlags_all_flag_bytes s.flags c hfl with rfl | rfl | rfl | rfl | rfl <;> decide
    · cases hw' : s.width with
      | none => simp [hw', FmtWidth.toBytes] at hw
      | star => simp [hw', FmtWidth.toBytes] at hw; subst hw; decide
      | fixed w =>
        simp only [hw', FmtWidth.toBytes] at hw
        split at hw
        · simp at hw
        · have hd := fmtDecDigits_all_digits w c hw
          intro heq; subst heq; exact absurd hd.1 (by decide)
    · cases hp' : s.prec with
      | none => simp [hp', FmtPrec.toBytes] at hp
      | star => simp [hp', FmtPrec.toBytes] at hp; rcases hp with rfl | rfl <;> decide
      | fixed p =>
        simp only [hp', FmtPrec.toBytes, List.mem_cons] at hp
        rcases hp with rfl | hd
        · decide
        · have hd' := fmtDecDigits_all_digits p c hd
          intro heq; subst heq; exact absurd hd'.1 (by decide)
    · exact (fmtLength_byte_props s.length c hl).2.1
    · exact (fmtConv_byte_props s.conv hnp).2.1

public theorem fmtSpec_after_flags_not_flag (s : FmtSpec) (hnp : s.conv ≠ .percent) (hSyn : FmtSpecSyntaxValid s) :
    ∀ b tl, s.width.toBytes ++ s.prec.toBytes ++ s.length.toBytes ++ [s.conv.toByte] = b :: tl →
      ¬ isSpecFlagByte b ∧ b ≠ 0x27#8 := by
  intro b tl hEq
  cases hw : s.width with
  | star =>
    simp only [hw, FmtWidth.toBytes, List.cons_append, List.nil_append] at hEq
    cases hEq; unfold isSpecFlagByte; decide
  | fixed w =>
    by_cases hw0 : w = 0
    · simp only [hw, hw0, FmtWidth.toBytes, ↓reduceIte, List.nil_append] at hEq
      cases hp : s.prec with
      | fixed p =>
        simp only [hp, FmtPrec.toBytes, List.cons_append] at hEq; cases hEq
        unfold isSpecFlagByte; decide
      | star =>
        simp only [hp, FmtPrec.toBytes, List.cons_append] at hEq; cases hEq
        unfold isSpecFlagByte; decide
      | none =>
        simp only [hp, FmtPrec.toBytes, List.nil_append] at hEq
        cases hl : s.length with
        | none =>
          simp only [hl, FmtLength.toBytes, List.nil_append] at hEq; cases hEq
          exact ⟨(fmtConv_byte_props s.conv hnp).2.2.2.2.2.1, (fmtConv_byte_props s.conv hnp).2.2.2.2.2.2⟩
        | hh | h | l | ll | L | z | j | t =>
          simp only [hl, FmtLength.toBytes, List.cons_append, List.nil_append] at hEq; cases hEq
          unfold isSpecFlagByte; decide
    · have hwLt : w < 2 ^ 31 := by
        unfold FmtSpecSyntaxValid at hSyn
        cases hc : s.conv <;> simp_all
      have hDig : fmtDecDigits w = fmtDecDigitsRaw w := by unfold fmtDecDigits; simp only [hw0, ↓reduceIte]
      simp only [hw, FmtWidth.toBytes, hw0, ↓reduceIte, hDig] at hEq
      have hNeNil : fmtDecDigitsRaw w ≠ [] := by
        rw [fmtDecDigitsRaw_pos_step (by omega) (by omega)]; simp
      cases hd : fmtDecDigitsRaw w with
      | nil => exact absurd hd hNeNil
      | cons d0 ds =>
        rw [hd, List.cons_append, List.cons_append, List.cons_append] at hEq
        have hbEq : d0 = b := by cases hEq; rfl
        subst hbEq
        have hd0 : isAsciiDigit d0 := fmtDecDigitsFuel_all_digits 20 w d0 (by rw [← fmtDecDigitsRaw, hd]; simp)
        have hLt20 : w < 10 ^ 20 := Nat.lt_trans hwLt (by decide)
        have hNe0 : d0 ≠ 0x30#8 := fmtDecDigitsRaw_head_ne_zero (by omega) hLt20 d0 ds hd
        refine ⟨fun h => ?_, ?_⟩
        · rcases h with rfl | rfl | rfl | rfl | rfl
          · exact absurd hd0.1 (by decide)
          · exact absurd hd0.1 (by decide)
          · exact absurd hd0.1 (by decide)
          · exact absurd hd0.1 (by decide)
          · exact hNe0 rfl
        · intro heq; subst heq; exact absurd hd0.1 (by decide)
  | none =>
    simp only [hw, FmtWidth.toBytes, List.nil_append] at hEq
    cases hp : s.prec with
    | fixed p =>
      simp only [hp, FmtPrec.toBytes, List.cons_append] at hEq; cases hEq
      unfold isSpecFlagByte; decide
    | star =>
      simp only [hp, FmtPrec.toBytes, List.cons_append] at hEq; cases hEq
      unfold isSpecFlagByte; decide
    | none =>
      simp only [hp, FmtPrec.toBytes, List.nil_append] at hEq
      cases hl : s.length with
      | none =>
        simp only [hl, FmtLength.toBytes, List.nil_append] at hEq; cases hEq
        exact ⟨(fmtConv_byte_props s.conv hnp).2.2.2.2.2.1, (fmtConv_byte_props s.conv hnp).2.2.2.2.2.2⟩
      | hh | h | l | ll | L | z | j | t =>
        simp only [hl, FmtLength.toBytes, List.cons_append, List.nil_append] at hEq; cases hEq
        unfold isSpecFlagByte; decide

public theorem fmtSpec_after_width_props (s : FmtSpec) (hnp : s.conv ≠ .percent) :
    ∀ b tl, s.prec.toBytes ++ s.length.toBytes ++ [s.conv.toByte] = b :: tl →
      ¬ isAsciiDigit b ∧ b ≠ 0x2a#8 := by
  intro b tl hEq
  cases hp : s.prec with
  | fixed p =>
    simp only [hp, FmtPrec.toBytes, List.cons_append] at hEq; cases hEq
    unfold isAsciiDigit; decide
  | star =>
    simp only [hp, FmtPrec.toBytes, List.cons_append] at hEq; cases hEq
    unfold isAsciiDigit; decide
  | none =>
    simp only [hp, FmtPrec.toBytes, List.nil_append] at hEq
    cases hl : s.length with
    | none =>
      simp only [hl, FmtLength.toBytes, List.nil_append] at hEq; cases hEq
      exact ⟨(fmtConv_byte_props s.conv hnp).2.2.2.2.1, (fmtConv_byte_props s.conv hnp).2.2.1⟩
    | hh | h | l | ll | L | z | j | t =>
      simp only [hl, FmtLength.toBytes, List.cons_append, List.nil_append] at hEq; cases hEq
      unfold isAsciiDigit; decide

public theorem fmtSpec_after_prec_props (s : FmtSpec) (hnp : s.conv ≠ .percent) :
    ∀ b tl, s.length.toBytes ++ [s.conv.toByte] = b :: tl →
      ¬ isAsciiDigit b ∧ b ≠ 0x2e#8 ∧ b ≠ 0x2a#8 := by
  intro b tl hEq
  cases hl : s.length with
  | none =>
    simp only [hl, FmtLength.toBytes, List.nil_append] at hEq; cases hEq
    have hc := fmtConv_byte_props s.conv hnp
    exact ⟨hc.2.2.2.2.1, hc.2.2.2.1, hc.2.2.1⟩
  | hh | h | l | ll | L | z | j | t =>
    simp only [hl, FmtLength.toBytes, List.cons_append, List.nil_append] at hEq; cases hEq
    unfold isAsciiDigit; decide

public theorem zigConvArgType_valid_bounds (s : FmtSpec) (hnp : s.conv ≠ .percent)
    (hSyn : FmtSpecSyntaxValid s) :
    9 ≤ (zigConvArgType s.length s.conv).toNat ∧ (zigConvArgType s.length s.conv).toNat ≤ 26 := by
  unfold FmtSpecSyntaxValid at hSyn
  cases hc : s.conv with
  | d | i | u | x | X | o =>
    rw [hc] at hSyn
    cases hl : s.length with
    | L => rw [hl] at hSyn; exact absurd (hSyn.1 (Or.inr (Or.inr (Or.inr rfl)))) (by decide)
    | _ => decide
  | p => rw [hc] at hSyn; have hl : s.length = .none := hSyn.1 (Or.inr (Or.inr (Or.inl rfl))); rw [hl]; decide
  | s => rw [hc] at hSyn; have hl : s.length = .none := hSyn.1 (Or.inr (Or.inl rfl)); rw [hl]; decide
  | c => rw [hc] at hSyn; have hl : s.length = .none := hSyn.1 (Or.inl rfl); rw [hl]; decide
  | e | E | f | F | g | G =>
    rw [hc] at hSyn
    rcases hSyn.1 with hl | hl | hl <;> rw [hl] <;> decide
  | percent => exact absurd hc hnp

public theorem zigConvArgType_int_bounds (s : FmtSpec) (hnp : s.conv ≠ .percent)
    (hSyn : FmtSpecSyntaxValid s) (hNF : s.conv.isDecFloat = false) :
    9 ≤ (zigConvArgType s.length s.conv).toNat ∧ (zigConvArgType s.length s.conv).toNat ≤ 24 := by
  unfold FmtSpecSyntaxValid at hSyn
  cases hc : s.conv with
  | d | i | u | x | X | o =>
    rw [hc] at hSyn
    cases hl : s.length with
    | L => rw [hl] at hSyn; exact absurd (hSyn.1 (Or.inr (Or.inr (Or.inr rfl)))) (by decide)
    | _ => decide
  | p => rw [hc] at hSyn; have hl : s.length = .none := hSyn.1 (Or.inr (Or.inr (Or.inl rfl))); rw [hl]; decide
  | s => rw [hc] at hSyn; have hl : s.length = .none := hSyn.1 (Or.inr (Or.inl rfl)); rw [hl]; decide
  | c => rw [hc] at hSyn; have hl : s.length = .none := hSyn.1 (Or.inl rfl); rw [hl]; decide
  | e | E | f | F | g | G => rw [hc] at hNF; cases hNF
  | percent => exact absurd hc hnp

/-! ## 5. Shared Parser Phase Blocks (`b15..b88`) -/

/-- Exact 8-value argument list for `bParseEntry` (`b15`). -/
public abbrev coreB15Args (cnt : Nat) (fAddr sPtr fp : BitVec 64) (v8 : BitVec 128)
    (cntRem aPtr : BitVec 64) : List Val :=
  [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
   Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8, Val.int .w64 cntRem, Val.int .w64 aPtr]

/-- Exact 16-value argument list for `b20` (flags entry). -/
public abbrev coreB20Args (ext : Arm64EnvCtx) (cnt : Nat) (fAddr fp : BitVec 64) (v8 : BitVec 128)
    (cntRem aPtr sPtr : BitVec 64) (curB : BitVec 8) : List Val :=
  [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
   Val.int .w64 fp, Val.v128 v8, Val.int .w64 cntRem, Val.int .w64 0xffffffff#64,
   Val.int .w64 aPtr, Val.int .w64 sPtr, Val.int .w64 (curB.zeroExtend 64),
   Val.int .w64 0x12889#64, Val.int .w64 1#64, Val.int .w64 10#64,
   Val.int .w64 0x0ccccccc#64, Val.int .w64 (ext.symAddr symStates), Val.int .w64 58#64]

/-- Exact 15-value argument list for `b26` (width entry). -/
public abbrev coreB26Args (ext : Arm64EnvCtx) (cnt : Nat) (fAddr fp : BitVec 64) (v8 : BitVec 128)
    (cntRem aPtr : BitVec 64) (fl : BitVec 32) (sPtr : BitVec 64) (curB : BitVec 8) : List Val :=
  [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
   Val.int .w64 fp, Val.v128 v8, Val.int .w64 cntRem, Val.int .w64 0xffffffff#64,
   Val.int .w64 aPtr, Val.int .w64 (fl.zeroExtend 64), Val.int .w64 sPtr,
   Val.int .w64 (curB.zeroExtend 64), Val.int .w64 10#64, Val.int .w64 0x0ccccccc#64,
   Val.int .w64 (ext.symAddr symStates), Val.int .w64 58#64]

/-- Exact 15-value argument list for `b52` (precision entry). -/
public abbrev coreB52Args (ext : Arm64EnvCtx) (cnt : Nat) (fAddr sPtr fp : BitVec 64)
    (v8 : BitVec 128) (cntRem aPtr : BitVec 64) (fl : BitVec 32) (w : Nat) : List Val :=
  [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
   Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8, Val.int .w64 cntRem,
   Val.int .w64 0xffffffff#64, Val.int .w64 aPtr, Val.int .w64 (fl.zeroExtend 64),
   Val.int .w64 10#64, Val.int .w64 0x0ccccccc#64, Val.int .w64 (ext.symAddr symStates),
   Val.int .w64 58#64, Val.int .w64 (BitVec.ofNat 64 w)]

/-- Exact 15-value argument list for `b77` (`states[]` entry). -/
public abbrev coreB77Args (ext : Arm64EnvCtx) (cnt : Nat) (fAddr sPtr fp : BitVec 64)
    (v8 : BitVec 128) (cntRem aPtr : BitVec 64) (fl : BitVec 32) (xp : Bool)
    (w : Nat) (p : BitVec 32) : List Val :=
  [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
   Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8, Val.int .w64 cntRem,
   Val.int .w64 0xffffffff#64, Val.int .w64 aPtr, Val.int .w64 (fl.zeroExtend 64),
   Val.int .w64 (if xp then 1#64 else 0#64), Val.int .w64 (ext.symAddr symStates),
   Val.int .w64 58#64, Val.int .w64 (BitVec.ofNat 64 w), Val.int .w64 (p.zeroExtend 64)]

/-- Exact 16-value argument list for `b78` (`states[]` loop header). -/
public abbrev coreB78Args (ext : Arm64EnvCtx) (st cnt : Nat) (fAddr sPtr fp : BitVec 64)
    (v8 : BitVec 128) (cntRem aPtr : BitVec 64) (fl : BitVec 32) (xp : Bool)
    (w : Nat) (p : BitVec 32) : List Val :=
  [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 st), Val.int .w64 (BitVec.ofNat 64 cnt),
   Val.int .w64 fAddr, Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8, Val.int .w64 cntRem,
   Val.int .w64 0xffffffff#64, Val.int .w64 aPtr, Val.int .w64 (fl.zeroExtend 64),
   Val.int .w64 (if xp then 1#64 else 0#64), Val.int .w64 (ext.symAddr symStates),
   Val.int .w64 58#64, Val.int .w64 (BitVec.ofNat 64 w), Val.int .w64 (p.zeroExtend 64)]

/-- Exact 13-value argument list for `b88` (`cbz fAddr` → `bExitZero` / `bPopArg`). -/
public abbrev coreB88Args (st : BitVec 8) (cnt : Nat) (fAddr sPtr fp : BitVec 64)
    (v8 : BitVec 128) (cntRem aPtr : BitVec 64) (fl : BitVec 32) (ps : Nat) (xp : Bool)
    (w : Nat) (p : BitVec 32) : List Val :=
  [Val.int .w64 (st.zeroExtend 64), Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
   Val.int .w64 sPtr, Val.int .w64 fp, Val.v128 v8, Val.int .w64 cntRem, Val.int .w64 aPtr,
   Val.int .w64 (fl.zeroExtend 64), Val.int .w64 (BitVec.ofNat 64 ps),
   Val.int .w64 (if xp then 1#64 else 0#64), Val.int .w64 (BitVec.ofNat 64 w),
   Val.int .w64 (p.zeroExtend 64)]

/-- `b15 → b20`: skips `%N$` check for any non-positional directive (`c2 ≠ '$'`). -/
public theorem core_b15_to_b20_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fAddr fmtAddr fp cntRem aPtr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt off : Nat} {allFmtZ : List (BitVec 8)} {c1 : BitVec 8} {F : SepProp}
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (h1 : off + 1 < allFmtZ.length)
    (hC1 : allFmtZ[off + 1]'h1 = c1)
    (hNotPos : isAsciiDigit c1 → ∃ h2 : off + 2 < allFmtZ.length, allFmtZ[off + 2]'h2 ≠ 0x24#8)
    (hB20 : (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 20
        (coreB20Args ext cnt fAddr fp v8 cntRem aPtr (fmtAddr + BitVec.ofNat 64 (off + 1)) c1)) :
    (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post bParseEntry
        (coreB15Args cnt fAddr (fmtAddr + BitVec.ofNat 64 off) fp v8 cntRem aPtr) := by
  refine with_fmt_byte h1 hFmtLen hC1 ?_
  rw [← bv64_add_off_add fmtAddr off 1]
  prog_steps_block
  by_cases hd : isAsciiDigit c1
  · have hF : ((9#32).ult (c1.zeroExtend 32 - 0x30#32)) = false := by
      have := (isAsciiDigit_iff_sub_le9 c1).1 hd; cases h : (9#32).ult (c1.zeroExtend 32 - 0x30#32) <;> simp_all
    rw [hF, ite_eq_right_iff.2 (fun h => by cases h)]
    refine close_fmt_byte ?_
    obtain ⟨h2, hNe24⟩ := hNotPos hd
    refine with_fmt_byte h2 hFmtLen rfl ?_
    rw [← bv64_add_off_add fmtAddr off 2]
    prog_steps_block
    have hNe24_32 : (allFmtZ[off + 2]'h2).zeroExtend 32 ≠ 0x24#32 := bv8_zext32_ne hNe24
    rw [ite_eq_left_iff.2 (by simp [hNe24_32])]
    prog_steps_block
    rw [bv64_add_off_add fmtAddr off 1]
    exact close_fmt_byte hB20
  · have hT : ((9#32).ult (c1.zeroExtend 32 - 0x30#32)) = true := by
      have hNot := mt (isAsciiDigit_iff_sub_le9 c1).2 hd
      cases h : (9#32).ult (c1.zeroExtend 32 - 0x30#32) <;> simp_all
    rw [hT, ite_eq_left_iff.2 (fun h => absurd rfl h)]
    prog_steps_block
    rw [bv64_add_off_add fmtAddr off 1]
    exact close_fmt_byte hB20

private theorem zigFlagMask_b23_exit (b : BitVec 8) (h : ¬ isSpecFlagByte b ∧ b ≠ 0x27#8) :
    (if (b.zeroExtend 32 - 32#32).ult 32#32 = true then
      1#32 <<< ((b.zeroExtend 32 - 32#32).toNat % 32) &&& 75913#32 == 0#32
    else true) = true := by
  by_cases hlt : (b.zeroExtend 32 - 32#32).ult 32#32 = true
  · simp only [hlt, ↓reduceIte]
    have hLtBv : (b.zeroExtend 32 - 0x20#32) < 0x20#32 := by
      simpa [BitVec.ult, BitVec.lt_def] using hlt
    have hMod : (b.zeroExtend 32 - 32#32).toNat % 32 = (b.zeroExtend 32 - 32#32).toNat :=
      Nat.mod_eq_of_lt (by simpa [BitVec.lt_def] using hLtBv)
    have hShl : (1#32 <<< ((b.zeroExtend 32 - 32#32).toNat % 32)) =
        (1#32 <<< (b.zeroExtend 32 - 0x20#32)) := by
      rw [hMod]; rfl
    rw [hShl]
    have hZero : ((1#32 <<< (b.zeroExtend 32 - 0x20#32)) &&& zigFlagMask) = 0#32 := by
      cases hnz : ((1#32 <<< (b.zeroExtend 32 - 0x20#32)) &&& zigFlagMask == 0#32)
      · exfalso
        have hne : ((1#32 <<< (b.zeroExtend 32 - 0x20#32)) &&& zigFlagMask) ≠ 0#32 := by
          intro heq; rw [heq] at hnz; cases hnz
        have hFlag := (zigFlagMask_test_iff b).1 ⟨hLtBv, hne⟩
        rcases hFlag with rfl | rfl | rfl | rfl | rfl | rfl
        · exact h.1 (Or.inl rfl)
        · exact h.1 (Or.inr (Or.inl rfl))
        · exact h.2 rfl
        · exact h.1 (Or.inr (Or.inr (Or.inl rfl)))
        · exact h.1 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact h.1 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact eq_of_beq hnz
    exact beq_iff_eq.2 hZero
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' hlt)]

private theorem zigFlagMask_b23_stay (b : BitVec 8) (h : isSpecFlagByte b) :
    (if (b.zeroExtend 32 - 32#32).ult 32#32 = true then
      1#32 <<< ((b.zeroExtend 32 - 32#32).toNat % 32) &&& 75913#32 == 0#32
    else true) = false ∧
    1#32 <<< ((b.zeroExtend 32 - 32#32).toNat % 32) = 1#32 <<< (b.zeroExtend 32 - 0x20#32) := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- Flag loop `b23 → {b23, b24 → b26}` consuming remaining flag bytes `remFlags` followed by non-flag `stopB`. -/
private theorem core_flag_loop_b23_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fAddr fmtAddr fp cntRem aPtr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt : Nat} {allFmtZ : List (BitVec 8)} {stopB : BitVec 8} {F : SepProp}
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hStopNotFlag : ¬ isSpecFlagByte stopB ∧ stopB ≠ 0x27#8) :
    ∀ (remFlags : List (BitVec 8)) (off : Nat) (flAcc curBit : BitVec 32),
      (∀ b ∈ remFlags, isSpecFlagByte b) →
      (hRange : off + remFlags.length < allFmtZ.length) →
      (∀ i (hi : i < remFlags.length), allFmtZ[off + i]'(by omega) = remFlags[i]'hi) →
      allFmtZ[off + remFlags.length]'hRange = stopB →
      ((ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
        CoreAnyWpBlk onExit ext ab post 26
          (coreB26Args ext cnt fAddr fp v8 cntRem aPtr
            (parseFlagsAcc (flAcc ||| curBit) remFlags)
            (fmtAddr + BitVec.ofNat 64 (off + remFlags.length)) stopB)) →
      (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
        CoreAnyWpBlk onExit ext ab post 23
          [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
           Val.int .w64 fp, Val.v128 v8, Val.int .w64 cntRem, Val.int .w64 0xffffffff#64,
           Val.int .w64 aPtr, Val.int .w64 (flAcc.zeroExtend 64), Val.int .w64 0x12889#64,
           Val.int .w64 1#64, Val.int .w64 10#64, Val.int .w64 0x0ccccccc#64,
           Val.int .w64 (ext.symAddr symStates), Val.int .w64 58#64,
           Val.int .w64 (curBit.zeroExtend 64), Val.int .w64 (fmtAddr + BitVec.ofNat 64 off)] := by
  intro remFlags
  induction remFlags with
  | nil =>
    intro off flAcc curBit _ hRange _ hStop hB26
    have hOff : off < allFmtZ.length := by simpa using hRange
    have hByte : allFmtZ[off]'hOff = stopB := by simpa using hStop
    refine with_fmt_byte hOff hFmtLen hByte ?_
    prog_steps_block
    rw [zigFlagMask_b23_exit stopB hStopNotFlag, ite_eq_left_iff.2 (fun h => absurd rfl h)]
    prog_steps_block
    rw [BitVec.or_comm curBit flAcc]
    exact close_fmt_byte (by simpa only [parseFlagsAcc, List.length_nil, Nat.add_zero] using hB26)
  | cons f1 fs ih =>
    intro off flAcc curBit hAll hRange hBytes hStop hB26
    have hOff : off < allFmtZ.length := by simp at hRange; omega
    have hf1 : allFmtZ[off]'hOff = f1 := hBytes 0 (by simp)
    have hf1Flag : isSpecFlagByte f1 := hAll f1 (by simp)
    refine with_fmt_byte hOff hFmtLen hf1 ?_
    prog_steps_block
    obtain ⟨hStay, hBit⟩ := zigFlagMask_b23_stay f1 hf1Flag
    rw [hStay, ite_eq_right_iff.2 (fun h => by cases h), BitVec.or_comm curBit flAcc, hBit,
      bv64_add_off_add fmtAddr off 1]
    refine close_fmt_byte ?_
    exact ih (off + 1) (flAcc ||| curBit) (1#32 <<< (f1.zeroExtend 32 - 0x20#32))
      (fun b hb => hAll b (List.mem_cons_of_mem _ hb))
      (by simp only [List.length_cons] at hRange ⊢; omega)
      (fun i hi => by
        have := hBytes (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
      (by simp only [List.length_cons] at hStop ⊢; simpa [Nat.add_assoc, Nat.add_comm 1] using hStop)
      (by simpa [parseFlagsAcc, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hB26)

/-- Complete flags phase `b20 → b26`: parses any flag list `fbs` followed by non-flag `stopB` into `parseFlagsAcc 0 fbs`. -/
private theorem core_parse_flags_list_b20_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fAddr fmtAddr fp cntRem aPtr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt off : Nat} {allFmtZ fbs : List (BitVec 8)} {firstB stopB : BitVec 8} {F : SepProp}
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hStopNotFlag : ¬ isSpecFlagByte stopB ∧ stopB ≠ 0x27#8)
    (hAll : ∀ b ∈ fbs, isSpecFlagByte b)
    (hRange : off + fbs.length < allFmtZ.length)
    (hBytes : ∀ i (hi : i < fbs.length), allFmtZ[off + i]'(by omega) = fbs[i]'hi)
    (hStop : allFmtZ[off + fbs.length]'hRange = stopB)
    (hFirst : match fbs with | [] => firstB = stopB | b :: _ => firstB = b)
    (hB26 : (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 26
        (coreB26Args ext cnt fAddr fp v8 cntRem aPtr (parseFlagsAcc 0#32 fbs)
          (fmtAddr + BitVec.ofNat 64 (off + fbs.length)) stopB)) :
    (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 20
        (coreB20Args ext cnt fAddr fp v8 cntRem aPtr (fmtAddr + BitVec.ofNat 64 off) firstB) := by
  cases fbs with
  | nil =>
    dsimp only at hFirst; rw [hFirst]
    prog_steps_block
    rw [bv32_trunc_zext64_bv8]
    by_cases hHi : (31#32).ult (stopB.zeroExtend 32 - 32#32) = true
    · rw [hHi, ite_eq_left_iff.2 (fun h => absurd rfl h)]
      prog_steps_block
      simp only [parseFlagsAcc, List.length_nil, Nat.add_zero] at hB26
      exact hB26
    · rw [ite_eq_right_iff.2 (fun h => absurd h hHi)]
      prog_steps_block
      have hLt32 : (stopB.zeroExtend 32 - 0x20#32) < 0x20#32 := by
        have hF : (31#32).ult (stopB.zeroExtend 32 - 32#32) = false := by
          cases h : (31#32).ult (stopB.zeroExtend 32 - 32#32) <;> simp_all
        simp only [BitVec.ult, decide_eq_false_iff_not] at hF
        simp only [BitVec.lt_def]
        have h31 : (31#32 : BitVec 32).toNat = 31 := rfl
        have h32 : (0x20#32 : BitVec 32).toNat = 32 := rfl
        rw [h31] at hF; rw [h32]; omega
      have hExit := zigFlagMask_b23_exit stopB hStopNotFlag
      have hUlt32 : (stopB.zeroExtend 32 - 32#32).ult 32#32 = true := by
        simpa [BitVec.ult, BitVec.lt_def] using hLt32
      simp only [hUlt32, ↓reduceIte] at hExit
      rw [hExit, ite_eq_left_iff.2 (fun h => absurd rfl h)]
      prog_steps_block
      simp only [parseFlagsAcc, List.length_nil, Nat.add_zero] at hB26
      exact hB26
  | cons f0 fs =>
    dsimp only at hFirst; rw [hFirst]
    have hf0 : isSpecFlagByte f0 := hAll f0 (by simp)
    have hB20 : ((31#32).ult (f0.zeroExtend 32 - 32#32)) = false ∧
        (1#32 <<< ((f0.zeroExtend 32 - 32#32).toNat % 32) &&& 75913#32 == 0#32) = false ∧
        1#32 <<< ((f0.zeroExtend 32 - 32#32).toNat % 32) = 1#32 <<< (f0.zeroExtend 32 - 0x20#32) := by
      rcases hf0 with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
    prog_steps_block
    rw [bv32_trunc_zext64_bv8, hB20.1, ite_eq_right_iff.2 (fun h => by cases h)]
    prog_steps_block
    rw [hB20.2.1, ite_eq_right_iff.2 (fun h => by cases h)]
    prog_steps_block
    rw [hB20.2.2, bv64_add_off_add fmtAddr off 1]
    exact core_flag_loop_b23_any_ok (cnt := cnt) (fAddr := fAddr) (fmtAddr := fmtAddr)
      (fp := fp) (cntRem := cntRem) (aPtr := aPtr) (v8 := v8) hFmtLen hStopNotFlag
      fs (off + 1) 0#32 (1#32 <<< (f0.zeroExtend 32 - 0x20#32))
      (fun b hb => hAll b (List.mem_cons_of_mem _ hb))
      (by simp only [List.length_cons] at hRange ⊢; omega)
      (fun i hi => by
        have := hBytes (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
      (by simp only [List.length_cons] at hStop ⊢; simpa [Nat.add_assoc, Nat.add_comm 1] using hStop)
      (by simpa only [parseFlagsAcc, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hB26)

/-- Complete flags phase `b20 → b26`: parses `flags.toBytes` followed by non-flag `stopB` into `flags.toMask`. -/
public theorem core_parse_flags_b20_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fAddr fmtAddr fp cntRem aPtr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt off : Nat} {allFmtZ : List (BitVec 8)} {flags : FmtFlags} {firstB stopB : BitVec 8} {F : SepProp}
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hStopNotFlag : ¬ isSpecFlagByte stopB ∧ stopB ≠ 0x27#8)
    (hRange : off + flags.toBytes.length < allFmtZ.length)
    (hBytes : ∀ i (hi : i < flags.toBytes.length), allFmtZ[off + i]'(by omega) = flags.toBytes[i]'hi)
    (hStop : allFmtZ[off + flags.toBytes.length]'hRange = stopB)
    (hFirst : match flags.toBytes with | [] => firstB = stopB | b :: _ => firstB = b)
    (hB26 : (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 26
        (coreB26Args ext cnt fAddr fp v8 cntRem aPtr flags.toMask
          (fmtAddr + BitVec.ofNat 64 (off + flags.toBytes.length)) stopB)) :
    (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 20
        (coreB20Args ext cnt fAddr fp v8 cntRem aPtr (fmtAddr + BitVec.ofNat 64 off) firstB) :=
  core_parse_flags_list_b20_any_ok hFmtLen hStopNotFlag (fmtFlags_all_flag_bytes flags)
    hRange hBytes hStop hFirst (by rwa [parseFlagsAcc_toBytes])

/-! ### Fixed Width (`b26 → b52`), Fixed Precision (`b52 → b77`), & `states[]` (`b77 → b88`) -/

private theorem parseDecAcc_ge : ∀ (ds : List (BitVec 8)) (acc : Nat), acc ≤ parseDecAcc acc ds
  | [], _ => Nat.le_refl _
  | d :: rest, acc => Nat.le_trans (by omega) (parseDecAcc_ge rest _)

private theorem dec_mul10_step_arith {acc d : Nat} (hd : d < 10) (hLt : 10 * acc + d < 2 ^ 31) :
    ((214748364#32).ult (BitVec.ofNat 32 acc) = false) ∧
    ((BitVec.ofNat 32 acc).ule 214748364#32 = true) ∧
    (BitVec.ofNat 32 acc + (BitVec.ofNat 32 acc <<< 2)) = BitVec.ofNat 32 (5 * acc) ∧
    (BitVec.ofNat 32 (5 * acc) <<< 1) = BitVec.ofNat 32 (10 * acc) ∧
    ((BitVec.ofNat 32 (10 * acc) ^^^ 0x7fffffff#32).ult (BitVec.ofNat 32 d) = false) ∧
    ((BitVec.ofNat 32 d).ule (BitVec.ofNat 32 (10 * acc) ^^^ 0x7fffffff#32) = true) ∧
    (BitVec.ofNat 32 d + BitVec.ofNat 32 (10 * acc)) = BitVec.ofNat 32 (10 * acc + d) := by
  have h1 : (214748364#32).ult (BitVec.ofNat 32 acc) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have h1' : (BitVec.ofNat 32 acc).ule 214748364#32 = true := by
    simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
  have h2 : BitVec.ofNat 32 acc + (BitVec.ofNat 32 acc <<< 2) = BitVec.ofNat 32 (5 * acc) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have h3 : BitVec.ofNat 32 (5 * acc) <<< 1 = BitVec.ofNat 32 (10 * acc) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hRem := cntRem_ofNat_eq (cnt := 10 * acc) (by omega)
  have hRem32 : (BitVec.ofNat 32 (10 * acc) ^^^ 0x7fffffff#32).toNat = 0x7fffffff - 10 * acc := by
    have := congrArg BitVec.toNat hRem
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega
  have h4 : (BitVec.ofNat 32 (10 * acc) ^^^ 0x7fffffff#32).ult (BitVec.ofNat 32 d) = false := by
    simp only [BitVec.ult, hRem32, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have h4' : (BitVec.ofNat 32 d).ule (BitVec.ofNat 32 (10 * acc) ^^^ 0x7fffffff#32) = true := by
    simp only [BitVec.ule, hRem32, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
  have h5 : BitVec.ofNat 32 d + BitVec.ofNat 32 (10 * acc) = BitVec.ofNat 32 (10 * acc + d) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact ⟨h1, h1', h2, h3, h4, h4', h5⟩

private theorem bv32_ofNat_zext64 {n : Nat} (hn : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

/-- Fixed-width digit loop `b33 → {b33, b37 → b38 → b52}`. -/
private theorem core_width_loop_b33_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fAddr fmtAddr fp cntRem aPtr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt : Nat} {fl : BitVec 32} {allFmtZ : List (BitVec 8)} {stopB : BitVec 8} {F : SepProp}
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hStopNotDig : ¬ isAsciiDigit stopB) :
    ∀ (remDigs : List (BitVec 8)) (off acc : Nat) (curD : BitVec 8),
      isAsciiDigit curD →
      (∀ b ∈ remDigs, isAsciiDigit b) →
      parseDecAcc (10 * acc + (curD.toNat - 48)) remDigs < 2 ^ 31 →
      (hRange : off + 1 + remDigs.length < allFmtZ.length) →
      (∀ i (hi : i < remDigs.length), allFmtZ[off + 1 + i]'(by omega) = remDigs[i]'hi) →
      allFmtZ[off + 1 + remDigs.length]'hRange = stopB →
      ((ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
        CoreAnyWpBlk onExit ext ab post 52
          (coreB52Args ext cnt fAddr (fmtAddr + BitVec.ofNat 64 (off + 1 + remDigs.length)) fp v8
            cntRem aPtr fl (parseDecAcc (10 * acc + (curD.toNat - 48)) remDigs))) →
      (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
        CoreAnyWpBlk onExit ext ab post 33
          [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
           Val.int .w64 (fmtAddr + BitVec.ofNat 64 off), Val.int .w64 fp, Val.v128 v8,
           Val.int .w64 cntRem, Val.int .w64 0xffffffff#64, Val.int .w64 aPtr,
           Val.int .w64 (fl.zeroExtend 64),
           Val.int .w64 ((curD.zeroExtend 32 - 0x30#32).zeroExtend 64),
           Val.int .w64 10#64, Val.int .w64 0x0ccccccc#64,
           Val.int .w64 (ext.symAddr symStates), Val.int .w64 58#64,
           Val.int .w64 (BitVec.ofNat 64 acc)] := by
  intro remDigs
  induction remDigs with
  | nil =>
    intro off acc curD hCurD _ hLt hRange _ hStop hB52
    have hDlt : curD.toNat - 48 < 10 := by unfold isAsciiDigit at hCurD; omega
    have hStepLt : 10 * acc + (curD.toNat - 48) < 2 ^ 31 := hLt
    have hAr := dec_mul10_step_arith hDlt hStepLt
    have hCurEq : curD.zeroExtend 32 - 0x30#32 = BitVec.ofNat 32 (curD.toNat - 48) := by
      apply BitVec.eq_of_toNat_eq
      have := curD.isLt; unfold isAsciiDigit at hCurD
      simp only [BitVec.toNat_sub, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hAcc32 : (BitVec.ofNat 64 acc).truncate 32 = BitVec.ofNat 32 acc := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    have hOff1 : off + 1 < allFmtZ.length := by simpa using hRange
    have hStop1 : allFmtZ[off + 1]'hOff1 = stopB := by simpa using hStop
    prog_steps_block
    rw [hAcc32, hAr.2.1, ite_eq_left_iff.2 (fun h => absurd rfl h)]
    refine with_fmt_byte hOff1 hFmtLen hStop1 ?_
    rw [← bv64_add_off_add fmtAddr off 1]
    prog_steps_block
    have hStopNotLt10 : (stopB.zeroExtend 32 - 0x30#32).ult 10#32 = false := by
      have hN := mt (isAsciiDigit_iff_sub_lt10 stopB).2 hStopNotDig
      cases h : (stopB.zeroExtend 32 - 0x30#32).ult 10#32 <;> simp_all
    rw [hStopNotLt10, ite_eq_right_iff.2 (fun h => by cases h)]
    prog_steps_block
    rw [hCurEq, hAcc32, hAr.2.2.1, hAr.2.2.2.1, hAr.2.2.2.2.1, ite_eq_right_iff.2 (fun h => by cases h)]
    prog_steps_block
    rw [hAr.2.2.2.2.2.1, hAr.2.2.2.2.2.2, bv64_add_off_add fmtAddr off 1]
    simp only [↓reduceIte]
    rw [bv32_ofNat_zext64 hStepLt]
    exact close_fmt_byte (by
      have hLen0 : off + 1 + ([] : List (BitVec 8)).length = off + 1 := rfl
      rw [← hLen0]; exact hB52)
  | cons d1 ds ih =>
    intro off acc curD hCurD hAll hLt hRange hBytes hStop hB52
    have hDlt : curD.toNat - 48 < 10 := by unfold isAsciiDigit at hCurD; omega
    have hStepLt : 10 * acc + (curD.toNat - 48) < 2 ^ 31 :=
      Nat.lt_of_le_of_lt (parseDecAcc_ge (d1 :: ds) _) hLt
    have hAr := dec_mul10_step_arith hDlt hStepLt
    have hCurEq : curD.zeroExtend 32 - 0x30#32 = BitVec.ofNat 32 (curD.toNat - 48) := by
      apply BitVec.eq_of_toNat_eq
      have := curD.isLt; unfold isAsciiDigit at hCurD
      simp only [BitVec.toNat_sub, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hAcc32 : (BitVec.ofNat 64 acc).truncate 32 = BitVec.ofNat 32 acc := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    have hOff1 : off + 1 < allFmtZ.length := by simp at hRange; omega
    have hd1Byte : allFmtZ[off + 1]'hOff1 = d1 := hBytes 0 (by simp)
    have hd1Dig : isAsciiDigit d1 := hAll d1 (by simp)
    have hd1Lt10 : (d1.zeroExtend 32 - 0x30#32).ult 10#32 = true := (isAsciiDigit_iff_sub_lt10 d1).1 hd1Dig
    prog_steps_block
    rw [hAcc32, hAr.2.1, ite_eq_left_iff.2 (fun h => absurd rfl h)]
    refine with_fmt_byte hOff1 hFmtLen hd1Byte ?_
    rw [← bv64_add_off_add fmtAddr off 1]
    prog_steps_block
    rw [hd1Lt10, ite_eq_left_iff.2 (fun h => absurd rfl h)]
    rw [hCurEq, hAcc32, hAr.2.2.1, hAr.2.2.2.1, hAr.2.2.2.2.2.1, hAr.2.2.2.2.2.2,
      bv64_add_off_add fmtAddr off 1]
    simp only [↓reduceIte]
    rw [bv32_ofNat_zext64 hStepLt]
    refine close_fmt_byte ?_
    have hLenEq : off + 1 + 1 + ds.length = off + 1 + (d1 :: ds).length := by simp only [List.length_cons]; omega
    exact ih (off + 1) (10 * acc + (curD.toNat - 48)) d1 hd1Dig
      (fun b hb => hAll b (List.mem_cons_of_mem _ hb)) hLt
      (by omega)
      (fun i hi => by
        have hi' : i + 1 < (d1 :: ds).length := by simp only [List.length_cons]; omega
        have := hBytes (i + 1) hi'
        have heq : off + 1 + 1 + i = off + 1 + (i + 1) := by omega
        simpa only [heq, List.getElem_cons_succ] using this)
      (by simpa only [hLenEq] using hStop)
      (by
        have hP : parseDecAcc (10 * (10 * acc + (curD.toNat - 48)) + (d1.toNat - 48)) ds =
            parseDecAcc (10 * acc + (curD.toNat - 48)) (d1 :: ds) := rfl
        rw [hLenEq, hP]; exact hB52)

/-- Complete non-`*` width phase `b26 → b52` (`.none` or `.fixed w` with `w < 2^31`). -/
public theorem core_parse_fixed_width_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fAddr fmtAddr fp cntRem aPtr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt off : Nat} {fl : BitVec 32} {allFmtZ : List (BitVec 8)}
    {width : FmtWidth} {firstB stopB : BitVec 8} {F : SepProp}
    (hNotStar : width ≠ .star)
    (hWLt : match width with | .fixed w => w < 2 ^ 31 | _ => True)
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hStopProps : ¬ isAsciiDigit stopB ∧ stopB ≠ 0x2a#8)
    (hRange : off + width.toBytes.length < allFmtZ.length)
    (hBytes : ∀ i (hi : i < width.toBytes.length), allFmtZ[off + i]'(by omega) = width.toBytes[i]'hi)
    (hStop : allFmtZ[off + width.toBytes.length]'hRange = stopB)
    (hFirst : match width.toBytes with | [] => firstB = stopB | b :: _ => firstB = b)
    (hB52 : (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 52
        (coreB52Args ext cnt fAddr (fmtAddr + BitVec.ofNat 64 (off + width.toBytes.length)) fp v8
          cntRem aPtr fl (match width with | .fixed w => w | _ => 0))) :
    (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 26
        (coreB26Args ext cnt fAddr fp v8 cntRem aPtr fl (fmtAddr + BitVec.ofNat 64 off) firstB) := by
  have hNilStep : ∀ (hFb : firstB = stopB)
      (hB52' : (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
        CoreAnyWpBlk onExit ext ab post 52
          (coreB52Args ext cnt fAddr (fmtAddr + BitVec.ofNat 64 off) fp v8 cntRem aPtr fl 0)),
      (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
        CoreAnyWpBlk onExit ext ab post 26
          (coreB26Args ext cnt fAddr fp v8 cntRem aPtr fl (fmtAddr + BitVec.ofNat 64 off) firstB) := by
    intro hFb hB52'; rw [hFb]
    have hNe2a : stopB.zeroExtend 32 ≠ 0x2a#32 := bv8_zext32_ne hStopProps.2
    have hNotDig : (9#32).ult (stopB.zeroExtend 32 - 0x30#32) = true := by
      have hN := mt (isAsciiDigit_iff_sub_le9 stopB).2 hStopProps.1
      cases h : (9#32).ult (stopB.zeroExtend 32 - 0x30#32) <;> simp_all
    prog_steps_block
    rw [bv32_trunc_zext64_bv8, ite_eq_left_iff.2 (by simp [hNe2a])]
    prog_steps_block
    rw [bv32_trunc_zext64_bv8, hNotDig, ite_eq_left_iff.2 (fun h => absurd rfl h)]
    prog_steps_block
    exact hB52'
  cases width with
  | star => exact absurd rfl hNotStar
  | none =>
    simp only [FmtWidth.toBytes, List.length_nil, Nat.add_zero] at hFirst hB52
    exact hNilStep hFirst hB52
  | fixed w =>
    by_cases hw0 : w = 0
    · subst hw0
      simp only [FmtWidth.toBytes, ↓reduceIte, List.length_nil, Nat.add_zero] at hFirst hB52
      exact hNilStep hFirst hB52
    · have hLt20 : w < 10 ^ 20 := Nat.lt_trans hWLt (by decide)
      have hNeNil : fmtDecDigits w ≠ [] := fmtDecDigits_ne_nil hLt20
      have hParse := parseDecAcc_fmtDecDigits hLt20
      have hAll := fmtDecDigits_all_digits w
      simp only [FmtWidth.toBytes, hw0, ↓reduceIte] at hRange hBytes hStop hFirst hB52
      have hRunDigs : ∀ (digs : List (BitVec 8)), digs ≠ [] → parseDecAcc 0 digs = w →
          (∀ b ∈ digs, isAsciiDigit b) →
          (match digs with | [] => firstB = stopB | b :: _ => firstB = b) →
          ∀ (hR : off + digs.length < allFmtZ.length),
          (∀ i (hi : i < digs.length), allFmtZ[off + i]'(by omega) = digs[i]'hi) →
          allFmtZ[off + digs.length]'hR = stopB →
          ((ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
            CoreAnyWpBlk onExit ext ab post 52
              (coreB52Args ext cnt fAddr (fmtAddr + BitVec.ofNat 64 (off + digs.length)) fp v8
                cntRem aPtr fl w)) →
          (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
            CoreAnyWpBlk onExit ext ab post 26
              (coreB26Args ext cnt fAddr fp v8 cntRem aPtr fl (fmtAddr + BitVec.ofNat 64 off) firstB) := by
        intro digs hNN hP hA hF hR hB hS hCont
        cases digs with
        | nil => exact absurd rfl hNN
        | cons d0 ds =>
          dsimp only at hF; rw [hF]
          have hd0 : isAsciiDigit d0 := hA d0 (by simp)
          have hd0Ne2a : d0.zeroExtend 32 ≠ 0x2a#32 :=
            bv8_zext32_ne (b := 0x2a#8) (fun h => by rw [h] at hd0; exact absurd hd0.1 (by decide))
          have hd0Le9 : (9#32).ult (d0.zeroExtend 32 - 0x30#32) = false := by
            have := (isAsciiDigit_iff_sub_le9 d0).1 hd0
            cases h : (9#32).ult (d0.zeroExtend 32 - 0x30#32) <;> simp_all
          prog_steps_block
          rw [bv32_trunc_zext64_bv8, ite_eq_left_iff.2 (by simp [hd0Ne2a])]
          prog_steps_block
          rw [bv32_trunc_zext64_bv8, hd0Le9, ite_eq_right_iff.2 (fun h => by cases h)]
          prog_steps_block
          have hParseStep : parseDecAcc (10 * 0 + (d0.toNat - 48)) ds = w := hP
          have hLenEq : off + 1 + ds.length = off + (d0 :: ds).length := by simp only [List.length_cons]; omega
          exact core_width_loop_b33_any_ok (cnt := cnt) (fAddr := fAddr) (fmtAddr := fmtAddr)
            (fp := fp) (cntRem := cntRem) (aPtr := aPtr) (v8 := v8) (fl := fl) hFmtLen hStopProps.1
            ds off 0 d0 hd0 (fun b hb => hA b (List.mem_cons_of_mem _ hb))
            (by rw [hParseStep]; exact hWLt)
            (by omega)
            (fun i hi => by
              have hi' : i + 1 < (d0 :: ds).length := by simp only [List.length_cons]; omega
              have := hB (i + 1) hi'
              have heq : off + 1 + i = off + (i + 1) := by omega
              simpa only [heq, List.getElem_cons_succ] using this)
            (by simpa only [hLenEq] using hS)
            (by rw [hLenEq, hParseStep]; exact hCont)
      exact hRunDigs (fmtDecDigits w) hNeNil hParse hAll hFirst hRange hBytes hStop hB52

/-- Fixed-precision digit loop `b61 → {b61, b62 → b69 → b76 → b77}`. -/
private theorem core_prec_loop_b61_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fAddr fmtAddr fp cntRem aPtr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt w : Nat} {fl : BitVec 32} {allFmtZ : List (BitVec 8)} {stopB : BitVec 8} {F : SepProp}
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hStopNotDig : ¬ isAsciiDigit stopB) :
    ∀ (remDigs : List (BitVec 8)) (off acc : Nat) (curD : BitVec 8),
      isAsciiDigit curD →
      (∀ b ∈ remDigs, isAsciiDigit b) →
      parseDecAcc (10 * acc + (curD.toNat - 48)) remDigs < 2 ^ 31 →
      (hRange : off + 1 + remDigs.length < allFmtZ.length) →
      (∀ i (hi : i < remDigs.length), allFmtZ[off + 1 + i]'(by omega) = remDigs[i]'hi) →
      allFmtZ[off + 1 + remDigs.length]'hRange = stopB →
      ((ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
        CoreAnyWpBlk onExit ext ab post 77
          (coreB77Args ext cnt fAddr (fmtAddr + BitVec.ofNat 64 (off + 1 + remDigs.length)) fp v8
            cntRem aPtr fl true w (BitVec.ofNat 32 (parseDecAcc (10 * acc + (curD.toNat - 48)) remDigs)))) →
      (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
        CoreAnyWpBlk onExit ext ab post 61
          [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
           Val.int .w64 fp, Val.v128 v8, Val.int .w64 cntRem, Val.int .w64 0xffffffff#64,
           Val.int .w64 aPtr, Val.int .w64 (fl.zeroExtend 64),
           Val.int .w64 (fmtAddr + BitVec.ofNat 64 off),
           Val.int .w64 ((curD.zeroExtend 32 - 0x30#32).zeroExtend 64),
           Val.int .w64 0xffffffff#64, Val.int .w64 0x0ccccccc#64,
           Val.int .w64 (ext.symAddr symStates), Val.int .w64 58#64,
           Val.int .w64 (BitVec.ofNat 64 w), Val.int .w64 (BitVec.ofNat 64 acc)] := by
  intro remDigs
  induction remDigs with
  | nil =>
    intro off acc curD hCurD _ hLt hRange _ hStop hB77
    have hDlt : curD.toNat - 48 < 10 := by unfold isAsciiDigit at hCurD; omega
    have hAr := dec_mul10_step_arith hDlt hLt
    have hCurEq : curD.zeroExtend 32 - 0x30#32 = BitVec.ofNat 32 (curD.toNat - 48) := by
      apply BitVec.eq_of_toNat_eq
      have := curD.isLt; unfold isAsciiDigit at hCurD
      simp only [BitVec.toNat_sub, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hAcc32 : (BitVec.ofNat 64 acc).truncate 32 = BitVec.ofNat 32 acc := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    have hOff1 : off + 1 < allFmtZ.length := by simpa using hRange
    have hStop1 : allFmtZ[off + 1]'hOff1 = stopB := by simpa using hStop
    refine with_fmt_byte hOff1 hFmtLen hStop1 ?_
    rw [← bv64_add_off_add fmtAddr off 1]
    prog_steps_block
    have hStopNotLt10 : (stopB.zeroExtend 32 - 0x30#32).ult 10#32 = false := by
      have hN := mt (isAsciiDigit_iff_sub_lt10 stopB).2 hStopNotDig
      cases h : (stopB.zeroExtend 32 - 0x30#32).ult 10#32 <;> simp_all
    rw [hStopNotLt10, ite_eq_right_iff.2 (fun h => by cases h)]
    prog_steps_block
    rw [hCurEq, hAcc32, hAr.1, hAr.2.2.1, hAr.2.2.2.1, hAr.2.2.2.2.2.1, hAr.2.2.2.2.2.2, bv64_add_off_add fmtAddr off 1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    prog_steps_block
    exact close_fmt_byte (by
      have hLen0 : off + 1 + ([] : List (BitVec 8)).length = off + 1 := rfl
      rw [← hLen0]; exact hB77)
  | cons d1 ds ih =>
    intro off acc curD hCurD hAll hLt hRange hBytes hStop hB77
    have hDlt : curD.toNat - 48 < 10 := by unfold isAsciiDigit at hCurD; omega
    have hStepLt : 10 * acc + (curD.toNat - 48) < 2 ^ 31 :=
      Nat.lt_of_le_of_lt (parseDecAcc_ge (d1 :: ds) _) hLt
    have hAr := dec_mul10_step_arith hDlt hStepLt
    have hCurEq : curD.zeroExtend 32 - 0x30#32 = BitVec.ofNat 32 (curD.toNat - 48) := by
      apply BitVec.eq_of_toNat_eq
      have := curD.isLt; unfold isAsciiDigit at hCurD
      simp only [BitVec.toNat_sub, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hAcc32 : (BitVec.ofNat 64 acc).truncate 32 = BitVec.ofNat 32 acc := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    have hOff1 : off + 1 < allFmtZ.length := by simp at hRange; omega
    have hd1Byte : allFmtZ[off + 1]'hOff1 = d1 := hBytes 0 (by simp)
    have hd1Dig : isAsciiDigit d1 := hAll d1 (by simp)
    have hd1Lt10 : (d1.zeroExtend 32 - 0x30#32).ult 10#32 = true := (isAsciiDigit_iff_sub_lt10 d1).1 hd1Dig
    refine with_fmt_byte hOff1 hFmtLen hd1Byte ?_
    rw [← bv64_add_off_add fmtAddr off 1]
    prog_steps_block
    rw [hd1Lt10, ite_eq_left_iff.2 (fun h => absurd rfl h)]
    rw [hCurEq, hAcc32, hAr.1, hAr.2.2.1, hAr.2.2.2.1, hAr.2.2.2.2.2.1, hAr.2.2.2.2.2.2,
      bv64_add_off_add fmtAddr off 1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bv32_ofNat_zext64 hStepLt]
    refine close_fmt_byte ?_
    have hLenEq : off + 1 + 1 + ds.length = off + 1 + (d1 :: ds).length := by simp only [List.length_cons]; omega
    exact ih (off + 1) (10 * acc + (curD.toNat - 48)) d1 hd1Dig
      (fun b hb => hAll b (List.mem_cons_of_mem _ hb)) hLt
      (by omega)
      (fun i hi => by
        have hi' : i + 1 < (d1 :: ds).length := by simp only [List.length_cons]; omega
        have := hBytes (i + 1) hi'
        have heq : off + 1 + 1 + i = off + 1 + (i + 1) := by omega
        simpa only [heq, List.getElem_cons_succ] using this)
      (by simpa only [hLenEq] using hStop)
      (by
        have hP : parseDecAcc (10 * (10 * acc + (curD.toNat - 48)) + (d1.toNat - 48)) ds =
            parseDecAcc (10 * acc + (curD.toNat - 48)) (d1 :: ds) := rfl
        rw [hLenEq, hP]; exact hB77)

/-- Complete non-`.*` precision phase `b52 → b77` (`.none` or `.fixed p` with `p < 2^31`). -/
public theorem core_parse_fixed_prec_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fAddr fmtAddr fp cntRem aPtr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt off w : Nat} {fl : BitVec 32} {allFmtZ : List (BitVec 8)}
    {prec : FmtPrec} {stopB : BitVec 8} {F : SepProp}
    (hNotStar : prec ≠ .star)
    (hPLt : match prec with | .fixed p => p < 2 ^ 31 | _ => True)
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hStopProps : ¬ isAsciiDigit stopB ∧ stopB ≠ 0x2e#8)
    (hRange : off + prec.toBytes.length < allFmtZ.length)
    (hBytes : ∀ i (hi : i < prec.toBytes.length), allFmtZ[off + i]'(by omega) = prec.toBytes[i]'hi)
    (hStop : allFmtZ[off + prec.toBytes.length]'hRange = stopB)
    (hB77 : (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 77
        (coreB77Args ext cnt fAddr (fmtAddr + BitVec.ofNat 64 (off + prec.toBytes.length)) fp v8
          cntRem aPtr fl (match prec with | .fixed _ => true | _ => false) w
          (match prec with | .fixed p => BitVec.ofNat 32 p | _ => 0xffffffff#32))) :
    (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 52
        (coreB52Args ext cnt fAddr (fmtAddr + BitVec.ofNat 64 off) fp v8 cntRem aPtr fl w) := by
  cases prec with
  | star => exact absurd rfl hNotStar
  | none =>
    simp only [FmtPrec.toBytes, List.length_nil, Nat.add_zero] at hRange hStop hB77
    have hNe2e : stopB.zeroExtend 32 ≠ 0x2e#32 := bv8_zext32_ne hStopProps.2
    refine with_fmt_byte hRange hFmtLen hStop ?_
    prog_steps_block
    rw [ite_eq_left_iff.2 (by simp [hNe2e])]
    prog_steps_block
    exact close_fmt_byte hB77
  | fixed p =>
    have hLt20 : p < 10 ^ 20 := Nat.lt_trans hPLt (by decide)
    have hNeNil : fmtDecDigits p ≠ [] := fmtDecDigits_ne_nil hLt20
    have hParse := parseDecAcc_fmtDecDigits hLt20
    have hAll := fmtDecDigits_all_digits p
    have hOff0 : off < allFmtZ.length := by simp [FmtPrec.toBytes] at hRange; omega
    have hDot : allFmtZ[off]'hOff0 = 0x2e#8 := hBytes 0 (by simp [FmtPrec.toBytes])
    refine with_fmt_byte hOff0 hFmtLen hDot ?_
    prog_steps_block
    rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
    refine close_fmt_byte ?_
    simp only [FmtPrec.toBytes] at hRange hBytes hStop hB77
    have hRunDigs : ∀ (digs : List (BitVec 8)), digs ≠ [] → parseDecAcc 0 digs = p →
        (∀ b ∈ digs, isAsciiDigit b) →
        ∀ (hR : off + (0x2e#8 :: digs).length < allFmtZ.length),
        (∀ i (hi : i < (0x2e#8 :: digs).length), allFmtZ[off + i]'(by omega) = (0x2e#8 :: digs)[i]'hi) →
        allFmtZ[off + (0x2e#8 :: digs).length]'hR = stopB →
        ((ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
          CoreAnyWpBlk onExit ext ab post 77
            (coreB77Args ext cnt fAddr (fmtAddr + BitVec.ofNat 64 (off + (0x2e#8 :: digs).length)) fp v8
              cntRem aPtr fl true w (BitVec.ofNat 32 p))) →
        (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
          CoreAnyWpBlk onExit ext ab post 53
            [Val.int .w64 coreMagic10, Val.int .w64 (BitVec.ofNat 64 cnt), Val.int .w64 fAddr,
             Val.int .w64 (fmtAddr + BitVec.ofNat 64 off), Val.int .w64 fp, Val.v128 v8,
             Val.int .w64 cntRem, Val.int .w64 0xffffffff#64, Val.int .w64 aPtr,
             Val.int .w64 (fl.zeroExtend 64), Val.int .w64 10#64, Val.int .w64 0x0ccccccc#64,
             Val.int .w64 (ext.symAddr symStates), Val.int .w64 58#64,
             Val.int .w64 (BitVec.ofNat 64 w)] := by
      intro digs hNN hP hA hR hB hS hCont
      cases digs with
      | nil => exact absurd rfl hNN
      | cons d0 ds =>
        have hd0 : isAsciiDigit d0 := hA d0 (by simp)
        have hd0Ne2a : d0.zeroExtend 32 ≠ 0x2a#32 :=
          bv8_zext32_ne (b := 0x2a#8) (fun h => by rw [h] at hd0; exact absurd hd0.1 (by decide))
        have hd0Le9 : (9#32).ult (d0.zeroExtend 32 - 0x30#32) = false := by
          have := (isAsciiDigit_iff_sub_le9 d0).1 hd0
          cases h : (9#32).ult (d0.zeroExtend 32 - 0x30#32) <;> simp_all
        have hOff1 : off + 1 < allFmtZ.length := by simp at hR; omega
        have hd0Byte : allFmtZ[off + 1]'hOff1 = d0 := hB 1 (by simp)
        refine with_fmt_byte hOff1 hFmtLen hd0Byte ?_
        rw [← bv64_add_off_add fmtAddr off 1]
        prog_steps_block
        rw [ite_eq_left_iff.2 (by simp [hd0Ne2a])]
        prog_steps_block
        rw [bv32_trunc_zext64_bv8, hd0Le9, ite_eq_right_iff.2 (fun h => by cases h)]
        prog_steps_block
        rw [bv64_add_off_add fmtAddr off 1]
        refine close_fmt_byte ?_
        have hParseStep : parseDecAcc (10 * 0 + (d0.toNat - 48)) ds = p := hP
        have hLenEq : off + 1 + 1 + ds.length = off + (0x2e#8 :: d0 :: ds).length := by simp only [List.length_cons]; omega
        exact core_prec_loop_b61_any_ok (cnt := cnt) (fAddr := fAddr) (fmtAddr := fmtAddr)
          (fp := fp) (cntRem := cntRem) (aPtr := aPtr) (v8 := v8) (fl := fl) (w := w)
          hFmtLen hStopProps.1 ds (off + 1) 0 d0 hd0
          (fun b hb => hA b (List.mem_cons_of_mem _ hb))
          (by rw [hParseStep]; exact hPLt)
          (by omega)
          (fun i hi => by
            have hi' : i + 2 < (0x2e#8 :: d0 :: ds).length := by simp only [List.length_cons]; omega
            have := hB (i + 2) hi'
            have heq : off + 1 + 1 + i = off + (i + 2) := by omega
            simpa only [heq, List.getElem_cons_succ] using this)
          (by simpa only [hLenEq] using hS)
          (by rw [hLenEq, hParseStep]; exact hCont)
    exact hRunDigs (fmtDecDigits p) hNeNil hParse hAll hRange hBytes hStop hB77

private theorem states_addU_true {c : BitVec 8} (hRange : 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x7a) :
    evalOvfPred OvfPred.addU W.w32 (BitVec.zeroExtend 32 c - 123#32) 58#32 = true := by
  have hc := c.isLt
  have hze : (c.zeroExtend 32).toNat = c.toNat := by simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  unfold evalOvfPred
  dsimp only [W.bits]
  simp only [BitVec.toNat_sub, hze, BitVec.toNat_ofNat, decide_eq_true_eq]
  omega

private theorem states_umaddl_addr (base : BitVec 64) (st : Nat) (hst : st < 8)
    (c : BitVec 8) (hc : 0x41 ≤ c.toNat) :
    base + (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 st)) * 58#64) +
      c.zeroExtend 64 + 0xffffffffffffffbf#64 =
      base + BitVec.ofNat 64 (st * 58 + (c.toNat - 0x41)) := by
  have hMul : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 st)) * 58#64 =
      BitVec.ofNat 64 (st * 58) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : st < 2 ^ 64), Nat.mod_eq_of_lt (by omega : st < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : st < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 58 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : st * 58 < 2 ^ 64)]
  rw [hMul]
  exact zigStates_addr_eq base st c hc

private theorem with_states_byte {base : BitVec 64} {st : Nat} {c v : BitVec 8} {P Q : SepProp}
    (hst : st < 8) (hc : 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x7a)
    (hLookup : zigStatesAtom.bytes[st * 58 + (c.toNat - 0x41)]'(zigStates_idx_lt (by omega)) = v)
    (hStep : (ptsTo (base + BitVec.ofNat 64 (st * 58 + (c.toNat - 0x41))) .discarded [v] ∗
      (ptsTo (base + BitVec.ofNat 64 (st * 58 + (c.toNat - 0x41))) .discarded [v] -∗
       ptsTo base .discarded zigStatesAtom.bytes) ∗ P) ⊢ Q) :
    (ptsTo base .discarded zigStatesAtom.bytes ∗ P) ⊢ Q := by
  have hIdx : st * 58 + (c.toNat - 0x41) < zigStatesAtom.bytes.length := zigStates_idx_lt (by omega)
  have h := AtomSep.ptsTo_split_byte (base := base) (dq := .discarded)
    (bs := zigStatesAtom.bytes) hIdx (by rw [zigStatesAtom_bytes_length]; decide)
  rw [hLookup] at h
  have hSplit : ptsTo base .discarded zigStatesAtom.bytes ⊢
      ptsTo (base + BitVec.ofNat 64 (st * 58 + (c.toNat - 0x41))) .discarded [v] ∗
      (ptsTo (base + BitVec.ofNat 64 (st * 58 + (c.toNat - 0x41))) .discarded [v] -∗
       ptsTo base .discarded zigStatesAtom.bytes) := by
    refine Entails.trans (Entails.of_eq h) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (base + BitVec.ofNat 64 (st * 58 + (c.toNat - 0x41))) .discarded [v] ∗
      (ptsTo base .discarded (zigStatesAtom.bytes.take (st * 58 + (c.toNat - 0x41))) ∗
       ptsTo (base + BitVec.ofNat 64 (st * 58 + (c.toNat - 0x41) + 1)) .discarded
         (zigStatesAtom.bytes.drop (st * 58 + (c.toNat - 0x41) + 1)))) ?_
    refine sepConj_mono (Entails.refl _) (sepImp_intro ?_)
    exact Entails.trans (by sep_perm : _ ⊢
      ptsTo base .discarded (zigStatesAtom.bytes.take (st * 58 + (c.toNat - 0x41))) ∗
      ptsTo (base + BitVec.ofNat 64 (st * 58 + (c.toNat - 0x41))) .discarded [v] ∗
      ptsTo (base + BitVec.ofNat 64 (st * 58 + (c.toNat - 0x41) + 1)) .discarded
        (zigStatesAtom.bytes.drop (st * 58 + (c.toNat - 0x41) + 1))) (Entails.of_eq h.symm)
  exact Entails.trans (sepConj_mono hSplit (Entails.refl _)) (Entails.trans (by sep_perm) hStep)

/-- One length-modifier step `b78 → b79 → b78` through `zigStatesAtom`. -/
private theorem core_states_step_mod_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fAddr fmtAddr fp cntRem aPtr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {st st' cnt off w : Nat} {fl p : BitVec 32} {xp : Bool}
    {allFmtZ : List (BitVec 8)} {c : BitVec 8} {F : SepProp}
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hOff : off < allFmtZ.length) (hC : allFmtZ[off]'hOff = c)
    (hSt : st < 8) (hRange : 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x7a)
    (hLookup : zigStatesAtom.bytes[st * 58 + (c.toNat - 0x41)]'(zigStates_idx_lt (by omega)) = BitVec.ofNat 8 st')
    (hModRange : 1 ≤ st' ∧ st' ≤ 7)
    (hNext : (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 78
        (coreB78Args ext st' cnt fAddr (fmtAddr + BitVec.ofNat 64 (off + 1)) fp v8 cntRem aPtr fl xp w p)) :
    (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 78
        (coreB78Args ext st cnt fAddr (fmtAddr + BitVec.ofNat 64 off) fp v8 cntRem aPtr fl xp w p) := by
  refine with_fmt_byte hOff hFmtLen hC ?_
  prog_steps_block
  rw [states_addU_true hRange, ite_eq_left_iff.2 (fun h => absurd rfl h), bv64_add_off_add fmtAddr off 1]
  refine close_fmt_byte ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗ (ptsTo fmtAddr fmtDq allFmtZ ∗ F)) ?_
  refine with_states_byte hSt hRange hLookup ?_
  have hAddr := states_umaddl_addr (ext.symAddr symStates) st hSt c hRange.1
  rw [← hAddr]
  prog_steps_block
  have hLoopCond : (((BitVec.ofNat 8 st').zeroExtend 32 - 1#32) &&& 0xff#32).ult 8#32 = true := by
    have hiff := (zigStates_loop_test_iff (BitVec.ofNat 8 st')).2
      (by simp only [BitVec.toNat_ofNat]; omega)
    simpa [BitVec.ult, BitVec.lt_def] using hiff
  have hZextSt' : (BitVec.ofNat 8 st').zeroExtend 64 = BitVec.ofNat 64 st' := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [hLoopCond, ite_eq_left_iff.2 (fun h => absurd rfl h), hZextSt']
  refine close_fmt_byte ?_
  exact Entails.trans (by sep_perm) hNext

/-- Terminal conversion step `b78 → b79 → b80 → b81 → b82 → b88` through `zigStatesAtom`. -/
private theorem core_states_step_conv_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fAddr fmtAddr fp cntRem aPtr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {st cnt off w : Nat} {fl p : BitVec 32} {xp : Bool}
    {allFmtZ : List (BitVec 8)} {c argT : BitVec 8} {F : SepProp}
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hOff : off < allFmtZ.length) (hC : allFmtZ[off]'hOff = c)
    (hSt : st < 8) (hRange : 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x7a)
    (hLookup : zigStatesAtom.bytes[st * 58 + (c.toNat - 0x41)]'(zigStates_idx_lt (by omega)) = argT)
    (hArgRange : 9 ≤ argT.toNat ∧ argT.toNat ≤ 26)
    (hB88 : (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 88
        (coreB88Args argT cnt fAddr (fmtAddr + BitVec.ofNat 64 (off + 1)) fp v8 cntRem aPtr fl st xp w p)) :
    (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 78
        (coreB78Args ext st cnt fAddr (fmtAddr + BitVec.ofNat 64 off) fp v8 cntRem aPtr fl xp w p) := by
  refine with_fmt_byte hOff hFmtLen hC ?_
  prog_steps_block
  rw [states_addU_true hRange, ite_eq_left_iff.2 (fun h => absurd rfl h), bv64_add_off_add fmtAddr off 1]
  refine close_fmt_byte ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗ (ptsTo fmtAddr fmtDq allFmtZ ∗ F)) ?_
  refine with_states_byte hSt hRange hLookup ?_
  have hAddr := states_umaddl_addr (ext.symAddr symStates) st hSt c hRange.1
  rw [← hAddr]
  prog_steps_block
  have hExitLoop : ((argT.zeroExtend 32 - 1#32) &&& 0xff#32).ult 8#32 = false := by
    cases h : ((argT.zeroExtend 32 - 1#32) &&& 0xff#32).ult 8#32
    · rfl
    · exfalso
      have h1 := (zigStates_loop_test_iff argT).1 (by simpa [BitVec.ult, BitVec.lt_def] using h)
      omega
  have hNe27 : (argT.zeroExtend 32 == 27#32) = false := by
    have hne : argT.zeroExtend 32 ≠ (27#8).zeroExtend 32 := bv8_zext32_ne (by intro h; rw [h] at hArgRange; simp at hArgRange)
    exact beq_false_of_ne hne
  have hNe0 : (argT.zeroExtend 32 == 0#32) = false := by
    have hne : argT.zeroExtend 32 ≠ (0#8).zeroExtend 32 := bv8_zext32_ne (by intro h; rw [h] at hArgRange; simp at hArgRange)
    exact beq_false_of_ne hne
  have hStEq : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 st)) = BitVec.ofNat 64 st := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [hExitLoop, ite_eq_right_iff.2 (fun h => by cases h)]
  prog_steps_block
  rw [bv32_trunc_zext64_bv8, hNe27, ite_eq_right_iff.2 (fun h => by cases h)]
  prog_steps_block
  rw [bv32_trunc_zext64_bv8, hNe0, ite_eq_right_iff.2 (fun h => by cases h)]
  prog_steps_block
  rw [hStEq]
  refine close_fmt_byte ?_
  exact Entails.trans (by sep_perm) hB88

/-- Complete `states[]` length-modifier + conversion phase `b77 → b88`. -/
public theorem core_parse_states_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fAddr fmtAddr fp cntRem aPtr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt off w : Nat} {fl p : BitVec 32} {xp : Bool}
    {allFmtZ : List (BitVec 8)} {s : FmtSpec} {F : SepProp}
    (hNotPct : s.conv ≠ .percent)
    (hSyn : FmtSpecSyntaxValid s)
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hRange : off + s.length.toBytes.length < allFmtZ.length)
    (hLenBytes : ∀ i (hi : i < s.length.toBytes.length), allFmtZ[off + i]'(by omega) = s.length.toBytes[i]'hi)
    (hConvByte : allFmtZ[off + s.length.toBytes.length]'hRange = s.conv.toByte)
    (hB88 : (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 88
        (coreB88Args (zigConvArgType s.length s.conv) cnt fAddr
          (fmtAddr + BitVec.ofNat 64 (off + s.length.toBytes.length + 1)) fp v8 cntRem aPtr fl
          s.length.stateIdx xp w p)) :
    (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 77
        (coreB77Args ext cnt fAddr (fmtAddr + BitVec.ofNat 64 off) fp v8 cntRem aPtr fl xp w p) := by
  prog_steps_block
  have hConvRange := zigConv_byte_range s.conv hNotPct
  have hArgBounds := zigConvArgType_valid_bounds s hNotPct hSyn
  have hConvLookup := zigStates_lookup_conv s.length s.conv hNotPct
  cases hl : s.length with
  | none =>
    simp only [hl, FmtLength.toBytes, FmtLength.stateIdx, List.length_nil, Nat.add_zero] at hRange hConvByte hConvLookup hArgBounds hB88 ⊢
    exact core_states_step_conv_any_ok hFmtLen hRange hConvByte (by decide) hConvRange hConvLookup hArgBounds hB88
  | l =>
    simp only [hl, FmtLength.toBytes, FmtLength.stateIdx, List.length_singleton] at hRange hLenBytes hConvByte hConvLookup hArgBounds hB88 ⊢
    refine core_states_step_mod_any_ok (st := 0) (st' := 1) (c := 0x6c#8) hFmtLen (by omega)
      (by simpa using hLenBytes 0 (by decide)) (by decide) (by decide) zigStates_lookup_l (by decide) ?_
    exact core_states_step_conv_any_ok hFmtLen hRange hConvByte (by decide) hConvRange hConvLookup hArgBounds hB88
  | ll =>
    simp only [hl, FmtLength.toBytes, FmtLength.stateIdx, List.length_cons, List.length_nil] at hRange hLenBytes hConvByte hConvLookup hArgBounds hB88 ⊢
    refine core_states_step_mod_any_ok (st := 0) (st' := 1) (c := 0x6c#8) hFmtLen (by omega)
      (by simpa using hLenBytes 0 (by decide)) (by decide) (by decide) zigStates_lookup_l (by decide) ?_
    refine core_states_step_mod_any_ok (st := 1) (st' := 2) (c := 0x6c#8) hFmtLen (by omega)
      (by simpa using hLenBytes 1 (by decide)) (by decide) (by decide) zigStates_lookup_ll (by decide) ?_
    exact core_states_step_conv_any_ok hFmtLen (by omega) (by simpa [Nat.add_assoc] using hConvByte)
      (by decide) hConvRange hConvLookup hArgBounds (by simpa [Nat.add_assoc] using hB88)
  | h =>
    simp only [hl, FmtLength.toBytes, FmtLength.stateIdx, List.length_singleton] at hRange hLenBytes hConvByte hConvLookup hArgBounds hB88 ⊢
    refine core_states_step_mod_any_ok (st := 0) (st' := 3) (c := 0x68#8) hFmtLen (by omega)
      (by simpa using hLenBytes 0 (by decide)) (by decide) (by decide) zigStates_lookup_h (by decide) ?_
    exact core_states_step_conv_any_ok hFmtLen hRange hConvByte (by decide) hConvRange hConvLookup hArgBounds hB88
  | hh =>
    simp only [hl, FmtLength.toBytes, FmtLength.stateIdx, List.length_cons, List.length_nil] at hRange hLenBytes hConvByte hConvLookup hArgBounds hB88 ⊢
    refine core_states_step_mod_any_ok (st := 0) (st' := 3) (c := 0x68#8) hFmtLen (by omega)
      (by simpa using hLenBytes 0 (by decide)) (by decide) (by decide) zigStates_lookup_h (by decide) ?_
    refine core_states_step_mod_any_ok (st := 3) (st' := 4) (c := 0x68#8) hFmtLen (by omega)
      (by simpa using hLenBytes 1 (by decide)) (by decide) (by decide) zigStates_lookup_hh (by decide) ?_
    exact core_states_step_conv_any_ok hFmtLen (by omega) (by simpa [Nat.add_assoc] using hConvByte)
      (by decide) hConvRange hConvLookup hArgBounds (by simpa [Nat.add_assoc] using hB88)
  | L =>
    simp only [hl, FmtLength.toBytes, FmtLength.stateIdx, List.length_singleton] at hRange hLenBytes hConvByte hConvLookup hArgBounds hB88 ⊢
    refine core_states_step_mod_any_ok (st := 0) (st' := 5) (c := 0x4c#8) hFmtLen (by omega)
      (by simpa using hLenBytes 0 (by decide)) (by decide) (by decide) zigStates_lookup_L (by decide) ?_
    exact core_states_step_conv_any_ok hFmtLen hRange hConvByte (by decide) hConvRange hConvLookup hArgBounds hB88
  | z =>
    simp only [hl, FmtLength.toBytes, FmtLength.stateIdx, List.length_singleton] at hRange hLenBytes hConvByte hConvLookup hArgBounds hB88 ⊢
    refine core_states_step_mod_any_ok (st := 0) (st' := 6) (c := 0x7a#8) hFmtLen (by omega)
      (by simpa using hLenBytes 0 (by decide)) (by decide) (by decide) zigStates_lookup_z (by decide) ?_
    exact core_states_step_conv_any_ok hFmtLen hRange hConvByte (by decide) hConvRange hConvLookup hArgBounds hB88
  | t =>
    simp only [hl, FmtLength.toBytes, FmtLength.stateIdx, List.length_singleton] at hRange hLenBytes hConvByte hConvLookup hArgBounds hB88 ⊢
    refine core_states_step_mod_any_ok (st := 0) (st' := 6) (c := 0x74#8) hFmtLen (by omega)
      (by simpa using hLenBytes 0 (by decide)) (by decide) (by decide) zigStates_lookup_t (by decide) ?_
    exact core_states_step_conv_any_ok hFmtLen hRange hConvByte (by decide) hConvRange hConvLookup hArgBounds hB88
  | j =>
    simp only [hl, FmtLength.toBytes, FmtLength.stateIdx, List.length_singleton] at hRange hLenBytes hConvByte hConvLookup hArgBounds hB88 ⊢
    refine core_states_step_mod_any_ok (st := 0) (st' := 7) (c := 0x6a#8) hFmtLen (by omega)
      (by simpa using hLenBytes 0 (by decide)) (by decide) (by decide) zigStates_lookup_j (by decide) ?_
    exact core_states_step_conv_any_ok hFmtLen hRange hConvByte (by decide) hConvRange hConvLookup hArgBounds hB88

/-! ## 6. Complete Pass 1 (`f = 0`) Verification (`zig_printf_core_pass1_ok`) -/

/-- Helper to index into `allFmtZ` at any `idx = off + pref.length + i` when `allFmtZ.drop off = pref ++ mid ++ suff`. -/
public theorem fmtSlice_getElem_at {allFmtZ pref mid suff : List (BitVec 8)} {off idx i : Nat}
    (hDrop : allFmtZ.drop off = pref ++ mid ++ suff) (hi : i < mid.length)
    (hIdx : idx = off + pref.length + i) :
    allFmtZ[idx]'(by
      have hlen := congrArg List.length hDrop
      simp only [List.length_drop, List.length_append] at hlen; omega) = mid[i]'hi := by
  have hlen := congrArg List.length hDrop
  simp only [List.length_drop, List.length_append] at hlen
  have h1 : (allFmtZ.drop off)[pref.length + i]? = allFmtZ[idx]? := by
    rw [List.getElem?_drop]; congr 1; omega
  have h2 : (pref ++ mid ++ suff)[pref.length + i]? = some (mid[i]'hi) := by
    rw [List.append_assoc, List.getElem?_append_right (by omega),
      List.getElem?_append_left (by omega), Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hi]
  have hEq : allFmtZ[idx]? = some (mid[i]'hi) := by rw [← h1, hDrop, h2]
  have hLt : idx < allFmtZ.length := by omega
  rw [List.getElem?_eq_getElem hLt] at hEq
  exact Option.some.inj hEq

/-- End-to-end `peelLitPctRun` scan (`bLoop → b11`) directly from `allFmtZ.drop off = fmtItemsFmtBytesZ items`. -/
public theorem core_scan_peelLitPctRun_any_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fAddr fmtAddr fp : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt lPrev off : Nat} {allFmtZ : List (BitVec 8)} {items : List FmtItem}
    {litBs : List (BitVec 8)} {pctCount : Nat} {rest : List FmtItem} {F : SepProp}
    (hRun : peelLitPctRun items = (litBs, pctCount, rest))
    (hSyn : FmtItemsSyntaxValid items)
    (hDrop : allFmtZ.drop off = fmtItemsFmtBytesZ items)
    (hNonEmptyOrSpec : 0 < litBs.length + pctCount ∨ rest ≠ [])
    (hNoOvf1 : cnt + lPrev < 2 ^ 31)
    (hNoOvf2 : cnt + lPrev + (litBs.length + pctCount) < 2 ^ 31)
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hB11 : (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 11
        (coreB11Args (cnt + lPrev) fAddr (fmtAddr + BitVec.ofNat 64 (off + litBs.length + 2 * pctCount))
          fp v8 (BitVec.ofNat 64 (0x7fffffff - (cnt + lPrev))) (litBs.length + pctCount)
          (fmtAddr + BitVec.ofNat 64 off))) :
    (ptsTo fmtAddr fmtDq allFmtZ ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post bLoop
        (coreLoopArgs cnt fAddr (fmtAddr + BitVec.ofNat 64 off) lPrev fp v8) := by
  have hP := peelLitPctRun_props items hSyn
  rw [hRun] at hP
  obtain ⟨hLitValid, hFmtZ, _, _, _, _, _, hZeroRest, hRestShape⟩ := hP
  have hDropRun : allFmtZ.drop off = litBs ++ List.replicate (2 * pctCount) 0x25#8 ++ fmtItemsFmtBytesZ rest := by
    rw [hDrop, hFmtZ]
  have hLen := congrArg List.length hDropRun
  simp only [List.length_drop, List.length_append, List.length_replicate,
    fmtItemsFmtBytesZ, List.length_singleton] at hLen
  have hEndRange : off + litBs.length + 2 * pctCount < allFmtZ.length := by omega
  have hLitBytes : ∀ i (hi : i < litBs.length), allFmtZ[off + i]'(by omega) = litBs[i]'hi := by
    intro i hi
    have hD : allFmtZ.drop off = [] ++ litBs ++ (List.replicate (2 * pctCount) 0x25#8 ++ fmtItemsFmtBytesZ rest) := by
      simpa [List.append_assoc] using hDropRun
    exact fmtSlice_getElem_at hD hi (by simp)
  have hPctBytes : ∀ i (hi : i < 2 * pctCount), allFmtZ[off + litBs.length + i]'(by omega) = 0x25#8 := by
    intro i hi
    have h1 := fmtSlice_getElem_at hDropRun (by simp; exact hi) rfl
    simpa [List.getElem_replicate] using h1
  have hAfter :
      (litBs ≠ [] ∧ pctCount = 0 ∧ allFmtZ[off + litBs.length]'(by omega) = 0#8) ∨
      (pctCount > 0 ∧
        (allFmtZ[off + litBs.length + 2 * pctCount]'hEndRange ≠ 0x25#8 ∨
         ∃ hNext : off + litBs.length + 2 * pctCount + 1 < allFmtZ.length,
           allFmtZ[off + litBs.length + 2 * pctCount + 1]'hNext ≠ 0x25#8)) ∨
      (pctCount = 0 ∧
        allFmtZ[off + litBs.length]'(by omega) = 0x25#8 ∧
        ∃ hNext : off + litBs.length + 1 < allFmtZ.length,
          allFmtZ[off + litBs.length + 1]'hNext ≠ 0x25#8) := by
    rcases hRestShape with rfl | ⟨b, bs, tail, rfl, hb0, hb25⟩ | ⟨s, tail, rfl, hNotPct⟩
    · have hNul : allFmtZ[off + litBs.length + 2 * pctCount]'hEndRange = 0#8 := by
        have hD : allFmtZ.drop off = (litBs ++ List.replicate (2 * pctCount) 0x25#8) ++ [0#8] ++ [] := by
          simpa [fmtItemsFmtBytesZ, fmtItemsFmtBytes, List.append_assoc] using hDropRun
        exact fmtSlice_getElem_at hD (by decide : 0 < ([0#8] : List (BitVec 8)).length)
          (by simp [List.length_append, List.length_replicate]; omega)
      by_cases hp0 : pctCount = 0
      · left
        have hLitNe : litBs ≠ [] := by
          intro hNil; subst hNil; subst hp0
          rcases hNonEmptyOrSpec with hPos | hNe
          · simp at hPos
          · exact hNe rfl
        exact ⟨hLitNe, hp0, by simpa [hp0] using hNul⟩
      · right; left
        exact ⟨by omega, Or.inl (by rw [hNul]; decide)⟩
    · have hB : allFmtZ[off + litBs.length + 2 * pctCount]'hEndRange = b := by
        have hD : allFmtZ.drop off = (litBs ++ List.replicate (2 * pctCount) 0x25#8) ++ [b] ++
            (bs ++ fmtItemsFmtBytes tail ++ [0#8]) := by
          simpa [fmtItemsFmtBytesZ, fmtItemsFmtBytes, FmtItem.toFmtBytes, List.append_assoc] using hDropRun
        exact fmtSlice_getElem_at hD (by simp : 0 < ([b] : List (BitVec 8)).length)
          (by simp [List.length_append, List.length_replicate]; omega)
      have hpPos : pctCount > 0 := by
        cases hP0 : pctCount with
        | succ _ => omega
        | zero =>
          exfalso
          have hPL := peelLeadingLits_props items hSyn
          rcases hl : peelLeadingLits items with ⟨l1, r1⟩
          rw [hl] at hPL
          rcases hp : peelLeadingPcts r1 with ⟨k2, r2⟩
          simp only [peelLitPctRun, hl, hp, Prod.mk.injEq] at hRun
          obtain ⟨_, rfl, rfl⟩ := hRun
          cases r1 with
          | nil => simp [peelLeadingPcts] at hp
          | cons it1 tl1 =>
            cases it1 with
            | lit xs =>
              exact hPL.2.2.2.2.2.2.2.2 xs tl1 rfl
            | spec s1 =>
              by_cases hc : s1.conv = .percent
              · simp [peelLeadingPcts, hc] at hp; omega
              · simp [peelLeadingPcts, hc] at hp
      right; left
      exact ⟨hpPos, Or.inl (by rw [hB]; exact hb25)⟩
    · obtain ⟨c, restS, hToB, hCne⟩ := fmtSpec_head_after_pct_ne_pct s hNotPct
      let tailS := s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes ++ s.length.toBytes ++ [s.conv.toByte]
      have hTailPos : 0 < tailS.length := by simp [tailS]; omega
      have hTailEq : tailS = c :: restS := by
        have h1 : s.toBytes = 0x25#8 :: tailS := by simp [tailS, FmtSpec.toBytes, List.append_assoc]
        rw [h1] at hToB
        exact (List.cons.inj hToB).2
      have hD0 : allFmtZ.drop off = (litBs ++ List.replicate (2 * pctCount) 0x25#8) ++ [0x25#8] ++
          (tailS ++ fmtItemsFmtBytes tail ++ [0#8]) := by
        simpa [tailS, fmtItemsFmtBytesZ, fmtItemsFmtBytes, FmtItem.toFmtBytes, FmtSpec.toBytes,
          hNotPct, List.append_assoc] using hDropRun
      have hD1 : allFmtZ.drop off = (litBs ++ List.replicate (2 * pctCount) 0x25#8 ++ [0x25#8]) ++
          tailS ++ (fmtItemsFmtBytes tail ++ [0#8]) := by
        simpa [List.append_assoc] using hD0
      have hPctAt : allFmtZ[off + litBs.length + 2 * pctCount]'hEndRange = 0x25#8 :=
        fmtSlice_getElem_at hD0 (by decide : 0 < ([0x25#8] : List (BitVec 8)).length)
          (by simp [List.length_append, List.length_replicate]; omega)
      have hOff1 : off + litBs.length + 2 * pctCount + 1 < allFmtZ.length := by
        have hL1 := congrArg List.length hD1
        simp only [List.length_drop, List.length_append, List.length_replicate, List.length_singleton] at hL1
        omega
      have hNextAt : allFmtZ[off + litBs.length + 2 * pctCount + 1]'hOff1 = tailS[0]'hTailPos :=
        fmtSlice_getElem_at hD1 hTailPos
          (by simp [List.length_append, List.length_replicate]; omega)
      have hNextNe : allFmtZ[off + litBs.length + 2 * pctCount + 1]'hOff1 ≠ 0x25#8 := by
        rw [hNextAt]
        simpa [hTailEq] using hCne
      by_cases hp0 : pctCount = 0
      · right; right
        exact ⟨hp0, by simpa [hp0] using hPctAt, by simpa [hp0] using hOff1, by simpa [hp0] using hNextNe⟩
      · right; left
        exact ⟨by omega, Or.inr ⟨hOff1, hNextNe⟩⟩
  exact core_scan_lit_pct_any_ok hNoOvf1 hNoOvf2 hFmtLen hLitValid hEndRange
    hLitBytes hPctBytes hAfter hB11

/-- Pass-1 (`f = 0`, `l10n = 0`) `*` width (`b26 → b27 → b39 → b40 → b48 → b52`). -/
private theorem core_pass1_star_width_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr fp cntRem aPtr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt off : Nat} {fl : BitVec 32} {allFmtZ : List (BitVec 8)} {stopB : BitVec 8} {F : SepProp}
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hStopNotDig : ¬ isAsciiDigit stopB)
    (hRange : off + 1 < allFmtZ.length)
    (hStop : allFmtZ[off + 1]'hRange = stopB)
    (hB52 : (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 52
        (coreB52Args ext cnt 0#64 (fmtAddr + BitVec.ofNat 64 (off + 1)) fp v8 cntRem aPtr fl 0)) :
    (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 26
        (coreB26Args ext cnt 0#64 fp v8 cntRem aPtr fl (fmtAddr + BitVec.ofNat 64 off) 0x2a#8) := by
  have hStopHi : (9#32).ult (stopB.zeroExtend 32 - 0x30#32) = true := by
    have hN := mt (isAsciiDigit_iff_sub_le9 stopB).2 hStopNotDig
    cases h : (9#32).ult (stopB.zeroExtend 32 - 0x30#32) <;> simp_all
  prog_steps_block
  rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
  refine with_fmt_byte hRange hFmtLen hStop ?_
  rw [← bv64_add_off_add fmtAddr off 1]
  prog_steps_block
  rw [hStopHi, ite_eq_left_iff.2 (fun h => absurd rfl h)]
  prog_steps_block
  prog_steps_block
  prog_steps_block
  rw [bv64_add_off_add fmtAddr off 1]
  have hEnc0 : ptsTo (ab 0 + 268#64) .full (Val.encodeLE MemW.w32 (Val.int W.w32 0#32)) =
      ptsToU32 (ab 0 + 268#64) .full 0#32 := rfl
  rw [hEnc0]
  exact Entails.trans (by sep_perm : _ ⊢
    ptsTo (fmtAddr + BitVec.ofNat 64 (off + 1)) fmtDq [stopB] ∗
      (ptsTo (fmtAddr + BitVec.ofNat 64 (off + 1)) fmtDq [stopB] -∗ ptsTo fmtAddr fmtDq allFmtZ) ∗
      (ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F)) (close_fmt_byte hB52)

/-- Pass-1 (`f = 0`, `l10n = 0`) `.*` precision (`b52 → b53 → b54 → b63 → b64 → b72 → b75 → b76 → b77`). -/
private theorem core_pass1_star_prec_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr fp cntRem aPtr : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt off w : Nat} {fl : BitVec 32} {allFmtZ : List (BitVec 8)} {stopB : BitVec 8} {F : SepProp}
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hStopNotDig : ¬ isAsciiDigit stopB)
    (hRange : off + 2 < allFmtZ.length)
    (hDot : allFmtZ[off]'(by omega) = 0x2e#8)
    (hStar : allFmtZ[off + 1]'(by omega) = 0x2a#8)
    (hStop : allFmtZ[off + 2]'hRange = stopB)
    (hB77 : (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 77
        (coreB77Args ext cnt 0#64 (fmtAddr + BitVec.ofNat 64 (off + 2)) fp v8 cntRem aPtr fl true w 0#32)) :
    (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 52
        (coreB52Args ext cnt 0#64 (fmtAddr + BitVec.ofNat 64 off) fp v8 cntRem aPtr fl w) := by
  have hStopHi : (9#32).ult (stopB.zeroExtend 32 - 0x30#32) = true := by
    have hN := mt (isAsciiDigit_iff_sub_le9 stopB).2 hStopNotDig
    cases h : (9#32).ult (stopB.zeroExtend 32 - 0x30#32) <;> simp_all
  refine with_fmt_byte (by omega : off < allFmtZ.length) hFmtLen hDot ?_
  prog_steps_block
  rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
  refine close_fmt_byte ?_
  refine with_fmt_byte (by omega : off + 1 < allFmtZ.length) hFmtLen hStar ?_
  rw [← bv64_add_off_add fmtAddr off 1]
  prog_steps_block
  rw [ite_eq_right_iff.2 (fun h => absurd h (by decide))]
  refine close_fmt_byte ?_
  refine with_fmt_byte hRange hFmtLen hStop ?_
  rw [← bv64_add_off_add fmtAddr off 2]
  prog_steps_block
  rw [hStopHi, ite_eq_left_iff.2 (fun h => absurd rfl h)]
  prog_steps_block
  prog_steps_block
  prog_steps_block
  prog_steps_block
  prog_steps_block
  rw [bv64_add_off_add fmtAddr off 2]
  exact close_fmt_byte hB77

/-- Complete Pass-1 non-`%%` spec parse `b15 → b88 → b387 → bRet [0#64]`. -/
private theorem core_pass1_spec_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr fp cntRem : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {cnt off : Nat} {allFmtZ restZ : List (BitVec 8)} {s : FmtSpec} {F : SepProp}
    (hNotPct : s.conv ≠ .percent)
    (hSyn : FmtSpecSyntaxValid s)
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hDrop : allFmtZ.drop off = s.toBytes ++ restZ)
    (hRet0 : (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
        ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗ F) ⊢ post [Val.int .w64 0#64]) :
    (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
      ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗ F) ⊢
      CoreAnyWpBlk onExit ext ab post 15
        (coreB15Args cnt 0#64 (fmtAddr + BitVec.ofNat 64 off) fp v8 cntRem (fmtAddr + BitVec.ofNat 64 off)) := by
  have hDropSpec : allFmtZ.drop off =
      [0x25#8] ++ (s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes ++
        s.length.toBytes ++ [s.conv.toByte]) ++ restZ := by
    rw [hDrop]; simp [FmtSpec.toBytes, List.append_assoc]
  have hLenDrop := congrArg List.length hDropSpec
  simp only [List.length_drop, List.length_append, List.length_singleton] at hLenDrop
  let afterFlags := s.width.toBytes ++ s.prec.toBytes ++ s.length.toBytes ++ [s.conv.toByte]
  let afterWidth := s.prec.toBytes ++ s.length.toBytes ++ [s.conv.toByte]
  let afterPrec := s.length.toBytes ++ [s.conv.toByte]
  have hAFPos : 0 < afterFlags.length := by simp only [afterFlags, List.length_append, List.length_singleton]; omega
  have hAWPos : 0 < afterWidth.length := by simp only [afterWidth, List.length_append, List.length_singleton]; omega
  have hAPPos : 0 < afterPrec.length := by simp only [afterPrec, List.length_append, List.length_singleton]; omega
  let bAfterFlags := afterFlags[0]'hAFPos
  let bAfterWidth := afterWidth[0]'hAWPos
  let bAfterPrec := afterPrec[0]'hAPPos
  have hAfterFlagsProps : ¬ isSpecFlagByte bAfterFlags ∧ bAfterFlags ≠ 0x27#8 := by
    cases h : afterFlags with
    | nil => simp [h] at hAFPos
    | cons b tl =>
      have hb : bAfterFlags = b := by simp [bAfterFlags, h]
      rw [hb]; exact fmtSpec_after_flags_not_flag s hNotPct hSyn b tl h
  have hAfterWidthProps : ¬ isAsciiDigit bAfterWidth ∧ bAfterWidth ≠ 0x2a#8 := by
    cases h : afterWidth with
    | nil => simp [h] at hAWPos
    | cons b tl =>
      have hb : bAfterWidth = b := by simp [bAfterWidth, h]
      rw [hb]; exact fmtSpec_after_width_props s hNotPct b tl h
  have hAfterPrecProps : ¬ isAsciiDigit bAfterPrec ∧ bAfterPrec ≠ 0x2e#8 ∧ bAfterPrec ≠ 0x2a#8 := by
    cases h : afterPrec with
    | nil => simp [h] at hAPPos
    | cons b tl =>
      have hb : bAfterPrec = b := by simp [bAfterPrec, h]
      rw [hb]; exact fmtSpec_after_prec_props s hNotPct b tl h
  let firstB := match s.flags.toBytes with | [] => bAfterFlags | b :: _ => b
  have hOff1 : off + 1 < allFmtZ.length := by omega
  have hB1 : allFmtZ[off + 1]'hOff1 = firstB := by
    have hD1 : allFmtZ.drop off = [0x25#8] ++ (s.flags.toBytes ++ afterFlags) ++ restZ := by
      simpa [afterFlags, List.append_assoc] using hDropSpec
    have hFApos : 0 < (s.flags.toBytes ++ afterFlags).length := by
      simp only [List.length_append]; omega
    have h0 := fmtSlice_getElem_at (idx := off + 1) hD1 hFApos (by simp)
    let pick : List (BitVec 8) → BitVec 8 | [] => bAfterFlags | b :: _ => b
    have hE : ∀ (fs : List (BitVec 8)) (h : 0 < (fs ++ afterFlags).length),
        (fs ++ afterFlags)[0]'h = pick fs := by
      intro fs; cases fs with
      | nil => intro _; rfl
      | cons b bs => intro _; rfl
    exact h0.trans (hE s.flags.toBytes hFApos)
  have hNotDollar : isAsciiDigit firstB →
      ∃ (h2 : off + 2 < allFmtZ.length), allFmtZ[off + 2]'h2 ≠ 0x24#8 := by
    intro hDig
    have hSpecLen2 : 2 < s.toBytes.length := by
      have hSL : s.toBytes.length = 1 + s.flags.toBytes.length + s.width.toBytes.length +
          s.prec.toBytes.length + s.length.toBytes.length + 1 := by
        simp [FmtSpec.toBytes, List.length_append]; omega
      cases hf : s.flags.toBytes with
      | nil =>
        have hF : firstB = bAfterFlags := by simp [firstB, hf]
        rw [hF] at hDig
        have hWne : s.width.toBytes ≠ [] := by
          intro hW
          have : bAfterFlags = bAfterWidth := by simp [bAfterFlags, bAfterWidth, afterFlags, afterWidth, hW]
          rw [this] at hDig; exact hAfterWidthProps.1 hDig
        have hWlen : 1 ≤ s.width.toBytes.length := List.length_pos_iff.2 hWne
        omega
      | cons b bs =>
        have hFlen : 1 ≤ s.flags.toBytes.length := by simp [hf]
        omega
    have hOff2 : off + 2 < allFmtZ.length := by
      have hSL := congrArg List.length hDrop
      simp only [List.length_drop, List.length_append] at hSL; omega
    refine ⟨hOff2, ?_⟩
    have hD0 : allFmtZ.drop off = [] ++ s.toBytes ++ restZ := by simpa using hDrop
    have hEq2 : allFmtZ[off + 2]'hOff2 = s.toBytes[2]'hSpecLen2 :=
      fmtSlice_getElem_at hD0 hSpecLen2 (by simp)
    rw [hEq2]; exact fmtSpec_toBytes_ne_dollar s hNotPct _ (List.getElem_mem hSpecLen2)
  -- 1. `b15 → b20`
  refine core_b15_to_b20_any_ok hFmtLen hOff1 hB1 hNotDollar ?_
  -- 2. `b20 → b26` (flags)
  let offF := off + 1
  have hDropF : allFmtZ.drop off = [0x25#8] ++ s.flags.toBytes ++ (afterFlags ++ restZ) := by
    simpa [afterFlags, List.append_assoc] using hDropSpec
  have hDropAF : allFmtZ.drop off = ([0x25#8] ++ s.flags.toBytes) ++ afterFlags ++ restZ := by
    simpa [afterFlags, List.append_assoc] using hDropSpec
  have hStopF : allFmtZ[offF + s.flags.toBytes.length]'(by omega) = bAfterFlags :=
    fmtSlice_getElem_at hDropAF hAFPos (by simp [offF]; omega)
  refine core_parse_flags_b20_any_ok hFmtLen hAfterFlagsProps (by omega)
    (fun i hi => fmtSlice_getElem_at hDropF hi (by simp []))
    hStopF (by cases hf : s.flags.toBytes <;> simp [firstB, hf]) ?_
  -- 3. `b26 → b52` (width)
  let offW := offF + s.flags.toBytes.length
  let offP := offW + s.width.toBytes.length
  have hDropW : allFmtZ.drop off = ([0x25#8] ++ s.flags.toBytes) ++ s.width.toBytes ++ (afterWidth ++ restZ) := by
    simpa [afterWidth, List.append_assoc] using hDropSpec
  have hDropAW : allFmtZ.drop off = ([0x25#8] ++ s.flags.toBytes ++ s.width.toBytes) ++ afterWidth ++ restZ := by
    simpa [afterWidth, List.append_assoc] using hDropSpec
  have hStopW : allFmtZ[offP]'(by omega) = bAfterWidth :=
    fmtSlice_getElem_at hDropAW hAWPos (by simp [offP, offW, offF]; omega)
  have hAfterWidth : ∀ (wVal : Nat),
      (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
        ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗ F) ⊢
        CoreAnyWpBlk onExit ext ab post 52
          (coreB52Args ext cnt 0#64 (fmtAddr + BitVec.ofNat 64 offP) fp v8 cntRem
            (fmtAddr + BitVec.ofNat 64 off) s.flags.toMask wVal) := by
    intro wVal
    -- 4. `b52 → b77` (prec)
    let offL := offP + s.prec.toBytes.length
    have hDropP : allFmtZ.drop off = ([0x25#8] ++ s.flags.toBytes ++ s.width.toBytes) ++ s.prec.toBytes ++ (afterPrec ++ restZ) := by
      simpa [afterPrec, List.append_assoc] using hDropSpec
    have hDropAP : allFmtZ.drop off = ([0x25#8] ++ s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes) ++ afterPrec ++ restZ := by
      simpa [afterPrec, List.append_assoc] using hDropSpec
    have hStopP : allFmtZ[offL]'(by omega) = bAfterPrec :=
      fmtSlice_getElem_at hDropAP hAPPos (by simp [offL, offP, offW, offF]; omega)
    have hAfterPrec : ∀ (xp : Bool) (pVal : BitVec 32),
        (ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
          ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗ F) ⊢
          CoreAnyWpBlk onExit ext ab post 77
            (coreB77Args ext cnt 0#64 (fmtAddr + BitVec.ofNat 64 offL) fp v8 cntRem
              (fmtAddr + BitVec.ofNat 64 off) s.flags.toMask xp wVal pVal) := by
      intro xp pVal
      -- 5. `b77 → b88` (`states[]`)
      have hDropL : allFmtZ.drop off =
          ([0x25#8] ++ s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes) ++ s.length.toBytes ++ ([s.conv.toByte] ++ restZ) := by
        simpa [List.append_assoc] using hDropSpec
      have hDropC : allFmtZ.drop off =
          ([0x25#8] ++ s.flags.toBytes ++ s.width.toBytes ++ s.prec.toBytes ++ s.length.toBytes) ++ [s.conv.toByte] ++ restZ := by
        simpa [List.append_assoc] using hDropSpec
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo fmtAddr fmtDq allFmtZ ∗ ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗
          (ptsToU32 (ab 0 + 268#64) .full 0#32 ∗ F)) ?_
      refine core_parse_states_any_ok hNotPct hSyn hFmtLen (by omega)
        (fun i hi => fmtSlice_getElem_at hDropL hi (by simp [offL, offP, offW, offF]; omega))
        (fmtSlice_getElem_at hDropC (by simp : 0 < ([s.conv.toByte] : List (BitVec 8)).length)
          (by simp [offL, offP, offW, offF]; omega)) ?_
      -- 6. `b88 → b387 → b380` (`f = 0` returns 0 immediately!)
      prog_steps_block
      exact core_exit_zero_any_ok (Entails.trans (by sep_perm) hRet0)
    have hPLtSyn : match s.prec with | .fixed p => p < 2 ^ 31 | _ => True := by
      unfold FmtSpecSyntaxValid at hSyn
      cases hc : s.conv with
      | percent => exact absurd hc hNotPct
      | _ => rw [hc] at hSyn; exact hSyn.2.2
    cases hp : s.prec with
    | star =>
      have hP2 : s.prec.toBytes.length = 2 := by simp [hp, FmtPrec.toBytes]
      have hOffL : offL = offP + 2 := by simp [offL, hP2]
      have hOffPLt : offP + 2 < allFmtZ.length := by dsimp only [offP, offW, offF]; omega
      have hDot : allFmtZ[offP]'(by omega) = 0x2e#8 := by
        have h0 := fmtSlice_getElem_at (idx := offP) hDropP (by omega : 0 < s.prec.toBytes.length)
          (by simp only [offP, offW, offF, List.length_append, List.length_singleton]; omega)
        simpa [hp, FmtPrec.toBytes] using h0
      have hStar : allFmtZ[offP + 1]'(by omega) = 0x2a#8 := by
        have h1 := fmtSlice_getElem_at (idx := offP + 1) hDropP (by omega : 1 < s.prec.toBytes.length)
          (by simp only [offP, offW, offF, List.length_append, List.length_singleton]; omega)
        simpa [hp, FmtPrec.toBytes] using h1
      refine core_pass1_star_prec_ok hFmtLen hAfterPrecProps.1
        hOffPLt hDot hStar (by simpa [hOffL] using hStopP) ?_
      rw [← hOffL]; exact hAfterPrec true 0#32
    | none =>
      refine core_parse_fixed_prec_any_ok (prec := .none) (fun h => by cases h) trivial hFmtLen
        ⟨hAfterPrecProps.1, hAfterPrecProps.2.1⟩ (by simp [FmtPrec.toBytes]; omega)
        (fun i hi => by simp [FmtPrec.toBytes] at hi)
        (by simpa [offL, hp, FmtPrec.toBytes] using hStopP) ?_
      simpa [offL, hp, FmtPrec.toBytes] using hAfterPrec false 0xffffffff#32
    | fixed p =>
      rw [hp] at hPLtSyn
      have hPLen : (FmtPrec.fixed p).toBytes.length = s.prec.toBytes.length := by rw [hp]
      have hPRange : offP + (FmtPrec.fixed p).toBytes.length < allFmtZ.length := by
        dsimp only [offP, offW, offF]; omega
      refine core_parse_fixed_prec_any_ok (prec := .fixed p) (fun h => by cases h) hPLtSyn hFmtLen
        ⟨hAfterPrecProps.1, hAfterPrecProps.2.1⟩ hPRange
        (fun i hi => by
          have hi' : i < s.prec.toBytes.length := by omega
          have h1 := fmtSlice_getElem_at (idx := offP + i) hDropP hi'
            (by simp only [offP, offW, offF, List.length_append, List.length_singleton]; omega)
          simpa [hp] using h1)
        (by simpa [offL, hp] using hStopP) ?_
      simpa [offL, hp] using hAfterPrec true (BitVec.ofNat 32 p)
  have hWLtSyn : match s.width with | .fixed w => w < 2 ^ 31 | _ => True := by
    unfold FmtSpecSyntaxValid at hSyn
    cases hc : s.conv with
    | percent => exact absurd hc hNotPct
    | _ => rw [hc] at hSyn; exact hSyn.2.1
  cases hw : s.width with
  | star =>
    have hW1 : s.width.toBytes.length = 1 := by simp [hw, FmtWidth.toBytes]
    have hOffP : offP = offW + 1 := by simp [offP, hW1]
    have hbAF : bAfterFlags = 0x2a#8 := by simp [bAfterFlags, afterFlags, hw, FmtWidth.toBytes]
    rw [hbAF]
    refine core_pass1_star_width_ok hFmtLen hAfterWidthProps.1
      (by omega) (by simpa [hOffP] using hStopW) ?_
    rw [← hOffP]; exact hAfterWidth 0
  | none =>
    have hbAF : bAfterFlags = bAfterWidth := by simp [bAfterFlags, bAfterWidth, afterFlags, afterWidth, hw, FmtWidth.toBytes]
    refine core_parse_fixed_width_any_ok (width := .none) (fun h => by cases h) trivial hFmtLen
      hAfterWidthProps (by simp [FmtWidth.toBytes]; omega)
      (fun i hi => by simp [FmtWidth.toBytes] at hi)
      (by simpa [offP, hw, FmtWidth.toBytes] using hStopW) (by simp [FmtWidth.toBytes, hbAF]) ?_
    simpa [offP, hw, FmtWidth.toBytes] using hAfterWidth 0
  | fixed w =>
    rw [hw] at hWLtSyn
    have hWLen : (FmtWidth.fixed w).toBytes.length = s.width.toBytes.length := by rw [hw]
    have hWRange : offW + (FmtWidth.fixed w).toBytes.length < allFmtZ.length := by
      dsimp only [offW, offF]; omega
    have hFirstW : match (FmtWidth.fixed w).toBytes with | [] => bAfterFlags = bAfterWidth | b :: _ => bAfterFlags = b := by
      cases hw' : (FmtWidth.fixed w).toBytes with
      | nil => simp [bAfterFlags, bAfterWidth, afterFlags, afterWidth, hw, hw']
      | cons b bs => simp [bAfterFlags, afterFlags, hw, hw']
    refine core_parse_fixed_width_any_ok (width := .fixed w) (fun h => by cases h) hWLtSyn hFmtLen
      hAfterWidthProps hWRange
      (fun i hi => by
        have hi' : i < s.width.toBytes.length := by omega
        have h1 := fmtSlice_getElem_at (idx := offW + i) hDropW hi'
          (by simp only [offW, offF, List.length_append, List.length_singleton]; omega)
        simpa [hw] using h1)
      (by simpa [offP, hw] using hStopW) hFirstW ?_
    simpa [offP, hw] using hAfterWidth w

/-- Pass-1 main loop `bLoop → bRet [0#64]` by strong induction on `items.length`. -/
private theorem core_pass1_loop_ok {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {fmtAddr apAddr nlArgAddr nlTypeAddr fp : BitVec 64} {fmtDq : Dfrac} {v8 : BitVec 128}
    {allFmtZ : List (BitVec 8)} {F : SepProp}
    (hFmtLen : allFmtZ.length ≤ 2 ^ 64)
    (hAllLt : allFmtZ.length ≤ 2 ^ 31)
    (hRet0 : (CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗
        ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗ F) ⊢ post [Val.int .w64 0#64]) :
    ∀ (n : Nat) (items : List FmtItem), items.length ≤ n →
      ∀ (cnt off l : Nat),
        FmtItemsSyntaxValid items →
        allFmtZ.drop off = fmtItemsFmtBytesZ items →
        cnt + l ≤ off →
        (CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗
          ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗ F) ⊢
          CoreAnyWpBlk onExit ext ab post bLoop
            (coreLoopArgs cnt 0#64 (fmtAddr + BitVec.ofNat 64 off) l fp v8) := by
  intro n
  induction n with
  | zero =>
    intro items hLen cnt off l _ hDrop hCntLe
    have hNil : items = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hNil
    have hOff : off < allFmtZ.length := by
      have := congrArg List.length hDrop; simp [fmtItemsFmtBytesZ] at this; omega
    have hNul : allFmtZ[off]'hOff = 0#8 := by
      have hD : allFmtZ.drop off = [] ++ [0#8] ++ [] := by simpa [fmtItemsFmtBytesZ, fmtItemsFmtBytes] using hDrop
      exact fmtSlice_getElem_at hD (by decide : 0 < ([0#8] : List (BitVec 8)).length) (by simp)
    exact core_exit_at_nul_any_ok (fAddr := 0#64) (by omega) hOff hFmtLen hNul
      (by simp only [↓reduceIte]; exact hRet0)
  | succ n ih =>
    intro items hLen cnt off l hSyn hDrop hCntLe
    have hP := peelLitPctRun_props items hSyn
    rcases hRun : peelLitPctRun items with ⟨litBs, pctCount, rest⟩
    rw [hRun] at hP
    obtain ⟨_, hFmtZ, _, _, hSynRest, _, hLenDec, hZeroRest, _⟩ := hP
    have hOffDrop : allFmtZ.drop off = litBs ++ List.replicate (2 * pctCount) 0x25#8 ++ fmtItemsFmtBytesZ rest := by
      rw [hDrop, hFmtZ]
    have hDropLen := congrArg List.length hOffDrop
    simp only [List.length_drop, List.length_append, List.length_replicate,
      fmtItemsFmtBytesZ, List.length_singleton] at hDropLen
    have hOffEnd : off + litBs.length + 2 * pctCount < allFmtZ.length := by omega
    by_cases hEmpty : litBs.length + pctCount = 0
    · have hLitNil : litBs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hPct0 : pctCount = 0 := by omega
      subst hLitNil; subst hPct0
      have hZR := hZeroRest rfl
      rcases hZR with rfl | ⟨s, tail, rfl, hNotPct⟩
      · have hNul : allFmtZ[off]'hOffEnd = 0#8 := by
          have hD : allFmtZ.drop off = [] ++ [0#8] ++ [] := by
            simpa [fmtItemsFmtBytesZ, fmtItemsFmtBytes] using hOffDrop
          exact fmtSlice_getElem_at hD (by decide : 0 < ([0#8] : List (BitVec 8)).length) (by simp)
        exact core_exit_at_nul_any_ok (fAddr := 0#64) (by omega) hOffEnd hFmtLen hNul
          (by simp only [↓reduceIte]; exact hRet0)
      · have hSynS : FmtSpecSyntaxValid s := hSynRest (.spec s) (by simp)
        have hDropS : allFmtZ.drop off = s.toBytes ++ fmtItemsFmtBytesZ tail := by
          simpa [fmtItemsFmtBytesZ, fmtItemsFmtBytes, FmtItem.toFmtBytes, List.append_assoc] using hOffDrop
        refine Entails.trans (by sep_perm : _ ⊢
          ptsTo fmtAddr fmtDq allFmtZ ∗
            (CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ∗
             ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗ F)) ?_
        refine core_scan_peelLitPctRun_any_ok hRun hSyn hDrop (Or.inr (by simp))
          (by omega) (by omega) hFmtLen ?_
        prog_steps_block
        prog_steps_block
        simp only [List.length_nil, Nat.add_zero, Nat.mul_zero]
        unfold CoreFrameLoop CoreFrameStatic
        refine Entails.trans (by sep_perm : _ ⊢
          ptsTo fmtAddr fmtDq allFmtZ ∗ ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
            ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗
            (⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
             ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
             ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
             ptsToU64 (ab 0 + 256#64) .full apAddr ∗
             CoreFrameDead ab nlArgAddr nlTypeAddr ∗
             ptsToUninit (ab 0 + 104#64) 4 ∗
             ptsToUninit (ab 0 + 360#64) 24 ∗
             ptsToUninit (ab 0 + 384#64) 8 ∗ F)) ?_
        refine core_pass1_spec_ok hNotPct hSynS hFmtLen hDropS ?_
        refine Entails.trans ?_ hRet0
        unfold CoreFrameLoop CoreFrameStatic; sep_perm
    · have hPos : 0 < litBs.length + pctCount := by omega
      have hDec : rest.length < items.length := hLenDec hPos
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo fmtAddr fmtDq allFmtZ ∗
          (CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ∗
           ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗ F)) ?_
      refine core_scan_peelLitPctRun_any_ok hRun hSyn hDrop (Or.inl hPos)
        (by omega) (by omega) hFmtLen ?_
      have hLRunNz : (BitVec.truncate 32 (BitVec.ofNat 64 (litBs.length + pctCount)) != 0#32) = true := by
        have hne : BitVec.truncate 32 (BitVec.ofNat 64 (litBs.length + pctCount)) ≠ 0#32 := by
          intro h
          have ht := congrArg BitVec.toNat h
          simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht
          omega
        exact bne_iff_ne.2 hne
      prog_steps_block
      prog_steps_block
      rw [hLRunNz, ite_eq_left_iff.2 (fun h => absurd rfl h)]
      have hDropRest : allFmtZ.drop (off + litBs.length + 2 * pctCount) = fmtItemsFmtBytesZ rest := by
        have h1 := congrArg (List.drop (litBs.length + 2 * pctCount)) hOffDrop
        rw [List.drop_drop] at h1
        have hAdd : off + (litBs.length + 2 * pctCount) = off + litBs.length + 2 * pctCount := by omega
        rw [hAdd] at h1
        have hLenP : (litBs ++ List.replicate (2 * pctCount) 0x25#8).length = litBs.length + 2 * pctCount := by
          simp
        rw [List.drop_left' hLenP] at h1
        exact h1
      refine Entails.trans (by sep_perm : _ ⊢
        CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq allFmtZ ∗
          ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗ F) ?_
      exact ih rest (by omega) (cnt + l) (off + litBs.length + 2 * pctCount) (litBs.length + pctCount)
        hSynRest hDropRest (by omega)

/-- Complete AAPCS64 Pass-1 (`f = 0`) dry-run verification of `zigPrintfCoreAtom`. -/
public theorem zig_printf_core_pass1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigPrintfCoreAtom pl)
    (hTab : ctx ⊢ RODataAtomLoaded zigPrintfCoreTabAtom pl)
    (hRodata : ctx ⊢ printfCoreRodataMem (printfCoreSymAddr pl))
    (hVen : ∀ off, pl.veneerAt zigPrintfCoreAtom.id off = none)
    (fmtAddr apAddr nlArgAddr nlTypeAddr : BitVec 64)
    (fmtDq : Dfrac) (items : List FmtItem) :
    AbiCallOk onExit (pl.atomAddr zigPrintfCoreAtom.id) ctx
      (zigPrintfCorePass1Spec fmtAddr apAddr nlArgAddr nlTypeAddr fmtDq items) .sysv := by
  let ext := printfCorePass1EnvCtx (printfCoreSymAddr pl)
  have hLinked : Arm64ProgLinked onExit ctx printfCoreProg ext printfCoreStackOf .sysv :=
    arm64ProgLinked_printfCorePass1 hCode hTab hVen
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun
      | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4] =>
        ⌜x0 = 0#64 ∧ x1 = fmtAddr ∧ x2 = apAddr ∧ x3 = nlArgAddr ∧ x4 = nlTypeAddr ∧
          FmtItemsSyntaxValid items ∧
          fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
          (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
        ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items)
      | _ => ⌜False⌝
    post := fun
      | [.int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _], [.int .w64 r0] =>
        ⌜r0 = 0#64⌝ ∗ ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items)
      | _, _ => ⌜False⌝
  }
  have hV4Ok : AbiCallOk onExit (ext.symAddr symPrintfCore) ctx
      (V4CallSpec.toAbiSpec (aapcs64CallConv 5 1 0 0 false) (printfCoreStackOf symPrintfCore) v4Spec) .sysv := by
    refine abiCallOk_of_wpProgCall_ctx (P := printfCoreProg) (ext := ext) (tp := 0#64)
      (stackOf := printfCoreStackOf) (sym := symPrintfCore) (ccId := 0)
      (cc := aapcs64CallConv 5 1 0 0 false) (spec := v4Spec) hLinked rfl rfl ?_
    intro args
    dsimp only [v4Spec]
    split
    · next x0 x1 x2 x3 x4 =>
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜x0 = 0#64 ∧ x1 = fmtAddr ∧ x2 = apAddr ∧ x3 = nlArgAddr ∧ x4 = nlTypeAddr ∧
          FmtItemsSyntaxValid items ∧
          fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧
          (fmtItemsFmtBytes items).length < 2 ^ 31⌝ ∗
        (ctx ∗ ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items))) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4, hSyn, hVa, hLenLt⟩ => ?_
      rw [hx0, hx1, hx2, hx3, hx4]
      refine Entails.trans (sepConj_mono hRodata (Entails.refl _)) ?_
      prog_inline
      intro ab _hab
      have hAllocaEq : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep zigPrintfCore_l2.allocas ab =
          allocaRes zigPrintfCore_l2.allocas ab := rfl
      rw [hAllocaEq]
      dsimp only [wpFnTerm]
      have hEntryId : zigPrintfCore_l2.entry = bEntry := rfl
      rw [hEntryId]
      refine Entails.trans (by sep_perm : _ ⊢
        printfCoreRodataMem (printfCoreSymAddr pl) ∗ allocaRes zigPrintfCore_l2.allocas ab ∗
          ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items)) ?_
      refine core_entry_any_ok (ext := ext) (fAddr := 0#64) (fmtAddr := fmtAddr)
        (apAddr := apAddr) (nlArgAddr := nlArgAddr) (nlTypeAddr := nlTypeAddr) ?_
      have hFmtLen : (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 := by omega
      have hAllLt : (fmtItemsFmtBytesZ items).length ≤ 2 ^ 31 := by
        simp only [fmtItemsFmtBytesZ, List.length_append, List.length_singleton]; omega
      have hFmtOff0 : fmtAddr + BitVec.ofNat 64 0 = fmtAddr := by simp
      rw [← hFmtOff0]
      have hRodStates : printfCoreRodataMem (printfCoreSymAddr pl) ⊢
          ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes := by
        unfold printfCoreRodataMem; sep_perm
      refine Entails.trans (by sep_perm : _ ⊢
        CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
          printfCoreRodataMem (printfCoreSymAddr pl)) ?_
      refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hRodStates)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗
          ptsTo (ext.symAddr symStates) .discarded zigStatesAtom.bytes ∗ emp) ?_
      refine core_pass1_loop_ok hFmtLen hAllLt ?_ items.length items (Nat.le_refl _) 0 0 0 hSyn
        (by simp [fmtItemsFmtBytesZ]) (Nat.le_refl _)
      have hReclaim := coreFrame_reclaim ab apAddr nlArgAddr nlTypeAddr
      refine Entails.trans (by sep_perm : _ ⊢
        CoreFrameLoop ab apAddr nlArgAddr nlTypeAddr ∗ ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items)) ?_
      refine Entails.trans (sepConj_mono hReclaim (Entails.refl _))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      rw [hFmtOff0]
      exact sepConj_mono (Entails.refl _) (pure_sepConj_intro_left rfl (Entails.refl _))
    · exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ ctx) (pure_sepConj_elim_left fun h => False.elim h)
  exact AbiCallOk.conseq (Nat.le_refl _)
    (fun rb => by dsimp only [V4CallSpec.toAbiSpec, v4Spec, zigPrintfCorePass1Spec, readCallConvArgs]; exact Entails.refl _)
    (fun rb rb' => by dsimp only [V4CallSpec.toAbiSpec, v4Spec, zigPrintfCorePass1Spec, readCallConvArgs, readCallConvRets]; exact Entails.refl _)
    hV4Ok

end VerifiedLibraries.Musl.Snprintf.Zig
