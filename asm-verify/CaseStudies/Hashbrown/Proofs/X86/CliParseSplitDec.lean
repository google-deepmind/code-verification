/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.CliParseLeaf

import CaseStudies.Hashbrown.Generated.X86.HbCliLeafCerts
import CaseStudies.Hashbrown.Generated.X86.HbCliRet2Certs
import ProofLib.X86.Program.Link
import ProofLib.X86.Program.Tiers
import ProofLib.X86.Sep.Tactics
import ProofLib.Core.V5.MidProg.Rules
import ProofLib.Core.V5.MidProg.Tactics

/-!
# ProofLib V5 Proofs of `split_once_space` and `parse_decimal_u64`

Proves the remaining two task-local CLI leaf parsers against the shared pure models:
1. `hashbrown_cli::split_once_space` (`cliSplitOnceSpace_fnSpecAt`, 32-byte `sret`),
2. `hashbrown_cli::parse_decimal_u64` (`cliParseDecimalU64_fnSpecAt`, `ccSysv6Ret2`).
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open AtomSep (Dfrac)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering
open CaseStudies.Hashbrown.Generated.X86.HbCliLeafCerts
open CaseStudies.Hashbrown.Generated.X86.HbCliRet2Certs
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

local macro "norm_l2_alias" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, L2.Fact.stepOp,
    L2.opMapVars, List.map, List.length_nil, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte])

/-! ## 1. Pure Helpers -/

private theorem splitFirstByte_drop_step {sep : BitVec 8} {bs : List (BitVec 8)} {i : Nat}
    (hi : i < bs.length) (hNoPre : ∀ j, (hj : j < i) → bs[j] ≠ sep) :
    (bs[i] = sep → splitFirstByte sep bs = some (bs.take i, bs.drop (i + 1))) ∧
    (bs[i] ≠ sep → (∀ j, (hj : j < i + 1) → bs[j] ≠ sep)) := by
  constructor
  · intro hEq
    induction bs generalizing i with
    | nil => simp at hi
    | cons b rest ih =>
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hEq
        simp [splitFirstByte, hEq]
      | succ i' =>
        have hbNe : b ≠ sep := hNoPre 0 (Nat.zero_lt_succ _)
        have hbf : (b == sep) = false := beq_eq_false_iff_ne.mpr hbNe
        simp only [splitFirstByte, hbf, Bool.false_eq_true, ↓reduceIte]
        have hRec := ih (i := i') (by simp at hi; omega)
          (fun j hj => hNoPre (j + 1) (Nat.succ_lt_succ hj)) (by simpa using hEq)
        simp [hRec]
  · intro hNe j hj
    by_cases hji : j < i
    · exact hNoPre j hji
    · have : j = i := by omega
      subst this; exact hNe

private theorem splitFirstByte_none_of_all_ne {sep : BitVec 8} {bs : List (BitVec 8)}
    (hAll : ∀ j, (hj : j < bs.length) → bs[j] ≠ sep) :
    splitFirstByte sep bs = none := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    have hbNe : b ≠ sep := hAll 0 (by simp)
    have hbf : (b == sep) = false := beq_eq_false_iff_ne.mpr hbNe
    simp only [splitFirstByte, hbf, Bool.false_eq_true, ↓reduceIte]
    rw [ih (fun j hj => hAll (j + 1) (Nat.succ_lt_succ hj))]; rfl

private theorem bv64_not_add_eq_sub_sub_one {i len : Nat} (hi : i < len) (hlen : len < 2 ^ 64) :
    ~~~(BitVec.ofNat 64 i) + BitVec.ofNat 64 len = BitVec.ofNat 64 (len - (i + 1)) := by
  have hAlg : ~~~(BitVec.ofNat 64 i) + BitVec.ofNat 64 len =
      BitVec.ofNat 64 len - BitVec.ofNat 64 i - 1#64 := by bv_omega
  rw [hAlg]
  apply BitVec.eq_of_toNat_eq
  have hiMod : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlenMod : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  have hSub1 : (BitVec.ofNat 64 len - BitVec.ofNat 64 i).toNat = len - i := by
    rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, hiMod, hlenMod]; omega), hiMod, hlenMod]
  rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, hSub1, show (1#64).toNat = 1 by decide]; omega),
      hSub1, show (1#64).toNat = 1 by decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem x86_ascii_digit_check (b : BitVec 8) :
    (b + 0xd0#8).ule 9#8 = true ↔ (0x30#8 ≤ b ∧ b ≤ 0x39#8) := by
  simp only [BitVec.ule, BitVec.le_def, BitVec.toNat_add, decide_eq_true_eq]
  change (b.toNat + 208) % 256 ≤ 9 ↔ 48 ≤ b.toNat ∧ b.toNat ≤ 57
  have := b.isLt
  omega

private theorem x86_ascii_digit_val {b : BitVec 8} (h : 0x30#8 ≤ b ∧ b ≤ 0x39#8) :
    ((b + 0xd0#8).zeroExtend 64).toNat = b.toNat - 0x30 := by
  bv_omega

private theorem bv8_ult_9_eq_false_of_ule {x : BitVec 8} (h : x.ule 9#8 = true) :
    (9#8).ult x = false := by
  simp only [BitVec.ule, BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
  omega

private theorem bv8_ult_9_eq_true_of_ule_false {x : BitVec 8} (h : x.ule 9#8 = false) :
    (9#8).ult x = true := by
  simp only [BitVec.ule, BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
  omega

private theorem bvInsertBits_0_8_zext_truncate8 (b1 b2 : BitVec 8) :
    (bvInsertBits 0 8 (BitVec.zeroExtend 64 b1) (BitVec.zeroExtend 64 b2)).truncate 8 = b2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hMask : (255#8)[i] = true := by revert i hi; decide
  simp [bvInsertBits, BitVec.truncate, hi, hMask]

private theorem mulhU_10_bne_zero_iff {acc : Nat} (hAcc : acc < 2 ^ 64) :
    (evalBinOp BinOp.mulhU W.w64 (BitVec.ofNat 64 acc) 10#64 != 0#64) = true ↔ 2 ^ 64 ≤ acc * 10 := by
  have hAccMod : (BitVec.ofNat 64 acc).toNat = acc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAcc]
  have h10 : (10#64).toNat = 10 := by decide
  have hDivLt : (acc * 10) / 2 ^ 64 < 2 ^ 64 := by omega
  simp only [evalBinOp, W.bits, hAccMod, h10, bne_iff_ne]
  constructor
  · intro hNe
    by_cases hGe : 2 ^ 64 ≤ acc * 10
    · exact hGe
    · exfalso; apply hNe
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDivLt, show (0#64).toNat = 0 by decide]
      omega
  · intro hGe hEq
    have := congrArg BitVec.toNat hEq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDivLt, show (0#64).toNat = 0 by decide] at this
    omega

private theorem foldlM_decimal_step (acc : Nat) (b : BitVec 8) (rest : List (BitVec 8)) :
    (b :: rest).foldlM (init := acc)
      (fun a x => if (0x30#8 ≤ x && x ≤ 0x39#8) = true then some (a * 10 + (x.toNat - 0x30)) else none) =
    if 0x30#8 ≤ b ∧ b ≤ 0x39#8 then
      rest.foldlM (init := acc * 10 + (b.toNat - 0x30))
        (fun a x => if (0x30#8 ≤ x && x ≤ 0x39#8) = true then some (a * 10 + (x.toNat - 0x30)) else none)
    else none := by
  simp only [List.foldlM_cons]
  by_cases h : 0x30#8 ≤ b ∧ b ≤ 0x39#8
  · simp [h]
  · have hF : (decide (0x30#8 ≤ b) && decide (b ≤ 0x39#8)) = false := by
      by_cases h1 : 0x30#8 ≤ b <;> by_cases h2 : b ≤ 0x39#8 <;> simp_all
    simp [h, hF]

private theorem foldlM_decimal_mono (acc : Nat) (rest : List (BitVec 8)) {n : Nat}
    (h : rest.foldlM (init := acc)
      (fun a x => if (0x30#8 ≤ x && x ≤ 0x39#8) = true then some (a * 10 + (x.toNat - 0x30)) else none) = some n) :
    acc ≤ n := by
  induction rest generalizing acc with
  | nil => simp at h; omega
  | cons b bs ih =>
    rw [foldlM_decimal_step] at h
    split at h
    · have := ih _ h; omega
    · cases h

private theorem parseDecimalU64_of_drop_eq {bs : List (BitVec 8)} {i acc : Nat}
    (hNe : bs ≠ [])
    (hPre : (bs.take i).foldlM (init := 0)
      (fun a x => if (0x30#8 ≤ x && x ≤ 0x39#8) = true then some (a * 10 + (x.toNat - 0x30)) else none) = some acc) :
    AsmCore.parseDecimalU64 bs =
    match (bs.drop i).foldlM (init := acc)
      (fun a x => if (0x30#8 ≤ x && x ≤ 0x39#8) = true then some (a * 10 + (x.toNat - 0x30)) else none) with
    | some n => if n < 2 ^ 64 then some (BitVec.ofNat 64 n) else none
    | none => none := by
  have hEmp : bs.isEmpty = false := by cases bs with | nil => exact absurd rfl hNe | cons _ _ => rfl
  unfold AsmCore.parseDecimalU64 AsmCore.parseDecimalUInt AsmCore.parseDecimalNat
  simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
  have hFold : bs.foldlM (init := 0)
      (fun a x => if (0x30#8 ≤ x && x ≤ 0x39#8) = true then some (a * 10 + (x.toNat - 0x30)) else none) =
    (bs.drop i).foldlM (init := acc)
      (fun a x => if (0x30#8 ≤ x && x ≤ 0x39#8) = true then some (a * 10 + (x.toNat - 0x30)) else none) := by
    calc bs.foldlM (init := 0)
          (fun a x => if (0x30#8 ≤ x && x ≤ 0x39#8) = true then some (a * 10 + (x.toNat - 0x30)) else none)
        = (bs.take i ++ bs.drop i).foldlM (init := 0)
          (fun a x => if (0x30#8 ≤ x && x ≤ 0x39#8) = true then some (a * 10 + (x.toNat - 0x30)) else none) := by
          rw [List.take_append_drop]
      _ = (bs.drop i).foldlM (init := acc)
          (fun a x => if (0x30#8 ≤ x && x ≤ 0x39#8) = true then some (a * 10 + (x.toNat - 0x30)) else none) := by
          rw [List.foldlM_append, hPre]; rfl
  rw [hFold]
  cases (bs.drop i).foldlM (init := acc)
      (fun a x => if (0x30#8 ≤ x && x ≤ 0x39#8) = true then some (a * 10 + (x.toNat - 0x30)) else none) <;>
    rfl

private theorem sepExists2_intro_pure {α β : Type} {P R : X86.SepProp} {Q : α → β → Prop}
    (a : α) (b : β) (hQ : Q a b) (hR : P ⊢ R) : P ⊢ ∃ₛ x y, ⌜Q x y⌝ ∗ R :=
  X86.Entails.trans
    (X86.Entails.trans (X86.pure_sepConj_intro_left hQ hR)
      (X86.sepExists_intro (fun y => ⌜Q a y⌝ ∗ R) b))
    (X86.sepExists_intro (fun x => ∃ₛ y, ⌜Q x y⌝ ∗ R) a)

private theorem ptsToUninit32_split_8_24 (pout : BitVec 64) :
    X86.ptsToUninit pout 32 = (X86.ptsToUninit pout 8 ∗ X86.ptsToUninit (pout + 8#64) 24) := by
  have h := X86.ptsToUninit_add (addr := pout) (n := 8) (m := 24) (by omega)
  simpa using h

private theorem ptsToUninit32_split_8x4 (pout : BitVec 64) :
    X86.ptsToUninit pout 32 =
      (X86.ptsToUninit pout 8 ∗
        X86.ptsToUninit (pout + 8#64) 8 ∗
        X86.ptsToUninit (pout + 16#64) 8 ∗
        X86.ptsToUninit (pout + 24#64) 8) := by
  have h1 := X86.ptsToUninit_add (addr := pout) (n := 8) (m := 24) (by omega)
  have h2 := X86.ptsToUninit_add (addr := pout + 8#64) (n := 8) (m := 16) (by omega)
  have h3 := X86.ptsToUninit_add (addr := pout + 16#64) (n := 8) (m := 8) (by omega)
  have ha16 : pout + 8#64 + 8#64 = pout + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha24 : pout + 16#64 + 8#64 = pout + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha16] at h2; rw [ha24] at h3
  rw [show (32 : Nat) = 8 + 24 from rfl, h1, show (24 : Nat) = 8 + 16 from rfl, h2,
      show (16 : Nat) = 8 + 8 from rfl, h3]

private theorem cliSplitOnceSpace_loop
    (Prog : MidProg) (ext : x86V4Arch.EnvCtx) (cfg : x86V4Arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (pout pbs len : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : len.toNat = bs.length) (hLenLt : bs.length < 2 ^ 64) :
    ∀ (rem : Nat) (i : Nat),
      rem = bs.length - i → (hi : i < bs.length) →
      (∀ j, (hj : j < i) → bs[j]'(Nat.lt_trans hj hi) ≠ 0x20#8) →
      (X86.ptsToUninit pout 32 ∗ X86.ptsTo pbs dq bs) ⊢
      wpBlockTerm (progArch x86V4Arch .erased Prog ext cfg onExit) .erased ext cfg
        rNvCsbrTBXTtLVdp_13hashbrown_cli16split_once_spaceCert.toMidFn.fn ab
        (fun rets =>
          ⌜rets = [.int .w64 pout]⌝ ∗
          splitOnceSretOwn pout pbs (splitFirstByte 0x20#8 bs) ∗
          X86.ptsTo pbs dq bs)
        (fun rets =>
          ⌜rets = [.int .w64 pout]⌝ ∗
          splitOnceSretOwn pout pbs (splitFirstByte 0x20#8 bs) ∗
          X86.ptsTo pbs dq bs)
        onExit 2
        [.int .w64 pout, .int .w64 (BitVec.ofNat 64 i), .int .w64 len, .int .w64 pbs] := by
  intro rem
  induction rem with
  | zero => intro i hrem hi _; omega
  | succ rem' ih =>
    intro i hrem hi hNoPre
    prog_steps_block
    norm_l2_alias
    prog_steps_block
    by_cases hSp : bs[i] = 0x20#8
    · have hSplitEq : splitFirstByte 0x20#8 bs = some (bs.take i, bs.drop (i + 1)) :=
        (splitFirstByte_drop_step hi hNoPre).1 hSp
      have hTakeLen : (bs.take i).length = i := by rw [List.length_take]; omega
      have hDropLen : (bs.drop (i + 1)).length = bs.length - (i + 1) := List.length_drop
      have hLenBv : len = BitVec.ofNat 64 bs.length :=
        BitVec.eq_of_toNat_eq (by rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt])
      have hUleT : (BitVec.ofNat 64 i).ule len = true := by
        have hMod : (BitVec.ofNat 64 i).toNat = i := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [BitVec.ule, decide_eq_true_eq, hlen, hMod]; omega
      have hNeF : (BitVec.ofNat 64 i == len) = false := by
        refine beq_eq_false_iff_ne.mpr fun h => ?_
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlen] at this; omega
      have hNextOff : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq
        have hMod : (BitVec.ofNat 64 i).toNat = i := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [BitVec.toNat_add, hMod, show (1#64).toNat = 1 by decide,
            Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hRemLen : ~~~(BitVec.ofNat 64 i) + len = BitVec.ofNat 64 (bs.length - (i + 1)) := by
        rw [hLenBv]; exact bv64_not_add_eq_sub_sub_one hi hLenLt
      simp only [hSp, beq_self_eq_true, ↓reduceIte]
      prog_steps_block
      simp only [hUleT, hNeF, ↓reduceIte]
      prog_steps_block
      rw [ptsToUninit32_split_8x4 pout]
      prog_steps_block
      norm_l2_alias
      rw [hSplitEq]
      dsimp only [splitOnceSretOwn, X86.ptsToU64]
      rw [hTakeLen, hDropLen]
      have hPtr2 : pbs + BitVec.ofNat 64 i + 1#64 = pbs + BitVec.ofNat 64 (i + 1) := by
        rw [BitVec.add_assoc, hNextOff]
      rw [hPtr2, hRemLen]
      exact X86.pure_sepConj_intro_left trivial (by sep_perm)
    · have hSpF : (bs[i] == 0x20#8) = false := beq_eq_false_iff_ne.mpr hSp
      have hNoPre' : ∀ j, (hj : j < i + 1) → bs[j] ≠ 0x20#8 :=
        (splitFirstByte_drop_step hi hNoPre).2 hSp
      have hNextBv : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq
        have hMod : (BitVec.ofNat 64 i).toNat = i := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [BitVec.toNat_add, hMod, show (1#64).toNat = 1 by decide,
            Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [hSpF, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      by_cases hEnd : i + 1 = bs.length
      · have hEqLen : BitVec.ofNat 64 i + 1#64 = len := by
          rw [hNextBv]
          exact BitVec.eq_of_toNat_eq (by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlen, hEnd])
        have hNone : splitFirstByte 0x20#8 bs = none :=
          splitFirstByte_none_of_all_ne fun j hj => hNoPre' j (by omega)
        simp only [evalCmpPred, L2.cmpPredInvert, hEqLen, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte]
        rw [ptsToUninit32_split_8_24 pout]
        prog_steps_block
        rw [hNone]
        dsimp only [splitOnceSretOwn, X86.ptsToU64]
        exact X86.pure_sepConj_intro_left rfl (by sep_perm)
      · have hNeLen : (len != BitVec.ofNat 64 i + 1#64) = true := by
          refine bne_iff_ne.mpr fun h => hEnd ?_
          rw [hNextBv] at h
          have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlen] at this; omega
        simp only [evalCmpPred, L2.cmpPredInvert, hNeLen, ↓reduceIte]
        rw [hNextBv]
        exact ih (i + 1) (by omega) (by omega) hNoPre'

private theorem cliParseDecimalU64_loop
    (Prog : MidProg) (ext : x86V4Arch.EnvCtx) (cfg : x86V4Arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (pbs len : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : len.toNat = bs.length) (_hLenLt : bs.length < 2 ^ 64) (hNe : bs ≠ []) :
    ∀ (rem : Nat) (i : Nat) (acc : Nat),
      rem = bs.length - i → i ≤ bs.length → acc < 2 ^ 64 →
      (bs.take i).foldlM (init := 0)
        (fun a x => if (0x30#8 ≤ x && x ≤ 0x39#8) = true then some (a * 10 + (x.toNat - 0x30)) else none) =
        some acc →
      X86.ptsTo pbs dq bs ⊢
      wpBlockTerm (progArch x86V4Arch .erased Prog ext cfg onExit) .erased ext cfg
        rNvCsbrTBXTtLVdp_13hashbrown_cli17parse_decimal_u64Cert.toMidFn.fn ab
        (fun rets =>
          ∃ₛ (r0 : BitVec 64) (r1 : Val),
            ⌜rets = [.int .w64 r0, r1] ∧
              match AsmCore.parseDecimalU64 bs with
              | some v => r0 = 1#64 ∧ r1 = .int .w64 v
              | none => r0 = 0#64⌝ ∗
            X86.ptsTo pbs dq bs)
        (fun rets =>
          ∃ₛ (r0 : BitVec 64) (r1 : Val),
            ⌜rets = [.int .w64 r0, r1] ∧
              match AsmCore.parseDecimalU64 bs with
              | some v => r0 = 1#64 ∧ r1 = .int .w64 v
              | none => r0 = 0#64⌝ ∗
            X86.ptsTo pbs dq bs)
        onExit 2
        [.int .w64 (BitVec.ofNat 64 acc), .int .w64 0#64, .int .w64 len,
         .int .w64 pbs, .int .w64 10#64, .int .w64 (BitVec.ofNat 64 i)] := by
  intro rem
  induction rem with
  | zero =>
    intro i acc hrem hi hAccLt hPre
    have hiEq : i = bs.length := by omega
    have hiBv : BitVec.ofNat 64 i = len := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlen, hiEq])
    have hParsed : AsmCore.parseDecimalU64 bs = some (BitVec.ofNat 64 acc) := by
      rw [parseDecimalU64_of_drop_eq hNe hPre, hiEq, List.drop_length]
      simp [hAccLt]
    prog_steps_block
    simp only [hiBv, beq_self_eq_true, ↓reduceIte]
    prog_steps
    norm_l2_alias
    exact sepExists2_intro_pure _ _ ⟨rfl, by rw [hParsed]; exact ⟨rfl, rfl⟩⟩ X86.Entails.rfl
  | succ rem' ih =>
    intro i acc hrem hi hAccLt hPre
    have hiLt : i < bs.length := by omega
    have hiNe : (len == BitVec.ofNat 64 i) = false := by
      refine beq_eq_false_iff_ne.mpr fun h => ?_
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlen] at this; omega
    have hDropEq : bs.drop i = bs[i] :: bs.drop (i + 1) := List.drop_eq_getElem_cons hiLt
    prog_steps_block
    simp only [hiNe, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    norm_l2_alias
    prog_steps_block
    by_cases hDig : 0x30#8 ≤ bs[i] ∧ bs[i] ≤ 0x39#8
    · have hUgtF : (9#8).ult (bs[i] + 208#8) = false :=
        bv8_ult_9_eq_false_of_ule ((x86_ascii_digit_check bs[i]).mpr hDig)
      simp only [evalCmpPred, L2.cmpPredInvert, hUgtF, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      by_cases hMulOvf : 2 ^ 64 ≤ acc * 10
      · have hOvfT : (evalBinOp BinOp.mulhU W.w64 (BitVec.ofNat 64 acc) 10#64 != 0#64) = true :=
          (mulhU_10_bne_zero_iff hAccLt).mpr hMulOvf
        have hNone : AsmCore.parseDecimalU64 bs = none := by
          rw [parseDecimalU64_of_drop_eq hNe hPre, hDropEq, foldlM_decimal_step]
          simp only [hDig]
          cases hF : (bs.drop (i + 1)).foldlM (init := acc * 10 + (bs[i].toNat - 0x30))
              (fun a x => if (0x30#8 ≤ x && x ≤ 0x39#8) = true then some (a * 10 + (x.toNat - 0x30)) else none) with
          | none => rfl
          | some n =>
            have hGe := foldlM_decimal_mono _ _ hF
            have : ¬ n < 2 ^ 64 := by omega
            simp [this]
        simp only [hOvfT, ↓reduceIte]
        prog_steps_block
        norm_l2_alias
        exact sepExists2_intro_pure _ _ ⟨rfl, by rw [hNone]⟩ X86.Entails.rfl
      · have hOvfF : (evalBinOp BinOp.mulhU W.w64 (BitVec.ofNat 64 acc) 10#64 != 0#64) = false := by
          cases h : (evalBinOp BinOp.mulhU W.w64 (BitVec.ofNat 64 acc) 10#64 != 0#64)
          · rfl
          · exact absurd ((mulhU_10_bne_zero_iff hAccLt).mp h) hMulOvf
        simp only [hOvfF, Bool.false_eq_true, ↓reduceIte]
        norm_l2_alias
        prog_steps_block
        norm_l2_alias
        have hMulEq : BitVec.ofNat 64 acc * 10#64 = BitVec.ofNat 64 (acc * 10) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAccLt,
              show (10#64).toNat = 10 by decide, Nat.mod_eq_of_lt (by omega),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hDigEq : BitVec.zeroExtend W.w64.bits
            (BitVec.truncate W.w8.bits (bvInsertBits 0 8 (BitVec.zeroExtend W.w64.bits bs[i])
              (BitVec.zeroExtend W.w64.bits (bs[i] + 208#8)))) =
            BitVec.ofNat 64 (bs[i].toNat - 0x30) := by
          change BitVec.zeroExtend 64
              (BitVec.truncate 8 (bvInsertBits 0 8 (BitVec.zeroExtend 64 bs[i])
                (BitVec.zeroExtend 64 (bs[i] + 208#8)))) = _
          rw [bvInsertBits_0_8_zext_truncate8]
          apply BitVec.eq_of_toNat_eq
          rw [x86_ascii_digit_val hDig, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hDigLt : bs[i].toNat - 0x30 < 2 ^ 64 := by omega
        by_cases hAddOvf : 2 ^ 64 ≤ acc * 10 + (bs[i].toNat - 0x30)
        · have hAddT : evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 (acc * 10))
              (BitVec.ofNat 64 (bs[i].toNat - 0x30)) = true := by
            simp only [evalOvfPred, W.bits, decide_eq_true_eq, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : acc * 10 < 2 ^ 64), Nat.mod_eq_of_lt hDigLt]
            exact hAddOvf
          have hNone : AsmCore.parseDecimalU64 bs = none := by
            rw [parseDecimalU64_of_drop_eq hNe hPre, hDropEq, foldlM_decimal_step]
            simp only [hDig]
            cases hF : (bs.drop (i + 1)).foldlM (init := acc * 10 + (bs[i].toNat - 0x30))
                (fun a x => if (0x30#8 ≤ x && x ≤ 0x39#8) = true then some (a * 10 + (x.toNat - 0x30)) else none) with
            | none => rfl
            | some n =>
              have hGe := foldlM_decimal_mono _ _ hF
              have : ¬ n < 2 ^ 64 := by omega
              simp [this]
          simp only [hMulEq, hDigEq, hAddT, ↓reduceIte]
          prog_steps
          norm_l2_alias
          exact sepExists2_intro_pure _ _ ⟨rfl, by rw [hNone]⟩ X86.Entails.rfl
        · have hAddF : evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 (acc * 10))
              (BitVec.ofNat 64 (bs[i].toNat - 0x30)) = false := by
            simp only [evalOvfPred, W.bits, decide_eq_false_iff_not, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : acc * 10 < 2 ^ 64), Nat.mod_eq_of_lt hDigLt]
            exact hAddOvf
          have hSumBv : BitVec.ofNat 64 (acc * 10) + BitVec.ofNat 64 (bs[i].toNat - 0x30) =
              BitVec.ofNat 64 (acc * 10 + (bs[i].toNat - 0x30)) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : acc * 10 < 2 ^ 64),
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDigLt, Nat.mod_eq_of_lt (by omega),
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hNextI : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
            apply BitVec.eq_of_toNat_eq
            have hMod : (BitVec.ofNat 64 i).toNat = i := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            rw [BitVec.toNat_add, hMod, show (1#64).toNat = 1 by decide,
                Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hPre' : (bs.take (i + 1)).foldlM (init := 0)
              (fun a x => if (0x30#8 ≤ x && x ≤ 0x39#8) = true then some (a * 10 + (x.toNat - 0x30)) else none) =
              some (acc * 10 + (bs[i].toNat - 0x30)) := by
            rw [List.take_succ_eq_append_getElem hiLt, List.foldlM_append, hPre]
            simp only [bind, Option.bind, List.foldlM_cons, List.foldlM_nil, hDig,
              decide_true, Bool.and_self, ↓reduceIte]
            rfl
          simp only [hMulEq, hDigEq, hAddF, Bool.false_eq_true, ↓reduceIte]
          have hGoal := ih (i + 1) (acc * 10 + (bs[i].toNat - 0x30)) (by omega) (by omega) (by omega) hPre'
          rw [← hSumBv, ← hNextI] at hGoal
          exact hGoal
    · have hUgtT : (9#8).ult (bs[i] + 208#8) = true := by
        have hUleF : (bs[i] + 208#8).ule 9#8 = false := by
          cases h : (bs[i] + 208#8).ule 9#8
          · rfl
          · exact absurd ((x86_ascii_digit_check bs[i]).mp h) hDig
        exact bv8_ult_9_eq_true_of_ule_false hUleF
      have hNone : AsmCore.parseDecimalU64 bs = none := by
        rw [parseDecimalU64_of_drop_eq hNe hPre, hDropEq, foldlM_decimal_step]
        simp only [hDig, ↓reduceIte]
      simp only [evalCmpPred, L2.cmpPredInvert, hUgtT, ↓reduceIte]
      prog_steps_block
      norm_l2_alias
      exact sepExists2_intro_pure _ _ ⟨rfl, by rw [hNone]⟩ X86.Entails.rfl

public section

/-! ## 2. `hashbrown_cli::split_once_space` -/

/-- Whole-atom ProofLib V5 proof of `hashbrown_cli::split_once_space` (32-byte `sret`). -/
theorem cliSplitOnceSpace_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (outPtr bsPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hCode : ctx ⊢ CodeAtomLoaded splitOnceSpaceAtom pl)
    (hNoExt : ∀ pc, X86.CpuProgram.externAt? runCfg.prog pc = none) :
    FnSpecAt runCfg (pl.atomAddr splitOnceSpaceAtom.id) ctx
      (cliSplitOnceSpaceFnSpec outPtr bsPtr dq bs tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun _ => pl.atomAddr splitOnceSpaceAtom.id
      calls := fun _ _ _ => False, callsInd := fun _ _ _ => False
      ctx := ctx, ctxPers := inferInstance, stackOf := fun _ => 2048, tls := tls }
  let Prog : MidProg :=
    MidProg.empty.add 0 rNvCsbrTBXTtLVdp_13hashbrown_cli16split_once_spaceCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased Prog env :=
    x86ProgLinked_single (fun _ _ _ _ h _ => False.elim h) lookup_sysv6Cc
      (fun _ _ _ _ => rNvCsbrTBXTtLVdp_13hashbrown_cli16split_once_spaceLowerCert
        (calleeStack := env.stackOf) (X86AtomEnvOk.leaf hCode rfl rfl hNoExt))
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_sysv6Cc fun args => ?_
  dsimp only [cliSplitOnceSpaceV4Spec]; split
  · rename_i pout pbs len a3 a4 a5
    refine X86.pure_sepConj_elim_left fun ⟨hpout, hpbs, hlen, hNz, hOutBd, hBsBd, hLenLt⟩ => ?_
    subst hpout; subst hpbs
    refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    prog_steps
    norm_l2_alias
    by_cases hZero : len = 0#64
    · subst hZero
      have hEmp : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
      subst hEmp
      simp only [show (0#64 &&& 0#64 == 0#64) = true by decide, ↓reduceIte]
      rw [ptsToUninit32_split_8_24 pout]
      prog_steps_block
      dsimp only [splitFirstByte, splitOnceSretOwn, X86.ptsToU64]
      exact X86.pure_sepConj_intro_left rfl (by sep_perm)
    · have hNzLen : (len &&& len == 0#64) = false := by
        simp only [BitVec.and_self]; exact beq_eq_false_iff_ne.mpr hZero
      have hLenPos : 0 < bs.length := by
        have : len.toNat ≠ 0 := fun h => hZero (BitVec.eq_of_toNat_eq (by simpa using h))
        omega
      simp only [hNzLen, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      exact cliSplitOnceSpace_loop Prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o) ab
        pout pbs len dq bs hlen hLenLt
        bs.length 0 (by omega) hLenPos (fun _ h => absurd h (Nat.not_lt_zero _))
  · exact X86.pure_elim False.elim

/-! ## 3. `hashbrown_cli::parse_decimal_u64` -/

/-- Whole-atom ProofLib V5 proof of `hashbrown_cli::parse_decimal_u64` (`ccSysv6Ret2`). -/
theorem cliParseDecimalU64_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (bsPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hCode : ctx ⊢ CodeAtomLoaded parseDecimalU64Atom pl)
    (hNoExt : ∀ pc, X86.CpuProgram.externAt? runCfg.prog pc = none) :
    FnSpecAt runCfg (pl.atomAddr parseDecimalU64Atom.id) ctx
      (cliParseDecimalU64FnSpec bsPtr dq bs tls) := by
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun _ => pl.atomAddr parseDecimalU64Atom.id
      calls := fun _ _ _ => False, callsInd := fun _ _ _ => False
      callConvs := x86CertCallConvTable
      ctx := ctx, ctxPers := inferInstance, stackOf := fun _ => 2560, tls := tls }
  let Prog : MidProg :=
    MidProg.empty.add 0 rNvCsbrTBXTtLVdp_13hashbrown_cli17parse_decimal_u64Cert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased Prog env :=
    x86ProgLinked_single (fun _ _ _ _ h _ => False.elim h) lookup_cert_sysv6Ret2Cc
      (fun _ _ _ _ => rNvCsbrTBXTtLVdp_13hashbrown_cli17parse_decimal_u64LowerCert
        (calleeStack := env.stackOf) (X86AtomEnvExtOk.leaf hCode rfl rfl hNoExt))
  refine x86_fnSpec_of_midProg (sym := 0) hLinked lookup_cert_sysv6Ret2Cc fun args => ?_
  dsimp only [cliParseDecimalU64V4Spec]; split
  · rename_i pbs len a2 a3 a4 a5
    refine X86.pure_sepConj_elim_left fun ⟨hpbs, hlen, hLenLt⟩ => ?_
    subst hpbs
    refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
    prog_steps
    by_cases hZero : len = 0#64
    · subst hZero
      have hEmp : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
      subst hEmp
      simp only [show (0#64 &&& 0#64 == 0#64) = true by decide, ↓reduceIte]
      prog_steps
      norm_l2_alias
      exact sepExists2_intro_pure _ _ ⟨rfl, rfl⟩ X86.Entails.rfl
    · have hNzLen : (len &&& len == 0#64) = false := by
        simp only [BitVec.and_self]; exact beq_eq_false_iff_ne.mpr hZero
      have hNe : bs ≠ [] := fun h => by subst h; apply hZero; exact BitVec.eq_of_toNat_eq (by simpa using hlen)
      simp only [hNzLen, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      exact cliParseDecimalU64_loop Prog env.toV4 env.callCfg (fun o _ => runCfg.onExit o) ab
        pbs len dq bs hlen hLenLt hNe
        bs.length 0 0 (by omega) (Nat.zero_le _) (by decide) rfl
  · exact X86.pure_elim False.elim

end

end CaseStudies.Hashbrown.X86
