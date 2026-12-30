/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreEnv
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCorePass1

import ProofLib.Arm64.V5.Arm64Bridge
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreParse
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreInt
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreHexOct
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigCoreCharStr
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigLeaves
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigPopArg
import VerifiedLibraries.Musl.Proofs.Snprintf.ZigRodataLemmas

/-!
# Complete `printf_core` Pass-1 & Pass-2 Verification (`VerifiedLibraries.Musl.Proofs.Snprintf.ZigCore`)

Assembles the full Pass-2 (`f ≠ 0`) ProofLib V5 (`MidProg`) theorem `zig_printf_core_pass2_ok` for
Zig 0.17.1 / musl 1.2.5 `printf_core` (`zigPrintfCoreAtom`, `1,769` insns) by stitching:
- `core_pass2_entry_ok`, `core_pass2_lit_run_step_ok`, `core_pass2_parse_to_arm_ok`, and
  `core_pass2_exit_ok` (`ZigCoreParse`),
- `core_arm_int_ok` and `core_arm_uint_ok` (`ZigCoreInt`),
- `core_arm_hex_ok`, `core_arm_ptr_ok`, and `core_arm_oct_ok` (`ZigCoreHexOct`),
- `core_arm_char_ok` and `core_arm_str_ok` (`ZigCoreCharStr`),

and provides turnkey `ZigSnprintfCtx`-closed wrappers (`zig_printf_core_pass1_ctx_ok` and
`zig_printf_core_pass2_ctx_ok`) alongside the re-exported `zig_printf_core_pass1_ok` from
`ZigCorePass1`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Musl
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.ZigSnprintfPrintfCoreV4

/-! ## 1. Pure & Spatial Stitching Helpers -/

private theorem peelLeadingLits_len_le : ∀ items : List FmtItem,
    (peelLeadingLits items).2.length ≤ items.length
  | [] => Nat.le_refl 0
  | .lit _ :: rest => Nat.le_trans (peelLeadingLits_len_le rest) (Nat.le_succ _)
  | .spec _ :: _ => Nat.le_refl _

private theorem peelLeadingPcts_len_le : ∀ items : List FmtItem,
    (peelLeadingPcts items).2.length ≤ items.length
  | [] => Nat.le_refl 0
  | .lit [] :: rest => Nat.le_trans (peelLeadingPcts_len_le rest) (Nat.le_succ _)
  | .lit (_ :: _) :: _ => Nat.le_refl _
  | .spec s :: rest => by
    unfold peelLeadingPcts
    split
    · exact Nat.le_trans (peelLeadingPcts_len_le rest) (Nat.le_succ _)
    · exact Nat.le_refl _

private theorem peelLitPctRun_len_le (items : List FmtItem) :
    (peelLitPctRun items).2.2.length ≤ items.length := by
  unfold peelLitPctRun
  exact Nat.le_trans (peelLeadingPcts_len_le _) (peelLeadingLits_len_le _)

private theorem fmtArgsMem_focus {m : FmtArgMem} : ∀ {ms : List FmtArgMem}, m ∈ ms →
    fmtArgsMem ms ⊢ m.mem ∗ (m.mem -∗ fmtArgsMem ms)
  | [], h => by cases h
  | x :: xs, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | htl
    · simp only [fmtArgsMem]
      exact sepConj_mono (Entails.refl _) (sepImp_intro (by sep_perm))
    · simp only [fmtArgsMem]
      refine Entails.trans (sepConj_mono (Entails.refl _) (fmtArgsMem_focus htl)) ?_
      refine Entails.trans (by sep_perm : _ ⊢ m.mem ∗ (x.mem ∗ (m.mem -∗ fmtArgsMem xs))) ?_
      refine sepConj_mono (Entails.refl _) (sepImp_intro ?_)
      refine Entails.trans (by sep_perm : _ ⊢ x.mem ∗ ((m.mem -∗ fmtArgsMem xs) ∗ m.mem)) ?_
      exact sepConj_mono (Entails.refl _) (sepImp_elim (Entails.refl _))

private theorem vaSlotsMatch_drop {vc : VaListCfg} {idx : Nat} {ms : List FmtArgMem} {k : Nat}
    (hk : k ≤ ms.length) (h : VaSlotsMatch vc idx ms) : VaSlotsMatch vc (idx + k) (ms.drop k) := by
  obtain ⟨hLen, hGet⟩ := h
  refine ⟨by simp; omega, fun j hj => ?_⟩
  simp only [List.length_drop] at hj
  have h1 := hGet (k + j) (by omega)
  have hEq : idx + k + j = idx + (k + j) := by omega
  simpa [hEq, List.getElem_drop] using h1

private theorem fmtDirectiveBytes_char_signExtend32 (fl0 : FmtFlags) (wNat : Nat)
    (prec : Option Nat) (len : FmtLength) (x : BitVec 64) :
    fmtDirectiveBytes fl0 wNat prec len .c (.int ((x.truncate 32).signExtend 64)) =
      fmtDirectiveBytes fl0 wNat prec len .c (.int x) := by
  have hb : ((x.truncate 32).signExtend 64).truncate 8 = x.truncate 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi,
      decide_true, Bool.true_and]
    have h32 : i < 32 := by omega
    have h64 : i < 64 := by omega
    simp [h32, h64]
  simp only [fmtDirectiveBytes, FmtArg.asInt64, hb]

private theorem fmtNormFlags_noZero (fl : FmtFlags) :
    (fmtNormFlags fl).leftAdj = true → (fmtNormFlags fl).zeroPad = false := by
  unfold fmtNormFlags
  cases h : fl.leftAdj <;> simp [h]

private theorem fmtDirectiveBytes_fmtNormFlags (fl : FmtFlags) (w : Nat) (prec : Option Nat)
    (len : FmtLength) (conv : FmtConv) (arg : FmtArg) :
    fmtDirectiveBytes (fmtNormFlags fl) w prec len conv arg =
      fmtDirectiveBytes fl w prec len conv arg :=
  fmtDirectiveBytes_normFlags fl w prec len conv arg

private theorem rodata_dup_lStr (symAddr : SymId → BitVec 64) :
    printfCoreRodataMem symAddr ⊢
      ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes ∗
      ⌜(symAddr symLStr).toNat + 10 ≤ 2 ^ 64⌝ ∗
      printfCoreRodataMem symAddr := by
  have hDup : printfCoreRodataMem symAddr ⊢
      printfCoreRodataMem symAddr ∗ printfCoreRodataMem symAddr := by
    rw [← pers_dup (printfCoreRodataMem symAddr)]; exact Entails.refl _
  have hProj : printfCoreRodataMem symAddr ⊢
      ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes := by
    unfold printfCoreRodataMem; sep_perm
  have hVa : ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes ⊢
      ⌜(symAddr symLStr).toNat + 10 ≤ 2 ^ 64⌝ ∗
      ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes := by
    have hDupP : ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes ⊢
        ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes ∗
        ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes := by
      rw [← pers_dup (ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes)]; exact Entails.refl _
    have hLen : zigLStrAtom.bytes.length = 10 := by decide
    have hb : ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes ⊢
        ⌜(symAddr symLStr).toNat + 10 ≤ 2 ^ 64⌝ :=
      Entails.trans (AtomSep.ptsTo_va_bound (by decide : zigLStrAtom.bytes ≠ []))
        (pure_elim fun h => pure_intro (by rw [hLen] at h; unfold Arm64.USER_VA_LIMIT at h; omega))
    exact Entails.trans hDupP (sepConj_mono hb (Entails.refl _))
  exact Entails.trans hDup (Entails.trans (sepConj_mono (Entails.trans hProj hVa) (Entails.refl _)) (by sep_perm))

private theorem rodata_dup_hex (symAddr : SymId → BitVec 64) :
    printfCoreRodataMem symAddr ⊢
      ptsTo (symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗
      ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes ∗
      ⌜(symAddr symLStr).toNat + 10 ≤ 2 ^ 64⌝ ∗
      printfCoreRodataMem symAddr := by
  have hDup : printfCoreRodataMem symAddr ⊢
      printfCoreRodataMem symAddr ∗ printfCoreRodataMem symAddr := by
    rw [← pers_dup (printfCoreRodataMem symAddr)]; exact Entails.refl _
  have hX : printfCoreRodataMem symAddr ⊢
      ptsTo (symAddr symXdigits) .discarded zigXdigitsAtom.bytes := by
    unfold printfCoreRodataMem; sep_perm
  exact Entails.trans hDup (Entails.trans (sepConj_mono hX (rodata_dup_lStr symAddr)) (by sep_perm))

private theorem rodata_dup_nullStr (symAddr : SymId → BitVec 64) :
    printfCoreRodataMem symAddr ⊢
      ptsTo (symAddr symNullStr) .discarded (nullStrBytes ++ [0#8]) ∗
      printfCoreRodataMem symAddr := by
  have hDup : printfCoreRodataMem symAddr ⊢
      printfCoreRodataMem symAddr ∗ printfCoreRodataMem symAddr := by
    rw [← pers_dup (printfCoreRodataMem symAddr)]; exact Entails.refl _
  exact Entails.trans hDup (sepConj_mono (printfCoreRodataMem_nullStr symAddr) (Entails.refl _))

/-! ## 2. Pass-2 Main Loop Induction (`core_pass2_loop_ok`) -/

private theorem core_pass2_loop_ok {onExit : ProcessOutcome → Prop}
    {symAddr : SymId → BitVec 64} {sc : SnStreamCfg} {vc : VaListCfg}
    {ab : AllocaId → BitVec 64} {callerPost : List Val → SepProp}
    {fmtAddr nlArgAddr nlTypeAddr : BitVec 64} {fmtDq : Dfrac}
    {allFmtZ : List (BitVec 8)} {allMems : List FmtArgMem} {F : SepProp}
    (hFNe : sc.fAddr ≠ 0#64)
    (hLStr1 : symAddr symLStr1 = symAddr symLStr + 1#64)
    (hFmtVa : fmtAddr.toNat + allFmtZ.length ≤ 2 ^ 64) :
    ∀ (n : Nat) (items : List FmtItem), items.length ≤ n →
    ∀ (cnt lPrev off idx : Nat) (v8 : BitVec 128) (acc : List (BitVec 8))
      (curMems : List FmtArgMem),
      FmtItemsSyntaxValid items →
      FmtItemsMemValid items curMems →
      curMems.length = fmtItemsArgCount items →
      (∀ m, m ∈ curMems → m ∈ allMems) →
      VaSlotsMatch vc idx curMems →
      allFmtZ.drop off = fmtItemsFmtBytesZ items →
      cnt + lPrev + (fmtItemsBytes items (curMems.map FmtArgMem.toArg)).length < 2 ^ 31 →
      ((ptsTo fmtAddr fmtDq allFmtZ ∗
        sc.fileOwn true (acc ++ fmtItemsBytes items (curMems.map FmtArgMem.toArg)) ∗
        vc.own (idx + fmtItemsArgCount items) ∗ fmtArgsMem allMems ∗ F) ⊢
        callerPost [Val.int .w64
          (BitVec.ofNat 64 (cnt + lPrev + (fmtItemsBytes items (curMems.map FmtArgMem.toArg)).length))]) →
      (CoreLoopState symAddr sc vc ab fmtAddr nlArgAddr nlTypeAddr fmtDq allFmtZ acc idx allMems ∗ F) ⊢
        CoreWpBlk onExit symAddr sc vc ab
          (fun rets => |==> (allocaRes zigPrintfCore_l2.allocas ab ∗ callerPost rets))
          bLoop (coreLoopArgs cnt sc.fAddr (fmtAddr + BitVec.ofNat 64 off) lPrev (ab 0 + 7856#64) v8) := by
  intro n
  induction n with
  | zero =>
    intro items hLen cnt lPrev off idx v8 acc curMems _ _ _ _ _ hDrop hNoOvf hPost
    cases items with
    | cons _ _ => simp at hLen
    | nil =>
      have hDropNil : allFmtZ.drop off = [0#8] := by simpa [fmtItemsFmtBytesZ, fmtItemsFmtBytes] using hDrop
      have hOffLt : off < allFmtZ.length := by
        have hL := congrArg List.length hDropNil; simp at hL; omega
      have hNul : allFmtZ[off]'hOffLt = 0#8 := by
        have h0 := congrArg (fun l => l[0]?) hDropNil
        simp [List.getElem?_drop, hOffLt] at h0; exact h0
      simp only [fmtItemsBytes_nil, List.length_nil, Nat.add_zero, List.append_nil,
        fmtItemsArgCount] at hNoOvf hPost
      exact core_pass2_exit_ok hFNe hNoOvf hOffLt (by omega) hNul hPost
  | succ n ih =>
    intro items hLen cnt lPrev off idx v8 acc curMems hSyn hMem hMemsLen hSub hVa hDrop hNoOvf hPost
    have hProps := peelLitPctRun_props items hSyn
    rcases hRun : peelLitPctRun items with ⟨litBs, pctCount, rest⟩
    rw [hRun] at hProps
    obtain ⟨_, hFmtEq, hOutEq, hArgEq, hSynRest, hMemRest, hLtRest, hZeroCases, _⟩ := hProps
    have hRestLenLe : rest.length ≤ items.length := by
      have h := peelLitPctRun_len_le items; rw [hRun] at h; exact h
    have hOutItems := hOutEq (curMems.map FmtArgMem.toArg)
    by_cases hPos : 0 < litBs.length + pctCount
    · -- Branch 1: non-empty literal / `%%` run
      have hOutLen : (fmtItemsBytes items (curMems.map FmtArgMem.toArg)).length =
          (litBs.length + pctCount) + (fmtItemsBytes rest (curMems.map FmtArgMem.toArg)).length := by
        rw [hOutItems]; simp [List.length_append, Nat.add_assoc]
      refine core_pass2_lit_run_step_ok hFNe hRun hSyn hDrop hPos (by omega) (by omega) hFmtVa ?_
      intro v8' _
      have hDropRest : allFmtZ.drop (off + litBs.length + 2 * pctCount) = fmtItemsFmtBytesZ rest := by
        have h1 : allFmtZ.drop (off + (litBs.length + 2 * pctCount)) =
            (allFmtZ.drop off).drop (litBs.length + 2 * pctCount) := by
          rw [List.drop_drop, Nat.add_comm]
        rw [show off + litBs.length + 2 * pctCount = off + (litBs.length + 2 * pctCount) by omega,
          h1, hDrop, hFmtEq]
        rw [show litBs ++ List.replicate (2 * pctCount) 0x25#8 ++ fmtItemsFmtBytesZ rest =
            (litBs ++ List.replicate (2 * pctCount) 0x25#8) ++ fmtItemsFmtBytesZ rest from rfl]
        rw [List.drop_left' (by simp)]
      have hPost' : (ptsTo fmtAddr fmtDq allFmtZ ∗
          sc.fileOwn true ((acc ++ (litBs ++ List.replicate pctCount 0x25#8)) ++
            fmtItemsBytes rest (curMems.map FmtArgMem.toArg)) ∗
          vc.own (idx + fmtItemsArgCount rest) ∗ fmtArgsMem allMems ∗ F) ⊢
          callerPost [Val.int .w64 (BitVec.ofNat 64
            (cnt + lPrev + (litBs.length + pctCount) +
              (fmtItemsBytes rest (curMems.map FmtArgMem.toArg)).length))] := by
        rw [List.append_assoc, ← hOutItems, ← hArgEq,
          show cnt + lPrev + (litBs.length + pctCount) +
            (fmtItemsBytes rest (curMems.map FmtArgMem.toArg)).length =
            cnt + lPrev + (fmtItemsBytes items (curMems.map FmtArgMem.toArg)).length by omega]
        exact hPost
      exact ih rest (by have := hLtRest hPos; omega) (cnt + lPrev) (litBs.length + pctCount)
        (off + litBs.length + 2 * pctCount) idx v8' (acc ++ (litBs ++ List.replicate pctCount 0x25#8))
        curMems hSynRest (hMemRest curMems hMem) (by omega) hSub hVa hDropRest (by omega) hPost'
    · -- Branch 2: zero literal / `%%` prefix (`rest = []` or `rest = .spec s :: tail`, `s.conv ≠ .percent`)
      have hZero : litBs.length + pctCount = 0 := by omega
      have hLitNil : litBs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hPctZero : pctCount = 0 := by omega
      rw [hLitNil, hPctZero] at hFmtEq hOutItems
      simp only [Nat.mul_zero, List.replicate_zero, List.nil_append] at hFmtEq hOutItems
      have hDropRest : allFmtZ.drop off = fmtItemsFmtBytesZ rest := by rw [hDrop, hFmtEq]
      have hMemRest' : FmtItemsMemValid rest curMems := hMemRest curMems hMem
      rcases hZeroCases hZero with rfl | ⟨s, tail, rfl, hNotPct⟩
      · -- Subcase 2a: end of format string (`rest = []`)
        have hDropNil : allFmtZ.drop off = [0#8] := by simpa [fmtItemsFmtBytesZ, fmtItemsFmtBytes] using hDropRest
        have hOffLt : off < allFmtZ.length := by
          have hL := congrArg List.length hDropNil; simp at hL; omega
        have hNul : allFmtZ[off]'hOffLt = 0#8 := by
          have h0 := congrArg (fun l => l[0]?) hDropNil
          simp [List.getElem?_drop, hOffLt] at h0; exact h0
        rw [hOutItems] at hNoOvf hPost
        rw [hArgEq] at hPost
        simp only [fmtItemsBytes_nil, List.length_nil, Nat.add_zero, List.append_nil,
          fmtItemsArgCount] at hNoOvf hPost
        exact core_pass2_exit_ok hFNe hNoOvf hOffLt (by omega) hNul hPost
      · -- Subcase 2b: non-`%%` conversion directive `.spec s :: tail`
        obtain ⟨hSpecMem, hTailMem⟩ := hMemRest'
        have hSynS : FmtSpecSyntaxValid s := hSynRest (.spec s) (by simp)
        have hSynTail : FmtItemsSyntaxValid tail := fun it hit => hSynRest it (List.mem_cons_of_mem _ hit)
        have hTailLen : tail.length ≤ n := by simp at hRestLenLe; omega
        have hSpecOut : fmtItemsBytes (.spec s :: tail) (curMems.map FmtArgMem.toArg) =
            (fmtSpecConsume s (curMems.map FmtArgMem.toArg)).1 ++
              fmtItemsBytes tail ((curMems.drop s.argCount).map FmtArgMem.toArg) := by
          rw [fmtItemsBytes_spec, List.map_drop]
        have hDropTail : allFmtZ.drop (off + s.toBytes.length) = fmtItemsFmtBytesZ tail := by
          have h1 : allFmtZ.drop (off + s.toBytes.length) = (allFmtZ.drop off).drop s.toBytes.length := by
            rw [List.drop_drop, Nat.add_comm]
          rw [h1, hDropRest]
          have hEq : fmtItemsFmtBytesZ (.spec s :: tail) = s.toBytes ++ fmtItemsFmtBytesZ tail := by
            simp [fmtItemsFmtBytesZ, fmtItemsFmtBytes, FmtItem.toFmtBytes, List.append_assoc]
          rw [hEq]; exact List.drop_left' rfl
        have hTailSub : ∀ m, m ∈ curMems.drop s.argCount → m ∈ allMems :=
          fun m hm => hSub m (List.mem_of_mem_drop hm)
        have hArgLe : s.argCount ≤ curMems.length := by
          rw [hMemsLen, hArgEq]; simp [fmtItemsArgCount, FmtItem.argCount]
        have hTailVa : VaSlotsMatch vc (idx + s.argCount) (curMems.drop s.argCount) :=
          vaSlotsMatch_drop hArgLe hVa
        have hTailArgLen : (curMems.drop s.argCount).length = fmtItemsArgCount tail := by
          simp only [List.length_drop, fmtItemsArgCount, FmtItem.argCount] at hMemsLen hArgEq ⊢
          omega
        refine core_pass2_parse_to_arm_ok hFNe hNotPct hSynRest hSpecMem hVa hDropRest (by omega) hFmtVa ?_
        intro v8' flEff wNat prec xp pVal valMem hWLt hXp hPrecRel hValOk hValIn hConsEq
        dsimp only
        have hOutEqDir : fmtItemsBytes items (curMems.map FmtArgMem.toArg) =
            fmtDirectiveBytes flEff wNat prec s.length s.conv valMem.toArg ++
              fmtItemsBytes tail ((curMems.drop s.argCount).map FmtArgMem.toArg) := by
          rw [hOutItems, hSpecOut, hConsEq]
        have hOutLenSplit : (fmtItemsBytes items (curMems.map FmtArgMem.toArg)).length =
            (fmtDirectiveBytes flEff wNat prec s.length s.conv valMem.toArg).length +
              (fmtItemsBytes tail ((curMems.drop s.argCount).map FmtArgMem.toArg)).length := by
          rw [hOutEqDir, List.length_append]
        have hDirNoOvf : cnt + lPrev +
            (fmtDirectiveBytes flEff wNat prec s.length s.conv valMem.toArg).length < 2 ^ 31 := by
          omega
        have hNarrow := popArgNarrow_spec_eq s hNotPct hSynS prec valMem hValOk
        dsimp only at hNarrow
        -- Shared continuation back to `bLoop` for `tail`
        have hTailCont : ∀ (v8'' : BitVec 128),
            let out := fmtDirectiveBytes flEff wNat prec s.length s.conv valMem.toArg
            (CoreLoopState symAddr sc vc ab fmtAddr nlArgAddr nlTypeAddr fmtDq allFmtZ
              (acc ++ out) (idx + s.argCount) allMems ∗ F) ⊢
            CoreWpBlk onExit symAddr sc vc ab
              (fun rets => |==> (allocaRes zigPrintfCore_l2.allocas ab ∗ callerPost rets))
              bLoop (coreLoopArgs (cnt + lPrev) sc.fAddr
                (fmtAddr + BitVec.ofNat 64 (off + s.toBytes.length)) out.length
                (ab 0 + 7856#64) v8'') := by
          intro v8''
          let out := fmtDirectiveBytes flEff wNat prec s.length s.conv valMem.toArg
          have hLenEq : cnt + lPrev + out.length +
              (fmtItemsBytes tail ((curMems.drop s.argCount).map FmtArgMem.toArg)).length =
              cnt + lPrev + (fmtItemsBytes items (curMems.map FmtArgMem.toArg)).length := by
            dsimp only [out]; omega
          have hPostTail : (ptsTo fmtAddr fmtDq allFmtZ ∗
              sc.fileOwn true ((acc ++ out) ++
                fmtItemsBytes tail ((curMems.drop s.argCount).map FmtArgMem.toArg)) ∗
              vc.own (idx + s.argCount + fmtItemsArgCount tail) ∗ fmtArgsMem allMems ∗ F) ⊢
              callerPost [Val.int .w64 (BitVec.ofNat 64
                (cnt + lPrev + out.length +
                  (fmtItemsBytes tail ((curMems.drop s.argCount).map FmtArgMem.toArg)).length))] := by
            rw [List.append_assoc, ← hOutEqDir,
              show idx + s.argCount + fmtItemsArgCount tail = idx + fmtItemsArgCount items by
                rw [hArgEq]; simp [fmtItemsArgCount, FmtItem.argCount, Nat.add_assoc],
              hLenEq]
            exact hPost
          exact ih tail hTailLen (cnt + lPrev) out.length (off + s.toBytes.length)
            (idx + s.argCount) v8'' (acc ++ out) (curMems.drop s.argCount)
            hSynTail hTailMem hTailArgLen hTailSub hTailVa hDropTail (by omega) hPostTail
        have hPrecPair : (prec = none → pVal.msb = true) ∧
            (∀ pNat, prec = some pNat → pVal = BitVec.ofNat 32 pNat ∧ pNat < 2 ^ 31) := by
          refine ⟨fun h => ?_, fun p' h => ?_⟩
          · subst h; exact hPrecRel.2
          · subst h; exact ⟨hPrecRel.2.2, hPrecRel.2.1⟩
        -- Extract `ab 0` no-wrap bound from `CoreFrameStatic`
        unfold CoreFrameStatic
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
          (printfCoreRodataMem symAddr ∗
           ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
           ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
           ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
           ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
           CoreFrameDead ab nlArgAddr nlTypeAddr ∗
           ptsToUninit (ab 0 + 104#64) 4 ∗
           ptsToUninit (ab 0 + 360#64) 24 ∗
           ptsToU64 (ab 0 + 384#64) .full
             (popArgNarrow ((zigConvArgType s.length s.conv).zeroExtend 32) valMem.rawVal) ∗
           ptsTo fmtAddr fmtDq allFmtZ ∗ sc.fileOwn true acc ∗
           vc.own (idx + s.argCount) ∗ fmtArgsMem allMems ∗ F)) ?_
        refine pure_sepConj_elim_left fun ⟨hAb0, hAb1⟩ => ?_
        let restFrame : SepProp :=
          printfCoreRodataMem symAddr ∗
          ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
          ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
          ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
          CoreFrameDead ab nlArgAddr nlTypeAddr ∗
          ptsTo fmtAddr fmtDq allFmtZ ∗
          vc.own (idx + s.argCount) ∗ fmtArgsMem allMems ∗ F
        -- Dispatch to the 7 conversion arms on `s.conv`
        have hAddBounds : ∀ {P : SepProp},
            P ⊢ ⌜(ab 0).toNat + 7840 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ P :=
          fun {_} => pure_sepConj_intro_left ⟨hAb0, hAb1⟩ (Entails.refl _)
        cases hc : s.conv with
        | percent => exact absurd hc hNotPct
        | e | E | f | F | g | G => rw [hc] at hValOk; simp [FmtConvValValid] at hValOk
        | d | i =>
          rw [hc] at hNarrow hDirNoOvf hTailCont
          have hOutNorm := fmtDirectiveBytes_fmtNormFlags flEff wNat prec s.length s.conv valMem.toArg
          rw [hc] at hOutNorm
          refine Entails.trans (sepConj_mono (rodata_dup_lStr symAddr) (Entails.refl _)) ?_
          rw [hNarrow]
          refine Entails.trans (by dsimp only [restFrame]; sep_perm : _ ⊢
            ⌜(symAddr symLStr).toNat + 10 ≤ 2 ^ 64⌝ ∗
            (ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes ∗ sc.fileOwn true acc ∗
             ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
             ptsToUninit (ab 0 + 360#64) 24 ∗
             ptsToU64 (ab 0 + 384#64) .full (s.length.narrowSigned valMem.toArg.asInt64) ∗
             restFrame)) ?_
          refine pure_sepConj_elim_left fun hLStrVa => ?_
          refine core_arm_int_ok (conv := s.conv) (arg := valMem.toArg) (by simp [hc])
            rfl (fmtNormFlags_noZero flEff) hPrecRel hLStr1 (by omega)
            hAb0 (by omega) rfl hWLt (by rw [hc, hOutNorm]; exact hDirNoOvf) ?_
          intro v8'' _; dsimp only; rw [hc, hOutNorm]
          refine Entails.trans ?_ (hTailCont v8'')
          unfold CoreLoopState CoreFrameLoop CoreFrameStatic restFrame
          exact Entails.trans hAddBounds (by sep_perm)
        | u =>
          rw [hc] at hNarrow hDirNoOvf hTailCont
          have hOutNorm := fmtDirectiveBytes_fmtNormFlags flEff wNat prec s.length .u valMem.toArg
          refine Entails.trans (by dsimp only [restFrame]; sep_perm : _ ⊢
            sc.fileOwn true acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
            ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
            ptsToU64 (ab 0 + 384#64) .full
              (popArgNarrow ((zigConvArgType s.length .u).zeroExtend 32) valMem.rawVal) ∗
            restFrame) ?_
          refine core_arm_uint_ok (arg := valMem.toArg) hNarrow (fmtNormFlags_noZero flEff) hPrecRel
            hAb0 (by omega) rfl hWLt (by rw [hOutNorm]; exact hDirNoOvf) ?_
          intro v8'' _; dsimp only; rw [hOutNorm]
          refine Entails.trans ?_ (hTailCont v8'')
          unfold CoreLoopState CoreFrameLoop CoreFrameStatic restFrame
          exact Entails.trans hAddBounds (by sep_perm)
        | x | X =>
          rw [hc] at hNarrow hDirNoOvf hTailCont
          have hOutNorm := fmtDirectiveBytes_fmtNormFlags flEff wNat prec s.length s.conv valMem.toArg
          rw [hc] at hOutNorm
          refine Entails.trans (sepConj_mono (rodata_dup_hex symAddr) (Entails.refl _)) ?_
          rw [hNarrow]
          refine Entails.trans (by dsimp only [restFrame]; sep_perm : _ ⊢
            ⌜(symAddr symLStr).toNat + 10 ≤ 2 ^ 64⌝ ∗
            (sc.fileOwn true acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
             ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
             ptsToU64 (ab 0 + 384#64) .full (s.length.narrowUnsigned valMem.toArg.asInt64) ∗
             ptsTo (symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗
             ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes ∗
             restFrame)) ?_
          refine pure_sepConj_elim_left fun hLStrVa => ?_
          refine core_arm_hex_ok (conv := _) (arg := valMem.toArg) (by simp)
            (fmtNormFlags_noZero flEff) hXp hPrecPair hAb0 hLStrVa (by omega) rfl hWLt
            (by rw [hOutNorm]; exact hDirNoOvf) ?_
          intro v8'' _; rw [hOutNorm]
          refine Entails.trans ?_ (hTailCont v8'')
          unfold CoreLoopState CoreFrameLoop CoreFrameStatic restFrame
          exact Entails.trans hAddBounds (by sep_perm)
        | p =>
          rw [hc] at hNarrow hDirNoOvf hTailCont
          have hOutNorm := fmtDirectiveBytes_fmtNormFlags flEff wNat prec s.length .p valMem.toArg
          refine Entails.trans (sepConj_mono (rodata_dup_hex symAddr) (Entails.refl _)) ?_
          rw [hNarrow]
          refine Entails.trans (by dsimp only [restFrame]; sep_perm : _ ⊢
            ⌜(symAddr symLStr).toNat + 10 ≤ 2 ^ 64⌝ ∗
            (sc.fileOwn true acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
             ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
             ptsToU64 (ab 0 + 384#64) .full valMem.toArg.asInt64 ∗
             ptsTo (symAddr symXdigits) .discarded zigXdigitsAtom.bytes ∗
             ptsTo (symAddr symLStr) .discarded zigLStrAtom.bytes ∗
             restFrame)) ?_
          refine pure_sepConj_elim_left fun hLStrVa => ?_
          refine core_arm_ptr_ok (len := s.length) (arg := valMem.toArg)
            (fmtNormFlags_noZero flEff) hXp hPrecPair hAb0 hLStrVa (by omega) rfl hWLt
            (by rw [hOutNorm]; exact hDirNoOvf) ?_
          intro v8'' _; rw [hOutNorm]
          refine Entails.trans ?_ (hTailCont v8'')
          unfold CoreLoopState CoreFrameLoop CoreFrameStatic restFrame
          exact Entails.trans hAddBounds (by sep_perm)
        | o =>
          rw [hc] at hNarrow hDirNoOvf hTailCont
          have hOutNorm := fmtDirectiveBytes_fmtNormFlags flEff wNat prec s.length .o valMem.toArg
          rw [hNarrow]
          refine Entails.trans (by dsimp only [restFrame]; sep_perm : _ ⊢
            sc.fileOwn true acc ∗ ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
            ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
            ptsToU64 (ab 0 + 384#64) .full (s.length.narrowUnsigned valMem.toArg.asInt64) ∗
            restFrame) ?_
          refine core_arm_oct_ok (len := s.length) (arg := valMem.toArg)
            (fmtNormFlags_noZero flEff) hXp hPrecPair hAb0 (by omega) rfl hWLt
            (by rw [hOutNorm]; exact hDirNoOvf) ?_
          intro v8'' _; rw [hOutNorm]
          refine Entails.trans ?_ (hTailCont v8'')
          unfold CoreLoopState CoreFrameLoop CoreFrameStatic restFrame
          exact Entails.trans hAddBounds (by sep_perm)
        | c =>
          rw [hc] at hNarrow hDirNoOvf hTailCont
          obtain ⟨x, rfl, hVx⟩ := hNarrow
          rw [hVx]
          have hCharEq := fmtDirectiveBytes_char_signExtend32 flEff wNat prec s.length x
          let restChar : SepProp :=
            printfCoreRodataMem symAddr ∗
            ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
            ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
            CoreFrameDead ab nlArgAddr nlTypeAddr ∗
            ptsTo fmtAddr fmtDq allFmtZ ∗
            vc.own (idx + s.argCount) ∗ fmtArgsMem allMems ∗ F
          refine Entails.trans (by dsimp only [restChar]; sep_perm : _ ⊢
            sc.fileOwn true acc ∗ ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
            ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
            ptsToUninit (ab 0 + 360#64) 24 ∗
            ptsToU64 (ab 0 + 384#64) .full ((x.truncate 32).signExtend 64) ∗
            restChar) ?_
          refine core_arm_char_ok (prec := prec) (len := s.length) (fl0 := flEff)
            hAb0 (by omega) rfl hWLt (by rw [hCharEq]; exact hDirNoOvf) ?_
          intro v8'' _; dsimp only; rw [hCharEq]
          refine Entails.trans ?_ (hTailCont v8'')
          unfold CoreLoopState CoreFrameLoop CoreFrameStatic restChar
          exact Entails.trans hAddBounds (by sep_perm)
        | s =>
          rw [hc] at hNarrow hValOk hDirNoOvf hTailCont
          have hPrecIf : prec = if pVal.msb then none else some pVal.toNat := by
            cases prec with
            | none => simp [hPrecRel.2]
            | some pNat =>
              obtain ⟨_, hpLt, rfl⟩ := hPrecRel
              have hMsb : (BitVec.ofNat 32 pNat).msb = false := by
                rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                exact decide_eq_false (by omega)
              have hToNat : (BitVec.ofNat 32 pNat).toNat = pNat := by
                rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
              simp [hMsb, hToNat]
          have hInAll : valMem ∈ allMems := hSub valMem hValIn
          rw [hNarrow]
          let restStr : SepProp :=
            printfCoreRodataMem symAddr ∗
            ptsToU64 (ab 0 + 208#64) .full (ab 0 + 383#64) ∗
            ptsToU64 (ab 0 + 224#64) .full (ab 0 + 384#64) ∗
            ptsToU64 (ab 0 + 256#64) .full vc.apAddr ∗
            ptsToU32 (ab 0 + 268#64) .full 0#32 ∗
            CoreFrameDead ab nlArgAddr nlTypeAddr ∗
            ptsToUninit (ab 0 + 360#64) 24 ∗
            ptsTo fmtAddr fmtDq allFmtZ ∗
            vc.own (idx + s.argCount) ∗ F
          refine Entails.trans (sepConj_mono (rodata_dup_nullStr symAddr) (Entails.refl _)) ?_
          refine Entails.trans (by dsimp only [restStr]; sep_perm : _ ⊢
            fmtArgsMem allMems ∗
            (ptsTo (symAddr symNullStr) .discarded (nullStrBytes ++ [0#8]) ∗
             sc.fileOwn true acc ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
             ptsToU64 (ab 0 + 384#64) .full valMem.rawVal ∗ restStr)) ?_
          refine Entails.trans (sepConj_mono (fmtArgsMem_focus hInAll) (Entails.refl _)) ?_
          refine Entails.trans (by sep_perm : _ ⊢
            ptsTo (symAddr symNullStr) .discarded (nullStrBytes ++ [0#8]) ∗
            sc.fileOwn true acc ∗ ptsToUninit (ab 0 + 104#64) 4 ∗
            ptsToU64 (ab 0 + 384#64) .full valMem.rawVal ∗ valMem.mem ∗
            ((valMem.mem -∗ fmtArgsMem allMems) ∗ restStr)) ?_
          refine core_arm_str_ok (len := s.length) (fl0 := flEff) hPrecIf hValOk
            (by omega) rfl hWLt hDirNoOvf ?_
          intro v8'' _; dsimp only
          refine Entails.trans (by sep_perm : _ ⊢
            ((valMem.mem -∗ fmtArgsMem allMems) ∗ valMem.mem) ∗
            (sc.fileOwn true (acc ++ fmtDirectiveBytes flEff wNat prec s.length .s valMem.toArg) ∗
             ptsToUninit (ab 0 + 104#64) 4 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ restStr)) ?_
          refine Entails.trans (sepConj_mono (sepImp_elim (Entails.refl _)) (Entails.refl _)) ?_
          refine Entails.trans ?_ (hTailCont v8'')
          unfold CoreLoopState CoreFrameLoop CoreFrameStatic restStr
          exact Entails.trans hAddBounds (by sep_perm)

/-! ## 3. Complete Pass-2 Theorem (`zig_printf_core_pass2_ok`) & `ZigSnprintfCtx` Wrappers -/

/-- Complete AAPCS64 Pass-2 (`f ≠ 0`) functional-correctness and memory-safety verification of
    Zig 0.17.1 / musl 1.2.5 `printf_core` (`zigPrintfCoreAtom`), covering `%d`/`%i`/`%u`/`%x`/`%X`/
    `%o`/`%p`/`%s`/`%.*s`/`%c`/`%%`, all length modifiers, flags `-`/`+`/` `/`#`/`0`, numeric & `*`
    width, and numeric & `.*` precision. -/
public theorem zig_printf_core_pass2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded zigPrintfCoreAtom pl)
    (hTab : ctx ⊢ RODataAtomLoaded zigPrintfCoreTabAtom pl)
    (hRodata : ctx ⊢ printfCoreRodataMem (printfCoreSymAddr pl))
    (hVen : ∀ off, pl.veneerAt zigPrintfCoreAtom.id off = none)
    (sc : SnStreamCfg) (vc : VaListCfg)
    (C : PrintfCoreCallees onExit ctx (printfCoreSymAddr pl) sc vc)
    (fmtAddr nlArgAddr nlTypeAddr : BitVec 64) (fmtDq : Dfrac) (idx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) (acc : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr zigPrintfCoreAtom.id) ctx
      (zigPrintfCorePass2Spec sc vc fmtAddr nlArgAddr nlTypeAddr fmtDq idx0 items mems acc) .sysv := by
  let ext := printfCoreEnvCtx (printfCoreSymAddr pl) sc vc
  let out := fmtItemsBytes items (mems.map FmtArgMem.toArg)
  have hLinked : Arm64ProgLinked onExit ctx printfCoreProg ext printfCoreStackOf .sysv :=
    arm64ProgLinked_printfCore hCode hTab hVen C
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun
      | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4] =>
        ⌜x0 = sc.fAddr ∧ sc.fAddr ≠ 0#64 ∧ x1 = fmtAddr ∧ x2 = vc.apAddr ∧
          x3 = nlArgAddr ∧ x4 = nlTypeAddr ∧
          FmtItemsValid items mems ∧ VaSlotsMatch vc idx0 mems ∧
          fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧ out.length < 2 ^ 31⌝ ∗
        ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ sc.fileOwn true acc ∗
        vc.own idx0 ∗ fmtArgsMem mems
      | _ => ⌜False⌝
    post := fun _ rets => match rets with
      | [.int .w64 r0] =>
        ⌜r0 = BitVec.ofNat 64 out.length⌝ ∗
        ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ sc.fileOwn true (acc ++ out) ∗
        vc.own (idx0 + fmtItemsArgCount items) ∗ fmtArgsMem mems
      | _ => ⌜False⌝
  }
  have hSig : callConvToCallSig? zigPrintfCore_cc (printfCoreStackOf symPrintfCore) .sysv =
      some (CallSig.c 5 1 zigPrintfCoreStackNeed .sysv) := rfl
  have hFn : ctx ⊢ FnSpecAt onExit (ext.symAddr symPrintfCore)
      (V4CallSpec.toCallSpec (CallSig.c 5 1 zigPrintfCoreStackNeed .sysv) v4Spec) := by
    refine fnSpecAt_of_wpProgCall_ctx (tp := 0#64) hLinked (ccId := 0) (cc := zigPrintfCore_cc) rfl hSig ?_
    intro args
    dsimp only [v4Spec]
    split
    · rename_i x0 x1 x2 x3 x4
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜x0 = sc.fAddr ∧ sc.fAddr ≠ 0#64 ∧ x1 = fmtAddr ∧ x2 = vc.apAddr ∧
          x3 = nlArgAddr ∧ x4 = nlTypeAddr ∧
          FmtItemsValid items mems ∧ VaSlotsMatch vc idx0 mems ∧
          fmtAddr.toNat + (fmtItemsFmtBytesZ items).length ≤ 2 ^ 64 ∧ out.length < 2 ^ 31⌝ ∗
        (ctx ∗ ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ sc.fileOwn true acc ∗
         vc.own idx0 ∗ fmtArgsMem mems)) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, hFNe, hx1, hx2, hx3, hx4, hValid, hVa, hFmtVa, hOutLt⟩ => ?_
      rw [hx0, hx1, hx2, hx3, hx4]
      obtain ⟨hSyn, hMem, hMemsLen, _⟩ := hValid
      refine wpProgCall_enter (A := arm64V4Arch)
        (mf := { fn := zigPrintfCore_l2, cc := 0, abPred := printfCoreAbPred })
        (hLookup := rfl) (hCc := rfl) ?_
      intro ab _
      change ((ctx ∗ ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ sc.fileOwn true acc ∗
        vc.own idx0 ∗ fmtArgsMem mems) ∗ allocaRes zigPrintfCore_l2.allocas ab) ⊢
        CoreWpBlk onExit (printfCoreSymAddr pl) sc vc ab
          (fun rets => |==> (allocaRes zigPrintfCore_l2.allocas ab ∗ v4Spec.post
            [Val.int .w64 sc.fAddr, Val.int .w64 fmtAddr, Val.int .w64 vc.apAddr,
             Val.int .w64 nlArgAddr, Val.int .w64 nlTypeAddr] rets))
          bEntry [Val.int .w64 sc.fAddr, Val.int .w64 fmtAddr, Val.int .w64 vc.apAddr,
                  Val.int .w64 nlArgAddr, Val.int .w64 nlTypeAddr]
      refine Entails.trans (sepConj_mono (sepConj_mono hRodata (Entails.refl _)) (Entails.refl _)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        allocaRes zigPrintfCore_l2.allocas ab ∗ printfCoreRodataMem (printfCoreSymAddr pl) ∗
        ptsTo fmtAddr fmtDq (fmtItemsFmtBytesZ items) ∗ sc.fileOwn true acc ∗
        vc.own idx0 ∗ fmtArgsMem mems ∗ emp) ?_
      refine core_pass2_entry_ok ?_
      have hLoop := core_pass2_loop_ok (onExit := onExit) (symAddr := printfCoreSymAddr pl)
        (sc := sc) (vc := vc) (ab := ab)
        (callerPost := v4Spec.post
          [Val.int .w64 sc.fAddr, Val.int .w64 fmtAddr, Val.int .w64 vc.apAddr,
           Val.int .w64 nlArgAddr, Val.int .w64 nlTypeAddr])
        (fmtAddr := fmtAddr) (nlArgAddr := nlArgAddr) (nlTypeAddr := nlTypeAddr)
        (fmtDq := fmtDq) (allFmtZ := fmtItemsFmtBytesZ items) (allMems := mems) (F := emp)
        hFNe rfl hFmtVa items.length items (Nat.le_refl _)
        0 0 0 idx0 coreInitV8 acc mems hSyn hMem hMemsLen (fun _ h => h) hVa
        (by simp) (by simpa [out] using hOutLt) (by
          simp only [Nat.zero_add, sepConj_emp, v4Spec]
          exact pure_sepConj_intro_left rfl (Entails.refl _))
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hLoop
    · exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
  have hSymEq : ext.symAddr symPrintfCore = pl.atomAddr zigPrintfCoreAtom.id := rfl
  rw [hSymEq] at hFn
  exact abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _)
    (fun rb => by dsimp only [zigPrintfCorePass2Spec, v4Spec, V4CallSpec.toCallSpec, CallSig.c, CallSig.readArgs, abiValToValExact]; exact Entails.refl _)
    (fun rb rb' _ => by dsimp only [zigPrintfCorePass2Spec, v4Spec, V4CallSpec.toCallSpec, CallSig.c, CallSig.readRets, abiValToValExact]; exact Entails.refl _)
    hFn

/-- Turnkey `ZigSnprintfCtx`-closed Pass-1 (`f = 0`) theorem for `printf_core`. -/
public theorem zig_printf_core_pass1_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl)
    (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (fmtAddr apAddr nlArgAddr nlTypeAddr : BitVec 64) (fmtDq : Dfrac) (items : List FmtItem) :
    AbiCallOk onExit (pl.atomAddr zigPrintfCoreAtom.id) ctx
      (zigPrintfCorePass1Spec fmtAddr apAddr nlArgAddr nlTypeAddr fmtDq items) .sysv :=
  zig_printf_core_pass1_ok
    (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
    (Entails.trans hctx (zigSnprintfCtx_printfCoreTab pl))
    (Entails.trans hctx (zigSnprintfCtx_to_printfCoreRodataMem pl))
    (hpl.veneer_none zigPrintfCoreAtom.id)
    fmtAddr apAddr nlArgAddr nlTypeAddr fmtDq items

/-- Turnkey `ZigSnprintfCtx`-closed Pass-2 (`f ≠ 0`) theorem for `printf_core`, discharging all
    internal callees (`__towrite`, `sn_write`, `__fwritex`, `pad`, `pop_arg`) from `ZigSnprintfCtx`
    and `ZigSnprintfPlacement` and parameterizing only on external `memset`, `memcpy`, `strnlen`. -/
public theorem zig_printf_core_pass2_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigSnprintfPlacement pl)
    (hctx : ctx ⊢ ZigSnprintfCtx pl)
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx zigMemsetUninitSpec)
    (hMemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (zigMemcpyUninitSpec dq bs))
    (hStrnlen : ∀ ptr maxlen dq xs rest,
      AbiCallOk onExit (pl.symAddr "strnlen") ctx (zigStrnlenSpec ptr maxlen dq xs rest))
    (sc : SnStreamCfg) (vc : VaListCfg)
    (hSnWrite : sc.snWriteAddr = pl.atomAddr zigSnWriteAtom.id)
    (fmtAddr nlArgAddr nlTypeAddr : BitVec 64) (fmtDq : Dfrac) (idx0 : Nat)
    (items : List FmtItem) (mems : List FmtArgMem) (acc : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr zigPrintfCoreAtom.id) ctx
      (zigPrintfCorePass2Spec sc vc fmtAddr nlArgAddr nlTypeAddr fmtDq idx0 items mems acc) .sysv := by
  have hTowrite : ∀ (fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf : BitVec 64)
      (fBufSize bufCap : Nat) (tail : Option (List (BitVec 8))) (acc : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "__towrite") ctx
        (zigTowriteSpec fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail false acc) := by
    intro fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail acc'
    rw [hpl.sym_towrite]
    exact zig_towrite_ok onExit pl ctx (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
      fAddr snWriteAddr cookieAddr outBuf dummyAddr fBuf fBufSize bufCap tail false acc'
  have hFwritex : ∀ (srcAddr : BitVec 64) (dq : Dfrac) (td : Bool) (curAcc chunk : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "__fwritex") ctx
        (zigFwritexSpec sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf
          srcAddr sc.fBufSize sc.bufCap sc.tail dq td curAcc chunk) := by
    intro srcAddr dq td curAcc chunk
    rw [hpl.sym_fwritex]
    refine zig_fwritex_ok (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
      (hpl.veneer_none zigFwritexAtom.id) hTowrite hMemcpy
      sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf
      srcAddr sc.fBufSize sc.bufCap sc.tail dq td curAcc chunk ?_
    have hSw := zig_sn_write_ok onExit pl ctx (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
      (hpl.veneer_none zigSnWriteAtom.id) hMemcpy
      sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf
      srcAddr sc.fBufSize sc.bufCap sc.tail dq curAcc chunk
    rwa [← hSnWrite] at hSw
  let C : PrintfCoreCallees onExit ctx (printfCoreSymAddr pl) sc vc := {
    hFwritex := hFwritex
    hPopArg := fun p =>
      zig_pop_arg_ok (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
        (Entails.trans hctx (zigSnprintfCtx_popArgTab pl))
        (hpl.veneer_none zigPopArgAtom.id) p.argAddr vc.apAddr vc.grTop vc.stackBase vc.dq
        vc.gprSlots vc.stackSlots p.idx p.st p.hIdx
    hPad := fun td curAcc c w l fl =>
      zig_pad_ok (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
        (hpl.veneer_none zigPadAtom.id) hMemset
        sc.fAddr sc.snWriteAddr sc.cookieAddr sc.outBuf sc.dummyAddr sc.fBuf
        sc.fBufSize sc.bufCap sc.tail td curAcc c w l fl hFwritex
    hStrnlen := hStrnlen
  }
  exact zig_printf_core_pass2_ok
    (Entails.trans hctx (by unfold ZigSnprintfCtx; sep_perm))
    (Entails.trans hctx (zigSnprintfCtx_printfCoreTab pl))
    (Entails.trans hctx (zigSnprintfCtx_to_printfCoreRodataMem pl))
    (hpl.veneer_none zigPrintfCoreAtom.id)
    sc vc C fmtAddr nlArgAddr nlTypeAddr fmtDq idx0 items mems acc

end VerifiedLibraries.Musl.Snprintf.Zig
