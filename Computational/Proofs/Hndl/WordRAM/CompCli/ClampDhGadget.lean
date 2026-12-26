/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec -- proof-setup: allow-public-import PureExec and wrapper gadgets appear in public execution specs
public import Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase -- proof-setup: allow-public-import clampDhSecretsResp appears in public execution specs
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap

/-!
# In-Place Word-RAM RFC 7748 Clamping Gadget for `.revealDhSecrets` (`ClampDhGadget`)

**Not trusted.** Untrusted proof-side module (`Computational/Proofs/`), strictly disjoint from
`CliElfLib`.

Provides:
1. `clampDhSecretsCode w basePC` (96 instructions, zero `.query`/`.halt`/`.macro`): in-place
   RFC 7748 clamping on the first three `List Bytes` fields (`iks`, `spks`, `opks`) of a packed
   `BitCodec.encode (ans : KeyIndResponse)` buffer at `mem[0 .. wordsFor w outLen)`, preserving
   `s0 = 0`, `s1 = outLen`, all `emb8` registers, and all memory at `≥ wordsFor w outLen`, in
   `≤ 14 * outLen + 15` steps.
2. `hndlKeygenHop1FsPrologue w qStart corrBase clampPC` (112 instructions): identical to
   `hndlHop1FsPrologue` on `0..110`, replacing the terminal `.halt s0 s1` of `revDhHandlerCode`
   at `pc = 111` with `.jump clampPC` so `shiftLift8 112` keeps offset `112 < 128`!
3. `revDhClampHandler_exec`: full single-query `ramRunHaltsAt`, `ramCanonQueriesWhere`, and
   `eqOnAnsAt` spec emitting `BitCodec.encode (clampDhSecretsResp ans)` in
   `≤ 22 * mMax + 14 * ansW q0 + 45` steps.
4. `prepend_dropLast_append_relocPhaseBitsTight_le_256`: sharp relocation bound for
   `pre.length < 128` and `pre.length + post.length < 256` (adding only `16 * p.length` to
   `shiftLift8` and `+18` to the single phase-length header!).
-/

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.ClampDhGadget

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMProgram RAMSnapshot RAMStep ShortAnsAt bitsToNat natFieldBits natToBits packBits
  ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramProgramBits ramRunHaltsAt ramRunWithin
  ramStep ramStepWithin supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (Bytes KeyIndResponse)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (emb8 getD_unpackWords
  hndlHop1FsPrologue hndlHop1FsPrologue_length natFieldBits_add_le revDhHandlerCode s0 s1 s2 s3
  s4 s5 s6 s7 shiftLift8 shiftLift8_haltSites_len shiftLift8_instrSum_le shiftLift8_length
  shiftLift8_querySites_len shiftPrefixCode advHaltSitesAux_append advHaltSitesAux_len_shift
  advQuerySitesAux_append advQuerySitesAux_len_shift)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec (PureExec fetch_of_slice
  pureExec_branch_eq pureExec_branch_lt pureExec_const pureExec_copy pureExec_jump
  pureExec_runPureSeq pureSeqOK pureSeqStep pureSeqStepOK runPureSeq runPureSeq_mem_eq
  runPureSeq_pc runPureSeq_queries runPureSeq_regs_eq runPureSeq_time runPureSeq_touched_subset
  shiftPrefixCode_exec_fits)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase (clampDhSecretsResp clampScalar25519_32)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (packBits_length unpackWords_length
  wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)

/-! ## §1. Gadget Code Definitions & Static Metrics -/

public section

/-- 7-instruction helper reading bit `s2` from `mem[0..]` into `s7` (`0` or `1`) and leaving
`s5 = 1`; touches only `s5, s6, s7` and `mem[s2 / w]`. -/
@[expose] def readBitCode {r : ℕ} (w : ℕ) : RAMProgram (r + 8) :=
  [ .const s5 w,
    .bin .div s6 s2 s5,
    .load s7 s6,
    .bin .mod s5 s2 s5,
    .bin .shiftRight s7 s7 s5,
    .const s5 1,
    .bin .and s7 s7 s5 ]

/-- 11-instruction helper clearing bit `s4 + off` in `mem[0..]`; touches only `s5, s6, s7` and
`mem[(s4 + off) / w]`. -/
@[expose] def clearBitCode {r : ℕ} (w off : ℕ) : RAMProgram (r + 8) :=
  [ .const s5 off,
    .bin .add s5 s4 s5,
    .const s6 w,
    .bin .div s7 s5 s6,
    .bin .mod s5 s5 s6,
    .const s6 1,
    .bin .shiftLeft s5 s6 s5,
    .load s6 s7,
    .bin .and s5 s6 s5,
    .bin .sub s6 s6 s5,
    .store s7 s6 ]

/-- 10-instruction helper setting bit `s4 + off` in `mem[0..]`; touches only `s5, s6, s7` and
`mem[(s4 + off) / w]`. -/
@[expose] def setBitCode {r : ℕ} (w off : ℕ) : RAMProgram (r + 8) :=
  [ .const s5 off,
    .bin .add s5 s4 s5,
    .const s6 w,
    .bin .div s7 s5 s6,
    .bin .mod s5 s5 s6,
    .const s6 1,
    .bin .shiftLeft s5 s6 s5,
    .load s6 s7,
    .bin .or s6 s6 s5,
    .store s7 s6 ]

/-- 96-instruction in-place RFC 7748 clamping gadget on `mem[0 .. wordsFor w outLen)` with
`s0 = 0`, `s1 = outLen`, placed at `basePC` and exiting at `basePC + 96`. Zero `.query`,
`.halt`, or `.macro` instructions. -/
@[expose] def clampDhSecretsCode {r : ℕ} (w basePC : ℕ) : RAMProgram (r + 8) :=
  -- Offsets 0..9 (10 instrs): tag check (`outLen ≥ 10 ∧ mem[0] &&& 1023 == 215`) & loop init
  [ .const s5 10,
    .branch (.lt s1 s5) (basePC + 96),
    .load s6 s0,
    .const s5 1023,
    .bin .and s6 s6 s5,
    .const s5 215,
    .branch (.eq s6 s5) (basePC + 8),
    .jump (basePC + 96),
    .const s2 10,
    .const s3 3,
  -- Offsets 10..22 (13 instrs): outer `listLoop` over 3 `List Bytes` fields
    .const s5 0,
    .branch (.eq s3 s5) (basePC + 96) ] ++
  readBitCode w ++
  [ .bin .add s2 s2 s5,
    .branch (.eq s7 s5) (basePC + 23),
    .bin .sub s3 s3 s5,
    .jump (basePC + 10),
  -- Offsets 23..37 (15 instrs): inner `Bytes` scan `elemLoop`
    .copy s4 s2 ] ++
  readBitCode w ++
  [ .branch (.eq s7 s5) (basePC + 35),
    .bin .add s2 s2 s5,
    .bin .sub s5 s2 s4,
    .jump (basePC + 38),
    .const s5 9,
    .bin .add s2 s2 s5,
    .jump (basePC + 24),
  -- Offsets 38..40 (3 instrs): check `pos - byteStart == 289` (`sk.length == 32`)
    .const s6 289,
    .branch (.eq s5 s6) (basePC + 41),
    .jump (basePC + 10) ] ++
  -- Offsets 41..94 (54 instrs): 5-bit RFC 7748 clamp on byte 0 (bits 0..2) and byte 31 (bits 6..7)
  clearBitCode w 1 ++
  clearBitCode w 2 ++
  clearBitCode w 3 ++
  setBitCode w 286 ++
  clearBitCode w 287 ++
  -- Offset 95 (1 instr): return to `listLoop`
  [ .jump (basePC + 10) ]

@[simp] theorem clampDhSecretsCode_length {r : ℕ} (w basePC : ℕ) :
    (clampDhSecretsCode (r := r) w basePC).length = 96 := rfl

theorem clampDhSecretsCode_querySites {r : ℕ} (w basePC pc : ℕ) :
    (advQuerySitesAux pc (clampDhSecretsCode (r := r) w basePC)).length = 0 := rfl

theorem clampDhSecretsCode_haltSites {r : ℕ} (w basePC pc : ℕ) :
    (advHaltSitesAux pc (clampDhSecretsCode (r := r) w basePC)).length = 0 := rfl

/-- Keygen HNDL Hop-1 prologue (112 instructions): identical to `hndlHop1FsPrologue` on `0..110`,
replacing the terminal `.halt s0 s1` at `pc = 111` with `.jump clampPC` so `shiftLift8 112`
keeps offset `112 < 128`. -/
@[expose] def hndlKeygenHop1FsPrologue {r : ℕ} (w qStart corrBase clampPC : ℕ) :
    RAMProgram (r + 8) :=
  (hndlHop1FsPrologue w qStart corrBase).dropLast ++ [.jump clampPC]

@[simp] theorem hndlKeygenHop1FsPrologue_length {r : ℕ} (w qStart corrBase clampPC : ℕ) :
    (hndlKeygenHop1FsPrologue (r := r) w qStart corrBase clampPC).length = 112 := rfl

theorem hndlKeygenHop1FsPrologue_querySites {r : ℕ} (w qStart corrBase clampPC pc : ℕ) :
    (advQuerySitesAux pc (hndlKeygenHop1FsPrologue (r := r) w qStart corrBase clampPC)).length = 1 :=
  rfl

theorem hndlKeygenHop1FsPrologue_haltSites {r : ℕ} (w qStart corrBase clampPC pc : ℕ) :
    (advHaltSitesAux pc (hndlKeygenHop1FsPrologue (r := r) w qStart corrBase clampPC)).length = 1 :=
  rfl

theorem hndlKeygenHop1FsPrologue_getElem?_lt111 {r : ℕ} (w qStart corrBase clampPC j : ℕ)
    (hj : j < 111) :
    (hndlKeygenHop1FsPrologue (r := r) w qStart corrBase clampPC)[j]? =
      (hndlHop1FsPrologue (r := r) w qStart corrBase)[j]? := by
  unfold hndlKeygenHop1FsPrologue
  have hL : ((hndlHop1FsPrologue (r := r) w qStart corrBase).dropLast).length = 111 := by
    rw [List.length_dropLast, hndlHop1FsPrologue_length]
  rw [List.getElem?_append_left (by omega), List.getElem?_dropLast,
    ite_eq_left_iff.mpr (by intro h; exfalso; rw [hndlHop1FsPrologue_length] at h; omega)]

theorem hndlKeygenHop1FsPrologue_getElem?_111 {r : ℕ} (w qStart corrBase clampPC : ℕ) :
    (hndlKeygenHop1FsPrologue (r := r) w qStart corrBase clampPC)[111]? = some (.jump clampPC) := by
  unfold hndlKeygenHop1FsPrologue
  have hL : ((hndlHop1FsPrologue (r := r) w qStart corrBase).dropLast).length = 111 := by
    rw [List.length_dropLast, hndlHop1FsPrologue_length]
  rw [List.getElem?_append_right (by omega), hL]; rfl

end

/-! ## §2. Relocation Bound for `pre.length < 128` and `pre.length + post.length < 256` -/

private theorem natToBits_length_le_add9 (n off : ℕ) (hoff : off < 256) :
    (natToBits (n + off)).length ≤ (natToBits n).length + 9 := by
  have hLen : ∀ k m, m < 2 ^ k → (natToBits m).length ≤ k := by
    intro k
    induction k with
    | zero =>
        intro m hm
        have hm0 : m = 0 := by omega
        subst hm0
        rw [natToBits]
        simp
    | succ k ih =>
        intro m hm
        cases m with
        | zero => simp [natToBits]
        | succ m' =>
            simp only [natToBits, List.length_cons]
            rw [Nat.pow_succ] at hm
            exact Nat.succ_le_succ (ih _ (by omega))
  have hPow : ∀ m, m < 2 ^ (natToBits m).length := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        cases m with
        | zero => simp [natToBits]
        | succ m' =>
            simp only [natToBits, List.length_cons, Nat.pow_succ]
            have hrec := ih _ (Nat.div_lt_self (Nat.succ_pos _) (by decide : 1 < 2))
            omega
  refine hLen ((natToBits n).length + 9) (n + off) ?_
  have hn := hPow n
  have h1 : 1 ≤ 2 ^ (natToBits n).length := Nat.one_le_pow _ _ (by decide)
  rw [Nat.pow_add, show (2 : ℕ) ^ 9 = 512 by decide]
  omega

private theorem dropLast_instrSum_le' {r : ℕ} (p : RAMProgram r) :
    (p.dropLast.map ramInstrBits).sum ≤ (p.map ramInstrBits).sum := by
  induction p with
  | nil => simp
  | cons a l ih =>
      cases l with
      | nil => simp
      | cons b l' =>
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b l'), List.map_cons,
            List.sum_cons] at ih ⊢
          omega

private theorem dropLast_querySites_le' {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r),
      (advQuerySitesAux pc p.dropLast).length ≤ (advQuerySitesAux pc p).length
  | _, [] => le_rfl
  | _, [_] => Nat.zero_le _
  | pc, i :: j :: rest => by
      have ih := dropLast_querySites_le' (pc + 1) (j :: rest)
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil j rest)]
      cases i <;> simp only [advQuerySitesAux, List.length_cons] at ih ⊢ <;> omega

private theorem dropLast_haltSites_le' {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r),
      (advHaltSitesAux pc p.dropLast).length ≤ (advHaltSitesAux pc p).length
  | _, [] => le_rfl
  | _, [_] => Nat.zero_le _
  | pc, i :: j :: rest => by
      have ih := dropLast_haltSites_le' (pc + 1) (j :: rest)
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil j rest)]
      cases i <;> simp only [advHaltSitesAux, List.length_cons] at ih ⊢ <;> omega

public theorem prepend_dropLast_append_relocPhaseBitsTight_le_256 {r : ℕ} (hr : r ≤ 248)
    (pre post : RAMProgram (r + 8)) (hPreLt : pre.length < 128)
    (hSumLen : pre.length + post.length < 256) (p : RAMProgram r) :
    relocPhaseBitsTight (pre ++ shiftLift8 pre.length p.dropLast ++ post) ≤
      relocPhaseBitsTight p + 16 * p.length + (pre.map ramInstrBits).sum +
        (post.map ramInstrBits).sum + 443 * (pre.length + post.length) +
        4929 * ((advQuerySitesAux 0 pre).length + (advQuerySitesAux 0 post).length) +
        1409 * ((advHaltSitesAux 0 pre).length + (advHaltSitesAux 0 post).length) + 42 := by
  have hr8 : natFieldBits (r + 8) ≤ 20 :=
    (natFieldBits_le_of_lt_pow (k := 9) (by omega)).trans (by decide)
  have hDropLen : p.dropLast.length ≤ p.length := by simp
  have hTotalLen : (pre ++ shiftLift8 pre.length p.dropLast ++ post).length ≤
      p.length + (pre.length + post.length) := by
    simp only [List.length_append, shiftLift8_length]; omega
  have hLenF : natFieldBits (pre ++ shiftLift8 pre.length p.dropLast ++ post).length ≤
      natFieldBits p.length + 18 := by
    have hMono : ∀ a b, a ≤ b → (natToBits a).length ≤ (natToBits b).length := by
      intro a
      induction a using Nat.strong_induction_on with
      | ind a ih =>
          intro b hab
          cases a with
          | zero => simp [natToBits]
          | succ a' =>
              cases b with
              | zero => omega
              | succ b' =>
                  simp only [natToBits, List.length_cons]
                  exact Nat.succ_le_succ (ih _ (Nat.div_lt_self (Nat.succ_pos _) (by decide))
                    _ (Nat.div_le_div_right hab))
    have h1 := hMono _ _ hTotalLen
    have h2 := natToBits_length_le_add9 p.length (pre.length + post.length) hSumLen
    unfold natFieldBits; omega
  have hSumDrop := (shiftLift8_instrSum_le hPreLt p.dropLast).trans
    (Nat.add_le_add (dropLast_instrSum_le' p) (Nat.mul_le_mul_left 16 hDropLen))
  have hQ : (advQuerySitesAux 0 (pre ++ shiftLift8 pre.length p.dropLast ++ post)).length ≤
      (advQuerySitesAux 0 pre).length + (advQuerySitesAux 0 p).length +
        (advQuerySitesAux 0 post).length := by
    rw [advQuerySitesAux_append, advQuerySitesAux_append,
      advQuerySitesAux_len_shift (0 + pre.length) 0,
      advQuerySitesAux_len_shift (0 + (pre ++ shiftLift8 pre.length p.dropLast).length) 0,
      shiftLift8_querySites_len]
    have := dropLast_querySites_le' 0 p; omega
  have hH : (advHaltSitesAux 0 (pre ++ shiftLift8 pre.length p.dropLast ++ post)).length ≤
      (advHaltSitesAux 0 pre).length + (advHaltSitesAux 0 p).length +
        (advHaltSitesAux 0 post).length := by
    rw [advHaltSitesAux_append, advHaltSitesAux_append,
      advHaltSitesAux_len_shift (0 + pre.length) 0,
      advHaltSitesAux_len_shift (0 + (pre ++ shiftLift8 pre.length p.dropLast).length) 0,
      shiftLift8_haltSites_len]
    have := dropLast_haltSites_le' 0 p; omega
  unfold relocPhaseBitsTight ramProgramBits
  simp only [List.length_append, shiftLift8_length, List.map_append, List.sum_append] at hLenF ⊢
  omega

/-! ## §3. Pure Bit-Level Encoding & Clamping Lemmas -/

private theorem add_eq_or_of_and_zero : ∀ a b : ℕ, a &&& b = 0 → a + b = a ||| b := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
      intro b hab
      cases a with
      | zero => simp
      | succ a' =>
          have hbit : (a' + 1) % 2 = 0 ∨ b % 2 = 0 := by
            have h0 := congrArg (fun x => x.testBit 0) hab
            simp only [Nat.testBit_zero] at h0
            rcases Nat.mod_two_eq_zero_or_one (a' + 1) with h1 | h1
            · exact Or.inl h1
            · rcases Nat.mod_two_eq_zero_or_one b with h2 | h2
              · exact Or.inr h2
              · simp [h1, h2] at h0
          have hdivAnd : (a' + 1) / 2 &&& b / 2 = 0 := by
            apply Nat.eq_of_testBit_eq; intro j
            rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two, ← Nat.testBit_and, hab]
            simp
          have hdiv := ih ((a' + 1) / 2) (Nat.div_lt_self (Nat.succ_pos _) (by decide : 1 < 2))
            (b / 2) hdivAnd
          have horDiv : ((a' + 1) ||| b) / 2 = (a' + 1) / 2 ||| b / 2 := by
            apply Nat.eq_of_testBit_eq; intro j
            rw [Nat.testBit_div_two, Nat.testBit_or, Nat.testBit_or, Nat.testBit_div_two,
              Nat.testBit_div_two]
          have horMod : ((a' + 1) ||| b) % 2 = (a' + 1) % 2 + b % 2 := by
            have htb : ((a' + 1) ||| b).testBit 0 = ((a' + 1).testBit 0 || b.testBit 0) :=
              Nat.testBit_or (a' + 1) b 0
            simp only [Nat.testBit_zero] at htb
            rcases Nat.mod_two_eq_zero_or_one (a' + 1) with h1 | h1 <;>
              rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;>
              rcases Nat.mod_two_eq_zero_or_one ((a' + 1) ||| b) with h3 | h3 <;>
              simp_all
          have ha := Nat.div_add_mod (a' + 1) 2
          have hb := Nat.div_add_mod b 2
          have hc := Nat.div_add_mod ((a' + 1) ||| b) 2
          omega

private theorem bit_set_clear_aux (v k : ℕ) :
    (v - (v &&& (1 <<< k))).testBit k = false ∧
    (∀ j, j ≠ k → (v - (v &&& (1 <<< k))).testBit j = v.testBit j) ∧
    (v ||| (1 <<< k)).testBit k = true ∧
    (∀ j, j ≠ k → (v ||| (1 <<< k)).testBit j = v.testBit j) := by
  have hMask : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
  have hAnd : v &&& 2 ^ k = if v.testBit k then 2 ^ k else 0 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases h : k = j
    · subst h; cases hv : v.testBit k <;> simp []
    · cases hv : v.testBit k <;> simp [h]
  have hClr : v - (v &&& (1 <<< k)) = v &&& (v ^^^ (1 <<< k)) := by
    rw [hMask, hAnd]
    cases hv : v.testBit k with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow]
        by_cases h : k = j
        · subst h; simp [hv]
        · simp [h]
    | true =>
        simp only [↓reduceIte]
        have hSub : (v &&& (v ^^^ 2 ^ k)) + 2 ^ k = v := by
          have hDisj : (v &&& (v ^^^ 2 ^ k)) &&& 2 ^ k = 0 := by
            apply Nat.eq_of_testBit_eq; intro j
            rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow,
              Nat.zero_testBit]
            by_cases h : k = j
            · subst h; simp [hv]
            · simp [h]
          have hOr : (v &&& (v ^^^ 2 ^ k)) ||| 2 ^ k = v := by
            apply Nat.eq_of_testBit_eq; intro j
            rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow]
            by_cases h : k = j
            · subst h; simp [hv]
            · simp [h]
          rw [add_eq_or_of_and_zero _ _ hDisj, hOr]
        omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hClr, hMask, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow]
    cases v.testBit k <;> simp
  · intro j hj
    rw [hClr, hMask, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow]
    have hne : k ≠ j := Ne.symm hj
    simp [hne]
  · rw [hMask, Nat.testBit_or, Nat.testBit_two_pow]; simp
  · intro j hj
    rw [hMask, Nat.testBit_or, Nat.testBit_two_pow]
    have hne : k ≠ j := Ne.symm hj
    simp [hne]

private theorem unpackWords_update_clear {w n p : ℕ} (hw : 0 < w) (hp : p < n) (mem : ℕ → ℕ) :
    let v := mem (p / w)
    let mem' := Function.update mem (p / w) (v - (v &&& (1 <<< (p % w))))
    unpackWords w mem' 0 n = (unpackWords w mem 0 n).set p false := by
  intro v mem'
  apply List.ext_getElem
  · rw [unpackWords_length hw, List.length_set, unpackWords_length hw]
  · intro j hj1 hj2
    have hjn : j < n := by rw [unpackWords_length hw] at hj1; exact hj1
    have hD1 : (unpackWords w mem' 0 n)[j] = (unpackWords w mem' 0 n).getD j false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]
    have hD2 : ((unpackWords w mem 0 n).set p false)[j] =
        ((unpackWords w mem 0 n).set p false).getD j false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
    rw [hD1, hD2, getD_unpackWords hw mem' 0 n j hjn, Nat.zero_add]
    by_cases hjp : j = p
    · subst hjp
      have hL : j < (unpackWords w mem 0 n).length := by rw [unpackWords_length hw]; exact hjn
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hL]
      simp only [Option.getD_some, mem', Function.update_self]
      exact (bit_set_clear_aux v (j % w)).1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjp),
        ← List.getD_eq_getElem?_getD, getD_unpackWords hw mem 0 n j hjn, Nat.zero_add]
      by_cases hdiv : j / w = p / w
      · have hmod : j % w ≠ p % w := fun hm => hjp (by
          have h1 := Nat.div_add_mod j w; have h2 := Nat.div_add_mod p w
          have h3 : w * (j / w) = w * (p / w) := congrArg (w * ·) hdiv; omega)
        simp only [mem', hdiv, Function.update_self]
        exact (bit_set_clear_aux v (p % w)).2.1 (j % w) hmod
      · simp only [mem', Function.update_of_ne hdiv]

private theorem unpackWords_update_set {w n p : ℕ} (hw : 0 < w) (hp : p < n) (mem : ℕ → ℕ) :
    let v := mem (p / w)
    let mem' := Function.update mem (p / w) (v ||| (1 <<< (p % w)))
    unpackWords w mem' 0 n = (unpackWords w mem 0 n).set p true := by
  intro v mem'
  apply List.ext_getElem
  · rw [unpackWords_length hw, List.length_set, unpackWords_length hw]
  · intro j hj1 hj2
    have hjn : j < n := by rw [unpackWords_length hw] at hj1; exact hj1
    have hD1 : (unpackWords w mem' 0 n)[j] = (unpackWords w mem' 0 n).getD j false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]
    have hD2 : ((unpackWords w mem 0 n).set p true)[j] =
        ((unpackWords w mem 0 n).set p true).getD j false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
    rw [hD1, hD2, getD_unpackWords hw mem' 0 n j hjn, Nat.zero_add]
    by_cases hjp : j = p
    · subst hjp
      have hL : j < (unpackWords w mem 0 n).length := by rw [unpackWords_length hw]; exact hjn
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hL]
      simp only [Option.getD_some, mem', Function.update_self]
      exact (bit_set_clear_aux v (j % w)).2.2.1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjp),
        ← List.getD_eq_getElem?_getD, getD_unpackWords hw mem 0 n j hjn, Nat.zero_add]
      by_cases hdiv : j / w = p / w
      · have hmod : j % w ≠ p % w := fun hm => hjp (by
          have h1 := Nat.div_add_mod j w; have h2 := Nat.div_add_mod p w
          have h3 : w * (j / w) = w * (p / w) := congrArg (w * ·) hdiv; omega)
        simp only [mem', hdiv, Function.update_self]
        exact (bit_set_clear_aux v (p % w)).2.2.2 (j % w) hmod
      · simp only [mem', Function.update_of_ne hdiv]

private theorem testBit_bitsToNat (bs : List Bool) (j : ℕ) :
    (bitsToNat bs).testBit j = bs.getD j false := by
  induction bs generalizing j with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
      cases j with
      | zero =>
          simp only [bitsToNat, List.getD_cons_zero]
          cases b <;> simp [Nat.testBit_zero]
      | succ j' =>
          simp only [bitsToNat, List.getD_cons_succ]
          cases b with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.testBit_succ,
                Nat.mul_div_right _ (by decide : 0 < 2)]
              exact ih j'
          | true =>
              simp only [↓reduceIte, Nat.testBit_succ,
                show (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs by omega]
              exact ih j'

private theorem mem0_and_1023_eq_bitsToNat (w n : ℕ) (hw10 : 10 ≤ w) (hn10 : 10 ≤ n) (mem : ℕ → ℕ) :
    mem 0 &&& 1023 = bitsToNat ((unpackWords w mem 0 n).take 10) := by
  have hw0 : 0 < w := by omega
  have hLen : ((unpackWords w mem 0 n).take 10).length = 10 := by
    rw [List.length_take, unpackWords_length hw0]; omega
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_bitsToNat, Nat.testBit_and]
  by_cases hj : j < 10
  · have h1023 : (1023 : ℕ).testBit j = true := by interval_cases j <;> decide
    rw [h1023, Bool.and_true]
    have hTake : ((unpackWords w mem 0 n).take 10).getD j false =
        (unpackWords w mem 0 n).getD j false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
    rw [hTake, getD_unpackWords hw0 mem 0 n j (by omega), Nat.zero_add,
      Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · have h1023 : (1023 : ℕ).testBit j = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 1023 < 2 ^ 10)
          (Nat.pow_le_pow_right (by decide) (by omega)))]
      rfl
    rw [h1023, Bool.and_false, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [hLen]; omega)]; rfl

private theorem enc_nat_small :
    BitCodec.encode (0 : ℕ) = [false, false] ∧
    BitCodec.encode (1 : ℕ) = [true, true, false, false] ∧
    BitCodec.encode (2 : ℕ) = [true, false, true, true, false, false] ∧
    BitCodec.encode (3 : ℕ) = [true, true, true, true, false, false] ∧
    BitCodec.encode (4 : ℕ) = [true, false, true, false, true, true, false, false] ∧
    BitCodec.encode (5 : ℕ) = [true, true, true, false, true, true, false, false] ∧
    BitCodec.encode (6 : ℕ) = [true, false, true, true, true, true, false, false] ∧
    BitCodec.encode (7 : ℕ) = [true, true, true, true, true, true, false, false] ∧
    BitCodec.encode (8 : ℕ) = [true, false, true, false, true, false, true, true, false, false] ∧
    BitCodec.encode (9 : ℕ) = [true, true, true, false, true, false, true, true, false, false] ∧
    BitCodec.encode (10 : ℕ) = [true, false, true, true, true, false, true, true, false, false] := by
  have h0 : natToBits 0 = [] := by rw [natToBits]
  have h1 : natToBits 1 = [true] := by rw [natToBits]; simp [h0]
  have h2 : natToBits 2 = [false, true] := by rw [natToBits]; simp [h1]
  have h3 : natToBits 3 = [true, true] := by rw [natToBits]; simp [h1]
  have h4 : natToBits 4 = [false, false, true] := by rw [natToBits]; simp [h2]
  have h5 : natToBits 5 = [true, false, true] := by rw [natToBits]; simp [h2]
  have h6 : natToBits 6 = [false, true, true] := by rw [natToBits]; simp [h3]
  have h7 : natToBits 7 = [true, true, true] := by rw [natToBits]; simp [h3]
  have h8 : natToBits 8 = [false, false, false, true] := by rw [natToBits]; simp [h4]
  have h9 : natToBits 9 = [true, false, false, true] := by rw [natToBits]; simp [h4]
  have h10 : natToBits 10 = [false, true, false, true] := by rw [natToBits]; simp [h5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [BitCodec.encode, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem enc_nat_9_eq :
    BitCodec.encode (9 : ℕ) = [true, true, true, false, true, false, true, true, false, false] :=
  enc_nat_small.2.2.2.2.2.2.2.2.2.1

private theorem bitsToNat_enc_9 : bitsToNat (BitCodec.encode (9 : ℕ)) = 215 := by
  rw [enc_nat_9_eq]; decide

private theorem encode_keyIndResponse_tag9_iff (ans : KeyIndResponse) :
    (10 ≤ (BitCodec.encode ans).length ∧ bitsToNat ((BitCodec.encode ans).take 10) = 215) ↔
      ∃ a b c d, ans = .dhSecretsResp a b c d := by
  have ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := enc_nat_small
  have hBit : ∀ (bs : List Bool) (j : ℕ), j < 10 →
      (bitsToNat (bs.take 10)).testBit j = bs.getD j false := fun bs j hj => by
    rw [testBit_bitsToNat]; simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
  constructor
  · intro ⟨hLen, hTag⟩
    cases ans with
    | dhSecretsResp a b c d => exact ⟨a, b, c, d, rfl⟩
    | noneResp =>
        exfalso
        change 10 ≤ (BitCodec.encode (0 : ℕ)).length at hLen
        rw [e0] at hLen; simp at hLen
    | acceptFreshResp =>
        exfalso
        change 10 ≤ (BitCodec.encode (7 : ℕ)).length at hLen
        rw [e7] at hLen; simp at hLen
    | initPrinResp a b =>
        exfalso
        have h2 := congrArg (fun x => x.testBit 2) hTag
        rw [hBit _ 2 (by decide)] at h2
        change ((BitCodec.encode (1 : ℕ) ++ _) ++ _).getD 2 false = _ at h2
        rw [e1] at h2; simp at h2; exact absurd h2 (by decide)
    | pkResp pk =>
        exfalso
        have h1 := congrArg (fun x => x.testBit 1) hTag
        rw [hBit _ 1 (by decide)] at h1
        change (BitCodec.encode (2 : ℕ) ++ _).getD 1 false = _ at h1
        rw [e2] at h1; simp at h1; exact absurd h1 (by decide)
    | corrResp a b =>
        exfalso
        have h3 := congrArg (fun x => x.testBit 3) hTag
        rw [hBit _ 3 (by decide)] at h3
        change ((BitCodec.encode (3 : ℕ) ++ _) ++ _).getD 3 false = _ at h3
        rw [e3] at h3; simp at h3; exact absurd h3 (by decide)
    | bundleResp b =>
        exfalso
        have h1 := congrArg (fun x => x.testBit 1) hTag
        rw [hBit _ 1 (by decide)] at h1
        change (BitCodec.encode (4 : ℕ) ++ _).getD 1 false = _ at h1
        rw [e4] at h1; simp at h1; exact absurd h1 (by decide)
    | hdrResp h' =>
        exfalso
        have h5 := congrArg (fun x => x.testBit 5) hTag
        rw [hBit _ 5 (by decide)] at h5
        change (BitCodec.encode (5 : ℕ) ++ _).getD 5 false = _ at h5
        rw [e5] at h5; simp at h5; exact absurd h5 (by decide)
    | initUnfreshResp k h' =>
        exfalso
        have h1 := congrArg (fun x => x.testBit 1) hTag
        rw [hBit _ 1 (by decide)] at h1
        change ((BitCodec.encode (6 : ℕ) ++ _) ++ _).getD 1 false = _ at h1
        rw [e6] at h1; simp at h1; exact absurd h1 (by decide)
    | drKeyResp k =>
        exfalso
        have h1 := congrArg (fun x => x.testBit 1) hTag
        rw [hBit _ 1 (by decide)] at h1
        change (BitCodec.encode (8 : ℕ) ++ _).getD 1 false = _ at h1
        rw [e8] at h1; simp at h1; exact absurd h1 (by decide)
    | spkSkResp sk =>
        exfalso
        have h1 := congrArg (fun x => x.testBit 1) hTag
        rw [hBit _ 1 (by decide)] at h1
        change (BitCodec.encode (10 : ℕ) ++ _).getD 1 false = _ at h1
        rw [e10] at h1; simp at h1; exact absurd h1 (by decide)
  · rintro ⟨a, b, c, d, rfl⟩
    have hEnc : BitCodec.encode (KeyIndResponse.dhSecretsResp a b c d) =
        BitCodec.encode (9 : ℕ) ++ (BitCodec.encode a ++ BitCodec.encode b ++ BitCodec.encode c ++
          BitCodec.encode d) := by
      change BitCodec.encode (9 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b ++ BitCodec.encode c ++
        BitCodec.encode d = _
      simp [List.append_assoc]
    rw [hEnc, List.length_append, List.take_left' (by rw [enc_nat_9_eq]; rfl)]
    exact ⟨by rw [enc_nat_9_eq]; simp, bitsToNat_enc_9⟩

private theorem encode_byte_length (b : UInt8) : (BitCodec.encode b).length = 8 := by
  simp [BitCodec.encode]

private theorem encode_bytes_length (sk : Bytes) : (BitCodec.encode sk).length = 9 * sk.length + 1 := by
  induction sk with
  | nil => rfl
  | cons b rest ih =>
      change (true :: BitCodec.encode b ++ BitCodec.encode rest).length = _
      rw [List.length_append, List.length_cons, encode_byte_length, ih]
      simp; omega

private theorem encode_clampScalar25519_32_length (sk : Bytes) :
    (BitCodec.encode (clampScalar25519_32 sk)).length = (BitCodec.encode sk).length := by
  unfold clampScalar25519_32
  split_ifs with h32
  · have hlen : sk.length = 32 := by simpa using h32
    rw [encode_bytes_length, encode_bytes_length, hlen]
    unfold SignalPqxdh.clampScalar25519 SignalPqxdh.fitBytesRef
    simp [hlen]
  · rfl

private theorem encode_list_clamp_length (xs : List Bytes) :
    (BitCodec.encode (xs.map clampScalar25519_32)).length = (BitCodec.encode xs).length := by
  induction xs with
  | nil => rfl
  | cons sk rest ih =>
      change (true :: BitCodec.encode (clampScalar25519_32 sk) ++
        BitCodec.encode (rest.map clampScalar25519_32)).length =
        (true :: BitCodec.encode sk ++ BitCodec.encode rest).length
      simp only [List.length_cons, List.length_append, encode_clampScalar25519_32_length, ih]

public theorem encode_clampDhSecretsResp_length (ans : KeyIndResponse) :
    (BitCodec.encode (clampDhSecretsResp ans)).length = (BitCodec.encode ans).length := by
  cases ans with
  | dhSecretsResp a b c d =>
      change (BitCodec.encode (9 : ℕ) ++ BitCodec.encode (a.map clampScalar25519_32) ++
        BitCodec.encode (b.map clampScalar25519_32) ++ BitCodec.encode (c.map clampScalar25519_32) ++
        BitCodec.encode d).length =
        (BitCodec.encode (9 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b ++ BitCodec.encode c ++
          BitCodec.encode d).length
      simp only [List.length_append, encode_list_clamp_length]
  | _ => rfl

private theorem encode_byte_clamp0 (b : UInt8) :
    (((BitCodec.encode b).set 0 false).set 1 false).set 2 false =
      BitCodec.encode (b &&& 0xF8 : UInt8) := by
  apply List.ext_getElem
  · simp [BitCodec.encode]
  · intro i hi1 hi2
    have hi : i < 8 := by simp [BitCodec.encode] at hi1; exact hi1
    interval_cases i <;>
      simp [BitCodec.encode, UInt8.toBitVec_and]

private theorem encode_byte_clamp31 (b : UInt8) :
    ((BitCodec.encode b).set 6 true).set 7 false =
      BitCodec.encode ((b &&& 0x7F) ||| 0x40 : UInt8) := by
  apply List.ext_getElem
  · simp [BitCodec.encode]
  · intro i hi1 hi2
    have hi : i < 8 := by simp [BitCodec.encode] at hi1; exact hi1
    interval_cases i <;>
      simp [BitCodec.encode, UInt8.toBitVec_and, UInt8.toBitVec_or, 
        ]

private theorem list_set_append_mid {α : Type} (pre mid suf : List α) (i : ℕ) (v : α)
    (hi : i < mid.length) :
    (pre ++ mid ++ suf).set (pre.length + i) v = pre ++ mid.set i v ++ suf := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    by_cases h1 : j = pre.length + i
    · subst h1
      rw [List.getElem_set_self, List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by omega)]
      simp
    · rw [List.getElem_set_ne (Ne.symm h1)]
      by_cases hpre : j < pre.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hpre,
          List.getElem_append_left (by simp; omega), List.getElem_append_left hpre]
      · by_cases hmid : j < pre.length + mid.length
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
            List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
            List.getElem_set_ne (by omega)]
        · rw [List.getElem_append_right (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp

private theorem encode_bytes_append_split (xs ys : Bytes) :
    BitCodec.encode (xs ++ ys) =
      (xs.flatMap fun b => true :: BitCodec.encode b) ++ BitCodec.encode ys := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
      change true :: BitCodec.encode b ++ BitCodec.encode (rest ++ ys) = _
      rw [ih]; simp [List.append_assoc]

private theorem flatMap_byte_len (xs : Bytes) :
    (xs.flatMap fun b => true :: BitCodec.encode b).length = 9 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, encode_byte_length,
        ih]; omega

private theorem encode_clamp32_five_flips (pre suf : List Bool) (sk : Bytes) (h32 : sk.length = 32) :
    let bs0 := pre ++ BitCodec.encode sk ++ suf
    let p := pre.length
    (((((bs0.set (p + 1) false).set (p + 2) false).set (p + 3) false).set (p + 286) true).set
      (p + 287) false) =
      pre ++ BitCodec.encode (SignalPqxdh.clampScalar25519 sk) ++ suf := by
  obtain ⟨b0, rest, rfl⟩ : ∃ b0 rest, sk = b0 :: rest := by
    cases sk with | nil => simp at h32 | cons b r => exact ⟨b, r, rfl⟩
  have hRest : rest.length = 31 := by simpa using h32
  let mid := rest.take 30
  have hMid : mid.length = 30 := by simp [mid, hRest]
  obtain ⟨b31, hRestEq⟩ : ∃ b31, rest = mid ++ [b31] := by
    have hDrop : (rest.drop 30).length = 1 := by simp [hRest]
    cases hd : rest.drop 30 with
    | nil => simp [hd] at hDrop
    | cons b31 tl =>
        cases tl with
        | nil => exact ⟨b31, by rw [← List.take_append_drop 30 rest, hd]⟩
        | cons _ _ => simp [hd] at hDrop
  rw [hRestEq]
  have hFit : SignalPqxdh.fitBytesRef 32 (b0 :: (mid ++ [b31])) = b0 :: (mid ++ [b31]) := by
    unfold SignalPqxdh.fitBytesRef
    have hL : (b0 :: (mid ++ [b31])).length = 32 := by simp [hMid]
    rw [hL, Nat.sub_self, List.replicate_zero, List.append_nil, List.take_of_length_le (by omega)]
  have hClamp : SignalPqxdh.clampScalar25519 (b0 :: (mid ++ [b31])) =
      (b0 &&& 0xF8) :: (mid ++ [(b31 &&& 0x7F) ||| 0x40]) := by
    unfold SignalPqxdh.clampScalar25519; dsimp only
    rw [hFit]
    have hD31 : (b0 :: (mid ++ [b31])).drop 31 = [b31] := by
      simp [List.drop_succ_cons, hMid]
    have hT30 : ((b0 :: (mid ++ [b31])).drop 1).take 30 = mid := by
      simp [hMid]
    rw [hD31, hT30]; simp
  rw [hClamp]
  have hEncSk : ∀ x y : UInt8,
      BitCodec.encode (x :: (mid ++ [y])) =
        (true :: BitCodec.encode x) ++ (mid.flatMap fun b => true :: BitCodec.encode b) ++
          (true :: BitCodec.encode y) ++ [false] := fun x y => by
    change true :: BitCodec.encode x ++ BitCodec.encode (mid ++ [y]) = _
    rw [encode_bytes_append_split]
    have hSingle : BitCodec.encode ([y] : Bytes) = (true :: BitCodec.encode y) ++ [false] := rfl
    rw [hSingle]; simp [List.append_assoc]
  rw [hEncSk b0 b31, hEncSk (b0 &&& 0xF8) ((b31 &&& 0x7F) ||| 0x40)]
  let midBits := mid.flatMap fun b => true :: BitCodec.encode b
  have hMidBitsLen : midBits.length = 270 := by
    dsimp only [midBits]; rw [flatMap_byte_len, hMid]
  have hb0Len : (BitCodec.encode b0).length = 8 := encode_byte_length b0
  have hb31Len : (BitCodec.encode b31).length = 8 := encode_byte_length b31
  have hFlip0 :
      ((((pre ++ [true] ++ BitCodec.encode b0 ++ (midBits ++ [true] ++ BitCodec.encode b31 ++ [false] ++ suf)).set
          (pre.length + 1) false).set (pre.length + 2) false).set (pre.length + 3) false) =
        pre ++ [true] ++ BitCodec.encode (b0 &&& 0xF8) ++
          (midBits ++ [true] ++ BitCodec.encode b31 ++ [false] ++ suf) := by
    have hP1 : pre.length + 1 = (pre ++ [true]).length + 0 := by simp
    have hP2 : pre.length + 2 = (pre ++ [true]).length + 1 := by simp
    have hP3 : pre.length + 3 = (pre ++ [true]).length + 2 := by simp
    rw [hP1, list_set_append_mid _ _ _ 0 false (by omega),
      hP2, list_set_append_mid _ _ _ 1 false (by simp [hb0Len]),
      hP3, list_set_append_mid _ _ _ 2 false (by simp [hb0Len]), encode_byte_clamp0]
  have hFlip31 :
      (((pre ++ [true] ++ BitCodec.encode (b0 &&& 0xF8) ++ midBits ++ [true]) ++
          BitCodec.encode b31 ++ ([false] ++ suf)).set (pre.length + 286) true).set
          (pre.length + 287) false =
        (pre ++ [true] ++ BitCodec.encode (b0 &&& 0xF8) ++ midBits ++ [true]) ++
          BitCodec.encode ((b31 &&& 0x7F) ||| 0x40) ++ ([false] ++ suf) := by
    have hPrefLen : (pre ++ [true] ++ BitCodec.encode (b0 &&& 0xF8) ++ midBits ++ [true]).length =
        pre.length + 280 := by
      simp [hMidBitsLen]
    have hP6 : pre.length + 286 =
        (pre ++ [true] ++ BitCodec.encode (b0 &&& 0xF8) ++ midBits ++ [true]).length + 6 := by omega
    have hP7 : pre.length + 287 =
        (pre ++ [true] ++ BitCodec.encode (b0 &&& 0xF8) ++ midBits ++ [true]).length + 7 := by omega
    rw [hP6, list_set_append_mid _ _ _ 6 true (by omega),
      hP7, list_set_append_mid _ _ _ 7 false (by simp [hb31Len]), encode_byte_clamp31]
  have hReassoc1 :
      pre ++ ((true :: BitCodec.encode b0) ++ midBits ++ (true :: BitCodec.encode b31) ++ [false]) ++ suf =
        pre ++ [true] ++ BitCodec.encode b0 ++ (midBits ++ [true] ++ BitCodec.encode b31 ++ [false] ++ suf) := by
    simp [List.append_assoc]
  have hReassoc2 :
      pre ++ [true] ++ BitCodec.encode (b0 &&& 0xF8) ++
          (midBits ++ [true] ++ BitCodec.encode b31 ++ [false] ++ suf) =
        (pre ++ [true] ++ BitCodec.encode (b0 &&& 0xF8) ++ midBits ++ [true]) ++
          BitCodec.encode b31 ++ ([false] ++ suf) := by
    simp [List.append_assoc]
  have hReassoc3 :
      (pre ++ [true] ++ BitCodec.encode (b0 &&& 0xF8) ++ midBits ++ [true]) ++
          BitCodec.encode ((b31 &&& 0x7F) ||| 0x40) ++ ([false] ++ suf) =
        pre ++ ((true :: BitCodec.encode (b0 &&& 0xF8)) ++ midBits ++
          (true :: BitCodec.encode ((b31 &&& 0x7F) ||| 0x40)) ++ [false]) ++ suf := by
    simp [List.append_assoc]
  dsimp only
  rw [hReassoc1, hFlip0, hReassoc2, hFlip31, hReassoc3]

/-! ## §4. Sub-Block Execution Proofs (`readBitCode`, `clearBitCode`, `setBitCode`) -/

@[local simp] private theorem s0_val {r : ℕ} : (s0 (r := r)).val = r := rfl
@[local simp] private theorem s1_val {r : ℕ} : (s1 (r := r)).val = r + 1 := rfl
@[local simp] private theorem s2_val {r : ℕ} : (s2 (r := r)).val = r + 2 := rfl
@[local simp] private theorem s3_val {r : ℕ} : (s3 (r := r)).val = r + 3 := rfl
@[local simp] private theorem s4_val {r : ℕ} : (s4 (r := r)).val = r + 4 := rfl
@[local simp] private theorem s5_val {r : ℕ} : (s5 (r := r)).val = r + 5 := rfl
@[local simp] private theorem s6_val {r : ℕ} : (s6 (r := r)).val = r + 6 := rfl
@[local simp] private theorem s7_val {r : ℕ} : (s7 (r := r)).val = r + 7 := rfl
@[local simp] private theorem emb8_val {r : ℕ} (j : Fin r) : (emb8 j).val = j.val := rfl
@[local simp] private theorem emb8_val_ne_add {r : ℕ} (j : Fin r) (k : ℕ) : (j.val = r + k) = False := eq_false (by omega)
@[local simp] private theorem add_ne_emb8_val {r : ℕ} (j : Fin r) (k : ℕ) : (r + k = j.val) = False := eq_false (by omega)
@[local simp] private theorem emb8_val_ne_r {r : ℕ} (j : Fin r) : (j.val = r) = False := eq_false (by omega)
@[local simp] private theorem r_ne_emb8_val {r : ℕ} (j : Fin r) : (r = j.val) = False := eq_false (by omega)
@[local simp] private theorem fin_eq_iff_val {r : ℕ} {a b : Fin (r + 8)} :
    (a = b) ↔ a.val = b.val := Fin.ext_iff

private theorem div_lt_wordsFor_cl {w pos len : ℕ} (hw0 : 0 < w) (hPos : pos < len) :
    pos / w < wordsFor w len := by
  unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
  have h1 : pos / w * w ≤ pos := Nat.div_mul_le_self _ _
  have h2 : (pos / w + 1) * w = pos / w * w + w := by rw [Nat.add_mul, one_mul]
  exact Nat.lt_of_lt_of_le (Nat.lt_add_one (pos / w)) ((Nat.le_div_iff_mul_le hw0).mpr (by omega))

-- O(1) index & slice lemmas for `clampDhSecretsCode` (avoids whnf expansion of 96-instr append chain).
private theorem clampDh_get_lt12 {r : ℕ} (w basePC j : ℕ) (hj : j < 12) :
    (clampDhSecretsCode (r := r) w basePC)[j]? =
      ([ .const s5 10, .branch (.lt s1 s5) (basePC + 96), .load s6 s0, .const s5 1023,
         .bin .and s6 s6 s5, .const s5 215, .branch (.eq s6 s5) (basePC + 8),
         .jump (basePC + 96), .const s2 10, .const s3 3, .const s5 0,
         .branch (.eq s3 s5) (basePC + 96) ] : RAMProgram (r + 8))[j]? := by
  unfold clampDhSecretsCode; simp only [List.append_assoc]
  rw [List.getElem?_append_left (by simp; omega)]

private theorem clampDh_slice_12 {r : ℕ} (w basePC j : ℕ) (hj : j < 7) :
    (clampDhSecretsCode (r := r) w basePC)[12 + j]? = (readBitCode (r := r) w)[j]? := by
  unfold clampDhSecretsCode; simp only [List.append_assoc]
  rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp [readBitCode]; omega)]
  simp

private theorem clampDh_get_19_23 {r : ℕ} (w basePC j : ℕ) (hj : j < 5) :
    (clampDhSecretsCode (r := r) w basePC)[19 + j]? =
      ([ .bin .add s2 s2 s5, .branch (.eq s7 s5) (basePC + 23), .bin .sub s3 s3 s5,
         .jump (basePC + 10), .copy s4 s2 ] : RAMProgram (r + 8))[j]? := by
  unfold clampDhSecretsCode; simp only [List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_left (by simp [readBitCode]; omega)]
  simp [readBitCode, show 19 + j - 12 - 7 = j by omega]

private theorem clampDh_slice_24 {r : ℕ} (w basePC j : ℕ) (hj : j < 7) :
    (clampDhSecretsCode (r := r) w basePC)[24 + j]? = (readBitCode (r := r) w)[j]? := by
  unfold clampDhSecretsCode; simp only [List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_left (by simp [readBitCode]; omega)]
  simp [readBitCode, show 24 + j - 12 - 7 - 5 = j by omega]

private theorem clampDh_get_31_40 {r : ℕ} (w basePC j : ℕ) (hj : j < 10) :
    (clampDhSecretsCode (r := r) w basePC)[31 + j]? =
      ([ .branch (.eq s7 s5) (basePC + 35), .bin .add s2 s2 s5, .bin .sub s5 s2 s4,
         .jump (basePC + 38), .const s5 9, .bin .add s2 s2 s5, .jump (basePC + 24),
         .const s6 289, .branch (.eq s5 s6) (basePC + 41),
         .jump (basePC + 10) ] : RAMProgram (r + 8))[j]? := by
  unfold clampDhSecretsCode; simp only [List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_left (by simp [readBitCode]; omega)]
  simp [readBitCode, show 31 + j - 12 - 7 - 5 - 7 = j by omega]

private theorem clampDh_slice_41 {r : ℕ} (w basePC j : ℕ) (hj : j < 11) :
    (clampDhSecretsCode (r := r) w basePC)[41 + j]? = (clearBitCode (r := r) w 1)[j]? := by
  unfold clampDhSecretsCode; simp only [List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_left (by simp [readBitCode, clearBitCode]; omega)]
  simp [readBitCode, show 41 + j - 12 - 7 - 5 - 7 - 10 = j by omega]

private theorem clampDh_slice_52 {r : ℕ} (w basePC j : ℕ) (hj : j < 11) :
    (clampDhSecretsCode (r := r) w basePC)[52 + j]? = (clearBitCode (r := r) w 2)[j]? := by
  unfold clampDhSecretsCode; simp only [List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode, clearBitCode]; omega),
    List.getElem?_append_left (by simp [readBitCode, clearBitCode]; omega)]
  simp [readBitCode, clearBitCode, show 52 + j - 12 - 7 - 5 - 7 - 10 - 11 = j by omega]

private theorem clampDh_slice_63 {r : ℕ} (w basePC j : ℕ) (hj : j < 11) :
    (clampDhSecretsCode (r := r) w basePC)[63 + j]? = (clearBitCode (r := r) w 3)[j]? := by
  unfold clampDhSecretsCode; simp only [List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode, clearBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode, clearBitCode]; omega),
    List.getElem?_append_left (by simp [readBitCode, clearBitCode]; omega)]
  simp [readBitCode, clearBitCode, show 63 + j - 12 - 7 - 5 - 7 - 10 - 11 - 11 = j by omega]

private theorem clampDh_slice_74 {r : ℕ} (w basePC j : ℕ) (hj : j < 10) :
    (clampDhSecretsCode (r := r) w basePC)[74 + j]? = (setBitCode (r := r) w 286)[j]? := by
  unfold clampDhSecretsCode; simp only [List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode, clearBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode, clearBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode, clearBitCode]; omega),
    List.getElem?_append_left (by simp [readBitCode, clearBitCode, setBitCode]; omega)]
  simp [readBitCode, clearBitCode, show 74 + j - 12 - 7 - 5 - 7 - 10 - 11 - 11 - 11 = j by omega]

private theorem clampDh_slice_84 {r : ℕ} (w basePC j : ℕ) (hj : j < 11) :
    (clampDhSecretsCode (r := r) w basePC)[84 + j]? = (clearBitCode (r := r) w 287)[j]? := by
  unfold clampDhSecretsCode; simp only [List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode, clearBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode, clearBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode, clearBitCode]; omega),
    List.getElem?_append_right (by simp [readBitCode, clearBitCode, setBitCode]; omega),
    List.getElem?_append_left (by simp [readBitCode, clearBitCode, setBitCode]; omega)]
  simp [readBitCode, clearBitCode, setBitCode, show 84 + j - 12 - 7 - 5 - 7 - 10 - 11 - 11 - 11 - 10 = j by omega]

private theorem clampDh_get_95 {r : ℕ} (w basePC : ℕ) :
    (clampDhSecretsCode (r := r) w basePC)[95]? = some (.jump (basePC + 10)) := by
  unfold clampDhSecretsCode; simp only [List.append_assoc]
  rw [List.getElem?_append_right (by simp),
    List.getElem?_append_right (by simp [readBitCode]),
    List.getElem?_append_right (by simp [readBitCode]),
    List.getElem?_append_right (by simp [readBitCode]),
    List.getElem?_append_right (by simp [readBitCode]),
    List.getElem?_append_right (by simp [readBitCode, clearBitCode]),
    List.getElem?_append_right (by simp [readBitCode, clearBitCode]),
    List.getElem?_append_right (by simp [readBitCode, clearBitCode]),
    List.getElem?_append_right (by simp [readBitCode, clearBitCode, setBitCode]),
    List.getElem?_append_right (by simp [readBitCode, clearBitCode, setBitCode])]
  simp [readBitCode, clearBitCode, setBitCode]

private theorem readBitCode_exec {r w T S outLen : ℕ} {memOK : Finset ℕ → Prop}
    (hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (p : RAMProgram (r + 8)) (c : RAMCfg (r + 8))
    (hSlice : ∀ j < 7, p[c.pc + j]? = (readBitCode (r := r) w)[j]?)
    (hw64 : 64 ≤ w) (hFitW : Fits w w)
    (touchedBase : Finset ℕ) (hBaseCard : touchedBase.card ≤ S) (hBaseMem : memOK touchedBase)
    (hRangeSub : Finset.range (wordsFor w outLen) ⊆ touchedBase) (htch : c.touched ⊆ touchedBase)
    (hPosLt : c.data.regs s2 < outLen) (hFitLen : Fits w outLen)
    (hMemFits : ∀ j < wordsFor w outLen, Fits w (c.data.mem j))
    (hTime : c.time + 7 ≤ T) :
    ∃ c' : RAMCfg (r + 8),
      PureExec w T S memOK p 7 c c' ∧
      c'.pc = c.pc + 7 ∧ c'.time = c.time + 7 ∧ c'.queries = c.queries ∧
      c'.data.mem = c.data.mem ∧ c'.touched ⊆ touchedBase ∧
      c'.data.regs s0 = c.data.regs s0 ∧ c'.data.regs s1 = c.data.regs s1 ∧
      c'.data.regs s2 = c.data.regs s2 ∧ c'.data.regs s3 = c.data.regs s3 ∧
      c'.data.regs s4 = c.data.regs s4 ∧ c'.data.regs s5 = 1 ∧
      c'.data.regs s7 = (if (unpackWords w c.data.mem 0 outLen).getD (c.data.regs s2) false then 1 else 0) ∧
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) := by
  have hw0 : 0 < w := by omega
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hFit1 : Fits w 1 := lt_of_lt_of_le (by decide) hPow64
  have hWordLt : c.data.regs s2 / w < wordsFor w outLen := div_lt_wordsFor_cl hw0 hPosLt
  have hWordTch : c.data.regs s2 / w ∈ touchedBase := hRangeSub (Finset.mem_range.mpr hWordLt)
  have hWordFits : Fits w (c.data.mem (c.data.regs s2 / w)) := hMemFits _ hWordLt
  have hOK : pureSeqOK w touchedBase (readBitCode (r := r) w) c := by
    simp [readBitCode, pureSeqOK, pureSeqStepOK, pureSeqStep, RAMData.set, RAMBinOp.eval,
      -Nat.and_one_is_mod]
    refine ⟨hFitW, lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hPosLt hFitLen), hWordTch,
      lt_trans (Nat.mod_lt _ hw0) hFitW, ?_, hFit1, ?_⟩
    · rw [Nat.shiftRight_eq_div_pow]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) hWordFits
    · rw [Nat.and_one_is_mod]
      exact lt_of_le_of_lt (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) hFit1
  have eRun := pureExec_runPureSeq (T := T) hMemMono hBaseCard hBaseMem
    (readBitCode (r := r) w) c hSlice htch hTime hOK
  have hLen7 : (readBitCode (r := r) w).length = 7 := rfl
  rw [hLen7] at eRun
  have hBit : (c.data.mem (c.data.regs s2 / w) >>> (c.data.regs s2 % w)) &&& 1 =
      if (unpackWords w c.data.mem 0 outLen).getD (c.data.regs s2) false then 1 else 0 := by
    rw [getD_unpackWords hw0 c.data.mem 0 outLen (c.data.regs s2) hPosLt, Nat.zero_add,
      Nat.and_one_is_mod, Nat.testBit, Nat.and_comm 1 _, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (c.data.mem (c.data.regs s2 / w) >>> (c.data.regs s2 % w)) with h | h <;>
      simp [h]
  refine ⟨runPureSeq (readBitCode (r := r) w) c, eRun,
    by rw [runPureSeq_pc _ _ hOK, hLen7], by rw [runPureSeq_time _ _ hOK, hLen7],
    runPureSeq_queries _ _, runPureSeq_mem_eq _ _ (by simp [readBitCode]),
    runPureSeq_touched_subset _ _ hOK htch,
    runPureSeq_regs_eq _ _ s0 (by simp [readBitCode]),
    runPureSeq_regs_eq _ _ s1 (by simp [readBitCode]),
    runPureSeq_regs_eq _ _ s2 (by simp [readBitCode]),
    runPureSeq_regs_eq _ _ s3 (by simp [readBitCode]),
    runPureSeq_regs_eq _ _ s4 (by simp [readBitCode]),
    by simp [readBitCode, runPureSeq, pureSeqStep, RAMData.set],
    by simpa [readBitCode, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, -Nat.and_one_is_mod] using hBit,
    fun j => runPureSeq_regs_eq _ _ (emb8 j) (by simp [readBitCode])⟩

private theorem clearBitCode_exec {r w off T S outLen : ℕ} {memOK : Finset ℕ → Prop}
    (hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (p : RAMProgram (r + 8)) (c : RAMCfg (r + 8))
    (hSlice : ∀ j < 11, p[c.pc + j]? = (clearBitCode (r := r) w off)[j]?)
    (hw64 : 64 ≤ w) (hFitW : Fits w w) (hoffFit : Fits w off)
    (touchedBase : Finset ℕ) (hBaseCard : touchedBase.card ≤ S) (hBaseMem : memOK touchedBase)
    (hRangeSub : Finset.range (wordsFor w outLen) ⊆ touchedBase) (htch : c.touched ⊆ touchedBase)
    (hPosLt : c.data.regs s4 + off < outLen) (hFitLen : Fits w outLen)
    (hMemFits : ∀ j < wordsFor w outLen, Fits w (c.data.mem j))
    (hTime : c.time + 11 ≤ T) :
    ∃ c' : RAMCfg (r + 8),
      PureExec w T S memOK p 11 c c' ∧
      c'.pc = c.pc + 11 ∧ c'.time = c.time + 11 ∧ c'.queries = c.queries ∧
      c'.touched ⊆ touchedBase ∧
      unpackWords w c'.data.mem 0 outLen =
        (unpackWords w c.data.mem 0 outLen).set (c.data.regs s4 + off) false ∧
      (∀ j < wordsFor w outLen, Fits w (c'.data.mem j)) ∧
      (∀ a, wordsFor w outLen ≤ a → c'.data.mem a = c.data.mem a) ∧
      c'.data.regs s0 = c.data.regs s0 ∧ c'.data.regs s1 = c.data.regs s1 ∧
      c'.data.regs s2 = c.data.regs s2 ∧ c'.data.regs s3 = c.data.regs s3 ∧
      c'.data.regs s4 = c.data.regs s4 ∧
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) := by
  have hw0 : 0 < w := by omega
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hFit1 : Fits w 1 := lt_of_lt_of_le (by decide) hPow64
  let pos := c.data.regs s4 + off
  have hWordLt : pos / w < wordsFor w outLen := div_lt_wordsFor_cl hw0 hPosLt
  have hWordTch : pos / w ∈ touchedBase := hRangeSub (Finset.mem_range.mpr hWordLt)
  have hWordFits : Fits w (c.data.mem (pos / w)) := hMemFits _ hWordLt
  have hMaskFits : Fits w (1 <<< (pos % w)) := by
    rw [Fits, Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ hw0)
  have hOK : pureSeqOK w touchedBase (clearBitCode (r := r) w off) c := by
    simp [clearBitCode, pureSeqOK, pureSeqStepOK, pureSeqStep, RAMData.set, RAMBinOp.eval]
    refine ⟨hoffFit, lt_trans hPosLt hFitLen, hFitW,
      lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hPosLt hFitLen),
      lt_trans (Nat.mod_lt _ hw0) hFitW, hFit1, hMaskFits, hWordTch,
      lt_of_le_of_lt Nat.and_le_left hWordFits,
      lt_of_le_of_lt (Nat.sub_le _ _) hWordFits, hWordTch⟩
  have eRun := pureExec_runPureSeq (T := T) hMemMono hBaseCard hBaseMem
    (clearBitCode (r := r) w off) c hSlice htch hTime hOK
  have hLen11 : (clearBitCode (r := r) w off).length = 11 := rfl
  rw [hLen11] at eRun
  have hMemEq : (runPureSeq (clearBitCode (r := r) w off) c).data.mem =
      Function.update c.data.mem (pos / w)
        (c.data.mem (pos / w) - (c.data.mem (pos / w) &&& (1 <<< (pos % w)))) := by
    simp [clearBitCode, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, pos]
  refine ⟨runPureSeq (clearBitCode (r := r) w off) c, eRun,
    by rw [runPureSeq_pc _ _ hOK, hLen11], by rw [runPureSeq_time _ _ hOK, hLen11],
    runPureSeq_queries _ _, runPureSeq_touched_subset _ _ hOK htch, ?_, ?_, ?_,
    runPureSeq_regs_eq _ _ s0 (by simp [clearBitCode]),
    runPureSeq_regs_eq _ _ s1 (by simp [clearBitCode]),
    runPureSeq_regs_eq _ _ s2 (by simp [clearBitCode]),
    runPureSeq_regs_eq _ _ s3 (by simp [clearBitCode]),
    runPureSeq_regs_eq _ _ s4 (by simp [clearBitCode]),
    fun j => runPureSeq_regs_eq _ _ (emb8 j) (by simp [clearBitCode])⟩
  · rw [hMemEq]; exact unpackWords_update_clear hw0 hPosLt c.data.mem
  · intro j hj; rw [hMemEq]
    by_cases heq : j = pos / w
    · subst heq; rw [Function.update_self]; exact lt_of_le_of_lt (Nat.sub_le _ _) hWordFits
    · rw [Function.update_of_ne heq]; exact hMemFits j hj
  · intro a ha; rw [hMemEq, Function.update_of_ne (by omega)]

private theorem setBitCode_exec {r w off T S outLen : ℕ} {memOK : Finset ℕ → Prop}
    (hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (p : RAMProgram (r + 8)) (c : RAMCfg (r + 8))
    (hSlice : ∀ j < 10, p[c.pc + j]? = (setBitCode (r := r) w off)[j]?)
    (hw64 : 64 ≤ w) (hFitW : Fits w w) (hoffFit : Fits w off)
    (touchedBase : Finset ℕ) (hBaseCard : touchedBase.card ≤ S) (hBaseMem : memOK touchedBase)
    (hRangeSub : Finset.range (wordsFor w outLen) ⊆ touchedBase) (htch : c.touched ⊆ touchedBase)
    (hPosLt : c.data.regs s4 + off < outLen) (hFitLen : Fits w outLen)
    (hMemFits : ∀ j < wordsFor w outLen, Fits w (c.data.mem j))
    (hTime : c.time + 10 ≤ T) :
    ∃ c' : RAMCfg (r + 8),
      PureExec w T S memOK p 10 c c' ∧
      c'.pc = c.pc + 10 ∧ c'.time = c.time + 10 ∧ c'.queries = c.queries ∧
      c'.touched ⊆ touchedBase ∧
      unpackWords w c'.data.mem 0 outLen =
        (unpackWords w c.data.mem 0 outLen).set (c.data.regs s4 + off) true ∧
      (∀ j < wordsFor w outLen, Fits w (c'.data.mem j)) ∧
      (∀ a, wordsFor w outLen ≤ a → c'.data.mem a = c.data.mem a) ∧
      c'.data.regs s0 = c.data.regs s0 ∧ c'.data.regs s1 = c.data.regs s1 ∧
      c'.data.regs s2 = c.data.regs s2 ∧ c'.data.regs s3 = c.data.regs s3 ∧
      c'.data.regs s4 = c.data.regs s4 ∧
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) := by
  have hw0 : 0 < w := by omega
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hFit1 : Fits w 1 := lt_of_lt_of_le (by decide) hPow64
  let pos := c.data.regs s4 + off
  have hWordLt : pos / w < wordsFor w outLen := div_lt_wordsFor_cl hw0 hPosLt
  have hWordTch : pos / w ∈ touchedBase := hRangeSub (Finset.mem_range.mpr hWordLt)
  have hWordFits : Fits w (c.data.mem (pos / w)) := hMemFits _ hWordLt
  have hMaskFits : Fits w (1 <<< (pos % w)) := by
    rw [Fits, Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ hw0)
  have hOK : pureSeqOK w touchedBase (setBitCode (r := r) w off) c := by
    simp [setBitCode, pureSeqOK, pureSeqStepOK, pureSeqStep, RAMData.set, RAMBinOp.eval]
    refine ⟨hoffFit, lt_trans hPosLt hFitLen, hFitW,
      lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hPosLt hFitLen),
      lt_trans (Nat.mod_lt _ hw0) hFitW, hFit1, hMaskFits, hWordTch,
      Nat.or_lt_two_pow hWordFits hMaskFits, hWordTch⟩
  have eRun := pureExec_runPureSeq (T := T) hMemMono hBaseCard hBaseMem
    (setBitCode (r := r) w off) c hSlice htch hTime hOK
  have hLen10 : (setBitCode (r := r) w off).length = 10 := rfl
  rw [hLen10] at eRun
  have hMemEq : (runPureSeq (setBitCode (r := r) w off) c).data.mem =
      Function.update c.data.mem (pos / w)
        (c.data.mem (pos / w) ||| (1 <<< (pos % w))) := by
    simp [setBitCode, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, pos]
  refine ⟨runPureSeq (setBitCode (r := r) w off) c, eRun,
    by rw [runPureSeq_pc _ _ hOK, hLen10], by rw [runPureSeq_time _ _ hOK, hLen10],
    runPureSeq_queries _ _, runPureSeq_touched_subset _ _ hOK htch, ?_, ?_, ?_,
    runPureSeq_regs_eq _ _ s0 (by simp [setBitCode]),
    runPureSeq_regs_eq _ _ s1 (by simp [setBitCode]),
    runPureSeq_regs_eq _ _ s2 (by simp [setBitCode]),
    runPureSeq_regs_eq _ _ s3 (by simp [setBitCode]),
    runPureSeq_regs_eq _ _ s4 (by simp [setBitCode]),
    fun j => runPureSeq_regs_eq _ _ (emb8 j) (by simp [setBitCode])⟩
  · rw [hMemEq]; exact unpackWords_update_set hw0 hPosLt c.data.mem
  · intro j hj; rw [hMemEq]
    by_cases heq : j = pos / w
    · subst heq; rw [Function.update_self]; exact Nat.or_lt_two_pow hWordFits hMaskFits
    · rw [Function.update_of_ne heq]; exact hMemFits j hj
  · intro a ha; rw [hMemEq, Function.update_of_ne (by omega)]

/-! ## §5. Loop & Full `clampDhSecretsCode` Execution Proof -/

private theorem clampBytesScan_exec {r w basePC T S outLen : ℕ} {memOK : Finset ℕ → Prop}
    (hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 96, p[basePC + j]? = (clampDhSecretsCode (r := r) w basePC)[j]?)
    (hw64 : 64 ≤ w) (hFitW : Fits w w) (hFitLen : Fits w outLen)
    (touchedBase : Finset ℕ) (hBaseCard : touchedBase.card ≤ S) (hBaseMem : memOK touchedBase)
    (hRangeSub : Finset.range (wordsFor w outLen) ⊆ touchedBase)
    (sk : Bytes) :
    ∀ (pre suf : List Bool) (byteStart : ℕ) (c : RAMCfg (r + 8)),
      byteStart ≤ pre.length →
      unpackWords w c.data.mem 0 outLen = pre ++ BitCodec.encode sk ++ suf →
      (∀ j < wordsFor w outLen, Fits w (c.data.mem j)) →
      c.touched ⊆ touchedBase →
      c.pc = basePC + 24 → c.data.regs s2 = pre.length → c.data.regs s4 = byteStart →
      c.time + 11 * sk.length + 11 ≤ T →
      ∃ (c' : RAMCfg (r + 8)),
        PureExec w T S memOK p (11 * sk.length + 11) c c' ∧
        c'.pc = basePC + 38 ∧ c'.time = c.time + (11 * sk.length + 11) ∧
        c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ c'.touched ⊆ touchedBase ∧
        c'.data.regs s0 = c.data.regs s0 ∧ c'.data.regs s1 = c.data.regs s1 ∧
        c'.data.regs s2 = pre.length + (9 * sk.length + 1) ∧
        c'.data.regs s3 = c.data.regs s3 ∧ c'.data.regs s4 = byteStart ∧
        c'.data.regs s5 = pre.length + (9 * sk.length + 1) - byteStart ∧
        (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) := by
  have hw0 : 0 < w := by omega
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hFit9 : Fits w 9 := lt_of_lt_of_le (by decide) hPow64
  induction sk with
  | nil =>
      intro pre suf byteStart c hBsLe hUnp hMemFits htch hpc hs2 hs4 hTime
      have hOutLen : outLen = pre.length + 1 + suf.length := by
        have h := congrArg List.length hUnp
        rw [unpackWords_length hw0] at h
        change outLen = (pre ++ [false] ++ suf).length at h
        simp [List.length_append] at h; omega
      have hPosLt : c.data.regs s2 < outLen := by omega
      have hRdSlice : ∀ j < 7, p[c.pc + j]? = (readBitCode (r := r) w)[j]? := fun j hj => by
        rw [hpc, show basePC + 24 + j = basePC + (24 + j) by omega, hSlice (24 + j) (by omega)]
        exact clampDh_slice_24 w basePC j hj
      obtain ⟨c1, eRd, hpcRd, htRd, hqRd, hmemRd, htchRd, hs0Rd, hs1Rd, hs2Rd, hs3Rd, hs4Rd, hs5Rd,
        hs7Rd, hembRd⟩ := readBitCode_exec (T := T) hMemMono p c hRdSlice hw64 hFitW touchedBase hBaseCard
          hBaseMem hRangeSub htch hPosLt hFitLen hMemFits (by simp at hTime; omega)
      have hs7_0 : c1.data.regs s7 = 0 := by
        rw [hs7Rd, hUnp, hs2]
        have hG : (pre ++ [false] ++ suf).getD pre.length false = false := by
          rw [List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        change (if (pre ++ [false] ++ suf).getD pre.length false then 1 else 0) = 0
        rw [hG]; rfl
      have hCard1 : c1.touched.card ≤ S := le_trans (Finset.card_le_card htchRd) hBaseCard
      have hMemOK1 : memOK c1.touched := hMemMono _ _ htchRd hBaseMem
      have eBr := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := c1)
        (by rw [hpcRd, hpc]; exact (hSlice 31 (by decide)).trans (clampDh_get_31_40 w basePC 0 (by decide)))
        (by rw [htRd]; simp at hTime; omega) hCard1 hMemOK1
      set c2 := { c1 with pc := if c1.data.regs s7 = c1.data.regs s5 then basePC + 35 else c1.pc + 1,
                          time := c1.time + 1 }
      have hpc2 : c2.pc = basePC + 32 := by dsimp [c2]; rw [hs7_0, hs5Rd]; simp [hpcRd, hpc]
      let blk : List (RAMInstr (r + 8)) := [.bin .add s2 s2 s5, .bin .sub s5 s2 s4]
      have hBlkLen : blk.length = 2 := rfl
      have hBlkSlice : ∀ j < blk.length, p[c2.pc + j]? = blk[j]? := fun j hj => by
        rw [hBlkLen] at hj
        rw [hpc2, show basePC + 32 + j = basePC + (31 + (1 + j)) by omega,
          hSlice (31 + (1 + j)) (by omega), clampDh_get_31_40 w basePC (1 + j) (by omega)]
        interval_cases j <;> rfl
      have hOKb : pureSeqOK w touchedBase blk c2 := by
        simp [blk, pureSeqOK, pureSeqStepOK, pureSeqStep, RAMData.set, RAMBinOp.eval, c2,
          hs2Rd, hs2, hs5Rd, hs4Rd, hs4]
        exact ⟨lt_of_le_of_lt (by omega) hFitLen, lt_of_le_of_lt (by omega) hFitLen⟩
      have eBlk := pureExec_runPureSeq (T := T) hMemMono hBaseCard hBaseMem blk c2 hBlkSlice
        htchRd (by dsimp [c2]; rw [htRd, hBlkLen]; simp at hTime; omega) hOKb
      set c3 := runPureSeq blk c2
      have hpc3 : c3.pc = basePC + 34 := by rw [runPureSeq_pc blk c2 hOKb, hpc2]; rfl
      have ht3 : c3.time = c.time + 10 := by rw [runPureSeq_time blk c2 hOKb, hBlkLen]; dsimp [c2]; rw [htRd]
      have htch3 : c3.touched ⊆ touchedBase := runPureSeq_touched_subset blk c2 hOKb htchRd
      have eJmp := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c3)
        (by rw [hpc3]; exact (hSlice 34 (by decide)).trans (clampDh_get_31_40 w basePC 3 (by decide)))
        (by rw [ht3]; simp at hTime; omega)
        (le_trans (Finset.card_le_card htch3) hBaseCard) (hMemMono _ _ htch3 hBaseMem)
      refine ⟨_, (eRd.trans eBr).trans (eBlk.trans eJmp), rfl, by dsimp; rw [ht3],
        (runPureSeq_queries blk c2).trans hqRd, (runPureSeq_mem_eq blk c2 (by simp [blk])).trans hmemRd,
        htch3,
        (runPureSeq_regs_eq blk c2 s0 (by simp [blk])).trans hs0Rd,
        (runPureSeq_regs_eq blk c2 s1 (by simp [blk])).trans hs1Rd,
        by simp [c3, blk, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, c2, hs2Rd, hs2, hs5Rd],
        (runPureSeq_regs_eq blk c2 s3 (by simp [blk])).trans hs3Rd,
        (runPureSeq_regs_eq blk c2 s4 (by simp [blk])).trans (hs4Rd.trans hs4),
        by simp [c3, blk, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, c2, hs2Rd, hs2, hs5Rd, hs4Rd, hs4],
        fun j => (runPureSeq_regs_eq blk c2 (emb8 j) (by simp [blk])).trans (hembRd j)⟩
  | cons b rest ih =>
      intro pre suf byteStart c hBsLe hUnp hMemFits htch hpc hs2 hs4 hTime
      have hUnp' : unpackWords w c.data.mem 0 outLen =
          (pre ++ (true :: BitCodec.encode b)) ++ BitCodec.encode rest ++ suf := by
        rw [hUnp]; change pre ++ (true :: BitCodec.encode b ++ BitCodec.encode rest) ++ suf = _
        simp [List.append_assoc]
      have hOutLen : outLen = pre.length + (9 * (b :: rest).length + 1) + suf.length := by
        have h := congrArg List.length hUnp
        rw [unpackWords_length hw0, List.length_append, List.length_append, encode_bytes_length] at h
        exact h
      have hPosLt : c.data.regs s2 < outLen := by simp at hOutLen; omega
      have hRdSlice : ∀ j < 7, p[c.pc + j]? = (readBitCode (r := r) w)[j]? := fun j hj => by
        rw [hpc, show basePC + 24 + j = basePC + (24 + j) by omega, hSlice (24 + j) (by omega)]
        exact clampDh_slice_24 w basePC j hj
      obtain ⟨c1, eRd, hpcRd, htRd, hqRd, hmemRd, htchRd, hs0Rd, hs1Rd, hs2Rd, hs3Rd, hs4Rd, hs5Rd,
        hs7Rd, hembRd⟩ := readBitCode_exec (T := T) hMemMono p c hRdSlice hw64 hFitW touchedBase hBaseCard
          hBaseMem hRangeSub htch hPosLt hFitLen hMemFits (by simp at hTime; omega)
      have hs7_1 : c1.data.regs s7 = 1 := by
        rw [hs7Rd, hUnp, hs2]
        have hG : (pre ++ (true :: BitCodec.encode b ++ BitCodec.encode rest) ++ suf).getD pre.length false = true := by
          rw [List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        change (if (pre ++ (true :: BitCodec.encode b ++ BitCodec.encode rest) ++ suf).getD pre.length false then 1 else 0) = 1
        rw [hG]; rfl
      have hCard1 : c1.touched.card ≤ S := le_trans (Finset.card_le_card htchRd) hBaseCard
      have hMemOK1 : memOK c1.touched := hMemMono _ _ htchRd hBaseMem
      have eBr := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := c1)
        (by rw [hpcRd, hpc]; exact (hSlice 31 (by decide)).trans (clampDh_get_31_40 w basePC 0 (by decide)))
        (by rw [htRd]; simp at hTime; omega) hCard1 hMemOK1
      set c2 := { c1 with pc := if c1.data.regs s7 = c1.data.regs s5 then basePC + 35 else c1.pc + 1,
                          time := c1.time + 1 }
      have hpc2 : c2.pc = basePC + 35 := by dsimp [c2]; rw [hs7_1, hs5Rd]; simp
      let blk : List (RAMInstr (r + 8)) := [.const s5 9, .bin .add s2 s2 s5]
      have hBlkLen : blk.length = 2 := rfl
      have hBlkSlice : ∀ j < blk.length, p[c2.pc + j]? = blk[j]? := fun j hj => by
        rw [hBlkLen] at hj
        rw [hpc2, show basePC + 35 + j = basePC + (31 + (4 + j)) by omega,
          hSlice (31 + (4 + j)) (by omega), clampDh_get_31_40 w basePC (4 + j) (by omega)]
        interval_cases j <;> rfl
      have hOKb : pureSeqOK w touchedBase blk c2 := by
        simp [blk, pureSeqOK, pureSeqStepOK, pureSeqStep, RAMData.set, RAMBinOp.eval, c2, hs2Rd, hs2]
        exact ⟨hFit9, lt_of_le_of_lt (by simp at hOutLen; omega) hFitLen⟩
      have eBlk := pureExec_runPureSeq (T := T) hMemMono hBaseCard hBaseMem blk c2 hBlkSlice
        htchRd (by dsimp [c2]; rw [htRd, hBlkLen]; simp at hTime; omega) hOKb
      set c3 := runPureSeq blk c2
      have hpc3 : c3.pc = basePC + 37 := by rw [runPureSeq_pc blk c2 hOKb, hpc2]; rfl
      have ht3 : c3.time = c.time + 10 := by rw [runPureSeq_time blk c2 hOKb, hBlkLen]; dsimp [c2]; rw [htRd]
      have htch3 : c3.touched ⊆ touchedBase := runPureSeq_touched_subset blk c2 hOKb htchRd
      have eJmp := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c3)
        (by rw [hpc3]; exact (hSlice 37 (by decide)).trans (clampDh_get_31_40 w basePC 6 (by decide)))
        (by rw [ht3]; simp at hTime; omega)
        (le_trans (Finset.card_le_card htch3) hBaseCard) (hMemMono _ _ htch3 hBaseMem)
      set c4 := { c3 with pc := basePC + 24, time := c3.time + 1 }
      have hmem4 : c4.data.mem = c.data.mem :=
        (runPureSeq_mem_eq blk c2 (by simp [blk])).trans hmemRd
      have hPrefLen : (pre ++ (true :: BitCodec.encode b)).length = pre.length + 9 := by
        rw [List.length_append, List.length_cons, encode_byte_length]
      obtain ⟨cEnd, eRest, hpcE, htE, hqE, hmemE, htchE, hs0E, hs1E, hs2E, hs3E, hs4E, hs5E, hembE⟩ :=
        ih (pre ++ (true :: BitCodec.encode b)) suf byteStart c4 (by rw [hPrefLen]; omega)
          (by rw [hmem4]; exact hUnp') (by rw [hmem4]; exact hMemFits) htch3 rfl
          (by rw [hPrefLen]; simp [c4, c3, blk, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval,
                c2, hs2Rd, hs2])
          ((runPureSeq_regs_eq blk c2 s4 (by simp [blk])).trans (hs4Rd.trans hs4))
          (by dsimp [c4]; rw [ht3]; simp at hTime; omega)
      have hStepEq : 11 * (b :: rest).length + 11 = (7 + 1 + (2 + 1)) + (11 * rest.length + 11) := by
        simp; omega
      refine ⟨cEnd, hStepEq ▸ ((eRd.trans eBr).trans (eBlk.trans eJmp)).trans eRest,
        hpcE, by dsimp [c4] at htE; rw [htE, ht3]; simp; omega,
        hqE.trans ((runPureSeq_queries blk c2).trans hqRd), hmemE.trans hmem4, htchE,
        hs0E.trans ((runPureSeq_regs_eq blk c2 s0 (by simp [blk])).trans hs0Rd),
        hs1E.trans ((runPureSeq_regs_eq blk c2 s1 (by simp [blk])).trans hs1Rd),
        by rw [hs2E, hPrefLen]; simp; omega,
        hs3E.trans ((runPureSeq_regs_eq blk c2 s3 (by simp [blk])).trans hs3Rd),
        hs4E, by rw [hs5E, hPrefLen]; simp; omega,
        fun j => (hembE j).trans ((runPureSeq_regs_eq blk c2 (emb8 j) (by simp [blk])).trans (hembRd j))⟩

private theorem clampFiveBits_exec {r w basePC T S outLen : ℕ} {memOK : Finset ℕ → Prop}
    (hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 96, p[basePC + j]? = (clampDhSecretsCode (r := r) w basePC)[j]?)
    (hw64 : 64 ≤ w) (hFitW : Fits w w) (hFitLen : Fits w outLen)
    (touchedBase : Finset ℕ) (hBaseCard : touchedBase.card ≤ S) (hBaseMem : memOK touchedBase)
    (hRangeSub : Finset.range (wordsFor w outLen) ⊆ touchedBase)
    (pre suf : List Bool) (sk : Bytes) (h32 : sk.length = 32) (c : RAMCfg (r + 8))
    (hUnp : unpackWords w c.data.mem 0 outLen = pre ++ BitCodec.encode sk ++ suf)
    (hMemFits : ∀ j < wordsFor w outLen, Fits w (c.data.mem j))
    (htch : c.touched ⊆ touchedBase) (hpc : c.pc = basePC + 41)
    (hs4 : c.data.regs s4 = pre.length) (hTime : c.time + 55 ≤ T) :
    ∃ (c' : RAMCfg (r + 8)),
      PureExec w T S memOK p 55 c c' ∧
      c'.pc = basePC + 10 ∧ c'.time = c.time + 55 ∧ c'.queries = c.queries ∧
      c'.touched ⊆ touchedBase ∧
      unpackWords w c'.data.mem 0 outLen =
        pre ++ BitCodec.encode (SignalPqxdh.clampScalar25519 sk) ++ suf ∧
      (∀ j < wordsFor w outLen, Fits w (c'.data.mem j)) ∧
      (∀ a, wordsFor w outLen ≤ a → c'.data.mem a = c.data.mem a) ∧
      c'.data.regs s0 = c.data.regs s0 ∧ c'.data.regs s1 = c.data.regs s1 ∧
      c'.data.regs s2 = c.data.regs s2 ∧ c'.data.regs s3 = c.data.regs s3 ∧
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) := by
  have hw0 : 0 < w := by omega
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hOutLen : outLen = pre.length + 289 + suf.length := by
    have h := congrArg List.length hUnp
    rw [unpackWords_length hw0, List.length_append, List.length_append, encode_bytes_length, h32] at h
    exact h
  have hF1 : Fits w 1 := lt_of_lt_of_le (by decide) hPow64
  have hF2 : Fits w 2 := lt_of_lt_of_le (by decide) hPow64
  have hF3 : Fits w 3 := lt_of_lt_of_le (by decide) hPow64
  have hF286 : Fits w 286 := lt_of_lt_of_le (by decide) hPow64
  have hF287 : Fits w 287 := lt_of_lt_of_le (by decide) hPow64
  obtain ⟨c1, e1, hpc1, ht1, hq1, htch1, hunp1, hmf1, hmo1, hs0_1, hs1_1, hs2_1, hs3_1, hs4_1, hemb1⟩ :=
    clearBitCode_exec (off := 1) (T := T) hMemMono p c
      (fun j hj => by
        rw [hpc, show basePC + 41 + j = basePC + (41 + j) by omega, hSlice (41 + j) (by omega)]
        exact clampDh_slice_41 w basePC j hj)
      hw64 hFitW hF1 touchedBase hBaseCard hBaseMem hRangeSub htch (by rw [hs4]; omega) hFitLen hMemFits (by omega)
  obtain ⟨c2, e2, hpc2, ht2, hq2, htch2, hunp2, hmf2, hmo2, hs0_2, hs1_2, hs2_2, hs3_2, hs4_2, hemb2⟩ :=
    clearBitCode_exec (off := 2) (T := T) hMemMono p c1
      (fun j hj => by
        rw [hpc1, hpc, show basePC + 41 + 11 + j = basePC + (52 + j) by omega, hSlice (52 + j) (by omega)]
        exact clampDh_slice_52 w basePC j hj)
      hw64 hFitW hF2 touchedBase hBaseCard hBaseMem hRangeSub htch1 (by rw [hs4_1, hs4]; omega) hFitLen hmf1
      (by rw [ht1]; omega)
  obtain ⟨c3, e3, hpc3, ht3, hq3, htch3, hunp3, hmf3, hmo3, hs0_3, hs1_3, hs2_3, hs3_3, hs4_3, hemb3⟩ :=
    clearBitCode_exec (off := 3) (T := T) hMemMono p c2
      (fun j hj => by
        rw [hpc2, hpc1, hpc, show basePC + 41 + 11 + 11 + j = basePC + (63 + j) by omega, hSlice (63 + j) (by omega)]
        exact clampDh_slice_63 w basePC j hj)
      hw64 hFitW hF3 touchedBase hBaseCard hBaseMem hRangeSub htch2 (by rw [hs4_2, hs4_1, hs4]; omega) hFitLen hmf2
      (by rw [ht2, ht1]; omega)
  obtain ⟨c4, e4, hpc4, ht4, hq4, htch4, hunp4, hmf4, hmo4, hs0_4, hs1_4, hs2_4, hs3_4, hs4_4, hemb4⟩ :=
    setBitCode_exec (off := 286) (T := T) hMemMono p c3
      (fun j hj => by
        rw [hpc3, hpc2, hpc1, hpc, show basePC + 41 + 11 + 11 + 11 + j = basePC + (74 + j) by omega, hSlice (74 + j) (by omega)]
        exact clampDh_slice_74 w basePC j hj)
      hw64 hFitW hF286 touchedBase hBaseCard hBaseMem hRangeSub htch3 (by rw [hs4_3, hs4_2, hs4_1, hs4]; omega) hFitLen hmf3
      (by rw [ht3, ht2, ht1]; omega)
  obtain ⟨c5, e5, hpc5, ht5, hq5, htch5, hunp5, hmf5, hmo5, hs0_5, hs1_5, hs2_5, hs3_5, _, hemb5⟩ :=
    clearBitCode_exec (off := 287) (T := T) hMemMono p c4
      (fun j hj => by
        rw [hpc4, hpc3, hpc2, hpc1, hpc, show basePC + 41 + 11 + 11 + 11 + 10 + j = basePC + (84 + j) by omega, hSlice (84 + j) (by omega)]
        exact clampDh_slice_84 w basePC j hj)
      hw64 hFitW hF287 touchedBase hBaseCard hBaseMem hRangeSub htch4 (by rw [hs4_4, hs4_3, hs4_2, hs4_1, hs4]; omega) hFitLen hmf4
      (by rw [ht4, ht3, ht2, ht1]; omega)
  have eJmp := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c5)
    (by rw [show c5.pc = basePC + 95 by rw [hpc5, hpc4, hpc3, hpc2, hpc1, hpc]]
        exact (hSlice 95 (by decide)).trans (clampDh_get_95 w basePC))
    (by rw [ht5, ht4, ht3, ht2, ht1]; omega) (le_trans (Finset.card_le_card htch5) hBaseCard) (hMemMono _ _ htch5 hBaseMem)
  refine ⟨_, ((((e1.trans e2).trans e3).trans e4).trans e5).trans eJmp, rfl,
    by rw [ht5, ht4, ht3, ht2, ht1],
    hq5.trans (hq4.trans (hq3.trans (hq2.trans hq1))), htch5, ?_, hmf5,
    fun a ha => (hmo5 a ha).trans ((hmo4 a ha).trans ((hmo3 a ha).trans ((hmo2 a ha).trans (hmo1 a ha)))),
    hs0_5.trans (hs0_4.trans (hs0_3.trans (hs0_2.trans hs0_1))),
    hs1_5.trans (hs1_4.trans (hs1_3.trans (hs1_2.trans hs1_1))),
    hs2_5.trans (hs2_4.trans (hs2_3.trans (hs2_2.trans hs2_1))),
    hs3_5.trans (hs3_4.trans (hs3_3.trans (hs3_2.trans hs3_1))),
    fun j => (hemb5 j).trans ((hemb4 j).trans ((hemb3 j).trans ((hemb2 j).trans (hemb1 j))))⟩
  dsimp only
  rw [hunp5, hunp4, hunp3, hunp2, hunp1, hUnp, hs4_4, hs4_3, hs4_2, hs4_1, hs4]
  exact encode_clamp32_five_flips pre suf sk h32

private theorem clampList_exec {r w basePC T S outLen : ℕ} {memOK : Finset ℕ → Prop}
    (hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 96, p[basePC + j]? = (clampDhSecretsCode (r := r) w basePC)[j]?)
    (hw64 : 64 ≤ w) (hFitW : Fits w w) (hFitLen : Fits w outLen)
    (touchedBase : Finset ℕ) (hBaseCard : touchedBase.card ≤ S) (hBaseMem : memOK touchedBase)
    (hRangeSub : Finset.range (wordsFor w outLen) ⊆ touchedBase)
    (xs : List Bytes) :
    ∀ (pre suf : List Bool) (rem : ℕ) (_hRem : rem ≤ 2) (c : RAMCfg (r + 8)),
      unpackWords w c.data.mem 0 outLen = pre ++ BitCodec.encode xs ++ suf →
      (∀ j < wordsFor w outLen, Fits w (c.data.mem j)) →
      c.touched ⊆ touchedBase →
      c.pc = basePC + 10 → c.data.regs s2 = pre.length → c.data.regs s3 = rem + 1 →
      c.time + 14 * (BitCodec.encode xs).length ≤ T →
      ∃ (steps : ℕ) (c' : RAMCfg (r + 8)),
        steps ≤ 14 * (BitCodec.encode xs).length ∧
        PureExec w T S memOK p steps c c' ∧
        c'.pc = basePC + 10 ∧ c'.time = c.time + steps ∧ c'.queries = c.queries ∧
        c'.touched ⊆ touchedBase ∧
        unpackWords w c'.data.mem 0 outLen =
          pre ++ BitCodec.encode (xs.map clampScalar25519_32) ++ suf ∧
        (∀ j < wordsFor w outLen, Fits w (c'.data.mem j)) ∧
        (∀ a, wordsFor w outLen ≤ a → c'.data.mem a = c.data.mem a) ∧
        c'.data.regs s0 = c.data.regs s0 ∧ c'.data.regs s1 = c.data.regs s1 ∧
        c'.data.regs s2 = pre.length + (BitCodec.encode xs).length ∧
        c'.data.regs s3 = rem ∧
        (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) := by
  have hw0 : 0 < w := by omega
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hFit289 : Fits w 289 := lt_of_lt_of_le (by decide) hPow64
  induction xs with
  | nil =>
      intro pre suf rem hRem c hUnp hMemFits htch hpc hs2 hs3 hTime
      have hOutLen : outLen = pre.length + 1 + suf.length := by
        have h := congrArg List.length hUnp
        rw [unpackWords_length hw0] at h
        change outLen = (pre ++ [false] ++ suf).length at h
        simp [List.length_append] at h; omega
      have hEncLen : (BitCodec.encode ([] : List Bytes)).length = 1 := rfl
      have hCard0 : c.touched.card ≤ S := le_trans (Finset.card_le_card htch) hBaseCard
      have hMemOK0 : memOK c.touched := hMemMono _ _ htch hBaseMem
      have eC0 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := c)
        (by rw [hpc]; exact (hSlice 10 (by decide)).trans (clampDh_get_lt12 w basePC 10 (by decide)))
        hFit0 (by rw [hEncLen] at hTime; omega) hCard0 hMemOK0
      set c1 := { c with pc := c.pc + 1, data := c.data.set s5 0, time := c.time + 1 }
      have eBr0 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := c1)
        (by rw [show c1.pc = basePC + 11 by dsimp [c1]; omega]
            exact (hSlice 11 (by decide)).trans (clampDh_get_lt12 w basePC 11 (by decide)))
        (by dsimp [c1]; rw [hEncLen] at hTime; omega) hCard0 hMemOK0
      set c2 := { c1 with pc := if c1.data.regs s3 = c1.data.regs s5 then basePC + 96 else c1.pc + 1,
                          time := c1.time + 1 }
      have hpc2 : c2.pc = basePC + 12 := by
        simp [c2, c1, RAMData.set, hs3, hpc]
      have hs0_2 : c2.data.regs s0 = c.data.regs s0 := by simp [c2, c1, RAMData.set]
      have hs1_2 : c2.data.regs s1 = c.data.regs s1 := by simp [c2, c1, RAMData.set]
      have hs2_2 : c2.data.regs s2 = pre.length := by simp [c2, c1, RAMData.set, hs2]
      have hs3_2 : c2.data.regs s3 = rem + 1 := by simp [c2, c1, RAMData.set, hs3]
      have hemb2 : ∀ j : Fin r, c2.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j => by
        simp [c2, c1, RAMData.set]
      obtain ⟨c3, eRd, hpcRd, htRd, hqRd, hmemRd, htchRd, hs0Rd, hs1Rd, hs2Rd, hs3Rd, _, hs5Rd,
        hs7Rd, hembRd⟩ := readBitCode_exec (T := T) hMemMono p c2
          (fun j hj => by
            rw [hpc2, show basePC + 12 + j = basePC + (12 + j) by omega, hSlice (12 + j) (by omega)]
            exact clampDh_slice_12 w basePC j hj)
          hw64 hFitW touchedBase hBaseCard hBaseMem hRangeSub htch (by rw [hs2_2]; omega) hFitLen hMemFits
          (by dsimp [c2, c1]; rw [hEncLen] at hTime; omega)
      have hs7_0 : c3.data.regs s7 = 0 := by
        rw [hs7Rd]; change (if (unpackWords w c.data.mem 0 outLen).getD (c2.data.regs s2) false then 1 else 0) = 0
        rw [hUnp, hs2_2]
        have hG : (pre ++ [false] ++ suf).getD pre.length false = false := by
          rw [List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        change (if (pre ++ [false] ++ suf).getD pre.length false then 1 else 0) = 0
        rw [hG]; rfl
      have hIncOK : pureSeqOK w touchedBase [.bin .add s2 s2 s5] c3 := by
        simp [pureSeqOK, pureSeqStepOK, RAMBinOp.eval, hs2Rd, hs2_2, hs5Rd]
        exact lt_of_le_of_lt (by omega) hFitLen
      have eInc := pureExec_runPureSeq (T := T) hMemMono hBaseCard hBaseMem
        [.bin .add s2 s2 s5] c3
        (fun j hj => by
          have : j = 0 := by simp at hj; omega
          subst this; rw [hpcRd, hpc2]
          exact (hSlice 19 (by decide)).trans (clampDh_get_19_23 w basePC 0 (by decide)))
        htchRd (by rw [htRd]; dsimp [c2, c1]; rw [hEncLen] at hTime; simp; omega) hIncOK
      set c4 := runPureSeq [.bin .add s2 s2 s5] c3
      have hpc4 : c4.pc = basePC + 20 := by rw [runPureSeq_pc _ _ hIncOK, hpcRd, hpc2]; rfl
      have ht4 : c4.time = c.time + 10 := by rw [runPureSeq_time _ _ hIncOK, htRd]; dsimp [c2, c1]
      have htch4 : c4.touched ⊆ touchedBase := htchRd
      have hCard4 : c4.touched.card ≤ S := le_trans (Finset.card_le_card htch4) hBaseCard
      have hMemOK4 : memOK c4.touched := hMemMono _ _ htch4 hBaseMem
      have eBr1 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := c4)
        (by rw [hpc4]; exact (hSlice 20 (by decide)).trans (clampDh_get_19_23 w basePC 1 (by decide)))
        (by rw [ht4]; rw [hEncLen] at hTime; omega)
        hCard4 hMemOK4
      set c5 := { c4 with pc := if c4.data.regs s7 = c4.data.regs s5 then basePC + 23 else c4.pc + 1,
                          time := c4.time + 1 }
      have hpc5 : c5.pc = basePC + 21 := by
        simp [c5, c4, runPureSeq, pureSeqStep, RAMData.set, hs7_0, hs5Rd, hpcRd, hpc2]
      have hSubOK : pureSeqOK w touchedBase [.bin .sub s3 s3 s5] c5 := by
        simp [pureSeqOK, pureSeqStepOK, RAMBinOp.eval, c5, c4, runPureSeq, pureSeqStep,
          RAMData.set, hs3Rd, hs3_2, hs5Rd]
        exact lt_of_lt_of_le (by omega : rem < 2 ^ 64) hPow64
      have eSub := pureExec_runPureSeq (T := T) hMemMono hBaseCard hBaseMem
        [.bin .sub s3 s3 s5] c5
        (fun j hj => by
          have : j = 0 := by simp at hj; omega
          subst this; rw [hpc5]
          exact (hSlice 21 (by decide)).trans (clampDh_get_19_23 w basePC 2 (by decide)))
        htch4 (by dsimp [c5]; rw [ht4]; rw [hEncLen] at hTime; simp; omega) hSubOK
      set c6 := runPureSeq [.bin .sub s3 s3 s5] c5
      have hpc6 : c6.pc = basePC + 22 := by rw [runPureSeq_pc _ _ hSubOK, hpc5]; rfl
      have ht6 : c6.time = c.time + 12 := by rw [runPureSeq_time _ _ hSubOK]; dsimp [c5]; rw [ht4]
      have eJmp := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c6)
        (by rw [hpc6]; exact (hSlice 22 (by decide)).trans (clampDh_get_19_23 w basePC 3 (by decide)))
        (by rw [ht6]; rw [hEncLen] at hTime; omega) hCard4 hMemOK4
      have eAll : PureExec w T S memOK p 13 c { c6 with pc := basePC + 10, time := c6.time + 1 } :=
        ((((eC0.trans eBr0).trans eRd).trans eInc).trans eBr1).trans (eSub.trans eJmp)
      refine ⟨13, _, by rw [hEncLen]; omega, eAll, rfl, by dsimp; rw [ht6], hqRd, htch4,
        by change unpackWords w c3.data.mem 0 outLen = _; rw [hmemRd]; exact hUnp,
        by intro j hj; change Fits w (c3.data.mem j); rw [hmemRd]; exact hMemFits j hj,
        by intro a _; change c3.data.mem a = c.data.mem a; rw [hmemRd]; rfl,
        by simp [c6, c5, c4, runPureSeq, pureSeqStep, RAMData.set, hs0Rd, hs0_2],
        by simp [c6, c5, c4, runPureSeq, pureSeqStep, RAMData.set, hs1Rd, hs1_2],
        by simp [c6, c5, c4, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, hs2Rd, hs2_2, hs5Rd, hEncLen],
        by simp [c6, c5, c4, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, hs3Rd, hs3_2, hs5Rd],
        fun j => by simp [c6, c5, c4, runPureSeq, pureSeqStep, RAMData.set, hembRd j, hemb2 j]⟩
  | cons sk rest ih =>
      intro pre suf rem hRem c hUnp hMemFits htch hpc hs2 hs3 hTime
      have hEncCons : BitCodec.encode (sk :: rest) =
          true :: BitCodec.encode sk ++ BitCodec.encode rest := rfl
      have hEncConsLen : (BitCodec.encode (sk :: rest)).length =
          1 + (BitCodec.encode sk).length + (BitCodec.encode rest).length := by
        rw [hEncCons]; simp [List.length_append]; omega
      have hSkLen : (BitCodec.encode sk).length = 9 * sk.length + 1 := encode_bytes_length sk
      have hOutLen : outLen = pre.length + 1 + (BitCodec.encode sk).length +
          (BitCodec.encode rest).length + suf.length := by
        have h := congrArg List.length hUnp
        rw [unpackWords_length hw0, List.length_append, List.length_append, hEncConsLen] at h
        omega
      have hCard0 : c.touched.card ≤ S := le_trans (Finset.card_le_card htch) hBaseCard
      have hMemOK0 : memOK c.touched := hMemMono _ _ htch hBaseMem
      have eC0 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := c)
        (by rw [hpc]; exact (hSlice 10 (by decide)).trans (clampDh_get_lt12 w basePC 10 (by decide)))
        hFit0 (by omega) hCard0 hMemOK0
      set c1 := { c with pc := c.pc + 1, data := c.data.set s5 0, time := c.time + 1 }
      have eBr0 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := c1)
        (by rw [show c1.pc = basePC + 11 by dsimp [c1]; omega]
            exact (hSlice 11 (by decide)).trans (clampDh_get_lt12 w basePC 11 (by decide)))
        (by dsimp [c1]; omega) hCard0 hMemOK0
      set c2 := { c1 with pc := if c1.data.regs s3 = c1.data.regs s5 then basePC + 96 else c1.pc + 1,
                          time := c1.time + 1 }
      have hpc2 : c2.pc = basePC + 12 := by simp [c2, c1, RAMData.set, hs3, hpc]
      have hs0_2 : c2.data.regs s0 = c.data.regs s0 := by simp [c2, c1, RAMData.set]
      have hs1_2 : c2.data.regs s1 = c.data.regs s1 := by simp [c2, c1, RAMData.set]
      have hs2_2 : c2.data.regs s2 = pre.length := by simp [c2, c1, RAMData.set, hs2]
      have hs3_2 : c2.data.regs s3 = rem + 1 := by simp [c2, c1, RAMData.set, hs3]
      have hemb2 : ∀ j : Fin r, c2.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j => by
        simp [c2, c1, RAMData.set]
      obtain ⟨c3, eRd, hpcRd, htRd, hqRd, hmemRd, htchRd, hs0Rd, hs1Rd, hs2Rd, hs3Rd, _, hs5Rd,
        hs7Rd, hembRd⟩ := readBitCode_exec (T := T) hMemMono p c2
          (fun j hj => by
            rw [hpc2, show basePC + 12 + j = basePC + (12 + j) by omega, hSlice (12 + j) (by omega)]
            exact clampDh_slice_12 w basePC j hj)
          hw64 hFitW touchedBase hBaseCard hBaseMem hRangeSub htch (by rw [hs2_2]; omega) hFitLen hMemFits
          (by dsimp [c2, c1]; omega)
      have hs7_1 : c3.data.regs s7 = 1 := by
        rw [hs7Rd]; change (if (unpackWords w c.data.mem 0 outLen).getD (c2.data.regs s2) false then 1 else 0) = 1
        rw [hUnp, hs2_2, hEncCons]
        have hG : (pre ++ (true :: BitCodec.encode sk ++ BitCodec.encode rest) ++ suf).getD pre.length false = true := by
          rw [List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        rw [hG]; rfl
      have hIncOK : pureSeqOK w touchedBase [.bin .add s2 s2 s5] c3 := by
        simp [pureSeqOK, pureSeqStepOK, RAMBinOp.eval, hs2Rd, hs2_2, hs5Rd]
        exact lt_of_le_of_lt (by omega) hFitLen
      have eInc := pureExec_runPureSeq (T := T) hMemMono hBaseCard hBaseMem
        [.bin .add s2 s2 s5] c3
        (fun j hj => by
          have : j = 0 := by simp at hj; omega
          subst this; rw [hpcRd, hpc2]
          exact (hSlice 19 (by decide)).trans (clampDh_get_19_23 w basePC 0 (by decide)))
        htchRd (by rw [htRd]; dsimp [c2, c1]; simp; omega) hIncOK
      set c4 := runPureSeq [.bin .add s2 s2 s5] c3
      have hpc4 : c4.pc = basePC + 20 := by rw [runPureSeq_pc _ _ hIncOK, hpcRd, hpc2]; rfl
      have ht4 : c4.time = c.time + 10 := by rw [runPureSeq_time _ _ hIncOK, htRd]; dsimp [c2, c1]
      have htch4 : c4.touched ⊆ touchedBase := htchRd
      have hCard4 : c4.touched.card ≤ S := le_trans (Finset.card_le_card htch4) hBaseCard
      have hMemOK4 : memOK c4.touched := hMemMono _ _ htch4 hBaseMem
      have eBr1 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := c4)
        (by rw [hpc4]; exact (hSlice 20 (by decide)).trans (clampDh_get_19_23 w basePC 1 (by decide)))
        (by rw [ht4]; omega) hCard4 hMemOK4
      set c5 := { c4 with pc := if c4.data.regs s7 = c4.data.regs s5 then basePC + 23 else c4.pc + 1,
                          time := c4.time + 1 }
      have hpc5 : c5.pc = basePC + 23 := by
        simp [c5, c4, runPureSeq, pureSeqStep, RAMData.set, hs7_1, hs5Rd]
      have eCp := pureExec_copy (w := w) (T := T) (S := S) (memOK := memOK) (c := c5)
        (by rw [hpc5]; exact (hSlice 23 (by decide)).trans (clampDh_get_19_23 w basePC 4 (by decide)))
        (by dsimp [c5]; rw [ht4]; omega) hCard4 hMemOK4
      set c6 := { c5 with pc := c5.pc + 1, data := c5.data.set s4 (c5.data.regs s2), time := c5.time + 1 }
      have hpc6 : c6.pc = basePC + 24 := by dsimp [c6]; omega
      have ht6 : c6.time = c.time + 12 := by dsimp [c6, c5]; rw [ht4]
      have hs2_6 : c6.data.regs s2 = (pre ++ [true]).length := by
        simp [c6, c5, c4, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, hs2Rd, hs2_2, hs5Rd]
      have hs4_6 : c6.data.regs s4 = (pre ++ [true]).length := by
        simp [c6, c5, c4, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, hs2Rd, hs2_2, hs5Rd]
      have hUnp6 : unpackWords w c6.data.mem 0 outLen =
          (pre ++ [true]) ++ BitCodec.encode sk ++ (BitCodec.encode rest ++ suf) := by
        change unpackWords w c3.data.mem 0 outLen = _
        rw [hmemRd]; change unpackWords w c.data.mem 0 outLen = _
        rw [hUnp, hEncCons]; simp [List.append_assoc]
      have hMemFits6 : ∀ j < wordsFor w outLen, Fits w (c6.data.mem j) := fun j hj => by
        change Fits w (c3.data.mem j); rw [hmemRd]; exact hMemFits j hj
      obtain ⟨cSc, eSc, hpcSc, htSc, hqSc, hmemSc, htchSc, hs0Sc, hs1Sc, hs2Sc, hs3Sc, hs4Sc,
        hs5Sc, hembSc⟩ := clampBytesScan_exec (T := T) hMemMono p hSlice hw64 hFitW hFitLen touchedBase
          hBaseCard hBaseMem hRangeSub sk (pre ++ [true]) (BitCodec.encode rest ++ suf)
          (pre ++ [true]).length c6 le_rfl hUnp6 hMemFits6 htch4 hpc6 hs2_6 hs4_6 (by rw [ht6]; omega)
      have hCardSc : cSc.touched.card ≤ S := le_trans (Finset.card_le_card htchSc) hBaseCard
      have hMemOKSc : memOK cSc.touched := hMemMono _ _ htchSc hBaseMem
      have eC289 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := cSc)
        (by rw [hpcSc]; exact (hSlice 38 (by decide)).trans (clampDh_get_31_40 w basePC 7 (by decide)))
        hFit289 (by rw [htSc, ht6]; omega) hCardSc hMemOKSc
      set c7 := { cSc with pc := cSc.pc + 1, data := cSc.data.set s6 289, time := cSc.time + 1 }
      have eBr32 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := c7)
        (by rw [show c7.pc = basePC + 39 by dsimp [c7]; rw [hpcSc]]
            exact (hSlice 39 (by decide)).trans (clampDh_get_31_40 w basePC 8 (by decide)))
        (by dsimp [c7]; rw [htSc, ht6]; omega) hCardSc hMemOKSc
      set c8 := { c7 with pc := if c7.data.regs s5 = c7.data.regs s6 then basePC + 41 else c7.pc + 1,
                          time := c7.time + 1 }
      have hs5_7 : c7.data.regs s5 = 9 * sk.length + 1 := by simp [c7, RAMData.set, hs5Sc]
      have hs6_7 : c7.data.regs s6 = 289 := by simp [c7, RAMData.set]
      have hs0_8 : c8.data.regs s0 = c.data.regs s0 := by
        simp [c8, c7, RAMData.set, hs0Sc, c6, c5, c4, runPureSeq, pureSeqStep, hs0Rd, hs0_2]
      have hs1_8 : c8.data.regs s1 = c.data.regs s1 := by
        simp [c8, c7, RAMData.set, hs1Sc, c6, c5, c4, runPureSeq, pureSeqStep, hs1Rd, hs1_2]
      have hs2_8 : c8.data.regs s2 = (pre ++ [true] ++ BitCodec.encode (clampScalar25519_32 sk)).length := by
        simp [c8, c7, RAMData.set, hs2Sc, List.length_append, encode_clampScalar25519_32_length, hSkLen]
        omega
      have hs3_8 : c8.data.regs s3 = rem + 1 := by
        simp [c8, c7, RAMData.set, hs3Sc, c6, c5, c4, runPureSeq, pureSeqStep, hs3Rd, hs3_2]
      have hs4_8 : c8.data.regs s4 = (pre ++ [true]).length := by
        simp [c8, c7, RAMData.set, hs4Sc]
      have hemb8 : ∀ j : Fin r, c8.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j => by
        simp [c8, c7, RAMData.set, hembSc j, c6, c5, c4, runPureSeq, pureSeqStep, hembRd j, hemb2 j]
      have eTo8 : PureExec w T S memOK p (12 + (11 * sk.length + 11) + 2) c c8 :=
        ((((((eC0.trans eBr0).trans eRd).trans eInc).trans eBr1).trans eCp).trans eSc).trans
          (eC289.trans eBr32)
      have hNextElem :
          ∃ (sOne : ℕ) (cNext : RAMCfg (r + 8)),
            sOne ≤ 14 * (1 + (BitCodec.encode sk).length) ∧
            PureExec w T S memOK p sOne c cNext ∧
            cNext.pc = basePC + 10 ∧ cNext.time = c.time + sOne ∧ cNext.queries = c.queries ∧
            cNext.touched ⊆ touchedBase ∧
            unpackWords w cNext.data.mem 0 outLen =
              (pre ++ [true] ++ BitCodec.encode (clampScalar25519_32 sk)) ++
                BitCodec.encode rest ++ suf ∧
            (∀ j < wordsFor w outLen, Fits w (cNext.data.mem j)) ∧
            (∀ a, wordsFor w outLen ≤ a → cNext.data.mem a = c.data.mem a) ∧
            cNext.data.regs s0 = c.data.regs s0 ∧ cNext.data.regs s1 = c.data.regs s1 ∧
            cNext.data.regs s2 = (pre ++ [true] ++ BitCodec.encode (clampScalar25519_32 sk)).length ∧
            cNext.data.regs s3 = rem + 1 ∧
            (∀ j : Fin r, cNext.data.regs (emb8 j) = c.data.regs (emb8 j)) := by
        by_cases h32 : sk.length = 32
        · have hpc8 : c8.pc = basePC + 41 := by dsimp [c8]; rw [hs5_7, hs6_7, h32]; simp
          obtain ⟨cCl, eCl, hpcCl, htCl, hqCl, htchCl, hunpCl, hmfCl, hmoCl, hs0Cl, hs1Cl, hs2Cl,
            hs3Cl, hembCl⟩ := clampFiveBits_exec (T := T) hMemMono p hSlice hw64 hFitW hFitLen touchedBase
              hBaseCard hBaseMem hRangeSub (pre ++ [true]) (BitCodec.encode rest ++ suf) sk h32 c8
              (by change unpackWords w cSc.data.mem 0 outLen = _; rw [hmemSc]; exact hUnp6)
              (by intro j hj; change Fits w (cSc.data.mem j); rw [hmemSc]; exact hMemFits6 j hj)
              htchSc hpc8 hs4_8 (by dsimp [c8, c7]; rw [htSc, ht6]; omega)
          have hClEq : clampScalar25519_32 sk = SignalPqxdh.clampScalar25519 sk := by
            simp [clampScalar25519_32, h32]
          refine ⟨12 + (11 * sk.length + 11) + 2 + 55, cCl, by omega, eTo8.trans eCl, hpcCl,
            by rw [htCl]; dsimp [c8, c7]; rw [htSc, ht6]; omega, hqCl.trans (hqSc.trans hqRd), htchCl,
            by rw [hunpCl, hClEq]; simp [List.append_assoc], hmfCl,
            fun a ha => (hmoCl a ha).trans (by change cSc.data.mem a = c.data.mem a; rw [hmemSc]; exact congrFun hmemRd a),
            hs0Cl.trans hs0_8, hs1Cl.trans hs1_8, hs2Cl.trans hs2_8, hs3Cl.trans hs3_8,
            fun j => (hembCl j).trans (hemb8 j)⟩
        · have hpc8 : c8.pc = basePC + 40 := by
            dsimp [c8]; rw [hs5_7, hs6_7]
            simp only [show ¬ (9 * sk.length + 1 = 289) by omega, ↓reduceIte]; dsimp [c7]; rw [hpcSc]
          have eJmp := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c8)
            (by rw [hpc8]; exact (hSlice 40 (by decide)).trans (clampDh_get_31_40 w basePC 9 (by decide)))
            (by dsimp [c8, c7]; rw [htSc, ht6]; omega) hCardSc hMemOKSc
          have hClEq : clampScalar25519_32 sk = sk := by
            simp [clampScalar25519_32, show ¬ (sk.length == 32) = true by simp [h32]]
          refine ⟨12 + (11 * sk.length + 11) + 2 + 1, _, by omega, eTo8.trans eJmp, rfl,
            by dsimp [c8, c7]; rw [htSc, ht6]; omega, hqSc.trans hqRd, htchSc,
            by change unpackWords w cSc.data.mem 0 outLen = _
               rw [hmemSc, hUnp6, hClEq]; simp [List.append_assoc],
            by intro j hj; change Fits w (cSc.data.mem j); rw [hmemSc]; exact hMemFits6 j hj,
            by intro a _; change cSc.data.mem a = c.data.mem a; rw [hmemSc]; exact congrFun hmemRd a,
            hs0_8, hs1_8, hs2_8, hs3_8, hemb8⟩
      obtain ⟨sOne, cNext, hsOneLe, eOne, hpcN, htN, hqN, htchN, hunpN, hmfN, hmoN,
        hs0N, hs1N, hs2N, hs3N, hembN⟩ := hNextElem
      obtain ⟨sRest, cEnd, hsRestLe, eRest, hpcE, htE, hqE, htchE, hunpE, hmfE, hmoE,
        hs0E, hs1E, hs2E, hs3E, hembE⟩ := ih (pre ++ [true] ++ BitCodec.encode (clampScalar25519_32 sk))
          suf rem hRem cNext hunpN hmfN htchN hpcN hs2N hs3N (by rw [htN]; omega)
      refine ⟨sOne + sRest, cEnd, by rw [hEncConsLen]; omega, eOne.trans eRest, hpcE,
        by rw [htE, htN]; omega, hqE.trans hqN, htchE, ?_, hmfE, fun a ha => (hmoE a ha).trans (hmoN a ha),
        hs0E.trans hs0N, hs1E.trans hs1N, ?_, hs3E, fun j => (hembE j).trans (hembN j)⟩
      · rw [hunpE]
        change pre ++ [true] ++ BitCodec.encode (clampScalar25519_32 sk) ++
            BitCodec.encode (rest.map clampScalar25519_32) ++ suf =
          pre ++ (true :: BitCodec.encode (clampScalar25519_32 sk) ++
            BitCodec.encode (rest.map clampScalar25519_32)) ++ suf
        simp [List.append_assoc]
      · rw [hs2E, List.length_append, List.length_append, List.length_singleton,
          encode_clampScalar25519_32_length, hEncConsLen]; omega

public section

/-- Complete `PureExec` specification of `clampDhSecretsCode w basePC` (96 instructions):
clamps the first three `List Bytes` fields of `.dhSecretsResp` in place (leaving all other
`KeyIndResponse` constructors untouched), preserving `s0 = 0`, `s1 = outLen`, all `emb8`
registers, and all memory at `≥ wordsFor w outLen`, in `≤ 14 * outLen + 15` steps. -/
theorem clampDhSecretsCode_exec {r w basePC T S : ℕ} {memOK : Finset ℕ → Prop}
    (hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    (p : RAMProgram (r + 8))
    (hSlice : ∀ j < 96, p[basePC + j]? = (clampDhSecretsCode (r := r) w basePC)[j]?)
    (hw64 : 64 ≤ w) (hFitW : Fits w w)
    (ans : KeyIndResponse)
    (c : RAMCfg (r + 8)) (touchedBase : Finset ℕ)
    (hBaseCard : touchedBase.card ≤ S) (hBaseMem : memOK touchedBase)
    (hRangeSub : Finset.range (wordsFor w (BitCodec.encode ans).length) ⊆ touchedBase)
    (htch : c.touched ⊆ touchedBase) (hpc : c.pc = basePC)
    (hs0 : c.data.regs s0 = 0) (hs1 : c.data.regs s1 = (BitCodec.encode ans).length)
    (hUnp : unpackWords w c.data.mem 0 (BitCodec.encode ans).length = BitCodec.encode ans)
    (hMemFits : ∀ j < wordsFor w (BitCodec.encode ans).length, Fits w (c.data.mem j))
    (hFitLen : Fits w (BitCodec.encode ans).length)
    (hTime : c.time + 14 * (BitCodec.encode ans).length + 15 ≤ T) :
    ∃ (steps : ℕ) (c' : RAMCfg (r + 8)),
      steps ≤ 14 * (BitCodec.encode ans).length + 15 ∧
      PureExec w T S memOK p steps c c' ∧
      c'.pc = basePC + 96 ∧ c'.data.regs s0 = 0 ∧ c'.data.regs s1 = (BitCodec.encode ans).length ∧
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) ∧
      c'.time = c.time + steps ∧ c'.queries = c.queries ∧ c'.touched ⊆ touchedBase ∧
      unpackWords w c'.data.mem 0 (BitCodec.encode ans).length =
        BitCodec.encode (clampDhSecretsResp ans) ∧
      (∀ a, wordsFor w (BitCodec.encode ans).length ≤ a → c'.data.mem a = c.data.mem a) := by
  let outLen := (BitCodec.encode ans).length
  have hw0 : 0 < w := by omega
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hFit3 : Fits w 3 := lt_of_lt_of_le (by decide) hPow64
  have hFit10 : Fits w 10 := lt_of_lt_of_le (by decide) hPow64
  have hFit215 : Fits w 215 := lt_of_lt_of_le (by decide) hPow64
  have hFit1023 : Fits w 1023 := lt_of_lt_of_le (by decide) hPow64
  have hCard0 : c.touched.card ≤ S := le_trans (Finset.card_le_card htch) hBaseCard
  have hMemOK0 : memOK c.touched := hMemMono _ _ htch hBaseMem
  have e0 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := c)
    (by rw [hpc]; exact (hSlice 0 (by decide)).trans (clampDh_get_lt12 w basePC 0 (by decide)))
    hFit10 (by omega) hCard0 hMemOK0
  set c1 := { c with pc := c.pc + 1, data := c.data.set s5 10, time := c.time + 1 }
  have e1 := pureExec_branch_lt (w := w) (T := T) (S := S) (memOK := memOK) (c := c1)
    (by rw [show c1.pc = basePC + 1 by dsimp [c1]; omega]
        exact (hSlice 1 (by decide)).trans (clampDh_get_lt12 w basePC 1 (by decide)))
    (by dsimp [c1]; omega) hCard0 hMemOK0
  set c2 := { c1 with pc := if c1.data.regs s1 < c1.data.regs s5 then basePC + 96 else c1.pc + 1,
                      time := c1.time + 1 }
  have hs0_1 : c1.data.regs s0 = 0 := by simp [c1, RAMData.set, hs0]
  have hs1_1 : c1.data.regs s1 = outLen := by simp [c1, RAMData.set, hs1, outLen]
  have hs5_1 : c1.data.regs s5 = 10 := by simp [c1, RAMData.set]
  have hemb2 : ∀ j : Fin r, c2.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j => by
    simp [c2, c1, RAMData.set]
  by_cases hLt10 : outLen < 10
  · have hNotDh : clampDhSecretsResp ans = ans := by
      cases ans with
      | dhSecretsResp a b c d =>
          exfalso
          have h := (encode_keyIndResponse_tag9_iff (.dhSecretsResp a b c d)).mpr ⟨a, b, c, d, rfl⟩
          exact absurd h.1 (by dsimp only [outLen] at hLt10; omega)
      | _ => rfl
    refine ⟨2, c2, by omega, e0.trans e1,
      by dsimp [c2]; rw [hs1_1, hs5_1]; simp [hLt10], hs0_1, hs1_1, hemb2,
      by simp [c2, c1], rfl, htch, by rw [hNotDh]; exact hUnp, fun _ _ => rfl⟩
  · have hGe10 : 10 ≤ outLen := Nat.le_of_not_lt hLt10
    have hpc2 : c2.pc = basePC + 2 := by dsimp [c2]; rw [hs1_1, hs5_1]; simp [hLt10, c1, hpc]
    have hWfPos : 0 < wordsFor w outLen := by
      unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]; exact Nat.div_pos (by omega) hw0
    have h0Tch : 0 ∈ touchedBase := hRangeSub (Finset.mem_range.mpr hWfPos)
    let blkTag : List (RAMInstr (r + 8)) :=
      [.load s6 s0, .const s5 1023, .bin .and s6 s6 s5, .const s5 215]
    have hBlkTagLen : blkTag.length = 4 := rfl
    have hTagOK : pureSeqOK w touchedBase blkTag c2 := by
      simp [blkTag, pureSeqOK, pureSeqStepOK, pureSeqStep, RAMData.set, RAMBinOp.eval, c2, hs0_1]
      exact ⟨h0Tch, hFit1023, lt_of_le_of_lt Nat.and_le_right hFit1023, hFit215⟩
    have eTag := pureExec_runPureSeq (T := T) hMemMono hBaseCard hBaseMem blkTag c2
      (fun j hj => by
        rw [hBlkTagLen] at hj
        rw [hpc2, show basePC + 2 + j = basePC + (2 + j) by omega, hSlice (2 + j) (by omega),
          clampDh_get_lt12 w basePC (2 + j) (by omega)]
        interval_cases j <;> rfl)
      htch (by dsimp [c2, c1]; rw [hBlkTagLen]; omega) hTagOK
    set c6 := runPureSeq blkTag c2
    have hpc6 : c6.pc = basePC + 6 := by rw [runPureSeq_pc blkTag c2 hTagOK, hpc2]; rfl
    have ht6 : c6.time = c.time + 6 := by rw [runPureSeq_time blkTag c2 hTagOK, hBlkTagLen]
    have htch6 : c6.touched ⊆ touchedBase := runPureSeq_touched_subset blkTag c2 hTagOK htch
    have hCard6 : c6.touched.card ≤ S := le_trans (Finset.card_le_card htch6) hBaseCard
    have hMemOK6 : memOK c6.touched := hMemMono _ _ htch6 hBaseMem
    have hmem6 : c6.data.mem = c.data.mem := runPureSeq_mem_eq blkTag c2 (by simp [blkTag])
    have hs0_6 : c6.data.regs s0 = 0 :=
      (runPureSeq_regs_eq blkTag c2 s0 (by simp [blkTag])).trans hs0_1
    have hs1_6 : c6.data.regs s1 = outLen :=
      (runPureSeq_regs_eq blkTag c2 s1 (by simp [blkTag])).trans hs1_1
    have hemb6 : ∀ j : Fin r, c6.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j =>
      (runPureSeq_regs_eq blkTag c2 (emb8 j) (by simp [blkTag])).trans (hemb2 j)
    have hs6_6 : c6.data.regs s6 = bitsToNat ((BitCodec.encode ans).take 10) := by
      have h : c6.data.regs s6 = c.data.mem 0 &&& 1023 := by
        simp [c6, blkTag, runPureSeq, pureSeqStep, RAMData.set, RAMBinOp.eval, c2, c1, hs0]
      rw [h, mem0_and_1023_eq_bitsToNat w outLen (by omega) hGe10 c.data.mem, hUnp]
    have hs5_6 : c6.data.regs s5 = 215 := by
      simp [c6, blkTag, runPureSeq, pureSeqStep, RAMData.set]
    have eBrTag := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := c6)
      (by rw [hpc6]; exact (hSlice 6 (by decide)).trans (clampDh_get_lt12 w basePC 6 (by decide)))
      (by rw [ht6]; omega) hCard6 hMemOK6
    set c7 := { c6 with pc := if c6.data.regs s6 = c6.data.regs s5 then basePC + 8 else c6.pc + 1,
                        time := c6.time + 1 }
    by_cases hTag215 : bitsToNat ((BitCodec.encode ans).take 10) = 215
    · obtain ⟨a, b, cL, d, rfl⟩ := (encode_keyIndResponse_tag9_iff ans).mp ⟨hGe10, hTag215⟩
      have hpc7 : c7.pc = basePC + 8 := by dsimp [c7]; rw [hs6_6, hs5_6, hTag215]; simp
      let blkInit : List (RAMInstr (r + 8)) := [.const s2 10, .const s3 3]
      have hBlkInitLen : blkInit.length = 2 := rfl
      have hInitOK : pureSeqOK w touchedBase blkInit c7 := by
        simp [blkInit, pureSeqOK, pureSeqStepOK, hFit10, hFit3]
      have eInit := pureExec_runPureSeq (T := T) hMemMono hBaseCard hBaseMem blkInit c7
        (fun j hj => by
          rw [hBlkInitLen] at hj
          rw [hpc7, show basePC + 8 + j = basePC + (8 + j) by omega, hSlice (8 + j) (by omega),
            clampDh_get_lt12 w basePC (8 + j) (by omega)]
          interval_cases j <;> rfl)
        htch6 (by dsimp [c7]; rw [ht6, hBlkInitLen]; omega) hInitOK
      set c9 := runPureSeq blkInit c7
      have hpc9 : c9.pc = basePC + 10 := by rw [runPureSeq_pc blkInit c7 hInitOK, hpc7]; rfl
      have ht9 : c9.time = c.time + 9 := by rw [runPureSeq_time blkInit c7 hInitOK, hBlkInitLen]; dsimp [c7]; rw [ht6]
      have hmem9 : c9.data.mem = c.data.mem := (runPureSeq_mem_eq blkInit c7 (by simp [blkInit])).trans hmem6
      have hs0_9 : c9.data.regs s0 = 0 :=
        (runPureSeq_regs_eq blkInit c7 s0 (by simp [blkInit])).trans hs0_6
      have hs1_9 : c9.data.regs s1 = outLen :=
        (runPureSeq_regs_eq blkInit c7 s1 (by simp [blkInit])).trans hs1_6
      have hs2_9 : c9.data.regs s2 = 10 := by
        simp [c9, blkInit, runPureSeq, pureSeqStep, RAMData.set]
      have hs3_9 : c9.data.regs s3 = 3 := by
        simp [c9, blkInit, runPureSeq, pureSeqStep, RAMData.set]
      have hemb9 : ∀ j : Fin r, c9.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j =>
        (runPureSeq_regs_eq blkInit c7 (emb8 j) (by simp [blkInit])).trans (hemb6 j)
      have hTagLen : (BitCodec.encode (9 : ℕ)).length = 10 := by rw [enc_nat_9_eq]; rfl
      have hEncFull : BitCodec.encode (KeyIndResponse.dhSecretsResp a b cL d) =
          BitCodec.encode (9 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b ++
            BitCodec.encode cL ++ BitCodec.encode d := rfl
      have hLenSum : outLen = 10 + (BitCodec.encode a).length + (BitCodec.encode b).length +
          (BitCodec.encode cL).length + (BitCodec.encode d).length := by
        dsimp only [outLen]; rw [hEncFull]; simp [List.length_append, hTagLen]; omega
      obtain ⟨sA, cA, hsALe, eA, hpcA, htA, hqA, htchA, hunpA, hmfA, hmoA, hs0A, hs1A, hs2A,
        hs3A, hembA⟩ := clampList_exec (T := T) hMemMono p hSlice hw64 hFitW hFitLen touchedBase hBaseCard
          hBaseMem hRangeSub a (BitCodec.encode (9 : ℕ))
          (BitCodec.encode b ++ BitCodec.encode cL ++ BitCodec.encode d) 2 (by decide) c9
          (by rw [hmem9, hUnp, hEncFull]; simp [List.append_assoc])
          (by rw [hmem9]; exact hMemFits) htch6 hpc9 (by rw [hs2_9, hTagLen]) hs3_9
          (by rw [ht9]; dsimp only [outLen] at hLenSum; omega)
      let pA := BitCodec.encode (9 : ℕ) ++ BitCodec.encode (a.map clampScalar25519_32)
      have hpALen : pA.length = 10 + (BitCodec.encode a).length := by
        dsimp only [pA]; rw [List.length_append, hTagLen, encode_list_clamp_length]
      obtain ⟨sB, cB, hsBLe, eB, hpcB, htB, hqB, htchB, hunpB, hmfB, hmoB, hs0B, hs1B, hs2B,
        hs3B, hembB⟩ := clampList_exec (T := T) hMemMono p hSlice hw64 hFitW hFitLen touchedBase hBaseCard
          hBaseMem hRangeSub b pA (BitCodec.encode cL ++ BitCodec.encode d) 1 (by decide) cA
          (by rw [hunpA]; simp [pA, List.append_assoc]) hmfA htchA hpcA
          (by rw [hs2A, hTagLen, hpALen]) hs3A (by rw [htA, ht9]; dsimp only [outLen] at hLenSum; omega)
      let pB := pA ++ BitCodec.encode (b.map clampScalar25519_32)
      have hpBLen : pB.length = 10 + (BitCodec.encode a).length + (BitCodec.encode b).length := by
        dsimp only [pB]; rw [List.length_append, hpALen, encode_list_clamp_length]
      obtain ⟨sC, cC, hsCLe, eC, hpcC, htC, hqC, htchC, hunpC, hmfC, hmoC, hs0C, hs1C, hs2C,
        hs3C, hembC⟩ := clampList_exec (T := T) hMemMono p hSlice hw64 hFitW hFitLen touchedBase hBaseCard
          hBaseMem hRangeSub cL pB (BitCodec.encode d) 0 (by decide) cB
          (by rw [hunpB]; simp [pB, List.append_assoc]) hmfB htchB hpcB
          (by rw [hs2B, hpALen, hpBLen]) hs3B (by rw [htB, htA, ht9]; dsimp only [outLen] at hLenSum; omega)
      have hCardC : cC.touched.card ≤ S := le_trans (Finset.card_le_card htchC) hBaseCard
      have hMemOKC : memOK cC.touched := hMemMono _ _ htchC hBaseMem
      have eExit0 := pureExec_const (w := w) (T := T) (S := S) (memOK := memOK) (c := cC)
        (by rw [hpcC]; exact (hSlice 10 (by decide)).trans (clampDh_get_lt12 w basePC 10 (by decide)))
        hFit0 (by rw [htC, htB, htA, ht9]; dsimp only [outLen] at hLenSum; omega) hCardC hMemOKC
      set cE1 := { cC with pc := cC.pc + 1, data := cC.data.set s5 0, time := cC.time + 1 }
      have eExit1 := pureExec_branch_eq (w := w) (T := T) (S := S) (memOK := memOK) (c := cE1)
        (by rw [show cE1.pc = basePC + 11 by dsimp [cE1]; rw [hpcC]]
            exact (hSlice 11 (by decide)).trans (clampDh_get_lt12 w basePC 11 (by decide)))
        (by dsimp [cE1]; rw [htC, htB, htA, ht9]; dsimp only [outLen] at hLenSum; omega) hCardC hMemOKC
      set cEnd := { cE1 with pc := if cE1.data.regs s3 = cE1.data.regs s5 then basePC + 96 else cE1.pc + 1,
                             time := cE1.time + 1 }
      have hpcEnd : cEnd.pc = basePC + 96 := by simp [cEnd, cE1, RAMData.set, hs3C]
      have eAll : PureExec w T S memOK p ((2 + (4 + 1 + 2)) + (sA + sB + sC) + 2) c cEnd :=
        (((e0.trans e1).trans ((eTag.trans eBrTag).trans eInit)).trans
          ((eA.trans eB).trans eC)).trans (eExit0.trans eExit1)
      refine ⟨(2 + (4 + 1 + 2)) + (sA + sB + sC) + 2, cEnd, by dsimp only [outLen] at hLenSum; omega,
        eAll, hpcEnd,
        by simp [cEnd, cE1, RAMData.set, hs0C, hs0B, hs0A, hs0_9],
        by simp [cEnd, cE1, RAMData.set, hs1C, hs1B, hs1A, hs1_9, outLen],
        fun j => by simp [cEnd, cE1, RAMData.set, hembC j, hembB j, hembA j, hemb9 j],
        by dsimp [cEnd, cE1]; rw [htC, htB, htA, ht9]; omega,
        hqC.trans (hqB.trans (hqA.trans ((runPureSeq_queries blkInit c7).trans (runPureSeq_queries blkTag c2)))),
        htchC,
        by change unpackWords w cC.data.mem 0 outLen = _; rw [hunpC]; rfl,
        fun a ha => (hmoC a ha).trans ((hmoB a ha).trans ((hmoA a ha).trans (congrFun hmem9 a)))⟩
    · have hNotDh : clampDhSecretsResp ans = ans := by
        cases ans with
        | dhSecretsResp a b c d =>
            exfalso
            exact hTag215 ((encode_keyIndResponse_tag9_iff (.dhSecretsResp a b c d)).mpr ⟨a, b, c, d, rfl⟩).2
        | _ => rfl
      have hpc7 : c7.pc = basePC + 7 := by dsimp [c7]; rw [hs6_6, hs5_6]; simp [hTag215, hpc6]
      have eJmp := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := c7)
        (by rw [hpc7]; exact (hSlice 7 (by decide)).trans (clampDh_get_lt12 w basePC 7 (by decide)))
        (by dsimp [c7]; rw [ht6]; omega) hCard6 hMemOK6
      refine ⟨8, _, by omega, ((e0.trans e1).trans (eTag.trans eBrTag)).trans eJmp,
        rfl, hs0_6, hs1_6, hemb6, by dsimp [c7]; rw [ht6],
        runPureSeq_queries blkTag c2, htch6,
        by change unpackWords w c6.data.mem 0 outLen = _; rw [hmem6, hNotDh]; exact hUnp,
        fun a _ => congrFun hmem6 a⟩

end

/-! ## §6. Single-Query `.revealDhSecrets` Clamping Handler & Instruction-Bit Bounds -/

private theorem mem_supportAnsAt_pure_cl {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} (a x : α) :
    x ∈ supportAnsAt (spec := W) ansW (pure a) ↔ x = a := by
  simp [supportAnsAt]

private theorem mem_supportAnsAt_query_inr_bind_cl {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} (q0 : W.Domain)
    (k : W.Range q0 → OracleComp (unifSpec + W) α) (x : α) :
    x ∈ supportAnsAt (spec := W) ansW (query (spec := unifSpec + W) (.inr q0) >>= k) ↔
      ∃ ans : W.Range q0, ShortAnsAt W ansW q0 ans ∧
        x ∈ supportAnsAt (spec := W) ansW (k ans) := by
  simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff]
  have hQ : simulateQ (_root_.MainSecurity.restrictAnsAt (spec := W) ansW)
      (query (spec := unifSpec + W) (.inr q0)) =
      _root_.MainSecurity.restrictAnsAt (spec := W) ansW (.inr q0) := by
    simp [OracleSpec.query]
  rw [hQ]
  constructor
  · rintro ⟨ans, hMem, hk⟩
    simp only [_root_.MainSecurity.restrictAnsAt, support_map, Set.mem_image] at hMem
    rcases hMem with ⟨⟨a, ha⟩, _, rfl⟩
    exact ⟨a, ha, hk⟩
  · rintro ⟨ans, hSh, hk⟩
    refine ⟨ans, ?_, hk⟩
    simp only [_root_.MainSecurity.restrictAnsAt, support_map, Set.mem_image]
    exact ⟨⟨ans, hSh⟩, by simp, rfl⟩

public section

/-- Complete single-query execution specification for `.revealDhSecrets` with in-place RFC 7748
clamping (`pc = basePC .. basePC + 32` is `revDhHandlerCode.dropLast`, `pc = basePC + 33` is
`.jump clampPC`, `pc = clampPC .. clampPC + 95` is `clampDhSecretsCode w clampPC`, and
`pc = clampPC + 96` is `.halt s0 s1`). Emits `BitCodec.encode (clampDhSecretsResp ans)`. -/
theorem revDhClampHandler_exec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w qConst qLen basePC clampPC T Q S fuel : ℕ} {memOK : Finset ℕ → Prop}
    (hMemMono : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → memOK s₂ → memOK s₁)
    {ansW : W.Domain → ℕ} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot (r + 8) → Prop}
    (p : RAMProgram (r + 8))
    (hSliceRev : ∀ j < 33, p[basePC + j]? = (revDhHandlerCode (r := r) w qConst qLen basePC)[j]?)
    (hJmp : p[basePC + 33]? = some (.jump clampPC))
    (hSliceClamp : ∀ j < 96, p[clampPC + j]? = (clampDhSecretsCode (r := r) w clampPC)[j]?)
    (hHalt : p[clampPC + 96]? = some (.halt s0 s1))
    (hw64 : 64 ≤ w) (hqLen0 : 0 < qLen) (hqLenW : qLen < w)
    (q0 : W.Domain) (hRange : W.Range q0 = KeyIndResponse)
    (hQEncLen : (BitCodec.encode q0).length = qLen)
    (hQEncNat : bitsToNat (BitCodec.encode q0) = qConst)
    (hQDec : BitCodec.decode (α := W.Domain) (BitCodec.encode q0) = some (q0, []))
    (hQBuf : qBufOK qLen (BitCodec.encode q0))
    (hPairEnc : ∀ ans : W.Range q0,
      (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).drop qLen =
        BitCodec.encode (α := KeyIndResponse) (hRange ▸ ans) ∧
      qLen ≤ (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).length)
    (c : RAMCfg (r + 8)) (hpc : c.pc = basePC)
    (mMax : ℕ) (hmMax : max 1 (wordsFor w (qLen + ansW q0)) ≤ mMax)
    (touchedBase : Finset ℕ) (hBaseCard : touchedBase.card ≤ S) (hBaseMem : memOK touchedBase)
    (hRangeSub : Finset.range mMax ⊆ touchedBase) (htch : c.touched ⊆ touchedBase)
    (hFitK : Fits w (2 ^ qLen - 1)) (hFitW : Fits w w)
    (hFitAns : Fits w (qLen + ansW q0 + w - 1)) (hFitM : Fits w mMax)
    (hq1 : c.queries + 1 ≤ Q)
    (hTime : c.time + 22 * mMax + 14 * ansW q0 + 40 ≤ T)
    (hFuel : 20 * mMax + 14 * ansW q0 + 35 ≤ fuel)
    (hPost : ∀ (ans : W.Range q0) (c' : RAMCfg (r + 8)),
      (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).length ≤ qLen + ansW q0 →
      (∀ a ≥ mMax, c'.data.mem a = c.data.mem a) →
      (∀ j : Fin r, c'.data.regs (emb8 j) = c.data.regs (emb8 j)) →
      c'.touched ⊆ touchedBase → c'.queries = c.queries + 1 →
      post (BitCodec.encode (clampDhSecretsResp (hRange ▸ ans))) ⟨c'.data, c'.touched⟩) :
    ramRunHaltsAt W w p T Q S ansW memOK post fuel c ∧
    ramCanonQueriesWhere W w qBufOK p T ansW fuel c ∧
    ∃ snapOf : W.Range q0 → RAMSnapshot (r + 8),
      (∀ ans, ShortAnsAt W ansW q0 ans →
        post (BitCodec.encode (clampDhSecretsResp (hRange ▸ ans))) (snapOf ans)) ∧
      _root_.MainSecurity.eqOnAnsAt (spec := W) ansW
        ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot (r + 8)))) <$>
          ramRunWithin (spec := W) w RAMMacros.none p T fuel c)
        (do let ans ← (query (spec := unifSpec + W) (.inr q0) : OracleComp (unifSpec + W) (W.Range q0))
            pure (some (BitCodec.encode (clampDhSecretsResp (hRange ▸ ans)), snapOf ans))) := by
  have hw0 : 0 < w := by omega
  have hFit1 : Fits w 1 := lt_of_le_of_lt (by omega) hFitW
  have hBitsLt : ∀ bs : List Bool, bitsToNat bs < 2 ^ bs.length := fun bs => by
    induction bs with
    | nil => simp [bitsToNat]
    | cons b bs ih => simp only [bitsToNat, List.length_cons, Nat.pow_succ]; cases b <;> simp <;> omega
  have hFitQConst : Fits w qConst := by
    rw [← hQEncNat, Fits]
    exact lt_of_lt_of_le (hBitsLt _) (Nat.pow_le_pow_right (by decide) (by rw [hQEncLen]; omega))
  have hwfQ : wordsFor w qLen = 1 := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hm1 : 1 ≤ mMax := le_trans (le_max_left _ _) hmMax
  have h0Mem : 0 ∈ touchedBase := hRangeSub (Finset.mem_range.mpr (by omega))
  let blk : List (RAMInstr (r + 8)) :=
    [.const s0 0, .const s1 qConst, .store s0 s1, .const s2 qLen]
  have hBlk : blk.length = 4 := rfl
  have hOK : pureSeqOK w touchedBase blk c := by
    simp [blk, pureSeqOK, pureSeqStepOK, pureSeqStep, RAMData.set]
    exact ⟨Nat.two_pow_pos w, hFitQConst, h0Mem, lt_trans hqLenW hFitW⟩
  have ePre := pureExec_runPureSeq (T := T) hMemMono hBaseCard hBaseMem blk c
    (fun j hj => by
      rw [hBlk] at hj
      rw [hpc, hSliceRev j (by omega)]
      interval_cases j <;> rfl)
    htch (by rw [hBlk]; omega) hOK
  rw [hBlk] at ePre
  set c4 := runPureSeq blk c
  have hpc4 : c4.pc = basePC + 4 := by rw [runPureSeq_pc blk c hOK, hpc]; rfl
  have htime4 : c4.time = c.time + 4 := runPureSeq_time blk c hOK
  have htch4 : c4.touched ⊆ touchedBase := runPureSeq_touched_subset blk c hOK htch
  have hq4 : c4.queries = c.queries := runPureSeq_queries blk c
  have hs0_4 : c4.data.regs s0 = 0 := by simp [c4, blk, runPureSeq, pureSeqStep, RAMData.set]
  have hs2_4 : c4.data.regs s2 = qLen := by simp [c4, blk, runPureSeq, pureSeqStep, RAMData.set]
  have hmem4 : c4.data.mem = Function.update c.data.mem 0 qConst := by
    simp [c4, blk, runPureSeq, pureSeqStep, RAMData.set]
  have hUnpackQ : unpackWords w c4.data.mem 0 qLen = BitCodec.encode q0 := by
    have hpack : packBits w (BitCodec.encode q0) = [qConst] := by
      unfold packBits; rw [hQEncLen, hwfQ, ← hQEncNat]
      cases hq : BitCodec.encode q0 with
      | nil => rw [hq] at hQEncLen; simp at hQEncLen; omega
      | cons b bs =>
          have htake : (b :: bs).take w = b :: bs := List.take_of_length_le (by rw [← hq, hQEncLen]; omega)
          simp [_root_.MainSecurity.packBitsAux, htake]
    have hww : writeWords c4.data.mem 0 (packBits w (BitCodec.encode q0)) = c4.data.mem := by
      funext a; rw [hpack]; simp only [writeWords, List.length_singleton]
      split_ifs with h
      · have ha0 : a = 0 := by omega
        subst ha0; simp [hmem4]
      · rfl
    have := unpackWords_writeWords_packBits hw0 c4.data.mem 0 (BitCodec.encode q0)
    rw [hQEncLen, hww] at this; exact this
  have h4 : p[c4.pc]? = some (.query s0 s2 s0 s1) := by rw [hpc4]; exact hSliceRev 4 (by decide)
  let mkC5 (ans : W.Range q0) : RAMCfg (r + 8) :=
    let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
    let ws := packBits w bits
    { pc := basePC + 5
      data := ⟨Function.update c4.data.regs s1 bits.length, writeWords c4.data.mem 0 ws⟩
      time := c4.time + 1 + 1 + ws.length
      queries := c4.queries + 1
      touched := c4.touched ∪ Finset.Ico 0 1 ∪ Finset.Ico 0 ws.length }
  have hStep4 :
      ramStepWithin (spec := W) w RAMMacros.none T p c4 =
        (do let ans ← (query (spec := unifSpec + W) (.inr q0) : OracleComp (unifSpec + W) (W.Range q0))
            let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
            let ws := packBits w bits
            if Fits w bits.length ∧ Fits w (0 + ws.length) then
              if c4.time + 1 + 1 + ws.length ≤ T then pure (.next (mkC5 ans)) else pure .fault
            else pure .fault) := by
    unfold ramStepWithin ramInstrPreCost ramStep; rw [h4]; dsimp only
    simp only [hs0_4, hs2_4, hwfQ, Nat.zero_add, show c4.time + (1 + 1) ≤ T by omega, ↓reduceIte,
      hFit1, hUnpackQ, hQDec, bind_assoc]
    congr 1; funext ans
    split_ifs <;> simp [mkC5, hpc4, Nat.add_assoc] <;> omega
  have hAnsBounds : ∀ ans : W.Range q0, ShortAnsAt W ansW q0 ans →
      let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
      bits.length ≤ qLen + ansW q0 ∧ (packBits w bits).length ≤ mMax ∧
      Fits w bits.length ∧ Fits w (0 + (packBits w bits).length) ∧
      c4.time + 1 + 1 + (packBits w bits).length ≤ T := fun ans hSh => by
    have hSh' : (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).length ≤ qLen + ansW q0 := by
      rw [← hQEncLen]; exact hSh
    have hwsLe : (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q'))).length ≤ mMax := by
      rw [packBits_length hw0]
      exact le_trans (wordsFor_mono w hSh') (le_trans (le_max_right _ _) hmMax)
    exact ⟨hSh', hwsLe, lt_of_le_of_lt (by omega) hFitAns, lt_of_le_of_lt (by omega) hFitM, by omega⟩
  have hCont : ∀ (ans : W.Range q0),
      (BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')).length ≤ qLen + ansW q0 →
      let c5 := mkC5 ans
      ramRunHaltsAt W w p T Q S ansW memOK post (fuel - 5) c5 ∧
      ramCanonQueriesWhere W w qBufOK p T ansW (fuel - 5) c5 ∧
      ∃ cEnd, post (BitCodec.encode (clampDhSecretsResp (hRange ▸ ans))) ⟨cEnd.data, cEnd.touched⟩ ∧
        ramRunWithin (spec := W) w RAMMacros.none p T (fuel - 5) c5 =
          pure (some (BitCodec.encode (clampDhSecretsResp (hRange ▸ ans)), cEnd)) := by
    intro ans hSh
    let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q' : W.Domain, W.Range q')
    let ws := packBits w bits
    have hwsLen : ws.length = wordsFor w bits.length := packBits_length hw0 bits
    have hmLe : wordsFor w bits.length ≤ mMax :=
      le_trans (wordsFor_mono w hSh) (le_trans (le_max_right _ _) hmMax)
    let c5 := mkC5 ans
    have htch5 : c5.touched ⊆ touchedBase := Finset.union_subset (Finset.union_subset htch4
      (fun x hx => by rw [Finset.mem_Ico] at hx; exact hRangeSub (Finset.mem_range.mpr (by omega))))
      (fun x hx => by rw [Finset.mem_Ico, hwsLen] at hx; exact hRangeSub (Finset.mem_range.mpr (by omega)))
    have hShiftSlice : ∀ j < 28, p[(basePC + 5) + j]? = (shiftPrefixCode (r := r) w qLen (basePC + 5))[j]? := by
      intro j hj
      rw [show (basePC + 5) + j = basePC + (5 + j) by omega, hSliceRev (5 + j) (by omega)]
      dsimp only [revDhHandlerCode]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]; simp
    have hMem5 : ∀ j < wordsFor w bits.length, c5.data.mem (0 + j) = (packBits w bits).getD j 0 := by
      intro j hj; dsimp only [c5, mkC5, writeWords]
      have hj' : j < (packBits w bits).length := hwsLen.symm ▸ hj
      dsimp only [bits] at hj' ⊢
      simp only [Nat.zero_add, Nat.zero_le, true_and, Nat.sub_zero, hj', ↓reduceIte]
    obtain ⟨hDrop, hQLenLe⟩ := hPairEnc ans
    have hOutLenEq : (BitCodec.encode (hRange ▸ ans)).length = bits.length - qLen := by
      rw [← hDrop, List.length_drop]
    have hOutLenLe : (BitCodec.encode (hRange ▸ ans)).length ≤ ansW q0 := by
      dsimp only [bits] at hOutLenEq; omega
    obtain ⟨stepsS, cSh, hStepsS, eShift, hpcSh, hs0Sh, hs1Sh, hembSh, htimeSh, hqSh, htchSh,
      hUnpackSh, hFitsSh, hMemOutSh⟩ :=
      shiftPrefixCode_exec_fits (T := T) hMemMono p hShiftSlice hqLen0 hqLenW 0 bits hQLenLe c5 touchedBase
        hBaseCard hBaseMem
        (fun x hx => by rw [Finset.mem_Ico] at hx; exact hRangeSub (Finset.mem_range.mpr (by omega)))
        htch5 rfl
        (by dsimp [c5, mkC5]; simp [hs0_4])
        (by dsimp [c5, mkC5]; exact Function.update_self _ _ _) hMem5 hFitK hFitW
        (lt_of_le_of_lt (by dsimp only [bits]; omega) hFitAns) (lt_of_le_of_lt (by omega) hFitM)
        (by dsimp [c5, mkC5]; rw [hwsLen]; omega)
    have hNwLe : wordsFor w (BitCodec.encode (hRange ▸ ans)).length ≤ wordsFor w bits.length :=
      wordsFor_mono w (by rw [hOutLenEq]; exact Nat.sub_le _ _)
    have eJmp := pureExec_jump (w := w) (T := T) (S := S) (memOK := memOK) (c := cSh)
      (by rw [show cSh.pc = basePC + 33 by omega]; exact hJmp)
      (by dsimp [c5, mkC5] at htimeSh; rw [hwsLen] at htimeSh; omega)
      (le_trans (Finset.card_le_card htchSh) hBaseCard) (hMemMono _ _ htchSh hBaseMem)
    set cJ := { cSh with pc := clampPC, time := cSh.time + 1 }
    obtain ⟨stepsCl, cCl, hStepsCl, eCl, hpcCl, hs0Cl, hs1Cl, hembCl, htimeCl, hqCl, htchCl,
      hunpCl, hMemOutCl⟩ := clampDhSecretsCode_exec (T := T) hMemMono p hSliceClamp hw64 hFitW
        (hRange ▸ ans) cJ touchedBase hBaseCard hBaseMem
        (fun x hx => hRangeSub (Finset.mem_range.mpr (by rw [Finset.mem_range] at hx; omega)))
        htchSh rfl hs0Sh (by rw [hOutLenEq]; exact hs1Sh)
        (by change unpackWords w cSh.data.mem 0 _ = _; rw [hOutLenEq, hUnpackSh, hDrop])
        (fun j hj => by simpa using hFitsSh j (lt_of_lt_of_le hj hNwLe))
        (lt_of_le_of_lt (by omega) hFitAns)
        (by dsimp [cJ]; dsimp [c5, mkC5] at htimeSh; rw [hwsLen] at htimeSh; omega)
    have hHaltPC : p[cCl.pc]? = some (.halt s0 s1) := by rw [hpcCl]; exact hHalt
    have hNwLeM : wordsFor w (BitCodec.encode (hRange ▸ ans)).length ≤ mMax := le_trans hNwLe hmLe
    set cEnd := { cCl with time := cCl.time + 1 + wordsFor w (BitCodec.encode (hRange ▸ ans)).length,
                           touched := cCl.touched ∪ Finset.Ico 0 (0 + wordsFor w (BitCodec.encode (hRange ▸ ans)).length) }
    have hStepHalt : ramStepWithin (spec := W) w RAMMacros.none T p cCl =
        pure (.halt (BitCodec.encode (clampDhSecretsResp (hRange ▸ ans))) cEnd) := by
      unfold ramStepWithin ramInstrPreCost ramStep; rw [hHaltPC]; dsimp only
      have hT1 : cCl.time + (1 + wordsFor w (BitCodec.encode (hRange ▸ ans)).length) ≤ T := by
        dsimp [cJ, c5, mkC5] at htimeCl htimeSh; rw [hwsLen] at htimeSh; omega
      have hT2 : cCl.time + 1 + wordsFor w (BitCodec.encode (hRange ▸ ans)).length ≤ T := by omega
      have hF : Fits w (wordsFor w (BitCodec.encode (hRange ▸ ans)).length) :=
        lt_of_le_of_lt (by omega) hFitM
      simp only [hs0Cl, hs1Cl, Nat.zero_add, hT1, hT2, hF, ↓reduceIte, pure_bind, hunpCl, cEnd]
    have htchEnd : cEnd.touched ⊆ touchedBase := Finset.union_subset htchCl fun x hx => by
      rw [Finset.mem_Ico] at hx; exact hRangeSub (Finset.mem_range.mpr (by omega))
    have hMemEnd : ∀ a ≥ mMax, cEnd.data.mem a = c.data.mem a := fun a ha => by
      refine (hMemOutCl a (by omega)).trans ((hMemOutSh a (Or.inr (by omega))).trans ?_)
      have h2 : c5.data.mem a = c4.data.mem a := by
        dsimp only [c5, mkC5, writeWords]; rw [ite_eq_right_iff]; intro h; rw [hwsLen] at h; omega
      exact h2.trans (by rw [hmem4, Function.update_of_ne (by omega)])
    have hembEnd : ∀ j : Fin r, cEnd.data.regs (emb8 j) = c.data.regs (emb8 j) := fun j =>
      (hembCl j).trans ((hembSh j).trans ((by simp [c5, mkC5] : c5.data.regs (emb8 j) = c4.data.regs (emb8 j)).trans
        (runPureSeq_regs_eq blk c (emb8 j) (by simp [blk]))))
    have hqCl' : cCl.queries = c.queries + 1 := hqCl.trans (hqSh.trans (by dsimp [c5, mkC5]; omega))
    have eTotal : PureExec w T S memOK p (stepsS + 1 + stepsCl) c5 cCl := (eShift.trans eJmp).trans eCl
    obtain ⟨fRem, hfRem⟩ : ∃ fRem, fuel - 5 = (stepsS + 1 + stepsCl) + (fRem + 1) :=
      ⟨fuel - 5 - (stepsS + 1 + stepsCl) - 1, by omega⟩
    rw [hfRem]
    refine ⟨eTotal.ramRunHaltsAt (by dsimp [c5, mkC5]; omega) ?_, eTotal.ramCanonQueriesWhere ?_, cEnd,
      hPost ans cEnd hSh hMemEnd hembEnd htchEnd hqCl', ?_⟩
    · refine ⟨by dsimp [cJ, c5, mkC5] at htimeCl htimeSh; rw [hwsLen] at htimeSh; omega, hqCl' ▸ hq1,
        le_trans (Finset.card_le_card htchCl) hBaseCard, hMemMono _ _ htchCl hBaseMem,
        by unfold _root_.MainSecurity.ramQueryPreOK; rw [hHaltPC]; trivial, fun st hst => ?_⟩
      rw [hStepHalt, mem_supportAnsAt_pure_cl] at hst; subst hst
      exact ⟨by dsimp [cEnd, cJ, c5, mkC5] at htimeCl htimeSh ⊢; rw [hwsLen] at htimeSh; omega,
        hqCl' ▸ hq1, le_trans (Finset.card_le_card htchEnd) hBaseCard, hMemMono _ _ htchEnd hBaseMem,
        hPost ans cEnd hSh hMemEnd hembEnd htchEnd hqCl'⟩
    · refine ⟨by rw [hHaltPC]; trivial, fun st hst => ?_⟩
      rw [hStepHalt, mem_supportAnsAt_pure_cl] at hst; subst hst; trivial
    · rw [eTotal.ramRunWithin, _root_.MainSecurity.ramRunWithin.eq_def]; dsimp only; rw [hStepHalt, pure_bind]
  obtain ⟨f4, hf4⟩ : ∃ f4, fuel = 4 + (f4 + 1) := ⟨fuel - 5, by omega⟩
  have hf4Eq : f4 = fuel - 5 := by omega
  rw [hf4]
  refine ⟨ePre.ramRunHaltsAt (by omega) ?_, ePre.ramCanonQueriesWhere ?_, ?_⟩
  · refine ⟨by omega, by omega, le_trans (Finset.card_le_card htch4) hBaseCard,
      hMemMono _ _ htch4 hBaseMem, ?_, fun st hst => ?_⟩
    · unfold _root_.MainSecurity.ramQueryPreOK; rw [h4]; dsimp only
      simp only [hs0_4, hs2_4, hwfQ, Nat.zero_add]
      have hSub : c4.touched ∪ Finset.Ico 0 1 ⊆ touchedBase := Finset.union_subset htch4 fun x hx => by
        rw [Finset.mem_Ico] at hx; exact hRangeSub (Finset.mem_range.mpr (by omega))
      exact ⟨hq4 ▸ hq1, le_trans (Finset.card_le_card hSub) hBaseCard, hMemMono _ _ hSub hBaseMem⟩
    · rw [hStep4, mem_supportAnsAt_query_inr_bind_cl] at hst
      obtain ⟨ans, hSh, hst⟩ := hst
      obtain ⟨hSh', -, hF1, hF2, hTLe⟩ := hAnsBounds ans hSh
      simp only [hF1, hF2, and_self, ↓reduceIte, hTLe, mem_supportAnsAt_pure_cl] at hst
      subst hst; rw [hf4Eq]; exact (hCont ans hSh').1
  · refine ⟨by rw [h4]; intro _; rw [hs0_4, hs2_4, hUnpackQ]; exact hQBuf, fun st hst => ?_⟩
    rw [hStep4, mem_supportAnsAt_query_inr_bind_cl] at hst
    obtain ⟨ans, hSh, hst⟩ := hst
    obtain ⟨hSh', -, hF1, hF2, hTLe⟩ := hAnsBounds ans hSh
    simp only [hF1, hF2, and_self, ↓reduceIte, hTLe, mem_supportAnsAt_pure_cl] at hst
    subst hst; rw [hf4Eq]; exact (hCont ans hSh').2.1
  · classical
    let snapOf : W.Range q0 → RAMSnapshot (r + 8) := fun ans =>
      if h : ShortAnsAt W ansW q0 ans then
        let cEnd := (hCont ans (hAnsBounds ans h).1).2.2.choose
        ⟨cEnd.data, cEnd.touched⟩
      else RAMSnapshot.empty (r + 8)
    refine ⟨snapOf, fun ans hSh => by
      simp only [snapOf, hSh, ↓reduceDIte]
      exact (hCont ans (hAnsBounds ans hSh).1).2.2.choose_spec.1, ?_⟩
    unfold _root_.MainSecurity.eqOnAnsAt
    rw [ePre.ramRunWithin, _root_.MainSecurity.ramRunWithin.eq_def]; dsimp only; rw [hStep4]
    have hQ : simulateQ (_root_.MainSecurity.restrictAnsAt (spec := W) ansW)
        (query (spec := unifSpec + W) (.inr q0)) =
        _root_.MainSecurity.restrictAnsAt (spec := W) ansW (.inr q0) := by simp [OracleSpec.query]
    have hR : _root_.MainSecurity.restrictAnsAt (spec := W) ansW (.inr q0) =
        Subtype.val <$> (query (spec := unifSpec + _root_.MainSecurity.specAnsAt W ansW) (.inr q0) :
          OracleComp (unifSpec + _root_.MainSecurity.specAnsAt W ansW)
            { ans : W.Range q0 // ShortAnsAt W ansW q0 ans }) := rfl
    simp only [bind_assoc, map_eq_bind_pure_comp, Function.comp, simulateQ_bind, hQ, hR, pure_bind]
    congr 1; funext ⟨ans, hSh⟩
    obtain ⟨hSh', -, hF1, hF2, hTLe⟩ := hAnsBounds ans hSh
    simp only [hF1, hF2, and_self, ↓reduceIte, hTLe, simulateQ_pure, pure_bind]
    rw [hf4Eq, (hCont ans hSh').2.2.choose_spec.2]
    simp [snapOf, hSh]

end

/-! ## §7. Static Instruction-Bit Bounds (`clampDhSecretsCode`, `hndlKeygenHop1FsPrologue`) -/

private def SmallInstr192 {r : ℕ} (i : RAMInstr (r + 8)) : Prop :=
  match i with
  | .const _ v => v < 2 ^ 192
  | .branch _ tgt => tgt < 2 ^ 18
  | .jump tgt => tgt < 2 ^ 18
  | .macro _ _ _ _ _ => False
  | _ => True

private theorem ramInstrBits_small192_le {r : ℕ} (hr : r ≤ 248) (i : RAMInstr (r + 8))
    (hi : SmallInstr192 i) : ramInstrBits i ≤ 425 := by
  have hReg : ∀ j : Fin (r + 8), natFieldBits j.val ≤ 30 := fun j =>
    (natFieldBits_le_of_lt_pow (k := 12) (by omega)).trans (by decide)
  have hTgt : ∀ x < 2 ^ 18, natFieldBits x ≤ 38 := fun x hx =>
    (natFieldBits_le_of_lt_pow (k := 18) hx).trans (by decide)
  cases i with
  | const d v =>
      dsimp only [ramInstrBits]
      have := hReg d
      have : natFieldBits v ≤ 386 := (natFieldBits_le_of_lt_pow (k := 192) hi).trans (by decide)
      omega
  | branch cond tgt =>
      cases cond with
      | eq a b | lt a b =>
          dsimp only [ramInstrBits]; have := hReg a; have := hReg b; have := hTgt tgt hi; omega
  | jump tgt => dsimp only [ramInstrBits]; have := hTgt tgt hi; omega
  | copy d s | load d s | store d s | halt d s | rand d s =>
      dsimp only [ramInstrBits]; have := hReg d; have := hReg s; omega
  | bin _ d a b =>
      dsimp only [ramInstrBits]; have := hReg d; have := hReg a; have := hReg b; omega
  | query p l o ol =>
      dsimp only [ramInstrBits]; have := hReg p; have := hReg l; have := hReg o; have := hReg ol; omega
  | «macro» _ _ _ _ _ => exact False.elim hi

private theorem ramInstrBits_small192_sum_le {r : ℕ} (hr : r ≤ 248)
    (xs : List (RAMInstr (r + 8))) (hAll : xs.Forall SmallInstr192) :
    (xs.map ramInstrBits).sum ≤ xs.length * 425 := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.forall_cons, List.map_cons, List.sum_cons, List.length_cons] at hAll ⊢
      have := ramInstrBits_small192_le hr a hAll.1
      have := ih hAll.2
      omega

public section

/-- Instruction-bit bound for `clampDhSecretsCode w basePC` (`96 * 425 = 40800 ≤ 41000`). -/
theorem ramInstrBits_clampDhSecretsCode_le {r w basePC : ℕ}
    (hr : r ≤ 248) (hw192 : w ≤ 192) (hBase : basePC + 96 < 2 ^ 18) :
    ((clampDhSecretsCode (r := r) w basePC).map ramInstrBits).sum ≤ 41000 := by
  have hSum := ramInstrBits_small192_sum_le hr (clampDhSecretsCode (r := r) w basePC) (by
    have h192 : 8192 < (2 : ℕ) ^ 192 := by decide
    unfold clampDhSecretsCode readBitCode clearBitCode setBitCode
    simp only [List.cons_append, List.nil_append, List.Forall, SmallInstr192, true_and]
    repeat (apply And.intro; · omega)
    omega)
  rw [clampDhSecretsCode_length] at hSum; omega

/-- Instruction-bit bound for `hndlKeygenHop1FsPrologue w qStart corrBase clampPC`
(`112 * 425 = 47600 ≤ 50000`). -/
theorem ramInstrBits_hndlKeygenHop1FsPrologue_le {r w qStart corrBase clampPC : ℕ}
    (hr : r ≤ 248) (hw192 : w ≤ 192) (hq192 : qStart < 2 ^ 192) (hcb192 : corrBase < 2 ^ 192)
    (hClamp : clampPC < 2 ^ 18) :
    ((hndlKeygenHop1FsPrologue (r := r) w qStart corrBase clampPC).map ramInstrBits).sum ≤ 50000 := by
  have hSum := ramInstrBits_small192_sum_le hr
    (hndlKeygenHop1FsPrologue (r := r) w qStart corrBase clampPC) (by
      have h192 : 8192 < (2 : ℕ) ^ 192 := by decide
      have h18 : 2048 < (2 : ℕ) ^ 18 := by decide
      unfold hndlKeygenHop1FsPrologue hndlHop1FsPrologue RamGadgets.scanSmGuardCode
        RamGadgets.corrHandlerCode revDhHandlerCode shiftPrefixCode
      simp only [List.cons_append, List.nil_append, List.dropLast_cons_of_ne_nil,
        List.dropLast_singleton, List.Forall, SmallInstr192, true_and, ne_eq,
        reduceCtorEq, not_false_eq_true]
      repeat (apply And.intro; · omega)
      omega)
  rw [hndlKeygenHop1FsPrologue_length] at hSum; omega

end

end Computational.Proofs.Hndl.WordRAM.CompCli.ClampDhGadget

