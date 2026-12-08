/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipAdv
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful

/-!
# Native Word-RAM Realization of `verifyMacSkipAdv`

Constructs a concrete 16-register native word-RAM program `verifyMacSkipProg` (`w = 128`,
`RAMMacros.none`) realizing `cliGameAdversaryReassoc (verifyMacSkipAdv ℓ)` within the benchmark
budget (`T_A = 2 ^ 64`, `Q = 2064`, `D_A = 2 ^ 32`, `n = 2 ^ 16`, single bank `< 2 ^ 124`),
discharging `BenchmarkAdmissibleAdversary ℓ (verifyMacSkipAdv ℓ)` for every `ℓ ≤ 1024`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier2.VerifyMacSkipRam

open OracleComp OracleSpec
open MainSecurity (AllQueriesFit BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMCond RAMData
  RAMInstr RAMMacros RAMProgram RAMSnapshot RAMStep ShortAnsAt bitsToNat eqOnAnsAt evalOracleRAM
  natFieldBits natToBits packBits ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramLoad
  ramProgramBits ramQueryPreOK ramRunHaltsAt ramRunWithin ramStep ramStepWithin restrictAnsAt
  supportAnsAt unpackWords wordBits wordsFor writeWords)
open MainSecurity.Complexity (AddressBankCap WordRAMGameRealizesBudget)
open CryptoGames (Party)
open SignalPqxdh (KeyIndQuery KeyIndResponse PreKeyBundleInput SessionId)
open CryptoVerification.E2E (BHDRCtlQuery cliGameAdversaryReassoc)
open CryptoVerification.E2E.Abstract (BhKeygenCliGA cliKeygenBitCodecDrSigma
  cliKeygenBitCodecX25519Pt cliKeygenGameAnsBudget cliKeygenInhabitedX25519Pt)
open CryptoVerification.LibsignalCli.Benchmark (BenchmarkAdmissibleAdversary benchmarkAdvice
  benchmarkMaxMsgLen benchmarkN benchmarkQep benchmarkQueries benchmarkSetup benchmarkSteps
  benchmarkW)
open Computational.Proofs.MainSecurity.BitCodecProofs (bitsToNat_lt_two_pow lawfulBitCodec_bitVec
  lawfulBitCodec_list lawfulBitCodec_nat lawfulBitCodec_prod)
open Computational.Proofs.WordRAM.DslWordCodecProofs (flatMap_wordBits_length packBits_length
  packBits_lt packBits_spec wordBits_length)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery lawful_sessionId)
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpec (forgedWhisper forgedWhisper_length
  forgedWhisper_split)
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipAdv (cliGameAdversaryReassoc_verifyMacSkipAdv
  enc_genSPK enc_initPrin0 enc_initPrin1 enc_list_bv8_len enc_nat_five enc_nat_four enc_nat_one
  enc_nat_two enc_nat_zero injectLoopReassoc maxBundleRespBits prin0 prin1 runOneSessionReassoc
  sendIdx0 sendIdx1 sendIdx2 spkIdx0 verifyMacSkipAdv verifyMacSkipAdv_allQueriesFit
  verifyMacSkipAdv_bounds verifyMacSkipAdv_honestCoins verifyMacSkipReassoc)

attribute [local instance] cliKeygenBitCodecX25519Pt cliKeygenInhabitedX25519Pt
  cliKeygenBitCodecDrSigma

/-! ## 1. Bit-Packing, `unpackWords`, and `natFieldBits` Helpers -/

private theorem wordsFor_128_eq (n : ℕ) : wordsFor 128 n = (n + 127) / 128 := by
  unfold wordsFor; rfl

private theorem wordsFor_128_pos {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 128) :
    wordsFor 128 n = 1 := by
  rw [wordsFor_128_eq]; omega

private theorem wordsFor_128_le {n m : ℕ} (h : n ≤ m) :
    wordsFor 128 n ≤ wordsFor 128 m := by
  rw [wordsFor_128_eq, wordsFor_128_eq]; exact Nat.div_le_div_right (by omega)

private theorem natToBits_length_le : ∀ (k n : ℕ), n < 2 ^ k → (natToBits n).length ≤ k
  | 0, n, hn => by
      have : n = 0 := by omega
      subst this; simp [natToBits]
  | k + 1, 0, _ => by simp [natToBits]
  | k + 1, m + 1, hn => by
      have hdiv : (m + 1) / 2 < 2 ^ k := by rw [Nat.pow_succ] at hn; omega
      have ih := natToBits_length_le k ((m + 1) / 2) hdiv
      unfold natToBits
      simp only [List.length_cons]
      omega

private theorem natFieldBits_le_of_lt_pow {k n : ℕ} (hn : n < 2 ^ k) :
    natFieldBits n ≤ 2 * k + 2 := by
  unfold natFieldBits
  have := natToBits_length_le k n hn
  omega

private theorem list_flatMap_getElem_wordBits (w : ℕ) (hw : 0 < w) (ws : List ℕ) (pos : ℕ)
    (hpos : pos < ws.length * w) :
    (ws.flatMap (wordBits w))[pos]'(by rw [flatMap_wordBits_length]; exact hpos) =
      (ws[pos / w]'(Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))).testBit (pos % w) := by
  induction ws generalizing pos with
  | nil => simp at hpos
  | cons x xs ih =>
      simp only [List.flatMap_cons]
      by_cases hlt : pos < w
      · rw [List.getElem_append_left (by rw [wordBits_length]; exact hlt)]
        have hd : pos / w = 0 := Nat.div_eq_of_lt hlt
        have hm : pos % w = pos := Nat.mod_eq_of_lt hlt
        simp [wordBits, hd, hm]
      · have hge : w ≤ pos := Nat.le_of_not_lt hlt
        rw [List.getElem_append_right (by rw [wordBits_length]; exact hge)]
        have hpos' : pos - w < xs.length * w := by
          simp only [List.length_cons, Nat.succ_mul] at hpos; omega
        have hlen : (wordBits w x).length = w := wordBits_length w x
        have hrec := ih (pos - w) hpos'
        have hd : pos / w = (pos - w) / w + 1 := by
          have := Nat.div_eq_sub_div hw hge; omega
        have hm : pos % w = (pos - w) % w := Nat.mod_eq_sub_mod hge
        simp only [hlen, hrec, hd, hm, List.getElem_cons_succ]

private theorem unpackWords_length (w : ℕ) (hw : 0 < w) (mem : ℕ → ℕ) (a n : ℕ) :
    (unpackWords w mem a n).length = n := by
  unfold unpackWords
  have hl : ((List.range (wordsFor w n)).flatMap fun i => wordBits w (mem (a + i))).length =
      wordsFor w n * w := by
    have hmap : ((List.range (wordsFor w n)).flatMap fun i => wordBits w (mem (a + i))) =
        ((List.range (wordsFor w n)).map fun i => mem (a + i)).flatMap (wordBits w) := by
      rw [List.flatMap_map]
    rw [hmap, flatMap_wordBits_length, List.length_map, List.length_range]
  have hge : n ≤ wordsFor w n * w := by
    unfold wordsFor
    rw [ite_eq_right (by omega)]
    have hmod := Nat.div_add_mod (n + w - 1) w
    have hlt := Nat.mod_lt (n + w - 1) hw
    rw [Nat.mul_comm] at hmod
    omega
  rw [List.length_take, hl, Nat.min_eq_left hge]

private theorem unpackWords_getElem (w : ℕ) (hw : 0 < w) (mem : ℕ → ℕ) (a n pos : ℕ)
    (hpos : pos < n) :
    (unpackWords w mem a n)[pos]'(by rw [unpackWords_length w hw]; exact hpos) =
      (mem (a + pos / w)).testBit (pos % w) := by
  unfold unpackWords
  rw [List.getElem_take]
  have hmap : ((List.range (wordsFor w n)).flatMap fun i => wordBits w (mem (a + i))) =
      ((List.range (wordsFor w n)).map fun i => mem (a + i)).flatMap (wordBits w) := by
    rw [List.flatMap_map]
  have hge : n ≤ wordsFor w n * w := by
    unfold wordsFor
    rw [ite_eq_right (by omega)]
    have hmod := Nat.div_add_mod (n + w - 1) w
    have hlt := Nat.mod_lt (n + w - 1) hw
    rw [Nat.mul_comm] at hmod
    omega
  have hmul : pos < ((List.range (wordsFor w n)).map fun i => mem (a + i)).length * w := by
    simp only [List.length_map, List.length_range]; omega
  have hget := list_flatMap_getElem_wordBits w hw
    ((List.range (wordsFor w n)).map fun i => mem (a + i)) pos hmul
  have hdivLt : pos / w < wordsFor w n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hEq : (((List.range (wordsFor w n)).flatMap fun i => wordBits w (mem (a + i)))[pos]'(by
      rw [hmap, flatMap_wordBits_length, List.length_map, List.length_range]; omega)) =
      (((List.range (wordsFor w n)).map fun i => mem (a + i)).flatMap (wordBits w))[pos]'(by
      rw [flatMap_wordBits_length]; exact hmul) := by congr 1
  rw [hEq, hget]
  simp

private theorem testBit_packBits (w : ℕ) (hw : 0 < w) (bs : List Bool) (pos : ℕ)
    (hpos : pos < bs.length) :
    ((packBits w bs).getD (pos / w) 0).testBit (pos % w) = bs[pos] := by
  obtain ⟨k, _, hspec⟩ := packBits_spec hw bs
  have hlen : (packBits w bs).length = wordsFor w bs.length := packBits_length hw bs
  have hge : bs.length ≤ wordsFor w bs.length * w := by
    have := congrArg List.length hspec
    rw [flatMap_wordBits_length, hlen, List.length_append, List.length_replicate] at this
    omega
  have hmul : pos < (packBits w bs).length * w := by rw [hlen]; omega
  have hdivLt : pos / w < (packBits w bs).length :=
    Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hget := list_flatMap_getElem_wordBits w hw (packBits w bs) pos hmul
  have hgetD : (packBits w bs).getD (pos / w) 0 = (packBits w bs)[pos / w]'hdivLt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdivLt]
  rw [hgetD, ← hget]
  have hidx : ((packBits w bs).flatMap (wordBits w))[pos]'(by
      rw [flatMap_wordBits_length]; exact hmul) =
      (bs ++ List.replicate k false)[pos]'(by rw [List.length_append]; omega) := by congr 1
  rw [hidx, List.getElem_append_left hpos]

private theorem testBit_bitsToNat_of_lt (bs : List Bool) (pos : ℕ) (hpos : pos < bs.length) :
    (bitsToNat bs).testBit pos = bs[pos] := by
  induction bs generalizing pos with
  | nil => simp at hpos
  | cons b tl ih =>
      cases pos with
      | zero =>
          rw [Nat.testBit_zero]
          cases b <;> simp [bitsToNat]
      | succ k =>
          rw [Nat.testBit_succ]
          have hdiv : bitsToNat (b :: tl) / 2 = bitsToNat tl := by
            cases b <;> (simp [bitsToNat]; try omega)
          rw [hdiv]
          exact ih k (by simp at hpos; omega)

private theorem testBit_eq_false_of_lt {x k : ℕ} (h : x < 2 ^ k) : x.testBit k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl

private theorem testBit_bitsToNat_ge (bs : List Bool) (pos : ℕ) (hpos : bs.length ≤ pos) :
    (bitsToNat bs).testBit pos = false :=
  testBit_eq_false_of_lt
    (lt_of_lt_of_le (bitsToNat_lt_two_pow bs) (Nat.pow_le_pow_right (by decide) hpos))

private theorem unpackWords_single_word (mem : ℕ → ℕ) (a : ℕ) (bs : List Bool)
    (hlen : bs.length ≤ 128) (hmem : mem a = bitsToNat bs) :
    unpackWords 128 mem a bs.length = bs := by
  apply List.ext_getElem (unpackWords_length 128 (by decide) mem a bs.length)
  intro pos _ h2
  rw [unpackWords_getElem 128 (by decide) mem a bs.length pos h2]
  have hdiv : pos / 128 = 0 := Nat.div_eq_of_lt (by omega)
  have hmod : pos % 128 = pos := Nat.mod_eq_of_lt (by omega)
  rw [hdiv, hmod, Nat.add_zero, hmem, testBit_bitsToNat_of_lt bs pos h2]

private theorem testBit_shiftLeft_right_clear (x k i : ℕ) :
    ((x >>> k) <<< k).testBit i = (decide (k ≤ i) && x.testBit i) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : k ≤ i
  · simp [h, Nat.testBit_shiftRight, Nat.add_sub_cancel' h]
  · simp [h]

private theorem testBit_and_two_pow_sub_one (x k i : ℕ) :
    (x &&& (2 ^ k - 1)).testBit i = (decide (i < k) && x.testBit i) := by
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  exact Bool.and_comm _ _

private theorem shift_combine_lt (w0 w1 delta : ℕ) (hd1 : 1 ≤ delta) (hd2 : delta < 128)
    (hw0 : w0 < 2 ^ 128) :
    (w0 >>> delta) ||| ((w1 &&& (2 ^ delta - 1)) <<< (128 - delta)) < 2 ^ 128 := by
  have h1 : w0 >>> delta < 2 ^ 128 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) hw0
  have h2 : (w1 &&& (2 ^ delta - 1)) <<< (128 - delta) < 2 ^ 128 := by
    have ha : w1 &&& (2 ^ delta - 1) < 2 ^ delta := by
      have hle : w1 &&& (2 ^ delta - 1) ≤ 2 ^ delta - 1 := Nat.and_le_right
      have hp : 1 ≤ 2 ^ delta := Nat.one_le_two_pow
      omega
    rw [Nat.shiftLeft_eq]
    have hmul : (w1 &&& (2 ^ delta - 1)) * 2 ^ (128 - delta) < 2 ^ delta * 2 ^ (128 - delta) :=
      Nat.mul_lt_mul_of_pos_right ha (by positivity)
    rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)] at hmul
    exact hmul
  exact Nat.or_lt_two_pow h1 h2

private theorem clear_or_hdr_lt (w0 hdrLen hdrVal : ℕ) (hw0 : w0 < 2 ^ 128)
    (hLen : hdrLen ≤ 128) (hHdr : hdrVal < 2 ^ hdrLen) :
    ((w0 >>> hdrLen) <<< hdrLen) ||| hdrVal < 2 ^ 128 := by
  have h1 : (w0 >>> hdrLen) <<< hdrLen < 2 ^ 128 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have hle : (w0 / 2 ^ hdrLen) * 2 ^ hdrLen ≤ w0 := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le w0 (2 ^ hdrLen)
    omega
  exact Nat.or_lt_two_pow h1 (lt_of_lt_of_le hHdr (Nat.pow_le_pow_right (by decide) hLen))

private theorem fits_of_lt_65537 {x : ℕ} (hx : x < 65537) : Fits 128 x :=
  lt_trans hx (by decide)

/-! ## 2. Joint Step-Inductive Word-RAM Engine (`JointOK`) -/

/-- Default output decoding used by `evalOracleRAM` when `Out = Bool`. -/
@[expose] def decodeRamBool (dOut : Bool) : Option (List Bool × RAMCfg 16) → Bool
  | some (out, _) =>
      match BitCodec.decode (α := Bool) out with
      | some (y, _) => y
      | none => dOut
  | none => dOut

/-- All touched addresses fit below `65537` (which implies both `card ≤ 65537` and `< 2 ^ 124`). -/
@[expose] def MemSmall (touched : Finset ℕ) : Prop :=
  ∀ a ∈ touched, a < 65537

private theorem memSmall_card {touched : Finset ℕ} (h : MemSmall touched) :
    touched.card ≤ 65537 := by
  have hsub : touched ⊆ Finset.range 65537 := fun a ha => Finset.mem_range.mpr (h a ha)
  exact (Finset.card_le_card hsub).trans (by simp)

private theorem memSmall_bank {touched : Finset ℕ} (h : MemSmall touched) :
    ∀ a ∈ touched, a < AddressBankCap.single.toNat benchmarkW := fun a ha =>
  lt_trans (h a ha) (by show 65537 < 2 ^ (128 - 4); decide)

private theorem memSmall_insert {touched : Finset ℕ} {a : ℕ}
    (h : MemSmall touched) (ha : a < 65537) : MemSmall (insert a touched) := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact ha
  · exact h x hx'

private theorem memSmall_union_ico {touched : Finset ℕ} {a b : ℕ}
    (h : MemSmall touched) (hb : b ≤ 65537) : MemSmall (touched ∪ Finset.Ico a b) := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx' | hx'
  · exact h x hx'
  · exact lt_of_lt_of_le (Finset.mem_Ico.mp hx').2 hb

/-- Joint certificate from `(fuel, c)` discharging `ramRunHaltsAt`, `ramCanonQueriesWhere`, and
`eqOnAnsAt` in a single pass over `ramStepWithin`. -/
@[expose] def JointOK {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (p : RAMProgram 16) (ansBudget : spec.Domain → ℕ)
    (fuel : ℕ) (c : RAMCfg 16) (m : OracleComp (unifSpec + spec) Bool) : Prop :=
  ramRunHaltsAt spec 128 p benchmarkSteps benchmarkQueries.qTot 65537 ansBudget MemSmall
    (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c ∧
  ramCanonQueriesWhere spec 128
    (fun rawLen bs => rawLen ≤ benchmarkN ∧ ∃ q : spec.Domain, bs = BitCodec.encode q)
    p benchmarkSteps ansBudget fuel c ∧
  eqOnAnsAt (spec := spec) ansBudget
    (decodeRamBool false <$> ramRunWithin (spec := spec) 128 RAMMacros.none p benchmarkSteps fuel c)
    m

private theorem jointOK_det {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {p : RAMProgram 16} {ansBudget : spec.Domain → ℕ}
    {fuel : ℕ} {c c' : RAMCfg 16} {m : OracleComp (unifSpec + spec) Bool}
    (hstep : ramStepWithin (spec := spec) 128 RAMMacros.none benchmarkSteps p c = pure (.next c'))
    (hnoq : ∀ ptr len out outLen, p[c.pc]? ≠ some (.query ptr len out outLen))
    (ht : c.time ≤ benchmarkSteps) (hq : c.queries ≤ benchmarkQueries.qTot)
    (hm : MemSmall c.touched)
    (hnext : JointOK spec p ansBudget fuel c' m) :
    JointOK spec p ansBudget (fuel + 1) c m := by
  have hpre : ramQueryPreOK 128 p benchmarkQueries.qTot 65537 MemSmall c := by
    unfold ramQueryPreOK
    cases hp : p[c.pc]? with
    | none => trivial
    | some ins =>
        cases ins with
        | query ptr len out outLen => exact False.elim (hnoq ptr len out outLen hp)
        | _ => trivial
  refine ⟨⟨ht, hq, memSmall_card hm, hm, hpre, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro st hst
    rw [hstep] at hst
    simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
    subst hst; exact hnext.1
  · cases hp : p[c.pc]? with
    | none => trivial
    | some ins =>
        cases ins with
        | query ptr len out outLen => exact False.elim (hnoq ptr len out outLen hp)
        | _ => trivial
  · intro st hst
    rw [hstep] at hst
    simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
    subst hst; exact hnext.2.1
  · unfold eqOnAnsAt
    rw [ramRunWithin, hstep, pure_bind]
    exact hnext.2.2

private theorem jointOK_const {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {p : RAMProgram 16} {ansBudget : spec.Domain → ℕ}
    {fuel pc tm qs : ℕ} {regs : Fin 16 → ℕ} {mem : ℕ → ℕ} {tc : Finset ℕ}
    {d : Fin 16} {v : ℕ} {m : OracleComp (unifSpec + spec) Bool}
    (hp : p[pc]? = some (.const d v)) (hv : Fits 128 v)
    (ht : tm + 1 ≤ benchmarkSteps) (hq : qs ≤ benchmarkQueries.qTot)
    (hm : MemSmall tc)
    (hnext : JointOK spec p ansBudget fuel
      ⟨pc + 1, ⟨Function.update regs d v, mem⟩, tm + 1, qs, tc⟩ m) :
    JointOK spec p ansBudget (fuel + 1) ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ m :=
  jointOK_det
    (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, ht, hv, RAMData.set])
    (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (by dsimp; omega) hq hm hnext

private theorem jointOK_copy {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {p : RAMProgram 16} {ansBudget : spec.Domain → ℕ}
    {fuel : ℕ} {c : RAMCfg 16} {d s : Fin 16} {m : OracleComp (unifSpec + spec) Bool}
    (hp : p[c.pc]? = some (.copy d s))
    (ht : c.time + 1 ≤ benchmarkSteps) (hq : c.queries ≤ benchmarkQueries.qTot)
    (hm : MemSmall c.touched)
    (hnext : JointOK spec p ansBudget fuel
      { c with pc := c.pc + 1, data := c.data.set d (c.data.regs s), time := c.time + 1 } m) :
    JointOK spec p ansBudget (fuel + 1) c m :=
  jointOK_det
    (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, ht])
    (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (by omega) hq hm hnext

private theorem jointOK_bin {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {p : RAMProgram 16} {ansBudget : spec.Domain → ℕ}
    {fuel : ℕ} {c : RAMCfg 16} {op : RAMBinOp} {d i j : Fin 16}
    {m : OracleComp (unifSpec + spec) Bool}
    (hp : p[c.pc]? = some (.bin op d i j))
    (hv : Fits 128 (op.eval (c.data.regs i) (c.data.regs j)))
    (ht : c.time + 1 ≤ benchmarkSteps) (hq : c.queries ≤ benchmarkQueries.qTot)
    (hm : MemSmall c.touched)
    (hnext : JointOK spec p ansBudget fuel
      ({ c with
        pc := c.pc + 1
        data := c.data.set d (op.eval (c.data.regs i) (c.data.regs j))
        time := c.time + 1 }) m) :
    JointOK spec p ansBudget (fuel + 1) c m :=
  jointOK_det
    (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, ht, hv])
    (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (by omega) hq hm hnext

private theorem jointOK_load {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {p : RAMProgram 16} {ansBudget : spec.Domain → ℕ}
    {fuel : ℕ} {c : RAMCfg 16} {d a : Fin 16} {m : OracleComp (unifSpec + spec) Bool}
    (hp : p[c.pc]? = some (.load d a))
    (ht : c.time + 1 ≤ benchmarkSteps) (hq : c.queries ≤ benchmarkQueries.qTot)
    (hm : MemSmall c.touched)
    (hnext : JointOK spec p ansBudget fuel
      ({ c with
        pc := c.pc + 1
        data := c.data.set d (c.data.mem (c.data.regs a))
        time := c.time + 1
        touched := insert (c.data.regs a) c.touched }) m) :
    JointOK spec p ansBudget (fuel + 1) c m :=
  jointOK_det
    (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, ht])
    (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (by omega) hq hm hnext

private theorem jointOK_store {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {p : RAMProgram 16} {ansBudget : spec.Domain → ℕ}
    {fuel : ℕ} {c : RAMCfg 16} {a s : Fin 16} {m : OracleComp (unifSpec + spec) Bool}
    (hp : p[c.pc]? = some (.store a s))
    (ht : c.time + 1 ≤ benchmarkSteps) (hq : c.queries ≤ benchmarkQueries.qTot)
    (hm : MemSmall c.touched)
    (hnext : JointOK spec p ansBudget fuel
      ({ c with
        pc := c.pc + 1
        data := ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩
        time := c.time + 1
        touched := insert (c.data.regs a) c.touched }) m) :
    JointOK spec p ansBudget (fuel + 1) c m :=
  jointOK_det
    (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, ht])
    (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (by omega) hq hm hnext

private theorem jointOK_copy_eq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {p : RAMProgram 16} {ansBudget : spec.Domain → ℕ}
    {fuel pc tm qs : ℕ} {regs : Fin 16 → ℕ} {mem : ℕ → ℕ} {tc : Finset ℕ}
    {d s : Fin 16} {v : ℕ} {m : OracleComp (unifSpec + spec) Bool}
    (hp : p[pc]? = some (.copy d s)) (hval : regs s = v)
    (ht : tm + 1 ≤ benchmarkSteps) (hq : qs ≤ benchmarkQueries.qTot)
    (hm : MemSmall tc)
    (hnext : JointOK spec p ansBudget fuel
      ⟨pc + 1, ⟨Function.update regs d v, mem⟩, tm + 1, qs, tc⟩ m) :
    JointOK spec p ansBudget (fuel + 1) ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ m :=
  jointOK_copy hp ht hq hm (by dsimp only [RAMData.set]; rw [hval]; exact hnext)

private theorem jointOK_bin_eq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {p : RAMProgram 16} {ansBudget : spec.Domain → ℕ}
    {fuel pc tm qs : ℕ} {regs : Fin 16 → ℕ} {mem : ℕ → ℕ} {tc : Finset ℕ}
    {op : RAMBinOp} {d i j : Fin 16} {v : ℕ} {m : OracleComp (unifSpec + spec) Bool}
    (hp : p[pc]? = some (.bin op d i j))
    (hval : op.eval (regs i) (regs j) = v)
    (hv : Fits 128 v)
    (ht : tm + 1 ≤ benchmarkSteps) (hq : qs ≤ benchmarkQueries.qTot)
    (hm : MemSmall tc)
    (hnext : JointOK spec p ansBudget fuel
      ⟨pc + 1, ⟨Function.update regs d v, mem⟩, tm + 1, qs, tc⟩ m) :
    JointOK spec p ansBudget (fuel + 1) ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ m :=
  jointOK_bin hp (hval ▸ hv) ht hq hm (by dsimp only [RAMData.set]; rw [hval]; exact hnext)

private theorem jointOK_load_eq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {p : RAMProgram 16} {ansBudget : spec.Domain → ℕ}
    {fuel pc tm qs : ℕ} {regs : Fin 16 → ℕ} {mem : ℕ → ℕ} {tc : Finset ℕ}
    {d a : Fin 16} {addr v : ℕ} {m : OracleComp (unifSpec + spec) Bool}
    (hp : p[pc]? = some (.load d a))
    (haddr : regs a = addr) (hval : mem addr = v)
    (ht : tm + 1 ≤ benchmarkSteps) (hq : qs ≤ benchmarkQueries.qTot)
    (hm : MemSmall tc)
    (hnext : JointOK spec p ansBudget fuel
      ⟨pc + 1, ⟨Function.update regs d v, mem⟩, tm + 1, qs, insert addr tc⟩ m) :
    JointOK spec p ansBudget (fuel + 1) ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ m :=
  jointOK_load hp ht hq hm (by dsimp only [RAMData.set]; rw [haddr, hval]; exact hnext)

private theorem jointOK_store_eq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {p : RAMProgram 16} {ansBudget : spec.Domain → ℕ}
    {fuel pc tm qs : ℕ} {regs : Fin 16 → ℕ} {mem : ℕ → ℕ} {tc : Finset ℕ}
    {a s : Fin 16} {addr v : ℕ} {m : OracleComp (unifSpec + spec) Bool}
    (hp : p[pc]? = some (.store a s))
    (haddr : regs a = addr) (hval : regs s = v)
    (ht : tm + 1 ≤ benchmarkSteps) (hq : qs ≤ benchmarkQueries.qTot)
    (hm : MemSmall tc)
    (hnext : JointOK spec p ansBudget fuel
      ⟨pc + 1, ⟨regs, Function.update mem addr v⟩, tm + 1, qs, insert addr tc⟩ m) :
    JointOK spec p ansBudget (fuel + 1) ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ m :=
  jointOK_store hp ht hq hm (by dsimp only; rw [haddr, hval]; exact hnext)

private theorem jointOK_jump {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {p : RAMProgram 16} {ansBudget : spec.Domain → ℕ}
    {fuel pc tm qs : ℕ} {regs : Fin 16 → ℕ} {mem : ℕ → ℕ} {tc : Finset ℕ}
    {t : ℕ} {m : OracleComp (unifSpec + spec) Bool}
    (hp : p[pc]? = some (.jump t))
    (ht : tm + 1 ≤ benchmarkSteps) (hq : qs ≤ benchmarkQueries.qTot)
    (hm : MemSmall tc)
    (hnext : JointOK spec p ansBudget fuel ⟨t, ⟨regs, mem⟩, tm + 1, qs, tc⟩ m) :
    JointOK spec p ansBudget (fuel + 1) ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ m :=
  jointOK_det
    (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, ht])
    (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (by dsimp; omega) hq hm hnext

private theorem jointOK_branch_lt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {p : RAMProgram 16} {ansBudget : spec.Domain → ℕ}
    {fuel pc tm qs : ℕ} {regs : Fin 16 → ℕ} {mem : ℕ → ℕ} {tc : Finset ℕ}
    {i j : Fin 16} {t : ℕ} {m : OracleComp (unifSpec + spec) Bool}
    (hp : p[pc]? = some (.branch (.lt i j) t))
    (ht : tm + 1 ≤ benchmarkSteps) (hq : qs ≤ benchmarkQueries.qTot)
    (hm : MemSmall tc)
    (hnext : JointOK spec p ansBudget fuel
      ⟨if regs i < regs j then t else pc + 1, ⟨regs, mem⟩, tm + 1, qs, tc⟩ m) :
    JointOK spec p ansBudget (fuel + 1) ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ m :=
  jointOK_det
    (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, ht])
    (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (by dsimp; omega) hq hm hnext

private theorem jointOK_branch_eq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {p : RAMProgram 16} {ansBudget : spec.Domain → ℕ}
    {fuel pc tm qs : ℕ} {regs : Fin 16 → ℕ} {mem : ℕ → ℕ} {tc : Finset ℕ}
    {i j : Fin 16} {t : ℕ} {m : OracleComp (unifSpec + spec) Bool}
    (hp : p[pc]? = some (.branch (.eq i j) t))
    (ht : tm + 1 ≤ benchmarkSteps) (hq : qs ≤ benchmarkQueries.qTot)
    (hm : MemSmall tc)
    (hnext : JointOK spec p ansBudget fuel
      ⟨if regs i = regs j then t else pc + 1, ⟨regs, mem⟩, tm + 1, qs, tc⟩ m) :
    JointOK spec p ansBudget (fuel + 1) ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ m :=
  jointOK_det
    (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, ht])
    (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (by dsimp; omega) hq hm hnext

private theorem jointOK_halt_false {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {p : RAMProgram 16} {ansBudget : spec.Domain → ℕ}
    {fuel : ℕ} {c : RAMCfg 16} {ptr len : Fin 16}
    (hp : p[c.pc]? = some (.halt ptr len))
    (hptr : c.data.regs ptr ≤ 65536)
    (hlen : c.data.regs len = 1)
    (hzero : c.data.mem (c.data.regs ptr) = 0)
    (ht : c.time + 2 ≤ benchmarkSteps) (hq : c.queries ≤ benchmarkQueries.qTot)
    (hm : MemSmall c.touched) :
    JointOK spec p ansBudget (fuel + 1) c (pure false) := by
  have hwf1 : wordsFor 128 1 = 1 := wordsFor_128_pos le_rfl (by decide)
  have hfit : Fits 128 (c.data.regs ptr + 1) :=
    lt_of_le_of_lt (by omega : c.data.regs ptr + 1 ≤ 65537) (by decide)
  have hunp : unpackWords 128 c.data.mem (c.data.regs ptr) 1 = [false] :=
    unpackWords_single_word c.data.mem (c.data.regs ptr) [false] (by decide) hzero
  let c' : RAMCfg 16 :=
    { c with
      time := c.time + 2
      touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + 1) }
  have hstep : ramStepWithin (spec := spec) 128 RAMMacros.none benchmarkSteps p c =
      pure (.halt [false] c') := by
    unfold ramStepWithin ramStep
    simp only [hp, ramInstrPreCost, hlen, hwf1, show c.time + (1 + 1) ≤ benchmarkSteps by omega,
      ↓reduceIte, hfit, hunp, pure_bind, c', show c.time + 1 + 1 = c.time + 2 by omega]
  have hpre : ramQueryPreOK 128 p benchmarkQueries.qTot 65537 MemSmall c := by
    simp [ramQueryPreOK, hp]
  have hm' : MemSmall c'.touched := memSmall_union_ico hm (by omega)
  refine ⟨⟨by omega, hq, memSmall_card hm, hm, hpre, ?_⟩, ⟨by simp [hp], ?_⟩, ?_⟩
  · intro st hst
    rw [hstep] at hst
    simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
    subst hst
    exact ⟨ht, hq, memSmall_card hm', hm', ⟨false, [], rfl⟩⟩
  · intro st hst
    rw [hstep] at hst
    simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
    subst hst; trivial
  · unfold eqOnAnsAt
    rw [ramRunWithin, hstep, pure_bind]
    simp [decodeRamBool, BitCodec.decode]

private theorem jointOK_rand255 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {p : RAMProgram 16} {ansBudget : spec.Domain → ℕ}
    {fuel pc tm qs : ℕ} {regs : Fin 16 → ℕ} {mem : ℕ → ℕ} {tc : Finset ℕ}
    {d s : Fin 16}
    {k : Fin 256 → OracleComp (unifSpec + spec) Bool}
    (hp : p[pc]? = some (.rand d s))
    (hsReg : regs s = 255)
    (ht : tm + 1 ≤ benchmarkSteps) (hq : qs ≤ benchmarkQueries.qTot)
    (hm : MemSmall tc)
    (hnext : ∀ v : Fin 256,
      JointOK spec p ansBudget fuel
        ⟨pc + 1, ⟨Function.update regs d v.val, mem⟩, tm + 1, qs, tc⟩ (k v)) :
    JointOK spec p ansBudget (fuel + 1) ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩
      (query (spec := unifSpec + spec) (.inl 255) >>= k) := by
  have hstep : ramStepWithin (spec := spec) 128 RAMMacros.none benchmarkSteps p
        ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ =
      (query (spec := unifSpec + spec) (.inl 255) : OracleComp (unifSpec + spec) (Fin 256)) >>=
        fun v => pure (.next
          ⟨pc + 1, ⟨Function.update regs d v.val, mem⟩, tm + 1, qs, tc⟩) := by
    unfold ramStepWithin ramStep
    simp only [hp, ramInstrPreCost, ht, ↓reduceIte, bind_assoc]
    rw [hsReg]
    refine bind_congr fun v => ?_
    have hfit : Fits 128 v.val := lt_trans v.isLt (by decide)
    simp only [hfit, ↓reduceIte, pure_bind, ht, RAMData.set]
  have hpre : ramQueryPreOK 128 p benchmarkQueries.qTot 65537 MemSmall
      ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ := by
    simp [ramQueryPreOK, hp]
  refine ⟨⟨by dsimp; omega, hq, memSmall_card hm, hm, hpre, ?_⟩, ⟨by simp [hp], ?_⟩, ?_⟩
  · intro st hst
    rw [hstep] at hst
    unfold supportAnsAt at hst
    rw [simulateQ_bind] at hst
    rcases (mem_support_bind_iff _ _ _).mp hst with ⟨v, _, hv⟩
    rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv
    subst hv; exact (hnext v).1
  · intro st hst
    rw [hstep] at hst
    unfold supportAnsAt at hst
    rw [simulateQ_bind] at hst
    rcases (mem_support_bind_iff _ _ _).mp hst with ⟨v, _, hv⟩
    rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv
    subst hv; exact (hnext v).2.1
  · unfold eqOnAnsAt
    rw [ramRunWithin, hstep, bind_assoc]
    simp only [pure_bind]
    rw [map_eq_pure_bind, bind_assoc, simulateQ_bind, simulateQ_bind]
    refine bind_congr fun v => ?_
    rw [← map_eq_pure_bind]
    exact (hnext v).2.2

private theorem jointOK_query {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {p : RAMProgram 16} {ansBudget : spec.Domain → ℕ}
    {fuel : ℕ} {c : RAMCfg 16} {ptr len out outLen : Fin 16}
    {q : spec.Domain} {k : spec.Range q → OracleComp (unifSpec + spec) Bool}
    (hp : p[c.pc]? = some (.query ptr len out outLen))
    (hptrEnd : c.data.regs ptr + wordsFor 128 (c.data.regs len) ≤ 65537)
    (hlenLe : c.data.regs len ≤ benchmarkN)
    (hunpack : unpackWords 128 c.data.mem (c.data.regs ptr) (c.data.regs len) = BitCodec.encode q)
    (hdec : BitCodec.decode (α := spec.Domain) (BitCodec.encode q) = some (q, []))
    (htPre : c.time + 1 + wordsFor 128 (c.data.regs len) ≤ benchmarkSteps)
    (hqPre : c.queries + 1 ≤ benchmarkQueries.qTot)
    (hm : MemSmall c.touched)
    (hAnsOk : ∀ (ans : spec.Range q), ShortAnsAt spec ansBudget q ans →
      let bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q')
      let ws := packBits 128 bits
      Fits 128 bits.length ∧ Fits 128 (c.data.regs out + ws.length) ∧
      c.time + 1 + wordsFor 128 (c.data.regs len) + ws.length ≤ benchmarkSteps ∧
      JointOK spec p ansBudget fuel
        { pc := c.pc + 1
          data := ⟨Function.update c.data.regs outLen bits.length,
            writeWords c.data.mem (c.data.regs out) ws⟩
          time := c.time + 1 + wordsFor 128 (c.data.regs len) + ws.length
          queries := c.queries + 1
          touched := c.touched ∪
            Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor 128 (c.data.regs len)) ∪
            Finset.Ico (c.data.regs out) (c.data.regs out + ws.length) }
        (k ans)) :
    JointOK spec p ansBudget (fuel + 1) c
      (query (spec := unifSpec + spec) (.inr q) >>= k) := by
  have hqFit : Fits 128 (c.data.regs ptr + wordsFor 128 (c.data.regs len)) :=
    lt_of_le_of_lt hptrEnd (by decide)
  have hmPre : MemSmall (c.touched ∪
      Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor 128 (c.data.regs len))) :=
    memSmall_union_ico hm hptrEnd
  have hstep : ramStepWithin (spec := spec) 128 RAMMacros.none benchmarkSteps p c =
      (query (spec := unifSpec + spec) (.inr q) : OracleComp (unifSpec + spec) (spec.Range q)) >>=
        fun ans =>
          let bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q')
          let ws := packBits 128 bits
          if Fits 128 bits.length ∧ Fits 128 (c.data.regs out + ws.length) then
            let c' : RAMCfg 16 :=
              { pc := c.pc + 1
                data := ⟨Function.update c.data.regs outLen bits.length,
                  writeWords c.data.mem (c.data.regs out) ws⟩
                time := c.time + 1 + wordsFor 128 (c.data.regs len) + ws.length
                queries := c.queries + 1
                touched := c.touched ∪
                  Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor 128 (c.data.regs len)) ∪
                  Finset.Ico (c.data.regs out) (c.data.regs out + ws.length) }
            if c'.time ≤ benchmarkSteps then pure (.next c') else pure .fault
          else pure .fault := by
    unfold ramStepWithin ramStep
    simp only [hp, ramInstrPreCost,
      show c.time + (1 + wordsFor 128 (c.data.regs len)) ≤ benchmarkSteps by omega,
      ↓reduceIte, hqFit, hunpack, hdec, bind_assoc]
    refine bind_congr fun ans => ?_
    split_ifs <;> simp only [pure_bind, ↓reduceIte, *]
  have hpre : ramQueryPreOK 128 p benchmarkQueries.qTot 65537 MemSmall c := by
    simp only [ramQueryPreOK, hp]
    exact ⟨hqPre, memSmall_card hmPre, hmPre⟩
  have hSimQ : simulateQ (restrictAnsAt (spec := spec) ansBudget)
      (query (spec := unifSpec + spec) (.inr q) : OracleComp (unifSpec + spec) (spec.Range q)) =
      Subtype.val <$> (query (spec := unifSpec + MainSecurity.specAnsAt spec ansBudget) (.inr q) :
        OracleComp (unifSpec + MainSecurity.specAnsAt spec ansBudget)
          { a : spec.Range q // ShortAnsAt spec ansBudget q a }) := by
    simp [restrictAnsAt]
  refine ⟨⟨by omega, by omega, memSmall_card hm, hm, hpre, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro st hst
    rw [hstep] at hst
    unfold supportAnsAt at hst
    rw [simulateQ_bind, hSimQ] at hst
    rcases (mem_support_bind_iff _ _ _).mp hst with ⟨ans, hans, hst'⟩
    rw [support_map] at hans
    rcases hans with ⟨⟨a, ha⟩, -, rfl⟩
    obtain ⟨hf1, hf2, ht', hJ⟩ := hAnsOk a ha
    dsimp only at hst'
    simp only [hf1, hf2, and_self, ↓reduceIte, ht', simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hst'
    subst hst'; exact hJ.1
  · simp only [hp, hunpack]
    intro _; exact ⟨hlenLe, q, rfl⟩
  · intro st hst
    rw [hstep] at hst
    unfold supportAnsAt at hst
    rw [simulateQ_bind, hSimQ] at hst
    rcases (mem_support_bind_iff _ _ _).mp hst with ⟨ans, hans, hst'⟩
    rw [support_map] at hans
    rcases hans with ⟨⟨a, ha⟩, -, rfl⟩
    obtain ⟨hf1, hf2, ht', hJ⟩ := hAnsOk a ha
    dsimp only at hst'
    simp only [hf1, hf2, and_self, ↓reduceIte, ht', simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hst'
    subst hst'; exact hJ.2.1
  · unfold eqOnAnsAt
    simp only [ramRunWithin, hstep, map_eq_pure_bind, bind_assoc, simulateQ_bind, hSimQ]
    refine bind_congr fun a => ?_
    obtain ⟨hf1, hf2, ht', hJ⟩ := hAnsOk a.val a.property
    simp only [hf1, hf2, and_self, ↓reduceIte, ht', simulateQ_pure, pure_bind]
    rw [← map_eq_pure_bind, ← simulateQ_map]
    exact hJ.2.2

/-! ## 3. Codec Decoding and `genSPK` Tag-4 Prefix-Freeness -/

private theorem decode_initPrin0 (ℓ : ℕ) :
    BitCodec.decode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
        (.inl (.inl (.initPrin prin0)))) = some (.inl (.inl (.initPrin prin0)), []) := by
  have h := lawful_keyIndQuery benchmarkSetup (KeyIndQuery.initPrin prin0) []
  rw [List.append_nil] at h
  change Option.map (fun p => (Sum.inl p.1, p.2))
    (Option.map (fun p => (Sum.inl p.1, p.2))
      (BitCodec.decode (α := KeyIndQuery benchmarkSetup)
        (BitCodec.encode (KeyIndQuery.initPrin (S := benchmarkSetup) prin0)))) = _
  rw [h]; rfl

private theorem decode_initPrin1 (ℓ : ℕ) :
    BitCodec.decode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
        (.inl (.inl (.initPrin prin1)))) = some (.inl (.inl (.initPrin prin1)), []) := by
  have h := lawful_keyIndQuery benchmarkSetup (KeyIndQuery.initPrin prin1) []
  rw [List.append_nil] at h
  change Option.map (fun p => (Sum.inl p.1, p.2))
    (Option.map (fun p => (Sum.inl p.1, p.2))
      (BitCodec.decode (α := KeyIndQuery benchmarkSetup)
        (BitCodec.encode (KeyIndQuery.initPrin (S := benchmarkSetup) prin1)))) = _
  rw [h]; rfl

private theorem decode_genSPK (ℓ : ℕ) :
    BitCodec.decode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
        (.inl (.inl (.genSPK prin1 spkIdx0)))) = some (.inl (.inl (.genSPK prin1 spkIdx0)), []) := by
  have h := lawful_keyIndQuery benchmarkSetup (KeyIndQuery.genSPK prin1 spkIdx0) []
  rw [List.append_nil] at h
  change Option.map (fun p => (Sum.inl p.1, p.2))
    (Option.map (fun p => (Sum.inl p.1, p.2))
      (BitCodec.decode (α := KeyIndQuery benchmarkSetup)
        (BitCodec.encode (KeyIndQuery.genSPK (S := benchmarkSetup) prin1 spkIdx0)))) = _
  rw [h]; rfl

private theorem decode_initiateNoOPK (ℓ : ℕ) (s : Fin benchmarkSetup.N_send_no_opk)
    (bnd : PreKeyBundleInput) :
    BitCodec.decode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
        (.inl (.inl (.initiateNoOPK prin0 s bnd)))) =
      some (.inl (.inl (.initiateNoOPK prin0 s bnd)), []) := by
  have h := lawful_keyIndQuery benchmarkSetup (KeyIndQuery.initiateNoOPK prin0 s bnd) []
  rw [List.append_nil] at h
  change Option.map (fun p => (Sum.inl p.1, p.2))
    (Option.map (fun p => (Sum.inl p.1, p.2))
      (BitCodec.decode (α := KeyIndQuery benchmarkSetup)
        (BitCodec.encode (KeyIndQuery.initiateNoOPK (S := benchmarkSetup) prin0 s bnd)))) = _
  rw [h]; rfl

private theorem decode_startDR (ℓ : ℕ) (s : Fin benchmarkSetup.N_send_no_opk) :
    BitCodec.decode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
        (.inl (.inr (.startDR (.sendNoOPK prin0 s))))) =
      some (.inl (.inr (.startDR (.sendNoOPK prin0 s))), []) := by
  have h := lawful_sessionId benchmarkSetup (SessionId.sendNoOPK prin0 s) []
  rw [List.append_nil] at h
  change Option.map (fun p => (Sum.inl p.1, p.2))
    (Option.map (fun p => (Sum.inr p.1, p.2))
      (Option.map (fun p => (BHDRCtlQuery.startDR p.1, p.2))
        (BitCodec.decode (α := SessionId benchmarkSetup)
          (BitCodec.encode (SessionId.sendNoOPK (S := benchmarkSetup) prin0 s))))) = _
  rw [h]; rfl

private theorem decode_injectA (ℓ s : ℕ) (bs : List (BitVec 8)) :
    BitCodec.decode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
        (.inr (s, .inl (.inr (.A, bs))))) =
      some (.inr (s, .inl (.inr (.A, bs))), []) := by
  have hParty : LawfulBitCodec Party := by
    rintro (_ | _) rest <;> simp [BitCodec.encode, BitCodec.decode]
  have hPair :=
    lawfulBitCodec_prod hParty (lawfulBitCodec_list (lawfulBitCodec_bitVec 8)) (.A, bs) []
  rw [List.append_nil] at hPair
  have hInner :
      BitCodec.decode (α := (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain)
        (BitCodec.encode (α := (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain)
          (.inl (.inr (.A, bs)))) =
        some (.inl (.inr (.A, bs)), []) := by
    change Option.map (fun p => (Sum.inl p.1, p.2))
      (Option.map (fun p => (Sum.inr p.1, p.2))
        (BitCodec.decode (α := Party × List (BitVec 8))
          (BitCodec.encode (α := Party × List (BitVec 8)) (.A, bs)))) = _
    rw [hPair]; rfl
  have hNat := lawfulBitCodec_nat s
    (BitCodec.encode (α := (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain)
      (.inl (.inr (.A, bs))))
  have hProd :
      BitCodec.decode (α := ℕ × (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain)
        (BitCodec.encode (α := ℕ × (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain)
          (s, .inl (.inr (.A, bs)))) =
        some ((s, .inl (.inr (.A, bs))), []) := by
    change (do
      let (a, r1) ← BitCodec.decode (α := ℕ) (BitCodec.encode s ++
        BitCodec.encode (α := (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain)
          (.inl (.inr (.A, bs))))
      let (b, r2) ← BitCodec.decode
        (α := (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain) r1
      some ((a, b), r2)) = _
    rw [hNat]; dsimp only [Bind.bind, Option.bind]; rw [hInner]
  change Option.map (fun p => (Sum.inr p.1, p.2))
    (BitCodec.decode (α := ℕ × (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain)
      (BitCodec.encode (α := ℕ × (CryptoVerification.E2E.cliGameSmSpec ℓ (BitVec 512)).Domain)
        (s, .inl (.inr (.A, bs))))) = _
  rw [hProd]; rfl

private theorem sigma_genSPK_encode (ℓ : ℕ) (rSpk : KeyIndResponse) :
    BitCodec.encode (α := Σ q : (BhKeygenCliGA benchmarkSetup ℓ).Domain,
        (BhKeygenCliGA benchmarkSetup ℓ).Range q)
      ⟨.inl (.inl (.genSPK prin1 spkIdx0)), rSpk⟩ =
      BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
        (.inl (.inl (.genSPK prin1 spkIdx0))) ++ BitCodec.encode rSpk := by
  change false :: false ::
      (BitCodec.encode (KeyIndQuery.genSPK (S := benchmarkSetup) prin1 spkIdx0) ++
        BitCodec.encode rSpk) =
    (false :: false :: BitCodec.encode (KeyIndQuery.genSPK (S := benchmarkSetup) prin1 spkIdx0)) ++
      BitCodec.encode rSpk
  simp [List.cons_append]

private theorem genSPK_check_iff (ℓ : ℕ) (rSpk : KeyIndResponse) :
    let bits := BitCodec.encode (α := Σ q : (BhKeygenCliGA benchmarkSetup ℓ).Domain,
        (BhKeygenCliGA benchmarkSetup ℓ).Range q)
      ⟨.inl (.inl (.genSPK prin1 spkIdx0)), rSpk⟩
    let w0 := (packBits 128 bits).getD 0 0
    (22 ≤ bits.length ∧ bits.length ≤ maxBundleRespBits ∧
      ((w0 >>> 14) &&& 255) = 0x35) ↔
    ∃ bnd, rSpk = .bundleResp bnd ∧ (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits := by
  intro bits w0
  have hbits : bits = BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (.inl (.inl (.genSPK prin1 spkIdx0))) ++ BitCodec.encode rSpk := sigma_genSPK_encode ℓ rSpk
  have hprefLen : (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (.inl (.inl (.genSPK prin1 spkIdx0)))).length = 14 := by rw [enc_genSPK]; rfl
  have hbitsLen : bits.length = 14 + (BitCodec.encode rSpk).length := by
    rw [hbits, List.length_append, hprefLen]
  have htag4 : bitsToNat (BitCodec.encode (4 : ℕ)) = 0x35 := by rw [enc_nat_four]; decide
  have htag4Len : (BitCodec.encode (4 : ℕ)).length = 8 := by rw [enc_nat_four]; rfl
  constructor
  · rintro ⟨hge22, hleMax, hw0⟩
    have hrLen : 8 ≤ (BitCodec.encode rSpk).length := by
      have h1 : 22 ≤ bits.length := hge22
      rw [hbitsLen] at h1; omega
    have h8 : ∀ (i : ℕ) (hi : i < 8), (BitCodec.encode rSpk)[i]'(by omega) =
        (BitCodec.encode (4 : ℕ))[i]'(by rw [htag4Len]; omega) := by
      intro i hi
      have hpos : 14 + i < bits.length := by rw [hbitsLen]; omega
      have htb := testBit_packBits 128 (by decide) bits (14 + i) hpos
      have hdiv : (14 + i) / 128 = 0 := Nat.div_eq_of_lt (by omega)
      have hmod : (14 + i) % 128 = 14 + i := Nat.mod_eq_of_lt (by omega)
      rw [hdiv, hmod] at htb
      have hlhs : ((w0 >>> 14) &&& 255).testBit i = bits[14 + i]'hpos := by
        have h255 : (255 : ℕ) = 2 ^ 8 - 1 := rfl
        rw [h255, testBit_and_two_pow_sub_one, decide_eq_true hi, Bool.true_and,
          Nat.testBit_shiftRight]
        exact htb
      have hrhs : (0x35 : ℕ).testBit i =
          (BitCodec.encode (4 : ℕ))[i]'(by rw [htag4Len]; omega) := by
        rw [← htag4, testBit_bitsToNat_of_lt _ i (by rw [htag4Len]; omega)]
      have hbitEq : bits[14 + i]'hpos = (BitCodec.encode rSpk)[i]'(by omega) := by
        have h1 : bits[14 + i]'hpos = (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
            (.inl (.inl (.genSPK prin1 spkIdx0))) ++ BitCodec.encode rSpk)[14 + i]'(by
            rw [← hbits]; exact hpos) := by congr 1
        rw [h1, List.getElem_append_right (by rw [hprefLen]; omega)]
        simp only [hprefLen, Nat.add_sub_cancel_left]
      rw [← hbitEq, ← hlhs, hw0, hrhs]
    have htake : (BitCodec.encode rSpk).take 8 = BitCodec.encode (4 : ℕ) := by
      apply List.ext_getElem (by simp [htag4Len, hrLen])
      intro i _ hi2
      rw [List.getElem_take]
      exact h8 i (by rw [htag4Len] at hi2; exact hi2)
    have hsplit : BitCodec.encode rSpk = BitCodec.encode (4 : ℕ) ++ (BitCodec.encode rSpk).drop 8 := by
      rw [← htake, List.take_append_drop]
    have hdec4 : BitCodec.decode (α := ℕ) (BitCodec.encode rSpk) =
        some (4, (BitCodec.encode rSpk).drop 8) := by
      nth_rw 1 [hsplit]; exact lawfulBitCodec_nat 4 _
    cases rSpk with
    | bundleResp bnd =>
        refine ⟨bnd, rfl, ?_⟩
        have hbLen : (BitCodec.encode (KeyIndResponse.bundleResp bnd)).length =
            8 + (BitCodec.encode bnd).length := by
          change (BitCodec.encode (4 : ℕ) ++ BitCodec.encode bnd).length = _
          rw [List.length_append, htag4Len]
        omega
    | noneResp =>
        have h1 := lawfulBitCodec_nat 0 []
        rw [List.append_nil] at h1
        change BitCodec.decode (α := ℕ) (BitCodec.encode (0 : ℕ)) = _ at hdec4
        rw [h1] at hdec4; simp at hdec4
    | initPrinResp a b =>
        have h1 := lawfulBitCodec_nat 1 (BitCodec.encode a ++ BitCodec.encode b)
        change BitCodec.decode (α := ℕ)
          (BitCodec.encode (1 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b) = _ at hdec4
        rw [List.append_assoc, h1] at hdec4; simp at hdec4
    | pkResp pk =>
        have h1 := lawfulBitCodec_nat 2 (BitCodec.encode pk)
        change BitCodec.decode (α := ℕ) (BitCodec.encode (2 : ℕ) ++ BitCodec.encode pk) = _ at hdec4
        rw [h1] at hdec4; simp at hdec4
    | corrResp a b =>
        have h1 := lawfulBitCodec_nat 3 (BitCodec.encode a ++ BitCodec.encode b)
        change BitCodec.decode (α := ℕ)
          (BitCodec.encode (3 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b) = _ at hdec4
        rw [List.append_assoc, h1] at hdec4; simp at hdec4
    | hdrResp h =>
        have h1 := lawfulBitCodec_nat 5 (BitCodec.encode h)
        change BitCodec.decode (α := ℕ) (BitCodec.encode (5 : ℕ) ++ BitCodec.encode h) = _ at hdec4
        rw [h1] at hdec4; simp at hdec4
    | initUnfreshResp k h =>
        have h1 := lawfulBitCodec_nat 6 (BitCodec.encode k ++ BitCodec.encode h)
        change BitCodec.decode (α := ℕ)
          (BitCodec.encode (6 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode h) = _ at hdec4
        rw [List.append_assoc, h1] at hdec4; simp at hdec4
    | acceptFreshResp =>
        have h1 := lawfulBitCodec_nat 7 []
        rw [List.append_nil] at h1
        change BitCodec.decode (α := ℕ) (BitCodec.encode (7 : ℕ)) = _ at hdec4
        rw [h1] at hdec4; simp at hdec4
    | drKeyResp k =>
        have h1 := lawfulBitCodec_nat 8 (BitCodec.encode k)
        change BitCodec.decode (α := ℕ) (BitCodec.encode (8 : ℕ) ++ BitCodec.encode k) = _ at hdec4
        rw [h1] at hdec4; simp at hdec4
    | dhSecretsResp a b c d =>
        have h1 := lawfulBitCodec_nat 9
          (BitCodec.encode a ++ (BitCodec.encode b ++ (BitCodec.encode c ++ BitCodec.encode d)))
        change BitCodec.decode (α := ℕ) (BitCodec.encode (9 : ℕ) ++
          BitCodec.encode a ++ BitCodec.encode b ++ BitCodec.encode c ++ BitCodec.encode d) = _
          at hdec4
        simp only [List.append_assoc] at hdec4
        rw [h1] at hdec4; simp at hdec4
    | spkSkResp sk =>
        have h1 := lawfulBitCodec_nat 10 (BitCodec.encode sk)
        change BitCodec.decode (α := ℕ) (BitCodec.encode (10 : ℕ) ++ BitCodec.encode sk) = _ at hdec4
        rw [h1] at hdec4; simp at hdec4
  · rintro ⟨bnd, rfl, hle⟩
    have hbits' : bits = BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
        (.inl (.inl (.genSPK prin1 spkIdx0))) ++
        (BitCodec.encode (4 : ℕ) ++ BitCodec.encode bnd) := hbits
    have hlen : bits.length = 22 + (BitCodec.encode bnd).length := by
      rw [hbits', List.length_append, hprefLen, List.length_append, htag4Len]; omega
    refine ⟨by omega, by omega, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 8
    · have h255 : (255 : ℕ) = 2 ^ 8 - 1 := rfl
      rw [h255, testBit_and_two_pow_sub_one, decide_eq_true hi, Bool.true_and,
        Nat.testBit_shiftRight]
      have hpos : 14 + i < bits.length := by omega
      have htb := testBit_packBits 128 (by decide) bits (14 + i) hpos
      have hdiv : (14 + i) / 128 = 0 := Nat.div_eq_of_lt (by omega)
      have hmod : (14 + i) % 128 = 14 + i := Nat.mod_eq_of_lt (by omega)
      rw [hdiv, hmod] at htb
      rw [htb]
      have hidx : bits[14 + i]'hpos = (BitCodec.encode (4 : ℕ))[i]'(by rw [htag4Len]; omega) := by
        have h1 : bits[14 + i]'hpos =
            (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
              (.inl (.inl (.genSPK prin1 spkIdx0))) ++
              (BitCodec.encode (4 : ℕ) ++ BitCodec.encode bnd))[14 + i]'(by
              rw [← hbits']; exact hpos) := by congr 1
        rw [h1, List.getElem_append_right (by rw [hprefLen]; omega)]
        simp only [hprefLen, Nat.add_sub_cancel_left]
        rw [List.getElem_append_left (by rw [htag4Len]; omega)]
      rw [hidx, ← htag4, testBit_bitsToNat_of_lt _ i (by rw [htag4Len]; omega)]
    · have h255 : (255 : ℕ) = 2 ^ 8 - 1 := rfl
      rw [h255, testBit_and_two_pow_sub_one, decide_eq_false hi, Bool.false_and]
      exact (testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 0x35 < 2 ^ 8)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))).symm

/-! ## 4. Concrete 16-Register Word-RAM Program `verifyMacSkipProg` -/

/-- Query buffer address (`[0, 512)`). -/
@[expose] def qBufAddr : ℕ := 0

/-- `genSPK` response buffer address (`[4096, 8192)`). -/
@[expose] def ansBufAddr : ℕ := 4096

/-- Scratch answer buffer address for all non-`genSPK` queries (`[16384, 32768)`). -/
@[expose] def scratchAnsAddr : ℕ := 16384

/-- Output buffer address for `.halt` (`[65536, 65537)`). -/
@[expose] def outBufAddr : ℕ := 65536

local notation "rQPtr" => (0 : Fin 16)
local notation "rQLen" => (1 : Fin 16)
local notation "rOutPtr" => (2 : Fin 16)
local notation "rOutLen" => (3 : Fin 16)
local notation "rSpkLen" => (4 : Fin 16)
local notation "rSpkWords" => (5 : Fin 16)
local notation "rIdx" => (6 : Fin 16)
local notation "rLim" => (7 : Fin 16)
local notation "rW0" => (8 : Fin 16)
local notation "rW1" => (9 : Fin 16)
local notation "rTmp" => (10 : Fin 16)
local notation "rAddr" => (11 : Fin 16)
local notation "rVal" => (12 : Fin 16)
local notation "rRand" => (13 : Fin 16)
local notation "rConst" => (14 : Fin 16)

@[simp] private theorem update_fin16_apply (f : Fin 16 → ℕ) (a b : Fin 16) (v : ℕ) :
    Function.update f a v b = if b = a then v else f b :=
  Function.update_apply f a v b

/-- Session index `s ∈ {0, 1, 2}` as `Fin benchmarkSetup.N_send_no_opk`. -/
@[expose] def sessSendIdx : Fin 3 → Fin benchmarkSetup.N_send_no_opk
  | ⟨0, _⟩ => sendIdx0
  | ⟨1, _⟩ => sendIdx1
  | ⟨2, _⟩ => sendIdx2

/-- Bit-encoded `inject (s, (.A, forgedWhisper 0#8))` template (independent of `ℓ`). -/
@[expose] def injZeroBits (s : Fin 3) : List Bool :=
  true :: (BitCodec.encode s.val ++ (false :: true :: false :: BitCodec.encode (forgedWhisper 0#8)))

/-- Packed 128-bit word `i` of `injZeroBits s`. -/
@[expose] def injZeroWord (s : Fin 3) (i : ℕ) : ℕ :=
  (packBits 128 (injZeroBits s)).getD i 0

private theorem injZeroWord_lt (s : Fin 3) (i : ℕ) : injZeroWord s i < 2 ^ 128 := by
  unfold injZeroWord
  by_cases hi : i < (packBits 128 (injZeroBits s)).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact packBits_lt 128 (injZeroBits s) _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    decide

@[expose] def initHdrLen (s : Fin 3) : ℕ := 14 + 2 * s.val
@[expose] def initDelta (s : Fin 3) : ℕ := 8 - 2 * s.val
@[expose] def initCompShift (s : Fin 3) : ℕ := 128 - initDelta s
@[expose] def initDeltaMask (s : Fin 3) : ℕ := 2 ^ initDelta s - 1
@[expose] def initHdrBits (s : Fin 3) : List Bool :=
  false :: false :: (BitCodec.encode (5 : ℕ) ++ BitCodec.encode (0 : ℕ) ++ BitCodec.encode s.val)
@[expose] def initHdrVal : Fin 3 → ℕ
  | ⟨0, _⟩ => 0xdc
  | ⟨1, _⟩ => 0x30dc
  | ⟨2, _⟩ => 0xd0dc
@[expose] def startWordVal : Fin 3 → ℕ
  | ⟨0, _⟩ => 0xe
  | ⟨1, _⟩ => 0x30e
  | ⟨2, _⟩ => 0xd0e
@[expose] def startBitLen (s : Fin 3) : ℕ := 10 + 2 * s.val
@[expose] def injBitLen (s : Fin 3) : ℕ := 799 + 2 * s.val
@[expose] def injByteShift (s : Fin 3) : ℕ := 17 + 2 * s.val

private theorem initHdrBits_spec (s : Fin 3) :
    (initHdrBits s).length = initHdrLen s ∧ bitsToNat (initHdrBits s) = initHdrVal s := by
  fin_cases s
  · change (false :: false :: (BitCodec.encode (5 : ℕ) ++ BitCodec.encode (0 : ℕ) ++
        BitCodec.encode (0 : ℕ))).length = 14 ∧
      bitsToNat (false :: false :: (BitCodec.encode (5 : ℕ) ++ BitCodec.encode (0 : ℕ) ++
        BitCodec.encode (0 : ℕ))) = 0xdc
    rw [enc_nat_five, enc_nat_zero]; decide
  · change (false :: false :: (BitCodec.encode (5 : ℕ) ++ BitCodec.encode (0 : ℕ) ++
        BitCodec.encode (1 : ℕ))).length = 16 ∧
      bitsToNat (false :: false :: (BitCodec.encode (5 : ℕ) ++ BitCodec.encode (0 : ℕ) ++
        BitCodec.encode (1 : ℕ))) = 0x30dc
    rw [enc_nat_five, enc_nat_zero, enc_nat_one]; decide
  · change (false :: false :: (BitCodec.encode (5 : ℕ) ++ BitCodec.encode (0 : ℕ) ++
        BitCodec.encode (2 : ℕ))).length = 18 ∧
      bitsToNat (false :: false :: (BitCodec.encode (5 : ℕ) ++ BitCodec.encode (0 : ℕ) ++
        BitCodec.encode (2 : ℕ))) = 0xd0dc
    rw [enc_nat_five, enc_nat_zero, enc_nat_two]; decide

private theorem startQuery_spec (ℓ : ℕ) (s : Fin 3) :
    let bs := BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (.inl (.inr (.startDR (.sendNoOPK prin0 (sessSendIdx s)))))
    bs.length = startBitLen s ∧ bitsToNat bs = startWordVal s := by
  fin_cases s
  · change (false :: true :: (BitCodec.encode (1 : ℕ) ++ BitCodec.encode (0 : ℕ) ++
        BitCodec.encode (0 : ℕ))).length = 10 ∧
      bitsToNat (false :: true :: (BitCodec.encode (1 : ℕ) ++ BitCodec.encode (0 : ℕ) ++
        BitCodec.encode (0 : ℕ))) = 0xe
    rw [enc_nat_one, enc_nat_zero]; decide
  · change (false :: true :: (BitCodec.encode (1 : ℕ) ++ BitCodec.encode (0 : ℕ) ++
        BitCodec.encode (1 : ℕ))).length = 12 ∧
      bitsToNat (false :: true :: (BitCodec.encode (1 : ℕ) ++ BitCodec.encode (0 : ℕ) ++
        BitCodec.encode (1 : ℕ))) = 0x30e
    rw [enc_nat_one, enc_nat_zero]; decide
  · change (false :: true :: (BitCodec.encode (1 : ℕ) ++ BitCodec.encode (0 : ℕ) ++
        BitCodec.encode (2 : ℕ))).length = 14 ∧
      bitsToNat (false :: true :: (BitCodec.encode (1 : ℕ) ++ BitCodec.encode (0 : ℕ) ++
        BitCodec.encode (2 : ℕ))) = 0xd0e
    rw [enc_nat_one, enc_nat_zero, enc_nat_two]; decide

private theorem enc_s_val_len (s : Fin 3) : (BitCodec.encode s.val).length = 2 + 2 * s.val := by
  rcases s with ⟨v, hv⟩
  interval_cases v
  · rw [enc_nat_zero]; rfl
  · rw [enc_nat_one]; rfl
  · rw [enc_nat_two]; rfl

private theorem injZeroBits_length (s : Fin 3) : (injZeroBits s).length = injBitLen s := by
  unfold injZeroBits injBitLen
  rw [List.length_cons, List.length_append, enc_s_val_len, List.length_cons, List.length_cons,
    List.length_cons, enc_list_bv8_len, forgedWhisper_length]
  omega

/-- 6-instruction block issuing a single-word query `(wVal, bitLen)` with output to `outAddr`. -/
@[expose] def blkSingleWordQuery (wVal bitLen outAddr : ℕ) : RAMProgram 16 :=
  [ .const rQPtr qBufAddr
  , .const rVal wVal
  , .store rQPtr rVal
  , .const rQLen bitLen
  , .const rOutPtr outAddr
  , .query rQPtr rQLen rOutPtr rOutLen ]

/-- 22-instruction block checking `22 ≤ rOutLen ≤ 60000` and `(ansBuf[0] >>> 14) &&& 255 = 0x35`,
branching to `haltPc` on failure, and otherwise saving `(rSpkLen, rSpkWords)` and zeroing
`mem[ansBuf + rSpkWords]`. -/
@[expose] def blkCheckSpk (pc0 haltPc : ℕ) : RAMProgram 16 :=
  [ .const rTmp 22
  , .branch (.lt rOutLen rTmp) haltPc
  , .const rTmp maxBundleRespBits
  , .branch (.lt rTmp rOutLen) haltPc
  , .const rAddr ansBufAddr
  , .load rW0 rAddr
  , .const rTmp 14
  , .bin .shiftRight rW0 rW0 rTmp
  , .const rTmp 255
  , .bin .and rW0 rW0 rTmp
  , .const rTmp 0x35
  , .branch (.eq rW0 rTmp) (pc0 + 13)
  , .jump haltPc
  , .copy rSpkLen rOutLen
  , .const rTmp 127
  , .bin .add rSpkWords rSpkLen rTmp
  , .const rTmp 128
  , .bin .div rSpkWords rSpkWords rTmp
  , .const rAddr ansBufAddr
  , .bin .add rAddr rAddr rSpkWords
  , .const rVal 0
  , .store rAddr rVal ]

/-- 18-instruction store of the 6 constant words (`0, 1, 2, 3, 5, 6`) of `injZeroBits s`. -/
@[expose] def blkWriteInjConstWords (s : Fin 3) : RAMProgram 16 :=
  [ .const rAddr (qBufAddr + 0), .const rVal (injZeroWord s 0), .store rAddr rVal
  , .const rAddr (qBufAddr + 1), .const rVal (injZeroWord s 1), .store rAddr rVal
  , .const rAddr (qBufAddr + 2), .const rVal (injZeroWord s 2), .store rAddr rVal
  , .const rAddr (qBufAddr + 3), .const rVal (injZeroWord s 3), .store rAddr rVal
  , .const rAddr (qBufAddr + 5), .const rVal (injZeroWord s 5), .store rAddr rVal
  , .const rAddr (qBufAddr + 6), .const rVal (injZeroWord s 6), .store rAddr rVal ]

/-- 22-instruction shift-copy loop sub-block `[0..21]` of `blkSession`. -/
@[expose] def blkShiftCopy (pc0 : ℕ) (s : Fin 3) : RAMProgram 16 :=
  [ .const rIdx 0                               -- +0
  , .branch (.lt rIdx rSpkWords) (pc0 + 3)      -- +1 (copyHead)
  , .jump (pc0 + 22)                            -- +2
  , .const rAddr ansBufAddr                     -- +3
  , .bin .add rAddr rAddr rIdx                  -- +4
  , .load rW0 rAddr                             -- +5
  , .const rTmp 1                               -- +6
  , .bin .add rAddr rAddr rTmp                  -- +7
  , .load rW1 rAddr                             -- +8
  , .const rTmp (initDelta s)                   -- +9
  , .bin .shiftRight rW0 rW0 rTmp               -- +10
  , .const rTmp (initDeltaMask s)               -- +11
  , .bin .and rW1 rW1 rTmp                      -- +12
  , .const rTmp (initCompShift s)               -- +13
  , .bin .shiftLeft rW1 rW1 rTmp                -- +14
  , .bin .or rW0 rW0 rW1                        -- +15
  , .const rAddr qBufAddr                       -- +16
  , .bin .add rAddr rAddr rIdx                  -- +17
  , .store rAddr rW0                            -- +18
  , .const rTmp 1                               -- +19
  , .bin .add rIdx rIdx rTmp                    -- +20
  , .jump (pc0 + 1) ]                           -- +21

/-- 13-instruction header-patch + `initiateNoOPK` query sub-block `[22..34]` of `blkSession`. -/
@[expose] def blkPatchInit (s : Fin 3) : RAMProgram 16 :=
  [ .const rAddr qBufAddr                       -- +0 (+22)
  , .load rW0 rAddr                             -- +1 (+23)
  , .const rTmp (initHdrLen s)                  -- +2 (+24)
  , .bin .shiftRight rW0 rW0 rTmp               -- +3 (+25)
  , .bin .shiftLeft rW0 rW0 rTmp                -- +4 (+26)
  , .const rTmp (initHdrVal s)                  -- +5 (+27)
  , .bin .or rW0 rW0 rTmp                       -- +6 (+28)
  , .store rAddr rW0                            -- +7 (+29)
  , .const rQPtr qBufAddr                       -- +8 (+30)
  , .const rTmp (initDelta s)                   -- +9 (+31)
  , .bin .sub rQLen rSpkLen rTmp                -- +10 (+32)
  , .const rOutPtr scratchAnsAddr               -- +11 (+33)
  , .query rQPtr rQLen rOutPtr rOutLen ]        -- +12 (+34)

/-- 2-instruction uniform byte draw sub-block `[41..42]` of `blkSession`. -/
@[expose] def blkRandByte : RAMProgram 16 :=
  [ .const rConst 255                           -- +0 (+41)
  , .rand rRand rConst ]                        -- +1 (+42)

/-- 20-instruction inject setup + 64-iteration loop sub-block `[61..80]` of `blkSession`. -/
@[expose] def blkInjBody (pc0 : ℕ) (s : Fin 3) : RAMProgram 16 :=
  [ .const rQPtr qBufAddr                       -- +0 (+61)
  , .const rQLen (injBitLen s)                  -- +1 (+62)
  , .const rOutPtr scratchAnsAddr               -- +2 (+63)
  , .const rIdx 0                               -- +3 (+64)
  , .const rLim 64                              -- +4 (+65)
  , .const rAddr (qBufAddr + 4)                 -- +5 (+66)
  , .branch (.lt rIdx rLim) (pc0 + 69)          -- +6 (+67, injHead)
  , .jump (pc0 + 81)                            -- +7 (+68)
  , .bin .add rTmp rRand rIdx                   -- +8 (+69)
  , .const rConst 255                           -- +9 (+70)
  , .bin .and rTmp rTmp rConst                  -- +10 (+71)
  , .const rConst (injByteShift s)              -- +11 (+72)
  , .bin .shiftLeft rTmp rTmp rConst            -- +12 (+73)
  , .const rVal (injZeroWord s 4)               -- +13 (+74)
  , .bin .or rVal rVal rTmp                     -- +14 (+75)
  , .store rAddr rVal                           -- +15 (+76)
  , .query rQPtr rQLen rOutPtr rOutLen          -- +16 (+77)
  , .const rConst 1                             -- +17 (+78)
  , .bin .add rIdx rIdx rConst                  -- +18 (+79)
  , .jump (pc0 + 67) ]                          -- +19 (+80)

/-- 81-instruction per-session block starting at `pc0`. -/
@[expose] def blkSession (pc0 : ℕ) (s : Fin 3) : RAMProgram 16 :=
  blkShiftCopy pc0 s ++
  blkPatchInit s ++
  blkSingleWordQuery (startWordVal s) (startBitLen s) scratchAnsAddr ++
  blkRandByte ++
  blkWriteInjConstWords s ++
  blkInjBody pc0 s

private theorem blkSession_length (pc0 : ℕ) (s : Fin 3) : (blkSession pc0 s).length = 81 := by
  simp [blkSession, blkShiftCopy, blkPatchInit, blkSingleWordQuery, blkRandByte,
    blkWriteInjConstWords, blkInjBody]

/-- 5-instruction halt block emitting `[false]`. -/
@[expose] def blkHaltFalse : RAMProgram 16 :=
  [ .const rOutPtr outBufAddr
  , .const rVal 0
  , .store rOutPtr rVal
  , .const rQLen 1
  , .halt rOutPtr rQLen ]

/-- Complete 288-instruction native word-RAM program realizing `verifyMacSkipReassoc ℓ`. -/
@[expose] def verifyMacSkipProg : RAMProgram 16 :=
  blkSingleWordQuery 0 6 scratchAnsAddr ++               -- [0..5]
  blkSingleWordQuery 48 8 scratchAnsAddr ++              -- [6..11]
  blkSingleWordQuery 820 14 ansBufAddr ++                -- [12..17]
  blkCheckSpk 18 283 ++                                  -- [18..39]
  blkSession 40 ⟨0, by decide⟩ ++                        -- [40..120]
  blkSession 121 ⟨1, by decide⟩ ++                       -- [121..201]
  blkSession 202 ⟨2, by decide⟩ ++                       -- [202..282]
  blkHaltFalse                                           -- [283..287]

private theorem verifyMacSkipProg_length : verifyMacSkipProg.length = 288 := by
  simp [verifyMacSkipProg, blkSingleWordQuery, blkCheckSpk, blkSession_length, blkHaltFalse]

private theorem ramInstrBits_le_300_of_small {ins : RAMInstr 16}
    (hconst : ∀ d v, ins = .const d v → v < 2 ^ 128)
    (hjump : ∀ t, ins = .jump t → t < 2 ^ 16)
    (hbr : ∀ c t, ins = .branch c t → t < 2 ^ 16)
    (hnomac : ∀ m p l o n, ins ≠ .macro m p l o n) :
    ramInstrBits ins ≤ 300 := by
  have hreg : ∀ r : Fin 16, natFieldBits r.val ≤ 10 := fun r =>
    natFieldBits_le_of_lt_pow (k := 4) r.isLt
  cases ins with
  | const d v =>
      have hv := natFieldBits_le_of_lt_pow (k := 128) (hconst d v rfl)
      have hd := hreg d
      dsimp only [ramInstrBits]; omega
  | copy d s =>
      have hd := hreg d; have hs := hreg s
      dsimp only [ramInstrBits]; omega
  | bin op d i j =>
      have hd := hreg d; have hi := hreg i; have hj := hreg j
      dsimp only [ramInstrBits]; omega
  | load d a =>
      have hd := hreg d; have ha := hreg a
      dsimp only [ramInstrBits]; omega
  | store a s =>
      have ha := hreg a; have hs := hreg s
      dsimp only [ramInstrBits]; omega
  | jump t =>
      have ht := natFieldBits_le_of_lt_pow (k := 16) (hjump t rfl)
      dsimp only [ramInstrBits]; omega
  | branch c t =>
      have ht := natFieldBits_le_of_lt_pow (k := 16) (hbr c t rfl)
      cases c with
      | eq i j =>
          have hi := hreg i; have hj := hreg j
          dsimp only [ramInstrBits]; omega
      | lt i j =>
          have hi := hreg i; have hj := hreg j
          dsimp only [ramInstrBits]; omega
  | rand d s =>
      have hd := hreg d; have hs := hreg s
      dsimp only [ramInstrBits]; omega
  | query ptr len out outLen =>
      have h1 := hreg ptr; have h2 := hreg len; have h3 := hreg out; have h4 := hreg outLen
      dsimp only [ramInstrBits]; omega
  | «macro» m ptr len out outLen => exact False.elim (hnomac m ptr len out outLen rfl)
  | halt ptr len =>
      have h1 := hreg ptr; have h2 := hreg len
      dsimp only [ramInstrBits]; omega

private theorem ramInstrBits_const_le {d : Fin 16} {v : ℕ} (hv : v < 2 ^ 128) :
    ramInstrBits (.const d v) ≤ 300 :=
  ramInstrBits_le_300_of_small (fun _ _ h => by cases h; exact hv)
    (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

private theorem ramInstrBits_jump_le {t : ℕ} (ht : t < 2 ^ 16) :
    ramInstrBits (RAMInstr.jump (r := 16) t) ≤ 300 :=
  ramInstrBits_le_300_of_small (fun _ _ h => by cases h)
    (fun _ h => by cases h; exact ht) (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

private theorem ramInstrBits_branch_le {c : RAMCond 16} {t : ℕ} (ht : t < 2 ^ 16) :
    ramInstrBits (.branch c t) ≤ 300 :=
  ramInstrBits_le_300_of_small (fun _ _ h => by cases h)
    (fun _ h => by cases h) (fun _ _ h => by cases h; exact ht) (fun _ _ _ _ _ h => by cases h)

private theorem ramInstrBits_small_const {d : Fin 16} {v : ℕ} (hv : v < 65537) :
    ramInstrBits (.const d v) ≤ 300 :=
  ramInstrBits_const_le (lt_trans hv (by decide))

private theorem ramInstrBits_copy_le {d s : Fin 16} : ramInstrBits (.copy d s) ≤ 300 :=
  ramInstrBits_le_300_of_small (by simp) (by simp) (by simp) (by simp)

private theorem ramInstrBits_bin_le {op : RAMBinOp} {d i j : Fin 16} :
    ramInstrBits (.bin op d i j) ≤ 300 :=
  ramInstrBits_le_300_of_small (by simp) (by simp) (by simp) (by simp)

private theorem ramInstrBits_load_le {d a : Fin 16} : ramInstrBits (.load d a) ≤ 300 :=
  ramInstrBits_le_300_of_small (by simp) (by simp) (by simp) (by simp)

private theorem ramInstrBits_store_le {a s : Fin 16} : ramInstrBits (.store a s) ≤ 300 :=
  ramInstrBits_le_300_of_small (by simp) (by simp) (by simp) (by simp)

private theorem ramInstrBits_rand_le {d s : Fin 16} : ramInstrBits (.rand d s) ≤ 300 :=
  ramInstrBits_le_300_of_small (by simp) (by simp) (by simp) (by simp)

private theorem ramInstrBits_query_le {p l o n : Fin 16} :
    ramInstrBits (.query p l o n) ≤ 300 :=
  ramInstrBits_le_300_of_small (by simp) (by simp) (by simp) (by simp)

private theorem ramInstrBits_halt_le {p l : Fin 16} : ramInstrBits (.halt p l) ≤ 300 :=
  ramInstrBits_le_300_of_small (by simp) (by simp) (by simp) (by simp)

private theorem list_sum_map_le {α : Type} (f : α → ℕ) (B : ℕ) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha := h a (List.mem_cons_self ..)
      have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      omega

private theorem blkSingleWordQuery_instrBits_le {wVal bitLen outAddr : ℕ}
    (hw : wVal < 65537) (hb : bitLen < 65537) (ho : outAddr < 65537) :
    ∀ ins ∈ blkSingleWordQuery wVal bitLen outAddr, ramInstrBits ins ≤ 300 := by
  intro ins hins
  simp only [blkSingleWordQuery, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ramInstrBits_small_const (by decide : qBufAddr < 65537)
  · exact ramInstrBits_small_const hw
  · exact ramInstrBits_store_le
  · exact ramInstrBits_small_const hb
  · exact ramInstrBits_small_const ho
  · exact ramInstrBits_query_le

private theorem blkWriteInjConstWords_instrBits_le (s : Fin 3) :
    ∀ ins ∈ blkWriteInjConstWords s, ramInstrBits ins ≤ 300 := by
  intro ins hins
  simp only [blkWriteInjConstWords, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ramInstrBits_small_const (by decide)
  · exact ramInstrBits_const_le (injZeroWord_lt s 0)
  · exact ramInstrBits_store_le
  · exact ramInstrBits_small_const (by decide)
  · exact ramInstrBits_const_le (injZeroWord_lt s 1)
  · exact ramInstrBits_store_le
  · exact ramInstrBits_small_const (by decide)
  · exact ramInstrBits_const_le (injZeroWord_lt s 2)
  · exact ramInstrBits_store_le
  · exact ramInstrBits_small_const (by decide)
  · exact ramInstrBits_const_le (injZeroWord_lt s 3)
  · exact ramInstrBits_store_le
  · exact ramInstrBits_small_const (by decide)
  · exact ramInstrBits_const_le (injZeroWord_lt s 5)
  · exact ramInstrBits_store_le
  · exact ramInstrBits_small_const (by decide)
  · exact ramInstrBits_const_le (injZeroWord_lt s 6)
  · exact ramInstrBits_store_le

private theorem initDeltaMask_lt (s : Fin 3) : initDeltaMask s < 65537 := by
  fin_cases s <;> decide

private theorem initHdrVal_lt (s : Fin 3) : initHdrVal s < 65537 := by
  fin_cases s <;> decide

private theorem startWordVal_lt (s : Fin 3) : startWordVal s < 65537 := by
  fin_cases s <;> decide

private theorem blkSession_instrBits_le (pc0 : ℕ) (hpc : pc0 ≤ 300) (s : Fin 3) :
    ∀ ins ∈ blkSession pc0 s, ramInstrBits ins ≤ 300 := by
  have hD : initDelta s < 65537 := by unfold initDelta; omega
  have hDM : initDeltaMask s < 65537 := initDeltaMask_lt s
  have hCS : initCompShift s < 65537 := by unfold initCompShift; omega
  have hHL : initHdrLen s < 65537 := by unfold initHdrLen; omega
  have hHV : initHdrVal s < 65537 := initHdrVal_lt s
  have hSW : startWordVal s < 65537 := startWordVal_lt s
  have hSB : startBitLen s < 65537 := by unfold startBitLen; omega
  have hIL : injBitLen s < 65537 := by unfold injBitLen; omega
  have hIS : injByteShift s < 65537 := by unfold injByteShift; omega
  intro ins hins
  simp only [blkSession, List.mem_append] at hins
  rcases hins with ((((h | h) | h) | h) | h) | h
  · simp only [blkShiftCopy, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ramInstrBits_small_const (by decide)
    · exact ramInstrBits_branch_le (by omega)
    · exact ramInstrBits_jump_le (by omega)
    · exact ramInstrBits_small_const (by decide)
    · exact ramInstrBits_bin_le
    · exact ramInstrBits_load_le
    · exact ramInstrBits_small_const (by decide)
    · exact ramInstrBits_bin_le
    · exact ramInstrBits_load_le
    · exact ramInstrBits_small_const hD
    · exact ramInstrBits_bin_le
    · exact ramInstrBits_small_const hDM
    · exact ramInstrBits_bin_le
    · exact ramInstrBits_small_const hCS
    · exact ramInstrBits_bin_le
    · exact ramInstrBits_bin_le
    · exact ramInstrBits_small_const (by decide)
    · exact ramInstrBits_bin_le
    · exact ramInstrBits_store_le
    · exact ramInstrBits_small_const (by decide)
    · exact ramInstrBits_bin_le
    · exact ramInstrBits_jump_le (by omega)
  · simp only [blkPatchInit, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ramInstrBits_small_const (by decide)
    · exact ramInstrBits_load_le
    · exact ramInstrBits_small_const hHL
    · exact ramInstrBits_bin_le
    · exact ramInstrBits_bin_le
    · exact ramInstrBits_small_const hHV
    · exact ramInstrBits_bin_le
    · exact ramInstrBits_store_le
    · exact ramInstrBits_small_const (by decide)
    · exact ramInstrBits_small_const hD
    · exact ramInstrBits_bin_le
    · exact ramInstrBits_small_const (by decide)
    · exact ramInstrBits_query_le
  · exact blkSingleWordQuery_instrBits_le hSW hSB (by decide) ins h
  · simp only [blkRandByte, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ramInstrBits_small_const (by decide)
    · exact ramInstrBits_rand_le
  · exact blkWriteInjConstWords_instrBits_le s ins h
  · simp only [blkInjBody, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ramInstrBits_small_const (by decide)
    · exact ramInstrBits_small_const hIL
    · exact ramInstrBits_small_const (by decide)
    · exact ramInstrBits_small_const (by decide)
    · exact ramInstrBits_small_const (by decide)
    · exact ramInstrBits_small_const (by decide)
    · exact ramInstrBits_branch_le (by omega)
    · exact ramInstrBits_jump_le (by omega)
    · exact ramInstrBits_bin_le
    · exact ramInstrBits_small_const (by decide)
    · exact ramInstrBits_bin_le
    · exact ramInstrBits_small_const hIS
    · exact ramInstrBits_bin_le
    · exact ramInstrBits_const_le (injZeroWord_lt s 4)
    · exact ramInstrBits_bin_le
    · exact ramInstrBits_store_le
    · exact ramInstrBits_query_le
    · exact ramInstrBits_small_const (by decide)
    · exact ramInstrBits_bin_le
    · exact ramInstrBits_jump_le (by omega)

theorem verifyMacSkipProg_bits_le :
    ramProgramBits verifyMacSkipProg + (BitCodec.encode false).length ≤ benchmarkAdvice := by
  have hall : ∀ ins ∈ verifyMacSkipProg, ramInstrBits ins ≤ 300 := by
    intro ins hins
    simp only [verifyMacSkipProg, List.mem_append] at hins
    rcases hins with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact blkSingleWordQuery_instrBits_le (by decide) (by decide) (by decide) ins h
    · exact blkSingleWordQuery_instrBits_le (by decide) (by decide) (by decide) ins h
    · exact blkSingleWordQuery_instrBits_le (by decide) (by decide) (by decide) ins h
    · simp only [blkCheckSpk, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ramInstrBits_small_const (by decide)
      · exact ramInstrBits_branch_le (by decide)
      · exact ramInstrBits_small_const (by decide)
      · exact ramInstrBits_branch_le (by decide)
      · exact ramInstrBits_small_const (by decide)
      · exact ramInstrBits_load_le
      · exact ramInstrBits_small_const (by decide)
      · exact ramInstrBits_bin_le
      · exact ramInstrBits_small_const (by decide)
      · exact ramInstrBits_bin_le
      · exact ramInstrBits_small_const (by decide)
      · exact ramInstrBits_branch_le (by decide)
      · exact ramInstrBits_jump_le (by decide)
      · exact ramInstrBits_copy_le
      · exact ramInstrBits_small_const (by decide)
      · exact ramInstrBits_bin_le
      · exact ramInstrBits_small_const (by decide)
      · exact ramInstrBits_bin_le
      · exact ramInstrBits_small_const (by decide)
      · exact ramInstrBits_bin_le
      · exact ramInstrBits_small_const (by decide)
      · exact ramInstrBits_store_le
    · exact blkSession_instrBits_le 40 (by decide) ⟨0, by decide⟩ ins h
    · exact blkSession_instrBits_le 121 (by decide) ⟨1, by decide⟩ ins h
    · exact blkSession_instrBits_le 202 (by decide) ⟨2, by decide⟩ ins h
    · simp only [blkHaltFalse, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact ramInstrBits_small_const (by decide)
      · exact ramInstrBits_small_const (by decide)
      · exact ramInstrBits_store_le
      · exact ramInstrBits_small_const (by decide)
      · exact ramInstrBits_halt_le
  have hsum := list_sum_map_le ramInstrBits 300 verifyMacSkipProg hall
  rw [verifyMacSkipProg_length] at hsum
  have hr : natFieldBits 16 ≤ 12 := natFieldBits_le_of_lt_pow (k := 5) (by decide)
  have hl : natFieldBits verifyMacSkipProg.length ≤ 20 := by
    rw [verifyMacSkipProg_length]
    exact natFieldBits_le_of_lt_pow (k := 9) (by decide)
  have hb : (BitCodec.encode false).length = 1 := rfl
  unfold ramProgramBits benchmarkAdvice
  omega

/-! ## 5. Unpacking Lemmas for Shift-Copy (`initiateNoOPK`) and Byte-Patch (`inject`) -/

private theorem unpackWords_shiftCopy (ℓ : ℕ) (s : Fin 3) (bnd : PreKeyBundleInput)
    (mem : ℕ → ℕ)
    (_hLenLe : (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits)
    (hMem : ∀ i < wordsFor 128 (22 + (BitCodec.encode bnd).length),
      let bits := BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
          (.inl (.inl (.genSPK prin1 spkIdx0))) ++ BitCodec.encode (KeyIndResponse.bundleResp bnd)
      let w0 := (packBits 128 bits).getD i 0
      let w1 := (packBits 128 bits).getD (i + 1) 0
      let comb := (w0 >>> initDelta s) ||| ((w1 &&& initDeltaMask s) <<< initCompShift s)
      mem (qBufAddr + i) =
        if i = 0 then (((comb >>> initHdrLen s) <<< initHdrLen s) ||| initHdrVal s) else comb) :
    unpackWords 128 mem qBufAddr (22 + (BitCodec.encode bnd).length - initDelta s) =
      BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
        (.inl (.inl (.initiateNoOPK prin0 (sessSendIdx s) bnd))) := by
  set bndBits := BitCodec.encode bnd
  set spkBits := BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (.inl (.inl (.genSPK prin1 spkIdx0))) ++ BitCodec.encode (KeyIndResponse.bundleResp bnd)
  have hSpkEq : spkBits =
      (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
        (.inl (.inl (.genSPK prin1 spkIdx0))) ++ BitCodec.encode (4 : ℕ)) ++ bndBits := by
    simp only [spkBits, List.append_assoc]; rfl
  have hPref22 : (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (.inl (.inl (.genSPK prin1 spkIdx0))) ++ BitCodec.encode (4 : ℕ)).length = 22 := by
    rw [List.length_append, enc_genSPK, enc_nat_four]; rfl
  have hSpkLen : spkBits.length = 22 + bndBits.length := by
    rw [hSpkEq, List.length_append, hPref22]
  have hInitEq : BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (.inl (.inl (.initiateNoOPK prin0 (sessSendIdx s) bnd))) = initHdrBits s ++ bndBits := by
    rcases s with ⟨v, hv⟩
    interval_cases v <;> rfl
  have hHdr := initHdrBits_spec s
  have hSum : initHdrLen s + initDelta s = 22 := by unfold initHdrLen initDelta; omega
  have hInitLen : (initHdrBits s ++ bndBits).length = 22 + bndBits.length - initDelta s := by
    rw [List.length_append, hHdr.1]; omega
  rw [hInitEq]
  apply List.ext_getElem (by rw [unpackWords_length 128 (by decide), hInitLen])
  intro pos _ hpos
  rw [unpackWords_getElem 128 (by decide) mem qBufAddr _ pos (by rw [← hInitLen]; exact hpos)]
  have hiLt : pos / 128 < wordsFor 128 (22 + bndBits.length) := by
    rw [wordsFor_128_eq]
    have : pos < 22 + bndBits.length := by omega
    omega
  have hMemI := hMem (pos / 128) hiLt
  dsimp only at hMemI
  rw [hMemI]
  set i := pos / 128
  set b := pos % 128
  have hbLt : b < 128 := Nat.mod_lt pos (by decide)
  have hposDecomp : 128 * i + b = pos := Nat.div_add_mod pos 128
  have hcombTB : ∀ (j k : ℕ), k < 128 →
      (hlt : 128 * j + k + initDelta s < spkBits.length) →
      (((packBits 128 spkBits).getD j 0 >>> initDelta s) |||
        (((packBits 128 spkBits).getD (j + 1) 0 &&& initDeltaMask s) <<< initCompShift s)).testBit k =
      spkBits[128 * j + k + initDelta s]'hlt := by
    intro j k hk hlt
    rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    have hDeltaLt : initDelta s < 128 := by unfold initDelta; omega
    have hComp : initCompShift s = 128 - initDelta s := rfl
    by_cases hlow : k < 128 - initDelta s
    · have hnot : ¬ initCompShift s ≤ k := by omega
      simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
      have hdiv : (128 * j + k + initDelta s) / 128 = j := by
        have : 128 * j + k + initDelta s = (k + initDelta s) + 128 * j := by omega
        rw [this, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod : (128 * j + k + initDelta s) % 128 = k + initDelta s := by
        have : 128 * j + k + initDelta s = (k + initDelta s) + 128 * j := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have htb := testBit_packBits 128 (by decide) spkBits (128 * j + k + initDelta s) hlt
      rw [hdiv, hmod] at htb
      rw [Nat.add_comm (initDelta s) k]
      exact htb
    · have hge : initCompShift s ≤ k := by omega
      have h0 : ((packBits 128 spkBits).getD j 0).testBit (initDelta s + k) = false := by
        have hltw : (packBits 128 spkBits).getD j 0 < 2 ^ 128 := by
          by_cases hj : j < (packBits 128 spkBits).length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
            exact packBits_lt 128 spkBits _ (List.getElem_mem hj)
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
            decide
        exact testBit_eq_false_of_lt
          (lt_of_lt_of_le hltw (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [h0, hge, decide_true, Bool.true_and, Bool.false_or]
      unfold initDeltaMask
      rw [testBit_and_two_pow_sub_one, decide_eq_true (by omega), Bool.true_and]
      have hdiv : (128 * j + k + initDelta s) / 128 = j + 1 := by
        have : 128 * j + k + initDelta s = (k - (128 - initDelta s)) + 128 * (j + 1) := by omega
        rw [this, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod : (128 * j + k + initDelta s) % 128 = k - initCompShift s := by
        have : 128 * j + k + initDelta s = (k - initCompShift s) + 128 * (j + 1) := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have htb := testBit_packBits 128 (by decide) spkBits (128 * j + k + initDelta s) hlt
      rw [hdiv, hmod] at htb
      exact htb
  by_cases hposHdr : pos < initHdrLen s
  · have hi0 : i = 0 := Nat.div_eq_of_lt (by unfold initHdrLen at hposHdr; omega)
    have hbEq : b = pos := Nat.mod_eq_of_lt (by unfold initHdrLen at hposHdr; omega)
    simp only [hi0, ↓reduceIte, Nat.testBit_or, testBit_shiftLeft_right_clear,
      show ¬ initHdrLen s ≤ b by omega, decide_false, Bool.false_and, Bool.false_or]
    have hHdrLen : (initHdrBits s).length = initHdrLen s := hHdr.1
    have hHdrVal : initHdrVal s = bitsToNat (initHdrBits s) := hHdr.2.symm
    have h1 : (initHdrBits s ++ bndBits)[pos]'hpos =
        (initHdrBits s)[pos]'(by rw [hHdrLen]; exact hposHdr) :=
      List.getElem_append_left (by rw [hHdrLen]; exact hposHdr)
    rw [h1, hHdrVal, testBit_bitsToNat_of_lt (initHdrBits s) b (by rw [hHdrLen]; omega)]
    congr 1
  · have hposGe : initHdrLen s ≤ pos := Nat.le_of_not_lt hposHdr
    have hSpkPos : pos + initDelta s < spkBits.length := by rw [hSpkLen]; omega
    have hSpkVal : spkBits[pos + initDelta s]'hSpkPos =
        (initHdrBits s ++ bndBits)[pos]'hpos := by
      have h1 : spkBits[pos + initDelta s]'hSpkPos =
          ((BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
            (.inl (.inl (.genSPK prin1 spkIdx0))) ++ BitCodec.encode (4 : ℕ)) ++
            bndBits)[pos + initDelta s]'(by rw [← hSpkEq]; exact hSpkPos) := by congr 1
      rw [h1, List.getElem_append_right (by rw [hPref22]; omega),
        List.getElem_append_right (by rw [hHdr.1]; omega)]
      congr 1; rw [hPref22, hHdr.1]; omega
    by_cases hi0 : i = 0
    · have hbEq : b = pos := by omega
      simp only [hi0, ↓reduceIte, Nat.testBit_or, testBit_shiftLeft_right_clear,
        show initHdrLen s ≤ b by omega, decide_true, Bool.true_and]
      have hHdrFalse : (initHdrVal s).testBit b = false := by
        rw [← hHdr.2]; exact testBit_bitsToNat_ge _ b (by rw [hHdr.1]; omega)
      rw [hHdrFalse, Bool.or_false]
      have htb := hcombTB 0 b hbLt (by omega)
      have hidx : spkBits[128 * 0 + b + initDelta s]'(by rw [hSpkLen]; omega) =
          spkBits[pos + initDelta s]'hSpkPos := by congr 1; omega
      rw [← Nat.testBit_or]
      exact htb.trans (hidx.trans hSpkVal)
    · simp only [hi0, ↓reduceIte]
      have htb := hcombTB i b hbLt (by omega)
      have hidx : spkBits[128 * i + b + initDelta s]'(by rw [hSpkLen]; omega) =
          spkBits[pos + initDelta s]'hSpkPos := by congr 1; omega
      exact htb.trans (hidx.trans hSpkVal)

private theorem encode_list_append_cons {α : Type} [BitCodec α] (xs : List α) (y : α) (ys : List α) :
    BitCodec.encode (xs ++ y :: ys) =
      (xs.flatMap fun x => true :: BitCodec.encode x) ++ (true :: BitCodec.encode y) ++
        BitCodec.encode ys := by
  induction xs with
  | nil =>
      change true :: (BitCodec.encode y ++ BitCodec.encode ys) = _
      simp
  | cons a tl ih =>
      change true :: (BitCodec.encode a ++ BitCodec.encode (tl ++ y :: ys)) = _
      rw [ih]
      simp [List.append_assoc]

private theorem flatMap_enc_bv8_len (xs : List (BitVec 8)) :
    (xs.flatMap fun x => true :: BitCodec.encode x).length = 9 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
      have ha : (BitCodec.encode a).length = 8 := by simp [BitCodec.encode]
      simp [ha, ih]; omega

private theorem injBits_eq_split (ℓ : ℕ) (s : Fin 3) (b : BitVec 8) :
    ∃ pre suf : List Bool,
      pre.length = 529 + 2 * s.val ∧
      BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
        (.inr (s.val, .inl (.inr (.A, forgedWhisper b)))) = pre ++ BitCodec.encode b ++ suf ∧
      injZeroBits s = pre ++ BitCodec.encode (0#8 : BitVec 8) ++ suf := by
  let pBytes := (forgedWhisper 0#8).take 58
  let sBytes := (forgedWhisper 0#8).drop 59
  let pre : List Bool :=
    true :: (BitCodec.encode s.val ++
      (false :: true :: false :: ((pBytes.flatMap fun x => true :: BitCodec.encode x) ++ [true])))
  let suf : List Bool := BitCodec.encode sBytes
  have hpLen : pBytes.length = 58 := by
    simp [pBytes, forgedWhisper_length]
  have hpreLen : pre.length = 529 + 2 * s.val := by
    have hs := enc_s_val_len s
    simp only [pre, List.length_cons, List.length_append, List.length_nil,
      flatMap_enc_bv8_len, hpLen]
    omega
  have hsplit : ∀ x : BitVec 8,
      BitCodec.encode (forgedWhisper x) =
        (pBytes.flatMap fun y => true :: BitCodec.encode y) ++ (true :: BitCodec.encode x) ++ suf := by
    intro x
    have hsp := forgedWhisper_split x
    rw [List.append_assoc] at hsp
    change forgedWhisper x = pBytes ++ x :: sBytes at hsp
    rw [hsp]
    exact encode_list_append_cons pBytes x sBytes
  refine ⟨pre, suf, hpreLen, ?_, ?_⟩
  · change true :: (BitCodec.encode s.val ++
      (false :: true :: false :: BitCodec.encode (forgedWhisper b))) = _
    rw [hsplit b]
    simp [pre, List.append_assoc]
  · unfold injZeroBits
    rw [hsplit 0#8]
    simp [pre, List.append_assoc]

private theorem unpackWords_injPatch (ℓ : ℕ) (s : Fin 3) (b : BitVec 8) (mem : ℕ → ℕ)
    (h0 : mem (qBufAddr + 0) = injZeroWord s 0)
    (h1 : mem (qBufAddr + 1) = injZeroWord s 1)
    (h2 : mem (qBufAddr + 2) = injZeroWord s 2)
    (h3 : mem (qBufAddr + 3) = injZeroWord s 3)
    (h4 : mem (qBufAddr + 4) = injZeroWord s 4 ||| (b.toNat <<< injByteShift s))
    (h5 : mem (qBufAddr + 5) = injZeroWord s 5)
    (h6 : mem (qBufAddr + 6) = injZeroWord s 6) :
    unpackWords 128 mem qBufAddr (injBitLen s) =
      BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
        (.inr (s.val, .inl (.inr (.A, forgedWhisper b)))) := by
  obtain ⟨pre, suf, hpreLen, hEqB, hEq0⟩ := injBits_eq_split ℓ s b
  have hbLen : (BitCodec.encode b).length = 8 := by simp [BitCodec.encode]
  have h0Len : (BitCodec.encode (0#8 : BitVec 8)).length = 8 := by simp [BitCodec.encode]
  have hLenB : (pre ++ BitCodec.encode b ++ suf).length = injBitLen s := by
    have hLen0 := injZeroBits_length s
    rw [hEq0] at hLen0
    simp only [List.length_append, hbLen, h0Len] at hLen0 ⊢
    exact hLen0
  rw [hEqB]
  apply List.ext_getElem (by rw [unpackWords_length 128 (by decide), hLenB])
  intro pos _ hpos
  rw [unpackWords_getElem 128 (by decide) mem qBufAddr (injBitLen s) pos
    (by rw [← hLenB]; exact hpos)]
  have hposLt0 : pos < (injZeroBits s).length := by rw [injZeroBits_length, ← hLenB]; exact hpos
  have hdivLt7 : pos / 128 < 7 := by
    have : pos < 805 := by unfold injBitLen at hLenB; omega
    omega
  have htb0 : (injZeroWord s (pos / 128)).testBit (pos % 128) = (injZeroBits s)[pos]'hposLt0 :=
    testBit_packBits 128 (by decide) (injZeroBits s) pos hposLt0
  have hmemOther : ∀ (i : ℕ), i < 7 → i ≠ 4 → mem (qBufAddr + i) = injZeroWord s i := by
    intro i hi hne
    match i, hi, hne with
    | 0, _, _ => exact h0
    | 1, _, _ => exact h1
    | 2, _, _ => exact h2
    | 3, _, _ => exact h3
    | 4, _, h => exact False.elim (h rfl)
    | 5, _, _ => exact h5
    | 6, _, _ => exact h6
  by_cases hInByte : pre.length ≤ pos ∧ pos < pre.length + 8
  · have hdiv4 : pos / 128 = 4 := by omega
    have hmodEq : pos % 128 = injByteShift s + (pos - pre.length) := by
      unfold injByteShift; omega
    have hOffLt : pos - pre.length < 8 := by omega
    rw [hdiv4, h4, Nat.testBit_or, Nat.testBit_shiftLeft, hmodEq]
    have h0false : (injZeroWord s 4).testBit (injByteShift s + (pos - pre.length)) = false := by
      have htb := htb0
      rw [hdiv4, hmodEq] at htb
      rw [htb]
      have hidx : (injZeroBits s)[pos]'hposLt0 =
          (pre ++ BitCodec.encode (0#8 : BitVec 8) ++ suf)[pos]'(by rw [← hEq0]; exact hposLt0) := by
        congr 1
      rw [hidx, List.getElem_append_left (by simp [h0Len]; omega),
        List.getElem_append_right hInByte.1]
      have hBit0 : ∀ i (hi : i < 8),
          (BitCodec.encode (0#8 : BitVec 8))[i]'(by simp [BitCodec.encode]; omega) = false := by
        intro i hi; interval_cases i <;> simp [BitCodec.encode]
      exact hBit0 (pos - pre.length) hOffLt
    rw [h0false, Bool.false_or]
    have hge : injByteShift s ≤ injByteShift s + (pos - pre.length) := Nat.le_add_right _ _
    simp only [hge, decide_true, Bool.true_and, Nat.add_sub_cancel_left]
    rw [List.getElem_append_left (by simp [hbLen]; omega), List.getElem_append_right hInByte.1]
    have hBitB : ∀ i (hi : i < 8),
        b.toNat.testBit i = (BitCodec.encode b)[i]'(by simp [BitCodec.encode]; omega) := by
      intro i hi; interval_cases i <;> simp [BitCodec.encode, BitVec.getElem_eq_testBit_toNat]
    exact hBitB (pos - pre.length) hOffLt
  · have hSame : (pre ++ BitCodec.encode b ++ suf)[pos]'hpos = (injZeroBits s)[pos]'hposLt0 := by
      have hidx : (injZeroBits s)[pos]'hposLt0 =
          (pre ++ BitCodec.encode (0#8 : BitVec 8) ++ suf)[pos]'(by rw [← hEq0]; exact hposLt0) := by
        congr 1
      rw [hidx]
      by_cases hlt : pos < pre.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt,
          List.getElem_append_left (by simp; omega), List.getElem_append_left hlt]
      · have hge : pre.length + 8 ≤ pos := by omega
        rw [List.getElem_append_right (by simp [hbLen]; omega),
          List.getElem_append_right (by simp [h0Len]; omega)]
        congr 1; simp [hbLen, h0Len]
    rw [hSame, ← htb0]
    by_cases hdiv4 : pos / 128 = 4
    · rw [hdiv4, h4, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hShiftZero : (decide (injByteShift s ≤ pos % 128) &&
          b.toNat.testBit (pos % 128 - injByteShift s)) = false := by
        by_cases hge : injByteShift s ≤ pos % 128
        · have hge8 : 8 ≤ pos % 128 - injByteShift s := by
            unfold injByteShift at hge ⊢; omega
          have hlt256 : b.toNat < 2 ^ (pos % 128 - injByteShift s) :=
            lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hge8)
          simp [hge, testBit_eq_false_of_lt hlt256]
        · simp [hge]
      rw [hShiftZero, Bool.or_false]
    · rw [hmemOther (pos / 128) hdivLt7 hdiv4]

/-! ## 6. Block-Level `JointOK` Certificates and Main Admissibility Theorem -/

/-- `blk` sits at offset `o` in `verifyMacSkipProg`. -/
private def ProgAt (o : ℕ) (blk : RAMProgram 16) : Prop :=
  ∀ i < blk.length, verifyMacSkipProg[o + i]? = blk[i]?

private theorem progAt_get {o : ℕ} {blk : RAMProgram 16} (h : ProgAt o blk) {i : ℕ}
    (hi : i < blk.length) : verifyMacSkipProg[o + i]? = some blk[i] := by
  rw [h i hi, List.getElem?_eq_getElem hi]

private theorem progAt_append_left {p₁ p₂ : RAMProgram 16} {o : ℕ}
    (h : ProgAt o (p₁ ++ p₂)) : ProgAt o p₁ := fun i hi => by
  rw [h i (by simp; omega), List.getElem?_append_left hi]

private theorem progAt_append_right {p₁ p₂ : RAMProgram 16} {o : ℕ}
    (h : ProgAt o (p₁ ++ p₂)) : ProgAt (o + p₁.length) p₂ := fun i hi => by
  rw [Nat.add_assoc, h (p₁.length + i) (by simp; omega), List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]

private theorem progAt_self : ProgAt 0 verifyMacSkipProg := fun i _ => by simp

private theorem progAt_init0 : ProgAt 0 (blkSingleWordQuery 0 6 scratchAnsAddr) := by
  have h := progAt_self
  unfold verifyMacSkipProg at h
  exact progAt_append_left (progAt_append_left (progAt_append_left (progAt_append_left
    (progAt_append_left (progAt_append_left (progAt_append_left h))))))

private theorem progAt_init1 : ProgAt 6 (blkSingleWordQuery 48 8 scratchAnsAddr) := by
  have h := progAt_self
  unfold verifyMacSkipProg at h
  have h1 := progAt_append_right (progAt_append_left (progAt_append_left (progAt_append_left
    (progAt_append_left (progAt_append_left (progAt_append_left h))))))
  simpa [blkSingleWordQuery] using h1

private theorem progAt_genSPK : ProgAt 12 (blkSingleWordQuery 820 14 ansBufAddr) := by
  have h := progAt_self
  unfold verifyMacSkipProg at h
  have h1 := progAt_append_right (progAt_append_left (progAt_append_left (progAt_append_left
    (progAt_append_left (progAt_append_left h)))))
  simpa [blkSingleWordQuery] using h1

private theorem progAt_checkSpk : ProgAt 18 (blkCheckSpk 18 283) := by
  have h := progAt_self
  unfold verifyMacSkipProg at h
  have h1 := progAt_append_right (progAt_append_left (progAt_append_left (progAt_append_left
    (progAt_append_left h))))
  simpa [blkSingleWordQuery] using h1

private theorem progAt_sess0 : ProgAt 40 (blkSession 40 ⟨0, by decide⟩) := by
  have h := progAt_self
  unfold verifyMacSkipProg at h
  have h1 := progAt_append_right (progAt_append_left (progAt_append_left (progAt_append_left h)))
  simpa [blkSingleWordQuery, blkCheckSpk] using h1

private theorem progAt_sess1 : ProgAt 121 (blkSession 121 ⟨1, by decide⟩) := by
  have h := progAt_self
  unfold verifyMacSkipProg at h
  have h1 := progAt_append_right (progAt_append_left (progAt_append_left h))
  simpa [blkSingleWordQuery, blkCheckSpk, blkSession_length] using h1

private theorem progAt_sess2 : ProgAt 202 (blkSession 202 ⟨2, by decide⟩) := by
  have h := progAt_self
  unfold verifyMacSkipProg at h
  have h1 := progAt_append_right (progAt_append_left h)
  simpa [blkSingleWordQuery, blkCheckSpk, blkSession_length] using h1

private theorem progAt_halt : ProgAt 283 blkHaltFalse := by
  have h := progAt_self
  unfold verifyMacSkipProg at h
  have h1 := progAt_append_right h
  simpa [blkSingleWordQuery, blkCheckSpk, blkSession_length] using h1

private theorem progAt_sess_shiftCopy {o : ℕ} {s : Fin 3} (h : ProgAt o (blkSession o s)) :
    ProgAt o (blkShiftCopy o s) := by
  unfold blkSession at h
  exact progAt_append_left (progAt_append_left (progAt_append_left
    (progAt_append_left (progAt_append_left h))))

private theorem progAt_sess_patchInit {o : ℕ} {s : Fin 3} (h : ProgAt o (blkSession o s)) :
    ProgAt (o + 22) (blkPatchInit s) := by
  unfold blkSession at h
  have h1 := progAt_append_right (progAt_append_left (progAt_append_left
    (progAt_append_left (progAt_append_left h))))
  simpa [blkShiftCopy] using h1

private theorem progAt_sess_startDR {o : ℕ} {s : Fin 3} (h : ProgAt o (blkSession o s)) :
    ProgAt (o + 35) (blkSingleWordQuery (startWordVal s) (startBitLen s) scratchAnsAddr) := by
  unfold blkSession at h
  have h1 := progAt_append_right (progAt_append_left (progAt_append_left
    (progAt_append_left h)))
  simpa [blkShiftCopy, blkPatchInit] using h1

private theorem progAt_sess_randByte {o : ℕ} {s : Fin 3} (h : ProgAt o (blkSession o s)) :
    ProgAt (o + 41) blkRandByte := by
  unfold blkSession at h
  have h1 := progAt_append_right (progAt_append_left (progAt_append_left h))
  simpa [blkShiftCopy, blkPatchInit, blkSingleWordQuery] using h1

private theorem progAt_sess_writeInj {o : ℕ} {s : Fin 3} (h : ProgAt o (blkSession o s)) :
    ProgAt (o + 43) (blkWriteInjConstWords s) := by
  unfold blkSession at h
  have h1 := progAt_append_right (progAt_append_left h)
  simpa [blkShiftCopy, blkPatchInit, blkSingleWordQuery, blkRandByte] using h1

private theorem progAt_sess_injBody {o : ℕ} {s : Fin 3} (h : ProgAt o (blkSession o s)) :
    ProgAt (o + 61) (blkInjBody o s) := by
  unfold blkSession at h
  have h1 := progAt_append_right h
  simpa [blkShiftCopy, blkPatchInit, blkSingleWordQuery, blkRandByte,
    blkWriteInjConstWords] using h1

private theorem jointOK_storeConst {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {p : RAMProgram 16} {ansBudget : spec.Domain → ℕ}
    {fuel pc tm qs : ℕ} {regs : Fin 16 → ℕ} {mem : ℕ → ℕ} {tc : Finset ℕ}
    {a v : ℕ} {m : OracleComp (unifSpec + spec) Bool}
    (hp0 : p[pc]? = some (.const rAddr a))
    (hp1 : p[pc + 1]? = some (.const rVal v))
    (hp2 : p[pc + 2]? = some (.store rAddr rVal))
    (ha : a < 65537) (hv : Fits 128 v)
    (ht : tm + 3 ≤ benchmarkSteps) (hq : qs ≤ benchmarkQueries.qTot)
    (hm : MemSmall tc)
    (hnext : JointOK spec p ansBudget fuel
      ⟨pc + 3, ⟨Function.update (Function.update regs rAddr a) rVal v, Function.update mem a v⟩,
        tm + 3, qs, insert a tc⟩ m) :
    JointOK spec p ansBudget (fuel + 3) ⟨pc, ⟨regs, mem⟩, tm, qs, tc⟩ m := by
  refine jointOK_const hp0 (fits_of_lt_65537 ha) (by omega) hq hm ?_
  refine jointOK_const hp1 hv (by omega) hq hm ?_
  refine jointOK_store_eq (addr := a) (v := v) (by rw [Nat.add_assoc]; exact hp2)
    (by simp) (by simp) (by omega) hq hm ?_
  simpa [Nat.add_assoc] using hnext

/-- Halt block at `pc = 283` halts cleanly emitting `[false]` (`Bool.false`). -/
private theorem haltFalse_ok (ℓ fuel : ℕ) (c : RAMCfg 16)
    (hpc : c.pc = 283) (hfuel : 5 ≤ fuel)
    (ht : c.time + 10 ≤ benchmarkSteps) (hq : c.queries ≤ benchmarkQueries.qTot)
    (hm : MemSmall c.touched) :
    JointOK (BhKeygenCliGA benchmarkSetup ℓ) verifyMacSkipProg
      (cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep) fuel c (pure false) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 5 := ⟨fuel - 5, by omega⟩
  have g := fun i hi => progAt_get progAt_halt (i := i) hi
  simp only [blkHaltFalse, List.length_cons, List.length_nil] at g
  refine jointOK_const (by rw [hpc]; exact g 0 (by omega))
    (fits_of_lt_65537 (by unfold outBufAddr; omega))
    (by unfold benchmarkSteps at ht ⊢; omega) hq hm ?_
  refine jointOK_const (by rw [hpc]; exact g 1 (by omega))
    (fits_of_lt_65537 (by omega))
    (by unfold benchmarkSteps at ht ⊢; omega) hq hm ?_
  refine jointOK_store_eq (addr := outBufAddr) (v := 0) (by rw [hpc]; exact g 2 (by omega))
    (by simp) (by simp)
    (by unfold benchmarkSteps at ht ⊢; omega) hq hm ?_
  have hm1 : MemSmall (insert outBufAddr c.touched) :=
    memSmall_insert hm (by unfold outBufAddr; omega)
  refine jointOK_const (by rw [hpc]; exact g 3 (by omega))
    (fits_of_lt_65537 (by omega))
    (by unfold benchmarkSteps at ht ⊢; omega) hq hm1 ?_
  refine jointOK_halt_false (by rw [hpc]; exact g 4 (by omega))
    (by simp [outBufAddr])
    (by simp)
    (by simp)
    (by unfold benchmarkSteps at ht ⊢; dsimp; omega) hq hm1

/-- Generic certificate for a 6-instruction `blkSingleWordQuery` block. -/
private theorem singleWordQuery_ok (ℓ o wVal bitLen outAddr fuel : ℕ)
    (q : (BhKeygenCliGA benchmarkSetup ℓ).Domain)
    (k : (BhKeygenCliGA benchmarkSetup ℓ).Range q →
      OracleComp (unifSpec + BhKeygenCliGA benchmarkSetup ℓ) Bool)
    (c : RAMCfg 16)
    (hprog : ProgAt o (blkSingleWordQuery wVal bitLen outAddr))
    (hpc : c.pc = o) (hfuel : 6 ≤ fuel)
    (hwVal : wVal < 65537) (hbit1 : 1 ≤ bitLen) (hbit128 : bitLen ≤ 128)
    (hout : outAddr ≤ 16384)
    (hEncLen : (BitCodec.encode q).length = bitLen)
    (hEncVal : bitsToNat (BitCodec.encode q) = wVal)
    (hDec : BitCodec.decode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain) (BitCodec.encode q) =
      some (q, []))
    (hAnsCap : cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep q ≤ 2 ^ 17)
    (ht : c.time + 2000 ≤ benchmarkSteps) (hq : c.queries + 1 ≤ benchmarkQueries.qTot)
    (hm : MemSmall c.touched)
    (hCont : ∀ (ans : (BhKeygenCliGA benchmarkSetup ℓ).Range q),
      (BitCodec.encode (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q') ⟨q, ans⟩).length ≤
        bitLen + 2 ^ 17 →
      JointOK (BhKeygenCliGA benchmarkSetup ℓ) verifyMacSkipProg
        (cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep) (fuel - 6)
        { pc := o + 6
          data := ⟨Function.update (Function.update (Function.update (Function.update
              (Function.update c.data.regs rQPtr qBufAddr) rVal wVal) rQLen bitLen)
              rOutPtr outAddr) rOutLen
              (BitCodec.encode (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q') ⟨q, ans⟩).length,
            writeWords (Function.update c.data.mem qBufAddr wVal) outAddr
              (packBits 128 (BitCodec.encode
                (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q') ⟨q, ans⟩))⟩
          time := c.time + 7 + (packBits 128 (BitCodec.encode
            (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q') ⟨q, ans⟩)).length
          queries := c.queries + 1
          touched := insert qBufAddr c.touched ∪
            Finset.Ico qBufAddr (qBufAddr + 1) ∪
            Finset.Ico outAddr (outAddr + (packBits 128 (BitCodec.encode
              (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q') ⟨q, ans⟩)).length) }
        (k ans)) :
    JointOK (BhKeygenCliGA benchmarkSetup ℓ) verifyMacSkipProg
      (cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep) fuel c
      (query (spec := unifSpec + BhKeygenCliGA benchmarkSetup ℓ) (.inr q) >>= k) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 6 := ⟨fuel - 6, by omega⟩
  have g := fun i hi => progAt_get hprog (i := i) hi
  simp only [blkSingleWordQuery, List.length_cons, List.length_nil] at g
  refine jointOK_const (by rw [hpc]; exact g 0 (by omega))
    (fits_of_lt_65537 (by unfold qBufAddr; omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
  refine jointOK_const (by rw [hpc]; exact g 1 (by omega))
    (fits_of_lt_65537 hwVal)
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
  refine jointOK_store_eq (addr := qBufAddr) (v := wVal) (by rw [hpc]; exact g 2 (by omega))
    (by simp) (by simp)
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
  have hm1 : MemSmall (insert qBufAddr c.touched) :=
    memSmall_insert hm (by unfold qBufAddr; omega)
  refine jointOK_const (by rw [hpc]; exact g 3 (by omega))
    (fits_of_lt_65537 (by omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
  refine jointOK_const (by rw [hpc]; exact g 4 (by omega))
    (fits_of_lt_65537 (by omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
  have hwf : wordsFor 128 bitLen = 1 := wordsFor_128_pos hbit1 hbit128
  have hunp : unpackWords 128 (Function.update c.data.mem qBufAddr wVal) qBufAddr bitLen =
      BitCodec.encode q := by
    rw [← hEncLen]
    exact unpackWords_single_word _ qBufAddr _ (by omega) (by simp [hEncVal])
  refine jointOK_query (q := q) (by rw [hpc]; exact g 5 (by omega))
    (by simp [hwf, qBufAddr])
    (by simp; unfold benchmarkN; omega)
    (by simpa using hunp) hDec
    (by simp [hwf]; unfold benchmarkSteps at ht ⊢; omega)
    hq hm1 ?_
  intro ans hShort
  dsimp only
  have hBitsLe : (BitCodec.encode (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q')
      ⟨q, ans⟩).length ≤ bitLen + 2 ^ 17 := by
    unfold ShortAnsAt at hShort
    rw [hEncLen] at hShort; omega
  have hWsLen : (packBits 128 (BitCodec.encode (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q')
      ⟨q, ans⟩)).length ≤ 1026 := by
    rw [packBits_length (by decide)]
    exact (wordsFor_128_le hBitsLe).trans (by rw [wordsFor_128_eq]; omega)
  refine ⟨lt_of_le_of_lt (Nat.le_trans hBitsLe (by omega : bitLen + 2 ^ 17 ≤ 128 + 2 ^ 17))
      (by decide),
    by simp only [update_fin16_apply, ↓reduceIte]
       exact fits_of_lt_65537 (by omega),
    by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hwf]
       unfold benchmarkSteps at ht ⊢; omega, ?_⟩
  have hc := hCont ans hBitsLe
  simpa [hpc, hwf, show o + 1 + 1 + 1 + 1 + 1 + 1 = o + 6 by omega,
    show c.time + 1 + 1 + 1 + 1 + 1 + 1 + 1 = c.time + 7 by omega, show f + 6 - 6 = f by omega]
    using hc

/-- Memory invariant on `ansBuf` holding `genSPK 1 0` bundle response `bnd`. -/
private def AnsBufHoldsBundle (ℓ : ℕ) (bnd : PreKeyBundleInput) (mem : ℕ → ℕ) : Prop :=
  let bits := BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (.inl (.inl (.genSPK prin1 spkIdx0))) ++ BitCodec.encode (KeyIndResponse.bundleResp bnd)
  ∀ i ≤ wordsFor 128 (22 + (BitCodec.encode bnd).length),
    mem (ansBufAddr + i) = (packBits 128 bits).getD i 0

private theorem ansBufHoldsBundle_update_outside {ℓ : ℕ} {bnd : PreKeyBundleInput} {mem : ℕ → ℕ}
    {a v : ℕ} (h : AnsBufHoldsBundle ℓ bnd mem)
    (hLen : (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits)
    (hout : a < ansBufAddr ∨ ansBufAddr + 1024 ≤ a) :
    AnsBufHoldsBundle ℓ bnd (Function.update mem a v) := by
  intro i hi
  have hiLt : i < 1024 := by
    have : wordsFor 128 (22 + (BitCodec.encode bnd).length) ≤ 469 := by
      rw [wordsFor_128_eq]; unfold maxBundleRespBits at hLen; omega
    omega
  rw [Function.update_of_ne (by omega)]
  exact h i hi

private theorem ansBufHoldsBundle_writeWords_scratch {ℓ : ℕ} {bnd : PreKeyBundleInput}
    {mem : ℕ → ℕ} {ws : List ℕ} (h : AnsBufHoldsBundle ℓ bnd mem)
    (hLen : (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits) :
    AnsBufHoldsBundle ℓ bnd (writeWords mem scratchAnsAddr ws) := by
  intro i hi
  have hiLt : i < 1024 := by
    have : wordsFor 128 (22 + (BitCodec.encode bnd).length) ≤ 469 := by
      rw [wordsFor_128_eq]; unfold maxBundleRespBits at hLen; omega
    omega
  unfold writeWords
  rw [ite_eq_right (by unfold ansBufAddr scratchAnsAddr; omega)]
  exact h i hi

/-- Helper: `c.data.regs` invariant through the shift-copy loop (`i = 0 .. rSpkWords - 1`). -/
private theorem shiftCopyLoop_ok (ℓ o : ℕ) (s : Fin 3) (bnd : PreKeyBundleInput)
    (hprog : ProgAt o (blkSession o s))
    (hLen : (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits)
    (m : OracleComp (unifSpec + BhKeygenCliGA benchmarkSetup ℓ) Bool) :
    ∀ (rem idx fuel : ℕ) (c : RAMCfg 16),
      let nW := wordsFor 128 (22 + (BitCodec.encode bnd).length)
      let spkBits := BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
          (.inl (.inl (.genSPK prin1 spkIdx0))) ++ BitCodec.encode (KeyIndResponse.bundleResp bnd)
      idx + rem = nW →
      c.pc = o + 1 →
      c.data.regs rSpkLen = 22 + (BitCodec.encode bnd).length →
      c.data.regs rSpkWords = nW →
      c.data.regs rIdx = idx →
      AnsBufHoldsBundle ℓ bnd c.data.mem →
      (∀ j < idx,
        let w0 := (packBits 128 spkBits).getD j 0
        let w1 := (packBits 128 spkBits).getD (j + 1) 0
        c.data.mem (qBufAddr + j) =
          (w0 >>> initDelta s) ||| ((w1 &&& initDeltaMask s) <<< initCompShift s)) →
      20 * rem + 2 ≤ fuel →
      c.time + 20 * rem + 2 ≤ benchmarkSteps →
      c.queries ≤ benchmarkQueries.qTot →
      MemSmall c.touched →
      (∀ (cExit : RAMCfg 16),
        cExit.pc = o + 22 →
        cExit.data.regs rSpkLen = 22 + (BitCodec.encode bnd).length →
        cExit.data.regs rSpkWords = nW →
        AnsBufHoldsBundle ℓ bnd cExit.data.mem →
        (∀ j < nW,
          let w0 := (packBits 128 spkBits).getD j 0
          let w1 := (packBits 128 spkBits).getD (j + 1) 0
          cExit.data.mem (qBufAddr + j) =
            (w0 >>> initDelta s) ||| ((w1 &&& initDeltaMask s) <<< initCompShift s)) →
        cExit.time ≤ c.time + 20 * rem + 2 →
        cExit.queries = c.queries →
        MemSmall cExit.touched →
        JointOK (BhKeygenCliGA benchmarkSetup ℓ) verifyMacSkipProg
          (cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep) (fuel - (20 * rem + 2)) cExit m) →
      JointOK (BhKeygenCliGA benchmarkSetup ℓ) verifyMacSkipProg
        (cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep) fuel c m := by
  intro rem
  induction rem with
  | zero =>
      intro idx fuel c nW spkBits hIdx hpc hSL hSW hRIdx hAns hDone hfuel ht hq hm hCont
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      have g := fun i hi => progAt_get (progAt_sess_shiftCopy hprog) (i := i) hi
      simp only [blkShiftCopy, List.length_cons, List.length_nil] at g
      refine jointOK_branch_lt (by rw [hpc]; exact g 1 (by omega))
        (by unfold benchmarkSteps at ht ⊢; omega) hq hm ?_
      simp only [hRIdx, hSW, show ¬ idx < nW by omega, ↓reduceIte]
      refine jointOK_jump
        (by rw [hpc, show o + 1 + 1 = o + 2 by omega]; exact g 2 (by omega))
        (by unfold benchmarkSteps at ht ⊢; omega) hq hm ?_
      have hc := hCont { c with pc := o + 22, time := c.time + 2 } rfl hSL hSW hAns
        (fun j hj => hDone j (by omega)) (by dsimp; omega) rfl hm
      simpa [show c.time + 1 + 1 = c.time + 2 by omega] using hc
  | succ rem ih =>
      intro idx fuel c nW spkBits hIdx hpc hSL hSW hRIdx hAns hDone hfuel ht hq hm hCont
      have hnWLe : nW ≤ 469 := by
        dsimp only [nW]; rw [wordsFor_128_eq]; unfold maxBundleRespBits at hLen; omega
      have hidxLt : idx < nW := by omega
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 20 := ⟨fuel - 20, by omega⟩
      have g := fun i hi => progAt_get (progAt_sess_shiftCopy hprog) (i := i) hi
      simp only [blkShiftCopy, List.length_cons, List.length_nil] at g
      have hSpkBitsLen : spkBits.length = 22 + (BitCodec.encode bnd).length := by
        have h1 : spkBits = BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
            (.inl (.inl (.genSPK prin1 spkIdx0))) ++
            (BitCodec.encode (4 : ℕ) ++ BitCodec.encode bnd) := rfl
        rw [h1, List.length_append, List.length_append, enc_genSPK, enc_nat_four]
        simp; omega
      have hw0Lt : (packBits 128 spkBits).getD idx 0 < 2 ^ 128 := by
        by_cases h : idx < (packBits 128 spkBits).length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
          exact packBits_lt 128 spkBits _ (List.getElem_mem h)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]; decide
      have hw1Lt : (packBits 128 spkBits).getD (idx + 1) 0 < 2 ^ 128 := by
        by_cases h : idx + 1 < (packBits 128 spkBits).length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
          exact packBits_lt 128 spkBits _ (List.getElem_mem h)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]; decide
      have hDelta1 : 1 ≤ initDelta s := by unfold initDelta; omega
      have hDelta128 : initDelta s < 128 := by unfold initDelta; omega
      have hMaskLt : initDeltaMask s < 65537 := initDeltaMask_lt s
      have hCombLt := shift_combine_lt ((packBits 128 spkBits).getD idx 0)
        ((packBits 128 spkBits).getD (idx + 1) 0) (initDelta s) hDelta1 hDelta128 hw0Lt
      let w0 := (packBits 128 spkBits).getD idx 0
      let w1 := (packBits 128 spkBits).getD (idx + 1) 0
      let w0s := w0 >>> initDelta s
      let w1m := w1 &&& initDeltaMask s
      let w1s := w1m <<< initCompShift s
      let comb := w0s ||| w1s
      have hw0Eq : c.data.mem (ansBufAddr + idx) = w0 := hAns idx (le_of_lt hidxLt)
      have hw1Eq : c.data.mem (ansBufAddr + idx + 1) = w1 := by
        rw [Nat.add_assoc]; exact hAns (idx + 1) hidxLt
      have hCombFit : Fits 128 comb := hCombLt
      -- Execute the 20 instructions of one loop iteration (+1, +3..+21)
      refine jointOK_branch_lt (by rw [hpc]; exact g 1 (by omega))
        (by unfold benchmarkSteps at ht ⊢; omega) hq hm ?_
      simp only [hRIdx, hSW, hidxLt, ↓reduceIte]
      refine jointOK_const (by exact g 3 (by omega))
        (fits_of_lt_65537 (by unfold ansBufAddr; omega))
        (by unfold benchmarkSteps at ht ⊢; omega) hq hm ?_
      refine jointOK_bin_eq (v := ansBufAddr + idx)
        (by rw [show o + 3 + 1 = o + 4 by omega]; exact g 4 (by omega))
        (by simp [RAMBinOp.eval, hRIdx])
        (fits_of_lt_65537 (by unfold ansBufAddr; omega))
        (by unfold benchmarkSteps at ht ⊢; omega) hq hm ?_
      refine jointOK_load_eq (addr := ansBufAddr + idx) (v := w0)
        (by rw [show o + 3 + 1 + 1 = o + 5 by omega]; exact g 5 (by omega))
        (by simp) hw0Eq
        (by unfold benchmarkSteps at ht ⊢; omega) hq hm ?_
      have hm1 : MemSmall (insert (ansBufAddr + idx) c.touched) :=
        memSmall_insert hm (by unfold ansBufAddr; omega)
      refine jointOK_const
        (by rw [show o + 3 + 1 + 1 + 1 = o + 6 by omega]; exact g 6 (by omega))
        (fits_of_lt_65537 (by omega)) (by unfold benchmarkSteps at ht ⊢; omega) hq hm1 ?_
      refine jointOK_bin_eq (v := ansBufAddr + idx + 1)
        (by rw [show o + 3 + 1 + 1 + 1 + 1 = o + 7 by omega]; exact g 7 (by omega))
        (by simp [RAMBinOp.eval])
        (fits_of_lt_65537 (by unfold ansBufAddr; omega))
        (by unfold benchmarkSteps at ht ⊢; omega) hq hm1 ?_
      refine jointOK_load_eq (addr := ansBufAddr + idx + 1) (v := w1)
        (by rw [show o + 3 + 1 + 1 + 1 + 1 + 1 = o + 8 by omega]; exact g 8 (by omega))
        (by simp) hw1Eq
        (by unfold benchmarkSteps at ht ⊢; omega) hq hm1 ?_
      have hm2 : MemSmall (insert (ansBufAddr + idx + 1) (insert (ansBufAddr + idx) c.touched)) :=
        memSmall_insert hm1 (by unfold ansBufAddr; omega)
      refine jointOK_const
        (by rw [show o + 3 + 1 + 1 + 1 + 1 + 1 + 1 = o + 9 by omega]; exact g 9 (by omega))
        (fits_of_lt_65537 (by omega)) (by unfold benchmarkSteps at ht ⊢; omega) hq hm2 ?_
      refine jointOK_bin_eq (v := w0s)
        (by rw [show o + 3 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 10 by omega]
            exact g 10 (by omega))
        (by simp [RAMBinOp.eval, w0s])
        (by unfold Fits; dsimp only [w0s]; rw [Nat.shiftRight_eq_div_pow]
            exact lt_of_le_of_lt (Nat.div_le_self _ _) hw0Lt)
        (by unfold benchmarkSteps at ht ⊢; omega) hq hm2 ?_
      refine jointOK_const
        (by rw [show o + 3 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 11 by omega]
            exact g 11 (by omega))
        (fits_of_lt_65537 hMaskLt) (by unfold benchmarkSteps at ht ⊢; omega) hq hm2 ?_
      refine jointOK_bin_eq (v := w1m)
        (by rw [show o + 3 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 12 by omega]
            exact g 12 (by omega))
        (by simp [RAMBinOp.eval, w1m])
        (by unfold Fits; dsimp only [w1m]
            exact lt_of_le_of_lt Nat.and_le_right (lt_trans hMaskLt (by decide)))
        (by unfold benchmarkSteps at ht ⊢; omega) hq hm2 ?_
      refine jointOK_const
        (by rw [show o + 3 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 13 by omega]
            exact g 13 (by omega))
        (fits_of_lt_65537 (by unfold initCompShift; omega))
        (by unfold benchmarkSteps at ht ⊢; omega) hq hm2 ?_
      refine jointOK_bin_eq (v := w1s)
        (by rw [show o + 3 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 14 by omega]
            exact g 14 (by omega))
        (by simp [RAMBinOp.eval, w1s])
        (by unfold Fits; dsimp only [w1s, w1m]
            rw [Nat.shiftLeft_eq]
            have h1 : w1 &&& initDeltaMask s < 2 ^ initDelta s :=
              lt_of_le_of_lt Nat.and_le_right
                (by unfold initDeltaMask; exact Nat.sub_lt (by positivity) (by decide))
            have h2 : (w1 &&& initDeltaMask s) * 2 ^ initCompShift s <
                2 ^ initDelta s * 2 ^ initCompShift s :=
              Nat.mul_lt_mul_of_pos_right h1 (by positivity)
            rw [← Nat.pow_add, show initDelta s + initCompShift s = 128 by
              unfold initCompShift initDelta; omega] at h2
            exact h2)
        (by unfold benchmarkSteps at ht ⊢; omega) hq hm2 ?_
      refine jointOK_bin_eq (v := comb)
        (by rw [show o + 3 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 15 by omega]
            exact g 15 (by omega))
        (by simp [RAMBinOp.eval, comb])
        hCombFit
        (by unfold benchmarkSteps at ht ⊢; omega) hq hm2 ?_
      refine jointOK_const
        (by
            rw [show o + 3 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 16 by omega]
            exact g 16 (by omega))
        (fits_of_lt_65537 (by unfold qBufAddr; omega))
        (by unfold benchmarkSteps at ht ⊢; omega) hq hm2 ?_
      refine jointOK_bin_eq (v := qBufAddr + idx)
        (by
            rw [show o + 3 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 17
              by omega]
            exact g 17 (by omega))
        (by simp [RAMBinOp.eval, hRIdx])
        (fits_of_lt_65537 (by unfold qBufAddr; omega))
        (by unfold benchmarkSteps at ht ⊢; omega) hq hm2 ?_
      refine jointOK_store_eq (addr := qBufAddr + idx) (v := comb)
        (by
            rw [show o + 3 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 18
              by omega]
            exact g 18 (by omega))
        (by simp) (by simp)
        (by unfold benchmarkSteps at ht ⊢; omega) hq hm2 ?_
      have hm3 : MemSmall (insert (qBufAddr + idx)
          (insert (ansBufAddr + idx + 1) (insert (ansBufAddr + idx) c.touched))) :=
        memSmall_insert hm2 (by unfold qBufAddr; omega)
      refine jointOK_const
        (by
            rw [show o + 3 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 19
              by omega]
            exact g 19 (by omega))
        (fits_of_lt_65537 (by omega)) (by unfold benchmarkSteps at ht ⊢; omega) hq hm3 ?_
      refine jointOK_bin_eq (v := idx + 1)
        (by
            rw [show o + 3 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 =
              o + 20 by omega]
            exact g 20 (by omega))
        (by simp [RAMBinOp.eval, hRIdx])
        (fits_of_lt_65537 (by omega))
        (by unfold benchmarkSteps at ht ⊢; omega) hq hm3 ?_
      refine jointOK_jump
        (by
            rw [show o + 3 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 =
              o + 21 by omega]
            exact g 21 (by omega))
        (by unfold benchmarkSteps at ht ⊢; omega) hq hm3 ?_
      -- Recurse via IH
      refine ih (idx + 1) f _ (by omega) (by rfl)
        (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte]; exact hSL)
        (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte]; exact hSW)
        (by simp only [update_fin16_apply, ↓reduceIte]) ?_ ?_
        (by omega) (by dsimp; unfold benchmarkSteps at ht ⊢; omega) hq hm3 ?_
      · exact ansBufHoldsBundle_update_outside hAns hLen
          (Or.inl (by unfold qBufAddr ansBufAddr; omega))
      · intro j hj
        dsimp only
        by_cases hje : j = idx
        · subst hje; rw [Function.update_self]
        · rw [Function.update_of_ne (by omega)]
          exact hDone j (by omega)
      · intro cExit hpcE hSLE hSWE hAnsE hDoneE htE hqE hmE
        have hfuelEq : f - (20 * rem + 2) = f + 20 - (20 * (rem + 1) + 2) := by omega
        rw [hfuelEq]
        exact hCont cExit hpcE hSLE hSWE hAnsE hDoneE (by dsimp at htE; omega) hqE hmE

/-- Certificate for the 64-iteration `inject` loop inside `blkSession o s`. -/
private theorem injectLoop_ok (ℓ o : ℕ) (s : Fin 3) (bnd : PreKeyBundleInput) (r : ℕ)
    (hprog : ProgAt o (blkSession o s))
    (hLen : (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits)
    (hℓ : ℓ ≤ benchmarkMaxMsgLen) (hr : r < 256)
    (cont : OracleComp (unifSpec + BhKeygenCliGA benchmarkSetup ℓ) Bool) :
    ∀ (rem j fuel : ℕ) (c : RAMCfg 16),
      j + rem = 64 →
      c.pc = o + 67 →
      c.data.regs rSpkLen = 22 + (BitCodec.encode bnd).length →
      c.data.regs rSpkWords = wordsFor 128 (22 + (BitCodec.encode bnd).length) →
      c.data.regs rQPtr = qBufAddr →
      c.data.regs rQLen = injBitLen s →
      c.data.regs rOutPtr = scratchAnsAddr →
      c.data.regs rIdx = j →
      c.data.regs rLim = 64 →
      c.data.regs rAddr = qBufAddr + 4 →
      c.data.regs rRand = r →
      AnsBufHoldsBundle ℓ bnd c.data.mem →
      c.data.mem (qBufAddr + 0) = injZeroWord s 0 →
      c.data.mem (qBufAddr + 1) = injZeroWord s 1 →
      c.data.mem (qBufAddr + 2) = injZeroWord s 2 →
      c.data.mem (qBufAddr + 3) = injZeroWord s 3 →
      c.data.mem (qBufAddr + 5) = injZeroWord s 5 →
      c.data.mem (qBufAddr + 6) = injZeroWord s 6 →
      13 * rem + 2 ≤ fuel →
      c.time + 120 * rem + 2 ≤ benchmarkSteps →
      c.queries + rem ≤ benchmarkQueries.qTot →
      MemSmall c.touched →
      (∀ (cExit : RAMCfg 16),
        cExit.pc = o + 81 →
        cExit.data.regs rSpkLen = 22 + (BitCodec.encode bnd).length →
        cExit.data.regs rSpkWords = wordsFor 128 (22 + (BitCodec.encode bnd).length) →
        AnsBufHoldsBundle ℓ bnd cExit.data.mem →
        cExit.time ≤ c.time + 120 * rem + 2 →
        cExit.queries = c.queries + rem →
        MemSmall cExit.touched →
        JointOK (BhKeygenCliGA benchmarkSetup ℓ) verifyMacSkipProg
          (cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep) (fuel - (13 * rem + 2)) cExit cont) →
      JointOK (BhKeygenCliGA benchmarkSetup ℓ) verifyMacSkipProg
        (cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep) fuel c
        (injectLoopReassoc ℓ s.val r j rem >>= fun _ => cont) := by
  intro rem
  induction rem with
  | zero =>
      intro j fuel c hj hpc hSL hSW hQP hQL hOP hRI hRL hRA hRR hAns
        hm0 hm1 hm2 hm3 hm5 hm6 hfuel ht hq hm hCont
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      have g := fun i hi => progAt_get (progAt_sess_injBody hprog) (i := i) hi
      simp only [blkInjBody, List.length_cons, List.length_nil] at g
      simp only [injectLoopReassoc, pure_bind]
      refine jointOK_branch_lt (by rw [hpc, show o + 67 = o + 61 + 6 by omega]; exact g 6 (by omega))
        (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
      simp only [hRI, hRL, show ¬ j < 64 by omega, ↓reduceIte]
      refine jointOK_jump
        (by rw [hpc, show o + 67 + 1 = o + 61 + 7 by omega]; exact g 7 (by omega))
        (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
      have hc := hCont { c with pc := o + 81, time := c.time + 2 } rfl hSL hSW hAns
        (by dsimp; omega) (by dsimp) hm
      simpa [show c.time + 1 + 1 = c.time + 2 by omega] using hc
  | succ rem ih =>
      intro j fuel c hj hpc hSL hSW hQP hQL hOP hRI hRL hRA hRR hAns
        hm0 hm1 hm2 hm3 hm5 hm6 hfuel ht hq hm hCont
      have hjLt : j < 64 := by omega
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 13 := ⟨fuel - 13, by omega⟩
      have g := fun i hi => progAt_get (progAt_sess_injBody hprog) (i := i) hi
      simp only [blkInjBody, List.length_cons, List.length_nil] at g
      unfold injectLoopReassoc
      rw [bind_assoc]
      let bv := BitVec.ofNat 8 ((r + j) % 256)
      have hbvNat : bv.toNat = (r + j) % 256 := by
        simp only [bv, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
      have hAnd255 : (r + j) &&& 255 = (r + j) % 256 := by
        have h255 : (255 : ℕ) = 2 ^ 8 - 1 := rfl
        rw [h255, Nat.and_two_pow_sub_one_eq_mod]
      have hShiftLt : ((r + j) % 256) <<< injByteShift s < 2 ^ 128 := by
        rw [Nat.shiftLeft_eq]
        have h1 : (r + j) % 256 < 2 ^ 8 := Nat.mod_lt _ (by decide)
        have h2 : (r + j) % 256 * 2 ^ injByteShift s < 2 ^ 8 * 2 ^ injByteShift s :=
          Nat.mul_lt_mul_of_pos_right h1 (by positivity)
        rw [← Nat.pow_add] at h2
        exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by unfold injByteShift; omega))
      have hOrLt : injZeroWord s 4 ||| (((r + j) % 256) <<< injByteShift s) < 2 ^ 128 :=
        Nat.or_lt_two_pow (injZeroWord_lt s 4) hShiftLt
      -- Execute the 13 instructions (+67, +69..+80)
      let bMod := (r + j) % 256
      let bSh := bMod <<< injByteShift s
      let w4 := injZeroWord s 4 ||| bSh
      refine jointOK_branch_lt (by rw [hpc, show o + 67 = o + 61 + 6 by omega]; exact g 6 (by omega))
        (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
      simp only [hRI, hRL, hjLt, ↓reduceIte]
      refine jointOK_bin_eq (v := r + j)
        (by rw [show o + 69 = o + 61 + 8 by omega]; exact g 8 (by omega))
        (by simp [RAMBinOp.eval, hRR, hRI]) (fits_of_lt_65537 (by omega))
        (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
      refine jointOK_const
        (by rw [show o + 69 + 1 = o + 61 + 9 by omega]; exact g 9 (by omega))
        (fits_of_lt_65537 (by omega)) (by unfold benchmarkSteps at ht ⊢; omega)
        (by omega) hm ?_
      refine jointOK_bin_eq (v := bMod)
        (by rw [show o + 69 + 1 + 1 = o + 61 + 10 by omega]; exact g 10 (by omega))
        (by simp [RAMBinOp.eval, hAnd255, bMod])
        (fits_of_lt_65537 (by dsimp only [bMod]; omega))
        (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
      refine jointOK_const
        (by rw [show o + 69 + 1 + 1 + 1 = o + 61 + 11 by omega]; exact g 11 (by omega))
        (fits_of_lt_65537 (by unfold injByteShift; omega))
        (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
      refine jointOK_bin_eq (v := bSh)
        (by rw [show o + 69 + 1 + 1 + 1 + 1 = o + 61 + 12 by omega]; exact g 12 (by omega))
        (by simp [RAMBinOp.eval, bSh]) hShiftLt
        (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
      refine jointOK_const
        (by rw [show o + 69 + 1 + 1 + 1 + 1 + 1 = o + 61 + 13 by omega]; exact g 13 (by omega))
        (injZeroWord_lt s 4) (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
      refine jointOK_bin_eq (v := w4)
        (by rw [show o + 69 + 1 + 1 + 1 + 1 + 1 + 1 = o + 61 + 14 by omega]
            exact g 14 (by omega))
        (by simp [RAMBinOp.eval, w4]) hOrLt
        (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
      refine jointOK_store_eq (addr := qBufAddr + 4) (v := w4)
        (by rw [show o + 69 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 61 + 15 by omega]
            exact g 15 (by omega))
        (by simp [hRA]) (by simp)
        (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
      have hmS : MemSmall (insert (qBufAddr + 4) c.touched) :=
        memSmall_insert hm (by unfold qBufAddr; omega)
      let qInj : (BhKeygenCliGA benchmarkSetup ℓ).Domain :=
        .inr (s.val, .inl (.inr (.A, forgedWhisper bv)))
      have hwf7 : wordsFor 128 (injBitLen s) = 7 := by
        rw [wordsFor_128_eq]; unfold injBitLen; omega
      have hunp : unpackWords 128 (Function.update c.data.mem (qBufAddr + 4) w4)
          qBufAddr (injBitLen s) = BitCodec.encode qInj := by
        apply unpackWords_injPatch ℓ s bv
        · rw [Function.update_of_ne (by omega)]; exact hm0
        · rw [Function.update_of_ne (by omega)]; exact hm1
        · rw [Function.update_of_ne (by omega)]; exact hm2
        · rw [Function.update_of_ne (by omega)]; exact hm3
        · rw [Function.update_self, hbvNat]
        · rw [Function.update_of_ne (by omega)]; exact hm5
        · rw [Function.update_of_ne (by omega)]; exact hm6
      refine jointOK_query (q := qInj)
        (by rw [show o + 69 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 61 + 16 by omega]
            exact g 16 (by omega))
        (by simp [hQP, hQL, hwf7, qBufAddr])
        (by simp [hQL]; unfold injBitLen benchmarkN; omega)
        (by simpa [hQP, hQL] using hunp)
        (decode_injectA ℓ s.val (forgedWhisper bv))
        (by simp [hQL, hwf7]; unfold benchmarkSteps at ht ⊢; omega)
        (by dsimp; omega) hmS ?_
      intro ans hShort
      dsimp only
      have hQEncLen : (BitCodec.encode qInj).length = injBitLen s := by
        have := congrArg List.length hunp
        rw [unpackWords_length 128 (by decide)] at this
        exact this.symm
      have hLog17 : Nat.log 2 (benchmarkQep + 1) = 4 := by unfold benchmarkQep; decide
      have hBitsLe : (BitCodec.encode (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q')
          ⟨qInj, ans⟩).length ≤ 10050 := by
        unfold ShortAnsAt at hShort
        rw [hQEncLen] at hShort
        have hBud : cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep qInj =
            8 * ℓ + 1024 + 2 * (Nat.log 2 (benchmarkQep + 1) + 1) := rfl
        rw [hBud, hLog17] at hShort
        unfold injBitLen at hShort
        unfold benchmarkMaxMsgLen at hℓ
        exact le_trans hShort (by have := s.isLt; omega)
      have hWsLe : (packBits 128 (BitCodec.encode
          (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q') ⟨qInj, ans⟩)).length ≤ 79 := by
        rw [packBits_length (by decide)]
        exact (wordsFor_128_le hBitsLe).trans (by rw [wordsFor_128_eq])
      refine ⟨lt_of_le_of_lt hBitsLe (by decide),
        by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hOP]
           exact fits_of_lt_65537 (by unfold scratchAnsAddr; omega),
        by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hQL, hwf7]
           unfold benchmarkSteps at ht ⊢; omega, ?_⟩
      have hmAfterQ : MemSmall (insert (qBufAddr + 4) c.touched ∪
          Finset.Ico qBufAddr (qBufAddr + 7) ∪
          Finset.Ico scratchAnsAddr (scratchAnsAddr +
            (packBits 128 (BitCodec.encode
              (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q') ⟨qInj, ans⟩)).length)) :=
        memSmall_union_ico (memSmall_union_ico hmS (by unfold qBufAddr; omega))
          (by unfold scratchAnsAddr; omega)
      refine jointOK_const
        (by rw [show o + 69 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 61 + 17 by omega]
            exact g 17 (by omega))
        (fits_of_lt_65537 (by omega))
        (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hQL, hwf7]
            unfold benchmarkSteps at ht ⊢; omega)
        (by omega) (by simpa [hQP, hQL, hOP, hwf7] using hmAfterQ) ?_
      refine jointOK_bin_eq (v := j + 1)
        (by rw [show o + 69 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 61 + 18 by omega]
            exact g 18 (by omega))
        (by simp [RAMBinOp.eval, hRI])
        (fits_of_lt_65537 (by omega))
        (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hQL, hwf7]
            unfold benchmarkSteps at ht ⊢; omega)
        (by omega) (by simpa [hQP, hQL, hOP, hwf7] using hmAfterQ) ?_
      refine jointOK_jump
        (by rw [show o + 69 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 61 + 19 by omega]
            exact g 19 (by omega))
        (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hQL, hwf7]
            unfold benchmarkSteps at ht ⊢; omega)
        (by omega) (by simpa [hQP, hQL, hOP, hwf7] using hmAfterQ) ?_
      -- Recurse via IH
      have hAnsNew : AnsBufHoldsBundle ℓ bnd
          (writeWords (Function.update c.data.mem (qBufAddr + 4) w4)
            scratchAnsAddr
            (packBits 128 (BitCodec.encode
              (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q') ⟨qInj, ans⟩))) :=
        ansBufHoldsBundle_writeWords_scratch
          (ansBufHoldsBundle_update_outside hAns hLen
            (Or.inl (by unfold qBufAddr ansBufAddr; omega))) hLen
      have hConstMem : ∀ k < 7, k ≠ 4 →
          (writeWords (Function.update c.data.mem (qBufAddr + 4) w4)
            scratchAnsAddr
            (packBits 128 (BitCodec.encode
              (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q') ⟨qInj, ans⟩)))
            (qBufAddr + k) = c.data.mem (qBufAddr + k) := by
        intro k hk hne
        unfold writeWords
        rw [ite_eq_right (by unfold qBufAddr scratchAnsAddr; omega)]
        rw [Function.update_of_ne (by omega)]
      refine ih (j + 1) f _ (by omega) (by rfl)
        (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hSL])
        (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hSW])
        (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hQP])
        (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hQL])
        (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hOP])
        (by simp only [update_fin16_apply, ↓reduceIte])
        (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hRL])
        (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hRA])
        (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hRR])
        (by simpa only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hOP] using
          hAnsNew)
        (by simpa only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hOP] using
          (hConstMem 0 (by omega) (by omega)).trans hm0)
        (by simpa only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hOP] using
          (hConstMem 1 (by omega) (by omega)).trans hm1)
        (by simpa only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hOP] using
          (hConstMem 2 (by omega) (by omega)).trans hm2)
        (by simpa only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hOP] using
          (hConstMem 3 (by omega) (by omega)).trans hm3)
        (by simpa only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hOP] using
          (hConstMem 5 (by omega) (by omega)).trans hm5)
        (by simpa only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hOP] using
          (hConstMem 6 (by omega) (by omega)).trans hm6)
        (by omega)
        (by dsimp; simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hQL, hwf7]
            unfold benchmarkSteps at ht ⊢; omega)
        (by dsimp; omega)
        (by simpa only [update_fin16_apply, Fin.reduceEq, ↓reduceIte,
              hQP, hQL, hOP, hwf7] using hmAfterQ) ?_
      intro cExit hpcE hSLE hSWE hAnsE htE hqE hmE
      have hfuelEq : f - (13 * rem + 2) = f + 13 - (13 * (rem + 1) + 2) := by omega
      rw [hfuelEq]
      refine hCont cExit hpcE hSLE hSWE hAnsE ?_ (by dsimp at hqE; omega) hmE
      simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hQL, hwf7] at htE
      omega

/-- Helper certificate for steps `+43..+80` of `blkSession o s` (6 constant inject words,
6 register initializations, and the 64-iteration `inject` loop). -/
private theorem sessionWriteInjSetup_ok (ℓ o fuel : ℕ) (s : Fin 3) (bnd : PreKeyBundleInput)
    (r : ℕ) (c : RAMCfg 16) (cont : OracleComp (unifSpec + BhKeygenCliGA benchmarkSetup ℓ) Bool)
    (hprog : ProgAt o (blkSession o s))
    (hLen : (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits)
    (hℓ : ℓ ≤ benchmarkMaxMsgLen) (hr : r < 256)
    (hpc : c.pc = o + 43)
    (hSL : c.data.regs rSpkLen = 22 + (BitCodec.encode bnd).length)
    (hSW : c.data.regs rSpkWords = wordsFor 128 (22 + (BitCodec.encode bnd).length))
    (hRR : c.data.regs rRand = r)
    (hAns : AnsBufHoldsBundle ℓ bnd c.data.mem)
    (hfuel : 858 ≤ fuel)
    (ht : c.time + 7710 ≤ benchmarkSteps)
    (hq : c.queries + 64 ≤ benchmarkQueries.qTot)
    (hm : MemSmall c.touched)
    (hCont : ∀ (cExit : RAMCfg 16),
      cExit.pc = o + 81 →
      cExit.data.regs rSpkLen = 22 + (BitCodec.encode bnd).length →
      cExit.data.regs rSpkWords = wordsFor 128 (22 + (BitCodec.encode bnd).length) →
      AnsBufHoldsBundle ℓ bnd cExit.data.mem →
      cExit.time ≤ c.time + 7710 →
      cExit.queries = c.queries + 64 →
      MemSmall cExit.touched →
      JointOK (BhKeygenCliGA benchmarkSetup ℓ) verifyMacSkipProg
        (cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep) (fuel - 858) cExit cont) :
    JointOK (BhKeygenCliGA benchmarkSetup ℓ) verifyMacSkipProg
      (cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep) fuel c
      (injectLoopReassoc ℓ s.val r 0 64 >>= fun _ => cont) := by
  have gW := fun i hi => progAt_get (progAt_sess_writeInj hprog) (i := i) hi
  simp only [blkWriteInjConstWords, List.length_cons, List.length_nil] at gW
  have gI := fun i hi => progAt_get (progAt_sess_injBody hprog) (i := i) hi
  simp only [blkInjBody, List.length_cons, List.length_nil] at gI
  obtain ⟨f2, rfl⟩ : ∃ f2, fuel = f2 + 24 := ⟨fuel - 24, by omega⟩
  refine jointOK_storeConst
    (by rw [hpc]; exact gW 0 (by omega))
    (by rw [hpc]; exact gW 1 (by omega))
    (by rw [hpc]; exact gW 2 (by omega))
    (by unfold qBufAddr; omega) (injZeroWord_lt s 0)
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
  have hm0 := memSmall_insert hm (a := qBufAddr + 0) (by unfold qBufAddr; omega)
  refine jointOK_storeConst
    (by rw [hpc]; exact gW 3 (by omega))
    (by rw [hpc, show o + 43 + 3 + 1 = o + 43 + 4 by omega]; exact gW 4 (by omega))
    (by rw [hpc, show o + 43 + 3 + 2 = o + 43 + 5 by omega]; exact gW 5 (by omega))
    (by unfold qBufAddr; omega) (injZeroWord_lt s 1)
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm0 ?_
  have hm1 := memSmall_insert hm0 (a := qBufAddr + 1) (by unfold qBufAddr; omega)
  refine jointOK_storeConst
    (by rw [hpc, show o + 43 + 3 + 3 = o + 43 + 6 by omega]; exact gW 6 (by omega))
    (by rw [hpc, show o + 43 + 3 + 3 + 1 = o + 43 + 7 by omega]; exact gW 7 (by omega))
    (by rw [hpc, show o + 43 + 3 + 3 + 2 = o + 43 + 8 by omega]; exact gW 8 (by omega))
    (by unfold qBufAddr; omega) (injZeroWord_lt s 2)
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
  have hm2 := memSmall_insert hm1 (a := qBufAddr + 2) (by unfold qBufAddr; omega)
  refine jointOK_storeConst
    (by rw [hpc, show o + 43 + 3 + 3 + 3 = o + 43 + 9 by omega]; exact gW 9 (by omega))
    (by rw [hpc, show o + 43 + 3 + 3 + 3 + 1 = o + 43 + 10 by omega]; exact gW 10 (by omega))
    (by rw [hpc, show o + 43 + 3 + 3 + 3 + 2 = o + 43 + 11 by omega]; exact gW 11 (by omega))
    (by unfold qBufAddr; omega) (injZeroWord_lt s 3)
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm2 ?_
  have hm3 := memSmall_insert hm2 (a := qBufAddr + 3) (by unfold qBufAddr; omega)
  refine jointOK_storeConst
    (by rw [hpc, show o + 43 + 3 + 3 + 3 + 3 = o + 43 + 12 by omega]; exact gW 12 (by omega))
    (by rw [hpc, show o + 43 + 3 + 3 + 3 + 3 + 1 = o + 43 + 13 by omega]
        exact gW 13 (by omega))
    (by rw [hpc, show o + 43 + 3 + 3 + 3 + 3 + 2 = o + 43 + 14 by omega]
        exact gW 14 (by omega))
    (by unfold qBufAddr; omega) (injZeroWord_lt s 5)
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm3 ?_
  have hm5 := memSmall_insert hm3 (a := qBufAddr + 5) (by unfold qBufAddr; omega)
  refine jointOK_storeConst
    (by rw [hpc, show o + 43 + 3 + 3 + 3 + 3 + 3 = o + 43 + 15 by omega]
        exact gW 15 (by omega))
    (by rw [hpc, show o + 43 + 3 + 3 + 3 + 3 + 3 + 1 = o + 43 + 16 by omega]
        exact gW 16 (by omega))
    (by rw [hpc, show o + 43 + 3 + 3 + 3 + 3 + 3 + 2 = o + 43 + 17 by omega]
        exact gW 17 (by omega))
    (by unfold qBufAddr; omega) (injZeroWord_lt s 6)
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm5 ?_
  have hm6 := memSmall_insert hm5 (a := qBufAddr + 6) (by unfold qBufAddr; omega)
  refine jointOK_const
    (by rw [hpc, show o + 43 + 3 + 3 + 3 + 3 + 3 + 3 = o + 61 + 0 by omega]
        exact gI 0 (by omega))
    (fits_of_lt_65537 (by unfold qBufAddr; omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm6 ?_
  refine jointOK_const
    (by rw [hpc, show o + 43 + 3 + 3 + 3 + 3 + 3 + 3 + 1 = o + 61 + 1 by omega]
        exact gI 1 (by omega))
    (fits_of_lt_65537 (by unfold injBitLen; omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm6 ?_
  refine jointOK_const
    (by rw [hpc, show o + 43 + 3 + 3 + 3 + 3 + 3 + 3 + 1 + 1 = o + 61 + 2 by omega]
        exact gI 2 (by omega))
    (fits_of_lt_65537 (by unfold scratchAnsAddr; omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm6 ?_
  refine jointOK_const
    (by rw [hpc, show o + 43 + 3 + 3 + 3 + 3 + 3 + 3 + 1 + 1 + 1 = o + 61 + 3 by omega]
        exact gI 3 (by omega))
    (fits_of_lt_65537 (by omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm6 ?_
  refine jointOK_const
    (by rw [hpc, show o + 43 + 3 + 3 + 3 + 3 + 3 + 3 + 1 + 1 + 1 + 1 = o + 61 + 4 by omega]
        exact gI 4 (by omega))
    (fits_of_lt_65537 (by omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm6 ?_
  refine jointOK_const
    (by
        rw [hpc, show o + 43 + 3 + 3 + 3 + 3 + 3 + 3 + 1 + 1 + 1 + 1 + 1 = o + 61 + 5 by omega]
        exact gI 5 (by omega))
    (fits_of_lt_65537 (by unfold qBufAddr; omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm6 ?_
  have hAns4 :=
    ansBufHoldsBundle_update_outside (a := qBufAddr + 6) (v := injZeroWord s 6)
      (ansBufHoldsBundle_update_outside (a := qBufAddr + 5) (v := injZeroWord s 5)
      (ansBufHoldsBundle_update_outside (a := qBufAddr + 3) (v := injZeroWord s 3)
      (ansBufHoldsBundle_update_outside (a := qBufAddr + 2) (v := injZeroWord s 2)
      (ansBufHoldsBundle_update_outside (a := qBufAddr + 1) (v := injZeroWord s 1)
      (ansBufHoldsBundle_update_outside (a := qBufAddr + 0) (v := injZeroWord s 0) hAns hLen
        (Or.inl (by unfold qBufAddr ansBufAddr; omega))) hLen
        (Or.inl (by unfold qBufAddr ansBufAddr; omega))) hLen
        (Or.inl (by unfold qBufAddr ansBufAddr; omega))) hLen
        (Or.inl (by unfold qBufAddr ansBufAddr; omega))) hLen
        (Or.inl (by unfold qBufAddr ansBufAddr; omega))) hLen
        (Or.inl (by unfold qBufAddr ansBufAddr; omega))
  refine injectLoop_ok ℓ o s bnd r hprog hLen hℓ hr cont 64 0 f2 _ rfl
    (by dsimp; rw [hpc])
    (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hSL])
    (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hSW])
    (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte])
    (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte])
    (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte])
    (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte])
    (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte])
    (by simp only [update_fin16_apply, ↓reduceIte])
    (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hRR])
    hAns4
    (by dsimp only []
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self])
    (by dsimp only []
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self])
    (by dsimp only []
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self])
    (by dsimp only []
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self])
    (by dsimp only []
        rw [Function.update_of_ne (by omega), Function.update_self])
    (by dsimp only []; exact Function.update_self ..)
    (by omega) (by dsimp; unfold benchmarkSteps at ht ⊢; omega) (by dsimp; omega) hm6 ?_
  intro cExit hpcE hSLE hSWE hAnsE htE hqE hmE
  have hfeq : f2 - (13 * 64 + 2) = f2 + 24 - 858 := by omega
  rw [hfeq]
  exact hCont cExit hpcE hSLE hSWE hAnsE (by dsimp at htE; omega) (by dsimp at hqE; omega) hmE

/-- Certificate for one full 81-instruction session `blkSession o s`. -/
private theorem session_ok (ℓ o fuel : ℕ) (s : Fin 3) (bnd : PreKeyBundleInput)
    (c : RAMCfg 16) (cont : OracleComp (unifSpec + BhKeygenCliGA benchmarkSetup ℓ) Bool)
    (hprog : ProgAt o (blkSession o s))
    (hLen : (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits)
    (hℓ : ℓ ≤ benchmarkMaxMsgLen)
    (hpc : c.pc = o)
    (hSL : c.data.regs rSpkLen = 22 + (BitCodec.encode bnd).length)
    (hSW : c.data.regs rSpkWords = wordsFor 128 (22 + (BitCodec.encode bnd).length))
    (hAns : AnsBufHoldsBundle ℓ bnd c.data.mem)
    (hfuel : 12000 ≤ fuel)
    (ht : c.time + 22000 ≤ benchmarkSteps)
    (hq : c.queries + 66 ≤ benchmarkQueries.qTot)
    (hm : MemSmall c.touched)
    (hCont : ∀ (fExit : ℕ) (cExit : RAMCfg 16),
      fuel - 12000 ≤ fExit →
      cExit.pc = o + 81 →
      cExit.data.regs rSpkLen = 22 + (BitCodec.encode bnd).length →
      cExit.data.regs rSpkWords = wordsFor 128 (22 + (BitCodec.encode bnd).length) →
      AnsBufHoldsBundle ℓ bnd cExit.data.mem →
      cExit.time ≤ c.time + 22000 →
      cExit.queries = c.queries + 66 →
      MemSmall cExit.touched →
      JointOK (BhKeygenCliGA benchmarkSetup ℓ) verifyMacSkipProg
        (cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep) fExit cExit cont) :
    JointOK (BhKeygenCliGA benchmarkSetup ℓ) verifyMacSkipProg
      (cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep) fuel c
      (runOneSessionReassoc ℓ (sessSendIdx s) bnd >>= fun _ => cont) := by
  have gSC := fun i hi => progAt_get (progAt_sess_shiftCopy hprog) (i := i) hi
  simp only [blkShiftCopy, List.length_cons, List.length_nil] at gSC
  have gP := fun i hi => progAt_get (progAt_sess_patchInit hprog) (i := i) hi
  simp only [blkPatchInit, List.length_cons, List.length_nil] at gP
  have gR := fun i hi => progAt_get (progAt_sess_randByte hprog) (i := i) hi
  simp only [blkRandByte, List.length_cons, List.length_nil] at gR
  set nW := wordsFor 128 (22 + (BitCodec.encode bnd).length)
  have hnWLe : nW ≤ 469 := by
    dsimp only [nW]; rw [wordsFor_128_eq]; unfold maxBundleRespBits at hLen; omega
  have hnWPos : 1 ≤ nW := by dsimp only [nW]; rw [wordsFor_128_eq]; omega
  -- Step +0: rIdx := 0
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 1 := ⟨fuel - 1, by omega⟩
  refine jointOK_const (by rw [hpc]; exact gSC 0 (by omega)) (fits_of_lt_65537 (by omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
  -- Steps +1..+21: shift-copy loop
  refine shiftCopyLoop_ok ℓ o s bnd hprog hLen _ nW 0 f0 _ (by omega) (by dsimp; omega)
    (by simp [hSL]) (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte]; exact hSW)
    (by simp)
    hAns (fun _ h => by omega) (by omega) (by dsimp; unfold benchmarkSteps at ht ⊢; omega)
    (by dsimp; omega) hm ?_
  intro c1 hpc1 hSL1 hSW1 hAns1 hCopied1 ht1 hq1 hm1
  dsimp only at ht1 hq1
  -- Steps +22..+34: patch word 0 + initiateNoOPK query (13 ins)
  obtain ⟨f1, hf1⟩ : ∃ f1, f0 - (20 * nW + 2) = f1 + 13 := ⟨f0 - (20 * nW + 2) - 13, by omega⟩
  rw [hf1]
  unfold runOneSessionReassoc
  simp only [bind_assoc]
  set spkBits := BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (.inl (.inl (.genSPK prin1 spkIdx0))) ++ BitCodec.encode (KeyIndResponse.bundleResp bnd)
  have hw0Lt : (packBits 128 spkBits).getD 0 0 < 2 ^ 128 := by
    by_cases h : 0 < (packBits 128 spkBits).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
      exact packBits_lt 128 spkBits _ (List.getElem_mem h)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]; decide
  have hComb0Lt : ((packBits 128 spkBits).getD 0 0 >>> initDelta s) |||
      (((packBits 128 spkBits).getD 1 0 &&& initDeltaMask s) <<< initCompShift s) < 2 ^ 128 :=
    shift_combine_lt _ _ (initDelta s) (by unfold initDelta; omega) (by unfold initDelta; omega) hw0Lt
  have hHdr := initHdrBits_spec s
  have hHdrValLt : initHdrVal s < 2 ^ initHdrLen s := by
    rw [← hHdr.2, ← hHdr.1]; exact bitsToNat_lt_two_pow _
  have hPatchLt := clear_or_hdr_lt _ (initHdrLen s) (initHdrVal s) hComb0Lt
    (by unfold initHdrLen; omega) hHdrValLt
  have hMem0Eq : c1.data.mem qBufAddr =
      ((packBits 128 spkBits).getD 0 0 >>> initDelta s) |||
      (((packBits 128 spkBits).getD 1 0 &&& initDeltaMask s) <<< initCompShift s) := by
    simpa [Nat.add_zero] using hCopied1 0 hnWPos
  let m0 := c1.data.mem qBufAddr
  let m0r := m0 >>> initHdrLen s
  let m0l := m0r <<< initHdrLen s
  let m0p := m0l ||| initHdrVal s
  let initLen := 22 + (BitCodec.encode bnd).length - initDelta s
  refine jointOK_const (by rw [hpc1]; exact gP 0 (by omega))
    (fits_of_lt_65537 (by unfold qBufAddr; omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
  refine jointOK_load_eq (addr := qBufAddr) (v := m0)
    (by rw [hpc1]; exact gP 1 (by omega))
    (by simp) rfl
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
  have hm1a : MemSmall (insert qBufAddr c1.touched) :=
    memSmall_insert hm1 (by unfold qBufAddr; omega)
  refine jointOK_const
    (by rw [hpc1, show o + 22 + 1 + 1 = o + 22 + 2 by omega]; exact gP 2 (by omega))
    (fits_of_lt_65537 (by unfold initHdrLen; omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1a ?_
  refine jointOK_bin_eq (v := m0r)
    (by rw [hpc1, show o + 22 + 1 + 1 + 1 = o + 22 + 3 by omega]; exact gP 3 (by omega))
    (by simp [RAMBinOp.eval, m0r])
    (by unfold Fits; dsimp only [m0r, m0]; rw [hMem0Eq, Nat.shiftRight_eq_div_pow]
        exact lt_of_le_of_lt (Nat.div_le_self _ _) hComb0Lt)
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1a ?_
  refine jointOK_bin_eq (v := m0l)
    (by rw [hpc1, show o + 22 + 1 + 1 + 1 + 1 = o + 22 + 4 by omega]; exact gP 4 (by omega))
    (by simp [RAMBinOp.eval, m0l])
    (by unfold Fits; dsimp only [m0l, m0r, m0]
        rw [hMem0Eq, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) hComb0Lt)
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1a ?_
  refine jointOK_const
    (by rw [hpc1, show o + 22 + 1 + 1 + 1 + 1 + 1 = o + 22 + 5 by omega]
        exact gP 5 (by omega))
    (fits_of_lt_65537 (initHdrVal_lt s))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1a ?_
  refine jointOK_bin_eq (v := m0p)
    (by rw [hpc1, show o + 22 + 1 + 1 + 1 + 1 + 1 + 1 = o + 22 + 6 by omega]
        exact gP 6 (by omega))
    (by simp [RAMBinOp.eval, m0p])
    (by dsimp only [m0p, m0l, m0r, m0]; rw [hMem0Eq]; exact hPatchLt)
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1a ?_
  refine jointOK_store_eq (addr := qBufAddr) (v := m0p)
    (by rw [hpc1, show o + 22 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 22 + 7 by omega]
        exact gP 7 (by omega))
    (by simp) (by simp)
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1a ?_
  have hm1b : MemSmall (insert qBufAddr (insert qBufAddr c1.touched)) :=
    memSmall_insert hm1a (by unfold qBufAddr; omega)
  refine jointOK_const
    (by rw [hpc1, show o + 22 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 22 + 8 by omega]
        exact gP 8 (by omega))
    (fits_of_lt_65537 (by unfold qBufAddr; omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1b ?_
  refine jointOK_const
    (by rw [hpc1, show o + 22 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 22 + 9 by omega]
        exact gP 9 (by omega))
    (fits_of_lt_65537 (by unfold initDelta; omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1b ?_
  refine jointOK_bin_eq (v := initLen)
    (by rw [hpc1, show o + 22 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 22 + 10 by omega]
        exact gP 10 (by omega))
    (by simp [RAMBinOp.eval, hSL1, initLen])
    (fits_of_lt_65537 (by dsimp only [initLen]; unfold maxBundleRespBits at hLen; omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1b ?_
  refine jointOK_const
    (by
        rw [hpc1, show o + 22 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 22 + 11 by omega]
        exact gP 11 (by omega))
    (fits_of_lt_65537 (by unfold scratchAnsAddr; omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1b ?_
  let qInit : (BhKeygenCliGA benchmarkSetup ℓ).Domain :=
    .inl (.inl (.initiateNoOPK prin0 (sessSendIdx s) bnd))
  have hQInitLenLe : initLen ≤ maxBundleRespBits := by
    dsimp only [initLen]; unfold maxBundleRespBits at hLen ⊢; omega
  have hQInitWLe : wordsFor 128 initLen ≤ 469 :=
    (wordsFor_128_le hQInitLenLe).trans (by rw [wordsFor_128_eq]; unfold maxBundleRespBits; omega)
  have hunpInit : unpackWords 128 (Function.update c1.data.mem qBufAddr m0p) qBufAddr initLen =
      BitCodec.encode qInit := by
    apply unpackWords_shiftCopy ℓ s bnd _ hLen
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, Nat.add_zero, Function.update_self]
      dsimp only [m0p, m0l, m0r, m0]
      rw [hMem0Eq]
    · simp only [hi0, ↓reduceIte]
      rw [Function.update_of_ne (by omega)]
      exact hCopied1 i hi
  refine jointOK_query (q := qInit)
    (by
        rw [hpc1, show o + 22 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = o + 22 + 12 by omega]
        exact gP 12 (by omega))
    (by simp [qBufAddr]; omega)
    (by simp; unfold maxBundleRespBits at hQInitLenLe; unfold benchmarkN; omega)
    (by simpa using hunpInit)
    (decode_initiateNoOPK ℓ (sessSendIdx s) bnd)
    (by simp; unfold benchmarkSteps at ht ⊢; omega)
    (by dsimp; omega) hm1b ?_
  intro ansInit hShortInit
  dsimp only
  have hQInitEncLen : (BitCodec.encode qInit).length = initLen := by
    have := congrArg List.length hunpInit
    rw [unpackWords_length 128 (by decide)] at this
    exact this.symm
  have hInitBitsLe : (BitCodec.encode (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q')
      ⟨qInit, ansInit⟩).length ≤ maxBundleRespBits + 2 ^ 17 := by
    unfold ShortAnsAt at hShortInit
    rw [hQInitEncLen] at hShortInit
    have hBud : cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep qInit = 2 ^ 17 := by
      unfold cliKeygenGameAnsBudget; rfl
    rw [hBud] at hShortInit; omega
  have hInitWsLe : (packBits 128 (BitCodec.encode
      (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q') ⟨qInit, ansInit⟩)).length ≤ 1493 := by
    rw [packBits_length (by decide)]
    exact (wordsFor_128_le hInitBitsLe).trans
      (by rw [wordsFor_128_eq]; unfold maxBundleRespBits; omega)
  refine ⟨lt_of_le_of_lt hInitBitsLe (by unfold maxBundleRespBits; decide),
    by simp only [update_fin16_apply, ↓reduceIte]
       exact fits_of_lt_65537 (by unfold scratchAnsAddr; omega),
    by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte]
       unfold benchmarkSteps at ht ⊢; omega, ?_⟩
  have hAns2 : AnsBufHoldsBundle ℓ bnd
      (writeWords (Function.update c1.data.mem qBufAddr m0p) scratchAnsAddr
        (packBits 128 (BitCodec.encode
          (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q') ⟨qInit, ansInit⟩))) :=
    ansBufHoldsBundle_writeWords_scratch
      (ansBufHoldsBundle_update_outside hAns1 hLen
        (Or.inl (by unfold qBufAddr ansBufAddr; omega))) hLen
  have hm2 : MemSmall (insert qBufAddr (insert qBufAddr c1.touched) ∪
      Finset.Ico qBufAddr (qBufAddr + wordsFor 128 initLen) ∪
      Finset.Ico scratchAnsAddr (scratchAnsAddr +
        (packBits 128 (BitCodec.encode
          (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q') ⟨qInit, ansInit⟩)).length)) :=
    memSmall_union_ico (memSmall_union_ico hm1b (by unfold qBufAddr; omega))
      (by unfold scratchAnsAddr; omega)
  -- Steps +35..+40: `startDR` single-word query (6 ins)
  have hStartSpec := startQuery_spec ℓ s
  have hProgStart := progAt_sess_startDR hprog
  refine singleWordQuery_ok ℓ (o + 35) (startWordVal s) (startBitLen s) scratchAnsAddr f1
    (.inl (.inr (.startDR (.sendNoOPK prin0 (sessSendIdx s))))) _ _ hProgStart
    (by dsimp; rw [hpc1]) (by omega)
    (startWordVal_lt s)
    (by unfold startBitLen; omega) (by unfold startBitLen; omega) (by unfold scratchAnsAddr; omega)
    hStartSpec.1 hStartSpec.2 (decode_startDR ℓ (sessSendIdx s))
    (by change 512 ≤ 2 ^ 17; decide)
    (by dsimp; simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte]
        unfold benchmarkSteps at ht ⊢; omega)
    (by dsimp; omega) (by simpa using hm2) ?_
  intro ansStart hStartBitsLe
  -- Steps +41..+42: `randByte` (2 ins)
  obtain ⟨f2, hf2⟩ : ∃ f2, f1 - 6 = f2 + 2 := ⟨f1 - 6 - 2, by omega⟩
  rw [hf2]
  have hStartWsLe : (packBits 128 (BitCodec.encode
      (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q')
      ⟨.inl (.inr (.startDR (.sendNoOPK prin0 (sessSendIdx s)))), ansStart⟩)).length ≤ 1026 := by
    rw [packBits_length (by decide)]
    exact (wordsFor_128_le hStartBitsLe).trans (by rw [wordsFor_128_eq]; unfold startBitLen; omega)
  have hm3 : MemSmall (insert qBufAddr
      (insert qBufAddr (insert qBufAddr c1.touched) ∪
        Finset.Ico qBufAddr (qBufAddr + wordsFor 128 initLen) ∪
        Finset.Ico scratchAnsAddr (scratchAnsAddr +
          (packBits 128 (BitCodec.encode
            (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q') ⟨qInit, ansInit⟩)).length)) ∪
      Finset.Ico qBufAddr (qBufAddr + 1) ∪
      Finset.Ico scratchAnsAddr (scratchAnsAddr +
        (packBits 128 (BitCodec.encode
          (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q')
          ⟨.inl (.inr (.startDR (.sendNoOPK prin0 (sessSendIdx s)))), ansStart⟩)).length)) :=
    memSmall_union_ico (memSmall_union_ico (memSmall_insert hm2 (by unfold qBufAddr; omega))
      (by unfold qBufAddr; omega)) (by unfold scratchAnsAddr; omega)
  have hAns3 : AnsBufHoldsBundle ℓ bnd
      (writeWords (Function.update
        (writeWords (Function.update c1.data.mem qBufAddr m0p) scratchAnsAddr
          (packBits 128 (BitCodec.encode
            (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q') ⟨qInit, ansInit⟩)))
        qBufAddr (startWordVal s)) scratchAnsAddr
        (packBits 128 (BitCodec.encode
          (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q')
          ⟨.inl (.inr (.startDR (.sendNoOPK prin0 (sessSendIdx s)))), ansStart⟩))) :=
    ansBufHoldsBundle_writeWords_scratch
      (ansBufHoldsBundle_update_outside hAns2 hLen
        (Or.inl (by unfold qBufAddr ansBufAddr; omega))) hLen
  refine jointOK_const (by rw [show o + 35 + 6 = o + 41 + 0 by omega]; exact gR 0 (by omega))
    (fits_of_lt_65537 (by omega))
    (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte]
        unfold benchmarkSteps at ht ⊢; omega)
    (by dsimp; omega) (by simpa using hm3) ?_
  refine jointOK_rand255
    (by rw [show o + 35 + 6 + 1 = o + 41 + 1 by omega]; exact gR 1 (by omega))
    (by simp)
    (by simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte]
        unfold benchmarkSteps at ht ⊢; omega)
    (by dsimp; omega) (by simpa using hm3) ?_
  intro r
  have hValEq : (sessSendIdx s).val = s.val := by fin_cases s <;> rfl
  rw [hValEq]
  refine sessionWriteInjSetup_ok ℓ o f2 s bnd r.val _ cont hprog hLen hℓ r.isLt
    (by dsimp)
    (by simp [hSL1]) (by simp [hSW1]) (by simp)
    (by simpa using hAns3)
    (by omega)
    (by dsimp; simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte]
        unfold benchmarkSteps at ht ⊢; omega)
    (by dsimp; omega) (by simpa using hm3) ?_
  intro cExit hpcE hSLE hSWE hAnsE htE hqE hmE
  refine hCont (f2 - 858) cExit (by omega) hpcE hSLE hSWE hAnsE ?_ (by dsimp at hqE; omega) hmE
  dsimp only [] at htE ht1
  simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte] at htE
  omega

/-- Certificate for `blkCheckSpk` followed by the 3 sessions and `blkHaltFalse`. -/
private theorem afterGenSPK_ok (ℓ fuel : ℕ) (hℓ : ℓ ≤ benchmarkMaxMsgLen) (rSpk : KeyIndResponse)
    (c : RAMCfg 16)
    (hpc : c.pc = 18)
    (hfuel : 40000 ≤ fuel)
    (hOutLen : c.data.regs rOutLen =
      (BitCodec.encode (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q')
        ⟨.inl (.inl (.genSPK prin1 spkIdx0)), rSpk⟩).length)
    (hMem : ∀ i < (packBits 128 (BitCodec.encode
        (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q')
        ⟨.inl (.inl (.genSPK prin1 spkIdx0)), rSpk⟩)).length,
      c.data.mem (ansBufAddr + i) =
        (packBits 128 (BitCodec.encode
          (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q')
          ⟨.inl (.inl (.genSPK prin1 spkIdx0)), rSpk⟩)).getD i 0)
    (hLenCap : c.data.regs rOutLen ≤ 14 + 2 ^ 17)
    (ht : c.time + 70000 ≤ benchmarkSteps)
    (hq : c.queries + 198 ≤ benchmarkQueries.qTot)
    (hm : MemSmall c.touched) :
    JointOK (BhKeygenCliGA benchmarkSetup ℓ) verifyMacSkipProg
      (cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep) fuel c
      (match rSpk with
       | .bundleResp bnd =>
           if (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits then do
             runOneSessionReassoc ℓ sendIdx0 bnd
             runOneSessionReassoc ℓ sendIdx1 bnd
             runOneSessionReassoc ℓ sendIdx2 bnd
             return false
           else return false
       | _ => return false) := by
  have g := fun i hi => progAt_get progAt_checkSpk (i := i) hi
  simp only [blkCheckSpk, List.length_cons, List.length_nil] at g
  set bits := BitCodec.encode (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q')
      ⟨.inl (.inl (.genSPK prin1 spkIdx0)), rSpk⟩
  have hCheck := genSPK_check_iff ℓ rSpk
  have hGoalFalse : ¬ (22 ≤ bits.length ∧ bits.length ≤ maxBundleRespBits ∧
      (((packBits 128 bits).getD 0 0 >>> 14) &&& 255) = 0x35) →
      (match rSpk with
       | .bundleResp bnd =>
           if (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits then do
             runOneSessionReassoc ℓ sendIdx0 bnd
             runOneSessionReassoc ℓ sendIdx1 bnd
             runOneSessionReassoc ℓ sendIdx2 bnd
             return false
           else return false
       | _ => return false) = pure false := by
    intro hneg
    cases rSpk with
    | bundleResp bnd =>
        dsimp only
        have hgt : ¬ ((BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits) := fun hle =>
          hneg (hCheck.mpr ⟨bnd, rfl, hle⟩)
        simp [hgt]
    | _ => rfl
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 22 := ⟨fuel - 22, by omega⟩
  -- +0, +1: check rOutLen < 22
  refine jointOK_const (by rw [hpc]; exact g 0 (by omega)) (fits_of_lt_65537 (by omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
  refine jointOK_branch_lt (by rw [hpc]; exact g 1 (by omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
  by_cases hlt22 : bits.length < 22
  · simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hOutLen, hlt22]
    rw [hGoalFalse (by omega)]
    exact haltFalse_ok ℓ (f0 + 20) _ rfl (by omega)
      (by dsimp; unfold benchmarkSteps at ht ⊢; omega) (by dsimp; omega) hm
  simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hOutLen, hlt22]
  -- +2, +3: check maxBundleRespBits < rOutLen
  refine jointOK_const (by rw [hpc]; exact g 2 (by omega))
    (fits_of_lt_65537 (by unfold maxBundleRespBits; omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
  refine jointOK_branch_lt (by rw [hpc]; exact g 3 (by omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
  by_cases hgtMax : maxBundleRespBits < bits.length
  · simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hOutLen, hgtMax]
    rw [hGoalFalse (by omega)]
    exact haltFalse_ok ℓ (f0 + 18) _ rfl (by omega)
      (by dsimp; unfold benchmarkSteps at ht ⊢; omega) (by dsimp; omega) hm
  simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, hOutLen, hgtMax]
  -- +4..+11: load ansBuf[0], check (w0 >>> 14) &&& 255 = 0x35
  have hPackPos : 0 < (packBits 128 bits).length := by
    rw [packBits_length (by decide), wordsFor_128_eq]; omega
  have hw0Mem : c.data.mem ansBufAddr = (packBits 128 bits).getD 0 0 := by
    simpa [Nat.add_zero] using hMem 0 hPackPos
  have hw0Lt : (packBits 128 bits).getD 0 0 < 2 ^ 128 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hPackPos]
    exact packBits_lt 128 bits _ (List.getElem_mem hPackPos)
  let w0 := (packBits 128 bits).getD 0 0
  let w0s := w0 >>> 14
  let w0tag := w0s &&& 255
  refine jointOK_const (by rw [hpc]; exact g 4 (by omega))
    (fits_of_lt_65537 (by unfold ansBufAddr; omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
  refine jointOK_load_eq (addr := ansBufAddr) (v := w0)
    (by rw [hpc]; exact g 5 (by omega))
    (by simp) hw0Mem
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm ?_
  have hm1 : MemSmall (insert ansBufAddr c.touched) :=
    memSmall_insert hm (by unfold ansBufAddr; omega)
  refine jointOK_const (by rw [hpc]; exact g 6 (by omega)) (fits_of_lt_65537 (by omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
  refine jointOK_bin_eq (v := w0s) (by rw [hpc]; exact g 7 (by omega))
    (by simp [RAMBinOp.eval, w0s])
    (by unfold Fits; dsimp only [w0s]; rw [Nat.shiftRight_eq_div_pow]
        exact lt_of_le_of_lt (Nat.div_le_self _ _) hw0Lt)
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
  refine jointOK_const (by rw [hpc]; exact g 8 (by omega)) (fits_of_lt_65537 (by omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
  refine jointOK_bin_eq (v := w0tag) (by rw [hpc]; exact g 9 (by omega))
    (by simp [RAMBinOp.eval, w0tag])
    (by unfold Fits; dsimp only [w0tag]; exact lt_of_le_of_lt Nat.and_le_right (by decide))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
  refine jointOK_const (by rw [hpc]; exact g 10 (by omega)) (fits_of_lt_65537 (by omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
  refine jointOK_branch_eq (by rw [hpc]; exact g 11 (by omega))
    (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
  by_cases htag : (((packBits 128 bits).getD 0 0 >>> 14) &&& 255) = 0x35
  · -- Valid `.bundleResp bnd` with `|enc bnd| + 22 ≤ maxBundleRespBits`!
    obtain ⟨bnd, rfl, hBndLen⟩ := hCheck.mp
      ⟨by change 22 ≤ bits.length; omega, by change bits.length ≤ maxBundleRespBits; omega, htag⟩
    have hBitsLen : bits.length = 22 + (BitCodec.encode bnd).length := by
      have h1 := sigma_genSPK_encode ℓ (.bundleResp bnd)
      change bits = _ at h1
      rw [h1, List.length_append, enc_genSPK]
      change 14 + (BitCodec.encode (4 : ℕ) ++ BitCodec.encode bnd).length = _
      rw [List.length_append, enc_nat_four]; simp; omega
    simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, w0tag, w0s, w0,
      htag, hBndLen]
    -- +13..+21: save rSpkLen, compute rSpkWords, zero mem[ansBuf + rSpkWords]
    let nW := wordsFor 128 (22 + (BitCodec.encode bnd).length)
    have hnWEq : (22 + (BitCodec.encode bnd).length + 127) / 128 = nW := rfl
    have hnWLe : nW ≤ 469 := by
      dsimp only [nW]; rw [wordsFor_128_eq]; unfold maxBundleRespBits at hBndLen; omega
    refine jointOK_copy_eq (v := 22 + (BitCodec.encode bnd).length)
      (by exact g 13 (by omega)) (by simp [hOutLen, hBitsLen])
      (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
    refine jointOK_const (by exact g 14 (by omega)) (fits_of_lt_65537 (by omega))
      (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
    refine jointOK_bin_eq (v := 22 + (BitCodec.encode bnd).length + 127)
      (by exact g 15 (by omega)) (by simp [RAMBinOp.eval])
      (fits_of_lt_65537 (by unfold maxBundleRespBits at hBndLen; omega))
      (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
    refine jointOK_const (by exact g 16 (by omega)) (fits_of_lt_65537 (by omega))
      (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
    refine jointOK_bin_eq (v := nW) (by exact g 17 (by omega))
      (by simp [RAMBinOp.eval, hnWEq])
      (fits_of_lt_65537 (by omega))
      (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
    refine jointOK_const (by exact g 18 (by omega))
      (fits_of_lt_65537 (by unfold ansBufAddr; omega))
      (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
    refine jointOK_bin_eq (v := ansBufAddr + nW) (by exact g 19 (by omega))
      (by simp [RAMBinOp.eval])
      (fits_of_lt_65537 (by unfold ansBufAddr; omega))
      (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
    refine jointOK_const (by exact g 20 (by omega)) (fits_of_lt_65537 (by omega))
      (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
    refine jointOK_store_eq (addr := ansBufAddr + nW) (v := 0)
      (by exact g 21 (by omega)) (by simp) (by simp)
      (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
    have hm2 : MemSmall (insert (ansBufAddr + nW) (insert ansBufAddr c.touched)) :=
      memSmall_insert hm1 (by unfold ansBufAddr; omega)
    have hBitsEq : bits = BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
        (.inl (.inl (.genSPK prin1 spkIdx0))) ++ BitCodec.encode (KeyIndResponse.bundleResp bnd) :=
      sigma_genSPK_encode ℓ (.bundleResp bnd)
    have hAnsReady : AnsBufHoldsBundle ℓ bnd (Function.update c.data.mem (ansBufAddr + nW) 0) := by
      intro i hi
      by_cases hie : i = nW
      · subst hie
        rw [Function.update_self, ← hBitsEq]
        have hlenEq : (packBits 128 bits).length = nW := by
          rw [packBits_length (by decide), hBitsLen]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_eq hlenEq)]
      · have hiLt : i < (packBits 128 bits).length := by
          rw [packBits_length (by decide), hBitsLen]; omega
        rw [Function.update_of_ne (by omega), ← hBitsEq]
        exact hMem i hiLt
    -- Chain sessions 0, 1, 2 and `blkHaltFalse`!
    refine session_ok ℓ 40 (f0 + 1) ⟨0, by decide⟩ bnd _ _ progAt_sess0 hBndLen hℓ rfl
      (by simp) (by simp [nW]) hAnsReady
      (by omega) (by dsimp; unfold benchmarkSteps at ht ⊢; omega) (by dsimp; omega) hm2 ?_
    intro fS1 cS1 hfS1 hpcS1 hSLS1 hSWS1 hAnsS1 htS1 hqS1 hmS1
    dsimp only at htS1 hqS1
    refine session_ok ℓ 121 fS1 ⟨1, by decide⟩ bnd cS1 _ progAt_sess1 hBndLen hℓ hpcS1 hSLS1 hSWS1
      hAnsS1 (by omega) (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hmS1 ?_
    intro fS2 cS2 hfS2 hpcS2 hSLS2 hSWS2 hAnsS2 htS2 hqS2 hmS2
    refine session_ok ℓ 202 fS2 ⟨2, by decide⟩ bnd cS2 (pure false) progAt_sess2 hBndLen hℓ
      hpcS2 hSLS2 hSWS2 hAnsS2 (by omega)
      (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hmS2 ?_
    intro fH cH hfH hpcH _ _ _ htH hqH hmH
    exact haltFalse_ok ℓ fH cH hpcH (by omega)
      (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hmH
  · -- Tag ≠ 0x35 → jump to haltPc (283)
    simp only [update_fin16_apply, Fin.reduceEq, ↓reduceIte, w0tag, w0s, w0, htag]
    rw [hGoalFalse (fun h => htag h.2.2)]
    refine jointOK_jump (by rw [hpc]; exact g 12 (by omega))
      (by unfold benchmarkSteps at ht ⊢; omega) (by omega) hm1 ?_
    exact haltFalse_ok ℓ (f0 + 9) _ rfl (by omega)
      (by dsimp; unfold benchmarkSteps at ht ⊢; omega) (by dsimp; omega) hm1

/-- Top-level `JointOK` from `c₀` (loaded from `RAMSnapshot.empty 16` on `[]`). -/
private theorem verifyMacSkip_jointOK (ℓ : ℕ) (hℓ : ℓ ≤ benchmarkMaxMsgLen) :
    let c₀ : RAMCfg 16 :=
      { pc := 0
        data := ⟨(RAMSnapshot.empty 16).data.regs,
          writeWords (RAMSnapshot.empty 16).data.mem 0 [0]⟩
        time := 0
        queries := 0
        touched := (RAMSnapshot.empty 16).touched ∪ Finset.range 1 }
    JointOK (BhKeygenCliGA benchmarkSetup ℓ) verifyMacSkipProg
      (cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep)
      benchmarkSteps c₀ (verifyMacSkipReassoc ℓ) := by
  intro c₀
  have hm0 : MemSmall c₀.touched := by
    intro a ha
    simp only [c₀, RAMSnapshot.empty, Finset.empty_union, Finset.mem_range] at ha
    omega
  unfold verifyMacSkipReassoc
  -- Query 1: initPrin 0
  have hInit0Val : bitsToNat (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (.inl (.inl (.initPrin prin0)))) = 0 := by rw [enc_initPrin0]; decide
  have hInit0Len : (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (.inl (.inl (.initPrin prin0)))).length = 6 := by rw [enc_initPrin0]; rfl
  refine singleWordQuery_ok ℓ 0 0 6 scratchAnsAddr benchmarkSteps
    (.inl (.inl (.initPrin prin0))) _ c₀ progAt_init0 rfl
    (by unfold benchmarkSteps; omega) (by omega) (by omega) (by omega)
    (by unfold scratchAnsAddr; omega) hInit0Len hInit0Val (decode_initPrin0 ℓ)
    (by change 2 ^ 17 ≤ 2 ^ 17; exact le_rfl)
    (by dsimp [c₀]; unfold benchmarkSteps; omega) (by dsimp [c₀]; decide) hm0 ?_
  intro ans0 hBits0
  have hWs0 : (packBits 128 (BitCodec.encode (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q')
      ⟨.inl (.inl (.initPrin prin0)), ans0⟩)).length ≤ 1025 := by
    rw [packBits_length (by decide)]
    exact (wordsFor_128_le hBits0).trans (by decide)
  have hm1 : MemSmall (insert qBufAddr c₀.touched ∪ Finset.Ico qBufAddr (qBufAddr + 1) ∪
      Finset.Ico scratchAnsAddr (scratchAnsAddr +
        (packBits 128 (BitCodec.encode (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q')
          ⟨.inl (.inl (.initPrin prin0)), ans0⟩)).length)) :=
    memSmall_union_ico (memSmall_union_ico
      (memSmall_insert hm0 (by unfold qBufAddr; omega)) (by unfold qBufAddr; omega))
      (by unfold scratchAnsAddr; omega)
  -- Query 2: initPrin 1
  have hInit1Val : bitsToNat (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (.inl (.inl (.initPrin prin1)))) = 48 := by rw [enc_initPrin1]; decide
  have hInit1Len : (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (.inl (.inl (.initPrin prin1)))).length = 8 := by rw [enc_initPrin1]; rfl
  refine singleWordQuery_ok ℓ 6 48 8 scratchAnsAddr (benchmarkSteps - 6)
    (.inl (.inl (.initPrin prin1))) _ _ progAt_init1 rfl
    (by unfold benchmarkSteps; omega) (by omega) (by omega) (by omega)
    (by unfold scratchAnsAddr; omega) hInit1Len hInit1Val (decode_initPrin1 ℓ)
    (by change 2 ^ 17 ≤ 2 ^ 17; exact le_rfl)
    (by dsimp [c₀]; unfold benchmarkSteps; omega) (by dsimp [c₀]; decide) hm1 ?_
  intro ans1 hBits1
  have hWs1 : (packBits 128 (BitCodec.encode (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q')
      ⟨.inl (.inl (.initPrin prin1)), ans1⟩)).length ≤ 1025 := by
    rw [packBits_length (by decide)]
    exact (wordsFor_128_le hBits1).trans (by decide)
  have hm2 : MemSmall (insert qBufAddr (insert qBufAddr c₀.touched ∪
      Finset.Ico qBufAddr (qBufAddr + 1) ∪
      Finset.Ico scratchAnsAddr (scratchAnsAddr +
        (packBits 128 (BitCodec.encode (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q')
          ⟨.inl (.inl (.initPrin prin0)), ans0⟩)).length)) ∪
      Finset.Ico qBufAddr (qBufAddr + 1) ∪
      Finset.Ico scratchAnsAddr (scratchAnsAddr +
        (packBits 128 (BitCodec.encode (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q')
          ⟨.inl (.inl (.initPrin prin1)), ans1⟩)).length)) :=
    memSmall_union_ico (memSmall_union_ico
      (memSmall_insert hm1 (by unfold qBufAddr; omega)) (by unfold qBufAddr; omega))
      (by unfold scratchAnsAddr; omega)
  -- Query 3: genSPK 1 0
  have hSpkVal : bitsToNat (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (.inl (.inl (.genSPK prin1 spkIdx0)))) = 820 := by rw [enc_genSPK]; decide
  have hSpkLen : (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (.inl (.inl (.genSPK prin1 spkIdx0)))).length = 14 := by rw [enc_genSPK]; rfl
  refine singleWordQuery_ok ℓ 12 820 14 ansBufAddr (benchmarkSteps - 6 - 6)
    (.inl (.inl (.genSPK prin1 spkIdx0))) _ _ progAt_genSPK rfl
    (by unfold benchmarkSteps; omega) (by omega) (by omega) (by omega)
    (by unfold ansBufAddr; omega) hSpkLen hSpkVal (decode_genSPK ℓ)
    (by change 2 ^ 17 ≤ 2 ^ 17; exact le_rfl)
    (by dsimp [c₀]; unfold benchmarkSteps; omega) (by dsimp [c₀]; decide) hm2 ?_
  intro rSpk hBitsSpk
  have hWsSpk : (packBits 128 (BitCodec.encode (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q')
      ⟨.inl (.inl (.genSPK prin1 spkIdx0)), rSpk⟩)).length ≤ 1025 := by
    rw [packBits_length (by decide)]
    exact (wordsFor_128_le hBitsSpk).trans (by decide)
  have hm3 := memSmall_union_ico (memSmall_union_ico
    (memSmall_insert hm2 (a := qBufAddr) (by unfold qBufAddr; omega))
    (a := qBufAddr) (b := qBufAddr + 1) (by unfold qBufAddr; omega))
    (a := ansBufAddr)
    (b := ansBufAddr + (packBits 128 (BitCodec.encode
      (α := Σ q', (BhKeygenCliGA benchmarkSetup ℓ).Range q')
      ⟨.inl (.inl (.genSPK prin1 spkIdx0)), rSpk⟩)).length)
    (by unfold ansBufAddr; omega)
  refine (fun h => by convert h using 1; cases rSpk <;> rfl)
    (afterGenSPK_ok ℓ (benchmarkSteps - 6 - 6 - 6) hℓ rSpk _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rfl
  · unfold benchmarkSteps; omega
  · simp
  · intro i hi
    unfold writeWords
    simp only [Nat.le_add_right, true_and, Nat.add_lt_add_left hi ansBufAddr,
      ↓reduceIte, Nat.add_sub_cancel_left]
  · simpa using hBitsSpk
  · dsimp [c₀]; unfold benchmarkSteps; omega
  · dsimp [c₀]; decide
  · exact hm3

private theorem ramRunHaltsAt_mono_mem {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w maxTime Q Sp : ℕ} {ansBudget : W.Domain → ℕ} {p : RAMProgram r}
    {memOK₁ memOK₂ : Finset ℕ → Prop} (hImp : ∀ s, memOK₁ s → memOK₂ s)
    {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt W w p maxTime Q Sp ansBudget memOK₁ post fuel c →
      ramRunHaltsAt W w p maxTime Q Sp ansBudget memOK₂ post fuel c
  | 0, _, h => False.elim h
  | _ + 1, _, ⟨ht, hq, hs, hm, hpre, hst⟩ =>
      ⟨ht, hq, hs, hImp _ hm, by
        unfold ramQueryPreOK at hpre ⊢
        split at hpre
        · exact ⟨hpre.1, hpre.2.1, hImp _ hpre.2.2⟩
        · exact trivial,
       fun st hmem => by
        have h := hst st hmem
        cases st with
        | fault => exact False.elim h
        | next c' => exact ramRunHaltsAt_mono_mem hImp h
        | halt out c' => exact ⟨h.1, h.2.1, h.2.2.1, hImp _ h.2.2.2.1, h.2.2.2.2⟩⟩

/-- Native Word-RAM realization of `cliGameAdversaryReassoc (verifyMacSkipAdv ℓ)` within the
concrete benchmark budget for every plaintext length `ℓ ≤ 1024`. -/
theorem verifyMacSkipAdv_wordRAM (ℓ : ℕ) (hℓ : ℓ ≤ benchmarkMaxMsgLen) :
    WordRAMGameRealizesBudget (BhKeygenCliGA benchmarkSetup ℓ)
      .single benchmarkW benchmarkN
      (cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep)
      benchmarkSteps benchmarkQueries.qTot benchmarkAdvice
      (cliGameAdversaryReassoc (verifyMacSkipAdv ℓ)) := by
  refine ⟨⟨65537, 16, verifyMacSkipProg, false, verifyMacSkipProg_bits_le, ?_⟩,
    verifyMacSkipAdv_allQueriesFit ℓ⟩
  intro x _
  cases x
  let c₀ : RAMCfg 16 :=
    { pc := 0
      data := ⟨(RAMSnapshot.empty 16).data.regs,
        writeWords (RAMSnapshot.empty 16).data.mem 0 [0]⟩
      time := 0
      queries := 0
      touched := (RAMSnapshot.empty 16).touched ∪ Finset.range 1 }
  have hLoad : ramLoad benchmarkW (RAMSnapshot.empty 16) (BitCodec.encode PUnit.unit) = some c₀ := by
    have henc : BitCodec.encode PUnit.unit = [] := rfl
    have hpb : packBits 128 [] = [] := by decide
    simp only [benchmarkW, ramLoad, henc, hpb, List.length_nil, Nat.zero_add,
      show Fits 128 0 by decide, show Fits 128 1 by decide, and_self, ↓reduceIte, c₀]
  have hJ := verifyMacSkip_jointOK ℓ hℓ
  refine ⟨⟨c₀, hLoad, ramRunHaltsAt_mono_mem (fun _ => memSmall_bank) hJ.1⟩, ?_, ?_⟩
  · intro c hEq
    rw [hLoad] at hEq
    cases hEq
    exact hJ.2.1
  · rw [cliGameAdversaryReassoc_verifyMacSkipAdv]
    unfold evalOracleRAM MainSecurity.ramRunPhase
    rw [hLoad]
    dsimp only
    unfold benchmarkW
    convert hJ.2.2 using 1
    rw [map_eq_bind_pure_comp]
    refine bind_congr fun r => ?_
    cases r with
    | none => rfl
    | some p =>
        dsimp only [Function.comp_def, decodeRamBool]
        cases BitCodec.decode (α := Bool) p.1 <;> rfl

/-- `verifyMacSkipAdv ℓ` is a `BenchmarkAdmissibleAdversary` for every `ℓ ≤ 1024`. -/
theorem verifyMacSkipAdv_admissible (ℓ : ℕ) (hℓ : ℓ ≤ benchmarkMaxMsgLen) :
    BenchmarkAdmissibleAdversary ℓ (verifyMacSkipAdv ℓ) :=
  ⟨verifyMacSkipAdv_bounds ℓ, verifyMacSkipAdv_honestCoins ℓ, verifyMacSkipAdv_wordRAM ℓ hℓ⟩

end BugInjection.Proofs.Computational.Tier2.VerifyMacSkipRam
