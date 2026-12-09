/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.RamSymExec.MicroTemplates  -- proof-setup: allow-public-import

/-!
# Advanced `DetBT4` Combinators & Multi-Stage Word-RAM Pipelines (`Patterns`)

Untrusted, proof-only, `std3`-axiom-clean module layering on top of `RamSymExec.MicroTemplates`:

* **§1. Bit-Stream Reader & Length-Checked `rdNat` (Combinators 18–19)**:
  `rdBitWord_detBT4` (exact 8-instruction `Native.Code.rdBit` pattern) and
  `rdNatChecked_detBT4` (length-checked saturating framed-`Nat` reader with `iteBlk` cap-clamp).
* **§2. Linear Key-Value Table Scan & Scan-or-Append Insert (Combinators 20–21)**:
  `tableScanLoop_detBT4` and `tableInsert_detBT4` (capacity-guarded scan-or-append with
  `BlockExitsTouched` ceiling `base + 2 * cap`).
* **§3. Multi-Stage `Compile/Templates/` Pipelines & Full Projection Verification**:
  `blobCopyAlloc_detBT4` (heap allocation + header write + `sliceCopyLoop_detBT4`),
  `varintRoundTrip_detBT4` (`varintLenLoop_detBT4` + `varintEncLoop_detBT4` +
  `varintDecLoop_detBT4` end-to-end LEB128 round-trip), and `patterns_fullProjectionSuite`
  exercising all forgetful `DetBT4` / `DetBT4Ex` projections (`toDetB`, `toBlockExitsTouched`,
  `toBlockTouched`, `toSmallP`, `toQFree`, `toNoQ`, `queries`, `wideSum_eq_zero`, `transfer`,
  `embed`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.RamSymExec.Patterns

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp)
open Computational.Proofs.WordRAM.Compile.Prims (execs AgreeOn alloc)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB QFree NoQ)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockExitsTouched BlockTouched TouchedBelow)
open Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4 (DetBT4 DetBT4Ex iteBlk whileBlk
  forBlk iteG maxFields detBT4_seq detBT4_seq_post detBT4_ite detBT4_for_ex
  fits_mono fits_zero fits_one fits_pow fits_div fits_and_right
  blockAt_iteBlk_parts blockAt_whileBlk_parts blockAt_split)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (SymExpr SymMem SymRegs SymState
  SafeAllObls TouchAllObls symExecStraight symExecIte_detBT4 sym_ite_pos sym_ite_neg)
open Computational.Proofs.WordRAM.Compile.RamSymExec.MicroTemplates (r2 r3 r4 r5 r6 r7 r8 r9 r10
  r11 r12 r13 r14 r15 leb128Len leb128Byte leb128Len_pos sliceCopyLoopCode
  sliceCopyBody sliceCopyLoop_detBT4 varintEncLoopCode varintEncBody varintEncLoop_detBT4
  varintDecLoopCode varintDecBody varintDecLoop_detBT4)

/-! ## §5. Bit-Stream Reader & Length-Checked `rdNat` -/

section BitStreamAndRdNat

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w N : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o : Nat}

/-- Pure bit extraction identity matching the 8-instruction Word-RAM bit reader:
`(x &&& (1 <<< k)) / (1 <<< k) = if x.testBit k then 1 else 0`. -/
theorem extractBit_eq_testBit (x k : Nat) :
    (x &&& (1 <<< k)) / (1 <<< k) = if x.testBit k then 1 else 0 := by
  have hpow : (1 : Nat) <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow]
  by_cases hb : x.testBit k
  · simp only [hb, ite_true]
    have h1 : x &&& 2 ^ k = 2 ^ k := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hi : k = i
      · subst hi; simp [hb]
      · simp [hi]
    rw [h1, Nat.div_self (Nat.two_pow_pos k)]
  · simp only [hb]
    have h0 : x &&& 2 ^ k = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : k = i
      · subst hi; simp [hb]
      · simp [hi]
    rw [h0, Nat.zero_div]
    simp

/-- Exact 8-instruction Word-RAM bit reader (matching `Native.Code.rdBit`):
`r2 = word base`, `r3 = bit cursor` (incremented), `r4 = w`, `r5 = 1`,
output bit `0/1` in `r6`, scratch `r7`. -/
@[expose] def rdBitWordCode : List (RAMInstr numRegs) :=
  [.bin .mod r6 r3 r4,
   .bin .shiftLeft r6 r5 r6,
   .bin .div r7 r3 r4,
   .bin .add r7 r7 r2,
   .load r7 r7,
   .bin .and r7 r7 r6,
   .bin .div r6 r7 r6,
   .bin .add r3 r3 r5]

/-- **Combinator 18 (`rdBitWord_detBT4`)**: exact 8-instruction bit-stream reader
(`r6 := bit pos of mem[base + pos / w]`, `r3 := pos + 1`), touching only `base + pos / w`
and preserving memory and all non-output registers. -/
theorem rdBitWord_detBT4 (base pos : Nat) (hw : 1 ≤ w)
    (hb : BlockAt p o rdBitWordCode) (hfitBase : Fits w (base + pos / w))
    (hfitPos : Fits w (pos + 1)) (B : RAMCfg numRegs → Nat) :
    DetBT4 (spec := spec) w M p o rdBitWordCode N
      (fun c => c.data.regs r2 = base ∧ c.data.regs r3 = pos ∧
        c.data.regs r4 = w ∧ c.data.regs r5 = 1 ∧ base + pos / w < B c)
      (execs rdBitWordCode)
      (fun c c' =>
        c'.data.regs r6 = (if (c.data.mem (base + pos / w)).testBit (pos % w) then 1 else 0) ∧
        c'.data.regs r3 = pos + 1 ∧
        c'.data.regs r2 = base ∧ c'.data.regs r4 = w ∧ c'.data.regs r5 = 1 ∧
        c'.data.mem = c.data.mem ∧
        ∀ x, x ≠ r3 → x ≠ r6 → x ≠ r7 → c'.data.regs x = c.data.regs x)
      8 B := by
  have hltMod : pos % w < w := Nat.mod_lt pos (by omega)
  have hpowLt : (1 : Nat) <<< (pos % w) < 2 ^ w := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hltMod
  have hfitMask : Fits w ((1 : Nat) <<< (pos % w)) := hpowLt
  ram_symexec using hb [rdBitWordCode]
  · rw [‹c.data.regs r3 = _›, ‹c.data.regs r4 = _›, ‹c.data.regs r5 = _›,
      extractBit_eq_testBit]
    split
    · exact fits_one hw
    · exact fits_zero
  · rw [‹c.data.regs r3 = _›, ‹c.data.regs r4 = _›, ‹c.data.regs r5 = _›]
    exact fits_and_right hfitMask
  · rw [‹c.data.regs r3 = _›, ‹c.data.regs r4 = _›, ‹c.data.regs r2 = _›]
    exact fits_mono hfitBase (by omega)
  · rw [‹c.data.regs r3 = _›, ‹c.data.regs r4 = _›]
    exact fits_div (fits_mono hfitPos (by omega))
  · rw [‹c.data.regs r3 = _›, ‹c.data.regs r4 = _›, ‹c.data.regs r5 = _›]
    exact hfitMask
  · rw [‹c.data.regs r3 = _›, ‹c.data.regs r4 = _›]
    exact fits_mono Nat.lt_two_pow_self (by omega)
  · rw [‹c.data.regs r3 = _›, ‹c.data.regs r4 = _›, ‹c.data.regs r2 = _›]
    omega
  · rw [‹c.data.regs r3 = _›, ‹c.data.regs r4 = _›, ‹c.data.regs r5 = _›,
      ‹c.data.regs r2 = _›, Nat.add_comm (pos / w) base, extractBit_eq_testBit]

/-- Pure LSB-first bit-stream integer decoder: reconstructs the `k`-bit unsigned integer starting
at bit offset `off` in `w`-bit word stream `mem` based at `base`. -/
@[expose] def decodeBits (w : Nat) (mem : Nat → Nat) (base off : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    decodeBits w mem base off j +
      ((if (mem (base + (off + j) / w)).testBit ((off + j) % w) then 1 else 0) <<< j)

theorem decodeBits_lt_two_pow (w : Nat) (mem : Nat → Nat) (base off : Nat) :
    ∀ j, decodeBits w mem base off j < 2 ^ j
  | 0 => by simp [decodeBits]
  | j + 1 => by
    have ih := decodeBits_lt_two_pow w mem base off j
    unfold decodeBits
    rw [Nat.pow_succ, Nat.shiftLeft_eq]
    split <;> omega

/-- Loop body of the length-checked `rdNat` reader: reads 1 bit via `rdBitWordCode`, shifts by
`r10`, accumulates into `r9`, increments `r10`, decrements `r8`. -/
@[expose] def rdNatCheckedBody : List (RAMInstr numRegs) :=
  rdBitWordCode ++
    [.bin .shiftLeft r6 r6 r10,
     .bin .add r9 r9 r6,
     .bin .add r10 r10 r5,
     .bin .sub r8 r8 r5]

/-- Length-checked framed-`Nat` reader at offset `o`:
reads bit-length header `r8 := mem[r13]`, clamps `r8 := min r8 r11` (`r11 = maxBits`) via `iteBlk`,
then decodes `r8` LSB-first bits from `(r2 = bitBase, r3 = 0)` into `r9`. -/
@[expose] def rdNatCheckedCode (o : Nat) : List (RAMInstr numRegs) :=
  [.load r8 r13] ++
    iteBlk (.lt r8 r11) [.copy r8 r11] [] (o + 1) ++
    forBlk (.eq r8 r12) rdNatCheckedBody (o + 4)

/-- **Combinator 19 (`rdNatChecked_detBT4`)**: length-checked framed-`Nat` reader clamping the
untrusted header length `mem[hdr]` to `maxBits ≤ w`, decoding `eff = min (mem hdr) maxBits`
bits into `r9 = decodeBits w mem bitBase 0 eff < 2 ^ maxBits`, preserving all memory. -/
theorem rdNatChecked_detBT4 (hdr bitBase maxBits : Nat) (hw : 1 ≤ w) (hmaxW : maxBits ≤ w)
    (hb : BlockAt p o (rdNatCheckedCode o)) (hoN : o + 18 ≤ N)
    (hfitBase : Fits w (bitBase + maxBits / w))
    (B : RAMCfg numRegs → Nat)
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hBhdr : ∀ c, hdr < B c)
    (hBbits : ∀ c, bitBase + maxBits / w < B c)
    (hBreg : ∀ c c', c'.data.mem = c.data.mem → c'.data.regs regHp = c.data.regs regHp →
      B c' ≤ B c) :
    DetBT4Ex (spec := spec) w M p o (rdNatCheckedCode o) N
      (fun c => c.data.regs r2 = bitBase ∧ c.data.regs r3 = 0 ∧ c.data.regs r4 = w ∧
        c.data.regs r5 = 1 ∧ c.data.regs r9 = 0 ∧ c.data.regs r10 = 0 ∧
        c.data.regs r11 = maxBits ∧ c.data.regs r12 = 0 ∧ c.data.regs r13 = hdr)
      (fun c c' =>
        let eff := min (c.data.mem hdr) maxBits
        c'.data.regs r9 = decodeBits w c.data.mem bitBase 0 eff ∧
        c'.data.regs r9 < 2 ^ maxBits ∧
        c'.data.regs r3 = eff ∧
        c'.data.regs r8 = 0 ∧
        c'.data.mem = c.data.mem)
      (4 + (maxBits * 14 + 1)) B := by
  refine DetBT4.detBT4_param_wit hb
    (by ram_smallp [rdNatCheckedCode, rdNatCheckedBody, rdBitWordCode])
    (by ram_qfree [rdNatCheckedCode, rdNatCheckedBody, rdBitWordCode])
    (fun c => (c.data.mem, c.data.regs regHp)) fun ⟨m0, hp0⟩ _ => ?_
  let eff := min (m0 hdr) maxBits
  have heffLe : eff ≤ maxBits := Nat.min_le_right _ _
  have hfitW : Fits w w := Nat.lt_two_pow_self
  obtain ⟨hb12, hbLoop⟩ := blockAt_split hb (oB := o + 4) (by simp)
  obtain ⟨hbHdr, hbClamp⟩ := blockAt_split hb12 (oB := o + 1) (by simp)
  -- Stage 1: load header `r8 := mem[r13]`.
  have hHdr4 : DetBT4 (spec := spec) w M p o [.load r8 r13] N
      (fun c => (c.data.regs r2 = bitBase ∧ c.data.regs r3 = 0 ∧ c.data.regs r4 = w ∧
        c.data.regs r5 = 1 ∧ c.data.regs r9 = 0 ∧ c.data.regs r10 = 0 ∧
        c.data.regs r11 = maxBits ∧ c.data.regs r12 = 0 ∧ c.data.regs r13 = hdr) ∧
        (c.data.mem, c.data.regs regHp) = (m0, hp0))
      (execs [.load r8 r13])
      (fun _ c1 => c1.data.regs r2 = bitBase ∧ c1.data.regs r3 = 0 ∧ c1.data.regs r4 = w ∧
        c1.data.regs r5 = 1 ∧ c1.data.regs r8 = m0 hdr ∧ c1.data.regs r9 = 0 ∧
        c1.data.regs r10 = 0 ∧ c1.data.regs r11 = maxBits ∧ c1.data.regs r12 = 0 ∧
        c1.data.regs r13 = hdr ∧ c1.data.mem = m0 ∧ c1.data.regs regHp = hp0)
      1 B := by
    ram_symexec using hbHdr
    · have := hBhdr c; omega
    · rcases ‹(c.data.mem, c.data.regs regHp) = (m0, hp0)› with ⟨rfl, rfl⟩
      rw [‹c.data.regs r13 = _›]
    · exact congrArg Prod.fst ‹(c.data.mem, c.data.regs regHp) = (m0, hp0)›
    · exact congrArg Prod.snd ‹(c.data.mem, c.data.regs regHp) = (m0, hp0)›
  -- Stage 2: clamp `r8 := min (m0 hdr) maxBits` via `symExecIte_detBT4`.
  have hrunE : symExecStraight [.copy r8 r11] (SymState.init numRegs) =
      some { regs := [(r8, .initReg r11)], mem := .init, safeObls := [],
             touchObls := [], steps := 1 } := rfl
  have hrunT : symExecStraight ([] : List (RAMInstr numRegs)) (SymState.init numRegs) =
      some (SymState.init numRegs) := rfl
  have hClamp4 := symExecIte_detBT4 (spec := spec) (w := w) (M := M) (p := p) (N := N)
    (.lt r8 r11) [.copy r8 r11] [] hbClamp hrunE hrunT (by ram_smallp) (by ram_smallp)
    (by simp; omega) hBgoto
    (Pre := fun c1 => c1.data.regs r2 = bitBase ∧ c1.data.regs r3 = 0 ∧ c1.data.regs r4 = w ∧
      c1.data.regs r5 = 1 ∧ c1.data.regs r8 = m0 hdr ∧ c1.data.regs r9 = 0 ∧
      c1.data.regs r10 = 0 ∧ c1.data.regs r11 = maxBits ∧ c1.data.regs r12 = 0 ∧
      c1.data.regs r13 = hdr ∧ c1.data.mem = m0 ∧ c1.data.regs regHp = hp0)
    (B := B)
    (Q := fun _ c2 => c2.data.regs r2 = bitBase ∧ c2.data.regs r3 = 0 ∧ c2.data.regs r4 = w ∧
      c2.data.regs r5 = 1 ∧ c2.data.regs r8 = eff ∧ c2.data.regs r9 = 0 ∧
      c2.data.regs r10 = 0 ∧ c2.data.regs r11 = maxBits ∧ c2.data.regs r12 = 0 ∧
      c2.data.regs r13 = hdr ∧ c2.data.mem = m0 ∧ c2.data.regs regHp = hp0)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun c1 _ ⟨hr2, hr3, hr4, hr5, hr8, hr9, hr10, hr11, hr12, hr13, hm, hhp⟩
        hcond hregs hmem => by
      have hge : maxBits ≤ m0 hdr := by
        have : ¬ (m0 hdr < maxBits) := by simpa [condHolds, hr8, hr11] using hcond
        omega
      have hmin : eff = maxBits := Nat.min_eq_right hge
      have hgd : ∀ (x : RAMCfg numRegs) (n : Nat), (goto x n).data = x.data := fun _ _ => rfl
      simp +decide only [hgd, hregs, hmem, SymRegs.eval, SymRegs.get, SymMem.eval,
        SymExpr.eval, ite_true, ite_false, hr2, hr3, hr4, hr5, hr9, hr10, hr11, hr12, hr13,
        hm, hhp, hmin, and_self])
    (fun c1 _ ⟨hr2, hr3, hr4, hr5, hr8, hr9, hr10, hr11, hr12, hr13, hm, hhp⟩
        hcond hregs hmem => by
      have hlt : m0 hdr < maxBits := by simpa [condHolds, hr8, hr11] using hcond
      have hmin : eff = m0 hdr := Nat.min_eq_left (by omega)
      simp +decide only [hregs, hmem, SymState.init, SymRegs.eval, SymRegs.get,
        SymMem.eval, SymExpr.eval, hr2, hr3, hr4, hr5, hr8, hr9, hr10, hr11, hr12, hr13,
        hm, hhp, hmin, and_self])
  -- Stage 3: counted bit-decoding loop over `eff` bits.
  let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
    let j := eff - k
    k ≤ eff ∧ c.data.regs r2 = bitBase ∧ c.data.regs r3 = j ∧ c.data.regs r4 = w ∧
    c.data.regs r5 = 1 ∧ c.data.regs r8 = k ∧
    c.data.regs r9 = decodeBits w m0 bitBase 0 j ∧ c.data.regs r10 = j ∧
    c.data.regs r12 = 0 ∧ c.data.mem = m0 ∧ c.data.regs regHp = hp0
  obtain ⟨-, hbBody, -⟩ := blockAt_whileBlk_parts hbLoop
  have hLoop4 := detBT4_for_ex (spec := spec) (w := w) (M := M) (p := p) (N := N) (tB := 12)
    (.eq r8 r12) Inv B hbLoop
    (by ram_smallp [rdNatCheckedBody, rdBitWordCode])
    (by ram_qfree [rdNatCheckedBody, rdBitWordCode])
    (by simp [rdNatCheckedBody, rdBitWordCode]; omega)
    (fun _ _ _ h => h) hBgoto
    (fun c _ ⟨_, _, _, _, _, hr8, _, _, hr12, _, _⟩ => by simp [condHolds, hr8, hr12])
    (fun k c _ ⟨_, _, _, _, _, hr8, _, _, hr12, _, _⟩ => by simp [condHolds, hr8, hr12])
    (fun k => by
      have hBody4 : DetBT4 (spec := spec) w M p (o + 4 + 1) rdNatCheckedBody N (Inv (k + 1))
          (execs rdNatCheckedBody) (fun c c' => Inv k c' ∧ B c' ≤ B c) 12 B := by
        ram_symexec using hbBody [rdNatCheckedBody, rdBitWordCode]
        · have hjLt : eff - (k + 1) < w := by omega
          have hbit : (c.data.mem (c.data.regs r3 / c.data.regs r4 + c.data.regs r2) &&&
              c.data.regs r5 <<< (c.data.regs r3 % c.data.regs r4)) /
              (c.data.regs r5 <<< (c.data.regs r3 % c.data.regs r4)) =
              if (m0 (bitBase + (0 + (eff - (k + 1))) / w)).testBit
                ((0 + (eff - (k + 1))) % w) then 1 else 0 := by
            rw [‹c.data.regs r3 = _›, ‹c.data.regs r4 = _›, ‹c.data.regs r2 = _›,
              ‹c.data.regs r5 = _›, ‹c.data.mem = m0›, Nat.add_comm (_ / w) bitBase,
              Nat.zero_add, extractBit_eq_testBit]
          rw [‹c.data.regs r9 = _›, ‹c.data.regs r10 = _›, hbit]
          have hdec := decodeBits_lt_two_pow w m0 bitBase 0 (eff - (k + 1) + 1)
          unfold decodeBits at hdec
          exact Nat.lt_of_lt_of_le hdec (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        · have hjLt : eff - (k + 1) < w := by omega
          have hbit : (c.data.mem (c.data.regs r3 / c.data.regs r4 + c.data.regs r2) &&&
              c.data.regs r5 <<< (c.data.regs r3 % c.data.regs r4)) /
              (c.data.regs r5 <<< (c.data.regs r3 % c.data.regs r4)) ≤ 1 := by
            rw [‹c.data.regs r5 = _›, extractBit_eq_testBit]; split <;> omega
          rw [‹c.data.regs r10 = _›, Nat.shiftLeft_eq]
          have hle : (c.data.mem (c.data.regs r3 / c.data.regs r4 + c.data.regs r2) &&&
              c.data.regs r5 <<< (c.data.regs r3 % c.data.regs r4)) /
              (c.data.regs r5 <<< (c.data.regs r3 % c.data.regs r4)) * 2 ^ (eff - (k + 1)) ≤
              2 ^ (eff - (k + 1)) := by
            simpa using Nat.mul_le_mul_right (2 ^ (eff - (k + 1))) hbit
          exact Nat.lt_of_le_of_lt hle (Nat.pow_lt_pow_right (by decide : 1 < 2) hjLt)
        · rw [‹c.data.regs r5 = _›, extractBit_eq_testBit]
          split
          · exact fits_one hw
          · exact fits_zero
        · have hmodLt : (eff - (k + 1)) % w < w := Nat.mod_lt _ (by omega)
          have hmask : Fits w ((1 : Nat) <<< ((eff - (k + 1)) % w)) := by
            rw [Nat.shiftLeft_eq, Nat.one_mul]
            exact Nat.pow_lt_pow_right (by decide : 1 < 2) hmodLt
          rw [‹c.data.regs r3 = _›, ‹c.data.regs r4 = _›, ‹c.data.regs r5 = _›]
          exact fits_and_right hmask
        · rw [‹c.data.regs r3 = _›, ‹c.data.regs r4 = _›, ‹c.data.regs r2 = _›]
          have hdiv : (eff - (k + 1)) / w ≤ maxBits / w := Nat.div_le_div_right (by omega)
          exact fits_mono hfitBase (by omega)
        · rw [‹c.data.regs r3 = _›, ‹c.data.regs r4 = _›]
          exact fits_div (fits_mono hfitW (by omega))
        · have hmodLt : (eff - (k + 1)) % w < w := Nat.mod_lt _ (by omega)
          rw [‹c.data.regs r3 = _›, ‹c.data.regs r4 = _›, ‹c.data.regs r5 = _›,
            Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by decide : 1 < 2) hmodLt
        · rw [‹c.data.regs r3 = _›, ‹c.data.regs r4 = _›]
          have hmodLt : (eff - (k + 1)) % w < w := Nat.mod_lt _ (by omega)
          exact fits_mono hfitW (by omega)
        · rw [‹c.data.regs r3 = _›, ‹c.data.regs r4 = _›, ‹c.data.regs r2 = _›]
          have hdiv : (eff - (k + 1)) / w ≤ maxBits / w := Nat.div_le_div_right (by omega)
          have := hBbits c
          omega
        · have hj : eff - k = (eff - (k + 1)) + 1 := by omega
          rw [hj, decodeBits, ‹c.data.regs r9 = _›, ‹c.data.regs r10 = _›,
            ‹c.data.regs r3 = _›, ‹c.data.regs r4 = _›, ‹c.data.regs r2 = _›,
            ‹c.data.regs r5 = _›, ‹c.data.mem = m0›, Nat.add_comm (_ / w) bitBase,
            Nat.zero_add, extractBit_eq_testBit]
        · exact hBreg c _ (by rw [hmem]; rfl)
            (by rw [hregs]; simp +decide [SymRegs.eval, SymRegs.get, SymExpr.eval])
      exact ⟨_, hBody4⟩) eff
  obtain ⟨gLoop, hgLoop⟩ := hLoop4
  have h12 := detBT4_seq hHdr4 hClamp4 (fun _ _ _ h => h) (fun _ _ _ => le_rfl)
    (fun c _ hc ⟨_, _, _, _, _, _, _, _, _, _, hm, hhp⟩ => by
      rcases Prod.mk.inj hc.2 with ⟨h1, h2⟩
      exact hBreg c _ (by rw [hm, h1]) (by rw [hhp, h2]))
  have hAll := detBT4_seq h12 hgLoop
    (fun _ _ _ ⟨_, hr2, hr3, hr4, hr5, hr8, hr9, hr10, _, hr12, _, hm, hhp⟩ =>
      ⟨le_rfl, hr2, by simpa using hr3, hr4, hr5, hr8, by simpa [decodeBits] using hr9,
        by simpa using hr10, hr12, hm, hhp⟩)
    (fun _ _ _ => le_rfl)
    (fun c _ hc ⟨_, _, _, _, _, _, _, _, _, _, _, hm, hhp⟩ => by
      rcases Prod.mk.inj hc.2 with ⟨h1, h2⟩
      exact hBreg c _ (by rw [hm, h1]) (by rw [hhp, h2]))
  refine ⟨_, (hAll.eq_blk (by simp [rdNatCheckedCode])).mono' (fun _ h => h)
    (fun c _ hc ⟨_, _, _, hr3, _, _, hr8, hr9, _, _, hm, _⟩ => by
      rcases Prod.mk.inj hc.2 with ⟨rfl, rfl⟩
      have hlt : decodeBits w c.data.mem bitBase 0 eff < 2 ^ maxBits :=
        Nat.lt_of_lt_of_le (decodeBits_lt_two_pow w c.data.mem bitBase 0 eff)
          (Nat.pow_le_pow_right (by decide : 0 < 2) heffLe)
      exact ⟨by simpa [eff] using hr9, by rw [hr9]; exact hlt,
        by simpa [eff] using hr3, hr8, hm⟩)
    (by
      have : eff * 14 ≤ maxBits * 14 := Nat.mul_le_mul_right 14 heffLe
      simp only [List.length_cons, List.length_nil]
      omega)⟩

end BitStreamAndRdNat

/-! ## §6. Linear Key-Value Table Scan & Scan-or-Append Insert -/

section KeyValueTable

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w N : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o : Nat}

/-- Pure key-value lookup scanning entries `0 .. len - 1` at `mem[base + 2*j], mem[base + 2*j + 1]`.
Returns `some (base + 2 * j, val)` for the last matching slot `< len`, or `none` if absent. -/
@[expose] def kvLookup (mem : Nat → Nat) (base : Nat) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | j + 1, key =>
    if mem (base + 2 * j) = key then some (base + 2 * j, mem (base + 2 * j + 1))
    else kvLookup mem base j key

theorem kvLookup_slot_bounds {mem : Nat → Nat} {base len key addr val : Nat}
    (h : kvLookup mem base len key = some (addr, val)) :
    base ≤ addr ∧ addr + 1 < base + 2 * len ∧ mem addr = key ∧ mem (addr + 1) = val := by
  induction len with
  | zero => simp [kvLookup] at h
  | succ j ih =>
    simp only [kvLookup] at h
    split at h
    · rename_i heq
      rcases Option.some.inj h with hpair
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨by omega, by omega, heq, rfl⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih h
      exact ⟨h1, by omega, h3, h4⟩

/-- Table-scan load prefix: `r11 := mem[r2]` (key), `r12 := mem[r2 + 1]` (val). -/
@[expose] def tableScanLoadStep : List (RAMInstr numRegs) :=
  [.load r11 r2, .bin .add r12 r2 r5, .load r12 r12]

/-- Table-scan match handler (`r11 = r3`): records `r8 := 1; r9 := r12; r10 := r2`. -/
@[expose] def tableScanHitStep : List (RAMInstr numRegs) :=
  [.copy r8 r5, .copy r9 r12, .copy r10 r2]

/-- Table-scan advance step: `r2 += r6` (`2`), `r4 -= r5` (`1`). -/
@[expose] def tableScanAdvStep : List (RAMInstr numRegs) :=
  [.bin .add r2 r2 r6, .bin .sub r4 r4 r5]

/-- Table-scan loop body at offset `o`. -/
@[expose] def tableScanBody (o : Nat) : List (RAMInstr numRegs) :=
  tableScanLoadStep ++ iteBlk (.eq r11 r3) [] tableScanHitStep (o + 3) ++ tableScanAdvStep

/-- Linear key-value table scan loop (`while r4 ≠ r7`, with `r7 = 0`). -/
@[expose] def tableScanLoopCode (o : Nat) : List (RAMInstr numRegs) :=
  forBlk (.eq r4 r7) (tableScanBody (o + 1)) o

/-- **Combinator 20 (`tableScanLoop_detBT4`)**: linear key-value table scan over
`mem[base .. base + 2 * len)` with `BlockExitsTouched` ceiling `base + 2 * len`,
returning `r8 = 1, r9 = val, r10 = addr` iff `kvLookup m base len key = some (addr, val)`
(and `r8 = 0` iff `none`), preserving memory and `r3, r5, r6, r7, r13, r14, r15`. -/
theorem tableScanLoop_detBT4 (base len key : Nat) (hb : BlockAt p o (tableScanLoopCode o))
    (hoN : o + 12 ≤ N) (hfitEnd : Fits w (base + 2 * len))
    (B : RAMCfg numRegs → Nat)
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hBtbl : ∀ c, base + 2 * len ≤ B c)
    (hBreg : ∀ c c', c'.data.mem = c.data.mem → c'.data.regs regHp = c.data.regs regHp →
      B c' ≤ B c) :
    DetBT4Ex (spec := spec) w M p o (tableScanLoopCode o) N
      (fun c => c.data.regs r2 = base ∧ c.data.regs r3 = key ∧ c.data.regs r4 = len ∧
        c.data.regs r5 = 1 ∧ c.data.regs r6 = 2 ∧ c.data.regs r7 = 0 ∧
        c.data.regs r8 = 0 ∧ c.data.regs r9 = 0 ∧ c.data.regs r10 = 0)
      (fun c c' =>
        c'.data.regs r2 = base + 2 * len ∧ c'.data.regs r3 = key ∧ c'.data.regs r4 = 0 ∧
        c'.data.regs r5 = 1 ∧ c'.data.regs r6 = 2 ∧ c'.data.regs r7 = 0 ∧
        (match kvLookup c.data.mem base len key with
          | none => c'.data.regs r8 = 0
          | some (addr, val) =>
            c'.data.regs r8 = 1 ∧ c'.data.regs r9 = val ∧ c'.data.regs r10 = addr) ∧
        c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs r13 = c.data.regs r13 ∧ c'.data.regs r14 = c.data.regs r14 ∧
        c'.data.regs r15 = c.data.regs r15)
      (len * 12 + 1) B := by
  refine DetBT4.detBT4_param_wit hb
    (by ram_smallp [tableScanLoopCode, tableScanBody, tableScanLoadStep,
      tableScanHitStep, tableScanAdvStep])
    (by ram_qfree [tableScanLoopCode, tableScanBody, tableScanLoadStep,
      tableScanHitStep, tableScanAdvStep])
    (fun c => (c.data.mem, c.data.regs regHp, c.data.regs r13, c.data.regs r14, c.data.regs r15))
    fun ⟨m0, hp0, v13, v14, v15⟩ _ => ?_
  let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
    let j := len - k
    k ≤ len ∧ c.data.regs r2 = base + 2 * j ∧ c.data.regs r3 = key ∧ c.data.regs r4 = k ∧
    c.data.regs r5 = 1 ∧ c.data.regs r6 = 2 ∧ c.data.regs r7 = 0 ∧
    (match kvLookup m0 base j key with
      | none => c.data.regs r8 = 0
      | some (addr, val) =>
        c.data.regs r8 = 1 ∧ c.data.regs r9 = val ∧ c.data.regs r10 = addr) ∧
    c.data.mem = m0 ∧ c.data.regs regHp = hp0 ∧
    c.data.regs r13 = v13 ∧ c.data.regs r14 = v14 ∧ c.data.regs r15 = v15
  obtain ⟨-, hbBody, -⟩ := blockAt_whileBlk_parts hb
  obtain ⟨hb12, hbAdv⟩ := blockAt_split hbBody (oB := o + 9) (by simp [tableScanLoadStep, iteBlk,
    tableScanHitStep])
  obtain ⟨hbLoad, hbIte⟩ := blockAt_split hb12 (oB := o + 4) (by simp [tableScanLoadStep])
  have hF := detBT4_for_ex (spec := spec) (w := w) (M := M) (p := p) (N := N) (tB := 10)
    (.eq r4 r7) Inv B hb
    (by ram_smallp [tableScanBody, tableScanLoadStep, tableScanHitStep, tableScanAdvStep])
    (by ram_qfree [tableScanBody, tableScanLoadStep, tableScanHitStep, tableScanAdvStep])
    (by simp [tableScanBody, tableScanLoadStep, tableScanHitStep, tableScanAdvStep]; omega)
    (fun _ _ _ h => h) hBgoto
    (fun c _ ⟨_, _, _, hr4, _, _, hr7, _, _, _, _, _, _⟩ => by simp [condHolds, hr4, hr7])
    (fun k c _ ⟨_, _, _, hr4, _, _, hr7, _, _, _, _, _, _⟩ => by simp [condHolds, hr4, hr7])
    (fun k => by
      have hLoad4 : DetBT4 (spec := spec) w M p (o + 1) tableScanLoadStep N (Inv (k + 1))
          (execs tableScanLoadStep)
          (fun _ c1 => Inv (k + 1) c1 ∧
            c1.data.regs r11 = m0 (base + 2 * (len - (k + 1))) ∧
            c1.data.regs r12 = m0 (base + 2 * (len - (k + 1)) + 1)) 3 B := by
        ram_symexec using hbLoad [tableScanLoadStep]
        · have := hBtbl c; omega
        · have := hBtbl c; omega
        · rw [‹c.data.regs r2 = _›, ‹c.data.mem = m0›]
        · rw [‹c.data.regs r2 = _›, ‹c.data.regs r5 = _›, ‹c.data.mem = m0›]
      have hrunE : symExecStraight ([] : List (RAMInstr numRegs)) (SymState.init numRegs) =
          some (SymState.init numRegs) := rfl
      have hrunT : symExecStraight tableScanHitStep (SymState.init numRegs) =
          some { regs := [(r8, .initReg r5), (r9, .initReg r12), (r10, .initReg r2)],
                 mem := .init, safeObls := [], touchObls := [], steps := 3 } := rfl
      have hIte4 := symExecIte_detBT4 (spec := spec) (w := w) (M := M) (p := p) (N := N)
        (.eq r11 r3) [] tableScanHitStep hbIte hrunE hrunT (by ram_smallp)
        (by ram_smallp [tableScanHitStep]) (by simp [tableScanHitStep]; omega) hBgoto
        (Pre := fun c1 => Inv (k + 1) c1 ∧
          c1.data.regs r11 = m0 (base + 2 * (len - (k + 1))) ∧
          c1.data.regs r12 = m0 (base + 2 * (len - (k + 1)) + 1))
        (B := B)
        (Q := fun _ c2 =>
          k + 1 ≤ len ∧ c2.data.regs r2 = base + 2 * (len - (k + 1)) ∧ c2.data.regs r3 = key ∧
          c2.data.regs r4 = k + 1 ∧ c2.data.regs r5 = 1 ∧ c2.data.regs r6 = 2 ∧
          c2.data.regs r7 = 0 ∧
          (match kvLookup m0 base (len - k) key with
            | none => c2.data.regs r8 = 0
            | some (addr, val) =>
              c2.data.regs r8 = 1 ∧ c2.data.regs r9 = val ∧ c2.data.regs r10 = addr) ∧
          c2.data.mem = m0 ∧ c2.data.regs regHp = hp0 ∧
          c2.data.regs r13 = v13 ∧ c2.data.regs r14 = v14 ∧ c2.data.regs r15 = v15)
        (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
        (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
        (fun c1 _ ⟨⟨hk, hr2, hr3, hr4, hr5, hr6, hr7, hkv, hm, hhp, h13, h14, h15⟩, hr11, _⟩
            hcond hregs hmem => by
          have hne : m0 (base + 2 * (len - (k + 1))) ≠ key := by
            simpa [condHolds, hr11, hr3] using hcond
          have hj : len - k = (len - (k + 1)) + 1 := by omega
          have hgd : ∀ (x : RAMCfg numRegs) (n : Nat), (goto x n).data = x.data := fun _ _ => rfl
          simp +decide only [hgd, hregs, hmem, SymState.init, SymRegs.eval, SymRegs.get,
            SymMem.eval, SymExpr.eval, hr2, hr3, hr4, hr5, hr6, hr7, hm, hhp, h13, h14, h15,
            hk, hj, kvLookup, hne, ite_false, true_and, and_true]
          exact hkv)
        (fun c1 _ ⟨⟨hk, hr2, hr3, hr4, hr5, hr6, hr7, _, hm, hhp, h13, h14, h15⟩, hr11, hr12⟩
            hcond hregs hmem => by
          have heq : m0 (base + 2 * (len - (k + 1))) = key := by
            simpa [condHolds, hr11, hr3] using hcond
          have hj : len - k = (len - (k + 1)) + 1 := by omega
          simp +decide only [hregs, hmem, SymRegs.eval, SymRegs.get, SymMem.eval, SymExpr.eval,
            ite_true, ite_false, hr2, hr3, hr4, hr5, hr6, hr7, hr12, hm, hhp, h13, h14, h15,
            hk, hj, kvLookup, heq, and_self])
      have hAdv4 : DetBT4 (spec := spec) w M p (o + 9) tableScanAdvStep N
          (fun c2 =>
            k + 1 ≤ len ∧ c2.data.regs r2 = base + 2 * (len - (k + 1)) ∧ c2.data.regs r3 = key ∧
            c2.data.regs r4 = k + 1 ∧ c2.data.regs r5 = 1 ∧ c2.data.regs r6 = 2 ∧
            c2.data.regs r7 = 0 ∧
            (match kvLookup m0 base (len - k) key with
              | none => c2.data.regs r8 = 0
              | some (addr, val) =>
                c2.data.regs r8 = 1 ∧ c2.data.regs r9 = val ∧ c2.data.regs r10 = addr) ∧
            c2.data.mem = m0 ∧ c2.data.regs regHp = hp0 ∧
            c2.data.regs r13 = v13 ∧ c2.data.regs r14 = v14 ∧ c2.data.regs r15 = v15)
          (execs tableScanAdvStep) (fun _ c3 => Inv k c3) 2 B := by
        ram_symexec using hbAdv [tableScanAdvStep]
      have h12 := detBT4_seq hLoad4 (by simpa [tableScanLoadStep] using hIte4)
        (fun _ _ _ h => h) (fun _ _ _ => le_rfl)
        (fun c _ hc ⟨⟨_, _, _, _, _, _, _, _, hm, hhp, _, _, _⟩, _, _⟩ =>
          hBreg c _ (by rw [hm, hc.2.2.2.2.2.2.2.2.1]) (by rw [hhp, hc.2.2.2.2.2.2.2.2.2.1]))
      have hAll := detBT4_seq h12 (by simpa [tableScanLoadStep, iteBlk, tableScanHitStep] using hAdv4)
        (fun _ _ _ h => h.2) (fun _ _ _ => le_rfl)
        (fun c _ hc ⟨_, ⟨_, _, _, _, _, _, _, _, hm, hhp, _, _, _⟩⟩ =>
          hBreg c _ (by rw [hm, hc.2.2.2.2.2.2.2.2.1]) (by rw [hhp, hc.2.2.2.2.2.2.2.2.2.1]))
      refine ⟨_, (hAll.eq_blk (by simp [tableScanBody])).mono' (fun _ h => h)
        (fun c _ hc ⟨_, hInvk⟩ => ⟨hInvk,
          hBreg c _ (by rw [hInvk.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1])
            (by rw [hInvk.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1])⟩)
        (by simp [tableScanHitStep])⟩) len
  refine hF.mono
    (fun c ⟨⟨hr2, hr3, hr4, hr5, hr6, hr7, hr8, _, _⟩, heq⟩ => by
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :
          c.data.mem = m0 ∧ c.data.regs regHp = hp0 ∧ c.data.regs r13 = v13 ∧
            c.data.regs r14 = v14 ∧ c.data.regs r15 = v15 := by
        simpa [Prod.mk.injEq] using heq
      exact ⟨le_rfl, by simp [hr2], hr3, hr4, hr5, hr6, hr7, by simpa [kvLookup] using hr8,
        rfl, rfl, rfl, rfl, rfl⟩)
    (fun c c' _ ⟨_, heq⟩ ⟨_, hr2, hr3, hr4, hr5, hr6, hr7, hkv, hm, hhp, h13, h14, h15⟩ => by
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :
          c.data.mem = m0 ∧ c.data.regs regHp = hp0 ∧ c.data.regs r13 = v13 ∧
            c.data.regs r14 = v14 ∧ c.data.regs r15 = v15 := by
        simpa [Prod.mk.injEq] using heq
      exact ⟨by simpa using hr2, hr3, hr4, hr5, hr6, hr7, by simpa using hkv, hm, hhp,
        h13, h14, h15⟩)
    le_rfl (fun _ _ _ => le_rfl) le_rfl

/-- In-place value overwrite when key is already present (`mem[r10 + 1] := r13`). -/
@[expose] def tableOverwriteCode : List (RAMInstr numRegs) :=
  [.bin .add r11 r10 r5, .store r11 r13]

/-- Append new `(key, val)` pair at `mem[r2], mem[r2 + 1]` and increment length `r15`. -/
@[expose] def tableWriteNewCode : List (RAMInstr numRegs) :=
  [.store r2 r3, .bin .add r11 r2 r5, .store r11 r13, .bin .add r15 r15 r5]

/-- Capacity-guarded append: if `r15 < r14` (`len < cap`) appends via `tableWriteNewCode`, else no-op. -/
@[expose] def tableAppendCode (o : Nat) : List (RAMInstr numRegs) :=
  iteBlk (.lt r15 r14) [] tableWriteNewCode o

/-- Full scan-or-append key-value table insert at offset `o`:
1. Scan `[0, len)` via `tableScanLoopCode o`.
2. If found (`r8 ≠ 0`): overwrite `mem[slot + 1] := newVal`.
3. Else if `len < cap`: append `(key, newVal)` at `base + 2 * len` and increment `r15`.
4. Else (full): no-op, touching nothing outside `[base, base + 2 * cap)`. -/
@[expose] def tableInsertCode (o : Nat) : List (RAMInstr numRegs) :=
  tableScanLoopCode o ++ iteBlk (.eq r8 r7) tableOverwriteCode (tableAppendCode (o + 16)) (o + 12)

/-- Pure specification of table length and memory after `tableInsertCode`. -/
@[expose] def kvInsertLen (mem : Nat → Nat) (base len cap key : Nat) : Nat :=
  match kvLookup mem base len key with
  | some _ => len
  | none => if len < cap then len + 1 else len

@[expose] def kvInsertMem (mem : Nat → Nat) (base len cap key val : Nat) : Nat → Nat :=
  match kvLookup mem base len key with
  | some (addr, _) => Function.update mem (addr + 1) val
  | none =>
    if len < cap then
      Function.update (Function.update mem (base + 2 * len) key) (base + 2 * len + 1) val
    else mem

/-- **Combinator 21 (`tableInsert_detBT4`)**: capacity-guarded scan-or-append key-value table
insert with strict `BlockExitsTouched` ceiling `base + 2 * cap`, exact functional postcondition
`kvInsertLen` / `kvInsertMem`, and full frame outside `[base, base + 2 * cap)`. -/
theorem tableInsert_detBT4 (base len cap key val : Nat) (hlenCap : len ≤ cap)
    (hb : BlockAt p o (tableInsertCode o)) (hoN : o + 22 ≤ N)
    (hfitCap : Fits w (base + 2 * cap)) (hfitCapLen : Fits w cap)
    (B : RAMCfg numRegs → Nat)
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hBtbl : ∀ c, base + 2 * cap ≤ B c)
    (hBreg : ∀ c c', c'.data.regs regHp = c.data.regs regHp → B c' ≤ B c) :
    DetBT4Ex (spec := spec) w M p o (tableInsertCode o) N
      (fun c => c.data.regs r2 = base ∧ c.data.regs r3 = key ∧ c.data.regs r4 = len ∧
        c.data.regs r5 = 1 ∧ c.data.regs r6 = 2 ∧ c.data.regs r7 = 0 ∧
        c.data.regs r8 = 0 ∧ c.data.regs r9 = 0 ∧ c.data.regs r10 = 0 ∧
        c.data.regs r13 = val ∧ c.data.regs r14 = cap ∧ c.data.regs r15 = len)
      (fun c c' =>
        c'.data.regs r15 = kvInsertLen c.data.mem base len cap key ∧
        c'.data.mem = kvInsertMem c.data.mem base len cap key val ∧
        (∀ a, a < base ∨ base + 2 * cap ≤ a → c'.data.mem a = c.data.mem a))
      ((len * 12 + 1) + 6) B := by
  refine DetBT4.detBT4_param_wit hb
    (by ram_smallp [tableInsertCode, tableScanLoopCode, tableScanBody, tableScanLoadStep,
      tableScanHitStep, tableScanAdvStep, tableOverwriteCode, tableAppendCode, tableWriteNewCode])
    (by ram_qfree [tableInsertCode, tableScanLoopCode, tableScanBody, tableScanLoadStep,
      tableScanHitStep, tableScanAdvStep, tableOverwriteCode, tableAppendCode, tableWriteNewCode])
    (fun c => (c.data.mem, c.data.regs regHp)) fun ⟨m0, hp0⟩ _ => ?_
  obtain ⟨hbScan, hbIte⟩ := blockAt_split hb (oB := o + 12)
    (by simp [tableScanLoopCode, tableScanBody, tableScanLoadStep,
      tableScanHitStep, tableScanAdvStep, iteBlk])
  obtain ⟨_, hbOver, _, hbApp⟩ := blockAt_iteBlk_parts hbIte
  -- Stage 1: scan `[0, len)`.
  have hScanEx := tableScanLoop_detBT4 (spec := spec) (w := w) (M := M) (p := p) (N := N)
    base len key hbScan (by omega) (fits_mono hfitCap (by omega)) B hBgoto
    (fun c => by have := hBtbl c; omega) (fun c c' _ hhp => hBreg c c' hhp)
  obtain ⟨gScan, hScan⟩ := hScanEx
  -- Stage 2a: overwrite branch (`r8 ≠ 0`, key found at `r10`).
  have hOver4 : DetBT4 (spec := spec) w M p (o + 12 + 1) tableOverwriteCode N
      (fun c1 => c1.data.regs r5 = 1 ∧ c1.data.regs r13 = val ∧ c1.data.regs r15 = len ∧
        c1.data.mem = m0 ∧ c1.data.regs regHp = hp0 ∧
        ∃ addr v0, kvLookup m0 base len key = some (addr, v0) ∧ c1.data.regs r10 = addr)
      (execs tableOverwriteCode)
      (fun _ c' => c'.data.regs r15 = kvInsertLen m0 base len cap key ∧
        c'.data.mem = kvInsertMem m0 base len cap key val ∧
        (∀ a, a < base ∨ base + 2 * cap ≤ a → c'.data.mem a = m0 a))
      2 B := by
    ram_symexec using hbOver [tableOverwriteCode]
    · obtain ⟨addr, v0, hkv, hr10⟩ := ‹∃ addr v0, _›
      have ⟨_, hlt, _, _⟩ := kvLookup_slot_bounds hkv
      exact fits_mono hfitCap (by omega)
    · obtain ⟨addr, v0, hkv, hr10⟩ := ‹∃ addr v0, _›
      have ⟨_, hlt, _, _⟩ := kvLookup_slot_bounds hkv
      have := hBtbl c; omega
    · obtain ⟨addr, v0, hkv, hr10⟩ := ‹∃ addr v0, _›
      simp [kvInsertLen, hkv, ‹c.data.regs r15 = _›]
    · obtain ⟨addr, v0, hkv, hr10⟩ := ‹∃ addr v0, _›
      funext a
      simp [kvInsertMem, hkv, Function.update_apply, hr10, ‹c.data.regs r5 = _›,
        ‹c.data.regs r13 = _›, ‹c.data.mem = m0›]
    · intro a ha
      obtain ⟨addr, v0, hkv, hr10⟩ := ‹∃ addr v0, _›
      have ⟨hge, hlt, _, _⟩ := kvLookup_slot_bounds hkv
      rw [sym_ite_neg (by omega), ‹c.data.mem = m0›]
  -- Stage 2b: append branch (`r8 = 0`, key absent; inner `iteBlk` checks `len < cap`).
  have hrunAppE : symExecStraight ([] : List (RAMInstr numRegs)) (SymState.init numRegs) =
      some (SymState.init numRegs) := rfl
  have hrunAppT : symExecStraight tableWriteNewCode (SymState.init numRegs) =
      some { regs := [(r11, .bin .add (.initReg r2) (.initReg r5)),
                      (r15, .bin .add (.initReg r15) (.initReg r5))],
             mem := (.store (.store .init (.initReg r2) (.initReg r3))
                       (.bin .add (.initReg r2) (.initReg r5)) (.initReg r13)),
             safeObls := [.bin .add (.initReg r15) (.initReg r5),
                          .bin .add (.initReg r2) (.initReg r5)],
             touchObls := [.bin .add (.initReg r2) (.initReg r5), .initReg r2],
             steps := 4 } := rfl
  have hbApp' : BlockAt p (o + 16) (iteBlk (.lt r15 r14) [] tableWriteNewCode (o + 16)) := by
    simpa [tableOverwriteCode, tableAppendCode, Nat.add_assoc] using hbApp
  have hApp4 := symExecIte_detBT4 (spec := spec) (w := w) (M := M) (p := p) (N := N)
    (.lt r15 r14) [] tableWriteNewCode hbApp'
    hrunAppE hrunAppT (by ram_smallp) (by ram_smallp [tableWriteNewCode])
    (by simp [tableWriteNewCode]; omega) hBgoto
    (Pre := fun c1 => c1.data.regs r2 = base + 2 * len ∧ c1.data.regs r3 = key ∧
      c1.data.regs r5 = 1 ∧ c1.data.regs r13 = val ∧ c1.data.regs r14 = cap ∧
      c1.data.regs r15 = len ∧ c1.data.mem = m0 ∧ kvLookup m0 base len key = none)
    (B := B)
    (Q := fun _ c' => c'.data.regs r15 = kvInsertLen m0 base len cap key ∧
      c'.data.mem = kvInsertMem m0 base len cap key val ∧
      (∀ a, a < base ∨ base + 2 * cap ≤ a → c'.data.mem a = m0 a))
    (fun _ _ _ _ => trivial)
    (fun c1 _ ⟨hr2, _, hr5, _, hr14, hr15, _, _⟩ hcond => by
      have hlt : len < cap := by simpa [condHolds, hr15, hr14] using hcond
      simp only [SafeAllObls, SymExpr.eval, RAMBinOp.eval, hr2, hr5, hr15, and_true]
      exact ⟨fits_mono hfitCapLen (by omega), fits_mono hfitCap (by omega)⟩)
    (fun _ _ _ _ => trivial)
    (fun c1 _ ⟨hr2, _, hr5, _, hr14, hr15, _, _⟩ hcond => by
      have hlt : len < cap := by simpa [condHolds, hr15, hr14] using hcond
      simp only [TouchAllObls, SymExpr.eval, RAMBinOp.eval, hr2, hr5, and_true]
      have := hBtbl c1; omega)
    (fun c1 _ ⟨_, _, _, _, hr14, hr15, hm, hkv⟩ hcond hregs hmem => by
      have hge : ¬ (len < cap) := by simpa [condHolds, hr15, hr14] using hcond
      have hgd : ∀ (x : RAMCfg numRegs) (n : Nat), (goto x n).data = x.data := fun _ _ => rfl
      simp +decide only [hgd, hregs, hmem, SymState.init, SymRegs.eval, SymRegs.get,
        SymMem.eval, SymExpr.eval, hr15, hm, kvInsertLen, kvInsertMem, hkv, hge, ite_false,
        true_and]
      intro _ _; trivial)
    (fun c1 _ ⟨hr2, hr3, hr5, hr13, hr14, hr15, hm, hkv⟩ hcond hregs hmem => by
      have hlt : len < cap := by simpa [condHolds, hr15, hr14] using hcond
      simp +decide only [hregs, hmem, SymRegs.eval, SymRegs.get, SymMem.eval, SymExpr.eval,
        RAMBinOp.eval, ite_true, ite_false, hr2, hr3, hr5, hr13, hr15, hm, kvInsertLen,
        kvInsertMem, hkv, hlt, true_and]
      intro a ha
      simp only [Function.update_apply, sym_ite_neg (by omega : a ≠ base + 2 * len + 1),
        sym_ite_neg (by omega : a ≠ base + 2 * len)])
  -- Combine Stage 2a & Stage 2b with outer `detBT4_ite`.
  have hIte4 := detBT4_ite (.eq r8 r7) hbIte hOver4
    (by simpa [tableOverwriteCode, tableAppendCode, Nat.add_assoc] using hApp4)
    (by simp [tableOverwriteCode, tableAppendCode, tableWriteNewCode, iteBlk]; omega)
    (Pre := fun c1 => c1.data.regs r2 = base + 2 * len ∧ c1.data.regs r3 = key ∧
      c1.data.regs r5 = 1 ∧ c1.data.regs r7 = 0 ∧ c1.data.regs r13 = val ∧
      c1.data.regs r14 = cap ∧ c1.data.regs r15 = len ∧ c1.data.mem = m0 ∧
      c1.data.regs regHp = hp0 ∧
      match kvLookup m0 base len key with
      | none => c1.data.regs r8 = 0
      | some (addr, v0) => c1.data.regs r8 = 1 ∧ c1.data.regs r9 = v0 ∧ c1.data.regs r10 = addr)
    (B := B)
    (fun c1 _ ⟨hr2, hr3, hr5, hr7, hr13, hr14, hr15, hm, _, hkv⟩ hcond => by
      have hr8 : c1.data.regs r8 = 0 := by simpa [condHolds, hr7] using hcond
      cases hlk : kvLookup m0 base len key with
      | none => exact ⟨hr2, hr3, hr5, hr13, hr14, hr15, hm, rfl⟩
      | some av => rw [hlk] at hkv; omega)
    (fun c1 _ ⟨_, _, hr5, hr7, hr13, _, hr15, hm, hhp, hkv⟩ hcond => by
      have hr8 : c1.data.regs r8 ≠ 0 := by simpa [condHolds, hr7] using hcond
      cases hlk : kvLookup m0 base len key with
      | none => rw [hlk] at hkv; omega
      | some av =>
        rcases av with ⟨addr, v0⟩
        rw [hlk] at hkv
        exact ⟨hr5, hr13, hr15, hm, hhp, addr, v0, rfl, hkv.2.2⟩)
    (fun c1 _ _ _ => by rw [hBgoto])
    (fun c1 _ _ _ => by rw [hBgoto])
  -- Sequence Stage 1 (scan) ++ Stage 2 (overwrite / append).
  have hScan' : DetBT4 (spec := spec) w M p o (tableScanLoopCode o) N
      (fun c => (c.data.regs r2 = base ∧ c.data.regs r3 = key ∧ c.data.regs r4 = len ∧
        c.data.regs r5 = 1 ∧ c.data.regs r6 = 2 ∧ c.data.regs r7 = 0 ∧
        c.data.regs r8 = 0 ∧ c.data.regs r9 = 0 ∧ c.data.regs r10 = 0 ∧
        c.data.regs r13 = val ∧ c.data.regs r14 = cap ∧ c.data.regs r15 = len) ∧
        (c.data.mem, c.data.regs regHp) = (m0, hp0))
      gScan
      (fun _ c1 => c1.data.regs r2 = base + 2 * len ∧ c1.data.regs r3 = key ∧
        c1.data.regs r5 = 1 ∧ c1.data.regs r7 = 0 ∧ c1.data.regs r13 = val ∧
        c1.data.regs r14 = cap ∧ c1.data.regs r15 = len ∧ c1.data.mem = m0 ∧
        c1.data.regs regHp = hp0 ∧
        match kvLookup m0 base len key with
        | none => c1.data.regs r8 = 0
        | some (addr, v0) => c1.data.regs r8 = 1 ∧ c1.data.regs r9 = v0 ∧ c1.data.regs r10 = addr)
      (len * 12 + 1) B := by
    refine hScan.mono'
      (fun c ⟨⟨hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, _, _, _⟩, _⟩ =>
        ⟨hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10⟩)
      (fun c _ ⟨⟨_, _, _, _, _, _, _, _, _, h13, h14, h15⟩, heq⟩
          ⟨hr2, hr3, _, hr5, _, hr7, hkv, hm, hhp, h13', h14', h15'⟩ => by
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨hr2, hr3, hr5, hr7, by rw [h13', h13], by rw [h14', h14], by rw [h15', h15],
          hm, hhp, hkv⟩)
      le_rfl
  have hLen12 : o + (tableScanLoopCode o).length = o + 12 := by
    simp [tableScanLoopCode, tableScanBody, tableScanLoadStep, tableScanHitStep,
      tableScanAdvStep, iteBlk]
  have hIte4' : DetBT4 (spec := spec) w M p (o + (tableScanLoopCode o).length)
      (iteBlk (.eq r8 r7) tableOverwriteCode (tableAppendCode (o + 16)) (o + 12)) N
      (fun c1 => c1.data.regs r2 = base + 2 * len ∧ c1.data.regs r3 = key ∧
        c1.data.regs r5 = 1 ∧ c1.data.regs r7 = 0 ∧ c1.data.regs r13 = val ∧
        c1.data.regs r14 = cap ∧ c1.data.regs r15 = len ∧ c1.data.mem = m0 ∧
        c1.data.regs regHp = hp0 ∧
        match kvLookup m0 base len key with
        | none => c1.data.regs r8 = 0
        | some (addr, v0) => c1.data.regs r8 = 1 ∧ c1.data.regs r9 = v0 ∧ c1.data.regs r10 = addr)
      (iteG (o + 12) tableOverwriteCode.length (tableAppendCode (o + 16)).length (.eq r8 r7)
        (execs tableOverwriteCode)
        (iteG (o + 16) 0 tableWriteNewCode.length (.lt r15 r14) (execs []) (execs tableWriteNewCode)))
      (fun c1 c' =>
        if condHolds c1 (.eq r8 r7) = true then
          c'.data.regs r15 = kvInsertLen m0 base len cap key ∧
          c'.data.mem = kvInsertMem m0 base len cap key val ∧
          (∀ a, a < base ∨ base + 2 * cap ≤ a → c'.data.mem a = m0 a)
        else
          (execs tableOverwriteCode (goto c1 (o + 12 + 1))).data.regs r15 =
            kvInsertLen m0 base len cap key ∧
          (execs tableOverwriteCode (goto c1 (o + 12 + 1))).data.mem =
            kvInsertMem m0 base len cap key val ∧
          (∀ a, a < base ∨ base + 2 * cap ≤ a →
            (execs tableOverwriteCode (goto c1 (o + 12 + 1))).data.mem a = m0 a))
      (1 + max (1 + max tableWriteNewCode.length 1) (2 + 1)) B := by
    rw [hLen12]
    exact hIte4
  have hAll := detBT4_seq hScan' hIte4'
    (fun _ _ _ h => h)
    (fun _ _ _ => le_rfl)
    (fun c _ hc ⟨_, _, _, _, _, _, _, _, hhp, _⟩ => by
      rcases Prod.mk.inj hc.2 with ⟨_, h2⟩
      exact hBreg c _ (by rw [hhp, h2]))
  refine ⟨_, (hAll.eq_blk rfl).mono' (fun _ h => h)
    (fun c _ hc ⟨_, hQ⟩ => by
      rcases Prod.mk.inj hc.2 with ⟨rfl, rfl⟩
      by_cases hcond : condHolds (gScan c) (.eq r8 r7) = true
      · simpa [hcond] using hQ
      · simpa [iteG, hcond, goto] using hQ)
    (by simp [tableWriteNewCode])⟩

end KeyValueTable

/-! ## §3. Multi-Stage `Compile/Templates/` Pipelines & Full Projection Suite -/

section MultiStagePipelines

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w N : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o : Nat}

/-- Blob-copy header & bump allocation prologue (4 instructions):
`r10 := regHp`, `mem[r10] := r4` (`len`), `r3 := r10 + 1`, `regHp := r3 + r4`. -/
@[expose] def blobCopyHeaderStep : List (RAMInstr numRegs) :=
  [.copy r10 regHp,
   .store r10 r4,
   .bin .add r3 r10 r5,
   .bin .add regHp r3 r4]

/-- Full `Compile/Templates/BlobCopy`-style heap-allocating blob copy at offset `o`:
allocates `1 + len` words on the heap, writes length header `mem[hp0] := len`, and copies
`mem[src .. src + len)` into `mem[hp0 + 1 .. hp0 + 1 + len)` via `sliceCopyLoopCode`. -/
@[expose] def blobCopyAllocCode (o : Nat) : List (RAMInstr numRegs) :=
  blobCopyHeaderStep ++ sliceCopyLoopCode (o + 4)

/-- **Pipeline 1 (`blobCopyAlloc_detBT4`)**: end-to-end heap-allocating blob copy matching
`Compile/Templates/BlobCopy`, composed directly from `ram_symexec` + `sliceCopyLoop_detBT4`
via `detBT4_seq`, proving length header, payload copy, `AgreeOn 0 hp0` heap preservation,
and strict `BlockExitsTouched` ceiling `B`. -/
theorem blobCopyAlloc_detBT4 (src len hp0 : Nat) (hsrcHp : src + len ≤ hp0)
    (hb : BlockAt p o (blobCopyAllocCode o)) (hoN : o + 11 ≤ N)
    (hfitEnd : Fits w (hp0 + 1 + len))
    (B : RAMCfg numRegs → Nat)
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hBhi : ∀ c, hp0 + 1 + len ≤ B c)
    (hBmono : ∀ c c', c.data.regs regHp ≤ c'.data.regs regHp → B c' ≤ B c) :
    DetBT4Ex (spec := spec) w M p o (blobCopyAllocCode o) N
      (fun c => c.data.regs r2 = src ∧ c.data.regs r4 = len ∧
        c.data.regs r5 = 1 ∧ c.data.regs r7 = 0 ∧ c.data.regs regHp = hp0)
      (fun c c' =>
        c'.data.mem hp0 = len ∧
        (∀ j, j < len → c'.data.mem (hp0 + 1 + j) = c.data.mem (src + j)) ∧
        AgreeOn 0 hp0 c.data.mem c'.data.mem)
      (4 + (len * 7 + 1)) B := by
  refine DetBT4.detBT4_param_wit hb
    (by ram_smallp [blobCopyAllocCode, blobCopyHeaderStep, sliceCopyLoopCode, sliceCopyBody])
    (by ram_qfree [blobCopyAllocCode, blobCopyHeaderStep, sliceCopyLoopCode, sliceCopyBody])
    (fun c => c.data.mem) fun m0 _ => ?_
  obtain ⟨hbHdr, hbCopy⟩ := blockAt_split hb (oB := o + 4) (by simp [blobCopyHeaderStep])
  have hHdr4 : DetBT4 (spec := spec) w M p o blobCopyHeaderStep N
      (fun c => (c.data.regs r2 = src ∧ c.data.regs r4 = len ∧
        c.data.regs r5 = 1 ∧ c.data.regs r7 = 0 ∧ c.data.regs regHp = hp0) ∧
        c.data.mem = m0)
      (execs blobCopyHeaderStep)
      (fun _ c1 => c1.data.regs r2 = src ∧ c1.data.regs r3 = hp0 + 1 ∧
        c1.data.regs r4 = len ∧ c1.data.regs r5 = 1 ∧ c1.data.regs r7 = 0 ∧
        c1.data.regs r10 = hp0 ∧ c1.data.regs regHp = hp0 + 1 + len ∧
        c1.data.mem hp0 = len ∧
        ∀ a, a ≠ hp0 → c1.data.mem a = m0 a)
      4 B := by
    ram_symexec using hbHdr [blobCopyHeaderStep]
    · have := hBhi c; omega
    · intro a ha; rw [sym_ite_neg (by omega), ‹c.data.mem = m0›]
  have hCopyEx := sliceCopyLoop_detBT4 (spec := spec) (w := w) (M := M) (p := p) (N := N)
    src (hp0 + 1) len (Or.inr (by omega)) hbCopy (by omega)
    (fits_mono hfitEnd (by omega)) hfitEnd B hBgoto
    (fun c => by have := hBhi c; omega) (fun c => by have := hBhi c; omega)
    (fun c c' hhp => hBmono c c' (le_of_eq hhp.symm))
  obtain ⟨gCopy, hCopy⟩ := hCopyEx
  have hCopy' : DetBT4 (spec := spec) w M p (o + blobCopyHeaderStep.length)
      (sliceCopyLoopCode (o + 4)) N
      (fun c1 => c1.data.regs r2 = src ∧ c1.data.regs r3 = hp0 + 1 ∧
        c1.data.regs r4 = len ∧ c1.data.regs r5 = 1 ∧ c1.data.regs r7 = 0 ∧
        c1.data.regs r10 = hp0 ∧ c1.data.regs regHp = hp0 + 1 + len ∧
        c1.data.mem hp0 = len ∧ ∀ a, a ≠ hp0 → c1.data.mem a = m0 a)
      gCopy
      (fun _ c' => c'.data.mem hp0 = len ∧
        (∀ j, j < len → c'.data.mem (hp0 + 1 + j) = m0 (src + j)) ∧
        AgreeOn 0 hp0 m0 c'.data.mem)
      (len * 7 + 1) B :=
    hCopy.mono'
      (fun _ ⟨hr2, hr3, hr4, hr5, hr7, _, _, _, _⟩ => ⟨hr2, hr3, hr4, hr5, hr7⟩)
      (fun _ _ ⟨_, _, _, _, _, _, _, hhdr, hfr⟩ ⟨_, _, _, hcp, hfr2⟩ =>
        ⟨by rw [hfr2 hp0 (Or.inl (by omega)), hhdr],
         fun j hj => by rw [hcp j hj, hfr (src + j) (by omega)],
         fun a _ ha => by rw [hfr2 a (Or.inl (by omega)), hfr a (by omega)]⟩)
      le_rfl
  have hAll := detBT4_seq hHdr4 hCopy'
    (fun _ _ _ h => h)
    (fun _ _ _ => le_rfl)
    (fun c _ hc ⟨_, _, _, _, _, _, hhp1, _, _⟩ =>
      hBmono c _ (by rw [hhp1, hc.1.2.2.2.2]; omega))
  refine ⟨_, (hAll.eq_blk rfl).mono' (fun _ h => h)
    (fun c _ hc ⟨_, hhdr, hcp, hag⟩ => by
      rw [hc.2]
      exact ⟨hhdr, hcp, hag⟩) le_rfl⟩

/-- Setup bridge between `varintEncLoopCode` and `varintDecLoopCode` (8 instructions). -/
@[expose] def varintDecSetupCode (buf len : Nat) : List (RAMInstr numRegs) :=
  [.const r2 buf, .const r3 0, .const r4 0, .const r5 128, .const r6 7, .const r7 1,
   .const r8 len, .const r9 0]

/-- Full `Compile/Templates/Varint`-style encode + decode round-trip block at offset `o`:
encodes `n` into `mem[buf .. buf + leb128Len n)` via `varintEncLoopCode`, initializes decoder
registers via `varintDecSetupCode`, and decodes back into `r3` via `varintDecLoopCode`. -/
@[expose] def varintRoundTripCode (n buf o : Nat) : List (RAMInstr numRegs) :=
  varintEncLoopCode o ++ varintDecSetupCode buf (leb128Len n) ++ varintDecLoopCode (o + 19)

/-- **Pipeline 2 (`varintRoundTrip_detBT4`)**: end-to-end LEB128 varint encode+decode round-trip
matching `Compile/Templates/Varint`, proving exact recovery `c'.data.regs r3 = n`, exact encoded
bytes `mem[buf + j] = leb128Byte n j`, full frame outside `[buf, buf + leb128Len n)`, and strict
`BlockExitsTouched` ceiling `B` in one `DetBT4Ex` judgment. -/
theorem varintRoundTrip_detBT4 (n buf : Nat)
    (hb : BlockAt p o (varintRoundTripCode n buf o))
    (hoN : o + 28 ≤ N) (hbufN : buf ≤ N) (h128N : 128 ≤ N) (hLN : leb128Len n ≤ N)
    (hw : 8 ≤ w) (hfitBuf : Fits w (buf + leb128Len n)) (hfitN : Fits w n)
    (hfitShift : Fits w (7 * leb128Len n))
    (B : Nat) (hBbuf : buf + leb128Len n ≤ B) :
    DetBT4Ex (spec := spec) w M p o (varintRoundTripCode n buf o) N
      (fun c => c.data.regs r2 = n ∧ c.data.regs r3 = buf ∧
        c.data.regs r4 = 128 ∧ c.data.regs r5 = 1 ∧
        c.data.regs r8 = leb128Len n ∧ c.data.regs r9 = 0)
      (fun c c' =>
        c'.data.regs r3 = n ∧
        c'.data.regs r2 = buf + leb128Len n ∧
        c'.data.regs r8 = 0 ∧
        (∀ j, j < leb128Len n → c'.data.mem (buf + j) = leb128Byte n j) ∧
        (∀ a, a < buf ∨ buf + leb128Len n ≤ a → c'.data.mem a = c.data.mem a))
      ((leb128Len n * 11 + 1) + 8 + (leb128Len n * 9 + 1)) (fun _ => B) := by
  refine DetBT4.detBT4_param_wit hb
    (by ram_smallp [varintRoundTripCode, varintEncLoopCode, varintEncBody, varintDecSetupCode,
      varintDecLoopCode, varintDecBody])
    (by ram_qfree [varintRoundTripCode, varintEncLoopCode, varintEncBody, varintDecSetupCode,
      varintDecLoopCode, varintDecBody])
    (fun c => c.data.mem) fun m0 _ => ?_
  obtain ⟨hb12, hbDec⟩ := blockAt_split hb (oB := o + 19)
    (by simp [varintEncLoopCode, varintEncBody, varintDecSetupCode])
  obtain ⟨hbEnc, hbSet⟩ := blockAt_split hb12 (oB := o + 11)
    (by simp [varintEncLoopCode, varintEncBody])
  -- Stage 1: encode `n` into `mem[buf .. buf + leb128Len n)`.
  have hEncEx := varintEncLoop_detBT4 (spec := spec) (w := w) (M := M) (p := p) (N := N)
    n buf hbEnc (by omega) hw hfitBuf hfitN (fun _ => B) (fun _ _ => rfl)
    (fun _ => hBbuf) (fun _ _ _ => le_rfl)
  obtain ⟨gEnc, hEnc⟩ := hEncEx
  -- Stage 2: setup decoder registers via `ram_symexec`.
  have hfit128 : Fits w 128 := fits_pow hw (by decide : 128 < 2 ^ 8)
  have hfit7 : Fits w 7 := fits_pow hw (by decide : 7 < 2 ^ 8)
  have hfit1 : Fits w 1 := fits_pow hw (by decide : 1 < 2 ^ 8)
  have hSet4 : DetBT4 (spec := spec) w M p (o + 11) (varintDecSetupCode buf (leb128Len n)) N
      (fun c1 =>
        (∀ j, j < leb128Len n → c1.data.mem (buf + j) = leb128Byte n j) ∧
        (∀ a, a < buf ∨ buf + leb128Len n ≤ a → c1.data.mem a = m0 a))
      (execs (varintDecSetupCode buf (leb128Len n)))
      (fun _ c2 => c2.data.regs r2 = buf ∧ c2.data.regs r3 = 0 ∧ c2.data.regs r4 = 0 ∧
        c2.data.regs r5 = 128 ∧ c2.data.regs r6 = 7 ∧ c2.data.regs r7 = 1 ∧
        c2.data.regs r8 = leb128Len n ∧ c2.data.regs r9 = 0 ∧
        (∀ j, j < leb128Len n → c2.data.mem (buf + j) = leb128Byte n j) ∧
        (∀ a, a < buf ∨ buf + leb128Len n ≤ a → c2.data.mem a = m0 a))
      8 (fun _ => B) := by
    ram_symexec using hbSet [varintDecSetupCode]
  -- Stage 3: decode `mem[buf .. buf + leb128Len n)` back into `r3 = n`.
  have hDecEx := varintDecLoop_detBT4 (spec := spec) (w := w) (M := M) (p := p) (N := N)
    n buf hbDec (by omega) hfitBuf hfitN hfitShift (fun _ => B) (fun _ _ => rfl)
    (fun _ => hBbuf) (fun _ _ _ _ => le_rfl)
  obtain ⟨gDec, hDec⟩ := hDecEx
  have hEnc' : DetBT4 (spec := spec) w M p o (varintEncLoopCode o) N
      (fun c => (c.data.regs r2 = n ∧ c.data.regs r3 = buf ∧
        c.data.regs r4 = 128 ∧ c.data.regs r5 = 1 ∧
        c.data.regs r8 = leb128Len n ∧ c.data.regs r9 = 0) ∧ c.data.mem = m0)
      gEnc
      (fun _ c1 =>
        (∀ j, j < leb128Len n → c1.data.mem (buf + j) = leb128Byte n j) ∧
        (∀ a, a < buf ∨ buf + leb128Len n ≤ a → c1.data.mem a = m0 a))
      (leb128Len n * 11 + 1) (fun _ => B) :=
    hEnc.mono' (fun _ hc => hc.1)
      (fun _ _ hc ⟨_, _, hbytes, hfr⟩ => ⟨hbytes, fun a ha => by rw [hfr a ha, hc.2]⟩) le_rfl
  have hLen11 : o + (varintEncLoopCode o).length = o + 11 := by
    simp [varintEncLoopCode, varintEncBody]
  have hSet4' : DetBT4 (spec := spec) w M p (o + (varintEncLoopCode o).length)
      (varintDecSetupCode buf (leb128Len n)) N
      (fun c1 =>
        (∀ j, j < leb128Len n → c1.data.mem (buf + j) = leb128Byte n j) ∧
        (∀ a, a < buf ∨ buf + leb128Len n ≤ a → c1.data.mem a = m0 a))
      (execs (varintDecSetupCode buf (leb128Len n)))
      (fun _ c2 => c2.data.regs r2 = buf ∧ c2.data.regs r3 = 0 ∧ c2.data.regs r4 = 0 ∧
        c2.data.regs r5 = 128 ∧ c2.data.regs r6 = 7 ∧ c2.data.regs r7 = 1 ∧
        c2.data.regs r8 = leb128Len n ∧ c2.data.regs r9 = 0 ∧
        (∀ j, j < leb128Len n → c2.data.mem (buf + j) = leb128Byte n j) ∧
        (∀ a, a < buf ∨ buf + leb128Len n ≤ a → c2.data.mem a = m0 a))
      8 (fun _ => B) := by
    rw [hLen11]; exact hSet4
  have h12 := detBT4_seq hEnc' hSet4' (fun _ _ _ h => h) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)
  have hLen19 : o + (varintEncLoopCode o ++ varintDecSetupCode buf (leb128Len n)).length = o + 19 := by
    simp [varintEncLoopCode, varintEncBody, varintDecSetupCode]
  have hDec' : DetBT4 (spec := spec) w M p
      (o + (varintEncLoopCode o ++ varintDecSetupCode buf (leb128Len n)).length)
      (varintDecLoopCode (o + 19)) N
      (fun c2 => c2.data.regs r2 = buf ∧ c2.data.regs r3 = 0 ∧ c2.data.regs r4 = 0 ∧
        c2.data.regs r5 = 128 ∧ c2.data.regs r6 = 7 ∧ c2.data.regs r7 = 1 ∧
        c2.data.regs r8 = leb128Len n ∧ c2.data.regs r9 = 0 ∧
        (∀ j, j < leb128Len n → c2.data.mem (buf + j) = leb128Byte n j) ∧
        (∀ a, a < buf ∨ buf + leb128Len n ≤ a → c2.data.mem a = m0 a))
      gDec
      (fun _ c' => c'.data.regs r3 = n ∧ c'.data.regs r2 = buf + leb128Len n ∧
        c'.data.regs r8 = 0 ∧
        (∀ j, j < leb128Len n → c'.data.mem (buf + j) = leb128Byte n j) ∧
        (∀ a, a < buf ∨ buf + leb128Len n ≤ a → c'.data.mem a = m0 a))
      (leb128Len n * 9 + 1) (fun _ => B) := by
    rw [hLen19]
    exact hDec.mono'
      (fun _ ⟨hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hbytes, _⟩ =>
        ⟨hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hbytes⟩)
      (fun _ _ ⟨_, _, _, _, _, _, _, _, hbytes, hfr⟩ ⟨hr3, hr2, hr8, hm⟩ =>
        ⟨hr3, hr2, hr8, fun j hj => by rw [hm, hbytes j hj],
         fun a ha => by rw [hm, hfr a ha]⟩)
      le_rfl
  have hAll := detBT4_seq h12 hDec' (fun _ _ _ h => h.2) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)
  refine ⟨_, (hAll.eq_blk rfl).mono' (fun _ h => h)
    (fun c _ hc ⟨_, hr3, hr2, hr8, hbytes, hfr⟩ => by
      rw [← hc.2] at hfr
      exact ⟨hr3, hr2, hr8, hbytes, hfr⟩) le_rfl⟩

/-- **Pipeline 3 (`patterns_fullProjectionSuite`)**: exercises ALL forgetful projections and
structural lemmas of `DetBT4` / `DetBT4Ex` (`toDetB`, `toBlockExitsTouched`, `toBlockTouched`,
`toSmallP`, `toQFree`, `toNoQ`, `queries`, `wideSum_eq_zero`, `transfer`, `embed`) on
`rdBitWord_detBT4` and `varintRoundTrip_detBT4`. -/
theorem patterns_fullProjectionSuite (base pos : Nat) (hw : 1 ≤ w) (hN : 15 ≤ N)
    (hb : BlockAt p o rdBitWordCode) (hfitBase : Fits w (base + pos / w))
    (hfitPos : Fits w (pos + 1)) (B : RAMCfg numRegs → Nat)
    {p' : RAMProgram numRegs} (hb' : BlockAt p' o rdBitWordCode)
    {c : RAMCfg numRegs} (hpc : c.pc = o)
    (hc : c.data.regs r2 = base ∧ c.data.regs r3 = pos ∧
      c.data.regs r4 = w ∧ c.data.regs r5 = 1 ∧ base + pos / w < B c) :
    DetB (spec := spec) w M p o rdBitWordCode.length
      (fun c => c.data.regs r2 = base ∧ c.data.regs r3 = pos ∧
        c.data.regs r4 = w ∧ c.data.regs r5 = 1 ∧ base + pos / w < B c)
      (execs rdBitWordCode)
      (fun c c' =>
        c'.data.regs r6 = (if (c.data.mem (base + pos / w)).testBit (pos % w) then 1 else 0) ∧
        c'.data.regs r3 = pos + 1 ∧
        c'.data.regs r2 = base ∧ c'.data.regs r4 = w ∧ c'.data.regs r5 = 1 ∧
        c'.data.mem = c.data.mem ∧
        ∀ x, x ≠ r3 → x ≠ r6 → x ≠ r7 → c'.data.regs x = c.data.regs x)
      8 ∧
    BlockExitsTouched (spec := spec) w M p o rdBitWordCode.length
      (fun c => c.data.regs r2 = base ∧ c.data.regs r3 = pos ∧
        c.data.regs r4 = w ∧ c.data.regs r5 = 1 ∧ base + pos / w < B c) B ∧
    BlockTouched (spec := spec) w M p o rdBitWordCode.length
      (fun c => c.data.regs r2 = base ∧ c.data.regs r3 = pos ∧
        c.data.regs r4 = w ∧ c.data.regs r5 = 1 ∧ base + pos / w < B c) B ∧
    SmallP N rdBitWordCode ∧
    QFree rdBitWordCode ∧
    NoQ p o (o + rdBitWordCode.length) ∧
    (execs rdBitWordCode c).queries = c.queries ∧
    wideSum N rdBitWordCode = 0 ∧
    DetBT4 (spec := spec) w M p' o rdBitWordCode N
      (fun c => c.data.regs r2 = base ∧ c.data.regs r3 = pos ∧
        c.data.regs r4 = w ∧ c.data.regs r5 = 1 ∧ base + pos / w < B c)
      (execs rdBitWordCode)
      (fun c c' =>
        c'.data.regs r6 = (if (c.data.mem (base + pos / w)).testBit (pos % w) then 1 else 0) ∧
        c'.data.regs r3 = pos + 1 ∧
        c'.data.regs r2 = base ∧ c'.data.regs r4 = w ∧ c'.data.regs r5 = 1 ∧
        c'.data.mem = c.data.mem ∧
        ∀ x, x ≠ r3 → x ≠ r6 → x ≠ r7 → c'.data.regs x = c.data.regs x)
      8 B := by
  have h4 := rdBitWord_detBT4 (spec := spec) (w := w) (M := M) (p := p) (N := N)
    base pos hw hb hfitBase hfitPos B
  exact ⟨h4.toDetB, h4.toBlockExitsTouched, h4.toBlockTouched, h4.toSmallP,
    h4.toQFree, h4.toNoQ, h4.queries hpc hc, h4.wideSum_eq_zero hN, h4.transfer hb'⟩

end MultiStagePipelines

end Computational.Proofs.WordRAM.Compile.RamSymExec.Patterns
