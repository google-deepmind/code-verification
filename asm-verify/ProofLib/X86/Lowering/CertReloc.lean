/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Lowering.CertMemAlu
public import ProofLib.X86.Lowering.CertSimd
public import ProofLib.X86.Program.Link
public import ProofLib.X86.Lowering.Placement
import ProofLib.X86.SymExec.StepShapes
import ProofLib.X86.Sep.Tactics

/-!
# Placement-Generic Relocation Decode, Indirect Call, GOT Data-Ref, & Switch-Table Helpers

Modular helper library imported by `ProofLib.X86.Lowering.Cert`:
- Generic prefix / ModR/M append and trailing-`disp32`/`imm32` decode lemmas (`parsePrefixes_append_eq`,
  `decodeModRM_append_eq`, `decodeModRM_disp32_suf_exact`).
- Relocated `mov [mem], imm32s` (`parseAbs32sMovMemImm?` / `decode_abs32sMovMemImm_exact`).
- Extended `disp32` (+ optional trailing immediate) memory instructions (`Disp32ExtOp`,
  `parseDisp32Ext?`, `decode_disp32Ext_exact`): `mov` stores/loads (`B8`/`W16`/`D32`/`Q64`),
  `movdqu`/`movdqa`/`movaps`/`movups` loads & stores, `sseBitwise` memory loads, `alu` reg←mem /
  mem←reg / mem←imm (with optional `LOCK`), `mov [rip+disp32], imm`, and `[lock] cmpxchg`.
- `GOTPCREL*` data-reference loads (`mov r64, [rip + sym@GOTPCREL]` and its static-linker
  `lea` / `mov r64, imm32s` relaxations: `GotMovBytesRes`, `gotMovBytesRes_of_window`,
  `step_gotMov_*`).
- Indirect calls (`cert_call_ind_reg`, `cert_call_ind_mem`).
- Dense switch jump-table dispatch (`parseJmpIndTablePfx?`, `decode_jmpInd_table_exact`,
  `cert_jmp_ind_table`) and scratch `pop r64` (`step_pop_scratch_reg64`).
-/

namespace ProofLib.X86.Lowering

open _root_.X86 ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program X86.Obj X86.ObjLink AtomSep AtomSep.IPM
open scoped _root_.X86.SepNotation

public section

/-! ## 1. Generic Prefix, ModR/M, & Relocated `disp32`/`imm32` Decode Lemmas -/

theorem reloc_word32OfBytesLE_eq (b0 b1 b2 b3 : BitVec 8) :
    X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 = b3 ++ b2 ++ b1 ++ b0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [X86.Obj.word32OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, 
    BitVec.getLsbD_append]
  all_goals try grind

theorem parsePrefixesAux_append_eq : ∀ (fuel : Nat) (pfx0 p : X86.Prefixes)
    (bs rem xs : List (BitVec 8)) (pos0 pos : Nat),
    X86.parsePrefixesAux fuel pfx0 ⟨bs, pos0⟩ = (p, ⟨rem, pos⟩) →
    rem ≠ [] →
    X86.parsePrefixesAux fuel pfx0 ⟨bs ++ xs, pos0⟩ = (p, ⟨rem ++ xs, pos⟩)
  | 0, _, _, _, _, _, _, _, h, _ => by
      simp only [X86.parsePrefixesAux, Prod.mk.injEq, X86.Cursor.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
  | fuel + 1, pfx0, p, bs, rem, xs, pos0, pos, h, hne => by
      unfold X86.parsePrefixesAux at h ⊢
      by_cases hge : pos0 ≥ X86.maxInstrLen
      · simp only [hge, ↓reduceIte, Prod.mk.injEq, X86.Cursor.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; simp [hge]
      · simp only [hge, ↓reduceIte] at h ⊢
        cases bs with
        | nil =>
            simp only [Prod.mk.injEq, X86.Cursor.mk.injEq] at h
            exact absurd h.2.1.symm hne
        | cons b rest =>
            simp only [List.cons_append]; dsimp only at h ⊢
            repeat (split at h <;> rename_i hc <;> simp only [hc, ↓reduceIte]; · exact parsePrefixesAux_append_eq fuel _ p rest rem xs (pos0 + 1) pos h hne)
            simp only [Prod.mk.injEq, X86.Cursor.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩; rfl

theorem parsePrefixes_append_eq {bs rem xs : List (BitVec 8)} {p : X86.Prefixes} {pos : Nat}
    (h : X86.parsePrefixes (X86.Cursor.init bs) = (p, ⟨rem, pos⟩))
    (hne : rem ≠ []) :
    X86.parsePrefixes (X86.Cursor.init (bs ++ xs)) = (p, ⟨rem ++ xs, pos⟩) :=
  parsePrefixesAux_append_eq X86.maxInstrLen {} p bs rem xs 0 pos h hne

theorem cursor_readU8_append {bs rem xs : List (BitVec 8)} {pos pos' : Nat} {v : BitVec 8}
    (h : X86.Cursor.readU8 ⟨bs, pos⟩ = some (v, ⟨rem, pos'⟩)) :
    X86.Cursor.readU8 ⟨bs ++ xs, pos⟩ = some (v, ⟨rem ++ xs, pos'⟩) := by
  unfold X86.Cursor.readU8 at h ⊢
  split at h
  · rename_i hle; simp only [hle, ↓reduceIte]
    cases bs with
    | nil => cases h
    | cons b rest =>
        simp only [Option.some.injEq, Prod.mk.injEq, X86.Cursor.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · cases h

theorem cursor_readU32_append {bs rem xs : List (BitVec 8)} {pos pos' : Nat} {v : BitVec 32}
    (h : X86.Cursor.readU32 ⟨bs, pos⟩ = some (v, ⟨rem, pos'⟩)) :
    X86.Cursor.readU32 ⟨bs ++ xs, pos⟩ = some (v, ⟨rem ++ xs, pos'⟩) := by
  unfold X86.Cursor.readU32 at h ⊢
  split at h
  · rename_i hle; simp only [hle, ↓reduceIte]
    cases bs with
    | nil => cases h
    | cons b0 r0 => cases r0 with
      | nil => cases h
      | cons b1 r1 => cases r1 with
        | nil => cases h
        | cons b2 r2 => cases r2 with
          | nil => cases h
          | cons b3 r3 =>
              simp only [Option.some.injEq, Prod.mk.injEq, X86.Cursor.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · cases h

theorem cursor_readS8As64_append {bs rem xs : List (BitVec 8)} {pos pos' : Nat} {v : BitVec 64}
    (h : X86.Cursor.readS8As64 ⟨bs, pos⟩ = some (v, ⟨rem, pos'⟩)) :
    X86.Cursor.readS8As64 ⟨bs ++ xs, pos⟩ = some (v, ⟨rem ++ xs, pos'⟩) := by
  unfold X86.Cursor.readS8As64 at h ⊢
  cases h1 : X86.Cursor.readU8 ⟨bs, pos⟩ with
  | none => rw [h1] at h; cases h
  | some p =>
      rcases p with ⟨b, ⟨r1, p1⟩⟩
      rw [h1] at h; simp only [Option.some.injEq, Prod.mk.injEq, X86.Cursor.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rw [cursor_readU8_append h1]

theorem cursor_readS32As64_append {bs rem xs : List (BitVec 8)} {pos pos' : Nat} {v : BitVec 64}
    (h : X86.Cursor.readS32As64 ⟨bs, pos⟩ = some (v, ⟨rem, pos'⟩)) :
    X86.Cursor.readS32As64 ⟨bs ++ xs, pos⟩ = some (v, ⟨rem ++ xs, pos'⟩) := by
  unfold X86.Cursor.readS32As64 at h ⊢
  cases h1 : X86.Cursor.readU32 ⟨bs, pos⟩ with
  | none => rw [h1] at h; cases h
  | some p =>
      rcases p with ⟨d, ⟨r1, p1⟩⟩
      rw [h1] at h; simp only [Option.some.injEq, Prod.mk.injEq, X86.Cursor.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rw [cursor_readU32_append h1]

theorem decodeModRM_append_eq {p : X86.Prefixes} {mBytes rem xs : List (BitVec 8)}
    {pos pos' : Nat} {m : X86.DecodedModRM}
    (h : X86.decodeModRM p ⟨mBytes, pos⟩ = some (m, ⟨rem, pos'⟩)) :
    X86.decodeModRM p ⟨mBytes ++ xs, pos⟩ = some (m, ⟨rem ++ xs, pos'⟩) := by
  unfold X86.decodeModRM at h ⊢
  cases h1 : X86.Cursor.readU8 ⟨mBytes, pos⟩ with
  | none => rw [h1] at h; cases h
  | some p1 =>
      rcases p1 with ⟨modrm, ⟨r1, pos1⟩⟩
      rw [h1] at h; rw [cursor_readU8_append h1]
      simp only [bind, Pure.pure, Option.bind_some] at h ⊢
      split at h <;> rename_i hc <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      · simp only [Option.some.injEq, Prod.mk.injEq, X86.Cursor.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; rfl
      · split at h <;> rename_i hc2 <;> simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        · cases h2 : X86.Cursor.readU8 ⟨r1, pos1⟩ with
          | none => rw [h2] at h; cases h
          | some p2 =>
              rcases p2 with ⟨sib, ⟨r2, pos2⟩⟩
              rw [h2] at h; rw [cursor_readU8_append h2]
              simp only [Option.bind_some] at h ⊢
              split at h <;> rename_i hc3 <;> simp only [hc3, Bool.false_eq_true, ↓reduceIte] at h ⊢
              · cases h3 : X86.Cursor.readS32As64 ⟨r2, pos2⟩ with
                | none => rw [h3] at h; cases h
                | some p3 => rcases p3 with ⟨_, ⟨_, _⟩⟩; rw [h3] at h; rw [cursor_readS32As64_append h3]; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, X86.Cursor.mk.injEq] at h ⊢; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
              · split at h <;> rename_i hc4 <;> simp only [hc4, Bool.false_eq_true, ↓reduceIte] at h ⊢
                · simp only [Option.some.injEq, Prod.mk.injEq, X86.Cursor.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
                · split at h <;> rename_i hc5 <;> simp only [hc5, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  · cases h3 : X86.Cursor.readS8As64 ⟨r2, pos2⟩ with
                    | none => rw [h3] at h; cases h
                    | some p3 => rcases p3 with ⟨_, ⟨_, _⟩⟩; rw [h3] at h; rw [cursor_readS8As64_append h3]; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, X86.Cursor.mk.injEq] at h ⊢; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
                  · cases h3 : X86.Cursor.readS32As64 ⟨r2, pos2⟩ with
                    | none => rw [h3] at h; cases h
                    | some p3 => rcases p3 with ⟨_, ⟨_, _⟩⟩; rw [h3] at h; rw [cursor_readS32As64_append h3]; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, X86.Cursor.mk.injEq] at h ⊢; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
        · split at h <;> rename_i hc3 <;> simp only [hc3, Bool.false_eq_true, ↓reduceIte] at h ⊢
          · cases h3 : X86.Cursor.readS32As64 ⟨r1, pos1⟩ with
            | none => rw [h3] at h; cases h
            | some p3 => rcases p3 with ⟨_, ⟨_, _⟩⟩; rw [h3] at h; rw [cursor_readS32As64_append h3]; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, X86.Cursor.mk.injEq] at h ⊢; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
          · split at h <;> rename_i hc4 <;> simp only [hc4, Bool.false_eq_true, ↓reduceIte] at h ⊢
            · simp only [Option.some.injEq, Prod.mk.injEq, X86.Cursor.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
            · split at h <;> rename_i hc5 <;> simp only [hc5, Bool.false_eq_true, ↓reduceIte] at h ⊢
              · cases h3 : X86.Cursor.readS8As64 ⟨r1, pos1⟩ with
                | none => rw [h3] at h; cases h
                | some p3 => rcases p3 with ⟨_, ⟨_, _⟩⟩; rw [h3] at h; rw [cursor_readS8As64_append h3]; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, X86.Cursor.mk.injEq] at h ⊢; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
              · cases h3 : X86.Cursor.readS32As64 ⟨r1, pos1⟩ with
                | none => rw [h3] at h; cases h
                | some p3 => rcases p3 with ⟨_, ⟨_, _⟩⟩; rw [h3] at h; rw [cursor_readS32As64_append h3]; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, X86.Cursor.mk.injEq] at h ⊢; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩

/-- Parse ModRM (+ optional SIB) bytes for a memory operand followed by a 4-byte `disp32`. -/
@[expose] def parseDisp32ModrmSibRel? (rexX rexB : Bool) (isRipRel : Bool) :
    List (BitVec 8) → Option (BitVec 3 × Option Reg64 × Option (Reg64 × X86.Scale))
  | [modrm] =>
      let modBits := modrm.extractLsb' 6 2
      let regBits := modrm.extractLsb' 3 3
      let rmBits := modrm.extractLsb' 0 3
      if isRipRel then
        if modBits == 0#2 && rmBits == 5#3 then some (regBits, none, none) else none
      else if modBits == 2#2 && rmBits != 4#3 then
        some (regBits, some (Reg64.ofRexBit rexB rmBits), none)
      else none
  | [modrm, sib] =>
      if isRipRel then none
      else
        let modBits := modrm.extractLsb' 6 2
        let regBits := modrm.extractLsb' 3 3
        let rmBits := modrm.extractLsb' 0 3
        let scale := X86.Scale.ofBits2 (sib.extractLsb' 6 2)
        let idxBits := sib.extractLsb' 3 3
        let baseBits := sib.extractLsb' 0 3
        let idx? : Option (Reg64 × X86.Scale) :=
          if idxBits == 4#3 && !rexX then none else some (Reg64.ofRexBit rexX idxBits, scale)
        if rmBits == 4#3 && modBits == 0#2 && baseBits == 5#3 then
          some (regBits, none, idx?)
        else if rmBits == 4#3 && modBits == 2#2 then
          some (regBits, some (Reg64.ofRexBit rexB baseBits), idx?)
        else none
  | _ => none

theorem decodeModRM_disp32_suf_exact (p : X86.Prefixes) (pos : Nat)
    (tail suf : List (BitVec 8)) (b0 b1 b2 b3 : BitVec 8) (isRipRel : Bool)
    {regBits : BitVec 3} {base? : Option Reg64} {index? : Option (Reg64 × X86.Scale)}
    (hPos : pos + tail.length + 4 ≤ X86.maxInstrLen)
    (hSeg : p.seg = .none) (h67 : p.has67 = false)
    (hMod : parseDisp32ModrmSibRel? p.rexX p.rexB isRipRel tail = some (regBits, base?, index?)) :
    ∃ modBits rmBits,
      X86.decodeModRM p ⟨tail ++ [b0, b1, b2, b3] ++ suf, pos⟩ =
        some ({ modBits := modBits, regBits := regBits, rmBits := rmBits,
                mem := some { seg := .none, base := base?, index := index?,
                              disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64,
                              ripRel := isRipRel, addr32 := false } },
              ⟨suf, pos + tail.length + 4⟩) := by
  have hS32 : ∀ p', p' + 4 ≤ X86.maxInstrLen →
      X86.Cursor.readS32As64 ⟨b0 :: b1 :: b2 :: b3 :: suf, p'⟩ =
        some ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64, ⟨suf, p' + 4⟩) := by
    intro p' hp
    simp [X86.Cursor.readS32As64, X86.Cursor.readU32, hp, reloc_word32OfBytesLE_eq]
  cases tail with
  | nil => simp [parseDisp32ModrmSibRel?] at hMod
  | cons modrm rest =>
      cases rest with
      | nil =>
          simp only [List.length_singleton] at hPos
          refine ⟨modrm.extractLsb' 6 2, modrm.extractLsb' 0 3, ?_⟩
          unfold X86.decodeModRM
          simp only [List.cons_append, List.nil_append, X86.Cursor.readU8,
            show pos + 1 ≤ X86.maxInstrLen by omega, ↓reduceIte, bind, Option.bind]
          cases isRipRel with
          | true =>
              simp only [parseDisp32ModrmSibRel?, ↓reduceIte] at hMod
              split at hMod <;> try contradiction
              rename_i hCond
              simp only [Option.some.injEq, Prod.mk.injEq] at hMod
              rcases hMod with ⟨rfl, rfl, rfl⟩
              simp only [Bool.and_eq_true, beq_iff_eq] at hCond
              rcases hCond with ⟨hM0, hR5⟩
              have hM3 : (modrm.extractLsb' 6 2 == 3#2) = false := by rw [hM0]; rfl
              have hR4 : (modrm.extractLsb' 0 3 == 4#3) = false := by rw [hR5]; rfl
              simp only [hM0, hR5, beq_self_eq_true, Bool.and_self, ↓reduceIte]
              rw [hS32 (pos + 1) (by omega)]
              simp [hSeg, h67]
          | false =>
              simp only [parseDisp32ModrmSibRel?, Bool.false_eq_true, ↓reduceIte] at hMod
              split at hMod <;> try contradiction
              rename_i hCond
              simp only [Option.some.injEq, Prod.mk.injEq] at hMod
              rcases hMod with ⟨rfl, rfl, rfl⟩
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hCond
              rcases hCond with ⟨hM2, hR4⟩
              have hM3 : (modrm.extractLsb' 6 2 == 3#2) = false := by rw [hM2]; rfl
              have hM0 : (modrm.extractLsb' 6 2 == 0#2) = false := by rw [hM2]; rfl
              have hM1 : (modrm.extractLsb' 6 2 == 1#2) = false := by rw [hM2]; rfl
              have hR4b : (modrm.extractLsb' 0 3 == 4#3) = false := beq_eq_false_iff_ne.mpr hR4
              simp only [hM3, hR4b, hM0, hM1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              rw [hS32 (pos + 1) (by omega)]
              simp [hSeg, h67]
      | cons sib rest2 =>
          cases rest2 with
          | cons _ _ => simp [parseDisp32ModrmSibRel?] at hMod
          | nil =>
              cases isRipRel with
              | true => simp [parseDisp32ModrmSibRel?] at hMod
              | false =>
                  simp only [List.length_cons, List.length_nil] at hPos
                  refine ⟨modrm.extractLsb' 6 2, modrm.extractLsb' 0 3, ?_⟩
                  simp only [parseDisp32ModrmSibRel?, Bool.false_eq_true, ↓reduceIte] at hMod
                  unfold X86.decodeModRM
                  simp only [List.cons_append, List.nil_append, X86.Cursor.readU8,
                    show pos + 1 ≤ X86.maxInstrLen by omega, ↓reduceIte, bind, Option.bind]
                  split at hMod
                  · rename_i hCond
                    simp only [Option.some.injEq, Prod.mk.injEq] at hMod
                    rcases hMod with ⟨rfl, rfl, rfl⟩
                    simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                    rcases hCond with ⟨⟨hR4, hM0⟩, hB5⟩
                    have hM3 : (modrm.extractLsb' 6 2 == 3#2) = false := by rw [hM0]; rfl
                    simp only [hM3, hR4, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                      show pos + 1 + 1 ≤ X86.maxInstrLen by omega]
                    simp only [hM0, hB5, beq_self_eq_true, Bool.and_self, ↓reduceIte]
                    rw [hS32 (pos + 1 + 1) (by omega)]
                    simp [hSeg, h67, Nat.add_assoc]
                  · split at hMod <;> try contradiction
                    rename_i hCond
                    simp only [Option.some.injEq, Prod.mk.injEq] at hMod
                    rcases hMod with ⟨rfl, rfl, rfl⟩
                    simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                    rcases hCond with ⟨hR4, hM2⟩
                    have hM3 : (modrm.extractLsb' 6 2 == 3#2) = false := by rw [hM2]; rfl
                    have hM0 : (modrm.extractLsb' 6 2 == 0#2) = false := by rw [hM2]; rfl
                    have hM1 : (modrm.extractLsb' 6 2 == 1#2) = false := by rw [hM2]; rfl
                    simp only [hM3, hR4, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                      show pos + 1 + 1 ≤ X86.maxInstrLen by omega]
                    simp only [hM0, hM1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                    rw [hS32 (pos + 1 + 1) (by omega)]
                    simp [hSeg, h67, Nat.add_assoc]

/-! ## 2. Relocated `mov [mem], imm32s` (`abs32sMovMemImm`) -/

/-- Parse `[48?] C7 /0 [modrm/sib/disp]` prefix preceding a 4-byte `R_X86_64_32S` immediate. -/
@[expose] def parseAbs32sMovMemImm? (pfx : List (BitVec 8)) : Option (OpSize × X86.MemAddr) :=
  let (p, c1) := X86.parsePrefixes (X86.Cursor.init pfx)
  if p.hasLock || p.has66 || p.has67 || p.seg != .none || p.ambiguousSeg || p.ambiguousRep || p.repPrefix != .none then
    none
  else
    match c1.rem with
    | op :: mBytes =>
        if op == 0xC7#8 && c1.pos + 1 ≤ X86.maxInstrLen then
          match X86.decodeModRM p ⟨mBytes, c1.pos + 1⟩ with
          | some (m, ⟨[], pos'⟩) =>
              if m.regBits == 0#3 && pos' == pfx.length then
                match m.mem with
                | some addr => if !addr.ripRel then some (p.gpOpSize, addr) else none
                | none => none
              else none
          | _ => none
        else none
    | [] => none

theorem decode_abs32sMovMemImm_exact {pfx : List (BitVec 8)} {sz : OpSize} {addr : X86.MemAddr}
    (hP : parseAbs32sMovMemImm? pfx = some (sz, addr))
    (hLen : pfx.length + 4 ≤ X86.maxInstrLen)
    (b0 b1 b2 b3 : BitVec 8) :
    X86.decode (pfx ++ [b0, b1, b2, b3]) =
      some (.mov sz (.mem addr) (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)),
            pfx.length + 4) ∧
    (sz = .D32 ∨ sz = .Q64) ∧ addr.ripRel = false := by
  unfold parseAbs32sMovMemImm? at hP
  generalize hPP : X86.parsePrefixes (X86.Cursor.init pfx) = pp at hP
  rcases pp with ⟨p, ⟨rem, pos⟩⟩
  dsimp only at hP
  split at hP
  · contradiction
  · rename_i hPfxOk
    replace hPfxOk := Bool.eq_false_iff.mpr hPfxOk
    simp only [Bool.or_eq_false_iff] at hPfxOk
    rcases hPfxOk with ⟨⟨⟨⟨⟨⟨hLock, h66⟩, h67⟩, hSeg⟩, hAmb⟩, hAmbRep⟩, hRep⟩
    cases rem with
    | nil => cases hP
    | cons op mBytes =>
        dsimp only at hP
        split at hP <;> try contradiction
        rename_i hOp
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOp
        rcases hOp with ⟨rfl, hPos1⟩
        cases hMod : X86.decodeModRM p ⟨mBytes, pos + 1⟩ with
        | none => rw [hMod] at hP; cases hP
        | some mp =>
            rcases mp with ⟨m, ⟨rem2, pos'⟩⟩
            rw [hMod] at hP
            cases rem2 with
            | cons _ _ => cases hP
            | nil =>
                dsimp only at hP
                split at hP <;> try contradiction
                rename_i hRegPos
                simp only [Bool.and_eq_true, beq_iff_eq] at hRegPos
                rcases hRegPos with ⟨hReg0, rfl⟩
                cases hMem : m.mem with
                | none => rw [hMem] at hP; cases hP
                | some a =>
                    rw [hMem] at hP; dsimp only at hP
                    split at hP <;> try contradiction
                    rename_i hNotRip
                    simp only [Bool.not_eq_true'] at hNotRip
                    simp only [Option.some.injEq, Prod.mk.injEq] at hP
                    rcases hP with ⟨rfl, rfl⟩
                    have hSzOr : p.gpOpSize = .D32 ∨ p.gpOpSize = .Q64 := by
                      unfold X86.Prefixes.gpOpSize; cases p.rexW <;> simp [h66]
                    refine ⟨?_, hSzOr, hNotRip⟩
                    have hPP' := parsePrefixes_append_eq (xs := [b0, b1, b2, b3]) hPP (by simp)
                    have hMod' := decodeModRM_append_eq (xs := [b0, b1, b2, b3]) hMod
                    simp only [List.nil_append] at hMod'
                    unfold X86.decode
                    rw [hPP']
                    simp only [List.cons_append, X86.Cursor.readU8, hPos1, ↓reduceIte, bind, Option.bind]
                    unfold X86.decode1Byte
                    simp only [hAmb, hAmbRep, hLock, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                      show (0xC7#8 : BitVec 8).toNat = 0xC7 from rfl]
                    rw [hMod']
                    simp only [bind, Option.bind, hReg0, beq_self_eq_true, ↓reduceIte]
                    have hImm : X86.Cursor.readGpImm p.gpOpSize ⟨[b0, b1, b2, b3], pfx.length⟩ =
                        some ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64, ⟨[], pfx.length + 4⟩) := by
                      rcases hSzOr with hs | hs <;>
                        simp [hs, X86.Cursor.readGpImm, X86.Cursor.readS32As64, X86.Cursor.readU32,
                          hLen, reloc_word32OfBytesLE_eq]
                    rw [hImm]
                    simp [X86.DecodedModRM.rmOp, hMem]

/-! ## 3. Extended Relocated `disp32` (+ Optional Immediate) Memory Instructions -/

/-- Extended instruction families for relocated `disp32` memory instructions (with optional trailing
    immediate bytes `suf` for RIP-relative stores and ALU-mem-imm). -/
inductive Disp32ExtOp where
  | movStore64 | movStore32 | movStore16 | movStore8
  | mov8 | mov16
  | sseMovdquLoad | sseMovdquStore | sseMovdqaLoad | sseMovdqaStore
  | sseMovapsStore | sseMovupsStore
  | sseBitwiseMem (op : X86.SseBitOp)
  | aluRegMem (op : X86.AluOp) (sz : OpSize)
  | aluMemReg (op : X86.AluOp) (sz : OpSize) (isLock : Bool)
  | cmpxchgMem (sz : OpSize) (isLock : Bool)
  | movMemImm (sz : OpSize) (imm : BitVec 64)
  | aluMemImm (op : X86.AluOp) (sz : OpSize) (imm : BitVec 64) (isLock : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Decoded metadata for an extended relocated `disp32` instruction. -/
structure Disp32ExtInfo where
  op     : Disp32ExtOp
  regGpr : Reg64 := .rax
  regXmm : XmmReg := .xmm0
  base?  : Option Reg64 := none
  index? : Option (Reg64 × X86.Scale) := none
  ripRel : Bool := false
  deriving Repr, Inhabited

@[expose] def Disp32ExtInfo.mkAddr (info : Disp32ExtInfo) (disp : BitVec 64) : X86.MemAddr :=
  { seg := .none, base := info.base?, index := info.index?, disp := disp,
    ripRel := info.ripRel, addr32 := false }

@[expose] def Disp32ExtInfo.mkInstr (info : Disp32ExtInfo) (disp : BitVec 64) : X86.Instr :=
  let addr := info.mkAddr disp
  match info.op with
  | .movStore64 => .mov .Q64 (.mem addr) (.reg info.regGpr)
  | .movStore32 => .mov .D32 (.mem addr) (.reg info.regGpr)
  | .movStore16 => .mov .W16 (.mem addr) (.reg info.regGpr)
  | .movStore8  => .mov .B8 (.mem addr) (.reg8 (Reg8.lowOfReg64 info.regGpr))
  | .mov8       => .mov .B8 (.reg8 (Reg8.lowOfReg64 info.regGpr)) (.mem addr)
  | .mov16      => .mov .W16 (.reg info.regGpr) (.mem addr)
  | .sseMovdquLoad  => .sseMove128 .movdqu (.xmm info.regXmm) (.mem addr)
  | .sseMovdquStore => .sseMove128 .movdqu (.mem addr) (.xmm info.regXmm)
  | .sseMovdqaLoad  => .sseMove128 .movdqa (.xmm info.regXmm) (.mem addr)
  | .sseMovdqaStore => .sseMove128 .movdqa (.mem addr) (.xmm info.regXmm)
  | .sseMovapsStore => .sseMove128 .movaps (.mem addr) (.xmm info.regXmm)
  | .sseMovupsStore => .sseMove128 .movups (.mem addr) (.xmm info.regXmm)
  | .sseBitwiseMem op => .sseBitwise op info.regXmm (.mem addr)
  | .aluRegMem op sz =>
      let dst : X86.RmOperand := if sz == .B8 then .reg8 (Reg8.lowOfReg64 info.regGpr) else .reg info.regGpr
      .alu op sz dst (.mem addr)
  | .aluMemReg op sz isLock =>
      let src : X86.Operand := if sz == .B8 then .reg8 (Reg8.lowOfReg64 info.regGpr) else .reg info.regGpr
      if isLock then .lockAlu op sz addr src else .alu op sz (.mem addr) src
  | .cmpxchgMem sz isLock =>
      let src : X86.RmOperand := if sz == .B8 then .reg8 (Reg8.lowOfReg64 info.regGpr) else .reg info.regGpr
      if isLock then .lockCmpxchg sz addr src else .cmpxchg sz (.mem addr) src
  | .movMemImm sz imm => .mov sz (.mem addr) (.imm imm)
  | .aluMemImm op sz imm isLock =>
      if isLock then .lockAlu op sz addr (.imm imm) else .alu op sz (.mem addr) (.imm imm)

/-- Parse the `0F op2 modTail` body of an extended relocated `disp32` instruction. -/
@[expose] def parseDisp32Ext0F? (p : X86.Prefixes) (isRipRel : Bool)
    (op2 : BitVec 8) (modTail : List (BitVec 8)) : Option Disp32ExtInfo :=
  match parseDisp32ModrmSibRel? p.rexX p.rexB isRipRel modTail with
  | none => none
  | some (regBits, base?, index?) =>
      let o2 := op2.toNat
      let sz := p.gpOpSize
      if o2 == 0xB0 || o2 == 0xB1 then
        let isByte := o2 == 0xB0
        let r8 := Reg8.ofBits p.hasRex p.rexR regBits
        let r64 := Reg64.ofRexBit p.rexR regBits
        if isByte && r8.isHigh then none
        else if p.repPrefix != .none then none
        else
          let opSz := if isByte then OpSize.B8 else sz
          some { op := .cmpxchgMem opSz p.hasLock,
                 regGpr := if isByte then r8.toReg64 else r64,
                 base?, index?, ripRel := isRipRel }
      else if p.hasLock then none
      else
        let x := XmmReg.ofRexBit p.rexR regBits
        let sp := p.ssePfx
        match o2, sp with
        | 0x6F, .pF3 => some { op := .sseMovdquLoad, regXmm := x, base?, index?, ripRel := isRipRel }
        | 0x7F, .pF3 => some { op := .sseMovdquStore, regXmm := x, base?, index?, ripRel := isRipRel }
        | 0x6F, .p66 => some { op := .sseMovdqaLoad, regXmm := x, base?, index?, ripRel := isRipRel }
        | 0x7F, .p66 => some { op := .sseMovdqaStore, regXmm := x, base?, index?, ripRel := isRipRel }
        | 0x29, .none | 0x29, .p66 => some { op := .sseMovapsStore, regXmm := x, base?, index?, ripRel := isRipRel }
        | 0x11, .none | 0x11, .p66 => some { op := .sseMovupsStore, regXmm := x, base?, index?, ripRel := isRipRel }
        | 0xDB, .p66 => some { op := .sseBitwiseMem .pand, regXmm := x, base?, index?, ripRel := isRipRel }
        | 0xDF, .p66 => some { op := .sseBitwiseMem .pandn, regXmm := x, base?, index?, ripRel := isRipRel }
        | 0xEB, .p66 => some { op := .sseBitwiseMem .por, regXmm := x, base?, index?, ripRel := isRipRel }
        | 0xEF, .p66 => some { op := .sseBitwiseMem .pxor, regXmm := x, base?, index?, ripRel := isRipRel }
        | _, _ => none

/-- Parse a 1-byte opcode body of an extended relocated `disp32` (+ optional `suf`) instruction. -/
@[expose] def parseDisp32Ext1B? (p : X86.Prefixes) (pfxLen : Nat) (suf : List (BitVec 8))
    (isRipRel : Bool) (op : BitVec 8) (tail : List (BitVec 8)) : Option Disp32ExtInfo :=
  if p.repPrefix != .none then none
  else
    match parseDisp32ModrmSibRel? p.rexX p.rexB isRipRel tail with
    | none => none
    | some (regBits, base?, index?) =>
        let opNat := op.toNat
        let sz := p.gpOpSize
        let r64 := Reg64.ofRexBit p.rexR regBits
        let r8 := Reg8.ofBits p.hasRex p.rexR regBits
        if opNat < 0x40 && (opNat % 8) < 4 then
          if !suf.isEmpty then none
          else
            let aluOp := X86.AluOp.ofBits3 (op.extractLsb' 3 3)
            match opNat % 8 with
            | 0 =>
                if r8.isHigh || (p.hasLock && aluOp == .cmp) then none
                else some { op := .aluMemReg aluOp .B8 p.hasLock, regGpr := r8.toReg64,
                            base?, index?, ripRel := isRipRel }
            | 1 =>
                if p.hasLock && aluOp == .cmp then none
                else some { op := .aluMemReg aluOp sz p.hasLock, regGpr := r64,
                            base?, index?, ripRel := isRipRel }
            | 2 =>
                if p.hasLock || r8.isHigh || r8.toReg64.toNat == Reg64.rsp.toNat then none
                else some { op := .aluRegMem aluOp .B8, regGpr := r8.toReg64,
                            base?, index?, ripRel := isRipRel }
            | _ =>
                if p.hasLock || r64.toNat == Reg64.rsp.toNat then none
                else some { op := .aluRegMem aluOp sz, regGpr := r64,
                            base?, index?, ripRel := isRipRel }
        else if opNat == 0x80 || opNat == 0x81 || opNat == 0x83 then
          let aluOp := X86.AluOp.ofBits3 regBits
          let opSz := if opNat == 0x80 then OpSize.B8 else sz
          if p.hasLock && aluOp == .cmp then none
          else
            let immRes :=
              if opNat == 0x83 then X86.Cursor.readS8As64 ⟨suf, pfxLen + 4⟩
              else X86.Cursor.readGpImm opSz ⟨suf, pfxLen + 4⟩
            match immRes with
            | some (imm, ⟨[], _⟩) =>
                some { op := .aluMemImm aluOp opSz imm p.hasLock,
                       base?, index?, ripRel := isRipRel }
            | _ => none
        else if p.hasLock then none
        else if opNat == 0x88 && suf.isEmpty then
          if r8.isHigh then none
          else some { op := .movStore8, regGpr := r8.toReg64, base?, index?, ripRel := isRipRel }
        else if opNat == 0x89 && suf.isEmpty then
          let mop : Disp32ExtOp :=
            match sz with | .Q64 => .movStore64 | .W16 => .movStore16 | _ => .movStore32
          some { op := mop, regGpr := r64, base?, index?, ripRel := isRipRel }
        else if opNat == 0x8A && suf.isEmpty then
          if r8.isHigh || r8.toReg64.toNat == Reg64.rsp.toNat then none
          else some { op := .mov8, regGpr := r8.toReg64, base?, index?, ripRel := isRipRel }
        else if opNat == 0x8B && suf.isEmpty && sz == .W16 then
          if r64.toNat == Reg64.rsp.toNat then none
          else some { op := .mov16, regGpr := r64, base?, index?, ripRel := isRipRel }
        else if (opNat == 0xC6 || opNat == 0xC7) && regBits == 0#3 then
          let opSz := if opNat == 0xC6 then OpSize.B8 else sz
          match X86.Cursor.readGpImm opSz ⟨suf, pfxLen + 4⟩ with
          | some (imm, ⟨[], _⟩) =>
              some { op := .movMemImm opSz imm, base?, index?, ripRel := isRipRel }
          | _ => none
        else none

/-- Parse an extended relocated `disp32` (+ optional trailing immediate `suf`) instruction prefix. -/
@[expose] def parseDisp32Ext? (pfx suf : List (BitVec 8)) (isRipRel : Bool) : Option Disp32ExtInfo :=
  let (p, c1) := X86.parsePrefixes (X86.Cursor.init pfx)
  if p.seg != .none || p.ambiguousSeg || p.ambiguousRep || p.has67 || pfx.length + 4 + suf.length > X86.maxInstrLen then
    none
  else
    match c1.rem with
    | [] => none
    | op :: tail =>
        if op.toNat == 0x0F then
          if !suf.isEmpty then none
          else match tail with
          | op2 :: modTail => parseDisp32Ext0F? p isRipRel op2 modTail
          | [] => none
        else parseDisp32Ext1B? p pfx.length suf isRipRel op tail

private theorem parsePrefixesAux_pos_add : ∀ (fuel : Nat) (pfx0 p : X86.Prefixes)
    (bs rem : List (BitVec 8)) (pos0 pos : Nat),
    X86.parsePrefixesAux fuel pfx0 ⟨bs, pos0⟩ = (p, ⟨rem, pos⟩) →
    pos + rem.length = pos0 + bs.length
  | 0, _, _, _, _, _, _, h => by
      simp only [X86.parsePrefixesAux, Prod.mk.injEq, X86.Cursor.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩; rfl
  | fuel + 1, pfx0, p, bs, rem, pos0, pos, h => by
      unfold X86.parsePrefixesAux at h
      split at h
      · simp only [Prod.mk.injEq, X86.Cursor.mk.injEq] at h
        rcases h with ⟨_, rfl, rfl⟩; rfl
      · cases bs with
        | nil =>
            simp only [Prod.mk.injEq, X86.Cursor.mk.injEq] at h
            rcases h with ⟨_, rfl, rfl⟩; rfl
        | cons b rest =>
            dsimp only at h
            split at h; · have ih := parsePrefixesAux_pos_add fuel _ p rest rem (pos0 + 1) pos h; simp only [List.length_cons]; omega
            split at h; · have ih := parsePrefixesAux_pos_add fuel _ p rest rem (pos0 + 1) pos h; simp only [List.length_cons]; omega
            split at h; · have ih := parsePrefixesAux_pos_add fuel _ p rest rem (pos0 + 1) pos h; simp only [List.length_cons]; omega
            split at h; · have ih := parsePrefixesAux_pos_add fuel _ p rest rem (pos0 + 1) pos h; simp only [List.length_cons]; omega
            split at h; · have ih := parsePrefixesAux_pos_add fuel _ p rest rem (pos0 + 1) pos h; simp only [List.length_cons]; omega
            split at h; · have ih := parsePrefixesAux_pos_add fuel _ p rest rem (pos0 + 1) pos h; simp only [List.length_cons]; omega
            split at h; · have ih := parsePrefixesAux_pos_add fuel _ p rest rem (pos0 + 1) pos h; simp only [List.length_cons]; omega
            split at h; · have ih := parsePrefixesAux_pos_add fuel _ p rest rem (pos0 + 1) pos h; simp only [List.length_cons]; omega
            split at h; · have ih := parsePrefixesAux_pos_add fuel _ p rest rem (pos0 + 1) pos h; simp only [List.length_cons]; omega
            simp only [Prod.mk.injEq, X86.Cursor.mk.injEq] at h
            rcases h with ⟨_, rfl, rfl⟩; rfl

private theorem reg8_lowOfReg64_of_not_high {r : X86.Reg8} (h : r.isHigh = false) :
    X86.Reg8.lowOfReg64 r.toReg64 = r := by
  cases r <;> first | rfl | (simp [X86.Reg8.isHigh] at h)

private theorem readS8As64_nil_pos {suf : List (BitVec 8)} {pos pos' : Nat} {v : BitVec 64}
    (h : X86.Cursor.readS8As64 ⟨suf, pos⟩ = some (v, ⟨[], pos'⟩)) :
    pos' = pos + suf.length := by
  unfold X86.Cursor.readS8As64 X86.Cursor.readU8 at h
  by_cases hle : pos + 1 ≤ X86.maxInstrLen
  · simp only [hle, ↓reduceIte] at h
    cases suf with
    | nil => simp at h
    | cons b r =>
        simp only [Option.some.injEq, Prod.mk.injEq, X86.Cursor.mk.injEq] at h
        rcases h with ⟨_, rfl, rfl⟩; simp
  · simp [hle] at h

private theorem readGpImm_nil_pos {sz : OpSize} {suf : List (BitVec 8)} {pos pos' : Nat} {v : BitVec 64}
    (h : X86.Cursor.readGpImm sz ⟨suf, pos⟩ = some (v, ⟨[], pos'⟩)) :
    pos' = pos + suf.length := by
  cases sz with
  | B8 =>
      unfold X86.Cursor.readGpImm X86.Cursor.readU8 at h
      by_cases hle : pos + 1 ≤ X86.maxInstrLen
      · simp only [hle, ↓reduceIte] at h
        cases suf with
        | nil => simp at h
        | cons _ r =>
            simp only [Option.some.injEq, Prod.mk.injEq, X86.Cursor.mk.injEq] at h
            rcases h with ⟨_, rfl, rfl⟩; simp
      · simp [hle] at h
  | W16 =>
      unfold X86.Cursor.readGpImm X86.Cursor.readU16 at h
      by_cases hle : pos + 2 ≤ X86.maxInstrLen
      · simp only [hle, ↓reduceIte] at h
        cases suf with
        | nil => simp at h
        | cons _ r => cases r with
          | nil => simp at h
          | cons _ r2 =>
              simp only [Option.some.injEq, Prod.mk.injEq, X86.Cursor.mk.injEq] at h
              rcases h with ⟨_, rfl, rfl⟩; simp
      · simp [hle] at h
  | D32 | Q64 =>
      unfold X86.Cursor.readGpImm X86.Cursor.readS32As64 X86.Cursor.readU32 at h
      by_cases hle : pos + 4 ≤ X86.maxInstrLen
      · simp only [hle, ↓reduceIte] at h
        cases suf with
        | nil => simp at h
        | cons _ r0 => cases r0 with
          | nil => simp at h
          | cons _ r1 => cases r1 with
            | nil => simp at h
            | cons _ r2 => cases r2 with
              | nil => simp at h
              | cons _ r3 =>
                  simp only [Option.some.injEq, Prod.mk.injEq, X86.Cursor.mk.injEq] at h
                  rcases h with ⟨_, rfl, rfl⟩; simp
      · simp [hle] at h

private theorem parseDisp32Ext0F?_ripRel {p : X86.Prefixes} {isRipRel : Bool}
    {op2 : BitVec 8} {modTail : List (BitVec 8)} {info : Disp32ExtInfo}
    (h : parseDisp32Ext0F? p isRipRel op2 modTail = some info) : info.ripRel = isRipRel := by
  unfold parseDisp32Ext0F? at h
  cases hMod : parseDisp32ModrmSibRel? p.rexX p.rexB isRipRel modTail with
  | none => simp [hMod] at h
  | some tr =>
      rcases tr with ⟨regBits, base?, index?⟩
      simp only [hMod] at h
      repeat (first | contradiction | (split at h) | (simp only [Option.some.injEq] at h; subst h; rfl))

private theorem parseDisp32Ext1B?_ripRel {p : X86.Prefixes} {pfxLen : Nat} {suf : List (BitVec 8)}
    {isRipRel : Bool} {op : BitVec 8} {tail : List (BitVec 8)} {info : Disp32ExtInfo}
    (h : parseDisp32Ext1B? p pfxLen suf isRipRel op tail = some info) : info.ripRel = isRipRel := by
  unfold parseDisp32Ext1B? at h
  split at h; · contradiction
  cases hMod : parseDisp32ModrmSibRel? p.rexX p.rexB isRipRel tail with
  | none => simp [hMod] at h
  | some tr =>
      rcases tr with ⟨regBits, base?, index?⟩
      simp only [hMod] at h
      repeat (first | contradiction | (split at h) | (simp only [Option.some.injEq] at h; subst h; rfl))

theorem parseDisp32Ext?_ripRel {pfx suf : List (BitVec 8)} {isRipRel : Bool} {info : Disp32ExtInfo}
    (h : parseDisp32Ext? pfx suf isRipRel = some info) : info.ripRel = isRipRel := by
  unfold parseDisp32Ext? at h
  generalize X86.parsePrefixes (X86.Cursor.init pfx) = pp at h
  rcases pp with ⟨p, ⟨rem, pos⟩⟩
  dsimp only at h
  cases hBad : (p.seg != .none || p.ambiguousSeg || p.ambiguousRep || p.has67 || pfx.length + 4 + suf.length > X86.maxInstrLen)
  · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at h
    cases rem with
    | nil => cases h
    | cons op tail =>
        dsimp only at h
        cases h0F : (op.toNat == 0x0F)
        · simp only [h0F, Bool.false_eq_true, ↓reduceIte] at h
          exact parseDisp32Ext1B?_ripRel h
        · simp only [h0F, ↓reduceIte] at h
          split at h; · contradiction
          cases tail with
          | nil => cases h
          | cons op2 modTail => exact parseDisp32Ext0F?_ripRel h
  · simp [hBad] at h

set_option maxHeartbeats 800000 in
theorem decode_disp32Ext_exact {pfx suf : List (BitVec 8)} {isRipRel : Bool} {info : Disp32ExtInfo}
    (hP : parseDisp32Ext? pfx suf isRipRel = some info)
    (b0 b1 b2 b3 : BitVec 8) :
    X86.decode (pfx ++ [b0, b1, b2, b3] ++ suf) =
      some (info.mkInstr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64),
            pfx.length + 4 + suf.length) := by
  unfold parseDisp32Ext? at hP
  generalize hPP : X86.parsePrefixes (X86.Cursor.init pfx) = pp at hP
  rcases pp with ⟨p, ⟨rem, pos⟩⟩
  dsimp only at hP
  cases hBad : (p.seg != .none || p.ambiguousSeg || p.ambiguousRep || p.has67 || pfx.length + 4 + suf.length > X86.maxInstrLen) with
  | true => simp [hBad] at hP
  | false =>
  simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hP
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at hBad
  rcases hBad with ⟨⟨⟨⟨hSegB, hAmb⟩, hAmbRep⟩, h67⟩, hTotLe⟩
  have hSeg : p.seg = .none := by
    cases hs : p.seg <;> first | rfl | (rw [hs] at hSegB; exact absurd hSegB (by decide))
  have hPosAdd : pos + rem.length = pfx.length := by
    simpa using parsePrefixesAux_pos_add X86.maxInstrLen {} p pfx rem 0 pos hPP
  cases rem with
  | nil => cases hP
  | cons op tail =>
      dsimp only at hP
      have hPP' := parsePrefixes_append_eq (xs := [b0, b1, b2, b3] ++ suf) hPP (by simp)
      have hPos1 : pos + 1 ≤ X86.maxInstrLen := by simp only [List.length_cons] at hPosAdd; omega
      rw [show pfx ++ [b0, b1, b2, b3] ++ suf = pfx ++ ([b0, b1, b2, b3] ++ suf) by simp [List.append_assoc]]
      unfold X86.decode
      rw [hPP']
      simp only [List.cons_append, X86.Cursor.readU8, hPos1, ↓reduceIte, bind, Option.bind]
      by_cases h0F : op.toNat = 0x0F
      · rw [show (op.toNat == 0x0F) = true from beq_iff_eq.mpr h0F] at hP
        simp only [↓reduceIte] at hP
        split at hP; · contradiction
        rename_i hSufE
        have hSufNil : suf = [] := List.isEmpty_iff.mp (by cases hs : suf.isEmpty <;> simp [hs] at hSufE ⊢)
        subst hSufNil
        cases tail with
        | nil => cases hP
        | cons op2 modTail =>
            unfold parseDisp32Ext0F? at hP
            dsimp only at hP
            cases hMod : parseDisp32ModrmSibRel? p.rexX p.rexB isRipRel modTail with
            | none => rw [hMod] at hP; cases hP
            | some tr =>
                rcases tr with ⟨regBits, base?, index?⟩
                rw [hMod] at hP; dsimp only at hP
                have hPos2 : pos + 1 + 1 ≤ X86.maxInstrLen := by
                  simp only [List.length_cons] at hPosAdd; omega
                have hModLen : pos + 1 + 1 + modTail.length + 4 = pfx.length + 4 := by
                  simp only [List.length_cons] at hPosAdd; omega
                obtain ⟨modBits, rmBits, hDecMod⟩ :=
                  decodeModRM_disp32_suf_exact p (pos + 1 + 1) modTail [] b0 b1 b2 b3 isRipRel
                    (by omega) hSeg h67 hMod
                rw [hModLen] at hDecMod
                unfold X86.decode1Byte
                simp only [hAmb, hAmbRep, h0F, beq_self_eq_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                unfold X86.decode0F
                simp only [List.cons_append, X86.Cursor.readU8, hPos2, ↓reduceIte, bind, Option.bind]
                by_cases hB01 : op2.toNat = 0xB0 ∨ op2.toNat = 0xB1
                · have hB01b : (op2.toNat == 0xB0 || op2.toNat == 0xB1) = true := by
                    rcases hB01 with h | h <;> simp [h]
                  have hNotAB : (op2.toNat == 0xAB || op2.toNat == 0xB3 || op2.toNat == 0xBB) = false := by
                    rcases hB01 with h | h <;> simp [h]
                  have hNotBA : (op2.toNat == 0xBA) = false := by
                    rcases hB01 with h | h <;> simp [h]
                  simp only [hB01b, hNotAB, hNotBA, Bool.false_eq_true, ↓reduceIte] at hP ⊢
                  split at hP; · contradiction
                  rename_i hNotHi
                  split at hP; · contradiction
                  simp only [Option.some.injEq] at hP; subst hP
                  rw [show modTail ++ b0 :: b1 :: b2 :: b3 :: ([] ++ []) = modTail ++ [b0, b1, b2, b3] ++ [] by simp]
                  rw [hDecMod]
                  simp only [List.length_nil, Nat.add_zero]
                  rcases hB01 with h | h
                  · simp only [h, beq_self_eq_true, Bool.true_and] at hNotHi
                    have hHiF := Bool.eq_false_iff.mpr hNotHi
                    cases hLk : p.hasLock <;>
                      simp [h, Pure.pure, Disp32ExtInfo.mkInstr, Disp32ExtInfo.mkAddr, X86.DecodedModRM.rmOp,
                        X86.DecodedModRM.reg8, reg8_lowOfReg64_of_not_high hHiF,
                        show (OpSize.B8 == OpSize.B8) = true from rfl]
                  · have hNotB8 : (p.gpOpSize == .B8) = false := by
                      unfold X86.Prefixes.gpOpSize; cases p.rexW <;> cases p.has66 <;> rfl
                    cases hLk : p.hasLock <;>
                      simp [h, hNotB8, Pure.pure, Disp32ExtInfo.mkInstr, Disp32ExtInfo.mkAddr, X86.DecodedModRM.rmOp,
                        X86.DecodedModRM.reg64]
                · have hB01f : (op2.toNat == 0xB0 || op2.toNat == 0xB1) = false := by
                    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                    exact ⟨fun h => hB01 (Or.inl h), fun h => hB01 (Or.inr h)⟩
                  rw [hB01f] at hP; simp only [Bool.false_eq_true, ↓reduceIte] at hP
                  cases hLockF : p.hasLock with
                  | true => simp [hLockF] at hP
                  | false =>
                  rw [hLockF] at hP; simp only [Bool.false_eq_true, ↓reduceIte] at hP
                  -- All remaining 0F ops are SSE2 (`6F`, `7F`, `29`, `11`, `DB`, `DF`, `EB`, `EF`)
                  rw [List.length_nil, Nat.add_zero]
                  rw [show modTail ++ b0 :: b1 :: b2 :: b3 :: ([] ++ []) = modTail ++ [b0, b1, b2, b3] ++ [] by simp]
                  split at hP <;> try contradiction
                  all_goals
                    rename_i hO2 hSp
                    simp only [Option.some.injEq] at hP; subst hP
                    simp only [List.append_nil, Nat.add_assoc] at hDecMod
                    simp [hO2, X86.decodeSse0FAll, X86.decodeSse0F, hLockF, hSp, X86.decodeXmmRegRm, hDecMod, Pure.pure,
                      Disp32ExtInfo.mkInstr, Disp32ExtInfo.mkAddr,
                      X86.DecodedModRM.xmmReg, X86.DecodedModRM.xmmRm,
                      show (SsePfx.p66 == SsePfx.p66) = true from rfl]
      · -- 1-byte opcodes
        rw [show (op.toNat == 0x0F) = false from beq_eq_false_iff_ne.mpr h0F] at hP
        simp only [Bool.false_eq_true, ↓reduceIte] at hP
        unfold parseDisp32Ext1B? at hP
        split at hP; · contradiction
        cases hMod : parseDisp32ModrmSibRel? p.rexX p.rexB isRipRel tail with
        | none => rw [hMod] at hP; cases hP
        | some tr =>
            rcases tr with ⟨regBits, base?, index?⟩
            rw [hMod] at hP; dsimp only at hP
            have hModLen : pos + 1 + tail.length + 4 = pfx.length + 4 := by
              simp only [List.length_cons] at hPosAdd; omega
            obtain ⟨modBits, rmBits, hDecMod⟩ :=
              decodeModRM_disp32_suf_exact p (pos + 1) tail suf b0 b1 b2 b3 isRipRel
                (by omega) hSeg h67 hMod
            rw [hModLen] at hDecMod
            rw [show tail ++ b0 :: b1 :: b2 :: b3 :: ([] ++ suf) = tail ++ [b0, b1, b2, b3] ++ suf by
              simp [List.append_assoc]]
            unfold X86.decode1Byte
            simp only [hAmb, hAmbRep, beq_eq_false_iff_ne.mpr h0F, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            by_cases hAlu : op.toNat < 0x40 ∧ op.toNat % 8 < 4
            · have hAluB : (decide (op.toNat < 0x40) && decide (op.toNat % 8 < 4)) = true := by
                simp [hAlu.1, hAlu.2]
              have hAlu6 : (decide (op.toNat < 0x40) && decide (op.toNat % 8 < 6)) = true := by
                simp [hAlu.1, show op.toNat % 8 < 6 by omega]
              simp only [hAluB, hAlu6, ↓reduceIte] at hP ⊢
              split at hP; · contradiction
              rename_i hSufE
              have hSufNil : suf = [] := List.isEmpty_iff.mp (by cases hs : suf.isEmpty <;> simp [hs] at hSufE ⊢)
              subst hSufNil
              simp only [List.length_nil, Nat.add_zero]
              have hMod4 : op.toNat % 8 = 0 ∨ op.toNat % 8 = 1 ∨ op.toNat % 8 = 2 ∨ op.toNat % 8 = 3 := by omega
              rcases hMod4 with hm | hm | hm | hm
              · simp only [hm] at hP ⊢
                split at hP; · contradiction
                rename_i hOk
                replace hOk := Bool.eq_false_iff.mpr hOk
                simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hOk
                simp only [Option.some.injEq] at hP; subst hP
                rw [hDecMod]
                simp only [bind, Option.bind, X86.mkAlu, X86.DecodedModRM.rmOp, X86.DecodedModRM.reg8,
                  Disp32ExtInfo.mkInstr, Disp32ExtInfo.mkAddr, reg8_lowOfReg64_of_not_high hOk.1
                  ]
                cases hLk : p.hasLock
                · simp [show (OpSize.B8 == OpSize.B8) = true from rfl]
                · have hNeCmp : (X86.AluOp.ofBits3 (op.extractLsb' 3 3) == .cmp) = false := by
                    rcases hOk.2 with h | h; · rw [hLk] at h; cases h
                    · exact h
                  simp [hNeCmp, show (OpSize.B8 == OpSize.B8) = true from rfl]
              · simp only [hm] at hP ⊢
                split at hP; · contradiction
                rename_i hOk
                replace hOk := Bool.eq_false_iff.mpr hOk
                simp only [Bool.and_eq_false_iff] at hOk
                simp only [Option.some.injEq] at hP; subst hP
                rw [hDecMod]
                simp only [bind, Option.bind, X86.mkAlu, X86.DecodedModRM.rmOp, X86.DecodedModRM.reg64,
                  Disp32ExtInfo.mkInstr, Disp32ExtInfo.mkAddr]
                have hNotB8 : (p.gpOpSize == .B8) = false := by
                  unfold X86.Prefixes.gpOpSize; cases p.rexW <;> cases p.has66 <;> rfl
                cases hLk : p.hasLock
                · simp [hNotB8]
                · have hNeCmp : (X86.AluOp.ofBits3 (op.extractLsb' 3 3) == .cmp) = false := by
                    rcases hOk with h | h; · rw [hLk] at h; cases h
                    · exact h
                  simp [hNeCmp, hNotB8]
              · simp only [hm] at hP ⊢
                split at hP; · contradiction
                rename_i hOk
                replace hOk := Bool.eq_false_iff.mpr hOk
                simp only [Bool.or_eq_false_iff] at hOk
                simp only [Option.some.injEq] at hP; subst hP
                rw [hDecMod]
                simp [hOk.1.1, X86.DecodedModRM.rmOp, X86.RmOperand.toOperand, X86.DecodedModRM.reg8,
                  Disp32ExtInfo.mkInstr, Disp32ExtInfo.mkAddr, reg8_lowOfReg64_of_not_high hOk.1.2,
                  show (OpSize.B8 == OpSize.B8) = true from rfl]
              · simp only [hm] at hP ⊢
                split at hP; · contradiction
                rename_i hOk
                replace hOk := Bool.eq_false_iff.mpr hOk
                simp only [Bool.or_eq_false_iff] at hOk
                simp only [Option.some.injEq] at hP; subst hP
                rw [hDecMod]
                have hNotB8 : (p.gpOpSize == .B8) = false := by
                  unfold X86.Prefixes.gpOpSize; cases p.rexW <;> cases p.has66 <;> rfl
                simp [hOk.1, hNotB8, X86.DecodedModRM.rmOp, X86.RmOperand.toOperand, X86.DecodedModRM.reg64,
                  Disp32ExtInfo.mkInstr, Disp32ExtInfo.mkAddr]
            · have hAluF : (decide (op.toNat < 0x40) && decide (op.toNat % 8 < 4)) = false := by
                by_cases h1 : op.toNat < 0x40
                · simp [h1, show ¬(op.toNat % 8 < 4) from fun h2 => hAlu ⟨h1, h2⟩]
                · simp [h1]
              simp only [hAluF, Bool.false_eq_true, ↓reduceIte] at hP
              by_cases hG1 : op.toNat = 0x80 ∨ op.toNat = 0x81 ∨ op.toNat = 0x83
              · have hG1b : (op.toNat == 0x80 || op.toNat == 0x81 || op.toNat == 0x83) = true := by
                  rcases hG1 with h | h | h <;> simp [h]
                have hNotAlu6 : (decide (op.toNat < 0x40) && decide (op.toNat % 8 < 6)) = false := by
                  rcases hG1 with h | h | h <;> simp [h]
                simp only [hG1b, hNotAlu6, Bool.false_eq_true, ↓reduceIte] at hP ⊢
                split at hP; · contradiction
                rename_i hNotLkCmp
                replace hNotLkCmp := Bool.eq_false_iff.mpr hNotLkCmp
                simp only [Bool.and_eq_false_iff] at hNotLkCmp
                cases hImm : (if op.toNat == 0x83 then X86.Cursor.readS8As64 ⟨suf, pfx.length + 4⟩
                              else X86.Cursor.readGpImm (if op.toNat == 0x80 then OpSize.B8 else p.gpOpSize)
                                ⟨suf, pfx.length + 4⟩) with
                | none => rw [hImm] at hP; cases hP
                | some iv =>
                    rcases iv with ⟨imm, ⟨remI, posI⟩⟩
                    rw [hImm] at hP
                    cases remI with
                    | cons _ _ => cases hP
                    | nil =>
                        simp only [Option.some.injEq] at hP; subst hP
                        have hPosEq : posI = pfx.length + 4 + suf.length := by
                          by_cases h83 : op.toNat = 0x83
                          · simp only [h83, beq_self_eq_true, ↓reduceIte] at hImm
                            exact readS8As64_nil_pos hImm
                          · simp only [beq_eq_false_iff_ne.mpr h83, Bool.false_eq_true, ↓reduceIte] at hImm
                            exact readGpImm_nil_pos hImm
                        rw [hDecMod]
                        simp only [bind, Option.bind]
                        by_cases h83 : op.toNat = 0x83
                        · simp only [h83, beq_self_eq_true, ↓reduceIte] at hImm ⊢
                          rw [hImm]
                          simp only [hPosEq, X86.mkAlu, X86.DecodedModRM.rmOp, Disp32ExtInfo.mkInstr,
                            Disp32ExtInfo.mkAddr]
                          cases hLk : p.hasLock
                          · simp []
                          · have hNeCmp : (X86.AluOp.ofBits3 regBits == .cmp) = false := by
                              rcases hNotLkCmp with h | h; · rw [hLk] at h; cases h
                              · exact h
                            simp [hNeCmp]
                        · simp only [beq_eq_false_iff_ne.mpr h83, Bool.false_eq_true, ↓reduceIte] at hImm ⊢
                          rw [hImm]
                          simp only [hPosEq, X86.mkAlu, X86.DecodedModRM.rmOp, Disp32ExtInfo.mkInstr,
                            Disp32ExtInfo.mkAddr]
                          cases hLk : p.hasLock
                          · simp []
                          · have hNeCmp : (X86.AluOp.ofBits3 regBits == .cmp) = false := by
                              rcases hNotLkCmp with h | h; · rw [hLk] at h; cases h
                              · exact h
                            simp [hNeCmp]
              · have hG1f : (op.toNat == 0x80 || op.toNat == 0x81 || op.toNat == 0x83) = false := by
                  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                  exact ⟨⟨fun h => hG1 (Or.inl h), fun h => hG1 (Or.inr (Or.inl h))⟩,
                         fun h => hG1 (Or.inr (Or.inr h))⟩
                simp only [hG1f, Bool.false_eq_true, ↓reduceIte] at hP
                split at hP; · contradiction
                rename_i hNotLock
                have hLockF : p.hasLock = false := Bool.eq_false_iff.mpr hNotLock
                -- Remaining 1-byte opcodes: `88`, `89`, `8A`, `8B` (W16), `C6`, `C7`
                by_cases h88 : op.toNat = 0x88
                · simp only [h88, beq_self_eq_true, Bool.true_and] at hP
                  split at hP <;> try contradiction
                  rename_i hSufE
                  have hSufNil : suf = [] := List.isEmpty_iff.mp hSufE
                  subst hSufNil
                  split at hP; · contradiction
                  rename_i hNotHi
                  have hHiF : (Reg8.ofBits p.hasRex p.rexR regBits).isHigh = false := Bool.eq_false_iff.mpr hNotHi
                  simp only [Option.some.injEq] at hP; subst hP
                  simp only [h88, hLockF, show (decide (0x88 < 0x40)) = false from rfl,
                    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  rw [hDecMod]
                  simp [X86.DecodedModRM.rmOp, X86.DecodedModRM.reg8, Disp32ExtInfo.mkInstr,
                    Disp32ExtInfo.mkAddr, reg8_lowOfReg64_of_not_high hHiF]
                · simp only [beq_eq_false_iff_ne.mpr h88, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hP
                  by_cases h89 : op.toNat = 0x89
                  · simp only [h89, beq_self_eq_true, Bool.true_and] at hP
                    split at hP <;> try contradiction
                    rename_i hSufE
                    have hSufNil : suf = [] := List.isEmpty_iff.mp hSufE
                    subst hSufNil
                    simp only [Option.some.injEq] at hP; subst hP
                    simp only [h89, hLockF, show (decide (0x89 < 0x40)) = false from rfl,
                      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                    rw [hDecMod]
                    unfold X86.Prefixes.gpOpSize
                    cases p.rexW <;> cases p.has66 <;>
                      simp [X86.DecodedModRM.rmOp, X86.DecodedModRM.reg64, Disp32ExtInfo.mkInstr,
                        Disp32ExtInfo.mkAddr]
                  · simp only [beq_eq_false_iff_ne.mpr h89, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hP
                    by_cases h8A : op.toNat = 0x8A
                    · simp only [h8A, beq_self_eq_true, Bool.true_and] at hP
                      split at hP <;> try contradiction
                      rename_i hSufE
                      have hSufNil : suf = [] := List.isEmpty_iff.mp hSufE
                      subst hSufNil
                      split at hP; · contradiction
                      rename_i hOk
                      replace hOk := Bool.eq_false_iff.mpr hOk
                      simp only [Bool.or_eq_false_iff] at hOk
                      simp only [Option.some.injEq] at hP; subst hP
                      simp only [h8A, hLockF, show (decide (0x8A < 0x40)) = false from rfl,
                        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      rw [hDecMod]
                      simp [X86.DecodedModRM.rmOp, X86.RmOperand.toOperand, X86.DecodedModRM.reg8,
                        Disp32ExtInfo.mkInstr, Disp32ExtInfo.mkAddr, reg8_lowOfReg64_of_not_high hOk.1]
                    · simp only [beq_eq_false_iff_ne.mpr h8A, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hP
                      by_cases h8B : op.toNat = 0x8B
                      · simp only [h8B, beq_self_eq_true, Bool.true_and] at hP
                        split at hP <;> try contradiction
                        rename_i hCond
                        simp only [Bool.and_eq_true] at hCond
                        have hSufNil : suf = [] := List.isEmpty_iff.mp hCond.1
                        subst hSufNil
                        split at hP; · contradiction
                        simp only [Option.some.injEq] at hP; subst hP
                        simp only [h8B, hLockF, show (decide (0x8B < 0x40)) = false from rfl,
                          Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                        have hW16 : p.gpOpSize = .W16 := by
                          cases hs : p.gpOpSize <;> first | rfl | (rw [hs] at hCond; exact absurd hCond.2 (by decide))
                        rw [hDecMod]
                        simp [hW16, Pure.pure, X86.DecodedModRM.rmOp, X86.RmOperand.toOperand,
                          X86.DecodedModRM.reg64, Disp32ExtInfo.mkInstr, Disp32ExtInfo.mkAddr]
                      · simp only [beq_eq_false_iff_ne.mpr h8B, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hP
                        split at hP <;> try contradiction
                        rename_i hC67
                        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hC67
                        rcases hC67 with ⟨hOpC, hReg0⟩
                        cases hImm : X86.Cursor.readGpImm (if op.toNat == 0xC6 then OpSize.B8 else p.gpOpSize)
                            ⟨suf, pfx.length + 4⟩ with
                        | none => rw [hImm] at hP; cases hP
                        | some iv =>
                            rcases iv with ⟨imm, ⟨remI, posI⟩⟩
                            rw [hImm] at hP
                            cases remI with
                            | cons _ _ => cases hP
                            | nil =>
                                simp only [Option.some.injEq] at hP; subst hP
                                have hPosEq := readGpImm_nil_pos hImm
                                rcases hOpC with h | h
                                · simp only [h, hLockF, beq_self_eq_true, ↓reduceIte,
                                    show (decide (0xC6 < 0x40)) = false from rfl, Bool.false_and,
                                    Bool.false_eq_true] at hImm ⊢
                                  rw [hDecMod]
                                  simp only [bind, Option.bind, hReg0, beq_self_eq_true, ↓reduceIte]
                                  rw [hImm]
                                  simp [hPosEq, X86.DecodedModRM.rmOp, Disp32ExtInfo.mkInstr, Disp32ExtInfo.mkAddr]
                                · simp only [h, hLockF, show (0xC7 == 0xC6) = false from rfl,
                                    show (decide (0xC7 < 0x40)) = false from rfl, Bool.false_and,
                                    Bool.false_eq_true, ↓reduceIte] at hImm ⊢
                                  rw [hDecMod]
                                  simp only [bind, Option.bind, hReg0, beq_self_eq_true, ↓reduceIte]
                                  rw [hImm]
                                  simp [hPosEq, X86.DecodedModRM.rmOp, Disp32ExtInfo.mkInstr, Disp32ExtInfo.mkAddr]

/-! ## 4. `GOTPCREL*` Data-Ref Load (`mov r64, [rip + sym@GOTPCREL]` + Relaxations) -/

/-- The three linked 7-byte realizations of a `GOTPCREL*` data load `mov r64, [rip + sym@GOTPCREL]`. -/
inductive GotMovBytesRes (atom : CodeAtom) (pl : LinkPlacement) (linkedBytes : List (BitVec 8))
    (r : RelocSite) (rex modrm : BitVec 8) : Prop where
  | unrelaxed (s3 s4 s5 s6 : BitVec 8)
      (htake : (linkedBytes.drop (r.offset - 3)).take 7 = [rex, 0x8B#8, modrm, s3, s4, s5, s6])
      (hrng : X86.Obj.relocInRange r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
        (pl.gotSlot r.target) r.addend = true)
      (hdisp : X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0 =
        X86.Obj.relocWord32 r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
          (pl.gotSlot r.target) r.addend)
  | movToLea (s3 s4 s5 s6 : BitVec 8)
      (htake : (linkedBytes.drop (r.offset - 3)).take 7 = [rex, 0x8D#8, modrm, s3, s4, s5, s6])
      (hrng : X86.Obj.relocInRange .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) r.addend = true)
      (hdisp : X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0 =
        X86.Obj.relocWord32 .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
          (pl.codeTargetBase r.target) r.addend)
  | movToImm32 (s0 s2 s3 s4 s5 s6 : BitVec 8)
      (htake : (linkedBytes.drop (r.offset - 3)).take 7 = [s0, 0xC7#8, s2, s3, s4, s5, s6])
      (hRex : s0 = X86.ObjLink.expectedMovImmRex rex)
      (hMod : s2 = (0xC0#8 ||| ((modrm >>> 3) &&& 0x07#8)))
      (hrng : X86.Obj.relocInRange .abs32s (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) (r.addend + 4) = true)
      (hdisp : X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0 =
        X86.Obj.relocWord32 .abs32s (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
          (pl.codeTargetBase r.target) (r.addend + 4))

private theorem word32OfBytesLE_leBytes32_rel (w : BitVec 32) :
    X86.Obj.word32OfBytesLE (X86.Obj.leBytes32 w) 0 = w := by
  simp only [X86.Obj.leBytes32, reloc_word32OfBytesLE_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  grind

theorem gotMovBytesRes_of_window {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} {r : RelocSite}
    {rex modrm s0 s1 s2 s3 s4 s5 s6 : BitVec 8}
    (hgot : r.kind.isGotPcRel = true)
    (hRex : rex = 0x48#8 ∨ rex = 0x4C#8)
    (hMod : (modrm &&& 0xC7#8) = 0x05#8)
    (htake : (linkedBytes.drop (r.offset - 3)).take 7 = [s0, s1, s2, s3, s4, s5, s6])
    (hchk : X86.ObjLink.checkGotWindow7 r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
      (pl.codeTargetBase r.target) (pl.gotSlot r.target) r.addend
      rex 0x8B#8 modrm s0 s1 s2 s3 s4 s5 s6 = true) :
    GotMovBytesRes atom pl linkedBytes r rex modrm := by
  unfold X86.ObjLink.checkGotWindow7 at hchk
  have hRex40 : (rex &&& 0xF0#8) = 0x40#8 := by rcases hRex with rfl | rfl <;> rfl
  unfold X86.ObjLink.detectGotRelaxBytes at hchk
  simp only [beq_self_eq_true, hMod, Bool.and_self, ↓reduceIte] at hchk
  by_cases hLea : (s1 == 0x8D#8 && s2 == modrm) = true
  · simp only [hLea, ↓reduceIte, X86.ObjLink.gotRelaxDispOk, X86.ObjLink.patchCodeRelocBytes,
      X86.Obj.relocPatchBytes, Bool.and_eq_true, beq_iff_eq] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hLea
    rcases hLea with ⟨rfl, rfl⟩
    rcases hchk with ⟨rfl, hrng, hbytes⟩
    exact .movToLea s3 s4 s5 s6 htake hrng (by rw [hbytes]; exact word32OfBytesLE_leBytes32_rel _)
  · simp only [Bool.eq_false_iff.mpr hLea, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hImm : s1 = 0xC7#8 ∧ s2 = (0xC0#8 ||| ((modrm >>> 3) &&& 0x07#8)) ∧
        s0 = X86.ObjLink.expectedMovImmRex rex
    · rcases hImm with ⟨rfl, rfl, rfl⟩
      simp only [beq_self_eq_true, hRex40, ↓reduceIte, X86.ObjLink.gotRelaxDispOk,
        X86.ObjLink.patchCodeRelocBytes, X86.Obj.relocPatchBytes, Bool.and_eq_true, beq_iff_eq] at hchk
      exact .movToImm32 (X86.ObjLink.expectedMovImmRex rex) (0xC0#8 ||| ((modrm >>> 3) &&& 0x07#8))
        s3 s4 s5 s6 htake rfl rfl hchk.1 (by rw [hchk.2]; exact word32OfBytesLE_leBytes32_rel _)
    · have hNotImm : (if (s1 == 0xC7#8) = true then
          if (s2 == (0xC0#8 ||| ((modrm >>> 3) &&& 0x07#8))) = true then
            if (rex &&& 0xF0#8) == 0x40#8 then
              if (s0 == X86.ObjLink.expectedMovImmRex rex) = true then some (X86.ObjLink.GotRelaxKind.movToImm32 true) else none
            else some (.movToImm32 false)
          else none else none) = none := by
        by_cases h1 : s1 = 0xC7#8
        · subst h1; simp only [beq_self_eq_true, ↓reduceIte, hRex40]
          by_cases h2 : s2 = (0xC0#8 ||| ((modrm >>> 3) &&& 0x07#8))
          · subst h2; simp only [beq_self_eq_true, ↓reduceIte]
            have h3 : s0 ≠ X86.ObjLink.expectedMovImmRex rex := fun hs => hImm ⟨rfl, rfl, hs⟩
            simp [beq_eq_false_iff_ne.mpr h3]
          · simp [beq_eq_false_iff_ne.mpr h2]
        · simp [beq_eq_false_iff_ne.mpr h1]
      rw [hNotImm] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hrng⟩, hbytes⟩
      have hpatch : X86.ObjLink.patchCodeRelocBytes r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
          (pl.gotSlot r.target) r.addend =
          X86.Obj.leBytes32 (X86.Obj.relocWord32 r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
            (pl.gotSlot r.target) r.addend) := by
        cases hk : r.kind <;> simp [hk, X86.Obj.RelocKind.isGotPcRel] at hgot
        all_goals simp [X86.ObjLink.patchCodeRelocBytes, X86.Obj.relocPatchBytes]
      rw [hpatch] at hbytes
      exact .unrelaxed s3 s4 s5 s6 htake hrng (by rw [hbytes]; exact word32OfBytesLE_leBytes32_rel _)

theorem decode_gotMov_unrelaxed {rex modrm s3 s4 s5 s6 : BitVec 8}
    (hRex : rex = 0x48#8 ∨ rex = 0x4C#8)
    (hMod : (modrm &&& 0xC7#8) = 0x05#8) :
    X86.decode [rex, 0x8B#8, modrm, s3, s4, s5, s6] =
      some (.mov .Q64 (.reg (Reg64.ofRexBit (rex == 0x4C#8) ((modrm >>> 3).extractLsb' 0 3)))
        (.mem { seg := .none, base := none, index := none,
                disp := (X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64,
                ripRel := true, addr32 := false }), 7) := by
  have hModBits : modrm.extractLsb' 6 2 = 0#2 ∧ modrm.extractLsb' 0 3 = 5#3 := by
    have h1 : ∀ b : BitVec 8, (b &&& 0xC7#8) = 0x05#8 →
        b.extractLsb' 6 2 = 0#2 ∧ b.extractLsb' 0 3 = 5#3 := by decide
    exact h1 modrm hMod
  have hRegEq : modrm.extractLsb' 3 3 = (modrm >>> 3).extractLsb' 0 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_ushiftRight, hi, Nat.add_comm]
  rcases hRex with rfl | rfl <;>
    (unfold X86.decode
     change (do let (op, c2) ← X86.Cursor.readU8 ⟨[0x8B#8, modrm, s3, s4, s5, s6], 1⟩
                X86.decode1Byte { rex := some _, sawRex := true } op c2) = _
     simp [X86.Cursor.readU8, X86.decode1Byte, X86.decodeModRM, X86.Cursor.readS32As64,
       X86.Cursor.readU32, X86.maxInstrLen, hModBits.1, hModBits.2, hRegEq,
       X86.DecodedModRM.reg64, X86.DecodedModRM.rmOp, X86.RmOperand.toOperand, X86.Prefixes.gpOpSize,
       X86.Prefixes.rexW, X86.Prefixes.rexR, reloc_word32OfBytesLE_eq])

theorem decode_gotMov_lea {rex modrm s3 s4 s5 s6 : BitVec 8}
    (hRex : rex = 0x48#8 ∨ rex = 0x4C#8)
    (hMod : (modrm &&& 0xC7#8) = 0x05#8) :
    X86.decode [rex, 0x8D#8, modrm, s3, s4, s5, s6] =
      some (.lea .Q64 (Reg64.ofRexBit (rex == 0x4C#8) ((modrm >>> 3).extractLsb' 0 3))
        { seg := .none, base := none, index := none,
          disp := (X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64,
          ripRel := true, addr32 := false }, 7) := by
  have hModBits : modrm.extractLsb' 6 2 = 0#2 ∧ modrm.extractLsb' 0 3 = 5#3 := by
    have h1 : ∀ b : BitVec 8, (b &&& 0xC7#8) = 0x05#8 →
        b.extractLsb' 6 2 = 0#2 ∧ b.extractLsb' 0 3 = 5#3 := by decide
    exact h1 modrm hMod
  have hRegEq : modrm.extractLsb' 3 3 = (modrm >>> 3).extractLsb' 0 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_ushiftRight, hi, Nat.add_comm]
  rcases hRex with rfl | rfl <;>
    (unfold X86.decode
     change (do let (op, c2) ← X86.Cursor.readU8 ⟨[0x8D#8, modrm, s3, s4, s5, s6], 1⟩
                X86.decode1Byte { rex := some _, sawRex := true } op c2) = _
     simp [X86.Cursor.readU8, X86.decode1Byte, X86.decodeModRM, X86.Cursor.readS32As64,
       X86.Cursor.readU32, X86.maxInstrLen, hModBits.1, hModBits.2, hRegEq,
       X86.DecodedModRM.reg64, X86.Prefixes.gpOpSize,
       X86.Prefixes.rexW, X86.Prefixes.rexR, reloc_word32OfBytesLE_eq])

theorem decode_gotMov_imm32 {rex modrm s3 s4 s5 s6 : BitVec 8}
    (hRex : rex = 0x48#8 ∨ rex = 0x4C#8) :
    X86.decode [X86.ObjLink.expectedMovImmRex rex, 0xC7#8,
                0xC0#8 ||| ((modrm >>> 3) &&& 0x07#8), s3, s4, s5, s6] =
      some (.mov .Q64 (.reg (Reg64.ofRexBit (rex == 0x4C#8) ((modrm >>> 3).extractLsb' 0 3)))
        (.imm ((X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64)), 7) := by
  have hParts : ∀ b : BitVec 8,
      let m2 := 0xC0#8 ||| ((b >>> 3) &&& 0x07#8)
      m2.extractLsb' 6 2 = 3#2 ∧ m2.extractLsb' 3 3 = 0#3 ∧
      m2.extractLsb' 0 3 = (b >>> 3).extractLsb' 0 3 := by decide
  obtain ⟨hM3, hR0, hRm⟩ := hParts modrm
  rcases hRex with rfl | rfl <;>
    (unfold X86.decode
     simp only [X86.ObjLink.expectedMovImmRex]
     change (do let (op, c2) ← X86.Cursor.readU8 ⟨[0xC7#8, 0xC0#8 ||| ((modrm >>> 3) &&& 0x07#8), s3, s4, s5, s6], 1⟩
                X86.decode1Byte { rex := some _, sawRex := true } op c2) = _
     simp [X86.Cursor.readU8, X86.decode1Byte, X86.decodeModRM, X86.Cursor.readGpImm,
       X86.Cursor.readS32As64, X86.Cursor.readU32, X86.maxInstrLen, hM3, hR0, hRm,
       X86.DecodedModRM.rmOp, X86.Prefixes.gpOpSize,
       X86.Prefixes.rexW, X86.Prefixes.rexB, reloc_word32OfBytesLE_eq])

private theorem read64_of_leBytes64 {m : X86.Memory} {addr val : BitVec 64}
    (hRead : ∀ (k : Nat) (hk : k < (AsmCore.leBytes64 val).length),
      m.read8 (addr + BitVec.ofNat 64 k) = (AsmCore.leBytes64 val)[k]'hk) :
    m.read64 addr = val := by
  have hLen : (AsmCore.leBytes64 val).length = 8 := by simp [AsmCore.leBytes64]
  have h0 := hRead 0 (by omega); have h1 := hRead 1 (by omega)
  have h2 := hRead 2 (by omega); have h3 := hRead 3 (by omega)
  have h4 := hRead 4 (by omega); have h5 := hRead 5 (by omega)
  have h6 := hRead 6 (by omega); have h7 := hRead 7 (by omega)
  simp only [BitVec.add_zero] at h0
  simp only [AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [AsmCore.Mem.read64, BitVec.add_zero,
    
    
    
    
    ]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  grind

theorem step_gotMov_unrelaxed {cfg : X86.RunCfg} {pc disp gotAddr val : BitVec 64}
    {bs : List (BitVec 8)} {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst)
      (.mem { seg := .none, base := none, index := none, disp := disp,
              ripRel := true, addr32 := false }), bs.length))
    (hGotAddr : pc + BitVec.ofNat 64 bs.length + disp = gotAddr) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo gotAddr .discarded (AsmCore.leBytes64 val))
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst val) ∗ X86.ptsTo gotAddr .discarded (AsmCore.leBytes64 val)) := by
  have hReach := X86.Reaches.step_mem_read (cfg := cfg) (pc := pc)
    (nextPc := pc + BitVec.ofNat 64 bs.length) (bs := bs) (addr := gotAddr) (q := .discarded)
    (memBs := AsmCore.leBytes64 val) (rb := rb) (rb' := rb.writeReg64 dst val)
    (ug := 0#16) (uf := .none)
    hext hpos hle15 hdec fun s hRun hRip hRb hCan hRead => by
      have hRdLen : (AsmCore.leBytes64 val).length = 8 := by simp [AsmCore.leBytes64]
      have hR64 : s.mem.read64 gotAddr = val := read64_of_leBytes64 hRead
      have hEff :
          X86.evalAddr s { seg := .none, base := none, index := none, disp := disp,
                           ripRel := true, addr32 := false } bs.length = gotAddr := by
        simp [X86.evalAddr, X86.evalEffectiveOffset, hRip, hGotAddr]
      rw [hRdLen] at hCan
      subst hRb
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.readOpSize,
        X86.writeRmOperand, X86.CpuState.writeRegSize, X86.CpuState.writeReg64,
        X86.EvalResult.pure, X86Regs.ofState, X86Regs.writeReg64, X86.CpuState.setRip,
        hEff, hCan, hR64, hRun, hRip])
  refine X86.Reaches.mono_post (fun pc' => ?_) hReach
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 .none (rb.writeReg64 dst val) rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
           (⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.ptsTo gotAddr .discarded (AsmCore.leBytes64 val)))) ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.sepExists_elim fun rbFinal => ?_
  refine X86.Entails.trans (by sep_perm) ?_
  refine X86.pure_sepConj_elim_left fun hAg => ?_
  rw [X86Regs.agreeExcept_zero_iff.mp hAg]; sep_perm

theorem step_gotMov_imm32 {cfg : X86.RunCfg} {pc val : BitVec 64}
    {bs : List (BitVec 8)} {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.imm val), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn (rb.writeReg64 dst val)) := by
  have hReach := X86.Reaches.step_pure (cfg := cfg) (pc := pc)
    (nextPc := pc + BitVec.ofNat 64 bs.length) (bs := bs) (rb := rb) (rb' := rb.writeReg64 dst val)
    (ug := 0#16) (uf := .none)
    hext hpos hle15 hdec fun s hRun hRip hRb => by
      subst hRb
      have hMask : val &&& 0xFFFFFFFFFFFFFFFF#64 = val := by
        rw [show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) = BitVec.allOnes 64 by decide]
        exact BitVec.and_allOnes
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.opSizeMask, hMask,
        X86.writeRmOperand, X86.CpuState.writeRegSize, X86.CpuState.writeReg64,
        X86.EvalResult.pure, X86Regs.ofState, X86Regs.writeReg64, X86.CpuState.setRip, hRun, hRip])
  refine X86.Reaches.mono_post (fun pc' => ?_) hReach
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 .none (rb.writeReg64 dst val) rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
           ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝)) ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.sepExists_elim fun rbFinal => ?_
  refine X86.Entails.trans (by sep_perm) ?_
  refine X86.pure_sepConj_elim_left fun hAg => ?_
  rw [X86Regs.agreeExcept_zero_iff.mp hAg]; sep_perm

/-! ## 5. Indirect Calls (`cert_call_ind_reg`, `cert_call_ind_mem`) -/

private theorem cert_call_ind_after_push {runCfg : X86.RunCfg} {nextRip targetAddr : BitVec 64}
    {ctx Pextra : X86.SepProp} [X86.SepPersistent ctx] {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    (h8 : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false) (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg targetAddr ctx fnSpec)
    (hExtra : Pextra ⊢ fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)) :
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    ∀ pc1, X86.Reaches runCfg pc1
      ((⌜pc1 = targetAddr⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 .none rbEntry rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
        X86.ptsTo (rb.readReg64 .rsp - 8#64) .full (AsmCore.leBytes64 nextRip)) ∗
       (ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗ Pextra))
      (fun pc' =>
        ⌜pc' = nextRip⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  intro rbEntry pc1
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.Reaches.pure_left fun hpc1 => ?_
  subst hpc1
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun rbFinal => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.Reaches.pure_left fun hAg => ?_
  have hRbEq : rbFinal = rbEntry := X86Regs.agreeExcept_zero_iff.mp hAg; subst hRbEq
  have hRspEntry : rbEntry.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := rfl
  have hArgsEq : readCallConvArgs fnSpec.cc rbEntry = readCallConvArgs fnSpec.cc rb :=
    readCallConvArgs_writeRsp rb (rb.readReg64 .rsp - 8#64) hNoRsp
  have hCalleeR := hCallee rbEntry nextRip (cap - 8) (X86.rspAligned16_sub8_entry hAlign hRspGe) hDf (by omega)
  refine X86.Reaches.bupd_post (X86.Reaches.mono_post (fun pc' => ?_)
    (X86.Reaches.mono_pre (by
      rw [hRspEntry, hArgsEq]
      exact X86.Entails.trans (by sep_perm : _ ⊢
        (ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗ X86.regsOwn rbEntry ∗
          X86.ptsTo (rb.readReg64 .rsp - 8#64) .full (AsmCore.leBytes64 nextRip) ∗
          X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗ Pextra))
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hExtra))))))
      ) hCalleeR))
  rw [hRspEntry, hArgsEq]
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' => ?_)) (X86.bupd_frame_l _ _)
  refine X86.pure_sepConj_elim_left fun hPres => ?_
  have hRspBack : rb'.readReg64 .rsp = rb.readReg64 .rsp := by
    have hr := hPres.rsp_eq; rw [hRspEntry, BitVec.sub_add_cancel] at hr; exact hr
  have hRejoin := X86.retSlot_pop_join (rsp := rb.readReg64 .rsp) (retAddr := nextRip) h8 h264
  refine X86.Entails.trans (by sep_perm : _ ⊢
      ((X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗ X86.retSlot (rb.readReg64 .rsp - 8#64) nextRip) ∗
       (X86.regsOwn rb' ∗ fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hRejoin)
    (X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_))
  exact X86.Entails.trans (by sep_perm : _ ⊢
      (X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
       fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')))
    (X86.Entails.trans
      (X86.pure_sepConj_intro_left (φ := rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb')
        ⟨hRspBack, hPres⟩ X86.Entails.rfl)
      (X86.sepExists_intro (fun rb' =>
        ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
        X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) rb'))

/-- Execute an indirect register `call r64` instruction to a verified `FnSpecAt`. -/
theorem cert_call_ind_reg {runCfg : X86.RunCfg} {pc : BitVec 64} {r : Reg64}
    {bs : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    (hext : runCfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callInd (.reg r), bs.length))
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg (rb.readReg64 r) ctx fnSpec) :
    let nextRip := pc + BitVec.ofNat 64 bs.length
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg pc
      (X86.codeAt pc bs ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' =>
        ⌜pc' = nextRip⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  intro nextRip rbEntry
  have h8 : 8 ≤ cap := by omega
  refine X86.Reaches.mono_pre (P' := ⌜cap ≤ 2 ^ 64⌝ ∗ (X86.codeAt pc bs ∗ ctx ∗ tlsRes fnSpec.tls ∗
      x86V4Arch.ditInv fnSpec.lm ∗ X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)))
    (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_left _ (X86.extract_pers (X86.stackBytes_length_le (rb.readReg64 .rsp) cap)))))))) (by sep_perm))
    (X86.Reaches.pure_left fun h264 => ?_)
  have hLen8 : (AsmCore.leBytes64 nextRip).length = 8 := by simp [AsmCore.leBytes64]
  have hStep : X86.Reaches runCfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit (rb.readReg64 .rsp - 8#64) (AsmCore.leBytes64 nextRip).length)
      (fun pc' => ⌜pc' = rb.readReg64 r⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 .none rbEntry rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
        X86.ptsTo (rb.readReg64 .rsp - 8#64) .full (AsmCore.leBytes64 nextRip)) := by
    refine X86.Reaches.step_mem_write_uninit hext hpos hle15 hdec fun s hRun hRip hRb hWr => ?_
    have hW64 : X86.writeOpSize s.mem .Q64 (rb.readReg64 .rsp - 8#64) nextRip =
        some (s.mem.writeBytes (rb.readReg64 .rsp - 8#64) (AsmCore.leBytes64 nextRip)) := by
      simp [X86.writeOpSize, show s.mem.canWrite (rb.readReg64 .rsp - 8#64) 8 = true by rwa [hLen8] at hWr,
        X86.mem_write64_eq_writeBytes]
    have hRes : X86.execInstPure (.callInd (.reg r)) bs.length s = X86.EvalResult.pure
        (((s.setMem (s.mem.writeBytes (rb.readReg64 .rsp - 8#64) (AsmCore.leBytes64 nextRip))).writeReg64
            .rsp (rb.readReg64 .rsp - 8#64)).setRip (rb.readReg64 r)) := by
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.CpuState.readRegSize,
        show s.readReg64 r = rb.readReg64 r by rw [← hRb]; rfl,
        show s.readReg64 .rsp = rb.readReg64 .rsp by rw [← hRb]; rfl, hRip, hW64, nextRip])
    rw [hRes]; have hSmall : (AsmCore.leBytes64 nextRip).length ≤ 2 ^ 64 := by rw [hLen8]; omega
    exact ⟨hRun, rfl, by subst hRb; rfl, fun a => X86.mem_writeBytes_perm s.mem _ _ a,
      fun a => X86.mem_writeBytes_anon s.mem _ _ a, fun i hi => X86.mem_writeBytes_in s.mem _ _ hSmall i hi,
      fun a ha => X86.mem_writeBytes_cells_out s.mem _ _ hSmall ha, rfl, rfl, rfl, rfl, rfl⟩
  refine X86.Reaches.trans
    (X86.Reaches.mono_pre (by
        rw [hLen8]
        exact X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_left _ (X86.retSlot_push_split (rsp := rb.readReg64 .rsp) h8))))))) (by sep_perm))
      (X86.Reaches.frame _ hStep))
    (cert_call_ind_after_push h8 h264 hNoRsp hAlign hRspGe hDf hCap hCallee X86.Entails.rfl)

/-- Single-step machine rule for `call qword [addr]`: reads `targetAddr` from `ptsTo eff dq memBs`,
    pushes `pc + bs.length` into `ptsToUninit (rsp - 8) 8`, and transfers control to `targetAddr`
    while preserving `ptsTo eff dq memBs`. -/
theorem step_call_ind_mem_only {runCfg : X86.RunCfg} {pc eff : BitVec 64} {addr : X86.MemAddr}
    {dq : Dfrac} {memBs : List (BitVec 8)} {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callInd (.mem addr), bs.length))
    (hMemLen : memBs.length = 8)
    (hEffS : ∀ s : X86.State, s.rip = pc → X86Regs.ofState s = rb → X86.evalAddr s addr bs.length = eff) :
    let nextRip := pc + BitVec.ofNat 64 bs.length
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo eff dq memBs ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 8#64) 8)
      (fun pc' => ⌜pc' = AsmCore.word64OfBytesLE memBs 0⌝ ∗
        X86.regsOwn rbEntry ∗ X86.ptsTo eff dq memBs ∗
        X86.retSlot (rb.readReg64 .rsp - 8#64) nextRip) := by
  intro nextRip rbEntry
  let targetAddr := AsmCore.word64OfBytesLE memBs 0
  have hLen8 : (AsmCore.leBytes64 nextRip).length = 8 := by simp [AsmCore.leBytes64]
  have hStep : X86.Reaches runCfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo eff dq memBs ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 8#64) (AsmCore.leBytes64 nextRip).length)
      (fun pc' => ⌜pc' = targetAddr⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 .none rbEntry rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
        X86.ptsTo eff dq memBs ∗
        X86.ptsTo (rb.readReg64 .rsp - 8#64) .full (AsmCore.leBytes64 nextRip)) := by
    refine X86.Reaches.step_mem_read_write_uninit hext hpos hle15 hdec fun s hRun hRip hRb hRd hRdBs hWr => ?_
    have hRd64 : s.mem.read64 eff = targetAddr := by
      have h0 := hRdBs 0 (by omega); have h1 := hRdBs 1 (by omega)
      have h2 := hRdBs 2 (by omega); have h3 := hRdBs 3 (by omega)
      have h4 := hRdBs 4 (by omega); have h5 := hRdBs 5 (by omega)
      have h6 := hRdBs 6 (by omega); have h7 := hRdBs 7 (by omega)
      simp only [BitVec.add_zero] at h0
      rcases memBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals try (simp at hMemLen)
      cases rest with
      | cons _ _ => simp at hMemLen
      | nil =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [AsmCore.Mem.read64, BitVec.add_zero, h0, h1, h2, h3, h4, h5, h6, h7,
            targetAddr, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            BitVec.getLsbD_append]
          grind
    have hW64 : X86.writeOpSize s.mem .Q64 (rb.readReg64 .rsp - 8#64) nextRip =
        some (s.mem.writeBytes (rb.readReg64 .rsp - 8#64) (AsmCore.leBytes64 nextRip)) := by
      simp [X86.writeOpSize, show s.mem.canWrite (rb.readReg64 .rsp - 8#64) 8 = true by rwa [hLen8] at hWr,
        X86.mem_write64_eq_writeBytes]
    have hRes : X86.execInstPure (.callInd (.mem addr)) bs.length s = X86.EvalResult.pure
        (((s.setMem (s.mem.writeBytes (rb.readReg64 .rsp - 8#64) (AsmCore.leBytes64 nextRip))).writeReg64
            .rsp (rb.readReg64 .rsp - 8#64)).setRip targetAddr) := by
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize,
        hEffS s hRip hRb, show s.mem.canRead eff 8 = true by rwa [hMemLen] at hRd, hRd64,
        show s.readReg64 .rsp = rb.readReg64 .rsp by rw [← hRb]; rfl, hRip, hW64, nextRip])
    rw [hRes]; have hSmall : (AsmCore.leBytes64 nextRip).length ≤ 2 ^ 64 := by rw [hLen8]; omega
    exact ⟨hRun, rfl, by subst hRb; rfl, fun a => X86.mem_writeBytes_perm s.mem _ _ a,
      fun a => X86.mem_writeBytes_anon s.mem _ _ a, fun i hi => X86.mem_writeBytes_in s.mem _ _ hSmall i hi,
      fun a ha => X86.mem_writeBytes_cells_out s.mem _ _ hSmall ha, rfl, rfl, rfl, rfl, rfl⟩
  rw [hLen8] at hStep
  refine X86.Reaches.mono_post (fun pc' => ?_) hStep
  dsimp only [X86.retSlot, X86.ptsToU64, targetAddr]
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 .none rbEntry rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
        (⌜pc' = AsmCore.word64OfBytesLE memBs 0⌝ ∗ X86.ptsTo eff dq memBs ∗
          X86.ptsTo (rb.readReg64 .rsp - 8#64) .full (AsmCore.leBytes64 nextRip)))) ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.sepExists_elim fun rbFinal => ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.pure_sepConj_elim_left fun hAg => ?_)
  rw [X86Regs.agreeExcept_zero_iff.mp hAg]; sep_perm

/-- Execute an indirect memory `call qword [addr]` instruction using `ptsTo eff dq memBs`,
    restoring `ptsTo eff dq memBs` into the callee's precondition wand before entering `FnSpecAt`. -/
theorem cert_call_ind_mem {runCfg : X86.RunCfg} {pc eff : BitVec 64} {addr : X86.MemAddr}
    {dq : Dfrac} {memBs : List (BitVec 8)}
    {bs : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    (hext : runCfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callInd (.mem addr), bs.length))
    (hMemLen : memBs.length = 8)
    (hEffS : ∀ s : X86.State, s.rip = pc → X86Regs.ofState s = rb → X86.evalAddr s addr bs.length = eff)
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg (AsmCore.word64OfBytesLE memBs 0) ctx fnSpec) :
    let nextRip := pc + BitVec.ofNat 64 bs.length
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg pc
      (X86.codeAt pc bs ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.ptsTo eff dq memBs ∗
        (X86.ptsTo eff dq memBs -∗ fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)))
      (fun pc' =>
        ⌜pc' = nextRip⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  intro nextRip rbEntry
  have h8 : 8 ≤ cap := by omega
  refine X86.Reaches.mono_pre (P' := ⌜cap ≤ 2 ^ 64⌝ ∗ (X86.codeAt pc bs ∗ ctx ∗ tlsRes fnSpec.tls ∗
      x86V4Arch.ditInv fnSpec.lm ∗ X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      X86.ptsTo eff dq memBs ∗ (X86.ptsTo eff dq memBs -∗ fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))))
    (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_left _ (X86.extract_pers (X86.stackBytes_length_le (rb.readReg64 .rsp) cap)))))))) (by sep_perm))
    (X86.Reaches.pure_left fun h264 => ?_)
  have hStep := step_call_ind_mem_only (runCfg := runCfg) (pc := pc) (eff := eff) (addr := addr)
    (dq := dq) (memBs := memBs) (bs := bs) (rb := rb) hext hpos hle15 hdec hMemLen hEffS
  refine X86.Reaches.trans
    (X86.Reaches.mono_pre
      (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_left _ (X86.retSlot_push_split (rsp := rb.readReg64 .rsp) h8))))))) (by sep_perm))
      (X86.Reaches.frame _ hStep))
    fun pc1 => X86.Reaches.mono_pre
      (X86.Entails.trans (by dsimp only [X86.retSlot, X86.ptsToU64]; sep_perm :
          _ ⊢ (X86.regsOwn rbEntry ∗
            (⌜pc1 = AsmCore.word64OfBytesLE memBs 0⌝ ∗
              X86.ptsTo (rb.readReg64 .rsp - 8#64) .full (AsmCore.leBytes64 nextRip) ∗
              ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
              X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
              X86.ptsTo eff dq memBs ∗
              (X86.ptsTo eff dq memBs -∗ fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)))))
        (X86.Entails.trans (X86.sepConj_mono_left _
          (X86.sepExists_intro (fun rbFinal => ⌜X86Regs.agreeExcept 0#16 .none rbEntry rbFinal⌝ ∗ X86.regsOwn rbFinal) rbEntry
            |>.trans X86.Entails.rfl |> fun _ => X86.Entails.trans (X86.pure_sepConj_intro_left (X86Regs.agreeExcept_refl _ _ _) X86.Entails.rfl)
              (X86.sepExists_intro (fun rbFinal => ⌜X86Regs.agreeExcept 0#16 .none rbEntry rbFinal⌝ ∗ X86.regsOwn rbFinal) rbEntry)))
          (by sep_perm)))
      (cert_call_ind_after_push h8 h264 hNoRsp hAlign hRspGe hDf hCap hCallee
        (X86.sepImp_mp (X86.ptsTo eff dq memBs) (fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))) pc1)

/-! ## 6. Switch Jump-Table Dispatch (`JmpInd`) & Scratch `pop r64` -/

/-- Parse `[REX?] FF 24 <sib>` for a dense jump-table dispatch `jmp qword [idx*8 + disp32]`. -/
@[expose] def parseJmpIndTablePfx? (pfx : List (BitVec 8)) : Option Reg64 :=
  let (p, c1) := X86.parsePrefixes (X86.Cursor.init pfx)
  if p.hasLock || p.has66 || p.has67 || p.seg != .none || p.ambiguousSeg || p.ambiguousRep ||
     p.repPrefix != .none || pfx.length + 4 > X86.maxInstrLen then
    none
  else
    match c1.rem with
    | [0xFF#8, 0x24#8, sib] =>
        let scale := sib.extractLsb' 6 2
        let idxBits := sib.extractLsb' 3 3
        let baseBits := sib.extractLsb' 0 3
        if scale == 3#2 && baseBits == 5#3 && !(idxBits == 4#3 && !p.rexX) then
          let idxReg := Reg64.ofRexBit p.rexX idxBits
          if idxReg.toNat == Reg64.rsp.toNat then none else some idxReg
        else none
    | _ => none

theorem decode_jmpInd_table_exact {pfx : List (BitVec 8)} {idxReg : Reg64}
    (hP : parseJmpIndTablePfx? pfx = some idxReg) (b0 b1 b2 b3 : BitVec 8) :
    X86.decode (pfx ++ [b0, b1, b2, b3]) =
      some (.jmpInd (.mem { seg := .none, base := none, index := some (idxReg, .s8),
                            disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64,
                            ripRel := false, addr32 := false }), pfx.length + 4) := by
  unfold parseJmpIndTablePfx? at hP
  generalize hPP : X86.parsePrefixes (X86.Cursor.init pfx) = pp at hP
  rcases pp with ⟨p, ⟨rem, pos⟩⟩
  dsimp only at hP
  split at hP; · contradiction
  rename_i hBad
  replace hBad := Bool.eq_false_iff.mpr hBad
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at hBad
  rcases hBad with ⟨⟨⟨⟨⟨⟨⟨hLock, h66⟩, h67⟩, hSegB⟩, hAmb⟩, hAmbRep⟩, hRep⟩, hLen⟩
  have hSeg : p.seg = .none := by
    cases hs : p.seg <;> first | rfl | (rw [hs] at hSegB; exact absurd hSegB (by decide))
  have hPosAdd : pos + rem.length = pfx.length := by
    simpa using parsePrefixesAux_pos_add X86.maxInstrLen {} p pfx rem 0 pos hPP
  cases rem with
  | nil => simp at hP
  | cons o1 r1 =>
      cases r1 with
      | nil => simp at hP
      | cons o2 r2 =>
          cases r2 with
          | nil => simp at hP
          | cons sib r3 =>
              cases r3 with
              | cons _ _ => simp at hP
              | nil =>
                  by_cases ho1 : o1 = 0xFF#8
                  · subst ho1
                    by_cases ho2 : o2 = 0x24#8
                    · subst ho2
                      simp only at hP
                      split at hP <;> try contradiction
                      rename_i hSib
                      split at hP; · contradiction
                      simp only [Option.some.injEq] at hP; subst hP
                      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hSib
                      rcases hSib with ⟨⟨hSc, hBase5⟩, hNotNone⟩
                      have hModOk : parseDisp32ModrmSibRel? p.rexX p.rexB false [0x24#8, sib] =
                          some (4#3, none, some (Reg64.ofRexBit p.rexX (sib.extractLsb' 3 3), .s8)) := by
                        simp [parseDisp32ModrmSibRel?, hSc, hBase5, hNotNone, X86.Scale.ofBits2]
                      have hPos1 : pos + 1 ≤ X86.maxInstrLen := by simp only [List.length_cons] at hPosAdd; omega
                      have hModLen : pos + 1 + 2 + 4 = pfx.length + 4 := by
                        simp only [List.length_cons, List.length_nil] at hPosAdd; omega
                      obtain ⟨modBits, rmBits, hDecMod⟩ :=
                        decodeModRM_disp32_suf_exact p (pos + 1) [0x24#8, sib] [] b0 b1 b2 b3 false
                          (by simp only [List.length_cons, List.length_nil]; omega) hSeg h67 hModOk
                      simp only [List.append_nil, List.length_cons, List.length_nil] at hDecMod
                      rw [hModLen] at hDecMod
                      have hPP' := parsePrefixes_append_eq (xs := [b0, b1, b2, b3]) hPP (by simp)
                      unfold X86.decode
                      rw [hPP']
                      simp only [List.cons_append, List.nil_append, X86.Cursor.readU8, hPos1, ↓reduceIte,
                        bind, Option.bind]
                      unfold X86.decode1Byte
                      simp only [hAmb, hAmbRep, hLock, h66, show (0xFF#8 : BitVec 8).toNat = 0xFF from rfl,
                        show (decide (0xFF < 0x40)) = false from rfl, Bool.false_and, Bool.or_self,
                        Bool.false_eq_true, ↓reduceIte]
                      change (do let (m, c1) ← X86.decodeModRM p ⟨[0x24#8, sib] ++ [b0, b1, b2, b3], pos + 1⟩; _) = _
                      rw [hDecMod]
                      simp [X86.DecodedModRM.rmOp]
                    · simp [ho2] at hP
                  · simp [ho1] at hP

/-- Execute a dense jump-table dispatch `jmp qword [idxReg*8 + tblBase]` using persistent table
    slot `ctx ⊢ ptsTo (tblBase + 8*idx) .discarded (leBytes64 armAddr)`. -/
theorem cert_jmp_ind_table {runCfg : X86.RunCfg} {pc tblBase armAddr : BitVec 64}
    {idxReg : Reg64} {bs : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {rb : X86Regs}
    (hext : runCfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jmpInd (.mem
      { seg := .none, base := none, index := some (idxReg, .s8),
        disp := tblBase, ripRel := false, addr32 := false }), bs.length))
    (hSlot : ctx ⊢ X86.ptsTo (tblBase + BitVec.ofNat 64 (8 * (rb.readReg64 idxReg).toNat))
      .discarded (AsmCore.leBytes64 armAddr)) :
    X86.Reaches runCfg pc (X86.codeAt pc bs ∗ ctx ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = armAddr⌝ ∗ ctx ∗ X86.regsOwn rb) := by
  let slotAddr := tblBase + BitVec.ofNat 64 (8 * (rb.readReg64 idxReg).toNat)
  have hAddrEq : (rb.readReg64 idxReg <<< (X86.Scale.s8).shift) + tblBase = slotAddr := by
    have hSh : rb.readReg64 idxReg <<< (X86.Scale.s8).shift =
        BitVec.ofNat 64 (8 * (rb.readReg64 idxReg).toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp [X86.Scale.shift, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      omega
    rw [hSh, BitVec.add_comm]
  have hDup : ctx ⊢ (ctx ∗ X86.ptsTo slotAddr .discarded (AsmCore.leBytes64 armAddr)) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_right _ hSlot)
  have hStep := X86.Reaches.step_mem_read (cfg := runCfg) (pc := pc) (nextPc := armAddr)
    (bs := bs) (addr := slotAddr) (q := .discarded) (memBs := AsmCore.leBytes64 armAddr)
    (rb := rb) (rb' := rb) (ug := 0#16) (uf := .none) hext hpos hle15 hdec fun s hRun hRip hRb hCan hRead => by
      have hRdLen : (AsmCore.leBytes64 armAddr).length = 8 := by simp [AsmCore.leBytes64]
      have hR64 : s.mem.read64 slotAddr = armAddr := read64_of_leBytes64 hRead
      have hIdxS : s.readReg64 idxReg = rb.readReg64 idxReg := by rw [← hRb]; rfl
      have hEff :
          X86.evalAddr s { seg := .none, base := none, index := some (idxReg, .s8),
                           disp := tblBase, ripRel := false, addr32 := false } bs.length = slotAddr := by
        simp [X86.evalAddr, X86.evalEffectiveOffset, hIdxS, hAddrEq]
      rw [hRdLen] at hCan
      subst hRb
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize,
        X86.EvalResult.pure, X86Regs.ofState, X86.CpuState.setRip, hEff, hCan, hR64, hRun])
  refine X86.Reaches.mono_post (fun pc' => ?_)
    (X86.Reaches.mono_pre
      (by
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hDup)) ?_
        sep_perm)
      (X86.Reaches.frame ctx hStep))
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 .none rb rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
           (⌜pc' = armAddr⌝ ∗ ctx ∗ X86.ptsTo slotAddr .discarded (AsmCore.leBytes64 armAddr)))) ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.sepExists_elim fun rbFinal => ?_
  refine X86.Entails.trans (by sep_perm) ?_
  refine X86.pure_sepConj_elim_left fun hAg => ?_
  rw [X86Regs.agreeExcept_zero_iff.mp hAg]
  refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo slotAddr .discarded (AsmCore.leBytes64 armAddr) ∗
    (⌜pc' = armAddr⌝ ∗ ctx ∗ X86.regsOwn rb))) (X86.sepConj_elim_right _ _)

/-- Execute a caller-saved scratch `pop r64` (`push rax; ...; pop rcx; ret` alignment idiom)
    from `ptsToUninit (rb.readReg64 .rsp) 8`, returning `∃ v, regsOwn ... ∗ ptsToUninit ...`. -/
theorem step_pop_scratch_reg64 {cfg : X86.RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.pop .Q64 (.reg dst), bs.length)) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit (rb.readReg64 .rsp) 8)
      (fun pc' =>
        ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        (∃ₛ v : BitVec 64,
          X86.regsOwn ((rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).writeReg64 dst v)) ∗
        X86.ptsToUninit (rb.readReg64 .rsp) 8) := by
  refine X86.Reaches.mono_pre
    (by sep_perm : _ ⊢ (X86.ptsToUninit (rb.readReg64 .rsp) 8 ∗ (X86.codeAt pc bs ∗ X86.regsOwn rb))) ?_
  refine X86.Reaches.ptsToUninit_to_ptsTo (rb.readReg64 .rsp) 8 fun memBs hLen => ?_
  let v := AsmCore.word64OfBytesLE memBs 0
  have hPop := X86.step_pop_reg64 (cfg := cfg) (pc := pc) (bs := bs) (dst := dst) (rb := rb)
    (q := .full) (v := v) hext hpos hle15 hdec
  have hBytesEq : memBs = AsmCore.leBytes64 v := by
    rcases memBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hLen)
    cases rest with
    | cons _ _ => simp at hLen
    | nil =>
        simp only [v, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE, AsmCore.leBytes64, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.cons.injEq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
          (apply BitVec.eq_of_getLsbD_eq; intro i hi;
           simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, 
             hi,
             decide_true, Bool.true_and];
           grind)
  refine X86.Reaches.bupd_post (X86.Reaches.mono_post (fun pc' => ?_)
    (X86.Reaches.mono_pre (by rw [X86.ptsToU64, ← hBytesEq]; sep_perm) hPop))
  have hToU : X86.ptsToU64 (rb.readReg64 .rsp) .full v ⊢ |==> X86.ptsToUninit (rb.readReg64 .rsp) 8 :=
    X86.retSlot_to_uninit (rb.readReg64 .rsp) v
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToU64 (rb.readReg64 .rsp) .full v ∗
        (⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
          X86.regsOwn ((rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).writeReg64 dst v)))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hToU) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).writeReg64 dst v) ∗
        X86.ptsToUninit (rb.readReg64 .rsp) 8)) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_)
  exact X86.sepExists_intro (fun v => X86.regsOwn ((rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).writeReg64 dst v)) v

/-- Parse `[REX?] FF <modrm> [sib]` for a relocated indirect memory call (`call qword [base + idx*s + disp32]`
    or `call qword [rip + disp32]`). -/
@[expose] def parseCallIndDisp32? (pfx : List (BitVec 8)) (isRipRel : Bool) :
    Option (Option Reg64 × Option (Reg64 × X86.Scale)) :=
  let (p, c1) := X86.parsePrefixes (X86.Cursor.init pfx)
  if p.hasLock || p.has66 || p.has67 || p.seg != .none || p.ambiguousSeg || p.ambiguousRep ||
     p.repPrefix != .none || pfx.length + 4 > X86.maxInstrLen then
    none
  else
    match c1.rem with
    | 0xFF#8 :: tail =>
        match parseDisp32ModrmSibRel? p.rexX p.rexB isRipRel tail with
        | some (2#3, base?, index?) => some (base?, index?)
        | _ => none
    | _ => none

theorem decode_callInd_disp32_exact {pfx : List (BitVec 8)} {isRipRel : Bool}
    {base? : Option Reg64} {index? : Option (Reg64 × X86.Scale)}
    (hP : parseCallIndDisp32? pfx isRipRel = some (base?, index?))
    (b0 b1 b2 b3 : BitVec 8) :
    X86.decode (pfx ++ [b0, b1, b2, b3]) =
      some (.callInd (.mem { seg := .none, base := base?, index := index?,
                             disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64,
                             ripRel := isRipRel, addr32 := false }), pfx.length + 4) := by
  unfold parseCallIndDisp32? at hP
  generalize hPP : X86.parsePrefixes (X86.Cursor.init pfx) = pp at hP
  rcases pp with ⟨p, ⟨rem, pos⟩⟩
  dsimp only at hP
  split at hP; · contradiction
  rename_i hBad
  replace hBad := Bool.eq_false_iff.mpr hBad
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at hBad
  rcases hBad with ⟨⟨⟨⟨⟨⟨⟨hLock, h66⟩, h67⟩, hSegB⟩, hAmb⟩, hAmbRep⟩, hRep⟩, hLen⟩
  have hSeg : p.seg = .none := by
    cases hs : p.seg <;> first | rfl | (rw [hs] at hSegB; exact absurd hSegB (by decide))
  have hPosAdd : pos + rem.length = pfx.length := by
    simpa using parsePrefixesAux_pos_add X86.maxInstrLen {} p pfx rem 0 pos hPP
  cases rem with
  | nil => simp at hP
  | cons op tail =>
      by_cases hop : op = 0xFF#8
      · subst hop
        cases hMod : parseDisp32ModrmSibRel? p.rexX p.rexB isRipRel tail with
        | none => simp [hMod] at hP
        | some tr =>
            rcases tr with ⟨regBits, b?, idx?⟩
            simp only [hMod] at hP
            by_cases hr2 : regBits = 2#3
            · subst hr2
              simp only [Option.some.injEq, Prod.mk.injEq] at hP
              rcases hP with ⟨rfl, rfl⟩
              have hPos1 : pos + 1 ≤ X86.maxInstrLen := by simp only [List.length_cons] at hPosAdd; omega
              have hModLen : pos + 1 + tail.length + 4 = pfx.length + 4 := by
                simp only [List.length_cons] at hPosAdd; omega
              obtain ⟨modBits, rmBits, hDecMod⟩ :=
                decodeModRM_disp32_suf_exact p (pos + 1) tail [] b0 b1 b2 b3 isRipRel
                  (by omega) hSeg h67 hMod
              simp only [List.append_nil] at hDecMod
              rw [hModLen] at hDecMod
              have hPP' := parsePrefixes_append_eq (xs := [b0, b1, b2, b3]) hPP (by simp)
              unfold X86.decode
              rw [hPP']
              simp only [List.cons_append, X86.Cursor.readU8, hPos1, ↓reduceIte, bind, Option.bind]
              unfold X86.decode1Byte
              simp only [hAmb, hAmbRep, hLock, h66, show (0xFF#8 : BitVec 8).toNat = 0xFF from rfl,
                show (decide (0xFF < 0x40)) = false from rfl, Bool.false_and, Bool.or_self,
                Bool.false_eq_true, ↓reduceIte]
              change (do let (m, c1) ← X86.decodeModRM p ⟨tail ++ [b0, b1, b2, b3], pos + 1⟩; _) = _
              rw [hDecMod]
              simp [X86.DecodedModRM.rmOp]
            · simp [hr2] at hP
      · simp [hop] at hP

end

end ProofLib.X86.Lowering

