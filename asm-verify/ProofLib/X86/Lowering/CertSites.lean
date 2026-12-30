/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Lowering.CertDefs

import ProofLib.X86.Lowering.CertLemmas
import ProofLib.X86.Lowering.CertAluMem
import ProofLib.X86.Lowering.CertShiftMisc
import ProofLib.X86.Lowering.CertAvxBase
import ProofLib.X86.Lowering.CertAvxMem
import ProofLib.X86.Lowering.CertAvx
import ProofLib.X86.V4.L0Machine
import ProofLib.X86.Lowering.RulesSimd
import ProofLib.X86.Logic.Hoare
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Core.V4.Core.Eval

/-!
# Relocated Sites & Single-Instruction Dispatch Soundness (`ProofLib.X86.Lowering.CertSites`)

Linked-byte extraction (`codeAt_of_*`), relocated instruction steppers (`stepRelocDisp32Insn?_sound`,
`stepRelocDisp32ExtInsn?_sound`, `stepAbs32sMovMemImm?_sound`), and `stepNormalInsn?_sound`.
-/

set_option autoImplicit false

namespace ProofLib.X86.Lowering

open _root_.X86 (Reg64 Reg8 XmmReg CondCode X86Regs OpSize baseDispAddr)
open _root_.X86.ObjLink (CodeAtom RelocSite TargetRef LinkPlacement CodeAtomLoaded
  codeAtomRealizesSlice codeAtomRealizesSlice_bounds)
open AtomSep AtomSep.IPM
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Core.V5
open ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open scoped X86.SepNotation

set_option hygiene false in
local macro "split_step" : tactic => `(tactic| (split at hStep <;> try contradiction))
set_option hygiene false in
local macro "unpack_step" : tactic =>
  `(tactic| (simp only [Option.some.injEq, Prod.mk.injEq] at hStep; rcases hStep with ⟨rfl, _, rfl⟩))

private theorem decode_callRel_bytes (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xE8#8, b0, b1, b2, b3] =
      some (.callRel ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64), 5) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl
private theorem decode_jmpRel_bytes (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xE9#8, b0, b1, b2, b3] =
      some (.jmpRel ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64), 5) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl
private theorem ripRelDst?_cases {rex modrm : BitVec 8} {dst : Reg64}
    (h : ripRelDst? rex modrm = some dst) :
    (rex = 0x48#8 ∨ rex = 0x4C#8) ∧
    (modrm = 0x05#8 ∨ modrm = 0x0D#8 ∨ modrm = 0x15#8 ∨ modrm = 0x1D#8 ∨
     modrm = 0x25#8 ∨ modrm = 0x2D#8 ∨ modrm = 0x35#8 ∨ modrm = 0x3D#8) ∧
    dst ≠ .rsp := by
  have hMod : ∀ m : BitVec 8, (m &&& 0xC7#8) == 0x05#8 →
      m = 0x05#8 ∨ m = 0x0D#8 ∨ m = 0x15#8 ∨ m = 0x1D#8 ∨
      m = 0x25#8 ∨ m = 0x2D#8 ∨ m = 0x35#8 ∨ m = 0x3D#8 := by
    decide
  unfold ripRelDst? at h
  split at h
  · rename_i hCond
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hCond
    refine ⟨hCond.1, hMod modrm (beq_iff_eq.mpr hCond.2), ?_⟩
    dsimp only at h
    split at h
    · cases h
    · rename_i hne
      injection h with heq
      intro hrsp; subst hrsp; exact hne (by simp [heq])
  · cases h
private theorem decode_lea_ripRel_bytes (rex modrm b0 b1 b2 b3 : BitVec 8) {dst : Reg64}
    (hdst : ripRelDst? rex modrm = some dst) :
    X86.decode [rex, 0x8D#8, modrm, b0, b1, b2, b3] =
      some (.lea .Q64 dst
        { seg := X86.SegReg.none, base := none, index := none,
          disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64,
          ripRel := true, addr32 := false }, 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]
  rcases ripRelDst?_cases hdst with ⟨hr, hm, _⟩
  rcases hr with rfl | rfl <;>
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (exfalso; cases (by exact hdst : none = some dst))
    | (have hEq : dst = _ := Option.some.inj (Eq.symm (by exact hdst : some _ = some dst))
       subst hEq; rfl)
private theorem decode_callAddr32_bytes (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x67#8, 0xE8#8, b0, b1, b2, b3] =
      some (.callRel ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64), 6) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl
private theorem decode_callGotInd_bytes (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xFF#8, 0x15#8, b0, b1, b2, b3] =
      some (.callInd (.mem
        { seg := X86.SegReg.none, base := none, index := none,
          disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64,
          ripRel := true, addr32 := false }), 6) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl
private theorem decode_nop1_byte : X86.decode [0x90#8] = some (.nop, 1) := rfl
private theorem zeroExtend64_relocWord32_abs32 {pc target : BitVec 64} {addend : Int}
    (hrange : X86.Obj.relocInRange .abs32 pc target addend = true) :
    (X86.Obj.relocWord32 .abs32 pc target addend).zeroExtend 64 =
      target + BitVec.ofInt 64 addend := by
  simp only [X86.Obj.relocInRange, X86.Obj.inUnsigned32Range, Bool.and_eq_true,
    decide_eq_true_eq] at hrange
  rcases hrange with ⟨hlo, hhi⟩
  unfold X86.Obj.relocWord32
  apply BitVec.eq_of_toNat_eq
  have hsum : (target + BitVec.ofInt 64 addend).toNat = (target.toNat + addend).toNat := by
    have hlt64 : (target.toNat : Int) + addend < (2 ^ 64 : Int) := by omega
    have hTgtLt := target.isLt
    have hAddMod : (BitVec.ofInt 64 addend).toNat = (addend % (2 ^ 64 : Int)).toNat := by
      simp [BitVec.toNat_ofInt]
    rw [BitVec.toNat_add, hAddMod]
    omega
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, hsum]
  have hlt32 : ((target.toNat : Int) + addend).toNat < 2 ^ 32 := by omega
  have hlt64 : ((target.toNat : Int) + addend).toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt hlt64]
private theorem cert_matchVerbatimGap_spec {n : Nat} {a s a' s' : List (BitVec 8)}
    (h : X86.ObjLink.matchVerbatimGap n a s = some (a', s')) :
    n ≤ a.length ∧ n ≤ s.length ∧ a.take n = s.take n ∧ a' = a.drop n ∧ s' = s.drop n := by
  induction n generalizing a s with
  | zero =>
      simp only [X86.ObjLink.matchVerbatimGap, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨Nat.zero_le _, Nat.zero_le _, rfl, h.1.symm, h.2.symm⟩
  | succ k ih =>
      cases a with
      | nil => simp [X86.ObjLink.matchVerbatimGap] at h
      | cons a0 as =>
          cases s with
          | nil => simp [X86.ObjLink.matchVerbatimGap] at h
          | cons s0 ss =>
              simp only [X86.ObjLink.matchVerbatimGap] at h
              by_cases h0 : (a0 == s0) = true
              · simp only [h0, ↓reduceIte] at h
                rcases ih h with ⟨ha, hs, htake, ha', hs'⟩
                exact ⟨by simp; omega, by simp; omega, by simp [beq_iff_eq.mp h0, htake], ha', hs'⟩
              · simp [h0] at h
private inductive CertRealizesStep (pl : LinkPlacement) (base : BitVec 64)
    (pos : Nat) (a s : List (BitVec 8)) (r : RelocSite) (rest : List RelocSite) : Prop where
  | got7 (hGot : r.kind.isGotPcRel = true) (hge3 : r.offset ≥ 3 ∧ pos ≤ r.offset - 3)
      (a0 a1 a2 a3 a4 a5 a6 : BitVec 8) (aNext : List (BitVec 8))
      (s0 s1 s2 s3 s4 s5 s6 : BitVec 8) (sNext : List (BitVec 8))
      (ha : a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: aNext = a.drop ((r.offset - 3) - pos))
      (hs : s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: sNext = s.drop ((r.offset - 3) - pos))
      (hchk : X86.ObjLink.checkGotWindow7 r.kind (base + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) (pl.gotSlot r.target) r.addend
        a0 a1 a2 s0 s1 s2 s3 s4 s5 s6 = true)
      (htail : X86.ObjLink.codeAtomRealizesBytes pl base (r.offset + 4) aNext sNext rest = true)
  | got6 (hGot : r.kind.isGotPcRel = true) (hge2 : r.offset ≥ 2 ∧ pos = r.offset - 2)
      (a1 a2 a3 a4 a5 a6 : BitVec 8) (aNext : List (BitVec 8))
      (s1 s2 s3 s4 s5 s6 : BitVec 8) (sNext : List (BitVec 8))
      (ha : a = a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: aNext)
      (hs : s = s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: sNext)
      (hchk : X86.ObjLink.checkGotWindow6 r.kind (base + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) (pl.gotSlot r.target) r.addend
        a1 a2 s1 s2 s3 s4 s5 s6 = true)
      (htail : X86.ObjLink.codeAtomRealizesBytes pl base (r.offset + 4) aNext sNext rest = true)
  | got4 (hGot : r.kind.isGotPcRel = true) (hle : pos ≤ r.offset) (hgt : r.offset - 2 < pos ∨ r.offset < 2)
      (a3 a4 a5 a6 : BitVec 8) (aNext : List (BitVec 8))
      (s3 s4 s5 s6 : BitVec 8) (sNext : List (BitVec 8))
      (ha : a3 :: a4 :: a5 :: a6 :: aNext = a.drop (r.offset - pos))
      (hs : s3 :: s4 :: s5 :: s6 :: sNext = s.drop (r.offset - pos))
      (htail : X86.ObjLink.codeAtomRealizesBytes pl base (r.offset + 4) aNext sNext rest = true)
  | tlsgd (hGd : r.kind = .tlsgd) (r2 : RelocSite) (rs' : List RelocSite)
      (hrest : rest = r2 :: rs') (hr2Off : r2.offset = r.offset + 8)
      (hge4 : r.offset ≥ 4 ∧ pos ≤ r.offset - 4)
      (htail : X86.ObjLink.codeAtomRealizesBytes pl base (r.offset + 12)
        ((a.drop ((r.offset - 4) - pos)).drop 16) ((s.drop ((r.offset - 4) - pos)).drop 16) rs' = true)
  | tlsld12 (hLd : r.kind = .tlsld) (r2 : RelocSite) (rs' : List RelocSite)
      (hrest : rest = r2 :: rs') (hr2Off : r2.offset = r.offset + 5)
      (hge3 : r.offset ≥ 3 ∧ pos ≤ r.offset - 3)
      (htail : X86.ObjLink.codeAtomRealizesBytes pl base (r.offset + 9)
        ((a.drop ((r.offset - 3) - pos)).drop 12) ((s.drop ((r.offset - 3) - pos)).drop 12) rs' = true)
  | tlsld13 (hLd : r.kind = .tlsld) (r2 : RelocSite) (rs' : List RelocSite)
      (hrest : rest = r2 :: rs') (hr2Off : r2.offset = r.offset + 6)
      (hge3 : r.offset ≥ 3 ∧ pos ≤ r.offset - 3)
      (htail : X86.ObjLink.codeAtomRealizesBytes pl base (r.offset + 10)
        ((a.drop ((r.offset - 3) - pos)).drop 13) ((s.drop ((r.offset - 3) - pos)).drop 13) rs' = true)
  | direct (hNotGot : r.kind.isGotPcRel = false) (hNotGd : r.kind ≠ .tlsgd) (hNotLd : r.kind ≠ .tlsld)
      (hle : pos ≤ r.offset)
      (hw : X86.ObjLink.relocWidth r.kind ≤ (a.drop (r.offset - pos)).length ∧
            X86.ObjLink.relocWidth r.kind ≤ (s.drop (r.offset - pos)).length)
      (hrng : X86.Obj.relocInRange r.kind (base + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) r.addend = true)
      (hbytes : (s.drop (r.offset - pos)).take (X86.ObjLink.relocWidth r.kind) =
        X86.ObjLink.patchCodeRelocBytes r.kind (base + BitVec.ofNat 64 r.offset)
          (pl.codeTargetBase r.target) r.addend)
      (htail : X86.ObjLink.codeAtomRealizesBytes pl base (r.offset + X86.ObjLink.relocWidth r.kind)
        ((a.drop (r.offset - pos)).drop (X86.ObjLink.relocWidth r.kind))
        ((s.drop (r.offset - pos)).drop (X86.ObjLink.relocWidth r.kind)) rest = true)
private theorem certRealizesStep_of_cons {pl : LinkPlacement} {base : BitVec 64}
    {pos : Nat} {a s : List (BitVec 8)} {r : RelocSite} {rest : List RelocSite}
    (h : X86.ObjLink.codeAtomRealizesBytes pl base pos a s (r :: rest) = true) :
    CertRealizesStep pl base pos a s r rest := by
  unfold X86.ObjLink.codeAtomRealizesBytes at h
  dsimp only at h
  by_cases hGot : r.kind.isGotPcRel = true
  · simp only [hGot, ↓reduceIte] at h
    by_cases hge3 : r.offset ≥ 3 ∧ pos ≤ r.offset - 3
    · simp only [decide_eq_true hge3, ↓reduceIte] at h
      cases hgap : X86.ObjLink.matchVerbatimGap ((r.offset - 3) - pos) a s with
      | none => simp [hgap] at h
      | some p =>
          rcases p with ⟨aG, sG⟩; rw [hgap] at h
          rcases aG with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, aNext⟩⟩⟩⟩⟩⟩⟩ <;> try cases h
          rcases sG with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩⟩⟩⟩ <;> try cases h
          simp only [Bool.and_eq_true] at h
          rcases cert_matchVerbatimGap_spec hgap with ⟨_, _, _, ha', hs'⟩
          exact .got7 hGot hge3 a0 a1 a2 a3 a4 a5 a6 aNext s0 s1 s2 s3 s4 s5 s6 sNext ha' hs' h.1 h.2
    · simp only [decide_eq_false hge3, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hge2 : r.offset ≥ 2 ∧ pos = r.offset - 2
      · simp only [decide_eq_true hge2, ↓reduceIte] at h
        rcases a with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, aNext⟩⟩⟩⟩⟩⟩ <;> try cases h
        rcases s with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩⟩⟩ <;> try cases h
        simp only [Bool.and_eq_true] at h
        exact .got6 hGot hge2 a1 a2 a3 a4 a5 a6 aNext s1 s2 s3 s4 s5 s6 sNext rfl rfl h.1 h.2
      · simp only [decide_eq_false hge2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hle : pos ≤ r.offset
        · simp only [decide_eq_true hle, ↓reduceIte] at h
          cases hgap : X86.ObjLink.matchVerbatimGap (r.offset - pos) a s with
          | none => simp [hgap] at h
          | some p =>
              rcases p with ⟨aG, sG⟩; rw [hgap] at h
              rcases aG with _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, aNext⟩⟩⟩⟩ <;> try cases h
              rcases sG with _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩ <;> try cases h
              simp only [Bool.and_eq_true] at h
              rcases cert_matchVerbatimGap_spec hgap with ⟨_, _, _, ha', hs'⟩
              have hgt : r.offset - 2 < pos ∨ r.offset < 2 := by omega
              exact .got4 hGot hle hgt a3 a4 a5 a6 aNext s3 s4 s5 s6 sNext ha' hs' h.2
        · simp [hle] at h
  · have hNotGot : r.kind.isGotPcRel = false := Bool.eq_false_iff.mpr hGot
    simp only [hNotGot, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hGd : r.kind = .tlsgd
    · simp only [beq_iff_eq.mpr hGd, ↓reduceIte] at h
      cases rest with
      | nil => cases h
      | cons r2 rs' =>
          dsimp only at h
          by_cases hpair : (X86.ObjLink.isTlsGetAddrCallReloc r2 && (r2.offset == r.offset + 8) &&
              decide (r.offset ≥ 4 ∧ pos ≤ r.offset - 4)) = true
          · simp only [hpair, ↓reduceIte] at h
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpair
            cases hgap : X86.ObjLink.matchVerbatimGap ((r.offset - 4) - pos) a s with
            | none => simp [hgap] at h
            | some p =>
                rcases p with ⟨aWin, sWin⟩; rw [hgap] at h; dsimp only at h
                by_cases h16 : 16 ≤ aWin.length ∧ 16 ≤ sWin.length
                · simp only [decide_eq_true h16, ↓reduceIte, Bool.and_eq_true] at h
                  rcases cert_matchVerbatimGap_spec hgap with ⟨_, _, _, ha', hs'⟩
                  rw [ha', hs'] at h
                  exact .tlsgd hGd r2 rs' rfl hpair.1.2 hpair.2 h.2
                · simp [h16] at h
          · simp only [Bool.eq_false_iff.mpr hpair, Bool.false_eq_true, ↓reduceIte] at h
    · simp only [beq_eq_false_iff_ne.mpr hGd, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hLd : r.kind = .tlsld
      · simp only [beq_iff_eq.mpr hLd, ↓reduceIte] at h
        cases rest with
        | nil => cases h
        | cons r2 rs' =>
            dsimp only at h
            by_cases hpair : (X86.ObjLink.isTlsGetAddrCallReloc r2 &&
                decide (r.offset ≥ 3 ∧ pos ≤ r.offset - 3)) = true
            · simp only [hpair, ↓reduceIte] at h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hpair
              cases hgap : X86.ObjLink.matchVerbatimGap ((r.offset - 3) - pos) a s with
              | none => simp [hgap] at h
              | some p =>
                  rcases p with ⟨aWin, sWin⟩; rw [hgap] at h; dsimp only at h
                  by_cases h12 : ((r2.offset == r.offset + 5) && (r2.kind == .plt32) &&
                      decide (12 ≤ aWin.length ∧ 12 ≤ sWin.length)) = true
                  · simp only [h12, ↓reduceIte, Bool.and_eq_true] at h
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h12
                    rcases cert_matchVerbatimGap_spec hgap with ⟨_, _, _, ha', hs'⟩
                    rw [ha', hs'] at h
                    exact .tlsld12 hLd r2 rs' rfl h12.1.1 hpair.2 h.2
                  · simp only [Bool.eq_false_iff.mpr h12, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases h13 : ((r2.offset == r.offset + 6) &&
                        decide (13 ≤ aWin.length ∧ 13 ≤ sWin.length)) = true
                    · simp only [h13, ↓reduceIte, Bool.and_eq_true] at h
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h13
                      rcases cert_matchVerbatimGap_spec hgap with ⟨_, _, _, ha', hs'⟩
                      rw [ha', hs'] at h
                      exact .tlsld13 hLd r2 rs' rfl h13.1 hpair.2 h.2
                    · simp only [Bool.eq_false_iff.mpr h13, Bool.false_eq_true, ↓reduceIte] at h
            · simp only [Bool.eq_false_iff.mpr hpair, Bool.false_eq_true, ↓reduceIte] at h
      · simp only [beq_eq_false_iff_ne.mpr hLd, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hle : pos ≤ r.offset
        · simp only [decide_eq_true hle, ↓reduceIte] at h
          cases hgap : X86.ObjLink.matchVerbatimGap (r.offset - pos) a s with
          | none => simp [hgap] at h
          | some p =>
              rcases p with ⟨aR, sR⟩; rw [hgap] at h; dsimp only at h
              by_cases hw : X86.ObjLink.relocWidth r.kind ≤ aR.length ∧
                  X86.ObjLink.relocWidth r.kind ≤ sR.length
              · simp only [decide_eq_true hw, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
                rcases cert_matchVerbatimGap_spec hgap with ⟨_, _, _, ha', hs'⟩
                rw [ha', hs'] at hw h
                exact .direct hNotGot hGd hLd hle hw h.1.1 h.1.2 h.2
              · simp [hw] at h
        · simp [hle] at h
private theorem codeAtomRealizesBytes_mem_pos_le {pl : LinkPlacement} {base : BitVec 64}
    {pos : Nat} {a s : List (BitVec 8)} {rs : List RelocSite}
    (h : X86.ObjLink.codeAtomRealizesBytes pl base pos a s rs = true)
    {r : RelocSite} (hr : r ∈ rs) : pos ≤ r.offset := by
  cases rs with
  | nil => cases hr
  | cons r0 rest =>
      match certRealizesStep_of_cons h with
      | .got7 _ hge3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ htail =>
          rcases List.mem_cons.mp hr with rfl | hrRest
          · omega
          · have := codeAtomRealizesBytes_mem_pos_le htail hrRest; omega
      | .got6 _ hge2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ htail =>
          rcases List.mem_cons.mp hr with rfl | hrRest
          · omega
          · have := codeAtomRealizesBytes_mem_pos_le htail hrRest; omega
      | .got4 _ hle0 _ _ _ _ _ _ _ _ _ _ _ _ _ htail =>
          rcases List.mem_cons.mp hr with rfl | hrRest
          · exact hle0
          · have := codeAtomRealizesBytes_mem_pos_le htail hrRest; omega
      | .tlsgd _ r2 rs' hrest hr2Off hge4 htail =>
          subst hrest
          rcases List.mem_cons.mp hr with rfl | hrRest
          · omega
          · rcases List.mem_cons.mp hrRest with rfl | hr'
            · omega
            · have := codeAtomRealizesBytes_mem_pos_le htail hr'; omega
      | .tlsld12 _ r2 rs' hrest hr2Off hge3 htail =>
          subst hrest
          rcases List.mem_cons.mp hr with rfl | hrRest
          · omega
          · rcases List.mem_cons.mp hrRest with rfl | hr'
            · omega
            · have := codeAtomRealizesBytes_mem_pos_le htail hr'; omega
      | .tlsld13 _ r2 rs' hrest hr2Off hge3 htail =>
          subst hrest
          rcases List.mem_cons.mp hr with rfl | hrRest
          · omega
          · rcases List.mem_cons.mp hrRest with rfl | hr'
            · omega
            · have := codeAtomRealizesBytes_mem_pos_le htail hr'; omega
      | .direct _ _ _ hle0 _ _ _ htail =>
          rcases List.mem_cons.mp hr with rfl | hrRest
          · exact hle0
          · have := codeAtomRealizesBytes_mem_pos_le htail hrRest; omega
termination_by rs.length
private theorem codeAtomRealizesBytes_at_reloc {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} {pos : Nat} {a s : List (BitVec 8)} {rs : List RelocSite}
    {r : RelocSite} {margin : Nat}
    (haEq : a = atom.bytes.drop pos) (hsEq : s = linkedBytes.drop pos)
    (h : X86.ObjLink.codeAtomRealizesBytes pl (pl.atomAddr atom.id) pos a s rs = true)
    (hr : r ∈ rs) (hNotTls : notTlsPaired rs r) (hPos : pos ≤ r.offset - margin)
    (hStepPos : ∀ r0 ∈ rs, ∀ posNext, r0 ≠ r → posNext ≤ r.offset →
      posNext ≤ relocSpanEnd r0 → r0.offset + 4 ≤ posNext → posNext ≤ r.offset - margin) :
    ∃ pos' rest', pos' ≤ r.offset - margin ∧
      CertRealizesStep pl (pl.atomAddr atom.id) pos'
        (atom.bytes.drop pos') (linkedBytes.drop pos') r rest' := by
  cases rs with
  | nil => cases hr
  | cons r0 rest =>
      have hNotTlsRest : notTlsPaired rest r := fun r1 hr1 => hNotTls r1 (List.mem_cons_of_mem _ hr1)
      have hStepRest : ∀ r1 ∈ rest, ∀ posNext, r1 ≠ r → posNext ≤ r.offset →
          posNext ≤ relocSpanEnd r1 → r1.offset + 4 ≤ posNext → posNext ≤ r.offset - margin :=
        fun r1 hr1 => hStepPos r1 (List.mem_cons_of_mem _ hr1)
      have hSt := certRealizesStep_of_cons h
      by_cases heq : r = r0
      · subst heq; exact ⟨pos, rest, hPos, haEq ▸ hsEq ▸ hSt⟩
      · have hne0 : r0 ≠ r := Ne.symm heq
        have hrRest : r ∈ rest := (List.mem_cons.mp hr).resolve_left heq
        match hSt with
        | .got7 hGot0 hge3 _ _ _ _ _ _ _ aNext _ _ _ _ _ _ _ sNext ha hs _ htail =>
            have hGt := codeAtomRealizesBytes_mem_pos_le htail hrRest
            have hPN := hStepPos r0 List.mem_cons_self (r0.offset + 4) hne0 hGt
              (by simp [relocSpanEnd, hGot0]) (by omega)
            have hA : aNext = atom.bytes.drop (r0.offset + 4) := by
              have := congrArg (List.drop 7) ha; simp only [List.drop_succ_cons, List.drop_zero, haEq, List.drop_drop] at this; rw [this]; congr 1; omega
            have hS : sNext = linkedBytes.drop (r0.offset + 4) := by
              have := congrArg (List.drop 7) hs; simp only [List.drop_succ_cons, List.drop_zero, hsEq, List.drop_drop] at this; rw [this]; congr 1; omega
            exact codeAtomRealizesBytes_at_reloc hA hS htail hrRest hNotTlsRest hPN hStepRest
        | .got6 hGot0 hge2 _ _ _ _ _ _ aNext _ _ _ _ _ _ sNext ha hs _ htail =>
            have hGt := codeAtomRealizesBytes_mem_pos_le htail hrRest
            have hPN := hStepPos r0 List.mem_cons_self (r0.offset + 4) hne0 hGt
              (by simp [relocSpanEnd, hGot0]) (by omega)
            have hA : aNext = atom.bytes.drop (r0.offset + 4) := by
              have := congrArg (List.drop 6) ha; simp only [List.drop_succ_cons, List.drop_zero, haEq, List.drop_drop] at this; rw [← this]; congr 1; omega
            have hS : sNext = linkedBytes.drop (r0.offset + 4) := by
              have := congrArg (List.drop 6) hs; simp only [List.drop_succ_cons, List.drop_zero, hsEq, List.drop_drop] at this; rw [← this]; congr 1; omega
            exact codeAtomRealizesBytes_at_reloc hA hS htail hrRest hNotTlsRest hPN hStepRest
        | .got4 hGot0 hle0 _ _ _ _ _ aNext _ _ _ _ sNext ha hs htail =>
            have hGt := codeAtomRealizesBytes_mem_pos_le htail hrRest
            have hPN := hStepPos r0 List.mem_cons_self (r0.offset + 4) hne0 hGt
              (by simp [relocSpanEnd, hGot0]) (by omega)
            have hA : aNext = atom.bytes.drop (r0.offset + 4) := by
              have := congrArg (List.drop 4) ha; simp only [List.drop_succ_cons, List.drop_zero, haEq, List.drop_drop] at this; rw [this]; congr 1; omega
            have hS : sNext = linkedBytes.drop (r0.offset + 4) := by
              have := congrArg (List.drop 4) hs; simp only [List.drop_succ_cons, List.drop_zero, hsEq, List.drop_drop] at this; rw [this]; congr 1; omega
            exact codeAtomRealizesBytes_at_reloc hA hS htail hrRest hNotTlsRest hPN hStepRest
        | .tlsgd hGd0 r2 rs' hrest hr2Off hge4 htail =>
            subst hrest
            have hne2 : r ≠ r2 := fun h => (hNotTls r0 List.mem_cons_self).1 hGd0 (h ▸ hr2Off)
            have hr' : r ∈ rs' := (List.mem_cons.mp hrRest).resolve_left hne2
            have hGt := codeAtomRealizesBytes_mem_pos_le htail hr'
            have hPN := hStepPos r0 List.mem_cons_self (r0.offset + 12) hne0 hGt
              (by simp [relocSpanEnd, hGd0, X86.Obj.RelocKind.isGotPcRel]) (by omega)
            exact codeAtomRealizesBytes_at_reloc
              (by rw [haEq, List.drop_drop, List.drop_drop]; congr 1; omega)
              (by rw [hsEq, List.drop_drop, List.drop_drop]; congr 1; omega)
              htail hr' (fun r1 hr1 => hNotTlsRest r1 (List.mem_cons_of_mem _ hr1)) hPN
              (fun r1 hr1 => hStepRest r1 (List.mem_cons_of_mem _ hr1))
        | .tlsld12 hLd0 r2 rs' hrest hr2Off hge3 htail =>
            subst hrest
            have hne2 : r ≠ r2 := fun h => ((hNotTls r0 List.mem_cons_self).2 hLd0).1 (h ▸ hr2Off)
            have hr' : r ∈ rs' := (List.mem_cons.mp hrRest).resolve_left hne2
            have hGt := codeAtomRealizesBytes_mem_pos_le htail hr'
            have hPN := hStepPos r0 List.mem_cons_self (r0.offset + 9) hne0 hGt
              (by simp [relocSpanEnd, hLd0, X86.Obj.RelocKind.isGotPcRel]) (by omega)
            exact codeAtomRealizesBytes_at_reloc
              (by rw [haEq, List.drop_drop, List.drop_drop]; congr 1; omega)
              (by rw [hsEq, List.drop_drop, List.drop_drop]; congr 1; omega)
              htail hr' (fun r1 hr1 => hNotTlsRest r1 (List.mem_cons_of_mem _ hr1)) hPN
              (fun r1 hr1 => hStepRest r1 (List.mem_cons_of_mem _ hr1))
        | .tlsld13 hLd0 r2 rs' hrest hr2Off hge3 htail =>
            subst hrest
            have hne2 : r ≠ r2 := fun h => ((hNotTls r0 List.mem_cons_self).2 hLd0).2 (h ▸ hr2Off)
            have hr' : r ∈ rs' := (List.mem_cons.mp hrRest).resolve_left hne2
            have hGt := codeAtomRealizesBytes_mem_pos_le htail hr'
            have hPN := hStepPos r0 List.mem_cons_self (r0.offset + 10) hne0 hGt
              (by simp [relocSpanEnd, hLd0, X86.Obj.RelocKind.isGotPcRel]) (by omega)
            exact codeAtomRealizesBytes_at_reloc
              (by rw [haEq, List.drop_drop, List.drop_drop]; congr 1; omega)
              (by rw [hsEq, List.drop_drop, List.drop_drop]; congr 1; omega)
              htail hr' (fun r1 hr1 => hNotTlsRest r1 (List.mem_cons_of_mem _ hr1)) hPN
              (fun r1 hr1 => hStepRest r1 (List.mem_cons_of_mem _ hr1))
        | .direct hNotGot0 hNotGd0 hNotLd0 hle0 _ _ _ htail =>
            have hGt := codeAtomRealizesBytes_mem_pos_le htail hrRest
            have hW4 : 4 ≤ X86.ObjLink.relocWidth r0.kind := by cases r0.kind <;> decide
            have hPN := hStepPos r0 List.mem_cons_self (r0.offset + X86.ObjLink.relocWidth r0.kind) hne0 hGt
              (by simp [relocSpanEnd, hNotGot0, beq_eq_false_iff_ne.mpr hNotGd0, beq_eq_false_iff_ne.mpr hNotLd0]) (by omega)
            exact codeAtomRealizesBytes_at_reloc
              (by rw [haEq, List.drop_drop, List.drop_drop]; congr 1; omega)
              (by rw [hsEq, List.drop_drop, List.drop_drop]; congr 1; omega)
              htail hrRest hNotTlsRest hPN hStepRest
termination_by rs.length
private theorem codeAtomRealizesSlice_at_reloc {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl linkedBytes = true)
    {r : RelocSite} {margin : Nat} (hr : r ∈ atom.relocs) (hNotTls : notTlsPaired atom.relocs r)
    (hStepPos : ∀ r0 ∈ atom.relocs, ∀ posNext, r0 ≠ r → posNext ≤ r.offset →
      posNext ≤ relocSpanEnd r0 → r0.offset + 4 ≤ posNext → posNext ≤ r.offset - margin) :
    ∃ pos' rest', pos' ≤ r.offset - margin ∧
      CertRealizesStep pl (pl.atomAddr atom.id) pos'
        (atom.bytes.drop pos') (linkedBytes.drop pos') r rest' := by
  have hrS := (mem_sortRelocsByOffset_iff atom.relocs r).mpr hr
  have hNotTlsS : notTlsPaired (X86.ObjLink.sortRelocsByOffset atom.relocs) r := fun r1 hr1 =>
    hNotTls r1 ((mem_sortRelocsByOffset_iff atom.relocs r1).mp hr1)
  have hStepS : ∀ r0 ∈ X86.ObjLink.sortRelocsByOffset atom.relocs, ∀ posNext, r0 ≠ r →
      posNext ≤ r.offset → posNext ≤ relocSpanEnd r0 → r0.offset + 4 ≤ posNext → posNext ≤ r.offset - margin :=
    fun r0 hr0 => hStepPos r0 ((mem_sortRelocsByOffset_iff atom.relocs r0).mp hr0)
  have hBytes : X86.ObjLink.codeAtomRealizesBytes pl (pl.atomAddr atom.id) 0
      atom.bytes linkedBytes (X86.ObjLink.sortRelocsByOffset atom.relocs) = true := by
    unfold codeAtomRealizesSlice at h; exact (Bool.and_eq_true _ _ ▸ h).2
  exact codeAtomRealizesBytes_at_reloc rfl rfl hBytes hrS hNotTlsS (Nat.zero_le _) hStepS
private theorem stepPos_of_disj {rs : List RelocSite} {r : RelocSite} {margin : Nat}
    (hDisj : ∀ r' ∈ rs, r'.offset = r.offset ∨ relocSpanEnd r' ≤ r.offset - margin ∨ r.offset + 4 ≤ relocSpanStart r') :
    ∀ r0 ∈ rs, ∀ posNext, r0 ≠ r → posNext ≤ r.offset →
      posNext ≤ relocSpanEnd r0 → r0.offset + 4 ≤ posNext → posNext ≤ r.offset - margin := by
  intro r0 hr0 posNext _ hLe hEnd h4
  have hStartLe : relocSpanStart r0 ≤ r0.offset := by unfold relocSpanStart; split <;> (try split) <;> (try split) <;> omega
  rcases hDisj r0 hr0 with hOff | hE | hS <;> omega

private theorem codeAtomRealizesSlice_direct32 {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl linkedBytes = true)
    {r : RelocSite} (hr : r ∈ atom.relocs) (hkind : r.kind = .abs32 ∨ r.kind = .abs32s)
    (hnotTls : notTlsPaired atom.relocs r) :
    let base := pl.atomAddr atom.id
    let w32 := X86.Obj.word32OfBytesLE linkedBytes r.offset
    r.offset + 4 ≤ linkedBytes.length ∧
    X86.Obj.relocInRange r.kind (base + BitVec.ofNat 64 r.offset)
      (pl.codeTargetBase r.target) r.addend = true ∧
    w32 = X86.Obj.relocWord32 r.kind (base + BitVec.ofNat 64 r.offset)
      (pl.codeTargetBase r.target) r.addend := by
  rcases codeAtomRealizesSlice_at_reloc (margin := 0) h hr hnotTls (fun _ _ _ _ hLe _ _ => by omega) with
    ⟨pos', rest', hPos, hSt⟩
  have hNotGot : r.kind.isGotPcRel = false := by rcases hkind with h1 | h1 <;> simp [h1, X86.Obj.RelocKind.isGotPcRel]
  have hNotGd : r.kind ≠ .tlsgd := by rcases hkind with h1 | h1 <;> simp [h1]
  have hNotLd : r.kind ≠ .tlsld := by rcases hkind with h1 | h1 <;> simp [h1]
  match hSt with
  | .got7 hG .. | .got6 hG .. | .got4 hG .. => rw [hNotGot] at hG; cases hG
  | .tlsgd hG .. => exact absurd hG hNotGd
  | .tlsld12 hL .. | .tlsld13 hL .. => exact absurd hL hNotLd
  | .direct _ _ _ hle0 hw hrng0 hbytes0 _ =>
      have hw4 : X86.ObjLink.relocWidth r.kind = 4 := by rcases hkind with h1 | h1 <;> rw [h1] <;> rfl
      rw [hw4, List.drop_drop, show pos' + (r.offset - pos') = r.offset by omega] at hw hbytes0
      have hpatch : X86.ObjLink.patchCodeRelocBytes r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
          (pl.codeTargetBase r.target) r.addend =
          X86.Obj.leBytes32 (X86.Obj.relocWord32 r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
            (pl.codeTargetBase r.target) r.addend) := by
        rcases hkind with h1 | h1 <;> simp [h1, X86.ObjLink.patchCodeRelocBytes, X86.Obj.relocPatchBytes]
      rw [hpatch] at hbytes0
      have hlen : r.offset + 4 ≤ linkedBytes.length := by have := hw.2; rw [List.length_drop, List.length_drop] at this; omega
      exact ⟨hlen, hrng0, word32OfBytesLE_of_take4 hbytes0⟩

private inductive GotCallBytesRes (atom : CodeAtom) (pl : LinkPlacement)
    (linkedBytes : List (BitVec 8)) (r : RelocSite) : Prop where
  | unrelaxed (d0 d1 d2 d3 : BitVec 8)
      (htake : (linkedBytes.drop (r.offset - 2)).take 6 = [0xFF#8, 0x15#8, d0, d1, d2, d3])
      (hrange : X86.Obj.relocInRange r.kind
        (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.gotSlot r.target) r.addend = true)
      (hdisp : X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0 =
        X86.Obj.relocWord32 r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
          (pl.gotSlot r.target) r.addend)
  | callAddr32 (d0 d1 d2 d3 : BitVec 8)
      (htake : (linkedBytes.drop (r.offset - 2)).take 6 = [0x67#8, 0xE8#8, d0, d1, d2, d3])
      (hrange : X86.Obj.relocInRange .pc32
        (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) r.addend = true)
      (hdisp : X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0 =
        X86.Obj.relocWord32 .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
          (pl.codeTargetBase r.target) r.addend)
  | callNop (d0 d1 d2 d3 : BitVec 8)
      (htake : (linkedBytes.drop (r.offset - 2)).take 6 = [0xE8#8, d0, d1, d2, d3, 0x90#8])
      (hrange : X86.Obj.relocInRange .pc32
        (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) (r.addend + 1) = true)
      (hdisp : X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0 =
        X86.Obj.relocWord32 .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
          (pl.codeTargetBase r.target) (r.addend + 1))
private theorem gotCallBytesRes_of_window {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} {r : RelocSite}
    {s1 s2 s3 s4 s5 s6 : BitVec 8}
    (hgot : r.kind.isGotPcRel = true)
    (htake : (linkedBytes.drop (r.offset - 2)).take 6 = [s1, s2, s3, s4, s5, s6])
    (hchk : (match X86.ObjLink.detectGotRelaxBytes 0xFF#8 0x15#8 s1 s2 s6 none none with
      | some rk =>
          X86.ObjLink.gotRelaxDispOk rk (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
            (pl.codeTargetBase r.target) r.addend [s3, s4, s5, s6] [s2, s3, s4, s5]
      | none =>
          s1 == 0xFF#8 && s2 == 0x15#8 &&
          X86.Obj.relocInRange r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
            (pl.gotSlot r.target) r.addend &&
          [s3, s4, s5, s6] == X86.ObjLink.patchCodeRelocBytes r.kind
            (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.gotSlot r.target) r.addend) = true) :
    GotCallBytesRes atom pl linkedBytes r := by
  unfold X86.ObjLink.detectGotRelaxBytes at hchk
  have hNe8b : (0xFF#8 == 0x8B#8) = false := rfl
  simp only [hNe8b, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self] at hchk
  by_cases hA32 : (s1 == 0x67#8 && s2 == 0xE8#8) = true
  · simp only [hA32, ↓reduceIte, X86.ObjLink.gotRelaxDispOk, X86.ObjLink.patchCodeRelocBytes,
      X86.Obj.relocPatchBytes, Bool.and_eq_true, beq_iff_eq] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hA32
    rcases hA32 with ⟨rfl, rfl⟩
    have hw : X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0 =
        X86.Obj.relocWord32 .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
          (pl.codeTargetBase r.target) r.addend := by
      rw [hchk.2]; exact word32OfBytesLE_leBytes32 _
    exact .callAddr32 s3 s4 s5 s6 htake hchk.1 hw
  · simp only [Bool.eq_false_iff.mpr hA32, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hNop : (s1 == 0xE8#8 && s6 == 0x90#8) = true
    · simp only [hNop, ↓reduceIte, X86.ObjLink.gotRelaxDispOk, X86.ObjLink.patchCodeRelocBytes,
        X86.Obj.relocPatchBytes, Bool.and_eq_true, beq_iff_eq] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hNop
      rcases hNop with ⟨rfl, rfl⟩
      have hw : X86.Obj.word32OfBytesLE [s2, s3, s4, s5] 0 =
          X86.Obj.relocWord32 .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
            (pl.codeTargetBase r.target) (r.addend + 1) := by
        rw [hchk.2]; exact word32OfBytesLE_leBytes32 _
      exact .callNop s2 s3 s4 s5 htake hchk.1 hw
    · simp only [Bool.eq_false_iff.mpr hNop, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨rfl, rfl⟩, hrng⟩, hbytes⟩
      have hpatch : X86.ObjLink.patchCodeRelocBytes r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
          (pl.gotSlot r.target) r.addend =
          X86.Obj.leBytes32 (X86.Obj.relocWord32 r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
            (pl.gotSlot r.target) r.addend) := by
        cases hk : r.kind <;> simp [hk, X86.Obj.RelocKind.isGotPcRel] at hgot
        all_goals simp [X86.ObjLink.patchCodeRelocBytes, X86.Obj.relocPatchBytes]
      rw [hpatch] at hbytes
      have hw : X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0 =
          X86.Obj.relocWord32 r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
            (pl.gotSlot r.target) r.addend := by
        rw [hbytes]; exact word32OfBytesLE_leBytes32 _
      exact .unrelaxed s3 s4 s5 s6 htake hrng hw
private theorem codeAtomRealizesSlice_gotCall {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl linkedBytes = true)
    {r : RelocSite} (hr : r ∈ atom.relocs) (hgot : r.kind.isGotPcRel = true)
    (hge2 : 2 ≤ r.offset)
    (hFF : atom.bytes.getD (r.offset - 2) 0#8 = 0xFF#8)
    (h15 : atom.bytes.getD (r.offset - 1) 0#8 = 0x15#8)
    (hDisj : ∀ r' ∈ atom.relocs, r'.offset = r.offset ∨ relocSpanEnd r' ≤ r.offset - 2 ∨ r.offset + 4 ≤ relocSpanStart r')
    (hnotTls : notTlsPaired atom.relocs r) :
    GotCallBytesRes atom pl linkedBytes r := by
  rcases codeAtomRealizesSlice_at_reloc (margin := 2) h hr hnotTls (stepPos_of_disj hDisj) with
    ⟨pos', rest', hPos, hSt⟩
  match hSt with
  | .got7 _ hge3 a0 a1 a2 _ _ _ _ _ s0 s1 s2 s3 s4 s5 s6 _ ha hs hchk _ =>
      rw [List.drop_drop, show pos' + ((r.offset - 3) - pos') = r.offset - 3 by omega] at ha hs
      have ha1 : a1 = 0xFF#8 := by
        have h1 := congrArg (fun l => l.getD 1 0#8) ha
        simp only [List.getD, List.getElem?_drop, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, show r.offset - 3 + 1 = r.offset - 2 by omega] at h1
        simp only [List.getD] at hFF; rw [h1, hFF]
      have ha2 : a2 = 0x15#8 := by
        have h2 := congrArg (fun l => l.getD 2 0#8) ha
        simp only [List.getD, List.getElem?_drop, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, show r.offset - 3 + 2 = r.offset - 1 by omega] at h2
        simp only [List.getD] at h15; rw [h2, h15]
      have hTake6 : (linkedBytes.drop (r.offset - 2)).take 6 = [s1, s2, s3, s4, s5, s6] := by
        have hD1 := congrArg (fun l => (l.drop 1).take 6) hs
        simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.drop_drop] at hD1
        rw [show r.offset - 3 + 1 = r.offset - 2 by omega] at hD1; exact hD1.symm
      rw [ha1, ha2] at hchk; unfold X86.ObjLink.checkGotWindow7 at hchk
      have hDetEq : X86.ObjLink.detectGotRelaxBytes 0xFF#8 0x15#8 s1 s2 s6 (some a0) (some s0) =
          X86.ObjLink.detectGotRelaxBytes 0xFF#8 0x15#8 s1 s2 s6 none none := rfl
      rw [hDetEq] at hchk
      refine gotCallBytesRes_of_window hgot hTake6 ?_
      cases hD : X86.ObjLink.detectGotRelaxBytes 0xFF#8 0x15#8 s1 s2 s6 none none with
      | some rk =>
          rw [hD] at hchk
          have hNe8b : (0xFF#8 == 0x8b#8) = false := rfl
          have hFFEq : (0xFF#8 == 0xff#8 && 0x15#8 == 0x15#8) = true := rfl
          simp only [X86.ObjLink.detectGotRelaxBytes, hNe8b, hFFEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hD
          split at hD
          · cases hD; simp only [Bool.and_eq_true] at hchk; exact hchk.2
          · split at hD
            · cases hD; simp only [Bool.and_eq_true] at hchk; exact hchk.2
            · cases hD
      | none =>
          rw [hD] at hchk; simp only [Bool.and_eq_true] at hchk
          exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hchk.1.1.1.2, hchk.1.1.2⟩, hchk.1.2⟩, hchk.2⟩
  | .got6 _ hge2' a1 a2 _ _ _ _ _ s1 s2 s3 s4 s5 s6 _ ha hs hchk _ =>
      rw [hge2'.2] at ha hs
      have ha1 : a1 = 0xFF#8 := by
        have h1 := congrArg (fun l => l.getD 0 0#8) ha
        simp only [List.getD, List.getElem?_drop, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero] at h1
        simp only [List.getD] at hFF; rw [← h1, hFF]
      have ha2 : a2 = 0x15#8 := by
        have h2 := congrArg (fun l => l.getD 1 0#8) ha
        simp only [List.getD, List.getElem?_drop, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, show r.offset - 2 + 1 = r.offset - 1 by omega] at h2
        simp only [List.getD] at h15; rw [← h2, h15]
      have hTake6 : (linkedBytes.drop (r.offset - 2)).take 6 = [s1, s2, s3, s4, s5, s6] := by
        simpa using congrArg (List.take 6) hs
      rw [ha1, ha2] at hchk; exact gotCallBytesRes_of_window hgot hTake6 hchk
  | .got4 _ _ hgt .. => omega
  | .tlsgd hG .. => simp [hG, X86.Obj.RelocKind.isGotPcRel] at hgot
  | .tlsld12 hL .. | .tlsld13 hL .. => simp [hL, X86.Obj.RelocKind.isGotPcRel] at hgot
  | .direct hNG .. => rw [hNG] at hgot; cases hgot
private theorem codeAtomRealizesSlice_gotMov {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl linkedBytes = true)
    {r : RelocSite} (hr : r ∈ atom.relocs) (hgot : r.kind.isGotPcRel = true)
    (hge3 : 3 ≤ r.offset)
    {rex modrm : BitVec 8}
    (hRex : rex = 0x48#8 ∨ rex = 0x4C#8)
    (hMod : (modrm &&& 0xC7#8) = 0x05#8)
    (hA0 : atom.bytes.getD (r.offset - 3) 0#8 = rex)
    (hA1 : atom.bytes.getD (r.offset - 2) 0#8 = 0x8B#8)
    (hA2 : atom.bytes.getD (r.offset - 1) 0#8 = modrm)
    (hDisj : ∀ r' ∈ atom.relocs, r'.offset = r.offset ∨ relocSpanEnd r' ≤ r.offset - 3 ∨ r.offset + 4 ≤ relocSpanStart r')
    (hnotTls : notTlsPaired atom.relocs r) :
    GotMovBytesRes atom pl linkedBytes r rex modrm := by
  rcases codeAtomRealizesSlice_at_reloc (margin := 3) h hr hnotTls (stepPos_of_disj hDisj) with
    ⟨pos', rest', hPos, hSt⟩
  match hSt with
  | .got7 _ hge3' a0 a1 a2 _ _ _ _ _ s0 s1 s2 s3 s4 s5 s6 _ ha hs hchk _ =>
      rw [List.drop_drop, show pos' + ((r.offset - 3) - pos') = r.offset - 3 by omega] at ha hs
      have ha0 : a0 = rex := by
        have h0 := congrArg (fun l => l.getD 0 0#8) ha
        simp only [List.getD, List.getElem?_drop, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero] at h0
        simp only [List.getD] at hA0; rw [h0, hA0]
      have ha1 : a1 = 0x8B#8 := by
        have h1 := congrArg (fun l => l.getD 1 0#8) ha
        simp only [List.getD, List.getElem?_drop, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, show r.offset - 3 + 1 = r.offset - 2 by omega] at h1
        simp only [List.getD] at hA1; rw [h1, hA1]
      have ha2 : a2 = modrm := by
        have h2 := congrArg (fun l => l.getD 2 0#8) ha
        simp only [List.getD, List.getElem?_drop, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, show r.offset - 3 + 2 = r.offset - 1 by omega] at h2
        simp only [List.getD] at hA2; rw [h2, hA2]
      have hTake7 : (linkedBytes.drop (r.offset - 3)).take 7 = [s0, s1, s2, s3, s4, s5, s6] := by
        simpa using (congrArg (List.take 7) hs).symm
      rw [ha0, ha1, ha2] at hchk; exact gotMovBytesRes_of_window hgot hRex hMod hTake7 hchk
  | .got6 _ hge2' .. => omega
  | .got4 _ _ hgt .. => omega
  | .tlsgd hG .. => simp [hG, X86.Obj.RelocKind.isGotPcRel] at hgot
  | .tlsld12 hL .. | .tlsld13 hL .. => simp [hL, X86.Obj.RelocKind.isGotPcRel] at hgot
  | .direct hNG .. => rw [hNG] at hgot; cases hgot
private theorem decode_movImm32_5_bytes (op b0 b1 b2 b3 : BitVec 8)
    (hlo : 0xB8 ≤ op.toNat) (hhi : op.toNat ≤ 0xBF) :
    X86.decode [op, b0, b1, b2, b3] =
      some (.mov .D32 (.reg (Reg64.ofRexBit false (op.extractLsb' 0 3)))
        (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64)), 5) := by
  rw [← bv32_append_eq_word32OfBytesLE]
  have hop : op = 0xB8#8 ∨ op = 0xB9#8 ∨ op = 0xBA#8 ∨ op = 0xBB#8 ∨
      op = 0xBC#8 ∨ op = 0xBD#8 ∨ op = 0xBE#8 ∨ op = 0xBF#8 := by
    have : ∀ x : BitVec 8, 0xB8 ≤ x.toNat → x.toNat ≤ 0xBF →
        x = 0xB8#8 ∨ x = 0xB9#8 ∨ x = 0xBA#8 ∨ x = 0xBB#8 ∨
        x = 0xBC#8 ∨ x = 0xBD#8 ∨ x = 0xBE#8 ∨ x = 0xBF#8 := by decide
    exact this op hlo hhi
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem decode_movImm32_6_bytes (rex op b0 b1 b2 b3 : BitVec 8)
    (hrex : rex = 0x40#8 ∨ rex = 0x41#8) (hlo : 0xB8 ≤ op.toNat) (hhi : op.toNat ≤ 0xBF) :
    X86.decode [rex, op, b0, b1, b2, b3] =
      some (.mov .D32 (.reg (Reg64.ofRexBit (rex == 0x41#8) (op.extractLsb' 0 3)))
        (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64)), 6) := by
  rw [← bv32_append_eq_word32OfBytesLE]
  have hop : op = 0xB8#8 ∨ op = 0xB9#8 ∨ op = 0xBA#8 ∨ op = 0xBB#8 ∨
      op = 0xBC#8 ∨ op = 0xBD#8 ∨ op = 0xBE#8 ∨ op = 0xBF#8 := by
    have : ∀ x : BitVec 8, 0xB8 ≤ x.toNat → x.toNat ≤ 0xBF →
        x = 0xB8#8 ∨ x = 0xB9#8 ∨ x = 0xBA#8 ∨ x = 0xBB#8 ∨
        x = 0xBC#8 ∨ x = 0xBD#8 ∨ x = 0xBE#8 ∨ x = 0xBF#8 := by decide
    exact this op hlo hhi
  rcases hrex with rfl | rfl <;>
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem decodeModRM_disp32_exact (p : X86.Prefixes) (pos : Nat) (tail : List (BitVec 8))
    (b0 b1 b2 b3 : BitVec 8) (isRipRel : Bool)
    {regBits : BitVec 3} {base? : Option Reg64} {index? : Option (Reg64 × X86.Scale)}
    (hPos : pos + tail.length + 4 ≤ X86.maxInstrLen)
    (hSeg : p.seg = .none) (h67 : p.has67 = false)
    (hMod : parseDisp32ModrmSib? p.rexX p.rexB isRipRel tail = some (regBits, base?, index?)) :
    X86.decodeModRM p ⟨tail ++ [b0, b1, b2, b3], pos⟩ =
      some (({ modBits := (tail.getD 0 0#8).extractLsb' 6 2
             , regBits := regBits
             , rmBits := (tail.getD 0 0#8).extractLsb' 0 3
             , mem := some { seg := .none, base := base?, index := index?
                           , disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64
                           , ripRel := isRipRel, addr32 := false } } : X86.DecodedModRM),
            ⟨[], pos + tail.length + 4⟩) := by
  have hReadU8 : ∀ (x : BitVec 8) (ys : List (BitVec 8)) (k : Nat), k + 1 ≤ X86.maxInstrLen →
      X86.Cursor.readU8 ⟨x :: ys, k⟩ = some (x, ⟨ys, k + 1⟩) := by intro x ys k hk; simp [X86.Cursor.readU8, hk]
  have hReadS32 : ∀ (k : Nat), k + 4 ≤ X86.maxInstrLen →
      X86.Cursor.readS32As64 ⟨[b0, b1, b2, b3], k⟩ =
        some ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64, ⟨[], k + 4⟩) := by
    intro k hk
    rw [← bv32_append_eq_word32OfBytesLE]
    simp [X86.Cursor.readS32As64, X86.Cursor.readU32, hk]
  cases tail with
  | nil => simp [parseDisp32ModrmSib?] at hMod
  | cons modrm rest =>
      cases rest with
      | nil =>
          simp only [List.length_singleton] at hPos
          simp only [parseDisp32ModrmSib?] at hMod
          unfold X86.decodeModRM
          simp only [List.cons_append, List.nil_append]
          rw [hReadU8 modrm [b0, b1, b2, b3] pos (by omega)]
          dsimp only [bind, Option.bind]
          cases isRipRel with
          | true =>
              simp only [↓reduceIte] at hMod
              split at hMod <;> try contradiction
              rename_i hCond
              simp only [Option.some.injEq, Prod.mk.injEq] at hMod
              rcases hMod with ⟨rfl, rfl, rfl⟩
              simp only [Bool.and_eq_true, beq_iff_eq] at hCond
              rcases hCond with ⟨hM0, hR5⟩
              have hM3 : (modrm.extractLsb' 6 2 == 3#2) = false := by rw [hM0]; rfl
              have hR4 : (modrm.extractLsb' 0 3 == 4#3) = false := by rw [hR5]; rfl
              simp only [hM0, hR5, beq_self_eq_true, Bool.and_self, ↓reduceIte]
              rw [hReadS32 (pos + 1) (by omega)]
              simp [hSeg, h67, hM0, hR5]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hMod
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
              rw [hReadS32 (pos + 1) (by omega)]
              simp [hSeg, h67]
      | cons sib rest2 =>
          cases rest2 with
          | cons _ _ => simp [parseDisp32ModrmSib?] at hMod
          | nil =>
              cases isRipRel with
              | true => simp [parseDisp32ModrmSib?] at hMod
              | false =>
                  simp only [List.length_cons, List.length_nil] at hPos
                  simp only [parseDisp32ModrmSib?, Bool.false_eq_true, ↓reduceIte] at hMod
                  unfold X86.decodeModRM
                  simp only [List.cons_append, List.nil_append]
                  rw [hReadU8 modrm (sib :: [b0, b1, b2, b3]) pos (by omega)]
                  dsimp only [bind, Option.bind]
                  split at hMod
                  · rename_i hCond
                    simp only [Option.some.injEq, Prod.mk.injEq] at hMod
                    rcases hMod with ⟨rfl, rfl, rfl⟩
                    simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                    rcases hCond with ⟨⟨hR4, hM0⟩, hB5⟩
                    have hM3 : (modrm.extractLsb' 6 2 == 3#2) = false := by rw [hM0]; rfl
                    simp only [hM3, hR4, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                    rw [hReadU8 sib [b0, b1, b2, b3] (pos + 1) (by omega)]
                    dsimp only [bind, Option.bind]
                    simp only [hM0, hB5, beq_self_eq_true, Bool.and_self, ↓reduceIte]
                    rw [hReadS32 (pos + 1 + 1) (by omega)]
                    simp [hSeg, h67, hM0, hR4, Nat.add_assoc]
                  · split at hMod <;> try contradiction
                    rename_i hCond
                    simp only [Option.some.injEq, Prod.mk.injEq] at hMod
                    rcases hMod with ⟨rfl, rfl, rfl⟩
                    simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                    rcases hCond with ⟨hR4, hM2⟩
                    have hM3 : (modrm.extractLsb' 6 2 == 3#2) = false := by rw [hM2]; rfl
                    have hM0 : (modrm.extractLsb' 6 2 == 0#2) = false := by rw [hM2]; rfl
                    have hM1 : (modrm.extractLsb' 6 2 == 1#2) = false := by rw [hM2]; rfl
                    simp only [hM3, hR4, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                    rw [hReadU8 sib [b0, b1, b2, b3] (pos + 1) (by omega)]
                    dsimp only [bind, Option.bind]
                    simp only [hM0, hM1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                    rw [hReadS32 (pos + 1 + 1) (by omega)]
                    simp [hSeg, h67, hM2, hR4, Nat.add_assoc]
private theorem parseDisp32ModrmSib?_len_le {rexX rexB isRipRel : Bool} {tail : List (BitVec 8)}
    {res} (h : parseDisp32ModrmSib? rexX rexB isRipRel tail = some res) :
    tail.length ≤ 2 := by
  cases tail with
  | nil => simp [parseDisp32ModrmSib?] at h
  | cons _ rest =>
      cases rest with
      | nil => simp
      | cons _ rest2 =>
          cases rest2 with
          | nil => simp
          | cons _ _ => simp [parseDisp32ModrmSib?] at h
private theorem parsePrefixes_none_of_op (op : BitVec 8) (rest : List (BitVec 8))
    (hop : op = 0x8B#8 ∨ op = 0x8D#8 ∨ op = 0x63#8 ∨ op = 0xF7#8 ∨ op = 0x0F#8) :
    X86.parsePrefixes ⟨op :: rest, 0⟩ = ({}, ⟨op :: rest, 0⟩) := by
  rcases hop with rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem parsePrefixes_rex_of_op (rex op : BitVec 8) (rest : List (BitVec 8))
    (hrex : (rex &&& 0xF0#8) = 0x40#8)
    (hop : op = 0x8B#8 ∨ op = 0x8D#8 ∨ op = 0x63#8 ∨ op = 0xF7#8 ∨ op = 0x0F#8) :
    X86.parsePrefixes ⟨rex :: op :: rest, 0⟩ =
      ({ rex := some rex, sawRex := true }, ⟨op :: rest, 1⟩) := by
  have hcases : ∀ b : BitVec 8, (b &&& 0xF0#8) = 0x40#8 →
      b = 0x40#8 ∨ b = 0x41#8 ∨ b = 0x42#8 ∨ b = 0x43#8 ∨
      b = 0x44#8 ∨ b = 0x45#8 ∨ b = 0x46#8 ∨ b = 0x47#8 ∨
      b = 0x48#8 ∨ b = 0x49#8 ∨ b = 0x4A#8 ∨ b = 0x4B#8 ∨
      b = 0x4C#8 ∨ b = 0x4D#8 ∨ b = 0x4E#8 ∨ b = 0x4F#8 := by decide
  rcases hcases rex hrex with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hop with rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem decode1Byte_8B_eq (rex : Option (BitVec 8)) (sawRex : Bool) (c : X86.Cursor) :
    X86.decode1Byte { rex := rex, sawRex := sawRex } 0x8B#8 c =
      (do let (m, c1) ← X86.decodeModRM { rex := rex, sawRex := sawRex } c
          pure (.mov ({ rex := rex, sawRex := sawRex } : X86.Prefixes).gpOpSize
            (.reg (m.reg64 { rex := rex, sawRex := sawRex }))
            (m.rmOp { rex := rex, sawRex := sawRex } false).toOperand, c1.pos)) := rfl
private theorem decode1Byte_8D_eq (rex : Option (BitVec 8)) (sawRex : Bool) (c : X86.Cursor) :
    X86.decode1Byte { rex := rex, sawRex := sawRex } 0x8D#8 c =
      (do let (m, c1) ← X86.decodeModRM { rex := rex, sawRex := sawRex } c
          match m.mem with
          | some addr => pure (.lea ({ rex := rex, sawRex := sawRex } : X86.Prefixes).gpOpSize
              (m.reg64 { rex := rex, sawRex := sawRex }) addr, c1.pos)
          | none => none) := rfl
private theorem decode1Byte_63_eq (rex : Option (BitVec 8)) (sawRex : Bool) (c : X86.Cursor) :
    X86.decode1Byte { rex := rex, sawRex := sawRex } 0x63#8 c =
      (do let (m, c1) ← X86.decodeModRM { rex := rex, sawRex := sawRex } c
          pure (.movsxd ({ rex := rex, sawRex := sawRex } : X86.Prefixes).gpOpSize
            (m.reg64 { rex := rex, sawRex := sawRex })
            (m.rmOp { rex := rex, sawRex := sawRex } false), c1.pos)) := rfl
private theorem decode1Byte_F7_div_eq (rex : Option (BitVec 8)) (sawRex : Bool) (c : X86.Cursor)
    {m : X86.DecodedModRM} {c1 : X86.Cursor}
    (hMod : X86.decodeModRM { rex := rex, sawRex := sawRex } c = some (m, c1)) (hR6 : m.regBits = 6#3) :
    X86.decode1Byte { rex := rex, sawRex := sawRex } 0xF7#8 c =
      some (.mulDiv .div ({ rex := rex, sawRex := sawRex } : X86.Prefixes).gpOpSize
        (m.rmOp { rex := rex, sawRex := sawRex } false), c1.pos) := by
  unfold X86.decode1Byte
  simp only [show (0xF7#8 : BitVec 8).toNat = 247 by decide,
    show (247 == 15) = false by decide,
    show (decide (247 < 64) && decide (247 % 8 < 6)) = false by decide,
    show (247 == 128 || 247 == 129 || 247 == 131) = false by decide,
    show (247 == 134 || 247 == 135) = false by decide,
    
    show (247 == 246) = false by decide,
    Bool.false_eq_true, ↓reduceIte, bind, Option.bind, hMod, hR6]
  rfl
private theorem decode1Byte_0F_eq (rex : Option (BitVec 8)) (sawRex : Bool) (c : X86.Cursor) :
    X86.decode1Byte { rex := rex, sawRex := sawRex } 0x0F#8 c =
      X86.decode0F { rex := rex, sawRex := sawRex } c := rfl
private theorem decode0F_28_eq (rex : Option (BitVec 8)) (sawRex : Bool) (xs : List (BitVec 8)) (k : Nat)
    (hk : k + 1 ≤ X86.maxInstrLen) :
    X86.decode0F { rex := rex, sawRex := sawRex } ⟨0x28#8 :: xs, k⟩ =
      X86.decodeXmmRegRm { rex := rex, sawRex := sawRex } ⟨xs, k + 1⟩
        (fun d s => .sseMove128 .movaps (.xmm d) s) := by
  unfold X86.decode0F; simp only [bind, Option.bind, X86.Cursor.readU8, hk, ↓reduceIte]
  change (match X86.decodeXmmRegRm { rex := rex, sawRex := sawRex } ⟨xs, k + 1⟩
        (fun d s => .sseMove128 .movaps (.xmm d) s) with
      | some r => some r | none => none) = _
  cases X86.decodeXmmRegRm { rex := rex, sawRex := sawRex } ⟨xs, k + 1⟩
      (fun d s => .sseMove128 .movaps (.xmm d) s) <;> rfl
private theorem decode0F_10_eq (rex : Option (BitVec 8)) (sawRex : Bool) (xs : List (BitVec 8)) (k : Nat)
    (hk : k + 1 ≤ X86.maxInstrLen) :
    X86.decode0F { rex := rex, sawRex := sawRex } ⟨0x10#8 :: xs, k⟩ =
      X86.decodeXmmRegRm { rex := rex, sawRex := sawRex } ⟨xs, k + 1⟩
        (fun d s => .sseMove128 .movups (.xmm d) s) := by
  unfold X86.decode0F; simp only [bind, Option.bind, X86.Cursor.readU8, hk, ↓reduceIte]
  change (match X86.decodeXmmRegRm { rex := rex, sawRex := sawRex } ⟨xs, k + 1⟩
        (fun d s => .sseMove128 .movups (.xmm d) s) with
      | some r => some r | none => none) = _
  cases X86.decodeXmmRegRm { rex := rex, sawRex := sawRex } ⟨xs, k + 1⟩
      (fun d s => .sseMove128 .movups (.xmm d) s) <;> rfl
private theorem decode0F_B6_eq (rex : Option (BitVec 8)) (sawRex : Bool) (xs : List (BitVec 8)) (k : Nat)
    (hk : k + 1 ≤ X86.maxInstrLen) :
    X86.decode0F { rex := rex, sawRex := sawRex } ⟨0xB6#8 :: xs, k⟩ =
      (do let (m, c2) ← X86.decodeModRM { rex := rex, sawRex := sawRex } ⟨xs, k + 1⟩
          pure (.movzx ({ rex := rex, sawRex := sawRex } : X86.Prefixes).gpOpSize .B8
            (m.reg64 { rex := rex, sawRex := sawRex })
            (m.rmOp { rex := rex, sawRex := sawRex } true), c2.pos)) := by
  unfold X86.decode0F; simp only [bind, Option.bind, X86.Cursor.readU8, hk, ↓reduceIte]; rfl
private theorem decode0F_B7_eq (rex : Option (BitVec 8)) (sawRex : Bool) (xs : List (BitVec 8)) (k : Nat)
    (hk : k + 1 ≤ X86.maxInstrLen) :
    X86.decode0F { rex := rex, sawRex := sawRex } ⟨0xB7#8 :: xs, k⟩ =
      (do let (m, c2) ← X86.decodeModRM { rex := rex, sawRex := sawRex } ⟨xs, k + 1⟩
          pure (.movzx ({ rex := rex, sawRex := sawRex } : X86.Prefixes).gpOpSize .W16
            (m.reg64 { rex := rex, sawRex := sawRex })
            (m.rmOp { rex := rex, sawRex := sawRex } false), c2.pos)) := by
  unfold X86.decode0F; simp only [bind, Option.bind, X86.Cursor.readU8, hk, ↓reduceIte]; rfl
private theorem decode0F_BE_eq (rex : Option (BitVec 8)) (sawRex : Bool) (xs : List (BitVec 8)) (k : Nat)
    (hk : k + 1 ≤ X86.maxInstrLen) :
    X86.decode0F { rex := rex, sawRex := sawRex } ⟨0xBE#8 :: xs, k⟩ =
      (do let (m, c2) ← X86.decodeModRM { rex := rex, sawRex := sawRex } ⟨xs, k + 1⟩
          pure (.movsx ({ rex := rex, sawRex := sawRex } : X86.Prefixes).gpOpSize .B8
            (m.reg64 { rex := rex, sawRex := sawRex })
            (m.rmOp { rex := rex, sawRex := sawRex } true), c2.pos)) := by
  unfold X86.decode0F; simp only [bind, Option.bind, X86.Cursor.readU8, hk, ↓reduceIte]; rfl
private theorem decode0F_BF_eq (rex : Option (BitVec 8)) (sawRex : Bool) (xs : List (BitVec 8)) (k : Nat)
    (hk : k + 1 ≤ X86.maxInstrLen) :
    X86.decode0F { rex := rex, sawRex := sawRex } ⟨0xBF#8 :: xs, k⟩ =
      (do let (m, c2) ← X86.decodeModRM { rex := rex, sawRex := sawRex } ⟨xs, k + 1⟩
          pure (.movsx ({ rex := rex, sawRex := sawRex } : X86.Prefixes).gpOpSize .W16
            (m.reg64 { rex := rex, sawRex := sawRex })
            (m.rmOp { rex := rex, sawRex := sawRex } false), c2.pos)) := by
  unfold X86.decode0F; simp only [bind, Option.bind, X86.Cursor.readU8, hk, ↓reduceIte]; rfl
private theorem decode_of_parsePrefixes_readU8 (p : X86.Prefixes) (op : BitVec 8)
    (bytes rest : List (BitVec 8)) (pos : Nat)
    (hPfx : X86.parsePrefixes (X86.Cursor.init bytes) = (p, ⟨op :: rest, pos⟩))
    (hLen : pos + 1 ≤ X86.maxInstrLen) :
    X86.decode bytes = X86.decode1Byte p op ⟨rest, pos + 1⟩ := by
  unfold X86.decode
  rw [hPfx]
  have hR : X86.Cursor.readU8 ⟨op :: rest, pos⟩ = some (op, ⟨rest, pos + 1⟩) := by simp [X86.Cursor.readU8, hLen]
  dsimp only [bind, Option.bind]
  rw [hR]
private theorem decode_disp32_0F_exact (p : X86.Prefixes) (pre : List (BitVec 8))
    (op2 : BitVec 8) (tail2 : List (BitVec 8)) (isRipRel : Bool) (info : Disp32MemInfo)
    (b0 b1 b2 b3 : BitVec 8)
    (hPreLen : pre.length ≤ 1) (hSeg : p.seg = .none) (hAmb : p.ambiguousSeg = false) (hAmbRep : p.ambiguousRep = false)
    (h66 : p.has66 = false) (h67 : p.has67 = false) (hLock : p.hasLock = false) (hRep : p.repPrefix = .none)
    (hPfx0F : X86.parsePrefixes ⟨pre ++ 0x0F#8 :: (op2 :: (tail2 ++ [b0, b1, b2, b3])), 0⟩ =
      (p, ⟨0x0F#8 :: (op2 :: (tail2 ++ [b0, b1, b2, b3])), pre.length⟩))
    (hM : parseDisp32Mem0F? p.rexW p.rexR p.rexX p.rexB isRipRel op2 tail2 = some info) :
    X86.decode ((pre ++ 0x0F#8 :: op2 :: tail2) ++ [b0, b1, b2, b3]) =
      some (info.mkInstr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64),
            (pre ++ 0x0F#8 :: op2 :: tail2).length + 4) ∧
    (∀ r, info.op ≠ .sseMovapsLoad → info.op ≠ .sseMovupsLoad → info.op ≠ .div32 → info.dstGpr = r → r ≠ .rsp) := by
  have hPfxEq : p = { rex := p.rex, sawRex := p.sawRex } := by
    cases p; simp only at hSeg hAmb hAmbRep h66 h67 hLock hRep; subst_vars; rfl
  have hSz : p.gpOpSize = if p.rexW then .Q64 else .D32 := by simp [X86.Prefixes.gpOpSize, h66]
  unfold parseDisp32Mem0F? at hM
  cases hMod : parseDisp32ModrmSib? p.rexX p.rexB isRipRel tail2 with
  | none => simp [hMod] at hM
  | some triple =>
      rcases triple with ⟨regBits, base?, index?⟩
      have hTLen := parseDisp32ModrmSib?_len_le hMod
      simp only [hMod] at hM
      have hApp : (pre ++ 0x0F#8 :: op2 :: tail2) ++ [b0, b1, b2, b3] =
          pre ++ 0x0F#8 :: (op2 :: (tail2 ++ [b0, b1, b2, b3])) := by simp
      have hPrefix0F :
          X86.decode ((pre ++ 0x0F#8 :: op2 :: tail2) ++ [b0, b1, b2, b3]) =
            X86.decode0F p ⟨op2 :: (tail2 ++ [b0, b1, b2, b3]), pre.length + 1⟩ := by
        rw [decode_of_parsePrefixes_readU8 p 0x0F#8 _ _ pre.length
          (by unfold X86.Cursor.init; rw [hApp]; exact hPfx0F)
          (by simp only [X86.maxInstrLen]; omega)]
        rw [hPfxEq]; exact decode1Byte_0F_eq p.rex p.sawRex _
      by_cases h28 : op2 = 0x28#8
      · subst h28
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hM; subst hM
        refine ⟨?_, fun _ hNe _ _ _ => absurd rfl hNe⟩
        rw [hPrefix0F]
        have hD0F : X86.decode0F p ⟨0x28#8 :: (tail2 ++ [b0, b1, b2, b3]), pre.length + 1⟩ =
            X86.decodeXmmRegRm p ⟨tail2 ++ [b0, b1, b2, b3], pre.length + 1 + 1⟩
              (fun d s => .sseMove128 .movaps (.xmm d) s) := by
          rw [hPfxEq]; exact decode0F_28_eq p.rex p.sawRex _ _ (by simp only [X86.maxInstrLen]; omega)
        rw [hD0F]; unfold X86.decodeXmmRegRm
        dsimp only [bind, Option.bind]
        rw [decodeModRM_disp32_exact p (pre.length + 1 + 1) tail2 b0 b1 b2 b3 isRipRel
          (by simp only [X86.maxInstrLen]; omega) hSeg h67 hMod]
        dsimp only [bind, Option.bind, pure, X86.DecodedModRM.xmmReg, X86.DecodedModRM.xmmRm,
          Disp32MemInfo.mkInstr, Disp32MemInfo.mkAddr]
        exact congrArg some (Prod.ext rfl (by simp only [List.length_append, List.length_cons]; omega))
      · simp only [beq_eq_false_iff_ne.mpr h28, Bool.false_eq_true, ↓reduceIte] at hM
        by_cases h10 : op2 = 0x10#8
        · subst h10
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hM; subst hM
          refine ⟨?_, fun _ _ hNe _ _ => absurd rfl hNe⟩
          rw [hPrefix0F]
          have hD0F : X86.decode0F p ⟨0x10#8 :: (tail2 ++ [b0, b1, b2, b3]), pre.length + 1⟩ =
              X86.decodeXmmRegRm p ⟨tail2 ++ [b0, b1, b2, b3], pre.length + 1 + 1⟩
                (fun d s => .sseMove128 .movups (.xmm d) s) := by
            rw [hPfxEq]; exact decode0F_10_eq p.rex p.sawRex _ _ (by simp only [X86.maxInstrLen]; omega)
          rw [hD0F]; unfold X86.decodeXmmRegRm
          dsimp only [bind, Option.bind]
          rw [decodeModRM_disp32_exact p (pre.length + 1 + 1) tail2 b0 b1 b2 b3 isRipRel
            (by simp only [X86.maxInstrLen]; omega) hSeg h67 hMod]
          dsimp only [bind, Option.bind, pure, X86.DecodedModRM.xmmReg, X86.DecodedModRM.xmmRm,
            Disp32MemInfo.mkInstr, Disp32MemInfo.mkAddr]
          exact congrArg some (Prod.ext rfl (by simp only [List.length_append, List.length_cons]; omega))
        · simp only [beq_eq_false_iff_ne.mpr h10, Bool.false_eq_true, ↓reduceIte] at hM
          split at hM <;> try contradiction
          rename_i hNotRsp
          have hDstNe : Reg64.ofRexBit p.rexR regBits ≠ .rsp := fun hsp => by
            apply hNotRsp; simp [hsp]
          by_cases hB6 : op2 = 0xB6#8
          · subst hB6
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hM; subst hM
            refine ⟨?_, fun _ _ _ _ hr => hr ▸ hDstNe⟩
            rw [hPrefix0F]
            have hD0F : X86.decode0F p ⟨0xB6#8 :: (tail2 ++ [b0, b1, b2, b3]), pre.length + 1⟩ =
                (do let (m, c2) ← X86.decodeModRM p ⟨tail2 ++ [b0, b1, b2, b3], pre.length + 1 + 1⟩
                    pure (.movzx p.gpOpSize .B8 (m.reg64 p) (m.rmOp p true), c2.pos)) := by
              rw [hPfxEq]; exact decode0F_B6_eq p.rex p.sawRex _ _ (by simp only [X86.maxInstrLen]; omega)
            rw [hD0F, decodeModRM_disp32_exact p (pre.length + 1 + 1) tail2 b0 b1 b2 b3 isRipRel
              (by simp only [X86.maxInstrLen]; omega) hSeg h67 hMod]
            cases hW : p.rexW <;>
              (rw [hSz, hW]
               dsimp only [bind, Option.bind, pure, X86.DecodedModRM.reg64, X86.DecodedModRM.rmOp,
                 Disp32MemInfo.mkInstr, Disp32MemInfo.mkAddr]
               exact congrArg some (Prod.ext rfl (by simp only [List.length_append, List.length_cons]; omega)))
          · simp only [beq_eq_false_iff_ne.mpr hB6, Bool.false_eq_true, ↓reduceIte] at hM
            by_cases hB7 : op2 = 0xB7#8
            · subst hB7
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hM; subst hM
              refine ⟨?_, fun _ _ _ _ hr => hr ▸ hDstNe⟩
              rw [hPrefix0F]
              have hD0F : X86.decode0F p ⟨0xB7#8 :: (tail2 ++ [b0, b1, b2, b3]), pre.length + 1⟩ =
                  (do let (m, c2) ← X86.decodeModRM p ⟨tail2 ++ [b0, b1, b2, b3], pre.length + 1 + 1⟩
                      pure (.movzx p.gpOpSize .W16 (m.reg64 p) (m.rmOp p false), c2.pos)) := by
                rw [hPfxEq]; exact decode0F_B7_eq p.rex p.sawRex _ _ (by simp only [X86.maxInstrLen]; omega)
              rw [hD0F, decodeModRM_disp32_exact p (pre.length + 1 + 1) tail2 b0 b1 b2 b3 isRipRel
                (by simp only [X86.maxInstrLen]; omega) hSeg h67 hMod]
              cases hW : p.rexW <;>
                (rw [hSz, hW]
                 dsimp only [bind, Option.bind, pure, X86.DecodedModRM.reg64, X86.DecodedModRM.rmOp,
                   Disp32MemInfo.mkInstr, Disp32MemInfo.mkAddr]
                 exact congrArg some (Prod.ext rfl (by simp only [List.length_append, List.length_cons]; omega)))
            · simp only [beq_eq_false_iff_ne.mpr hB7, Bool.false_eq_true, ↓reduceIte] at hM
              by_cases hBE : op2 = 0xBE#8
              · subst hBE
                simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hM; subst hM
                refine ⟨?_, fun _ _ _ _ hr => hr ▸ hDstNe⟩
                rw [hPrefix0F]
                have hD0F : X86.decode0F p ⟨0xBE#8 :: (tail2 ++ [b0, b1, b2, b3]), pre.length + 1⟩ =
                    (do let (m, c2) ← X86.decodeModRM p ⟨tail2 ++ [b0, b1, b2, b3], pre.length + 1 + 1⟩
                        pure (.movsx p.gpOpSize .B8 (m.reg64 p) (m.rmOp p true), c2.pos)) := by
                  rw [hPfxEq]; exact decode0F_BE_eq p.rex p.sawRex _ _ (by simp only [X86.maxInstrLen]; omega)
                rw [hD0F, decodeModRM_disp32_exact p (pre.length + 1 + 1) tail2 b0 b1 b2 b3 isRipRel
                  (by simp only [X86.maxInstrLen]; omega) hSeg h67 hMod]
                cases hW : p.rexW <;>
                  (rw [hSz, hW]
                   dsimp only [bind, Option.bind, pure, X86.DecodedModRM.reg64, X86.DecodedModRM.rmOp,
                     Disp32MemInfo.mkInstr, Disp32MemInfo.mkAddr]
                   exact congrArg some (Prod.ext rfl (by simp only [List.length_append, List.length_cons]; omega)))
              · simp only [beq_eq_false_iff_ne.mpr hBE, Bool.false_eq_true, ↓reduceIte] at hM
                by_cases hBF : op2 = 0xBF#8
                · subst hBF
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hM; subst hM
                  refine ⟨?_, fun _ _ _ _ hr => hr ▸ hDstNe⟩
                  rw [hPrefix0F]
                  have hD0F : X86.decode0F p ⟨0xBF#8 :: (tail2 ++ [b0, b1, b2, b3]), pre.length + 1⟩ =
                      (do let (m, c2) ← X86.decodeModRM p ⟨tail2 ++ [b0, b1, b2, b3], pre.length + 1 + 1⟩
                          pure (.movsx p.gpOpSize .W16 (m.reg64 p) (m.rmOp p false), c2.pos)) := by
                    rw [hPfxEq]; exact decode0F_BF_eq p.rex p.sawRex _ _ (by simp only [X86.maxInstrLen]; omega)
                  rw [hD0F, decodeModRM_disp32_exact p (pre.length + 1 + 1) tail2 b0 b1 b2 b3 isRipRel
                    (by simp only [X86.maxInstrLen]; omega) hSeg h67 hMod]
                  cases hW : p.rexW <;>
                    (rw [hSz, hW]
                     dsimp only [bind, Option.bind, pure, X86.DecodedModRM.reg64, X86.DecodedModRM.rmOp,
                       Disp32MemInfo.mkInstr, Disp32MemInfo.mkAddr]
                     exact congrArg some (Prod.ext rfl (by simp only [List.length_append, List.length_cons]; omega)))
                · simp [beq_eq_false_iff_ne.mpr hBF] at hM
private theorem decode_disp32_8B_exact (p : X86.Prefixes) (pre tail : List (BitVec 8))
    (isRipRel : Bool) (info : Disp32MemInfo) (b0 b1 b2 b3 : BitVec 8)
    (hPreLen : pre.length ≤ 1) (hSeg : p.seg = .none) (hAmb : p.ambiguousSeg = false) (hAmbRep : p.ambiguousRep = false)
    (h66 : p.has66 = false) (h67 : p.has67 = false) (hLock : p.hasLock = false) (hRep : p.repPrefix = .none)
    (hPfx : X86.parsePrefixes ⟨pre ++ 0x8B#8 :: (tail ++ [b0, b1, b2, b3]), 0⟩ =
      (p, ⟨0x8B#8 :: (tail ++ [b0, b1, b2, b3]), pre.length⟩))
    (hM : (match parseDisp32ModrmSib? p.rexX p.rexB isRipRel tail with
           | some (regBits, base?, index?) =>
               let dst := Reg64.ofRexBit p.rexR regBits
               if dst.toNat == Reg64.rsp.toNat then none
               else some { op := if p.rexW then .mov64 else .mov32, dstGpr := dst, base?, index?, ripRel := isRipRel }
           | none => none) = some info) :
    X86.decode ((pre ++ 0x8B#8 :: tail) ++ [b0, b1, b2, b3]) =
      some (info.mkInstr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64),
            (pre ++ 0x8B#8 :: tail).length + 4) ∧
    (∀ r, info.op ≠ .sseMovapsLoad → info.op ≠ .sseMovupsLoad → info.op ≠ .div32 → info.dstGpr = r → r ≠ .rsp) := by
  have hPfxEq : p = { rex := p.rex, sawRex := p.sawRex } := by
    cases p; simp only at hSeg hAmb hAmbRep h66 h67 hLock hRep; subst_vars; rfl
  have hSz : p.gpOpSize = if p.rexW then .Q64 else .D32 := by simp [X86.Prefixes.gpOpSize, h66]
  cases hMod : parseDisp32ModrmSib? p.rexX p.rexB isRipRel tail with
  | none => simp [hMod] at hM
  | some triple =>
      rcases triple with ⟨regBits, base?, index?⟩
      have hTLen := parseDisp32ModrmSib?_len_le hMod
      simp only [hMod] at hM
      split at hM <;> try contradiction
      rename_i hNotRsp
      injection hM with hInfo; subst hInfo
      have hApp : (pre ++ 0x8B#8 :: tail) ++ [b0, b1, b2, b3] =
          pre ++ 0x8B#8 :: (tail ++ [b0, b1, b2, b3]) := by simp
      refine ⟨?_, fun r _ _ _ hr => by subst hr; intro hsp; apply hNotRsp; dsimp only at hsp; simp [hsp]⟩
      rw [decode_of_parsePrefixes_readU8 p 0x8B#8 _ _ pre.length
        (by unfold X86.Cursor.init; rw [hApp]; exact hPfx)
        (by simp only [X86.maxInstrLen]; omega)]
      have hDec1 : X86.decode1Byte p 0x8B#8 ⟨tail ++ [b0, b1, b2, b3], pre.length + 1⟩ =
          (do let (m, c1) ← X86.decodeModRM p ⟨tail ++ [b0, b1, b2, b3], pre.length + 1⟩
              pure (.mov p.gpOpSize (.reg (m.reg64 p)) (m.rmOp p false).toOperand, c1.pos)) := by
        rw [hPfxEq]; exact decode1Byte_8B_eq p.rex p.sawRex _
      rw [hDec1, decodeModRM_disp32_exact p (pre.length + 1) tail b0 b1 b2 b3 isRipRel
        (by simp only [X86.maxInstrLen]; omega) hSeg h67 hMod]
      cases hW : p.rexW <;>
        (rw [hSz, hW]
         dsimp only [bind, Option.bind, pure, X86.DecodedModRM.reg64, X86.DecodedModRM.rmOp,
           X86.RmOperand.toOperand, Disp32MemInfo.mkInstr, Disp32MemInfo.mkAddr]
         exact congrArg some (Prod.ext rfl (by simp only [List.length_append, List.length_cons]; omega)))
private theorem decode_disp32_8D_exact (p : X86.Prefixes) (pre tail : List (BitVec 8))
    (isRipRel : Bool) (info : Disp32MemInfo) (b0 b1 b2 b3 : BitVec 8)
    (hPreLen : pre.length ≤ 1) (hSeg : p.seg = .none) (hAmb : p.ambiguousSeg = false) (hAmbRep : p.ambiguousRep = false)
    (h66 : p.has66 = false) (h67 : p.has67 = false) (hLock : p.hasLock = false) (hRep : p.repPrefix = .none)
    (hPfx : X86.parsePrefixes ⟨pre ++ 0x8D#8 :: (tail ++ [b0, b1, b2, b3]), 0⟩ =
      (p, ⟨0x8D#8 :: (tail ++ [b0, b1, b2, b3]), pre.length⟩))
    (hM : (if isRipRel then none
           else match parseDisp32ModrmSib? p.rexX p.rexB false tail with
           | some (regBits, base?, index?) =>
               let dst := Reg64.ofRexBit p.rexR regBits
               if dst.toNat == Reg64.rsp.toNat then none
               else some { op := if p.rexW then .lea64 else .lea32, dstGpr := dst, base?, index?, ripRel := false }
           | none => none) = some info) :
    X86.decode ((pre ++ 0x8D#8 :: tail) ++ [b0, b1, b2, b3]) =
      some (info.mkInstr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64),
            (pre ++ 0x8D#8 :: tail).length + 4) ∧
    (∀ r, info.op ≠ .sseMovapsLoad → info.op ≠ .sseMovupsLoad → info.op ≠ .div32 → info.dstGpr = r → r ≠ .rsp) := by
  have hPfxEq : p = { rex := p.rex, sawRex := p.sawRex } := by
    cases p; simp only at hSeg hAmb hAmbRep h66 h67 hLock hRep; subst_vars; rfl
  have hSz : p.gpOpSize = if p.rexW then .Q64 else .D32 := by simp [X86.Prefixes.gpOpSize, h66]
  cases isRipRel with
  | true => simp at hM
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hM
      cases hMod : parseDisp32ModrmSib? p.rexX p.rexB false tail with
      | none => simp [hMod] at hM
      | some triple =>
          rcases triple with ⟨regBits, base?, index?⟩
          have hTLen := parseDisp32ModrmSib?_len_le hMod
          simp only [hMod] at hM
          split at hM <;> try contradiction
          rename_i hNotRsp
          injection hM with hInfo; subst hInfo
          have hApp : (pre ++ 0x8D#8 :: tail) ++ [b0, b1, b2, b3] =
              pre ++ 0x8D#8 :: (tail ++ [b0, b1, b2, b3]) := by simp
          refine ⟨?_, fun r _ _ _ hr => by subst hr; intro hsp; apply hNotRsp; dsimp only at hsp; simp [hsp]⟩
          rw [decode_of_parsePrefixes_readU8 p 0x8D#8 _ _ pre.length
            (by unfold X86.Cursor.init; rw [hApp]; exact hPfx)
            (by simp only [X86.maxInstrLen]; omega)]
          have hDec1 : X86.decode1Byte p 0x8D#8 ⟨tail ++ [b0, b1, b2, b3], pre.length + 1⟩ =
              (do let (m, c1) ← X86.decodeModRM p ⟨tail ++ [b0, b1, b2, b3], pre.length + 1⟩
                  match m.mem with
                  | some addr => pure (.lea p.gpOpSize (m.reg64 p) addr, c1.pos)
                  | none => none) := by rw [hPfxEq]; exact decode1Byte_8D_eq p.rex p.sawRex _
          rw [hDec1, decodeModRM_disp32_exact p (pre.length + 1) tail b0 b1 b2 b3 false
            (by simp only [X86.maxInstrLen]; omega) hSeg h67 hMod]
          cases hW : p.rexW <;>
            (rw [hSz, hW]
             dsimp only [bind, Option.bind, pure, X86.DecodedModRM.reg64,
               Disp32MemInfo.mkInstr, Disp32MemInfo.mkAddr]
             exact congrArg some (Prod.ext rfl (by simp only [List.length_append, List.length_cons]; omega)))
private theorem decode_disp32_63_exact (p : X86.Prefixes) (pre tail : List (BitVec 8))
    (isRipRel : Bool) (info : Disp32MemInfo) (b0 b1 b2 b3 : BitVec 8)
    (hPreLen : pre.length ≤ 1) (hSeg : p.seg = .none) (hAmb : p.ambiguousSeg = false) (hAmbRep : p.ambiguousRep = false)
    (h66 : p.has66 = false) (h67 : p.has67 = false) (hLock : p.hasLock = false) (hRep : p.repPrefix = .none)
    (hPfx : X86.parsePrefixes ⟨pre ++ 0x63#8 :: (tail ++ [b0, b1, b2, b3]), 0⟩ =
      (p, ⟨0x63#8 :: (tail ++ [b0, b1, b2, b3]), pre.length⟩))
    (hM : (if !p.rexW then none
           else match parseDisp32ModrmSib? p.rexX p.rexB isRipRel tail with
           | some (regBits, base?, index?) =>
               let dst := Reg64.ofRexBit p.rexR regBits
               if dst.toNat == Reg64.rsp.toNat then none
               else some { op := .movsxd64, dstGpr := dst, base?, index?, ripRel := isRipRel }
           | none => none) = some info) :
    X86.decode ((pre ++ 0x63#8 :: tail) ++ [b0, b1, b2, b3]) =
      some (info.mkInstr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64),
            (pre ++ 0x63#8 :: tail).length + 4) ∧
    (∀ r, info.op ≠ .sseMovapsLoad → info.op ≠ .sseMovupsLoad → info.op ≠ .div32 → info.dstGpr = r → r ≠ .rsp) := by
  have hPfxEq : p = { rex := p.rex, sawRex := p.sawRex } := by
    cases p; simp only at hSeg hAmb hAmbRep h66 h67 hLock hRep; subst_vars; rfl
  have hSz : p.gpOpSize = if p.rexW then .Q64 else .D32 := by simp [X86.Prefixes.gpOpSize, h66]
  cases hW : p.rexW with
  | false => simp [hW] at hM
  | true =>
      simp only [hW, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hM
      cases hMod : parseDisp32ModrmSib? p.rexX p.rexB isRipRel tail with
      | none => simp [hMod] at hM
      | some triple =>
          rcases triple with ⟨regBits, base?, index?⟩
          have hTLen := parseDisp32ModrmSib?_len_le hMod
          simp only [hMod] at hM
          split at hM <;> try contradiction
          rename_i hNotRsp
          injection hM with hInfo; subst hInfo
          have hApp : (pre ++ 0x63#8 :: tail) ++ [b0, b1, b2, b3] =
              pre ++ 0x63#8 :: (tail ++ [b0, b1, b2, b3]) := by simp
          refine ⟨?_, fun r _ _ _ hr => by subst hr; intro hsp; apply hNotRsp; dsimp only at hsp; simp [hsp]⟩
          rw [decode_of_parsePrefixes_readU8 p 0x63#8 _ _ pre.length
            (by unfold X86.Cursor.init; rw [hApp]; exact hPfx)
            (by simp only [X86.maxInstrLen]; omega)]
          have hDec1 : X86.decode1Byte p 0x63#8 ⟨tail ++ [b0, b1, b2, b3], pre.length + 1⟩ =
              (do let (m, c1) ← X86.decodeModRM p ⟨tail ++ [b0, b1, b2, b3], pre.length + 1⟩
                  pure (.movsxd p.gpOpSize (m.reg64 p) (m.rmOp p false), c1.pos)) := by
            rw [hPfxEq]; exact decode1Byte_63_eq p.rex p.sawRex _
          rw [hDec1, decodeModRM_disp32_exact p (pre.length + 1) tail b0 b1 b2 b3 isRipRel
            (by simp only [X86.maxInstrLen]; omega) hSeg h67 hMod]
          rw [hSz, hW]
          dsimp only [bind, Option.bind, pure, X86.DecodedModRM.reg64, X86.DecodedModRM.rmOp,
            Disp32MemInfo.mkInstr, Disp32MemInfo.mkAddr]
          exact congrArg some (Prod.ext rfl (by simp only [List.length_append, List.length_cons]; omega))
private theorem decode_disp32_F7_exact (p : X86.Prefixes) (pre tail : List (BitVec 8))
    (isRipRel : Bool) (info : Disp32MemInfo) (b0 b1 b2 b3 : BitVec 8)
    (hPreLen : pre.length ≤ 1) (hSeg : p.seg = .none) (hAmb : p.ambiguousSeg = false) (hAmbRep : p.ambiguousRep = false)
    (h66 : p.has66 = false) (h67 : p.has67 = false) (hLock : p.hasLock = false) (hRep : p.repPrefix = .none)
    (hPfx : X86.parsePrefixes ⟨pre ++ 0xF7#8 :: (tail ++ [b0, b1, b2, b3]), 0⟩ =
      (p, ⟨0xF7#8 :: (tail ++ [b0, b1, b2, b3]), pre.length⟩))
    (hM : (if p.rexW then none
           else match parseDisp32ModrmSib? p.rexX p.rexB isRipRel tail with
           | some (regBits, base?, index?) =>
               if regBits == 6#3 then some { op := .div32, base?, index?, ripRel := isRipRel }
               else none
           | none => none) = some info) :
    X86.decode ((pre ++ 0xF7#8 :: tail) ++ [b0, b1, b2, b3]) =
      some (info.mkInstr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64),
            (pre ++ 0xF7#8 :: tail).length + 4) ∧
    (∀ r, info.op ≠ .sseMovapsLoad → info.op ≠ .sseMovupsLoad → info.op ≠ .div32 → info.dstGpr = r → r ≠ .rsp) := by
  have hPfxEq : p = { rex := p.rex, sawRex := p.sawRex } := by
    cases p; simp only at hSeg hAmb hAmbRep h66 h67 hLock hRep; subst_vars; rfl
  have hSz : p.gpOpSize = if p.rexW then .Q64 else .D32 := by simp [X86.Prefixes.gpOpSize, h66]
  cases hW : p.rexW with
  | true => simp [hW] at hM
  | false =>
      simp only [hW, Bool.false_eq_true, ↓reduceIte] at hM
      cases hMod : parseDisp32ModrmSib? p.rexX p.rexB isRipRel tail with
      | none => simp [hMod] at hM
      | some triple =>
          rcases triple with ⟨regBits, base?, index?⟩
          have hTLen := parseDisp32ModrmSib?_len_le hMod
          simp only [hMod] at hM
          split at hM <;> try contradiction
          rename_i hReg6
          have hR6 : regBits = 6#3 := beq_iff_eq.mp hReg6
          subst hR6
          injection hM with hInfo; subst hInfo
          have hApp : (pre ++ 0xF7#8 :: tail) ++ [b0, b1, b2, b3] =
              pre ++ 0xF7#8 :: (tail ++ [b0, b1, b2, b3]) := by simp
          refine ⟨?_, fun _ _ _ hNe _ => absurd rfl hNe⟩
          rw [decode_of_parsePrefixes_readU8 p 0xF7#8 _ _ pre.length
            (by unfold X86.Cursor.init; rw [hApp]; exact hPfx)
            (by simp only [X86.maxInstrLen]; omega)]
          have hMod' := decodeModRM_disp32_exact p (pre.length + 1) tail b0 b1 b2 b3 isRipRel
            (by simp only [X86.maxInstrLen]; omega) hSeg h67 hMod
          rw [hPfxEq] at hMod' ⊢
          rw [decode1Byte_F7_div_eq p.rex p.sawRex _ hMod' rfl]
          rw [← hPfxEq, hSz, hW]
          dsimp only [X86.DecodedModRM.rmOp, Disp32MemInfo.mkInstr, Disp32MemInfo.mkAddr]
          exact congrArg some (Prod.ext rfl (by simp only [List.length_append, List.length_cons]; omega))
private theorem decode_disp32_body_exact (p : X86.Prefixes) (pre opTail : List (BitVec 8))
    (isRipRel : Bool) (info : Disp32MemInfo) (b0 b1 b2 b3 : BitVec 8)
    (hPreLen : pre.length ≤ 1) (hSeg : p.seg = .none) (hAmb : p.ambiguousSeg = false) (hAmbRep : p.ambiguousRep = false)
    (h66 : p.has66 = false) (h67 : p.has67 = false) (hLock : p.hasLock = false) (hRep : p.repPrefix = .none)
    (hPfx : ∀ op rest, (op = 0x8B#8 ∨ op = 0x8D#8 ∨ op = 0x63#8 ∨ op = 0xF7#8 ∨ op = 0x0F#8) →
      X86.parsePrefixes ⟨pre ++ op :: rest, 0⟩ = (p, ⟨op :: rest, pre.length⟩))
    (hM : parseDisp32MemBody? p.rexW p.rexR p.rexX p.rexB isRipRel opTail = some info) :
    X86.decode ((pre ++ opTail) ++ [b0, b1, b2, b3]) =
      some (info.mkInstr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64),
            (pre ++ opTail).length + 4) ∧
    (∀ r, info.op ≠ .sseMovapsLoad → info.op ≠ .sseMovupsLoad → info.op ≠ .div32 → info.dstGpr = r → r ≠ .rsp) := by
  cases opTail with
  | nil => simp [parseDisp32MemBody?] at hM
  | cons op1 tail =>
      unfold parseDisp32MemBody? at hM
      by_cases h8B : op1 = 0x8B#8
      · subst h8B; simp only [beq_self_eq_true, ↓reduceIte] at hM
        exact decode_disp32_8B_exact p pre tail isRipRel info b0 b1 b2 b3
          hPreLen hSeg hAmb hAmbRep h66 h67 hLock hRep (hPfx 0x8B#8 _ (Or.inl rfl)) hM
      · simp only [beq_eq_false_iff_ne.mpr h8B, Bool.false_eq_true, ↓reduceIte] at hM
        by_cases h8D : op1 = 0x8D#8
        · subst h8D; simp only [beq_self_eq_true, ↓reduceIte] at hM
          exact decode_disp32_8D_exact p pre tail isRipRel info b0 b1 b2 b3
            hPreLen hSeg hAmb hAmbRep h66 h67 hLock hRep (hPfx 0x8D#8 _ (Or.inr (Or.inl rfl))) hM
        · simp only [beq_eq_false_iff_ne.mpr h8D, Bool.false_eq_true, ↓reduceIte] at hM
          by_cases h63 : op1 = 0x63#8
          · subst h63; simp only [beq_self_eq_true, ↓reduceIte] at hM
            exact decode_disp32_63_exact p pre tail isRipRel info b0 b1 b2 b3
              hPreLen hSeg hAmb hAmbRep h66 h67 hLock hRep (hPfx 0x63#8 _ (Or.inr (Or.inr (Or.inl rfl)))) hM
          · simp only [beq_eq_false_iff_ne.mpr h63, Bool.false_eq_true, ↓reduceIte] at hM
            by_cases hF7 : op1 = 0xF7#8
            · subst hF7; simp only [beq_self_eq_true, ↓reduceIte] at hM
              exact decode_disp32_F7_exact p pre tail isRipRel info b0 b1 b2 b3
                hPreLen hSeg hAmb hAmbRep h66 h67 hLock hRep (hPfx 0xF7#8 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hM
            · simp only [beq_eq_false_iff_ne.mpr hF7, Bool.false_eq_true, ↓reduceIte] at hM
              by_cases h0F : op1 = 0x0F#8
              · subst h0F; simp only [beq_self_eq_true, ↓reduceIte] at hM
                cases tail with
                | nil => cases hM
                | cons op2 tail2 =>
                    exact decode_disp32_0F_exact p pre op2 tail2 isRipRel info b0 b1 b2 b3
                      hPreLen hSeg hAmb hAmbRep h66 h67 hLock hRep
                      (hPfx 0x0F#8 _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) hM
              · simp [beq_eq_false_iff_ne.mpr h0F] at hM
private theorem decode_disp32_mem_exact (pfxBytes : List (BitVec 8)) (isRipRel : Bool)
    {info : Disp32MemInfo}
    (hParse : parseDisp32MemPfx? pfxBytes isRipRel = some info)
    (b0 b1 b2 b3 : BitVec 8) :
    X86.decode (pfxBytes ++ [b0, b1, b2, b3]) =
      some (info.mkInstr ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64),
            pfxBytes.length + 4) ∧
    (∀ r, info.op ≠ .sseMovapsLoad → info.op ≠ .sseMovupsLoad → info.op ≠ .div32 → info.dstGpr = r → r ≠ .rsp) := by
  unfold parseDisp32MemPfx? at hParse
  cases pfxBytes with
  | nil => cases hParse
  | cons b0' bs' =>
      by_cases hRex : (b0' &&& 0xF0#8) = 0x40#8
      · simp only [beq_iff_eq.mpr hRex, ↓reduceIte] at hParse
        have hRexW : ({ rex := some b0', sawRex := true } : X86.Prefixes).rexW = ((b0' &&& 0x08#8) != 0#8) := rfl
        have hRexR : ({ rex := some b0', sawRex := true } : X86.Prefixes).rexR = ((b0' &&& 0x04#8) != 0#8) := rfl
        have hRexX : ({ rex := some b0', sawRex := true } : X86.Prefixes).rexX = ((b0' &&& 0x02#8) != 0#8) := rfl
        have hRexB : ({ rex := some b0', sawRex := true } : X86.Prefixes).rexB = ((b0' &&& 0x01#8) != 0#8) := rfl
        have hBitAnd : ∀ (x : BitVec 8) (k : Nat), k < 8 →
            x.getLsbD k = ((x &&& (1#8 <<< k)) != 0#8) := fun x k hk => by
          by_cases hbit : x.getLsbD k = true
          · rw [hbit]; symm; simp only [bne_iff_ne, ne_eq]
            intro heq
            have h0 := congrArg (fun v => v.getLsbD k) heq
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
              hk, hbit, Nat.lt_irrefl, Nat.sub_self, BitVec.getLsbD_one, decide_false, Bool.not_false,
              decide_true, Bool.true_and] at h0
            exact Bool.noConfusion h0
          · have hbf : x.getLsbD k = false := Bool.eq_false_iff.mpr hbit
            rw [hbf]; symm; simp only [bne_eq_false_iff_eq]
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
            by_cases hik : i = k
            · subst hik; simp [hbf]
            · by_cases hge : k ≤ i
              · have hne0 : i - k ≠ 0 := by omega
                simp [BitVec.getLsbD_one, hne0]
              · simp [hge]
        have hRW' : b0'.getLsbD 3 = ((b0' &&& 0x08#8) != 0#8) := hBitAnd b0' 3 (by decide)
        have hRR' : b0'.getLsbD 2 = ((b0' &&& 0x04#8) != 0#8) := hBitAnd b0' 2 (by decide)
        have hRX' : b0'.getLsbD 1 = ((b0' &&& 0x02#8) != 0#8) := hBitAnd b0' 1 (by decide)
        have hRB' : b0'.getLsbD 0 = ((b0' &&& 0x01#8) != 0#8) := hBitAnd b0' 0 (by decide)
        rw [hRW', hRR', hRX', hRB', ← hRexW, ← hRexR, ← hRexX, ← hRexB] at hParse
        exact decode_disp32_body_exact { rex := some b0', sawRex := true } [b0'] bs' isRipRel info b0 b1 b2 b3
          (by simp) rfl rfl rfl rfl rfl rfl rfl
          (fun op rest hop => parsePrefixes_rex_of_op b0' op rest hRex hop) hParse
      · simp only [beq_eq_false_iff_ne.mpr hRex, Bool.false_eq_true, ↓reduceIte] at hParse
        exact decode_disp32_body_exact {} [] (b0' :: bs') isRipRel info b0 b1 b2 b3
          (by simp) rfl rfl rfl rfl rfl rfl rfl
          (fun op rest hop => parsePrefixes_none_of_op op rest hop) hParse
public theorem parseDisp32MemPfx?_ripRel {pfx : List (BitVec 8)} {isRipRel : Bool}
    {info : Disp32MemInfo}
    (h : parseDisp32MemPfx? pfx isRipRel = some info) : info.ripRel = isRipRel := by
  have h0F : ∀ rexW rexR rexX rexB op2 tail,
      parseDisp32Mem0F? rexW rexR rexX rexB isRipRel op2 tail = some info → info.ripRel = isRipRel := by
    intro rexW rexR rexX rexB op2 tail h0
    unfold parseDisp32Mem0F? at h0
    cases hMod : parseDisp32ModrmSib? rexX rexB isRipRel tail with
    | none => simp [hMod] at h0
    | some triple =>
        rcases triple with ⟨regBits, base?, index?⟩
        simp only [hMod] at h0
        repeat (first | contradiction | (split at h0) | (simp only [Option.some.injEq] at h0; subst h0; rfl))
  have hBody : ∀ rexW rexR rexX rexB rest,
      parseDisp32MemBody? rexW rexR rexX rexB isRipRel rest = some info → info.ripRel = isRipRel := by
    intro rexW rexR rexX rexB rest hb
    cases rest with
    | nil => cases hb
    | cons op1 tail =>
        unfold parseDisp32MemBody? at hb
        dsimp only at hb
        repeat (first | contradiction | (exact h0F _ _ _ _ _ _ hb) | (dsimp only at hb; split at hb) | (split at hb) | (simp only [Option.some.injEq] at hb; subst hb; simp_all))
  unfold parseDisp32MemPfx? at h
  cases pfx with
  | nil => cases h
  | cons b0 bs =>
      by_cases hR : ((b0 &&& 0xF0#8) == 0x40#8) = true
      · simp only [hR, ↓reduceIte] at h; exact hBody _ _ _ _ _ h
      · simp only [hR, Bool.false_eq_true, ↓reduceIte] at h; exact hBody _ _ _ _ _ h
private theorem certRelocSpanStart_le_offset (bytes : List (BitVec 8)) (r : RelocSite) :
    certRelocSpanStart bytes r ≤ r.offset := by
  unfold certRelocSpanStart relocSpanStart
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega
private theorem codeAtomRealizesBytes_got7_byteM3
    {atom : CodeAtom} {pl : LinkPlacement} {linkedBytes : List (BitVec 8)}
    {pos : Nat} {a s : List (BitVec 8)} {rs : List RelocSite}
    (haEq : a = atom.bytes.drop pos) (hsEq : s = linkedBytes.drop pos)
    (h : X86.ObjLink.codeAtomRealizesBytes pl (pl.atomAddr atom.id) pos a s rs = true)
    {r : RelocSite} (hr : r ∈ rs) (hgot : r.kind.isGotPcRel = true)
    (hge3 : 3 ≤ r.offset)
    (hFF : atom.bytes.getD (r.offset - 2) 0#8 = 0xFF#8)
    (hPos : pos ≤ r.offset - 3)
    (hOut : ∀ r' ∈ rs, r.offset - 3 < certRelocSpanStart atom.bytes r' ∨ relocSpanEnd r' ≤ r.offset - 3) :
    linkedBytes.getD (r.offset - 3) 0#8 = atom.bytes.getD (r.offset - 3) 0#8 := by
  have hNotTls : notTlsPaired rs r := by
    intro r1 hr1
    refine ⟨fun hGd hOff => ?_, fun hLd => ⟨fun hOff => ?_, fun hOff => ?_⟩⟩
    all_goals
      rcases hOut r1 hr1 with hLt | hEnd
      · have hS := certRelocSpanStart_le_offset atom.bytes r1; omega
      · first
        | (simp [relocSpanEnd, hGd, X86.Obj.RelocKind.isGotPcRel] at hEnd; omega)
        | (simp [relocSpanEnd, hLd, X86.Obj.RelocKind.isGotPcRel] at hEnd; omega)
  have hStepPos : ∀ r0 ∈ rs, ∀ posNext, r0 ≠ r → posNext ≤ r.offset →
      posNext ≤ relocSpanEnd r0 → r0.offset + 4 ≤ posNext → posNext ≤ r.offset - 3 := by
    intro r0 hr0 posNext _ hLe hEnd h4
    have hLe0 := certRelocSpanStart_le_offset atom.bytes r0
    rcases hOut r0 hr0 with hLt | hE <;> omega
  rcases codeAtomRealizesBytes_at_reloc (margin := 3) haEq hsEq h hr hNotTls hPos hStepPos with
    ⟨pos', rest', hPos', hSt⟩
  match hSt with
  | .got7 _ hge3' a0 a1 a2 _ _ _ _ _ s0 s1 s2 _ _ _ s6 _ ha hs hchk _ =>
      rw [List.drop_drop, show pos' + ((r.offset - 3) - pos') = r.offset - 3 by omega] at ha hs
      have ha0 : a0 = atom.bytes.getD (r.offset - 3) 0#8 := by
        simpa [List.getD, List.getElem?_drop] using congrArg (fun l => l.getD 0 0#8) ha
      have hs0 : s0 = linkedBytes.getD (r.offset - 3) 0#8 := by
        simpa [List.getD, List.getElem?_drop] using congrArg (fun l => l.getD 0 0#8) hs
      have ha1 : a1 = 0xFF#8 := by
        have h1 := congrArg (fun l => l.getD 1 0#8) ha
        simp only [List.getD, List.getElem?_drop, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, show r.offset - 3 + 1 = r.offset - 2 by omega] at h1
        simp only [List.getD] at hFF; rw [h1, hFF]
      rw [ha1] at hchk; unfold X86.ObjLink.checkGotWindow7 at hchk
      have hS0EqA0 : s0 = a0 := by
        cases hD : X86.ObjLink.detectGotRelaxBytes 0xFF#8 a2 s1 s2 s6 (some a0) (some s0) with
        | none => rw [hD] at hchk; simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.1.1.1.1
        | some rk =>
            rw [hD] at hchk
            cases rk with
            | movToImm32 b =>
                cases b with
                | true =>
                    exfalso; unfold X86.ObjLink.detectGotRelaxBytes at hD
                    simp only [show (0xFF#8 == 0x8B#8) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hD
                    split at hD
                    · split at hD <;> try cases hD
                      split at hD <;> cases hD
                    · split at hD
                      · split at hD <;> try cases hD
                        split at hD <;> cases hD
                      · cases hD
                | false => simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.1
            | _ => simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.1
      rw [← hs0, ← ha0, hS0EqA0]
  | .got6 _ hge2' .. => omega
  | .got4 _ _ hgt .. => omega
  | .tlsgd hG .. => simp [hG, X86.Obj.RelocKind.isGotPcRel] at hgot
  | .tlsld12 hL .. | .tlsld13 hL .. => simp [hL, X86.Obj.RelocKind.isGotPcRel] at hgot
  | .direct hNG .. => rw [hNG] at hgot; cases hgot
public theorem codeAt_of_checkInsnSlice {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice atom pl linkedBytes = true)
    {off : Nat} {bs : List (BitVec 8)}
    (hSlice : checkInsnSlice atom off bs = true) :
    1 ≤ bs.length ∧ bs.length ≤ 15 ∧
    (X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) bs) := by
  simp only [checkInsnSlice, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hSlice
  rcases hSlice with ⟨⟨⟨⟨hpos, hle15⟩, hlen⟩, hno⟩, hbs⟩
  refine ⟨hpos, hle15, ?_⟩
  rw [← hbs]
  have ⟨hEqLen, _, hva⟩ := codeAtomRealizesSlice_bounds hReal
  have hSliceEq : (linkedBytes.drop off).take bs.length = (atom.bytes.drop off).take bs.length := by
    apply List.ext_getElem
    · simp [hEqLen]
    · intro j hj1 hj2
      have hjLen : j < bs.length := by simp at hj1; omega
      have hjBound : off + j < atom.bytes.length := by simp at hj2; omega
      have hOutI : ∀ r ∈ atom.relocs, off + j < certRelocSpanStart atom.bytes r ∨ relocSpanEnd r ≤ off + j := by
        intro r hr
        have hall := List.all_eq_true.mp hno r hr
        simp only [decide_eq_true_eq] at hall
        omega
      have hbyte : linkedBytes.getD (off + j) 0#8 = atom.bytes.getD (off + j) 0#8 := by
        by_cases hOutStd : byteOutsideRelocs atom.relocs (off + j)
        · exact codeAtomRealizesSlice_byte_outside hReal hOutStd
        · simp only [byteOutsideRelocs, Classical.not_forall, not_or, Nat.not_lt, Nat.not_le] at hOutStd
          rcases hOutStd with ⟨r, hrMem, hGeStart, hLtEnd⟩
          have hOutR := hOutI r hrMem
          have hLtCert : off + j < certRelocSpanStart atom.bytes r := by omega
          unfold certRelocSpanStart at hLtCert
          split at hLtCert
          · rename_i hCond
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
            rcases hCond with ⟨⟨hGot, hGe2⟩, hFF⟩
            simp only [relocSpanStart, hGot, ↓reduceIte] at hGeStart
            have hGe3 : 3 ≤ r.offset := by omega
            have hOffEq : off + j = r.offset - 3 := by omega
            rw [hOffEq]
            have hSortedMem : r ∈ X86.ObjLink.sortRelocsByOffset atom.relocs :=
              (mem_sortRelocsByOffset_iff atom.relocs r).mpr hrMem
            have hOutSorted : ∀ r' ∈ X86.ObjLink.sortRelocsByOffset atom.relocs,
                r.offset - 3 < certRelocSpanStart atom.bytes r' ∨ relocSpanEnd r' ≤ r.offset - 3 :=
              fun r' hr' => hOffEq ▸ hOutI r' ((mem_sortRelocsByOffset_iff atom.relocs r').mp hr')
            have hBytes : X86.ObjLink.codeAtomRealizesBytes pl (pl.atomAddr atom.id) 0
                atom.bytes linkedBytes (X86.ObjLink.sortRelocsByOffset atom.relocs) = true := by
              unfold codeAtomRealizesSlice at hReal
              simp only [Bool.and_eq_true] at hReal
              exact hReal.2
            exact codeAtomRealizesBytes_got7_byteM3 rfl rfl hBytes
              hSortedMem hGot hGe3 hFF (Nat.zero_le _) hOutSorted
          · omega
      have hjBoundL : off + j < linkedBytes.length := by omega
      simp only [List.getD, List.getElem?_eq_getElem hjBoundL, List.getElem?_eq_getElem hjBound,
        Option.getD_some] at hbyte
      simpa [List.getElem_take, List.getElem_drop] using hbyte
  rw [← hSliceEq]
  exact codeAt_subslice (by omega) (by have := (pl.atomAddr atom.id).isLt; omega)

/-- Extract the 5 linked bytes and exact resolved displacement for a non-GOT `X86CalleeSite`. -/
public theorem codeAt_of_calleeSite {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice atom pl linkedBytes = true)
    (hBound : linkedBytes.length ≤ 2 ^ 64)
    {c : X86CalleeSite} (hc : checkCalleeSite atom c = true) (hNotGot : c.isGot = false)
    (hDef : pl.isUndefWeakTarget c.target = false) :
    ∃ (bs : List (BitVec 8)) (disp : BitVec 64),
      bs.length = 5 ∧
      X86.decode bs = some (if c.isTail then .jmpRel disp else .callRel disp, 5) ∧
      (pl.atomAddr atom.id + BitVec.ofNat 64 c.insnOff) + BitVec.ofNat 64 5 + disp =
        pl.targetBase c.target + BitVec.ofInt 64 (c.addend + ((c.nextOff : Int) - (c.relocOff : Int))) ∧
      (X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 c.insnOff) bs) := by
  simp only [checkCalleeSite, hNotGot, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨hRelOff, hNextOff⟩, hNextLe⟩, hNoRel0⟩, hOpByte⟩, _⟩, hAnyOrLocal⟩
  have hLenEq : linkedBytes.length = atom.bytes.length := (codeAtomRealizesSlice_bounds hReal).1
  have hSub5 : c.insnOff + 5 ≤ linkedBytes.length := by omega
  have hTakeLen : ((linkedBytes.drop c.insnOff).take 5).length = 5 := take_eq_list_of_len hSub5
  cases hBs : (linkedBytes.drop c.insnOff).take 5 with
  | nil => simp [hBs] at hTakeLen
  | cons x0 r1 =>
    cases r1 with
    | nil => simp [hBs] at hTakeLen
    | cons x1 r2 =>
      cases r2 with
      | nil => simp [hBs] at hTakeLen
      | cons x2 r3 =>
        cases r3 with
        | nil => simp [hBs] at hTakeLen
        | cons x3 r4 =>
          cases r4 with
          | nil => simp [hBs] at hTakeLen
          | cons x4 r5 =>
            cases r5 with
            | cons _ _ => simp [hBs] at hTakeLen
            | nil =>
              have hByte0 : x0 = (if c.isTail then 0xE9#8 else 0xE8#8) := by
                have hEq1 := codeAtomRealizesSlice_slice_eq_of_bool hReal hNoRel0
                have hT1 : (linkedBytes.drop c.insnOff).take 1 = [x0] := by
                  have := congrArg (List.take 1) hBs
                  simpa [List.take_take] using this
                have hA1 : (atom.bytes.drop c.insnOff).take 1 = [atom.bytes.getD c.insnOff 0#8] :=
                  take_one_drop_getD (by omega)
                rw [hT1, hA1] at hEq1
                injection hEq1 with h0
                rw [h0, hOpByte]
              have hTake4 : (linkedBytes.drop (c.insnOff + 1)).take 4 = [x1, x2, x3, x4] := by
                have := congrArg (List.drop 1) hBs
                simpa [List.drop_take, List.drop_drop, Nat.add_comm] using this
              have hAddPc : (pl.atomAddr atom.id + BitVec.ofNat 64 c.insnOff) + BitVec.ofNat 64 5 =
                  pl.atomAddr atom.id + BitVec.ofNat 64 c.nextOff := by
                rw [hNextOff, BitVec.add_assoc, ← BitVec.ofNat_add]
              have hTarget :
                  (pl.atomAddr atom.id + BitVec.ofNat 64 c.insnOff) + BitVec.ofNat 64 5 +
                    (X86.Obj.word32OfBytesLE [x1, x2, x3, x4] 0).signExtend 64 =
                  pl.targetBase c.target + BitVec.ofInt 64 (c.addend + ((c.nextOff : Int) - (c.relocOff : Int))) := by
                rcases hAnyOrLocal with hAny | ⟨⟨⟨hNotTail, hNoRel5⟩, hTgtSelf⟩, hDispEq⟩
                · rcases List.any_eq_true.mp hAny with ⟨r, hrMem, hrCond⟩
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrCond
                  rcases hrCond with ⟨⟨⟨⟨hrOff, hrKind⟩, hrTgt⟩, hrAdd⟩, hrNotTls⟩
                  have hDispW : X86.Obj.word32OfBytesLE linkedBytes r.offset =
                      X86.Obj.word32OfBytesLE [x1, x2, x3, x4] 0 := by
                    rw [hrOff, hRelOff]
                    exact word32OfBytesLE_cons4 linkedBytes (c.insnOff + 1) hTake4
                  have hT := codeAtomRealizesSlice_pc32_plt32_targetBase hReal hrMem
                    (hrKind.elim (fun h => Or.inr h) (fun h => Or.inl h))
                    (notTlsPairedBool_sound hrNotTls) (hrTgt ▸ hDef) c.nextOff
                  rw [hDispW, hrTgt, hrAdd, hrOff] at hT
                  rw [hAddPc]; exact hT
                · have hEq5 := codeAtomRealizesSlice_slice_eq_of_bool hReal hNoRel5
                  rw [hBs] at hEq5
                  have hTake4A : (atom.bytes.drop (c.insnOff + 1)).take 4 = [x1, x2, x3, x4] := by
                    have := congrArg (List.drop 1) hEq5.symm
                    simpa [List.drop_take, List.drop_drop, Nat.add_comm] using this
                  have hDispW : X86.Obj.word32OfBytesLE atom.bytes c.relocOff =
                      X86.Obj.word32OfBytesLE [x1, x2, x3, x4] 0 := by
                    rw [hRelOff]
                    exact word32OfBytesLE_cons4 atom.bytes (c.insnOff + 1) hTake4A
                  rw [hDispW] at hDispEq
                  rw [hAddPc, BitVec.add_assoc, hDispEq, hTgtSelf]
                  simp only [AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]
                  congr 1; congr 1; omega
              refine ⟨[x0, x1, x2, x3, x4], (X86.Obj.word32OfBytesLE [x1, x2, x3, x4] 0).signExtend 64,
                rfl, ?_, hTarget, ?_⟩
              · rw [hByte0]
                cases c.isTail
                · exact decode_callRel_bytes x1 x2 x3 x4
                · exact decode_jmpRel_bytes x1 x2 x3 x4
              · rw [← hBs]
                exact codeAt_subslice hSub5 hBound

public inductive GotCallLinked (atom : CodeAtom) (pl : LinkPlacement)
    (linkedBytes : List (BitVec 8)) (c : X86CalleeSite) : Prop where
  | unrelaxed (bs : List (BitVec 8)) (disp : BitVec 64)
      (hlen : bs.length = 6)
      (hdec : X86.decode bs = some (.callInd (.mem
        { seg := .none, base := none, index := none, disp := disp,
          ripRel := true, addr32 := false }), 6))
      (hgot : (pl.atomAddr atom.id + BitVec.ofNat 64 c.insnOff) + 6#64 + disp =
        pl.gotSlot c.target)
      (hcode : X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 c.insnOff) bs)
  | relaxedAddr32 (bs : List (BitVec 8)) (disp : BitVec 64)
      (hlen : bs.length = 6)
      (hdec : X86.decode bs = some (.callRel disp, 6))
      (htgt : (pl.atomAddr atom.id + BitVec.ofNat 64 c.insnOff) + 6#64 + disp =
        pl.targetBase c.target)
      (hcode : X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 c.insnOff) bs)
  | relaxedCallNop (bsCall : List (BitVec 8)) (disp : BitVec 64)
      (hlen : bsCall.length = 5)
      (hdecCall : X86.decode bsCall = some (.callRel disp, 5))
      (hdecNop : X86.decode [0x90#8] = some (.nop, 1))
      (htgt : (pl.atomAddr atom.id + BitVec.ofNat 64 c.insnOff) + 5#64 + disp =
        pl.targetBase c.target)
      (hcodeCall : X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 c.insnOff) bsCall)
      (hcodeNop : X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 c.insnOff + 5#64) [0x90#8])

/-- Extract the 6 linked bytes and linker realization outcome for a `GOTPCREL*` `X86CalleeSite`. -/
public theorem codeAt_of_gotCalleeSite {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice atom pl linkedBytes = true)
    (hBound : linkedBytes.length ≤ 2 ^ 64)
    {c : X86CalleeSite} (hc : checkCalleeSite atom c = true) (hGot : c.isGot = true)
    (hDef : pl.isUndefWeakTarget c.target = false) :
    c.isTail = false ∧
    c.nextOff = c.insnOff + 6 ∧
    c.addend + ((c.nextOff : Int) - (c.relocOff : Int)) = 0 ∧
    GotCallLinked atom pl linkedBytes c := by
  simp only [checkCalleeSite, hGot, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hNotTail, hRelOff⟩, hNextOff⟩, hAddM4⟩, hNextLe⟩, hFF⟩, h15⟩, hDisjAll⟩, _⟩, hAny⟩
  rcases List.any_eq_true.mp hAny with ⟨r, hrMem, hrCond⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hrCond
  rcases hrCond with ⟨⟨⟨⟨hrOff, hrGot⟩, hrTgt⟩, hrAdd⟩, hrNotTls⟩
  have hLenEq : linkedBytes.length = atom.bytes.length := (codeAtomRealizesSlice_bounds hReal).1
  have hSub6 : c.insnOff + 6 ≤ linkedBytes.length := by omega
  have hSub5 : c.insnOff + 5 ≤ linkedBytes.length := by omega
  have hSub2 : r.offset - 2 = c.insnOff := by omega
  have hDisj : ∀ r' ∈ atom.relocs,
      r'.offset = r.offset ∨ relocSpanEnd r' ≤ r.offset - 2 ∨ r.offset + 4 ≤ relocSpanStart r' := by
    intro r' hr'
    have h1 := List.all_eq_true.mp hDisjAll r' hr'
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    rcases h1 with h1 | h1 | h1
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have hRes := codeAtomRealizesSlice_gotCall hReal hrMem hrGot (by omega)
    (by rw [hSub2]; exact hFF) (by rw [show r.offset - 1 = c.insnOff + 1 by omega]; exact h15)
    hDisj (notTlsPairedBool_sound hrNotTls)
  have hBaseTarget : pl.codeTargetBase r.target = pl.targetBase c.target := by
    rw [hrTgt]; simp [LinkPlacement.codeTargetBase, hDef]
  refine ⟨hNotTail, hNextOff, by omega, ?_⟩
  cases hRes with
  | unrelaxed b0 b1 b2 b3 htake hrng hw =>
      rw [hSub2] at htake
      have hCode6 : X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
          X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 c.insnOff) [0xFF#8, 0x15#8, b0, b1, b2, b3] := by
        rw [← htake]; exact codeAt_subslice hSub6 hBound
      have hGotEq : (pl.atomAddr atom.id + BitVec.ofNat 64 c.insnOff) + 6#64 +
          (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = pl.gotSlot c.target := by
        have hPc := pcRel_target_eq (k := r.kind) (Or.inr (Or.inr hrGot))
          (base := pl.atomAddr atom.id) (target := pl.gotSlot r.target)
          (relocOff := r.offset) (nextOff := c.nextOff) (addend := r.addend) hrng
        rw [← hw, hrTgt, hrAdd, hrOff, hAddM4, hNextOff, hRelOff] at hPc
        have hAdd0 : (-4 : Int) + ((c.insnOff + 6 : Nat) - (c.insnOff + 2 : Nat)) = 0 := by omega
        rw [hAdd0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hPc
        simpa [BitVec.add_assoc, BitVec.ofNat_add] using hPc
      exact .unrelaxed [0xFF#8, 0x15#8, b0, b1, b2, b3]
        ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
        rfl (decode_callGotInd_bytes b0 b1 b2 b3) hGotEq hCode6
  | callAddr32 b0 b1 b2 b3 htake hrng hw =>
      rw [hSub2] at htake
      have hCode6 : X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
          X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 c.insnOff) [0x67#8, 0xE8#8, b0, b1, b2, b3] := by
        rw [← htake]; exact codeAt_subslice hSub6 hBound
      have hTgtEq : (pl.atomAddr atom.id + BitVec.ofNat 64 c.insnOff) + 6#64 +
          (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = pl.targetBase c.target := by
        have hPc := pcRel_target_eq (k := .pc32) (Or.inl rfl)
          (base := pl.atomAddr atom.id) (target := pl.codeTargetBase r.target)
          (relocOff := r.offset) (nextOff := c.nextOff) (addend := r.addend) hrng
        rw [← hw, hBaseTarget, hrAdd, hrOff, hAddM4, hNextOff, hRelOff] at hPc
        have hAdd0 : (-4 : Int) + ((c.insnOff + 6 : Nat) - (c.insnOff + 2 : Nat)) = 0 := by omega
        rw [hAdd0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hPc
        simpa [BitVec.add_assoc, BitVec.ofNat_add] using hPc
      exact .relaxedAddr32 [0x67#8, 0xE8#8, b0, b1, b2, b3]
        ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
        rfl (decode_callAddr32_bytes b0 b1 b2 b3) hTgtEq hCode6
  | callNop b0 b1 b2 b3 htake hrng hw =>
      rw [hSub2] at htake
      have hTake5 : (linkedBytes.drop c.insnOff).take 5 = [0xE8#8, b0, b1, b2, b3] := by
        have := congrArg (List.take 5) htake
        simpa [List.take_take] using this
      have hTake1 : (linkedBytes.drop (c.insnOff + 5)).take 1 = [0x90#8] := by
        have := congrArg (List.drop 5) htake
        simpa [List.drop_take, List.drop_drop, Nat.add_comm] using this
      have hCodeCall : X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
          X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 c.insnOff) [0xE8#8, b0, b1, b2, b3] := by
        rw [← hTake5]; exact codeAt_subslice hSub5 hBound
      have hCodeNop : X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
          X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 c.insnOff + 5#64) [0x90#8] := by
        have hA : pl.atomAddr atom.id + BitVec.ofNat 64 c.insnOff + 5#64 =
            pl.atomAddr atom.id + BitVec.ofNat 64 (c.insnOff + 5) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [hA, ← hTake1]
        exact codeAt_subslice (by omega) hBound
      have hTgtEq : (pl.atomAddr atom.id + BitVec.ofNat 64 c.insnOff) + 5#64 +
          (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = pl.targetBase c.target := by
        have hPc := pcRel_target_eq (k := .pc32) (Or.inl rfl)
          (base := pl.atomAddr atom.id) (target := pl.codeTargetBase r.target)
          (relocOff := r.offset) (nextOff := c.insnOff + 5) (addend := r.addend + 1) hrng
        rw [← hw, hBaseTarget, hrAdd, hrOff, hAddM4, hRelOff] at hPc
        have hAdd0 : (-4 + 1 : Int) + ((c.insnOff + 5 : Nat) - (c.insnOff + 2 : Nat)) = 0 := by omega
        rw [hAdd0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hPc
        simpa [BitVec.add_assoc, BitVec.ofNat_add] using hPc
      exact .relaxedCallNop [0xE8#8, b0, b1, b2, b3]
        ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
        rfl (decode_callRel_bytes b0 b1 b2 b3) decode_nop1_byte hTgtEq hCodeCall hCodeNop

/-- Extract the 7 linked bytes and exact resolved RIP-relative address for a PC32 `X86DataRefSite`. -/
public theorem codeAt_of_pc32DataRef {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice atom pl linkedBytes = true)
    (hBound : linkedBytes.length ≤ 2 ^ 64)
    {d : X86DataRefSite} (hd : checkDataRefSite atom d = true)
    (hKind : d.kind = .pc32Lea) (hNotGot : d.isGot = false)
    (hDef : pl.isUndefWeakTarget d.target = false)
    {dst : Reg64}
    (hDst : ripRelDst? (atom.bytes.getD d.insnOff 0#8) (atom.bytes.getD (d.insnOff + 2) 0#8) = some dst) :
    ∃ (bs : List (BitVec 8)) (disp : BitVec 64),
      bs.length = 7 ∧
      dst ≠ .rsp ∧
      X86.decode bs = some (.lea .Q64 dst
        { seg := X86.SegReg.none, base := none, index := none,
          disp := disp, ripRel := true, addr32 := false }, 7) ∧
      (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) + BitVec.ofNat 64 7 + disp =
        pl.targetBase d.target + BitVec.ofInt 64 d.effAddend ∧
      (X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) bs) := by
  simp only [X86DataRefSite.effAddend, hKind]
  simp only [checkDataRefSite, hKind, hNotGot, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hd
  rcases hd with ⟨⟨⟨⟨hRelOff, hNextOff⟩, hNextLe⟩, _⟩, ⟨⟨hNoRel3, hOp8D⟩, hAny⟩⟩
  rcases List.any_eq_true.mp hAny with ⟨r, hrMem, hrCond⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrCond
  rcases hrCond with ⟨⟨⟨⟨hrOff, hrKind⟩, hrTgt⟩, hrAdd⟩, hrNotTls⟩
  have hLenEq : linkedBytes.length = atom.bytes.length := (codeAtomRealizesSlice_bounds hReal).1
  have hSub7 : d.insnOff + 7 ≤ linkedBytes.length := by omega
  have hTakeLen : ((linkedBytes.drop d.insnOff).take 7).length = 7 := take_eq_list_of_len hSub7
  cases hBs : (linkedBytes.drop d.insnOff).take 7 with
  | nil => simp [hBs] at hTakeLen
  | cons x0 r1 => cases r1 with
  | nil => simp [hBs] at hTakeLen
  | cons x1 r2 => cases r2 with
  | nil => simp [hBs] at hTakeLen
  | cons x2 r3 => cases r3 with
  | nil => simp [hBs] at hTakeLen
  | cons x3 r4 => cases r4 with
  | nil => simp [hBs] at hTakeLen
  | cons x4 r5 => cases r5 with
  | nil => simp [hBs] at hTakeLen
  | cons x5 r6 => cases r6 with
  | nil => simp [hBs] at hTakeLen
  | cons x6 r7 => cases r7 with
  | cons _ _ => simp [hBs] at hTakeLen
  | nil =>
      have hEq3 := codeAtomRealizesSlice_slice_eq_of_bool hReal hNoRel3
      have hT3 : (linkedBytes.drop d.insnOff).take 3 = [x0, x1, x2] := by
        have := congrArg (List.take 3) hBs
        simpa [List.take_take] using this
      have hGetA : ∀ k, k < 3 →
          ([x0, x1, x2] : List (BitVec 8)).getD k 0#8 = atom.bytes.getD (d.insnOff + k) 0#8 := by
        intro k hk
        rw [← hT3, hEq3]
        simp [List.getD, List.getElem?_drop, hk]
      have hx0 : x0 = atom.bytes.getD d.insnOff 0#8 := by
        have h0 := hGetA 0 (by decide)
        simpa [Nat.add_zero] using h0
      have hx1 : x1 = 0x8D#8 := by
        have h1 := hGetA 1 (by decide)
        change x1 = atom.bytes.getD (d.insnOff + 1) 0#8 at h1
        rw [h1, hOp8D]
      have hx2 : x2 = atom.bytes.getD (d.insnOff + 2) 0#8 := by
        have h2 := hGetA 2 (by decide)
        exact h2
      have hTake4 : (linkedBytes.drop (d.insnOff + 3)).take 4 = [x3, x4, x5, x6] := by
        have := congrArg (List.drop 3) hBs
        simpa [List.drop_take, List.drop_drop, Nat.add_comm] using this
      have hDispW : X86.Obj.word32OfBytesLE linkedBytes r.offset =
          X86.Obj.word32OfBytesLE [x3, x4, x5, x6] 0 := by
        rw [hrOff, hRelOff]
        exact word32OfBytesLE_cons4 linkedBytes (d.insnOff + 3) hTake4
      have hTarget := codeAtomRealizesSlice_pc32_plt32_targetBase hReal hrMem hrKind
        (notTlsPairedBool_sound hrNotTls) (hrTgt ▸ hDef) d.nextOff
      rw [hDispW, hrTgt, hrAdd, hrOff] at hTarget
      have hAddPc : (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) + BitVec.ofNat 64 7 =
          pl.atomAddr atom.id + BitVec.ofNat 64 d.nextOff := by rw [hNextOff, BitVec.add_assoc, ← BitVec.ofNat_add]
      refine ⟨[x0, x1, x2, x3, x4, x5, x6],
        (X86.Obj.word32OfBytesLE [x3, x4, x5, x6] 0).signExtend 64,
        rfl, (ripRelDst?_cases hDst).2.2, ?_, ?_, ?_⟩
      · rw [hx0, hx1, hx2]
        exact decode_lea_ripRel_bytes _ _ x3 x4 x5 x6 hDst
      · rw [hAddPc]; exact hTarget
      · rw [← hBs]
        exact codeAt_subslice hSub7 hBound

/-- Extract the 5/6 linked bytes and exact resolved 64-bit address for an `R_X86_64_32`
    `mov r32, imm32` data-reference site. -/
public theorem codeAt_of_abs32MovImm {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice atom pl linkedBytes = true)
    (hBound : linkedBytes.length ≤ 2 ^ 64)
    {d : X86DataRefSite} (hd : checkDataRefSite atom d = true)
    (hKind : d.kind = .abs32MovImm)
    (hDef : pl.isUndefWeakTarget d.target = false)
    {dst : Reg64}
    (hDst : abs32MovImmDst? atom d.insnOff d.relocOff = some dst) :
    ∃ (bs : List (BitVec 8)) (imm : BitVec 64),
      bs.length = d.nextOff - d.insnOff ∧
      1 ≤ bs.length ∧ bs.length ≤ 15 ∧
      dst ≠ .rsp ∧
      X86.decode bs = some (.mov .D32 (.reg dst) (.imm imm), bs.length) ∧
      (imm.setWidth 32).zeroExtend 64 = pl.targetBase d.target + BitVec.ofInt 64 d.effAddend ∧
      (X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) bs) := by
  simp only [X86DataRefSite.effAddend, hKind]
  simp only [checkDataRefSite, hKind, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq, decide_eq_true_eq] at hd
  rcases hd with ⟨⟨⟨⟨⟨⟨_, hNextOff⟩, hLt⟩, hNextLe⟩, hNoRel⟩, _⟩, hAny⟩
  rcases List.any_eq_true.mp hAny with ⟨r, hrMem, hrCond⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hrCond
  rcases hrCond with ⟨⟨⟨⟨hrOff, hrKind⟩, hrTgt⟩, hrAdd⟩, hrNotTls⟩
  have hLenEq : linkedBytes.length = atom.bytes.length := (codeAtomRealizesSlice_bounds hReal).1
  rcases codeAtomRealizesSlice_direct32 hReal hrMem (Or.inl hrKind)
    (notTlsPairedBool_sound hrNotTls) with ⟨_, hrng, hTake4⟩
  have hBaseTarget : pl.codeTargetBase r.target = pl.targetBase d.target := by
    rw [hrTgt]; simp [LinkPlacement.codeTargetBase, hDef]
  rw [hrKind, hBaseTarget, hrAdd] at hrng hTake4
  have hSub4 : d.relocOff + 4 ≤ linkedBytes.length := by omega
  have hTakeLen4 : ((linkedBytes.drop d.relocOff).take 4).length = 4 := take_eq_list_of_len hSub4
  rcases list_eq_4 hTakeLen4 with ⟨b0, b1, b2, b3, hB4⟩
  have hw : X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 =
      X86.Obj.relocWord32 .abs32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
        (pl.targetBase d.target) d.addend := by
    rw [← word32OfBytesLE_cons4 linkedBytes d.relocOff hB4, ← hrOff]
    exact hTake4
  have hZext : (((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64).setWidth 32).zeroExtend 64 =
      pl.targetBase d.target + BitVec.ofInt 64 d.addend := by
    have htr : ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64).setWidth 32 =
        X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by bv_omega
    rw [htr, hw]
    exact zeroExtend64_relocWord32_abs32 hrng
  unfold abs32MovImmDst? at hDst
  by_cases h1 : d.relocOff = d.insnOff + 1
  · simp only [beq_iff_eq.mpr h1, ↓reduceIte] at hDst
    split at hDst
    · rename_i hOpRange
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOpRange
      split at hDst
      · cases hDst
      · rename_i hNotRsp
        simp only [Option.some.injEq] at hDst
        have hDstNe : dst ≠ .rsp := by intro hEq; subst hEq; rw [← hDst] at hNotRsp; simp at hNotRsp
        have hPfxEq := codeAtomRealizesSlice_slice_eq_of_bool hReal hNoRel
        have hLenPfx : d.relocOff - d.insnOff = 1 := by omega
        rw [hLenPfx] at hPfxEq
        have hTake1 : (linkedBytes.drop d.insnOff).take 1 = [atom.bytes.getD d.insnOff 0#8] := by
          rw [hPfxEq]; exact take_one_drop_getD (by omega)
        have hTake5 : (linkedBytes.drop d.insnOff).take 5 =
            [atom.bytes.getD d.insnOff 0#8, b0, b1, b2, b3] := by
          have hS := List.take_add (l := linkedBytes.drop d.insnOff) (i := 1) (j := 4)
          rw [hTake1, List.drop_drop, ← h1, hB4] at hS
          simpa using hS
        refine ⟨[atom.bytes.getD d.insnOff 0#8, b0, b1, b2, b3],
          (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64,
          by simp; omega, by simp, by simp, hDstNe, ?_, hZext, ?_⟩
        · rw [← hDst]
          exact decode_movImm32_5_bytes _ b0 b1 b2 b3 hOpRange.1 hOpRange.2
        · rw [← hTake5]; exact codeAt_subslice (by omega) hBound
    · cases hDst
  · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte] at hDst
    by_cases h2 : d.relocOff = d.insnOff + 2
    · simp only [beq_iff_eq.mpr h2, ↓reduceIte] at hDst
      split at hDst
      · rename_i hCond
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
        split at hDst
        · cases hDst
        · rename_i hNotRsp
          simp only [Option.some.injEq] at hDst
          have hDstNe : dst ≠ .rsp := by intro hEq; subst hEq; rw [← hDst] at hNotRsp; simp at hNotRsp
          have hPfxEq := codeAtomRealizesSlice_slice_eq_of_bool hReal hNoRel
          have hLenPfx : d.relocOff - d.insnOff = 2 := by omega
          rw [hLenPfx] at hPfxEq
          have hTake2 : (linkedBytes.drop d.insnOff).take 2 =
              [atom.bytes.getD d.insnOff 0#8, atom.bytes.getD (d.insnOff + 1) 0#8] := by
            rw [hPfxEq]
            have hA := List.take_add (l := atom.bytes.drop d.insnOff) (i := 1) (j := 1)
            rw [take_one_drop_getD (by omega), List.drop_drop,
              take_one_drop_getD (by omega)] at hA
            simpa using hA
          have hTake6 : (linkedBytes.drop d.insnOff).take 6 =
              [atom.bytes.getD d.insnOff 0#8, atom.bytes.getD (d.insnOff + 1) 0#8, b0, b1, b2, b3] := by
            have hS := List.take_add (l := linkedBytes.drop d.insnOff) (i := 2) (j := 4)
            rw [hTake2, List.drop_drop, ← h2, hB4] at hS
            simpa using hS
          refine ⟨[atom.bytes.getD d.insnOff 0#8, atom.bytes.getD (d.insnOff + 1) 0#8, b0, b1, b2, b3],
            (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64,
            by simp; omega, by simp, by simp, hDstNe, ?_, hZext, ?_⟩
          · rw [← hDst]
            exact decode_movImm32_6_bytes _ _ b0 b1 b2 b3 hCond.1.1 hCond.1.2 hCond.2
          · rw [← hTake6]; exact codeAt_subslice (by omega) hBound
      · cases hDst
    · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte] at hDst
      cases hDst

/-- Extract the linked bytes and exact resolved memory instruction for a trailing-`disp32`
    data-reference site (`.abs32sDisp` or `.pc32Load`). -/
public theorem codeAt_of_disp32DataRef {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice atom pl linkedBytes = true)
    (hBound : linkedBytes.length ≤ 2 ^ 64)
    {d : X86DataRefSite} (hd : checkDataRefSite atom d = true)
    (hKind : d.kind = .abs32sDisp ∨ d.kind = .pc32Load)
    (hDef : pl.isUndefWeakTarget d.target = false)
    {info : Disp32MemInfo}
    (hParse : parseDisp32MemPfx?
      ((atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)) (d.kind == .pc32Load) = some info) :
    ∃ (bs : List (BitVec 8)) (disp : BitVec 64),
      bs.length = d.nextOff - d.insnOff ∧
      1 ≤ bs.length ∧ bs.length ≤ 15 ∧
      X86.decode bs = some (info.mkInstr disp, bs.length) ∧
      (∀ op, info.op = op →
        op ≠ .sseMovapsLoad → op ≠ .sseMovupsLoad → op ≠ .div32 → info.dstGpr ≠ .rsp) ∧
      (if d.kind = .pc32Load then
        (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) + BitVec.ofNat 64 bs.length + disp =
          pl.targetBase d.target + BitVec.ofInt 64 d.effAddend
      else
        disp = pl.targetBase d.target + BitVec.ofInt 64 d.effAddend) ∧
      (X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) bs) := by
  have hLenEq : linkedBytes.length = atom.bytes.length := (codeAtomRealizesSlice_bounds hReal).1
  rcases hKind with hAbs | hPc
  · -- `.abs32sDisp`
    rw [hAbs] at hParse ⊢
    simp only [X86DataRefSite.effAddend, hAbs, reduceCtorEq, ↓reduceIte] at hParse ⊢
    simp only [checkDataRefSite, hAbs, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq, decide_eq_true_eq] at hd
    rcases hd with ⟨⟨⟨⟨⟨⟨⟨_, hNextOff⟩, hLt⟩, hLe15⟩, hNextLe⟩, hNoRel⟩, _⟩, hAny⟩
    rcases List.any_eq_true.mp hAny with ⟨r, hrMem, hrCond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hrCond
    rcases hrCond with ⟨⟨⟨⟨hrOff, hrKind⟩, hrTgt⟩, hrAdd⟩, hrNotTls⟩
    rcases codeAtomRealizesSlice_direct32 hReal hrMem (Or.inr hrKind)
      (notTlsPairedBool_sound hrNotTls) with ⟨_, hrng, hTake4⟩
    have hBaseTarget : pl.codeTargetBase r.target = pl.targetBase d.target := by
      rw [hrTgt]; simp [LinkPlacement.codeTargetBase, hDef]
    rw [hrKind, hBaseTarget, hrAdd] at hrng hTake4
    have hSub4 : d.relocOff + 4 ≤ linkedBytes.length := by omega
    have hTakeLen4 : ((linkedBytes.drop d.relocOff).take 4).length = 4 := take_eq_list_of_len hSub4
    rcases list_eq_4 hTakeLen4 with ⟨b0, b1, b2, b3, hB4⟩
    have hw : X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 =
        X86.Obj.relocWord32 .abs32s (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
          (pl.targetBase d.target) d.addend := by
      rw [← word32OfBytesLE_cons4 linkedBytes d.relocOff hB4, ← hrOff]
      exact hTake4
    have hDispEq : (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
        pl.targetBase d.target + BitVec.ofInt 64 d.addend := by rw [hw]; exact signExtend64_relocWord32_abs32s hrng
    have hPfxEq := codeAtomRealizesSlice_slice_eq_of_bool hReal hNoRel
    let pfx := (atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)
    have hPfxLen : pfx.length = d.relocOff - d.insnOff := take_eq_list_of_len (by omega)
    have hTakeFull : (linkedBytes.drop d.insnOff).take (d.nextOff - d.insnOff) = pfx ++ [b0, b1, b2, b3] := by
      have hSplitLen : d.nextOff - d.insnOff = (d.relocOff - d.insnOff) + 4 := by omega
      rw [hSplitLen, List.take_add, hPfxEq, List.drop_drop,
        show d.insnOff + (d.relocOff - d.insnOff) = d.relocOff by omega, hB4]
    rcases decode_disp32_mem_exact pfx false hParse b0 b1 b2 b3 with ⟨hDec, hDstNe⟩
    refine ⟨pfx ++ [b0, b1, b2, b3], (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64,
      by simp [hPfxLen]; omega, by simp, by simp [hPfxLen]; omega,
      by simpa [List.length_append, hPfxLen] using hDec,
      fun op hop h1 h2 h3 => hDstNe info.dstGpr (hop ▸ h1) (hop ▸ h2) (hop ▸ h3) rfl, hDispEq, ?_⟩
    rw [← hTakeFull]
    exact codeAt_subslice (by omega) hBound
  · -- `.pc32Load`
    rw [hPc] at hParse ⊢
    simp only [X86DataRefSite.effAddend, hPc, ↓reduceIte] at hParse ⊢
    simp only [checkDataRefSite, hPc, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq, decide_eq_true_eq] at hd
    rcases hd with ⟨⟨⟨⟨⟨⟨⟨_, hNextOff⟩, hLt⟩, hLe15⟩, hNextLe⟩, hNoRel⟩, _⟩, hAny⟩
    rcases List.any_eq_true.mp hAny with ⟨r, hrMem, hrCond⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrCond
    rcases hrCond with ⟨⟨⟨⟨hrOff, hrKind⟩, hrTgt⟩, hrAdd⟩, hrNotTls⟩
    have hSub4 : d.relocOff + 4 ≤ linkedBytes.length := by omega
    have hTakeLen4 : ((linkedBytes.drop d.relocOff).take 4).length = 4 := take_eq_list_of_len hSub4
    rcases list_eq_4 hTakeLen4 with ⟨b0, b1, b2, b3, hB4⟩
    have hDispW : X86.Obj.word32OfBytesLE linkedBytes r.offset =
        X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by
      rw [hrOff]
      exact word32OfBytesLE_cons4 linkedBytes d.relocOff hB4
    have hTarget := codeAtomRealizesSlice_pc32_plt32_targetBase hReal hrMem hrKind
      (notTlsPairedBool_sound hrNotTls) (hrTgt ▸ hDef) d.nextOff
    rw [hDispW, hrTgt, hrAdd, hrOff] at hTarget
    have hPfxEq := codeAtomRealizesSlice_slice_eq_of_bool hReal hNoRel
    let pfx := (atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)
    have hPfxLen : pfx.length = d.relocOff - d.insnOff := take_eq_list_of_len (by omega)
    have hTakeFull : (linkedBytes.drop d.insnOff).take (d.nextOff - d.insnOff) = pfx ++ [b0, b1, b2, b3] := by
      have hSplitLen : d.nextOff - d.insnOff = (d.relocOff - d.insnOff) + 4 := by omega
      rw [hSplitLen, List.take_add, hPfxEq, List.drop_drop,
        show d.insnOff + (d.relocOff - d.insnOff) = d.relocOff by omega, hB4]
    rcases decode_disp32_mem_exact pfx true hParse b0 b1 b2 b3 with ⟨hDec, hDstNe⟩
    have hLenFull : (pfx ++ [b0, b1, b2, b3]).length = d.nextOff - d.insnOff := by simp [hPfxLen]; omega
    have hAddPc : (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) +
        BitVec.ofNat 64 (pfx ++ [b0, b1, b2, b3]).length =
        pl.atomAddr atom.id + BitVec.ofNat 64 d.nextOff := by
      rw [hLenFull, BitVec.add_assoc, ← BitVec.ofNat_add, show d.insnOff + (d.nextOff - d.insnOff) = d.nextOff by omega]
    refine ⟨pfx ++ [b0, b1, b2, b3], (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64,
      hLenFull, by omega, by omega,
      by simpa [List.length_append, hPfxLen] using hDec,
      fun op hop h1 h2 h3 => hDstNe info.dstGpr (hop ▸ h1) (hop ▸ h2) (hop ▸ h3) rfl,
      by rw [hAddPc]; exact hTarget, ?_⟩
    rw [← hTakeFull]
    exact codeAt_subslice (by omega) hBound

public inductive GotMovLinked (atom : CodeAtom) (pl : LinkPlacement)
    (linkedBytes : List (BitVec 8)) (d : X86DataRefSite) (dst : Reg64) : Prop where
  | unrelaxed (bs : List (BitVec 8)) (disp : BitVec 64)
      (hlen : bs.length = 7)
      (hdec : X86.decode bs = some (.mov .Q64 (.reg dst)
        (.mem { seg := .none, base := none, index := none, disp := disp,
                ripRel := true, addr32 := false }), 7))
      (hgot : (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) + BitVec.ofNat 64 7 + disp =
        pl.gotSlot d.target)
      (hcode : X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) bs)
  | relaxedLea (bs : List (BitVec 8)) (disp : BitVec 64)
      (hlen : bs.length = 7)
      (hdec : X86.decode bs = some (.lea .Q64 dst
        { seg := .none, base := none, index := none, disp := disp,
          ripRel := true, addr32 := false }, 7))
      (htgt : (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) + BitVec.ofNat 64 7 + disp =
        pl.targetBase d.target)
      (hcode : X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) bs)
  | relaxedImm32 (bs : List (BitVec 8)) (val : BitVec 64)
      (hlen : bs.length = 7)
      (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.imm val), 7))
      (htgt : val = pl.targetBase d.target)
      (hcode : X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) bs)

/-- Extract the 7 linked bytes and linker realization for a `GOTPCREL*` `.pc32Lea` `X86DataRefSite`. -/
public theorem codeAt_of_gotMovDataRef {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice atom pl linkedBytes = true)
    (hBound : linkedBytes.length ≤ 2 ^ 64)
    {d : X86DataRefSite} (hd : checkDataRefSite atom d = true)
    (hKind : d.kind = .pc32Lea) (hGot : d.isGot = true)
    (hDef : pl.isUndefWeakTarget d.target = false)
    {dst : Reg64}
    (hDst : ripRelDst? (atom.bytes.getD d.insnOff 0#8) (atom.bytes.getD (d.insnOff + 2) 0#8) = some dst) :
    d.effAddend = 0 ∧ GotMovLinked atom pl linkedBytes d dst := by
  simp only [X86DataRefSite.effAddend, hKind]
  simp only [checkDataRefSite, hKind, hGot, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hd
  rcases hd with ⟨⟨⟨⟨hRelOff, hNextOff⟩, hNextLe⟩, _⟩, ⟨⟨⟨hAddM4, hOp8B⟩, hDisjAll⟩, hAny⟩⟩
  rcases List.any_eq_true.mp hAny with ⟨r, hrMem, hrCond⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hrCond
  rcases hrCond with ⟨⟨⟨⟨hrOff, hrGot⟩, hrTgt⟩, hrAdd⟩, hrNotTls⟩
  have hLenEq : linkedBytes.length = atom.bytes.length := (codeAtomRealizesSlice_bounds hReal).1
  have hSub7 : d.insnOff + 7 ≤ linkedBytes.length := by omega
  let rex := atom.bytes.getD d.insnOff 0#8
  let modrm := atom.bytes.getD (d.insnOff + 2) 0#8
  have hDstParts : (rex = 0x48#8 ∨ rex = 0x4C#8) ∧ (modrm &&& 0xC7#8) = 0x05#8 ∧
      dst = Reg64.ofRexBit (rex == 0x4C#8) ((modrm >>> 3).extractLsb' 0 3) := by
    unfold ripRelDst? at hDst
    split at hDst
    · rename_i hC
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hC
      dsimp only at hDst
      split at hDst; · contradiction
      simp only [Option.some.injEq] at hDst
      exact ⟨hC.1, hC.2, hDst.symm⟩
    · contradiction
  rcases hDstParts with ⟨hRex, hMod, hDstEq⟩
  have hDisj : ∀ r' ∈ atom.relocs,
      r'.offset = r.offset ∨ relocSpanEnd r' ≤ r.offset - 3 ∨ r.offset + 4 ≤ relocSpanStart r' := by
    intro r' hr'
    have h1 := List.all_eq_true.mp hDisjAll r' hr'
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    rcases h1 with h1 | h1 | h1
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have hRes := codeAtomRealizesSlice_gotMov hReal hrMem hrGot (by omega) hRex hMod
    (by rw [show r.offset - 3 = d.insnOff by omega])
    (by rw [show r.offset - 2 = d.insnOff + 1 by omega]; exact hOp8B)
    (by rw [show r.offset - 1 = d.insnOff + 2 by omega])
    hDisj (notTlsPairedBool_sound hrNotTls)
  have hBaseTarget : pl.codeTargetBase r.target = pl.targetBase d.target := by
    rw [hrTgt]; simp [LinkPlacement.codeTargetBase, hDef]
  refine ⟨by omega, ?_⟩
  have hSub3 : r.offset - 3 = d.insnOff := by omega
  cases hRes with
  | unrelaxed s3 s4 s5 s6 htake hrng hw =>
      rw [hSub3] at htake
      have hCode7 : X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
          X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) [rex, 0x8B#8, modrm, s3, s4, s5, s6] := by
        rw [← htake]; exact codeAt_subslice hSub7 hBound
      have hGotEq : (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) + BitVec.ofNat 64 7 +
          (X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64 = pl.gotSlot d.target := by
        have hPc := pcRel_target_eq (k := r.kind) (Or.inr (Or.inr hrGot))
          (base := pl.atomAddr atom.id) (target := pl.gotSlot r.target)
          (relocOff := r.offset) (nextOff := d.nextOff) (addend := r.addend) hrng
        rw [← hw, hrTgt, hrAdd, hrOff, hAddM4, hNextOff, hRelOff] at hPc
        have hAdd0 : (-4 : Int) + ((d.insnOff + 7 : Nat) - (d.insnOff + 3 : Nat)) = 0 := by omega
        rw [hAdd0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hPc
        simpa [BitVec.add_assoc, BitVec.ofNat_add] using hPc
      exact .unrelaxed [rex, 0x8B#8, modrm, s3, s4, s5, s6]
        ((X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64)
        rfl (by rw [hDstEq]; exact decode_gotMov_unrelaxed hRex hMod) hGotEq hCode7
  | movToLea s3 s4 s5 s6 htake hrng hw =>
      rw [hSub3] at htake
      have hCode7 : X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
          X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) [rex, 0x8D#8, modrm, s3, s4, s5, s6] := by
        rw [← htake]; exact codeAt_subslice hSub7 hBound
      have hTgtEq : (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) + BitVec.ofNat 64 7 +
          (X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64 = pl.targetBase d.target := by
        have hPc := pcRel_target_eq (k := .pc32) (Or.inl rfl)
          (base := pl.atomAddr atom.id) (target := pl.codeTargetBase r.target)
          (relocOff := r.offset) (nextOff := d.nextOff) (addend := r.addend) hrng
        rw [← hw, hBaseTarget, hrAdd, hrOff, hAddM4, hNextOff, hRelOff] at hPc
        have hAdd0 : (-4 : Int) + ((d.insnOff + 7 : Nat) - (d.insnOff + 3 : Nat)) = 0 := by omega
        rw [hAdd0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hPc
        simpa [BitVec.add_assoc, BitVec.ofNat_add] using hPc
      exact .relaxedLea [rex, 0x8D#8, modrm, s3, s4, s5, s6]
        ((X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64)
        rfl (by rw [hDstEq]; exact decode_gotMov_lea hRex hMod) hTgtEq hCode7
  | movToImm32 s0 s2 s3 s4 s5 s6 htake hS0 hS2 hrng hw =>
      rw [hSub3, hS0, hS2] at htake
      have hCode7 : X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
          X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff)
            [X86.ObjLink.expectedMovImmRex rex, 0xC7#8, 0xC0#8 ||| ((modrm >>> 3) &&& 0x07#8), s3, s4, s5, s6] := by
        rw [← htake]; exact codeAt_subslice hSub7 hBound
      have hValEq : (X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64 = pl.targetBase d.target := by
        rw [hw, hBaseTarget, hrAdd, hAddM4]
        have hAdd0 : (-4 + 4 : Int) = 0 := by omega
        rw [hAdd0]
        have hRng' : X86.Obj.relocInRange .abs32s (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
            (pl.targetBase d.target) 0 = true := by simpa [hBaseTarget, hrAdd, hAddM4, hAdd0] using hrng
        simpa [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using
          signExtend64_relocWord32_abs32s hRng'
      exact .relaxedImm32
        [X86.ObjLink.expectedMovImmRex rex, 0xC7#8, 0xC0#8 ||| ((modrm >>> 3) &&& 0x07#8), s3, s4, s5, s6]
        ((X86.Obj.word32OfBytesLE [s3, s4, s5, s6] 0).signExtend 64)
        rfl (by rw [hDstEq]; exact decode_gotMov_imm32 hRex) hValEq hCode7

/-- Extract the linked instruction bytes and resolved address for `.abs32sDispExt` or `.pc32DispExt`. -/
public theorem codeAt_of_disp32ExtDataRef {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice atom pl linkedBytes = true)
    (hBound : linkedBytes.length ≤ 2 ^ 64)
    {d : X86DataRefSite} (hd : checkDataRefSite atom d = true)
    (hKind : d.kind = .abs32sDispExt ∨ d.kind = .pc32DispExt)
    (hDef : pl.isUndefWeakTarget d.target = false)
    {info : Disp32ExtInfo}
    (hParse : parseDisp32Ext?
      ((atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff))
      (if d.kind == .pc32DispExt then (atom.bytes.drop (d.relocOff + 4)).take (d.nextOff - (d.relocOff + 4)) else [])
      (d.kind == .pc32DispExt) = some info) :
    ∃ (bs : List (BitVec 8)) (disp : BitVec 64),
      bs.length = d.nextOff - d.insnOff ∧
      1 ≤ bs.length ∧ bs.length ≤ 15 ∧
      X86.decode bs = some (info.mkInstr disp, bs.length) ∧
      (if d.kind == .pc32DispExt then
        (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) + BitVec.ofNat 64 bs.length + disp =
          pl.targetBase d.target + BitVec.ofInt 64 d.effAddend
       else disp = pl.targetBase d.target + BitVec.ofInt 64 d.effAddend) ∧
      (X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) bs) := by
  have hLenEq : linkedBytes.length = atom.bytes.length := (codeAtomRealizesSlice_bounds hReal).1
  rcases hKind with hAbs | hPc
  · rw [hAbs] at hParse ⊢
    simp only [X86DataRefSite.effAddend, hAbs, show (X86DataRefKind.abs32sDispExt == .pc32DispExt) = false from rfl,
      Bool.false_eq_true, ↓reduceIte] at hParse ⊢
    simp only [checkDataRefSite, hAbs, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq, decide_eq_true_eq] at hd
    rcases hd with ⟨⟨⟨⟨⟨⟨⟨_, hNextOff⟩, hLt⟩, hLe15⟩, hNextLe⟩, hNoRel⟩, _⟩, hAny⟩
    rcases List.any_eq_true.mp hAny with ⟨r, hrMem, hrCond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hrCond
    rcases hrCond with ⟨⟨⟨⟨hrOff, hrKind⟩, hrTgt⟩, hrAdd⟩, hrNotTls⟩
    rcases codeAtomRealizesSlice_direct32 hReal hrMem (Or.inr hrKind)
      (notTlsPairedBool_sound hrNotTls) with ⟨_, hrng, hTake4⟩
    have hBaseTarget : pl.codeTargetBase r.target = pl.targetBase d.target := by
      rw [hrTgt]; simp [LinkPlacement.codeTargetBase, hDef]
    rw [hrKind, hBaseTarget, hrAdd] at hrng hTake4
    have hSub4 : d.relocOff + 4 ≤ linkedBytes.length := by omega
    have hTakeLen4 : ((linkedBytes.drop d.relocOff).take 4).length = 4 := take_eq_list_of_len hSub4
    rcases list_eq_4 hTakeLen4 with ⟨b0, b1, b2, b3, hB4⟩
    have hw : X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 =
        X86.Obj.relocWord32 .abs32s (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
          (pl.targetBase d.target) d.addend := by
      rw [← word32OfBytesLE_cons4 linkedBytes d.relocOff hB4, ← hrOff]
      exact hTake4
    have hDispEq : (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
        pl.targetBase d.target + BitVec.ofInt 64 d.addend := by rw [hw]; exact signExtend64_relocWord32_abs32s hrng
    have hPfxEq := codeAtomRealizesSlice_slice_eq_of_bool hReal hNoRel
    let pfx := (atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)
    have hPfxLen : pfx.length = d.relocOff - d.insnOff := take_eq_list_of_len (by omega)
    have hTakeFull : (linkedBytes.drop d.insnOff).take (d.nextOff - d.insnOff) = pfx ++ [b0, b1, b2, b3] := by
      have hSplitLen : d.nextOff - d.insnOff = (d.relocOff - d.insnOff) + 4 := by omega
      rw [hSplitLen, List.take_add, hPfxEq, List.drop_drop,
        show d.insnOff + (d.relocOff - d.insnOff) = d.relocOff by omega, hB4]
    have hDec := decode_disp32Ext_exact hParse b0 b1 b2 b3
    simp only [List.append_nil, List.length_nil, Nat.add_zero] at hDec
    refine ⟨pfx ++ [b0, b1, b2, b3], (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64,
      by simp [hPfxLen]; omega, by simp, by simp [hPfxLen]; omega,
      by simpa [pfx, List.length_append] using hDec, hDispEq, ?_⟩
    rw [← hTakeFull]
    exact codeAt_subslice (by omega) hBound
  · rw [hPc] at hParse ⊢
    simp only [X86DataRefSite.effAddend, hPc, show (X86DataRefKind.pc32DispExt == .pc32DispExt) = true from rfl,
      ↓reduceIte] at hParse ⊢
    simp only [checkDataRefSite, hPc, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hd
    rcases hd with ⟨⟨⟨⟨⟨⟨⟨⟨_, hRelLe⟩, hLt⟩, hLe15⟩, hNextLe⟩, hNoRelPfx⟩, hNoRelSuf⟩, _⟩, hAny⟩
    rcases List.any_eq_true.mp hAny with ⟨r, hrMem, hrCond⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrCond
    rcases hrCond with ⟨⟨⟨⟨hrOff, hrKind⟩, hrTgt⟩, hrAdd⟩, hrNotTls⟩
    have hSub4 : d.relocOff + 4 ≤ linkedBytes.length := by omega
    have hTakeLen4 : ((linkedBytes.drop d.relocOff).take 4).length = 4 := take_eq_list_of_len hSub4
    rcases list_eq_4 hTakeLen4 with ⟨b0, b1, b2, b3, hB4⟩
    have hDispW : X86.Obj.word32OfBytesLE linkedBytes r.offset =
        X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by
      rw [hrOff]
      exact word32OfBytesLE_cons4 linkedBytes d.relocOff hB4
    have hTarget := codeAtomRealizesSlice_pc32_plt32_targetBase hReal hrMem hrKind
      (notTlsPairedBool_sound hrNotTls) (hrTgt ▸ hDef) d.nextOff
    rw [hDispW, hrTgt, hrAdd, hrOff] at hTarget
    have hPfxEq := codeAtomRealizesSlice_slice_eq_of_bool hReal hNoRelPfx
    have hSufEq := codeAtomRealizesSlice_slice_eq_of_bool hReal hNoRelSuf
    let pfx := (atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)
    let suf := (atom.bytes.drop (d.relocOff + 4)).take (d.nextOff - (d.relocOff + 4))
    have hPfxLen : pfx.length = d.relocOff - d.insnOff := take_eq_list_of_len (by omega)
    have hSufLen : suf.length = d.nextOff - (d.relocOff + 4) := take_eq_list_of_len (by omega)
    have hTakeFull : (linkedBytes.drop d.insnOff).take (d.nextOff - d.insnOff) = pfx ++ [b0, b1, b2, b3] ++ suf := by
      have hSplit1 : d.nextOff - d.insnOff = (d.relocOff - d.insnOff) + (4 + (d.nextOff - (d.relocOff + 4))) := by omega
      rw [hSplit1, List.take_add, hPfxEq, List.drop_drop,
        show d.insnOff + (d.relocOff - d.insnOff) = d.relocOff by omega,
        List.take_add, hB4, List.drop_drop, hSufEq, List.append_assoc]
    have hDec := decode_disp32Ext_exact hParse b0 b1 b2 b3
    have hLenFull : (pfx ++ [b0, b1, b2, b3] ++ suf).length = d.nextOff - d.insnOff := by
      simp [hPfxLen, hSufLen]; omega
    have hAddPc : (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) +
        BitVec.ofNat 64 (pfx ++ [b0, b1, b2, b3] ++ suf).length =
        pl.atomAddr atom.id + BitVec.ofNat 64 d.nextOff := by
      rw [hLenFull, BitVec.add_assoc, ← BitVec.ofNat_add, show d.insnOff + (d.nextOff - d.insnOff) = d.nextOff by omega]
    refine ⟨pfx ++ [b0, b1, b2, b3] ++ suf, (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64,
      hLenFull, by omega, by omega,
      by rw [List.length_append, List.length_append]; simpa [pfx, suf] using hDec,
      by rw [hAddPc]; exact hTarget, ?_⟩
    rw [← hTakeFull]
    exact codeAt_subslice (by omega) hBound

/-- Extract the linked instruction bytes and resolved immediate for `.abs32sMovMemImm`. -/
public theorem codeAt_of_abs32sMovMemImm {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice atom pl linkedBytes = true)
    (hBound : linkedBytes.length ≤ 2 ^ 64)
    {d : X86DataRefSite} (hd : checkDataRefSite atom d = true)
    (hKind : d.kind = .abs32sMovMemImm)
    (hDef : pl.isUndefWeakTarget d.target = false)
    {sz : OpSize} {addr : X86.MemAddr}
    (hParse : parseAbs32sMovMemImm? ((atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)) = some (sz, addr)) :
    ∃ (bs : List (BitVec 8)) (imm : BitVec 64),
      bs.length = d.nextOff - d.insnOff ∧
      1 ≤ bs.length ∧ bs.length ≤ 15 ∧
      X86.decode bs = some (.mov sz (.mem addr) (.imm imm), bs.length) ∧
      imm = pl.targetBase d.target + BitVec.ofInt 64 d.effAddend ∧
      (X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) bs) := by
  have hLenEq : linkedBytes.length = atom.bytes.length := (codeAtomRealizesSlice_bounds hReal).1
  simp only [X86DataRefSite.effAddend, hKind]
  simp only [checkDataRefSite, hKind, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq, decide_eq_true_eq] at hd
  rcases hd with ⟨⟨⟨⟨⟨⟨⟨_, hNextOff⟩, hLt⟩, hLe15⟩, hNextLe⟩, hNoRel⟩, _⟩, hAny⟩
  rcases List.any_eq_true.mp hAny with ⟨r, hrMem, hrCond⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hrCond
  rcases hrCond with ⟨⟨⟨⟨hrOff, hrKind⟩, hrTgt⟩, hrAdd⟩, hrNotTls⟩
  rcases codeAtomRealizesSlice_direct32 hReal hrMem (Or.inr hrKind)
    (notTlsPairedBool_sound hrNotTls) with ⟨_, hrng, hTake4⟩
  have hBaseTarget : pl.codeTargetBase r.target = pl.targetBase d.target := by
    rw [hrTgt]; simp [LinkPlacement.codeTargetBase, hDef]
  rw [hrKind, hBaseTarget, hrAdd] at hrng hTake4
  have hSub4 : d.relocOff + 4 ≤ linkedBytes.length := by omega
  have hTakeLen4 : ((linkedBytes.drop d.relocOff).take 4).length = 4 := take_eq_list_of_len hSub4
  rcases list_eq_4 hTakeLen4 with ⟨b0, b1, b2, b3, hB4⟩
  have hw : X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 =
      X86.Obj.relocWord32 .abs32s (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
        (pl.targetBase d.target) d.addend := by
    rw [← word32OfBytesLE_cons4 linkedBytes d.relocOff hB4, ← hrOff]
    exact hTake4
  have hImmEq : (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
      pl.targetBase d.target + BitVec.ofInt 64 d.addend := by rw [hw]; exact signExtend64_relocWord32_abs32s hrng
  have hPfxEq := codeAtomRealizesSlice_slice_eq_of_bool hReal hNoRel
  let pfx := (atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)
  have hPfxLen : pfx.length = d.relocOff - d.insnOff := take_eq_list_of_len (by omega)
  have hTakeFull : (linkedBytes.drop d.insnOff).take (d.nextOff - d.insnOff) = pfx ++ [b0, b1, b2, b3] := by
    have hSplitLen : d.nextOff - d.insnOff = (d.relocOff - d.insnOff) + 4 := by omega
    rw [hSplitLen, List.take_add, hPfxEq, List.drop_drop,
      show d.insnOff + (d.relocOff - d.insnOff) = d.relocOff by omega, hB4]
  have hDec := (decode_abs32sMovMemImm_exact hParse
    (by rw [show ((atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)).length = pfx.length from rfl,
            hPfxLen, X86.maxInstrLen]; omega) b0 b1 b2 b3).1
  refine ⟨pfx ++ [b0, b1, b2, b3], (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64,
    by simp [hPfxLen]; omega, by simp, by simp [hPfxLen]; omega,
    by simpa [pfx, List.length_append] using hDec, hImmEq, ?_⟩
  rw [← hTakeFull]
  exact codeAt_subslice (by omega) hBound

/-- Extract the linked instruction bytes and table base address for a dense `X86SwitchSite`. -/
public theorem codeAt_of_switchSite {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice atom pl linkedBytes = true)
    (hBound : linkedBytes.length ≤ 2 ^ 64)
    {sw : X86SwitchSite} (hsw : checkSwitchSite atom sw = true)
    (hDef : pl.isUndefWeakTarget sw.target = false)
    {idxReg : Reg64}
    (hParse : parseJmpIndTablePfx? ((atom.bytes.drop sw.insnOff).take (sw.relocOff - sw.insnOff)) = some idxReg) :
    ∃ (bs : List (BitVec 8)) (tblBase : BitVec 64),
      bs.length = sw.nextOff - sw.insnOff ∧
      1 ≤ bs.length ∧ bs.length ≤ 15 ∧
      X86.decode bs = some (.jmpInd (.mem
        { seg := .none, base := none, index := some (idxReg, .s8),
          disp := tblBase, ripRel := false, addr32 := false }), bs.length) ∧
      tblBase = pl.targetBase sw.target + BitVec.ofInt 64 sw.addend ∧
      (X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 sw.insnOff) bs) := by
  have hLenEq : linkedBytes.length = atom.bytes.length := (codeAtomRealizesSlice_bounds hReal).1
  simp only [checkSwitchSite, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsw
  rcases hsw with ⟨⟨⟨⟨⟨⟨hNextOff, hLt⟩, hLe15⟩, hNextLe⟩, hNoRel⟩, _⟩, hAny⟩
  rcases List.any_eq_true.mp hAny with ⟨r, hrMem, hrCond⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hrCond
  rcases hrCond with ⟨⟨⟨⟨hrOff, hrKind⟩, hrTgt⟩, hrAdd⟩, hrNotTls⟩
  rcases codeAtomRealizesSlice_direct32 hReal hrMem (Or.inr hrKind)
    (notTlsPairedBool_sound hrNotTls) with ⟨_, hrng, hTake4⟩
  have hBaseTarget : pl.codeTargetBase r.target = pl.targetBase sw.target := by
    rw [hrTgt]; simp [LinkPlacement.codeTargetBase, hDef]
  rw [hrKind, hBaseTarget, hrAdd] at hrng hTake4
  have hSub4 : sw.relocOff + 4 ≤ linkedBytes.length := by omega
  have hTakeLen4 : ((linkedBytes.drop sw.relocOff).take 4).length = 4 := take_eq_list_of_len hSub4
  rcases list_eq_4 hTakeLen4 with ⟨b0, b1, b2, b3, hB4⟩
  have hw : X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 =
      X86.Obj.relocWord32 .abs32s (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
        (pl.targetBase sw.target) sw.addend := by
    rw [← word32OfBytesLE_cons4 linkedBytes sw.relocOff hB4, ← hrOff]
    exact hTake4
  have hTblEq : (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
      pl.targetBase sw.target + BitVec.ofInt 64 sw.addend := by rw [hw]; exact signExtend64_relocWord32_abs32s hrng
  have hPfxEq := codeAtomRealizesSlice_slice_eq_of_bool hReal hNoRel
  let pfx := (atom.bytes.drop sw.insnOff).take (sw.relocOff - sw.insnOff)
  have hPfxLen : pfx.length = sw.relocOff - sw.insnOff := take_eq_list_of_len (by omega)
  have hTakeFull : (linkedBytes.drop sw.insnOff).take (sw.nextOff - sw.insnOff) = pfx ++ [b0, b1, b2, b3] := by
    have hSplitLen : sw.nextOff - sw.insnOff = (sw.relocOff - sw.insnOff) + 4 := by omega
    rw [hSplitLen, List.take_add, hPfxEq, List.drop_drop,
      show sw.insnOff + (sw.relocOff - sw.insnOff) = sw.relocOff by omega, hB4]
  have hDec := decode_jmpInd_table_exact hParse b0 b1 b2 b3
  refine ⟨pfx ++ [b0, b1, b2, b3], (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64,
    by simp [hPfxLen]; omega, by simp, by simp [hPfxLen]; omega,
    by simpa [pfx, List.length_append] using hDec, hTblEq, ?_⟩
  rw [← hTakeFull]
  exact codeAt_subslice (by omega) hBound

/-- Extract the linked instruction bytes and resolved address for `.abs32sCallInd` or `.pc32CallInd`. -/
public theorem codeAt_of_callIndDataRef {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)}
    (hReal : codeAtomRealizesSlice atom pl linkedBytes = true)
    (hBound : linkedBytes.length ≤ 2 ^ 64)
    {d : X86DataRefSite} (hd : checkDataRefSite atom d = true)
    (hKind : d.kind = .abs32sCallInd ∨ d.kind = .pc32CallInd)
    (hDef : pl.isUndefWeakTarget d.target = false)
    {base? : Option Reg64} {index? : Option (Reg64 × X86.Scale)}
    (hParse : parseCallIndDisp32? ((atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff))
      (d.kind == .pc32CallInd) = some (base?, index?)) :
    ∃ (bs : List (BitVec 8)) (disp : BitVec 64),
      bs.length = d.nextOff - d.insnOff ∧
      1 ≤ bs.length ∧ bs.length ≤ 15 ∧
      X86.decode bs = some (.callInd (.mem
        { seg := .none, base := base?, index := index?, disp := disp,
          ripRel := (d.kind == .pc32CallInd), addr32 := false }), bs.length) ∧
      (if d.kind == .pc32CallInd then
        (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) + BitVec.ofNat 64 bs.length + disp =
          pl.targetBase d.target + BitVec.ofInt 64 d.effAddend
       else disp = pl.targetBase d.target + BitVec.ofInt 64 d.effAddend) ∧
      (X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) bs) := by
  have hLenEq : linkedBytes.length = atom.bytes.length := (codeAtomRealizesSlice_bounds hReal).1
  rcases hKind with hAbs | hPc
  · rw [hAbs] at hParse ⊢
    simp only [X86DataRefSite.effAddend, hAbs, show (X86DataRefKind.abs32sCallInd == .pc32CallInd) = false from rfl,
      Bool.false_eq_true, ↓reduceIte] at hParse ⊢
    simp only [checkDataRefSite, hAbs, show (X86DataRefKind.abs32sCallInd == .pc32CallInd) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hd
    rcases hd with ⟨⟨⟨⟨⟨⟨⟨_, hNextOff⟩, hLt⟩, hLe15⟩, hNextLe⟩, hNoRel⟩, _⟩, hAny⟩
    rcases List.any_eq_true.mp hAny with ⟨r, hrMem, hrCond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hrCond
    rcases hrCond with ⟨⟨⟨⟨hrOff, hrKind⟩, hrTgt⟩, hrAdd⟩, hrNotTls⟩
    rcases codeAtomRealizesSlice_direct32 hReal hrMem (Or.inr hrKind) (notTlsPairedBool_sound hrNotTls) with ⟨_, hrng, hTake4⟩
    have hBaseTarget : pl.codeTargetBase r.target = pl.targetBase d.target := by rw [hrTgt]; simp [LinkPlacement.codeTargetBase, hDef]
    rw [hrKind, hBaseTarget, hrAdd] at hrng hTake4
    have hTakeLen4 : ((linkedBytes.drop d.relocOff).take 4).length = 4 := take_eq_list_of_len (by omega)
    rcases list_eq_4 hTakeLen4 with ⟨b0, b1, b2, b3, hB4⟩
    have hw : X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 =
        X86.Obj.relocWord32 .abs32s (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.targetBase d.target) d.addend := by
      rw [← word32OfBytesLE_cons4 linkedBytes d.relocOff hB4, ← hrOff]; exact hTake4
    have hDispEq : (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
        pl.targetBase d.target + BitVec.ofInt 64 d.addend := by rw [hw]; exact signExtend64_relocWord32_abs32s hrng
    have hPfxEq := codeAtomRealizesSlice_slice_eq_of_bool hReal hNoRel
    let pfx := (atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)
    have hPfxLen : pfx.length = d.relocOff - d.insnOff := take_eq_list_of_len (by omega)
    have hTakeFull : (linkedBytes.drop d.insnOff).take (d.nextOff - d.insnOff) = pfx ++ [b0, b1, b2, b3] := by
      rw [show d.nextOff - d.insnOff = (d.relocOff - d.insnOff) + 4 by omega, List.take_add, hPfxEq,
        List.drop_drop, show d.insnOff + (d.relocOff - d.insnOff) = d.relocOff by omega, hB4]
    have hDec := decode_callInd_disp32_exact hParse b0 b1 b2 b3
    refine ⟨pfx ++ [b0, b1, b2, b3], (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64,
      by simp [hPfxLen]; omega, by simp, by simp [hPfxLen]; omega,
      by simpa [pfx, List.length_append] using hDec, hDispEq, by rw [← hTakeFull]; exact codeAt_subslice (by omega) hBound⟩
  · rw [hPc] at hParse ⊢
    simp only [X86DataRefSite.effAddend, hPc, show (X86DataRefKind.pc32CallInd == .pc32CallInd) = true from rfl,
      ↓reduceIte] at hParse ⊢
    simp only [checkDataRefSite, hPc, show (X86DataRefKind.pc32CallInd == .pc32CallInd) = true from rfl,
      ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hd
    rcases hd with ⟨⟨⟨⟨⟨⟨⟨_, hNextOff⟩, hLt⟩, hLe15⟩, hNextLe⟩, hNoRel⟩, _⟩, hAny⟩
    rcases List.any_eq_true.mp hAny with ⟨r, hrMem, hrCond⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrCond
    rcases hrCond with ⟨⟨⟨⟨hrOff, hrKind⟩, hrTgt⟩, hrAdd⟩, hrNotTls⟩
    have hTakeLen4 : ((linkedBytes.drop d.relocOff).take 4).length = 4 := take_eq_list_of_len (by omega)
    rcases list_eq_4 hTakeLen4 with ⟨b0, b1, b2, b3, hB4⟩
    have hDispW : X86.Obj.word32OfBytesLE linkedBytes r.offset = X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by
      rw [hrOff]; exact word32OfBytesLE_cons4 linkedBytes d.relocOff hB4
    have hTarget := codeAtomRealizesSlice_pc32_plt32_targetBase hReal hrMem hrKind
      (notTlsPairedBool_sound hrNotTls) (hrTgt ▸ hDef) d.nextOff
    rw [hrTgt, hrAdd, hDispW, hrOff] at hTarget
    have hPfxEq := codeAtomRealizesSlice_slice_eq_of_bool hReal hNoRel
    let pfx := (atom.bytes.drop d.insnOff).take (d.relocOff - d.insnOff)
    have hPfxLen : pfx.length = d.relocOff - d.insnOff := take_eq_list_of_len (by omega)
    have hTakeFull : (linkedBytes.drop d.insnOff).take (d.nextOff - d.insnOff) = pfx ++ [b0, b1, b2, b3] := by
      rw [show d.nextOff - d.insnOff = (d.relocOff - d.insnOff) + 4 by omega, List.take_add, hPfxEq,
        List.drop_drop, show d.insnOff + (d.relocOff - d.insnOff) = d.relocOff by omega, hB4]
    have hDec := decode_callInd_disp32_exact hParse b0 b1 b2 b3
    have hNextEq : (pl.atomAddr atom.id + BitVec.ofNat 64 d.insnOff) +
        BitVec.ofNat 64 (pfx ++ [b0, b1, b2, b3]).length =
        pl.atomAddr atom.id + BitVec.ofNat 64 d.nextOff := by
      rw [List.length_append, List.length_cons, List.length_cons, List.length_cons, List.length_cons,
        List.length_nil, hPfxLen, BitVec.add_assoc, ← BitVec.ofNat_add, show d.insnOff + (d.relocOff - d.insnOff + 4) = d.nextOff by omega]
    refine ⟨pfx ++ [b0, b1, b2, b3], (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64,
      by simp [hPfxLen]; omega, by simp, by simp [hPfxLen]; omega,
      by simpa [pfx, List.length_append] using hDec, by rw [hNextEq]; exact hTarget,
      by rw [← hTakeFull]; exact codeAt_subslice (by omega) hBound⟩

/-- Single-step machine rule for `mov dst32, imm32` zero-extending into `dst64`. -/
public theorem step_mov_imm32_sym {cfg : X86.RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.imm imm), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst ((imm.setWidth 32).zeroExtend 64))) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hRun hRip hRb => ?_
  have hres : X86.execInstPure (.mov .D32 (.reg dst) (.imm imm)) bs.length s =
      X86.EvalResult.pure
        ((s.writeReg64 dst ((imm.setWidth 32).zeroExtend 64)).setRip
          (pc + BitVec.ofNat 64 bs.length)) := by
    have hMask : imm &&& 0x00000000ffffffff#64 = (imm.setWidth 32).zeroExtend 64 := by
      have hm : ∀ i : Fin 64, (0x00000000ffffffff#64).getLsbD i.val = decide (i.val < 32) := by decide +kernel
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hm ⟨i, hi⟩]
      by_cases h32 : i < 32 <;> simp [h32, hi]
    (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.EvalResult.pure, X86.readOperand,
      X86.writeRmOperand, X86.CpuState.writeRegSize, X86.CpuState.writeReg32,
      X86.CpuState.writeReg64, X86.opSizeMask, hMask, hRip])
  dsimp only; rw [hres]
  exact ⟨hRun, rfl, by rw [← hRb]; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
public theorem sep_pull_exists {α : Type} (Q : X86.SepProp) (f : α → X86.SepProp) :
    (Q ∗ ∃ₛ x, f x) ⊢ ∃ₛ x, Q ∗ f x := by
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_comm _ _)) ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  exact X86.sepExists_mono fun x => X86.Entails.of_eq (X86.sepConj_comm _ _)
public theorem sep_pull_exists7 {α : Type} {A B C D E F G : X86.SepProp} {f : α → X86.SepProp} :
    (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ ∃ₛ x, f x) ⊢ ∃ₛ x, A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ f x :=
  X86.Entails.trans (by sep_perm) (X86.Entails.trans (sep_pull_exists (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G) f) (X86.sepExists_mono fun _ => by sep_perm))
public theorem sep_pull_pure7_head {P : Prop} {A B C D E F G H : X86.SepProp} :
    (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ (⌜P⌝ ∗ H)) ⊢ (⌜P⌝ ∗ A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ H) := by sep_perm
public theorem sep_pull_exists6 {α : Type} {A B C D E F : X86.SepProp} {f : α → X86.SepProp} :
    (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ ∃ₛ x, f x) ⊢ ∃ₛ x, A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ f x :=
  X86.Entails.trans (by sep_perm) (X86.Entails.trans (sep_pull_exists (A ∗ B ∗ C ∗ D ∗ E ∗ F) f) (X86.sepExists_mono fun _ => by sep_perm))
public theorem sep_pull_pure6_head {P : Prop} {A B C D E F H : X86.SepProp} :
    (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ (⌜P⌝ ∗ H)) ⊢ (⌜P⌝ ∗ A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ H) := by sep_perm

/-- Execute an indirect GOT `call *[rip + disp32]` instruction to a verified callee `FnSpecAt`. -/
public theorem cert_call_got_mem {runCfg : X86.RunCfg} {pc disp gotAddr targetAddr : BitVec 64}
    {bs : List (BitVec 8)} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    (hext : runCfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callInd (.mem
      { seg := .none, base := none, index := none, disp := disp,
        ripRel := true, addr32 := false }), bs.length))
    (hGotAddr : pc + BitVec.ofNat 64 bs.length + disp = gotAddr)
    (hGotSlot : ctx ⊢ X86.ptsTo gotAddr .discarded (AsmCore.leBytes64 targetAddr))
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg targetAddr ctx fnSpec) :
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
  refine X86.Reaches.mono_pre
    (P' := ⌜cap ≤ 2 ^ 64⌝ ∗ (X86.codeAt pc bs ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
      X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗ fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)))
    (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ (X86.extract_pers (X86.stackBytes_length_le (rb.readReg64 .rsp) cap)))))))) (by sep_perm)) ?_
  refine X86.Reaches.pure_left fun h264 => ?_
  have hSplit := X86.retSlot_push_split (rsp := rb.readReg64 .rsp) h8
  have hDupGot : ctx ⊢ (ctx ∗ X86.ptsTo gotAddr .discarded (AsmCore.leBytes64 targetAddr)) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_right _ hGotSlot)
  have hRdLen : (AsmCore.leBytes64 targetAddr).length = 8 := by simp [AsmCore.leBytes64]
  have hWrLen : (AsmCore.leBytes64 nextRip).length = 8 := by simp [AsmCore.leBytes64]
  refine X86.Reaches.mono_pre
    (P' := (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo gotAddr .discarded (AsmCore.leBytes64 targetAddr) ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 8#64) (AsmCore.leBytes64 nextRip).length) ∗
      (ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗ X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)))
    (by rw [hWrLen]; exact X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono hDupGot
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hSplit)))))) (by sep_perm)) ?_
  have hStep : X86.Reaches runCfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo gotAddr .discarded (AsmCore.leBytes64 targetAddr) ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 8#64) (AsmCore.leBytes64 nextRip).length)
      (fun pc' => ⌜pc' = targetAddr⌝ ∗ (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 .none rbEntry rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
        X86.ptsTo gotAddr .discarded (AsmCore.leBytes64 targetAddr) ∗ X86.ptsTo (rb.readReg64 .rsp - 8#64) .full (AsmCore.leBytes64 nextRip)) := by
    refine X86.Reaches.step_mem_read_write_uninit hext hpos hle15 hdec fun s hRun hRip hRb hRd hRdBs hWr => ?_
    have hRd64 : s.mem.read64 gotAddr = targetAddr := by
      have hB : ∀ (k : Nat) (hk : k < 8), s.mem.read8 (gotAddr + BitVec.ofNat 64 k) = (AsmCore.leBytes64 targetAddr)[k]'(by rw [hRdLen]; exact hk) := fun k hk => hRdBs k (by rw [hRdLen]; exact hk)
      have h0 := hB 0 (by omega); have h1 := hB 1 (by omega); have h2 := hB 2 (by omega); have h3 := hB 3 (by omega)
      have h4 := hB 4 (by omega); have h5 := hB 5 (by omega); have h6 := hB 6 (by omega); have h7 := hB 7 (by omega)
      simp only [BitVec.add_zero, AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [AsmCore.Mem.read64, BitVec.add_zero]; rw [h0, h1, h2, h3, h4, h5, h6, h7]
      rcases (show i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨ i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 by omega) with h | h | h | h | h | h | h | h <;>
        (simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
         repeat first | rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] | rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
         rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)
    have hReadRm : X86.readRmOperand s .Q64 (.mem { seg := .none, base := none, index := none, disp := disp, ripRel := true, addr32 := false }) bs.length = .ok targetAddr := by
      simp [X86.readRmOperand, X86.evalAddr, X86.evalEffectiveOffset, hRip, hGotAddr, X86.readOpSize, X86.OpSize.bytes, show s.mem.canRead gotAddr 8 = true by simpa [hRdLen] using hRd, hRd64]
    have hW64 : s.mem.write64 (rb.readReg64 .rsp - 8#64) nextRip = s.mem.writeBytes (rb.readReg64 .rsp - 8#64) (AsmCore.leBytes64 nextRip) := by
      simp only [AsmCore.leBytes64, AsmCore.Mem.write64, AsmCore.Mem.writeBytes, BitVec.add_zero]
      rw [show (rb.readReg64 .rsp - 8#64) + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = (rb.readReg64 .rsp - 8#64) + 7#64 by bv_omega,
          show (rb.readReg64 .rsp - 8#64) + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = (rb.readReg64 .rsp - 8#64) + 6#64 by bv_omega,
          show (rb.readReg64 .rsp - 8#64) + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = (rb.readReg64 .rsp - 8#64) + 5#64 by bv_omega,
          show (rb.readReg64 .rsp - 8#64) + 1#64 + 1#64 + 1#64 + 1#64 = (rb.readReg64 .rsp - 8#64) + 4#64 by bv_omega,
          show (rb.readReg64 .rsp - 8#64) + 1#64 + 1#64 + 1#64 = (rb.readReg64 .rsp - 8#64) + 3#64 by bv_omega,
          show (rb.readReg64 .rsp - 8#64) + 1#64 + 1#64 = (rb.readReg64 .rsp - 8#64) + 2#64 by bv_omega]
    have hWriteOpt : X86.writeOpSize s.mem .Q64 (rb.readReg64 .rsp - 8#64) nextRip = some (s.mem.writeBytes (rb.readReg64 .rsp - 8#64) (AsmCore.leBytes64 nextRip)) := by
      simp [X86.writeOpSize, X86.OpSize.bytes, show s.mem.canWrite (rb.readReg64 .rsp - 8#64) 8 = true by simpa [hWrLen] using hWr, hW64]
    have hres : X86.execInstPure (.callInd (.mem { seg := .none, base := none, index := none, disp := disp, ripRel := true, addr32 := false })) bs.length s =
        X86.EvalResult.pure (((s.setMem (s.mem.writeBytes (rb.readReg64 .rsp - 8#64) (AsmCore.leBytes64 nextRip))).writeReg64 .rsp (rb.readReg64 .rsp - 8#64)).setRip targetAddr) := by
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [hRip, hReadRm, show s.readReg64 .rsp = rb.readReg64 .rsp by rw [← hRb]; rfl, show pc + BitVec.ofNat 64 bs.length = nextRip from rfl, hWriteOpt])
    dsimp only; rw [hres]
    refine ⟨hRun, rfl, by simp [rbEntry, X86.EvalResult.pure, X86Regs.ofState, X86Regs.writeReg64, X86.CpuState.writeReg64, X86.CpuState.setRip, X86.CpuState.setMem, ← hRb],
      fun a => X86.mem_writeBytes_perm s.mem _ _ a, fun a => X86.mem_writeBytes_anon s.mem _ _ a,
      fun i hi => X86.mem_writeBytes_in s.mem _ _ (by rw [hWrLen]; decide) i hi, fun a ha => X86.mem_writeBytes_cells_out s.mem _ _ (by rw [hWrLen]; decide) ha, rfl, rfl, rfl, rfl, rfl⟩
  refine X86.Reaches.trans (X86.Reaches.frame _ hStep) fun pc1 => ?_
  refine X86.Reaches.mono_pre
    (P' := ⌜pc1 = targetAddr⌝ ∗ ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 .none rbEntry rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
      (ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗ X86.retSlot (rb.readReg64 .rsp - 8#64) nextRip ∗
        X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗ fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))))
    (by unfold X86.retSlot X86.ptsToU64; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_right (X86.ptsTo gotAddr .discarded (AsmCore.leBytes64 targetAddr)) _)) ?_
  refine X86.Reaches.pure_left fun hpc1 => ?_; subst hpc1
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _))
    (X86.Reaches.exists_left fun rbFinal => X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun hAg => ?_))
  rw [X86Regs.agreeExcept_zero_iff.mp hAg]
  have hRspEntry : rbEntry.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := rfl
  have hArgsEq : readCallConvArgs fnSpec.cc rbEntry = readCallConvArgs fnSpec.cc rb := readCallConvArgs_writeRsp rb _ hNoRsp
  have hCall := hCallee rbEntry nextRip (cap - 8) (X86.rspAligned16_sub8_entry hAlign hRspGe) hDf (by omega)
  refine X86.Reaches.bupd_post (X86.Reaches.conseq (by rw [hRspEntry, hArgsEq]; sep_perm) (fun pc' => ?_) hCall)
  rw [hRspEntry, hArgsEq]
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' => X86.pure_sepConj_elim_left fun hPres => ?_)) (X86.bupd_frame_l _ _)
  have hRspBack : rb'.readReg64 .rsp = rb.readReg64 .rsp := by have hr := hPres.rsp_eq; rw [hRspEntry, BitVec.sub_add_cancel] at hr; exact hr
  refine X86.Entails.trans (by sep_perm) (X86.Entails.trans (X86.sepConj_mono_left _ (X86.retSlot_pop_join (rsp := rb.readReg64 .rsp) (retAddr := nextRip) h8 h264))
    (X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (X86.Entails.trans (by sep_perm) (X86.Entails.trans (X86.pure_sepConj_intro_left (And.intro hRspBack hPres) X86.Entails.rfl)
      (X86.sepExists_intro (fun rb' => ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗ X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗ fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) rb'))))))

/-- Execute a relaxed 6-byte `call rel32; nop` sequence (`E8 disp32 90`) to a verified callee. -/
public theorem cert_call_rel_nop {runCfg : X86.RunCfg} {pc disp : BitVec 64}
    {bsCall : List (BitVec 8)} {ctx : X86.SepProp}
    {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    (hext1 : runCfg.prog.externAt? pc = none)
    (hext2 : runCfg.prog.externAt? (pc + 5#64) = none)
    (hlen : bsCall.length = 5)
    (hdecCall : X86.decode bsCall = some (.callRel disp, 5))
    (hdecNop : X86.decode [0x90#8] = some (.nop, 1))
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg (pc + 5#64 + disp) ctx fnSpec) :
    let nextRip := pc + 6#64
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg pc
      (X86.codeAt pc bsCall ∗ X86.codeAt (pc + 5#64) [0x90#8] ∗ ctx ∗
        tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' =>
        ⌜pc' = nextRip⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  intro nextRip rbEntry
  have hCall := FnSpecAt.call_rel (runCfg := runCfg) (pc := pc) (disp := disp) (bs := bsCall)
    (ctx := ctx) (fnSpec := fnSpec) (rb := rb) (cap := cap)
    hext1 (by omega) (by omega) (by rw [hlen]; exact hdecCall)
    hNoRsp hAlign hRspGe hDf hCap (by rw [hlen]; exact hCallee)
  refine X86.Reaches.trans
    (X86.Reaches.conseq (by sep_perm) (fun _ => X86.Entails.rfl)
      (X86.Reaches.frame (X86.codeAt (pc + 5#64) [0x90#8]) hCall)) fun pc1 => ?_
  refine X86.Reaches.mono_pre (by rw [hlen]; sep_perm) ?_
  refine X86.Reaches.pure_left fun hpc1 => ?_
  subst hpc1
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun rb' => ?_
  refine X86.Reaches.mono_pre (by sep_perm) ?_
  refine X86.Reaches.pure_left fun hPres => ?_
  have hNop := X86.Reaches.step_pure_det (cfg := runCfg) (pc := pc + 5#64)
    (nextPc := pc + 5#64 + 1#64) (bs := [0x90#8]) (rb := rb') (rb' := rb')
    hext2 (by simp) (by simp) hdecNop fun s hRun hRip hRb => by
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.EvalResult.pure, hRip, hRun, ← hRb,
        X86Regs.ofState, X86.CpuState.setRip])
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame
      (X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb'))
      hNop)
  have h6 : pc + 5#64 + 1#64 = nextRip := by dsimp [nextRip]; bv_omega
  rw [h6]
  refine X86.Entails.trans
    (by sep_perm : _ ⊢ (⌜pc' = nextRip⌝ ∗
      (X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb'))))
    (X86.sepConj_mono_right _
      (X86.Entails.trans
        (X86.pure_sepConj_intro_left (φ := rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb')
          hPres X86.Entails.rfl)
        (X86.sepExists_intro (fun rb' =>
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) rb')))

private theorem l1_rule_nop {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {locMap : X86LocMap}
    (hext : ctx.runCfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.nop, bs.length)) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap locMap [] := by
  intro rb env k _
  refine l1_start fun hag => reaches_lift_det
    (X86.reaches_step_pure_det hext hpos hle15 hdec fun s hRun hRip hRb => by
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.EvalResult.pure, hRip, hRun, ← hRb,
        X86Regs.ofState, X86.CpuState.setRip])) hag rfl

/-- Single-step machine rule for RIP-relative `lea dst64, [rip + disp32]`. -/
public theorem step_lea_ripRel {cfg : X86.RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst
      { seg := X86.SegReg.none, base := none, index := none,
        disp := disp, ripRel := true, addr32 := false }, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (pc + BitVec.ofNat 64 bs.length + disp))) := by
  let memAddr : X86.MemAddr :=
    { seg := X86.SegReg.none, base := none, index := none,
      disp := disp, ripRel := true, addr32 := false }
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hRun hRip hRb => ?_
  have hres : X86.execInstPure (.lea .Q64 dst memAddr) bs.length s =
      X86.EvalResult.pure
        ((s.writeReg64 dst (pc + BitVec.ofNat 64 bs.length + disp)).setRip
          (pc + BitVec.ofNat 64 bs.length)) := by
    (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.EvalResult.pure, X86.evalEffectiveOffset,
      X86.CpuState.writeRegSize, memAddr, hRip])
  dsimp only; rw [hres]
  exact ⟨hRun, rfl, by rw [← hRb]; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Single-step machine rule for `sub rsp, imm` or `add rsp, imm` updating `rsp` and status flags. -/
public theorem step_rsp_addsub_imm {cfg : X86.RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {isSub : Bool} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu (if isSub then .sub else .add) .Q64 (.reg .rsp) (.imm imm), bs.length)) :
    let newRsp := if isSub then rb.readReg64 .rsp - imm else rb.readReg64 .rsp + imm
    let rf := if isSub then X86.computeSub .Q64 (rb.readReg64 .rsp) imm false rb.rflags.df
              else X86.computeAdd .Q64 (rb.readReg64 .rsp) imm false rb.rflags.df
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn ((rb.writeReg64 .rsp newRsp).setRFlags rf.2)) := by
  have hMask : ∀ x : BitVec 64, x &&& X86.opSizeMask .Q64 = x := fun _ => BitVec.and_allOnes
  cases isSub
  · simp only [Bool.false_eq_true, ↓reduceIte] at hdec ⊢
    refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hRun hRip hRb => ?_
    have hrsp : s.readReg64 .rsp = rb.readReg64 .rsp := by rw [← hRb]; rfl
    have hdf : s.rflags.df = rb.rflags.df := by rw [← hRb]; rfl
    have hAdd1 : (X86.computeAdd .Q64 (rb.readReg64 .rsp) imm false rb.rflags.df).1 =
        rb.readReg64 .rsp + imm := by
      have hAll : ∀ x : BitVec 64, x &&& 18446744073709551615#64 = x := fun _ => BitVec.and_allOnes
      simp only [X86.computeAdd, X86.opSizeMask, X86.OpSize.bits, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero, hAll]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]
    have hres : X86.execInstPure (.alu .add .Q64 (.reg .rsp) (.imm imm)) bs.length s =
        X86.EvalResult.pure
          (((s.writeReg64 .rsp (rb.readReg64 .rsp + imm)).setRFlags
            (X86.computeAdd .Q64 (rb.readReg64 .rsp) imm false rb.rflags.df).2).setRip
            (pc + BitVec.ofNat 64 bs.length)) := by
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalAlu, X86.readRmOperand,
        X86.readOperand, X86.writeRmOperand, X86.CpuState.readRegSize, X86.CpuState.writeRegSize,
        X86.EvalResult.pure, hrsp, hdf, hRip, hMask, hAdd1, ↓reduceIte])
    dsimp only; rw [hres]
    exact ⟨hRun, rfl, by rw [← hRb]; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [↓reduceIte] at hdec ⊢
    refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hRun hRip hRb => ?_
    have hrsp : s.readReg64 .rsp = rb.readReg64 .rsp := by rw [← hRb]; rfl
    have hdf : s.rflags.df = rb.rflags.df := by rw [← hRb]; rfl
    have hSub1 : (X86.computeSub .Q64 (rb.readReg64 .rsp) imm false rb.rflags.df).1 =
        rb.readReg64 .rsp - imm := by
      have hAll : ∀ x : BitVec 64, x &&& 18446744073709551615#64 = x := fun _ => BitVec.and_allOnes
      simp [X86.computeSub, X86.opSizeMask, hAll, BitVec.sub_zero]
    have hres : X86.execInstPure (.alu .sub .Q64 (.reg .rsp) (.imm imm)) bs.length s =
        X86.EvalResult.pure
          (((s.writeReg64 .rsp (rb.readReg64 .rsp - imm)).setRFlags
            (X86.computeSub .Q64 (rb.readReg64 .rsp) imm false rb.rflags.df).2).setRip
            (pc + BitVec.ofNat 64 bs.length)) := by
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalAlu, X86.readRmOperand,
        X86.readOperand, X86.writeRmOperand, X86.CpuState.readRegSize, X86.CpuState.writeRegSize,
        X86.EvalResult.pure, hrsp, hdf, hRip, hMask, hSub1, ↓reduceIte])
    dsimp only; rw [hres]
    exact ⟨hRun, rfl, by rw [← hRb]; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem disp32MemInfo_isNondetHw (info : Disp32MemInfo) (disp : BitVec 64) :
    (info.mkInstr disp).isNondetHw = false := by
  unfold Disp32MemInfo.mkInstr; cases info.op <;> rfl

private theorem disp32MemInfo_mayUndefGprHi32 (info : Disp32MemInfo) (disp : BitVec 64) :
    (info.mkInstr disp).mayUndefGprHi32 = false := by
  unfold Disp32MemInfo.mkInstr; cases info.op <;> rfl

private theorem disp32MemInfo_isLdmxcsr (info : Disp32MemInfo) (disp : BitVec 64) :
    X86.isLdmxcsr (info.mkInstr disp) = false := by
  unfold Disp32MemInfo.mkInstr; cases info.op <;> rfl

/-- Soundness of `stepRelocDisp32Insn?` (`.abs32sDisp` and `.pc32Load` relocated memory instructions). -/
public theorem stepRelocDisp32Insn?_sound (ctx : X86L1Ctx x86V4Arch)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {symId : SymId} {info : Disp32MemInfo}
    {m mNext : SymLocs} {rspAllocaOff? : Option Int} {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (info.mkInstr disp, bs.length))
    (hDisp : if info.ripRel then pc + BitVec.ofNat 64 bs.length + disp = ctx.envCtx.symAddr symId
             else disp = ctx.envCtx.symAddr symId)
    (hStep : stepRelocDisp32Insn? ctx.lm m rspAllocaOff? symId info = some (expOps, nPush, mNext)) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  unfold stepRelocDisp32Insn? at hStep
  cases hAddr : (if info.ripRel then some ([.pure (.symAddr symId 0) []], 1)
                 else memAddrSymOps m rspAllocaOff? symId info.base? info.index?) with
  | none => simp [hAddr] at hStep
  | some pA =>
      rcases pA with ⟨aOps, nA⟩
      rw [hAddr] at hStep; dsimp only at hStep
      -- Evaluate the address prefix `aOps` uniformly for both `ripRel = true` and `ripRel = false`
      have hEvalAddr : ∀ (rb : X86Regs) (env : List Val) (k : List Val → X86.SepProp) (rest : List Op),
          (∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off) →
          x86EnvAgrees m.toMap env rb →
          ∃ (eff : BitVec 64) (xsA : List Val), xsA.length + 1 = nA ∧
            wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (aOps ++ rest) env k =
              wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (.int .w64 eff :: (xsA ++ env)) k ∧
            (∀ s : X86.State, s.rip = pc → X86Regs.ofState s = rb →
              X86.evalEffectiveOffset s (info.mkAddr disp) bs.length = eff ∧
              X86.evalAddr s (info.mkAddr disp) bs.length = eff) := by
        intro rb env k rest hG hag
        cases hRip : info.ripRel
        · simp only [hRip, Bool.false_eq_true, ↓reduceIte] at hAddr hDisp
          cases hB : info.base? <;> cases hI : info.index? <;>
            (rw [hB, hI] at hAddr
             obtain ⟨xsA, hXsLen, hWp⟩ := wpOps_memAddrSymOps ctx (rest := rest) (k := k) hag hG hAddr
             refine ⟨_, xsA, hXsLen, hWp, fun s _ hRb => ⟨?_, ?_⟩⟩
             · simp [X86.evalEffectiveOffset, Disp32MemInfo.mkAddr, hRip, hDisp, hB, hI, ← hRb,
                 X86Regs.ofState, X86Regs.readReg64, X86.CpuState.readReg64]
             · unfold X86.evalAddr; rw [show (info.mkAddr disp).seg = .none from rfl]
               simp [X86.evalEffectiveOffset, Disp32MemInfo.mkAddr, hRip, hDisp, hB, hI, ← hRb,
                 X86Regs.ofState, X86Regs.readReg64, X86.CpuState.readReg64])
        · simp only [hRip, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAddr hDisp
          rcases hAddr with ⟨rfl, rfl⟩
          have hSym : x86V4Arch.symAddr ctx.envCtx symId = ctx.envCtx.symAddr symId := rfl
          refine ⟨ctx.envCtx.symAddr symId, [], rfl,
            by simp [cert_wpOps_pure_cons, CorePureOp.isDiv, evalCorePureOp, hSym],
            fun s hRipS _ => ?_⟩
          have hOff : X86.evalEffectiveOffset s (info.mkAddr disp) bs.length = ctx.envCtx.symAddr symId := by
            simp [X86.evalEffectiveOffset, Disp32MemInfo.mkAddr, hRip, hRipS, hDisp]
          exact ⟨hOff, by unfold X86.evalAddr; rw [show (info.mkAddr disp).seg = .none from rfl]; exact hOff⟩
      have hLoadGpr : ∀ (mw : MemW) (tail : List Op) (resOf : List (BitVec 8) → BitVec 64)
          (extraOf : List (BitVec 8) → List Val),
          (∀ memBs, (extraOf memBs).length = tail.length) →
          (∀ memBs, memBs.length = mw.bytes →
            ∀ env' k', wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tail
              (Val.decodeLE mw memBs :: env') k' ⊢ k' (extraOf memBs ++ Val.decodeLE mw memBs :: env')) →
          (∀ memBs, memBs.length = mw.bytes →
            ∀ env', envGet (extraOf memBs ++ Val.decodeLE mw memBs :: env') 0 = .int .w64 (resOf memBs)) →
          (∀ (rb : X86Regs) (eff : BitVec 64) (memBs : List (BitVec 8)) (s : X86.State),
            memBs.length = mw.bytes → s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
            X86.evalAddr s (info.mkAddr disp) bs.length = eff →
            s.mem.canRead eff (match mw with | .w8 => 1 | .w16 => 2 | .w32 => 4 | .w64 => 8 | .w128 => 16) = true → (∀ i (hi : i < memBs.length), s.mem.read8 (eff + BitVec.ofNat 64 i) = memBs[i]'hi) →
            X86.execInstPure (info.mkInstr disp) bs.length s =
              X86.EvalResult.pure ((s.writeReg64 info.dstGpr (resOf memBs)).setRip (s.rip + BitVec.ofNat 64 bs.length))) →
          X86L1StepSimG ctx (X86.codeAt pc bs) pc
            (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
            (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap
            ((m.shift (nA + 1 + tail.length)).set (.gpr info.dstGpr) 0).toMap
            (aOps ++ (.load mw 0 :: tail)) := by
        intro mw tail resOf extraOf hExLen hTail hTop hExec
        refine cert_l1_mem_load_undef ctx (mw := mw) (tail := tail) hext hpos hle15 hdec (hdet := disp32MemInfo_isNondetHw info disp) (hnoHi32 := disp32MemInfo_mayUndefGprHi32 info disp) (hnoLdmxcsr := disp32MemInfo_isLdmxcsr info disp) fun rb env k hG hag => ?_
        obtain ⟨eff, xsA, hXsLen, hWpA, hEffS⟩ := hEvalAddr rb env k (.load mw 0 :: tail) hG hag
        refine ⟨eff, xsA, hWpA, fun memBs hMemLen => ⟨rb.writeReg64 info.dstGpr (resOf memBs), 0#16, X86.RFlagsMask.none,
          fun s hRun hRipS hRb hCan hRead => by
            have hE := hExec rb eff memBs s hMemLen hRun hRipS hRb (hEffS s hRipS hRb).2 (by cases mw <;> exact hCan) hRead
            simp [hE, X86.EvalResult.pure, hRun, hRipS, ← hRb, X86Regs.ofState, X86.CpuState.setRip, X86Regs.writeReg64, X86.CpuState.writeReg64],
          fun rbF hAg => by
            have hRbEq := X86Regs.agreeExcept_zero_iff.mp hAg; subst hRbEq
            refine ⟨(extraOf memBs ++ Val.decodeLE mw memBs :: .int .w64 eff :: xsA) ++ env,
              by simpa [List.append_assoc] using hTail memBs hMemLen (.int .w64 eff :: (xsA ++ env)) _,
              cert_envAgrees_gpr hag (n := nA + 1 + tail.length)
                (xs := extraOf memBs ++ Val.decodeLE mw memBs :: .int .w64 eff :: xsA)
                (by simp [hExLen, hXsLen]; omega) (by simpa [List.append_assoc] using hTop memBs hMemLen (.int .w64 eff :: (xsA ++ env)))⟩⟩⟩
      cases hOp : info.op <;> rw [hOp] at hStep
      · -- mov64
        unpack_step
        exact hLoadGpr .w64 [] (fun bs => AsmCore.word64OfBytesLE bs 0) (fun _ => []) (fun _ => rfl)
          (fun _ _ _ _ => by simp [cert_wpOps_nil]; exact X86.Entails.rfl) (fun _ _ _ => by simp [Val.decodeLE])
          (fun rb eff memBs s hL _ _ _ hEff hCan hRead => by
            (simp only [Disp32MemInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.writeRmOperand,
              X86.readOpSize, hEff, hCan, cert_read64_of_memBs hL hRead, X86.CpuState.writeRegSize]))
      · -- mov32
        unpack_step
        exact hLoadGpr .w32 [.pure (.zext .w32 .w64) [0]] (fun bs => (AsmCore.word32OfBytesLE bs 0).zeroExtend 64)
          (fun bs => [.int .w64 ((AsmCore.word32OfBytesLE bs 0).zeroExtend 64)]) (fun _ => rfl)
          (fun _ _ _ _ => by simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, argAt, Val.asInt, cert_wpOps_nil]; exact X86.Entails.rfl)
          (fun _ _ _ => rfl)
          (fun rb eff memBs s hL _ _ _ hEff hCan hRead => by
            (simp only [Disp32MemInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, X86.writeRmOperand,
              X86.readOpSize, hEff, hCan, cert_read32_of_memBs hL hRead, X86.CpuState.writeRegSize, X86.CpuState.writeReg32,
              X86.CpuState.writeReg64, trunc_zext_of_le (src := .w32) (dst := .w64) (by decide)]))
      · -- movzxB8_32
        unpack_step
        exact hLoadGpr .w8 [.pure (.zext .w8 .w64) [0]] (fun bs => (bs.getD 0 0#8).zeroExtend 64)
          (fun bs => [.int .w64 ((bs.getD 0 0#8).zeroExtend 64)]) (fun _ => rfl)
          (fun _ _ _ _ => by simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, argAt, Val.asInt, cert_wpOps_nil]; exact X86.Entails.rfl)
          (fun _ _ _ => rfl)
          (fun rb eff memBs s hL _ _ _ hEff hCan hRead => by
            (simp only [Disp32MemInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize,
              hEff, hCan, cert_read8_of_memBs hL hRead, X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.CpuState.writeReg64]))
      · -- movzxB8_64
        unpack_step
        exact hLoadGpr .w8 [.pure (.zext .w8 .w64) [0]] (fun bs => (bs.getD 0 0#8).zeroExtend 64)
          (fun bs => [.int .w64 ((bs.getD 0 0#8).zeroExtend 64)]) (fun _ => rfl)
          (fun _ _ _ _ => by simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, argAt, Val.asInt, cert_wpOps_nil]; exact X86.Entails.rfl)
          (fun _ _ _ => rfl)
          (fun rb eff memBs s hL _ _ _ hEff hCan hRead => by
            (simp only [Disp32MemInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize,
              hEff, hCan, cert_read8_of_memBs hL hRead, X86.CpuState.writeRegSize]))
      · -- movzxW16_32
        unpack_step
        exact hLoadGpr .w16 [.pure (.zext .w16 .w64) [0]] (fun bs => (AsmCore.word16OfBytesLE bs 0).zeroExtend 64)
          (fun bs => [.int .w64 ((AsmCore.word16OfBytesLE bs 0).zeroExtend 64)]) (fun _ => rfl)
          (fun _ _ _ _ => by simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, argAt, Val.asInt, cert_wpOps_nil]; exact X86.Entails.rfl)
          (fun _ _ _ => rfl)
          (fun rb eff memBs s hL _ _ _ hEff hCan hRead => by
            (simp only [Disp32MemInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize,
              hEff, hCan, cert_read16_of_memBs hL hRead, X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.CpuState.writeReg64]))
      · -- movzxW16_64
        unpack_step
        exact hLoadGpr .w16 [.pure (.zext .w16 .w64) [0]] (fun bs => (AsmCore.word16OfBytesLE bs 0).zeroExtend 64)
          (fun bs => [.int .w64 ((AsmCore.word16OfBytesLE bs 0).zeroExtend 64)]) (fun _ => rfl)
          (fun _ _ _ _ => by simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, argAt, Val.asInt, cert_wpOps_nil]; exact X86.Entails.rfl)
          (fun _ _ _ => rfl)
          (fun rb eff memBs s hL _ _ _ hEff hCan hRead => by
            (simp only [Disp32MemInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize,
              hEff, hCan, cert_read16_of_memBs hL hRead, X86.CpuState.writeRegSize]))
      · -- movsxB8_32
        unpack_step
        exact hLoadGpr .w8 [.pure (.sext .w8 .w32) [0], .pure (.zext .w32 .w64) [0]]
          (fun bs => ((bs.getD 0 0#8).signExtend 32).zeroExtend 64)
          (fun bs => [.int .w64 (((bs.getD 0 0#8).signExtend 32).zeroExtend 64), .int .w32 ((bs.getD 0 0#8).signExtend 32)]) (fun _ => rfl)
          (fun _ _ _ _ => by simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, argAt, Val.asInt, cert_wpOps_nil]; exact X86.Entails.rfl)
          (fun _ _ _ => rfl)
          (fun rb eff memBs s hL _ _ _ hEff hCan hRead => by
            (simp only [Disp32MemInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize,
              hEff, hCan, cert_read8_of_memBs hL hRead, X86.sext64, trunc_zext_of_le (src := .w8) (dst := .w64) (by decide),
              cert_sext64_trunc32 (by decide : 8 ≤ 32), X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.CpuState.writeReg64]))
      · -- movsxB8_64
        unpack_step
        exact hLoadGpr .w8 [.pure (.sext .w8 .w64) [0]] (fun bs => (bs.getD 0 0#8).signExtend 64)
          (fun bs => [.int .w64 ((bs.getD 0 0#8).signExtend 64)]) (fun _ => rfl)
          (fun _ _ _ _ => by simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, argAt, Val.asInt, cert_wpOps_nil]; exact X86.Entails.rfl)
          (fun _ _ _ => rfl)
          (fun rb eff memBs s hL _ _ _ hEff hCan hRead => by
            (simp only [Disp32MemInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize,
              hEff, hCan, cert_read8_of_memBs hL hRead, X86.sext64, trunc_zext_of_le (src := .w8) (dst := .w64) (by decide), X86.CpuState.writeRegSize]))
      · -- movsxW16_32
        unpack_step
        exact hLoadGpr .w16 [.pure (.sext .w16 .w32) [0], .pure (.zext .w32 .w64) [0]]
          (fun bs => ((AsmCore.word16OfBytesLE bs 0).signExtend 32).zeroExtend 64)
          (fun bs => [.int .w64 (((AsmCore.word16OfBytesLE bs 0).signExtend 32).zeroExtend 64), .int .w32 ((AsmCore.word16OfBytesLE bs 0).signExtend 32)]) (fun _ => rfl)
          (fun _ _ _ _ => by simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, argAt, Val.asInt, cert_wpOps_nil]; exact X86.Entails.rfl)
          (fun _ _ _ => rfl)
          (fun rb eff memBs s hL _ _ _ hEff hCan hRead => by
            (simp only [Disp32MemInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize,
              hEff, hCan, cert_read16_of_memBs hL hRead, X86.sext64, trunc_zext_of_le (src := .w16) (dst := .w64) (by decide),
              cert_sext64_trunc32 (by decide : 16 ≤ 32), X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.CpuState.writeReg64]))
      · -- movsxW16_64
        unpack_step
        exact hLoadGpr .w16 [.pure (.sext .w16 .w64) [0]] (fun bs => (AsmCore.word16OfBytesLE bs 0).signExtend 64)
          (fun bs => [.int .w64 ((AsmCore.word16OfBytesLE bs 0).signExtend 64)]) (fun _ => rfl)
          (fun _ _ _ _ => by simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, argAt, Val.asInt, cert_wpOps_nil]; exact X86.Entails.rfl)
          (fun _ _ _ => rfl)
          (fun rb eff memBs s hL _ _ _ hEff hCan hRead => by
            (simp only [Disp32MemInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize,
              hEff, hCan, cert_read16_of_memBs hL hRead, X86.sext64, trunc_zext_of_le (src := .w16) (dst := .w64) (by decide), X86.CpuState.writeRegSize]))
      · -- movsxd64
        unpack_step
        exact hLoadGpr .w32 [.pure (.sext .w32 .w64) [0]] (fun bs => (AsmCore.word32OfBytesLE bs 0).signExtend 64)
          (fun bs => [.int .w64 ((AsmCore.word32OfBytesLE bs 0).signExtend 64)]) (fun _ => rfl)
          (fun _ _ _ _ => by simp [Val.decodeLE, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, argAt, Val.asInt, cert_wpOps_nil]; exact X86.Entails.rfl)
          (fun _ _ _ => rfl)
          (fun rb eff memBs s hL _ _ _ hEff hCan hRead => by
            have hQW : (OpSize.Q64 == OpSize.W16) = false := rfl
            (simp only [Disp32MemInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize,
              X86.OpSize.bytes, Bool.not_true, hQW, Bool.false_eq_true, ↓reduceIte, hEff, hCan,
              cert_read32_of_memBs hL hRead, X86.sext64, trunc_zext_of_le (src := .w32) (dst := .w64) (by decide), X86.CpuState.writeRegSize]))
      · -- lea64
        unpack_step; intro rb env k hG; refine l1_start fun hag => ?_
        obtain ⟨eff, xsA, hXsLen, hWpA, hEffS⟩ := hEvalAddr rb env k [] hG hag
        simp only [List.append_nil, cert_wpOps_nil] at hWpA; rw [hWpA]
        refine reaches_lift_det
          (X86.reaches_step_pure_det (rb' := rb.writeReg64 info.dstGpr eff) hext hpos hle15 hdec (hdet := disp32MemInfo_isNondetHw info disp) (hnoHi32 := disp32MemInfo_mayUndefGprHi32 info disp) fun s hRun hRipS hRb => by
            (simp only [Disp32MemInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [(hEffS s hRipS hRb).1,
              X86.CpuState.writeRegSize, X86.CpuState.writeReg64, X86.EvalResult.pure, hRun, hRipS, ← hRb,
              X86Regs.ofState, X86.CpuState.setRip, X86Regs.writeReg64]))
          (by simpa [List.cons_append] using cert_envAgrees_gpr hag (n := nA) (xs := .int .w64 eff :: xsA) (by simp [hXsLen]) rfl) rfl
      · -- lea32
        unpack_step; intro rb env k hG; refine l1_start fun hag => ?_
        obtain ⟨eff, xsA, hXsLen, hWpA, hEffS⟩ := hEvalAddr rb env k [.pure (.trunc .w64 .w32) [0], .pure (.zext .w32 .w64) [0]] hG hag
        let res64 := (eff.truncate 32).zeroExtend 64; rw [hWpA]
        simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, evalCorePureOp, argAt, Val.asInt, cert_wpOps_nil]
        refine reaches_lift_det
          (X86.reaches_step_pure_det (rb' := rb.writeReg64 info.dstGpr res64) hext hpos hle15 hdec (hdet := disp32MemInfo_isNondetHw info disp) (hnoHi32 := disp32MemInfo_mayUndefGprHi32 info disp) fun s hRun hRipS hRb => by
            (simp only [Disp32MemInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [(hEffS s hRipS hRb).1,
              X86.CpuState.writeRegSize, X86.CpuState.writeReg32, X86.EvalResult.pure, hRun, hRipS, ← hRb,
              X86Regs.ofState, X86.CpuState.setRip, X86Regs.writeReg64, res64]))
          (by simpa [List.cons_append, res64] using cert_envAgrees_gpr hag (n := nA + 2)
                (xs := .int .w64 res64 :: .int .w32 (eff.truncate 32) :: .int .w64 eff :: xsA) (by simp [hXsLen]) rfl) rfl
      · -- sseMovapsLoad
        unpack_step; intro rb env k hG; refine l1_start fun hag => ?_
        obtain ⟨eff, xsA, hXsLen, hWpA, hEffS⟩ := hEvalAddr rb env k
          [.pure (.const .w64 15#64) [], .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [],
           .pure (.cmp .eq .w64) [1, 0], .assert 0, .load .w128 4] hG hag
        rw [hWpA]
        simp only [cert_wpOps_pure_cons, CorePureOp.isDiv, BinOp.isDiv, envGetList, List.map, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, ↓reduceDIte]
        refine X86.Reaches.mono_pre (P' := ⌜((eff &&& 15#64) == 0#64) = true⌝ ∗
            (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗
              wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.load .w128 4]
                (.bool ((eff &&& 15#64) == 0#64) :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) ::
                  .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)) k)) (by
          change (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗
            (⌜((eff &&& 15#64) == 0#64) = true⌝ ∗
              wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.load .w128 4]
                (.bool ((eff &&& 15#64) == 0#64) :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) ::
                  .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)) k)) ⊢ _
          sep_perm) ?_
        refine X86.Reaches.pure_left fun hAlign => ?_
        have hAl0 : (eff &&& 15#64) = 0#64 := beq_iff_eq.mp hAlign
        refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (cert_wpOps_load_x86 ..)))) ?_
        refine reaches_lift_load fun dq memBs hMemLen => ?_
        let v128 := AsmCore.word128OfBytesLE memBs 0
        refine ⟨pc + BitVec.ofNat 64 bs.length, rb.writeXmm info.dstXmm v128,
          ([.v128 v128, .bool true, .int .w64 0#64, .int .w64 (eff &&& 15#64), .int .w64 15#64, .int .w64 eff] ++ xsA) ++ env,
          cert_reaches_strip_agreeExcept
            (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length) (q := dq) (rb := rb) (rb' := rb.writeXmm info.dstXmm v128) hext hpos hle15 hdec (hdet := disp32MemInfo_isNondetHw info disp) (hnoHi32 := disp32MemInfo_mayUndefGprHi32 info disp) (hnoLdmxcsr := disp32MemInfo_isLdmxcsr info disp)
              fun s hRun hRipS hRb hCan hRead => by
                have hCan16 : s.mem.canRead eff 16 = true := by simpa [hMemLen] using hCan
                have hR128 : s.mem.read128 eff = v128 := cert_read128_of_memBs (by simpa [MemW.bytes] using hMemLen) hRead
                (simp only [Disp32MemInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalSseMove128,
                  X86.readXmmRm128, X86.readMem128, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  (hEffS s hRipS hRb).2, hAl0, hCan16, hR128, X86.CpuState.writeXmm, X86.EvalResult.pure,
                  hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86Regs.writeXmm])
                subst hRb; simp [X86Regs.ofState]),
          by simp [Val.decodeLE, hAlign, v128]; exact X86.Entails.rfl,
          cert_envAgrees_xmm hag (by simp [hXsLen]) rfl, rfl⟩
      · -- sseMovupsLoad
        unpack_step
        refine cert_l1_mem_load_undef ctx (mw := .w128) (tail := []) hext hpos hle15 hdec (hdet := disp32MemInfo_isNondetHw info disp) (hnoHi32 := disp32MemInfo_mayUndefGprHi32 info disp) (hnoLdmxcsr := disp32MemInfo_isLdmxcsr info disp) fun rb env k hG hag => ?_
        obtain ⟨eff, xsA, hXsLen, hWpA, hEffS⟩ := hEvalAddr rb env k [.load .w128 0] hG hag
        refine ⟨eff, xsA, hWpA, fun memBs hMemLen => ?_⟩
        let v128 := AsmCore.word128OfBytesLE memBs 0
        refine ⟨rb.writeXmm info.dstXmm v128, 0#16, X86.RFlagsMask.none, fun s hRun hRipS hRb hCan hRead => by
          have hR128 : s.mem.read128 eff = v128 := cert_read128_of_memBs (by simpa [MemW.bytes] using hMemLen) hRead
          have hNotAl : (X86.SseMoveKind.movups == .movaps || X86.SseMoveKind.movups == .movdqa) = false := rfl
          (simp only [Disp32MemInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalSseMove128,
            hNotAl, X86.readXmmRm128, X86.readMem128, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            (hEffS s hRipS hRb).2, hCan, hR128, X86.CpuState.writeXmm, X86.EvalResult.pure, hRun, hRipS,
            X86Regs.ofState, X86.CpuState.setRip, X86Regs.writeXmm])
          subst hRb; simp [X86Regs.ofState],
          fun rbF hAg => by
            have hRbEq := X86Regs.agreeExcept_zero_iff.mp hAg; subst hRbEq
            exact ⟨(Val.decodeLE .w128 memBs :: .int .w64 eff :: xsA) ++ env, by simp [cert_wpOps_nil]; exact X86.Entails.rfl,
              cert_envAgrees_xmm hag (by simp [hXsLen]) (by simp [Val.decodeLE, v128])⟩⟩
      · -- div32
        dsimp only at hStep
        cases hlm : ctx.lm with
        | traced =>
          rw [hlm, show (LeakModel.traced != LeakModel.erased) = true from rfl] at hStep
          simp at hStep
        | erased =>
          rw [hlm, show (LeakModel.erased != LeakModel.erased) = false from rfl] at hStep
          simp only [Bool.false_eq_true, ↓reduceIte] at hStep
          cases hD : m.lookup (.gpr .rdx) with
          | none => simp [hD] at hStep
          | some vD =>
            cases hA : m.lookup (.gpr .rax) with
            | none => simp [hD, hA] at hStep
            | some vA =>
              rw [hD, hA] at hStep; unpack_step
              have hDecDiv : X86.decode bs = some (.mulDiv .div .D32 (.mem (info.mkAddr disp)), bs.length) := by
                simpa [Disp32MemInfo.mkInstr, hOp] using hdec
              exact cert_l1_div32_mem ctx hext hpos hle15 hDecDiv hD hA fun rb env k rest hG hag => by
                obtain ⟨eff, xsA, hXsLen, hWpA, hEffS⟩ := hEvalAddr rb env k rest hG hag
                exact ⟨eff, xsA, hXsLen, hWpA, fun s hRipS hRb => (hEffS s hRipS hRb).2⟩

private theorem cert_and_opSizeMask (sz : OpSize) (imm : BitVec 64) :
    imm &&& X86.opSizeMask sz = (imm.truncate (opSizeW sz).bits).zeroExtend 64 := by
  cases sz with
  | B8 =>
      have hm : ∀ k : Fin 64, (X86.opSizeMask .B8)[k.val] = decide (k.val < 8) := by decide +kernel
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [opSizeW, W.bits, BitVec.zeroExtend, BitVec.truncate, hi, hm ⟨i, hi⟩]
      by_cases h8 : i < 8 <;> simp [h8]
  | W16 =>
      have hm : ∀ k : Fin 64, (X86.opSizeMask .W16)[k.val] = decide (k.val < 16) := by decide +kernel
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [opSizeW, W.bits, BitVec.zeroExtend, BitVec.truncate, hi, hm ⟨i, hi⟩]
      by_cases h16 : i < 16 <;> simp [h16]
  | D32 =>
      have hm : ∀ k : Fin 64, (X86.opSizeMask .D32)[k.val] = decide (k.val < 32) := by decide +kernel
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [opSizeW, W.bits, BitVec.zeroExtend, BitVec.truncate, hi, hm ⟨i, hi⟩]
      by_cases h32 : i < 32 <;> simp [h32]
  | Q64 =>
      have hm : X86.opSizeMask .Q64 = BitVec.allOnes 64 := by decide
      rw [hm, BitVec.and_allOnes]; rfl

private theorem disp32ExtInfo_isNondetHw (info : Disp32ExtInfo) (disp : BitVec 64) :
    (info.mkInstr disp).isNondetHw = false := by
  unfold Disp32ExtInfo.mkInstr
  cases info.op with
  | aluMemReg _ _ b | cmpxchgMem _ b | aluMemImm _ _ _ b => cases b <;> rfl
  | vexPermMem op _ => cases op <;> rfl
  | _ => rfl

private theorem disp32ExtInfo_mayUndefGprHi32 (info : Disp32ExtInfo) (disp : BitVec 64) :
    (info.mkInstr disp).mayUndefGprHi32 = false := by
  unfold Disp32ExtInfo.mkInstr
  cases info.op with
  | aluMemReg _ _ b | aluMemImm _ _ _ b => cases b <;> rfl
  | cmpxchgMem sz b => cases b <;> cases sz <;> rfl
  | vexPermMem op _ => cases op <;> rfl
  | _ => rfl

private theorem disp32ExtInfo_isLdmxcsr (info : Disp32ExtInfo) (disp : BitVec 64) :
    X86.isLdmxcsr (info.mkInstr disp) = false := by
  unfold Disp32ExtInfo.mkInstr
  cases info.op with
  | aluMemReg _ _ b | cmpxchgMem _ b | aluMemImm _ _ _ b => cases b <;> rfl
  | vexPermMem op _ => cases op <;> rfl
  | _ => rfl

set_option maxHeartbeats 1200000 in
public theorem stepRelocDisp32ExtInsn?_sound (ctx : X86L1Ctx x86V4Arch)
    {cpu : Option X86.CpuProfile} {reqCpu : X86CpuReq}
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {symId : SymId} {info : Disp32ExtInfo}
    {m mNext : SymLocs} {rspAllocaOff? : Option Int} {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (info.mkInstr disp, bs.length))
    (hDisp : if info.ripRel then pc + BitVec.ofNat 64 bs.length + disp = ctx.envCtx.symAddr symId
             else disp = ctx.envCtx.symAddr symId)
    (hcpu : reqCpu.holds cpu)
    (hStep : stepRelocDisp32ExtInsn? ctx.lm m rspAllocaOff? symId info reqCpu = some (expOps, nPush, mNext)) :
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  have hStepOrig := hStep
  unfold stepRelocDisp32ExtInsn? at hStep
  cases hAddr : (if info.ripRel then some ([.pure (.symAddr symId 0) []], 1)
                 else memAddrSymOps m rspAllocaOff? symId info.base? info.index?) with
  | none => simp [hAddr] at hStep
  | some pA =>
      rcases pA with ⟨aOps, nA⟩
      rw [hAddr] at hStep; dsimp only at hStep
      have hEvalAddr : ∀ (rb : X86Regs) (env : List Val) (k : List Val → X86.SepProp) (rest : List Op),
          (∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off) →
          x86EnvAgrees m.toMap env rb →
          ∃ (eff : BitVec 64) (xsA : List Val), xsA.length + 1 = nA ∧
            wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (aOps ++ rest) env k =
              wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (.int .w64 eff :: (xsA ++ env)) k ∧
            (∀ s : X86.State, s.rip = pc → X86Regs.ofState s = rb →
              X86.evalAddr s (info.mkAddr disp) bs.length = eff) := by
        intro rb env k rest hG hag
        cases hRip : info.ripRel
        · simp only [hRip, Bool.false_eq_true, ↓reduceIte] at hAddr hDisp
          cases hB : info.base? <;> cases hI : info.index? <;>
            (rw [hB, hI] at hAddr
             obtain ⟨xsA, hXsLen, hWp⟩ := wpOps_memAddrSymOps ctx (rest := rest) (k := k) hag hG hAddr
             refine ⟨_, xsA, hXsLen, hWp, fun s _ hRb => ?_⟩
             unfold X86.evalAddr; rw [show (info.mkAddr disp).seg = .none from rfl]
             simp [X86.evalEffectiveOffset, Disp32ExtInfo.mkAddr, hRip, hDisp, hB, hI, ← hRb,
               X86Regs.ofState, X86Regs.readReg64, X86.CpuState.readReg64])
        · simp only [hRip, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hAddr hDisp
          rcases hAddr with ⟨rfl, rfl⟩
          refine ⟨ctx.envCtx.symAddr symId, [], rfl, ?_, fun s hRipS _ => ?_⟩
          · have hSym : x86V4Arch.symAddr ctx.envCtx symId = ctx.envCtx.symAddr symId := rfl
            simp only [List.cons_append, List.nil_append, cert_wpOps_pure_cons, CorePureOp.isDiv,
              evalCorePureOp, hSym, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          · unfold X86.evalAddr; rw [show (info.mkAddr disp).seg = .none from rfl]
            simp [X86.evalEffectiveOffset, Disp32ExtInfo.mkAddr, hRip, hRipS, hDisp]
      let isAvxOp : Bool := match info.op with
        | .sseMovqLoad | .ssePackedIntMem _ | .ssePackedIntExtMem _
        | .vexMoveLoad _ _ | .vexMoveStore _ _ | .vexBitwiseMem _ _
        | .vexPackedIntMem _ _ | .vexPackedIntExtMem _ _ | .vexBlendImmMem _ _ _
        | .vexBroadcastMem _ _ | .vexPermMem _ _ | .vexTestMem _ => true
        | _ => false
      if hAvx : isAvxOp = true then
        exact stepRelocDisp32ExtAvx?_sound ctx hext hpos hle15 hdec hcpu hAddr hStepOrig
          (fun rb env rest k hG hag => hEvalAddr rb env k rest hG hag)
          (by dsimp only [isAvxOp] at hAvx; cases hOp' : info.op <;> simp [hOp'] at hAvx ⊢)
      else
      refine l1Step_frame_codeCtx ?_
      -- Helper for direct store steps
      have hLiftStore : ∀ (mw : MemW) (pre : List Op) (vAddr vVal : VarId), expOps = aOps ++ (pre ++ [.store mw vAddr vVal]) → mNext = m.shift (nA + pre.length) →
          (∀ (rb : X86Regs) (env xsA : List Val) (eff : BitVec 64) (k : List Val → X86.SepProp),
            x86EnvAgrees m.toMap env rb → xsA.length + 1 = nA → (∀ s : X86.State, s.rip = pc → X86Regs.ofState s = rb → X86.evalAddr s (info.mkAddr disp) bs.length = eff) →
            ∃ ys vStore,
              wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (pre ++ [.store mw vAddr vVal]) (.int .w64 eff :: (xsA ++ env)) k =
                (x86V4Arch.emitLeak ctx.lm (.memWrite eff mw) ∗ |==> (wpWritable x86IpmLogic eff mw.bytes ∗ (X86.ptsTo eff .full (Val.encodeLE mw vStore) -∗ k (ys ++ env)))) ∧
              ys.length = nA + pre.length ∧
              (∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → s.mem.canWrite eff mw.bytes = true →
                let res := X86.execInstPure (info.mkInstr disp) bs.length s
                res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧ X86Regs.ofState res.state = rb ∧
                res.state.mem = s.mem.writeBytes eff (Val.encodeLE mw vStore) ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
                res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = X86.RFlagsMask.none)) →
          X86L1StepSimG ctx (X86.codeAt pc bs) pc (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
            (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
        intro mw pre vAddr vVal hEqExp hEqM hBody; subst hEqExp hEqM; intro rb env k hG; refine l1_start fun hag => ?_
        obtain ⟨eff, xsA, hXsLen, hWpA, hEffS⟩ := hEvalAddr rb env k (pre ++ [.store mw vAddr vVal]) hG hag; rw [hWpA]
        obtain ⟨ys, vStore, hwpS, hYsLen, hev⟩ := hBody rb env xsA eff k hag hXsLen hEffS; rw [hwpS, SymLocs.toMap_shift]
        have hBound : (Val.encodeLE mw vStore).length ≤ 2 ^ 64 := by rw [Val.encodeLE_length]; cases mw <;> decide
        have hStepR : X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit eff mw.bytes)
            (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb ∗ X86.ptsTo eff .full (Val.encodeLE mw vStore)) := by
          rw [← Val.encodeLE_length mw vStore]
          exact cert_reaches_strip_agreeExcept (X86.Reaches.step_mem_write_uninit hext hpos hle15 hdec (hdet := disp32ExtInfo_isNondetHw info disp) (hnoHi32 := disp32ExtInfo_mayUndefGprHi32 info disp) (hnoLdmxcsr := disp32ExtInfo_isLdmxcsr info disp) fun s h1 h2 h3 h4 => by
            have ⟨a1, a2, a3, am, a4, a5, a6, a7, a8⟩ := hev s h1 h2 h3 (by simpa [Val.encodeLE_length] using h4)
            exact ⟨a1, a2, a3, fun a => am ▸ X86.mem_writeBytes_perm s.mem _ _ a, fun a => am ▸ X86.mem_writeBytes_anon s.mem _ _ a, fun i hi => am ▸ X86.mem_writeBytes_in s.mem _ _ hBound i hi, fun a ho => am ▸ X86.mem_writeBytes_cells_out s.mem _ _ hBound ho, a4, a5, a6, a7, a8⟩)
        exact reaches_lift_store hStepR (by rw [← hYsLen]; exact x86EnvAgrees_push_list hag ys) rfl
      -- Helper for truncated 32/16/8-bit direct stores (`movStore32`/`movStore16`/`movStore8`)
      have hLiftStoreTrunc : ∀ (sz : OpSize) (vS : VarId), m.lookup (.gpr info.regGpr) = some vS →
          expOps = aOps ++ ([.pure (.trunc .w64 (opSizeW sz)) [vS + nA]] ++ [.store (opSizeMemW sz) 1 0]) → mNext = m.shift (nA + 1) →
          (∀ (s : X86.State) (rb : X86Regs) (eff : BitVec 64), s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
            X86.evalAddr s (info.mkAddr disp) bs.length = eff → s.mem.canWrite eff (opSizeMemW sz).bytes = true →
            let vW := (rb.readReg64 info.regGpr).truncate (opSizeW sz).bits; let res := X86.execInstPure (info.mkInstr disp) bs.length s
            res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧ X86Regs.ofState res.state = rb ∧
            res.state.mem = s.mem.writeBytes eff (Val.encodeLE (opSizeMemW sz) (.int (opSizeW sz) vW)) ∧ res.state.fsBase = s.fsBase ∧
            res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = X86.RFlagsMask.none) →
          X86L1StepSimG ctx (X86.codeAt pc bs) pc (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
            (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := fun sz vS hLkS hEqExp hEqM hStepOp =>
        hLiftStore (opSizeMemW sz) [.pure (.trunc .w64 (opSizeW sz)) [vS + nA]] 1 0 hEqExp hEqM fun rb env xsA eff k hag hXsLen hEffS => by
          have hGetS : envGet (.int .w64 eff :: (xsA ++ env)) (vS + nA) = .int .w64 (rb.readReg64 info.regGpr) := by
            rw [show Val.int .w64 eff :: (xsA ++ env) = (Val.int .w64 eff :: xsA) ++ env from rfl, ← show (Val.int .w64 eff :: xsA).length = nA by simp [hXsLen], envGet_append_shift]
            simpa [x86LocEnv] using hag (.gpr info.regGpr) vS hLkS
          let vW := (rb.readReg64 info.regGpr).truncate (opSizeW sz).bits
          refine ⟨.int (opSizeW sz) vW :: .int .w64 eff :: xsA, .int (opSizeW sz) vW, ?_, by simp [hXsLen], fun s hRun hRipS hRb hCan => hStepOp s rb eff hRun hRipS hRb (hEffS s hRipS hRb) hCan⟩
          simp only [List.cons_append, List.nil_append, cert_wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map, hGetS, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asInt, ↓reduceDIte, wpOps, wpOp, cert_envGet_cons_succ, cert_envGet_cons_zero, Val.as64]; cases hlm : ctx.lm with | erased => rfl | traced => simp only [ctx.emitLeakTraced_eq hlm]; rfl
      -- Helper for sub-word loads (`mov8`/`mov16`)
      have hLiftMovSub : ∀ (sz : OpSize) (vD : VarId) (wOps : List Op) (nW : Nat) (vNew : VarId), m.lookup (.gpr info.regGpr) = some vD →
          writeGprSizeOps sz (vD + nA + 1) 0 = (wOps, nW, vNew) → expOps = aOps ++ [.load (opSizeMemW sz) 0] ++ wOps → mNext = (m.shift (nA + 1 + nW)).set (.gpr info.regGpr) vNew →
          (∀ (s : X86.State) (rb : X86Regs) (eff : BitVec 64) (vW : BitVec (opSizeW sz).bits), s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
            X86.evalAddr s (info.mkAddr disp) bs.length = eff → X86.readOpSize s.mem sz eff = some (vW.zeroExtend 64) →
            let res := X86.execInstPure (info.mkInstr disp) bs.length s
            res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧ X86Regs.ofState res.state = rb.writeReg64 info.regGpr (certRes64 (rb.readReg64 info.regGpr) sz vW) ∧
            res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = X86.RFlagsMask.none) →
          X86L1StepSimG ctx (X86.codeAt pc bs) pc (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
            (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
        intro sz vD wOps nW vNew hLkD hW hEqExp hEqM hExec; subst hEqExp hEqM; intro rb env k hG; refine l1_start fun hag => ?_
        obtain ⟨eff, xsA, hXsLen, hWpA, hEffS⟩ := hEvalAddr rb env k (.load (opSizeMemW sz) 0 :: wOps) hG hag
        rw [show aOps ++ [.load (opSizeMemW sz) 0] ++ wOps = aOps ++ (.load (opSizeMemW sz) 0 :: wOps) by simp [List.append_assoc], hWpA]
        refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (cert_wpOps_load_x86 ..)))) ?_
        refine reaches_lift_load fun dq memBs hMemLen => ?_
        obtain ⟨vW, hValDec, hReadMem⟩ := cert_decodeLE_readOpSize (sz := sz) hMemLen
        let pfx1 : List Val := Val.decodeLE (opSizeMemW sz) memBs :: .int .w64 eff :: xsA; have hPfx1Len : pfx1.length = nA + 1 := by simp [pfx1, hXsLen]
        have hGetD : envGet (pfx1 ++ env) (vD + nA + 1) = .int .w64 (rb.readReg64 info.regGpr) := by
          rw [show vD + nA + 1 = vD + pfx1.length by rw [hPfx1Len, Nat.add_assoc], envGet_append_shift]; simpa [x86LocEnv] using hag (.gpr info.regGpr) vD hLkD
        have hWr := cert_wpOps_writeGprSizeOps ctx sz (vD + nA + 1) 0 (rb.readReg64 info.regGpr) vW (env := pfx1 ++ env) (rest := []) (k := k) hGetD (by simpa [pfx1] using hValDec)
        rw [hW] at hWr; dsimp only at hWr; obtain ⟨xsW, hXsWLen, hWpW, hGetNew⟩ := hWr
        let res64 := certRes64 (rb.readReg64 info.regGpr) sz vW
        refine ⟨pc + BitVec.ofNat 64 bs.length, rb.writeReg64 info.regGpr res64, xsW ++ pfx1 ++ env,
          cert_reaches_strip_agreeExcept (X86.Reaches.step_mem_read hext hpos hle15 hdec (hdet := disp32ExtInfo_isNondetHw info disp) (hnoHi32 := disp32ExtInfo_mayUndefGprHi32 info disp) (hnoLdmxcsr := disp32ExtInfo_isLdmxcsr info disp) fun s hRun hRipS hRb hCan hRead => hExec s rb eff vW hRun hRipS hRb (hEffS s hRipS hRb) (hReadMem s.mem eff (by rwa [hMemLen] at hCan) hRead)),
          by simpa [pfx1, List.append_assoc, cert_wpOps_nil] using X86.Entails.of_eq hWpW, ?_, rfl⟩
        change x86EnvAgrees (((m.shift (nA + 1 + nW)).killAll []).setMany [(.gpr info.regGpr, vNew)]).toMap _ _
        refine cert_envAgrees_killAll_setMany (ks := []) hag (by simp [hXsWLen, hPfx1Len]; omega)
          (fun l v hm => by simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩; rw [List.append_assoc, hGetNew]; simp [x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64, res64])
          (fun l hNotU _ => by cases l with | gpr r => simp [x86LocEnv, cert_readReg64_writeReg64_ne (r := r) (d := info.regGpr) (fun he => by subst he; simp at hNotU)] | xmm _ | ymmHi _ => rfl | flag f => cases f <;> rfl)
      cases hOp : info.op with
      | movStore64 =>
          rw [hOp] at hStep; dsimp only at hStep; split_step; rename_i vS hLkS; unpack_step
          refine hLiftStore .w64 [] 0 (vS + nA) rfl (by simp) fun rb env xsA eff k hag hXsLen hEffS => ?_
          have hGetS : envGet (.int .w64 eff :: (xsA ++ env)) (vS + nA) = .int .w64 (rb.readReg64 info.regGpr) := by
            rw [show Val.int .w64 eff :: (xsA ++ env) = (Val.int .w64 eff :: xsA) ++ env from rfl, ← show (Val.int .w64 eff :: xsA).length = nA by simp [hXsLen], envGet_append_shift]; simpa [x86LocEnv] using hag (.gpr info.regGpr) vS hLkS
          refine ⟨.int .w64 eff :: xsA, .int .w64 (rb.readReg64 info.regGpr), by simp only [List.nil_append, wpOps, wpOp, cert_envGet_cons_zero, Val.as64, hGetS]; cases hlm : ctx.lm with | erased => rfl | traced => simp only [ctx.emitLeakTraced_eq hlm]; rfl, by simp [hXsLen], fun s hRun hRipS hRb hCan => ?_⟩
          have hW : X86.writeOpSize s.mem .Q64 eff (rb.readReg64 info.regGpr) = some (s.mem.writeBytes eff (Val.encodeLE .w64 (.int .w64 (rb.readReg64 info.regGpr)))) := by
            simpa [cert_zeroExtend64_eq, opSizeW, opSizeMemW] using cert_writeOpSize_eq_writeBytes_encodeLE s.mem .Q64 eff (rb.readReg64 info.regGpr) (show s.mem.canWrite eff OpSize.Q64.bytes = true from hCan)
          (simp only [Disp32ExtInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.readOperand, X86.CpuState.readRegSize, X86.writeRmOperand, hEffS s hRipS hRb, show s.readReg64 info.regGpr = rb.readReg64 info.regGpr by rw [← hRb]; rfl, hW, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.setMem, hRun, hRipS])
          exact ⟨trivial, trivial, by subst hRb; rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
      | movStore32 | movStore16 | movStore8 =>
          rw [hOp] at hStep; dsimp only at hStep; split_step; rename_i vS hLkS; unpack_step
          first
          | refine hLiftStoreTrunc .D32 vS hLkS rfl rfl fun s rb eff hRun hRipS hRb hEff hCan => ?_
          | refine hLiftStoreTrunc .W16 vS hLkS rfl rfl fun s rb eff hRun hRipS hRb hEff hCan => ?_
          | refine hLiftStoreTrunc .B8 vS hLkS rfl rfl fun s rb eff hRun hRipS hRb hEff hCan => ?_
          all_goals
            first
            | (have hRd : X86.readOperand s .D32 (.reg info.regGpr) bs.length = .ok (((rb.readReg64 info.regGpr).truncate 32).zeroExtend 64) := by simp [X86.readOperand, X86.CpuState.readRegSize, X86.CpuState.readReg32, show s.regs.get info.regGpr = rb.readReg64 info.regGpr by rw [← hRb]; rfl]
               have hW := cert_writeOpSize_eq_writeBytes_encodeLE s.mem .D32 eff ((rb.readReg64 info.regGpr).truncate 32) hCan)
            | (have hRd : X86.readOperand s .W16 (.reg info.regGpr) bs.length = .ok (((rb.readReg64 info.regGpr).truncate 16).zeroExtend 64) := by simp [X86.readOperand, X86.CpuState.readRegSize, X86.CpuState.readReg16, show s.regs.get info.regGpr = rb.readReg64 info.regGpr by rw [← hRb]; rfl]
               have hW := cert_writeOpSize_eq_writeBytes_encodeLE s.mem .W16 eff ((rb.readReg64 info.regGpr).truncate 16) hCan)
            | (have hRmS := (cert_rmRegOfSize_spec s (sz := .B8) (dst := .reg8 (Reg8.lowOfReg64 info.regGpr)) (d := info.regGpr) (n := bs.length) (by cases info.regGpr <;> rfl)).1
               rw [show s.readReg64 info.regGpr = rb.readReg64 info.regGpr by rw [← hRb]; rfl] at hRmS
               have hRd : X86.readOperand s .B8 (.reg8 (Reg8.lowOfReg64 info.regGpr)) bs.length = .ok (((rb.readReg64 info.regGpr).truncate 8).zeroExtend 64) := by simpa [X86.readOperand, X86.readRmOperand, opSizeW, W.bits] using hRmS
               have hW := cert_writeOpSize_eq_writeBytes_encodeLE s.mem .B8 eff ((rb.readReg64 info.regGpr).truncate 8) hCan)
            dsimp only [opSizeW, opSizeMemW, W.bits] at hW
            (simp only [Disp32ExtInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [hRd, X86.writeRmOperand, hEff, hW, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.setMem, hRun, hRipS])
            exact ⟨trivial, trivial, by subst hRb; rfl, rfl, trivial, trivial, trivial, trivial, trivial⟩
      | mov8 =>
          rw [hOp] at hStep; dsimp only at hStep; split_step; rename_i vD hLkD
          generalize hW : writeGprSizeOps .B8 (vD + nA + 1) 0 = wTup at hStep; rcases wTup with ⟨wOps, nW, vNew⟩; unpack_step
          refine hLiftMovSub .B8 vD wOps nW vNew hLkD hW rfl rfl fun s rb eff vW hRun hRipS hRb hEff hRd => ?_
          have hRmW := (cert_rmRegOfSize_spec s (sz := .B8) (dst := .reg8 (Reg8.lowOfReg64 info.regGpr)) (d := info.regGpr) (n := bs.length) (by cases info.regGpr <;> rfl)).2 vW
          rw [show s.readReg64 info.regGpr = rb.readReg64 info.regGpr by rw [← hRb]; rfl] at hRmW
          (simp only [Disp32ExtInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, hEff, hRd, hRmW, X86.EvalResult.pure, X86.CpuState.setRip, hRun, hRipS, ← hRb, X86Regs.ofState, X86Regs.writeReg64, X86.CpuState.writeReg64])
      | mov16 =>
          rw [hOp] at hStep; dsimp only at hStep; split_step; rename_i vD hLkD
          generalize hW : writeGprSizeOps .W16 (vD + nA + 1) 0 = wTup at hStep; rcases wTup with ⟨wOps, nW, vNew⟩; unpack_step
          refine hLiftMovSub .W16 vD wOps nW vNew hLkD hW rfl rfl fun s rb eff vW hRun hRipS hRb hEff hRd => ?_
          have hRmW := (cert_rmRegOfSize_spec s (sz := .W16) (dst := .reg info.regGpr) (d := info.regGpr) (n := bs.length) rfl).2 vW
          rw [show s.readReg64 info.regGpr = rb.readReg64 info.regGpr by rw [← hRb]; rfl] at hRmW
          (simp only [Disp32ExtInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readOperand, hEff, hRd, hRmW, X86.EvalResult.pure, X86.CpuState.setRip, hRun, hRipS, ← hRb, X86Regs.ofState, X86Regs.writeReg64, X86.CpuState.writeReg64])
      | sseMovdquLoad =>
          rw [hOp] at hStep; unpack_step; intro rb env k hG; refine l1_start fun hag => ?_
          obtain ⟨eff, xsA, hXsLen, hWpA, hEffS⟩ := hEvalAddr rb env k [.load .w128 0] hG hag
          rw [hWpA]
          refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (cert_wpOps_load_x86 ..)))) ?_
          rw [show (envGet (.int .w64 eff :: (xsA ++ env)) 0).as64 = eff from rfl]
          refine reaches_lift_load fun dq memBs hMemLen => ?_
          let v128 := AsmCore.word128OfBytesLE memBs 0
          refine ⟨pc + BitVec.ofNat 64 bs.length, rb.writeXmm info.regXmm v128, .v128 v128 :: .int .w64 eff :: (xsA ++ env),
            cert_reaches_strip_agreeExcept (X86.Reaches.step_mem_read hext hpos hle15 hdec (hdet := disp32ExtInfo_isNondetHw info disp) (hnoHi32 := disp32ExtInfo_mayUndefGprHi32 info disp) (hnoLdmxcsr := disp32ExtInfo_isLdmxcsr info disp) fun s hRun hRipS hRb hCan hRead => by
              have hLen16 : memBs.length = 16 := by simpa [MemW.bytes] using hMemLen
              have hAlF : (X86.SseMoveKind.movdqu == .movaps || X86.SseMoveKind.movdqu == .movdqa) = false := rfl
              (simp only [Disp32ExtInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSseMove128, hAlF, X86.readXmmRm128, X86.readMem128, hEffS s hRipS hRb, hLen16 ▸ hCan, cert_read128_of_memBs hLen16 hRead, Bool.not_true, Bool.false_eq_true, ↓reduceIte, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeXmm, X86Regs.writeXmm, hRun, hRipS, ← hRb, X86Regs.ofState, v128])),
            X86.Entails.rfl, by simpa [List.cons_append] using cert_envAgrees_xmm hag (n := nA + 1) (xs := .v128 v128 :: .int .w64 eff :: xsA) (by simp [hXsLen]) rfl, rfl⟩
      | sseMovdqaLoad =>
          rw [hOp] at hStep; unpack_step; intro rb env k hG; refine l1_start fun hag => ?_
          obtain ⟨eff, xsA, hXsLen, hWpA, hEffS⟩ := hEvalAddr rb env k _ hG hag; rw [hWpA, cert_wpOps_align16_peel]
          refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜(eff &&& 15#64 == 0#64) = true⌝ ∗ (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.load .w128 4] (.bool (eff &&& 15#64 == 0#64) :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) :: .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)) k))) (X86.Reaches.pure_left fun hAl => ?_)
          refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (cert_wpOps_load_x86 ..)))) ?_
          rw [show (envGet (.bool (eff &&& 15#64 == 0#64) :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) :: .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)) 4).as64 = eff from rfl]
          refine reaches_lift_load fun dq memBs hMemLen => ?_
          let v128 := AsmCore.word128OfBytesLE memBs 0
          refine ⟨pc + BitVec.ofNat 64 bs.length, rb.writeXmm info.regXmm v128, .v128 v128 :: .bool (eff &&& 15#64 == 0#64) :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) :: .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env),
            cert_reaches_strip_agreeExcept (X86.Reaches.step_mem_read hext hpos hle15 hdec (hdet := disp32ExtInfo_isNondetHw info disp) (hnoHi32 := disp32ExtInfo_mayUndefGprHi32 info disp) (hnoLdmxcsr := disp32ExtInfo_isLdmxcsr info disp) fun s hRun hRipS hRb hCan hRead => by
              have hLen16 : memBs.length = 16 := by simpa [MemW.bytes] using hMemLen
              have hAlT : (X86.SseMoveKind.movdqa == .movaps || X86.SseMoveKind.movdqa == .movdqa) = true := rfl
              (simp only [Disp32ExtInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSseMove128, hAlT, X86.readXmmRm128, X86.readMem128, hEffS s hRipS hRb, show (eff &&& 0xf#64) = 0#64 from beq_iff_eq.mp hAl, bne_self_eq_false, hLen16 ▸ hCan, cert_read128_of_memBs hLen16 hRead, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.writeXmm, X86Regs.writeXmm, hRun, hRipS, ← hRb, X86Regs.ofState, v128])),
            X86.Entails.rfl, by simpa [List.cons_append] using cert_envAgrees_xmm hag (n := nA + 5) (xs := .v128 v128 :: .bool (eff &&& 15#64 == 0#64) :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) :: .int .w64 15#64 :: .int .w64 eff :: xsA) (by simp [hXsLen]) rfl, rfl⟩
      | sseMovdquStore | sseMovupsStore =>
          rw [hOp] at hStep; dsimp only at hStep; split_step; rename_i vS hLkS; unpack_step
          refine hLiftStore .w128 [] 0 (vS + nA) rfl (by simp) fun rb env xsA eff k hag hXsLen hEffS => ?_
          have hGetS : envGet (.int .w64 eff :: (xsA ++ env)) (vS + nA) = .v128 (rb.readXmm info.regXmm) := by
            rw [show Val.int .w64 eff :: (xsA ++ env) = (Val.int .w64 eff :: xsA) ++ env from rfl, ← show (Val.int .w64 eff :: xsA).length = nA by simp [hXsLen], envGet_append_shift]; simpa [x86LocEnv] using hag (.xmm info.regXmm) vS hLkS
          refine ⟨.int .w64 eff :: xsA, .v128 (rb.readXmm info.regXmm), by simp only [List.nil_append, wpOps, wpOp, cert_envGet_cons_zero, Val.as64, hGetS]; cases hlm : ctx.lm with | erased => rfl | traced => simp only [ctx.emitLeakTraced_eq hlm]; rfl, by simp [hXsLen], fun s hRun hRipS hRb hCan => ?_⟩
          have hAlF1 : (X86.SseMoveKind.movdqu == .movaps || X86.SseMoveKind.movdqu == .movdqa) = false := rfl
          have hAlF2 : (X86.SseMoveKind.movups == .movaps || X86.SseMoveKind.movups == .movdqa) = false := rfl
          (simp only [Disp32ExtInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalSseMove128, hAlF1, hAlF2, X86.readXmmRm128, X86.writeMem128, hEffS s hRipS hRb, show s.mem.canWrite eff 16 = true by simpa [MemW.bytes] using hCan, Bool.false_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, show s.readXmm info.regXmm = rb.readXmm info.regXmm by rw [← hRb]; rfl, X86.mem_write128_eq_writeBytes s.mem eff _, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.setMem, hRun, hRipS])
          exact ⟨trivial, trivial, by subst hRb; rfl, rfl, trivial, trivial, trivial, trivial, trivial⟩
      | sseMovdqaStore | sseMovapsStore =>
          rw [hOp] at hStep; dsimp only at hStep; split_step; rename_i vS hLkS; unpack_step
          intro rb env k hG; refine l1_start fun hag => ?_
          obtain ⟨eff, xsA, hXsLen, hWpA, hEffS⟩ := hEvalAddr rb env k _ hG hag; rw [hWpA, cert_wpOps_align16_peel]
          refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜(eff &&& 15#64 == 0#64) = true⌝ ∗ (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.store .w128 4 (vS + nA + 4)] (.bool (eff &&& 15#64 == 0#64) :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) :: .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)) k))) (X86.Reaches.pure_left fun hAl => ?_)
          let ys : List Val := [.bool (eff &&& 15#64 == 0#64), .int .w64 0#64, .int .w64 (eff &&& 15#64), .int .w64 15#64, .int .w64 eff] ++ xsA
          have hYsLen : ys.length = nA + 4 := by simp only [ys, List.length_append, List.length_cons, List.length_nil]; omega
          have hGetS : envGet (ys ++ env) (vS + nA + 4) = .v128 (rb.readXmm info.regXmm) := by rw [show vS + nA + 4 = vS + ys.length by rw [hYsLen, Nat.add_assoc], envGet_append_shift]; simpa [x86LocEnv] using hag (.xmm info.regXmm) vS hLkS
          have hGet4 : (envGet (ys ++ env) 4).as64 = eff := by simp only [ys, List.cons_append, cert_envGet_cons_succ, cert_envGet_cons_zero, Val.as64]
          have hBound : (Val.encodeLE .w128 (.v128 (rb.readXmm info.regXmm))).length ≤ 2 ^ 64 := by rw [Val.encodeLE_length]; decide
          have hStepR : X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit eff (MemW.w128).bytes)
              (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb ∗ X86.ptsTo eff .full (Val.encodeLE .w128 (.v128 (rb.readXmm info.regXmm)))) := by
            rw [← Val.encodeLE_length .w128 (.v128 (rb.readXmm info.regXmm))]
            exact cert_reaches_strip_agreeExcept (X86.Reaches.step_mem_write_uninit hext hpos hle15 hdec (hdet := disp32ExtInfo_isNondetHw info disp) (hnoHi32 := disp32ExtInfo_mayUndefGprHi32 info disp) (hnoLdmxcsr := disp32ExtInfo_isLdmxcsr info disp) fun s hRun hRipS hRb hCan => by
              have hAlT1 : (X86.SseMoveKind.movdqa == .movaps || X86.SseMoveKind.movdqa == .movdqa) = true := rfl
              have hAlT2 : (X86.SseMoveKind.movaps == .movaps || X86.SseMoveKind.movaps == .movdqa) = true := rfl
              (simp only [Disp32ExtInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.evalSseMove128, hAlT1, hAlT2, X86.readXmmRm128, X86.writeMem128, hEffS s hRipS hRb, show (eff &&& 0xf#64) = 0#64 from beq_iff_eq.mp hAl, bne_self_eq_false, Bool.and_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, show s.mem.canWrite eff 16 = true by simpa [Val.encodeLE_length] using hCan, show s.readXmm info.regXmm = rb.readXmm info.regXmm by rw [← hRb]; rfl, X86.mem_write128_eq_writeBytes s.mem eff _, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.setMem, hRun, hRipS])
              exact ⟨trivial, trivial, by subst hRb; rfl, fun a => X86.mem_writeBytes_perm s.mem _ _ a, fun a => X86.mem_writeBytes_anon s.mem _ _ a, fun i hi => X86.mem_writeBytes_in s.mem _ _ hBound i hi, fun a ho => X86.mem_writeBytes_cells_out s.mem _ _ hBound ho, trivial, trivial, trivial, trivial, trivial⟩)
          rw [show (.bool (eff &&& 15#64 == 0#64) :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) :: .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)) = ys ++ env by simp [ys], cert_wpOps_store_x86, hGet4, hGetS, SymLocs.toMap_shift]
          exact reaches_lift_store hStepR (by rw [← hYsLen]; exact x86EnvAgrees_push_list hag ys) rfl
      | sseBitwiseMem sop =>
          rw [hOp] at hStep; dsimp only at hStep; split_step; rename_i vD hLkD; unpack_step
          intro rb env k hG; refine l1_start fun hag => ?_
          obtain ⟨eff, xsA, hXsLen, hWpA, hEffS⟩ := hEvalAddr rb env k _ hG hag; rw [hWpA, cert_wpOps_align16_peel]
          refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜(eff &&& 15#64 == 0#64) = true⌝ ∗ (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ x86V4Arch.ditInv ctx.lm ∗ wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.load .w128 4, .isaRaw (sseBitRawIdV4 sop) [vD + nA + 5, 0]] (.bool (eff &&& 15#64 == 0#64) :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) :: .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)) k))) (X86.Reaches.pure_left fun hAl => ?_)
          refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (cert_wpOps_load_x86 ..)))) ?_
          rw [show (envGet (.bool (eff &&& 15#64 == 0#64) :: .int .w64 0#64 :: .int .w64 (eff &&& 15#64) :: .int .w64 15#64 :: .int .w64 eff :: (xsA ++ env)) 4).as64 = eff from rfl]
          refine reaches_lift_load fun dq memBs hMemLen => ?_
          let v128 := AsmCore.word128OfBytesLE memBs 0; let vOut := evalSseBitV4 sop (rb.readXmm info.regXmm) v128
          let ysLoad : List Val := [.v128 v128, .bool (eff &&& 15#64 == 0#64), .int .w64 0#64, .int .w64 (eff &&& 15#64), .int .w64 15#64, .int .w64 eff] ++ xsA
          have hYsLen : ysLoad.length = nA + 5 := by simp [ysLoad, hXsLen]
          have hGetD : envGet (ysLoad ++ env) (vD + nA + 5) = .v128 (rb.readXmm info.regXmm) := by rw [show vD + nA + 5 = vD + ysLoad.length by rw [hYsLen, Nat.add_assoc], envGet_append_shift]; simpa [x86LocEnv] using hag (.xmm info.regXmm) vD hLkD
          obtain ⟨hTab, hRel⟩ := x86Raw_sseBit ctx.v4Cfg sop (rb.readXmm info.regXmm) v128
          have hRawWp := wpOps_isaRaw_ditSafe_det ctx (sseBitRawIdV4 sop) .v128 [vD + nA + 5, 0] (.v128 vOut) [] (ysLoad ++ env) k hTab (by rw [envGetList, List.map_cons, List.map_cons, List.map_nil, hGetD]; simpa [ysLoad, cert_envGet_zero] using hRel)
          refine ⟨pc + BitVec.ofNat 64 bs.length, rb.writeXmm info.regXmm vOut, .v128 vOut :: (ysLoad ++ env), ?_,
            by change wpOps x86V4Arch ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.isaRaw (sseBitRawIdV4 sop) [vD + nA + 5, 0]] (ysLoad ++ env) k ⊢ _; simpa [cert_wpOps_nil] using hRawWp,
            by simpa [List.cons_append] using cert_envAgrees_xmm hag (n := nA + 6) (xs := .v128 vOut :: ysLoad) (by simp [hYsLen]) rfl, rfl⟩
          exact cert_reaches_strip_agreeExcept (X86.Reaches.step_mem_read hext hpos hle15 hdec (hdet := disp32ExtInfo_isNondetHw info disp) (hnoHi32 := disp32ExtInfo_mayUndefGprHi32 info disp) (hnoLdmxcsr := disp32ExtInfo_isLdmxcsr info disp) fun s hRun hRipS hRb hCan hRead => by
            have hLen16 : memBs.length = 16 := by simpa [MemW.bytes] using hMemLen
            have hRm : X86.readXmmRm128 s (.mem (info.mkAddr disp)) bs.length true = .ok v128 := by simp [X86.readXmmRm128, X86.readMem128, hEffS s hRipS hRb, show (eff &&& 0xf#64) = 0#64 from beq_iff_eq.mp hAl, bne_self_eq_false, Bool.and_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLen16 ▸ hCan, cert_read128_of_memBs hLen16 hRead, v128]
            subst hRb; cases sop <;> (simp only [Disp32ExtInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalSseBitwise, evalSseBitV4, hRm, X86.EvalResult.pure, hRun, hRipS, X86Regs.ofState, X86.CpuState.setRip, X86.CpuState.writeXmm, X86.CpuState.readXmm, X86Regs.writeXmm, X86Regs.readXmm, vOut]))
      | aluRegMem op sz =>
          rw [hOp] at hStep; dsimp only at hStep; split_step; rename_i vD hLkD
          split at hStep
          · cases hStep
          · rename_i vCin? hCin
            generalize hT : truncGprSizeOps sz (vD + nA + 1) = tTup at hStep; rcases tTup with ⟨tOps, nT, vA⟩
            cases hC : aluCoreOps op (opSizeW sz) vA nT (vCin?.map (· + nA + 1 + nT)) with
              | none => rw [hC] at hStep; cases hStep
              | some cTup =>
                  rcases cTup with ⟨cOps, nC, vRes, vCf, vPf, vZf, vSf, vOf⟩; rw [hC] at hStep; dsimp only at hStep
                  have hCinVal : ∀ (rb : X86Regs) (env pfx : List Val), x86EnvAgrees m.toMap env rb → pfx.length = nA + 1 + nT →
                      ∀ v, vCin?.map (· + nA + 1 + nT) = some v → envGet (pfx ++ env) v = .bool rb.rflags.cf := fun rb env pfx hag hPL v hv => by
                    cases hIsC : (op == .adc || op == .sbb)
                    · simp [hIsC] at hCin; subst hCin; cases hv
                    · simp only [hIsC, ↓reduceIte] at hCin
                      cases hLkC : m.lookup (.flag .cf) with
                      | none => simp [hLkC] at hCin
                      | some vc => simp only [hLkC, Option.some.injEq] at hCin; subst hCin; simp only [Option.map_some, Option.some.injEq] at hv; subst hv
                                   rw [show vc + nA + 1 + nT = vc + pfx.length by rw [hPL]; ac_rfl, envGet_append_shift]; simpa [x86LocEnv] using hag (.flag .cf) vc hLkC
                  by_cases hIsCmp : (op == .cmp) = true
                  · have hCmpEq : op = .cmp := by cases op <;> first | rfl | exact absurd hIsCmp (by decide)
                    subst hCmpEq; simp only [show (X86.AluOp.cmp == .cmp) = true from rfl, ↓reduceIte] at hStep; unpack_step
                    rw [show aOps ++ [.load (opSizeMemW sz) 0] ++ tOps ++ cOps = aOps ++ (.load (opSizeMemW sz) 0 :: (tOps ++ cOps)) by simp [List.append_assoc]]
                    refine cert_l1_mem_load_undef ctx (mw := opSizeMemW sz) hext hpos hle15 hdec (hdet := disp32ExtInfo_isNondetHw info disp) (hnoHi32 := disp32ExtInfo_mayUndefGprHi32 info disp) (hnoLdmxcsr := disp32ExtInfo_isLdmxcsr info disp) fun rb env k hG hag => ?_
                    obtain ⟨eff, xsA, hXsLen, hWpA, hEffS⟩ := hEvalAddr rb env k (.load (opSizeMemW sz) 0 :: (tOps ++ cOps)) hG hag
                    refine ⟨eff, xsA, hWpA, fun memBs hMemLen => ?_⟩
                    obtain ⟨bW, hValDec, hReadMem⟩ := cert_decodeLE_readOpSize hMemLen
                    let pfx1 : List Val := Val.decodeLE (opSizeMemW sz) memBs :: .int .w64 eff :: xsA; have hPfx1Len : pfx1.length = nA + 1 := by simp [pfx1, hXsLen]
                    have hGetD : envGet (pfx1 ++ env) (vD + nA + 1) = .int .w64 (rb.readReg64 info.regGpr) := by rw [show vD + nA + 1 = vD + pfx1.length by rw [hPfx1Len, Nat.add_assoc], envGet_append_shift]; simpa [x86LocEnv] using hag (.gpr info.regGpr) vD hLkD
                    have hTr := cert_wpOps_truncGprSizeOps ctx sz (vD + nA + 1) (rb.readReg64 info.regGpr) (env := pfx1 ++ env) (rest := cOps) (k := k) hGetD
                    rw [hT] at hTr; dsimp only at hTr; obtain ⟨xsT, hXsTLen, hWpT, hGetA⟩ := hTr
                    have hGetB : envGet (xsT ++ pfx1 ++ env) nT = .int (opSizeW sz) bW := by rw [List.append_assoc, cert_envGet_append_ge (by omega), show nT - xsT.length = 0 by omega]; simpa [pfx1] using hValDec
                    obtain ⟨xsC, hXsCLen, hWpC, _, hCf, hPf, hZf, hSf, hOf⟩ := cert_wpOps_aluCoreOps ctx (op := .cmp) (sz := sz) (a := (rb.readReg64 info.regGpr).truncate (opSizeW sz).bits) (b := bW) (cin := rb.rflags.cf) (rest := []) (k := k) hC (by simpa [List.append_assoc] using hGetA) hGetB (fun v hv => hCinVal rb env (xsT ++ pfx1) hag (by simp [hXsTLen, hPfx1Len]; omega) v hv)
                    rcases cert_evalAlu_core_match .cmp sz ((rb.readReg64 info.regGpr).truncate (opSizeW sz).bits) bW rb.rflags.cf rb.rflags.df with ⟨_, hmCf, hmPf, hmZf, hmSf, hmOf, hmDf, _, _⟩
                    let pCmp := X86.computeSub sz (((rb.readReg64 info.regGpr).truncate (opSizeW sz).bits).zeroExtend 64) (bW.zeroExtend 64) false rb.rflags.df
                    refine ⟨rb.setRFlags pCmp.2, 0#16, X86.RFlagsMask.none, fun s hRun hRipS hRb hCan hRead => by
                      have hRSpec := (cert_rmRegOfSize_spec s (sz := sz) (dst := if sz == .B8 then .reg8 (Reg8.lowOfReg64 info.regGpr) else .reg info.regGpr) (d := info.regGpr) (n := bs.length) (cert_rmRegOfSize_low sz info.regGpr)).1
                      rw [show s.readReg64 info.regGpr = rb.readReg64 info.regGpr by rw [← hRb]; rfl] at hRSpec
                      (simp only [Disp32ExtInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalAlu, X86.readOperand, hEffS s hRipS hRb, hReadMem s.mem eff hCan hRead, hRSpec, show s.rflags.df = rb.rflags.df by rw [← hRb]; rfl, X86.CpuState.setRip, X86.CpuState.setRFlags, X86Regs.setRFlags, hRun, hRipS, ← hRb, X86Regs.ofState, pCmp]),
                      fun rbF hAg => ⟨xsC ++ xsT ++ pfx1 ++ env,
                        X86.Entails.of_eq (by rw [show Val.decodeLE (opSizeMemW sz) memBs :: .int .w64 eff :: (xsA ++ env) = pfx1 ++ env by simp [pfx1], hWpT, show cOps = cOps ++ [] by simp, ← List.append_assoc, hWpC, cert_wpOps_nil]; simp [List.append_assoc]),
                        by simpa [List.append_assoc, SymLocs.killAll] using cert_envAgrees_killAf_flags (n := nA + 1 + nT + nC) (xs := xsC ++ xsT ++ pfx1) hag (by simp [hXsCLen, hXsTLen, hPfx1Len]; omega) hAg ⟨rfl, rfl, rfl, rfl, rfl⟩ (by simpa [List.append_assoc] using hCf) (by simpa [List.append_assoc] using hPf) (by simpa [List.append_assoc] using hZf) (by simpa [List.append_assoc] using hSf) (by simpa [List.append_assoc] using hOf) hmCf hmPf hmZf hmSf hmOf hmDf⟩⟩
                  · simp only [hIsCmp, Bool.false_eq_true, ↓reduceIte] at hStep
                    generalize hW : writeGprSizeOps sz (vD + nA + 1 + nT + nC) vRes = wTup at hStep; rcases wTup with ⟨wOps, nW, vNew⟩; unpack_step
                    rw [show aOps ++ [.load (opSizeMemW sz) 0] ++ tOps ++ cOps ++ wOps = aOps ++ (.load (opSizeMemW sz) 0 :: (tOps ++ cOps ++ wOps)) by simp [List.append_assoc]]
                    refine cert_l1_mem_load_undef ctx (mw := opSizeMemW sz) hext hpos hle15 hdec (hdet := disp32ExtInfo_isNondetHw info disp) (hnoHi32 := disp32ExtInfo_mayUndefGprHi32 info disp) (hnoLdmxcsr := disp32ExtInfo_isLdmxcsr info disp) fun rb env k hG hag => ?_
                    obtain ⟨eff, xsA, hXsLen, hWpA, hEffS⟩ := hEvalAddr rb env k (.load (opSizeMemW sz) 0 :: (tOps ++ cOps ++ wOps)) hG hag
                    refine ⟨eff, xsA, hWpA, fun memBs hMemLen => ?_⟩
                    obtain ⟨bW, hValDec, hReadMem⟩ := cert_decodeLE_readOpSize hMemLen
                    let pfx1 : List Val := Val.decodeLE (opSizeMemW sz) memBs :: .int .w64 eff :: xsA; have hPfx1Len : pfx1.length = nA + 1 := by simp [pfx1, hXsLen]
                    have hGetD : envGet (pfx1 ++ env) (vD + nA + 1) = .int .w64 (rb.readReg64 info.regGpr) := by rw [show vD + nA + 1 = vD + pfx1.length by rw [hPfx1Len, Nat.add_assoc], envGet_append_shift]; simpa [x86LocEnv] using hag (.gpr info.regGpr) vD hLkD
                    have hTr := cert_wpOps_truncGprSizeOps ctx sz (vD + nA + 1) (rb.readReg64 info.regGpr) (env := pfx1 ++ env) (rest := cOps ++ wOps) (k := k) hGetD
                    rw [hT] at hTr; dsimp only at hTr; obtain ⟨xsT, hXsTLen, hWpT, hGetA⟩ := hTr
                    have hGetB : envGet (xsT ++ pfx1 ++ env) nT = .int (opSizeW sz) bW := by rw [List.append_assoc, cert_envGet_append_ge (by omega), show nT - xsT.length = 0 by omega]; simpa [pfx1] using hValDec
                    let aW := (rb.readReg64 info.regGpr).truncate (opSizeW sz).bits
                    obtain ⟨xsC, hXsCLen, hWpC, hRes, hCf, hPf, hZf, hSf, hOf⟩ := cert_wpOps_aluCoreOps ctx (op := op) (sz := sz) (a := aW) (b := bW) (cin := rb.rflags.cf) (rest := wOps) (k := k) hC (by simpa [List.append_assoc] using hGetA) hGetB (fun v hv => hCinVal rb env (xsT ++ pfx1) hag (by simp [hXsTLen, hPfx1Len]; omega) v hv)
                    let pfxC := xsC ++ xsT ++ pfx1; have hPfxCLen : pfxC.length = nA + 1 + nT + nC := by simp [pfxC, hXsCLen, hXsTLen, hPfx1Len]; omega
                    have hGetDOld : envGet (pfxC ++ env) (vD + nA + 1 + nT + nC) = .int .w64 (rb.readReg64 info.regGpr) := by rw [show vD + nA + 1 + nT + nC = vD + pfxC.length by rw [hPfxCLen]; ac_rfl, envGet_append_shift]; simpa [x86LocEnv] using hag (.gpr info.regGpr) vD hLkD
                    have hWr := cert_wpOps_writeGprSizeOps ctx sz (vD + nA + 1 + nT + nC) vRes (rb.readReg64 info.regGpr) (certAluResW op (opSizeW sz) aW bW rb.rflags.cf) (env := pfxC ++ env) (rest := []) (k := k) hGetDOld (by simpa [pfxC, List.append_assoc] using hRes)
                    rw [hW] at hWr; dsimp only at hWr; obtain ⟨xsW, hXsWLen, hWpW, hGetNew⟩ := hWr
                    rcases cert_evalAlu_core_match op sz aW bW rb.rflags.cf rb.rflags.df with ⟨hmRes, hmCf, hmPf, hmZf, hmSf, hmOf, hmDf, _, _⟩
                    let res64 := certRes64 (rb.readReg64 info.regGpr) sz (certAluResW op (opSizeW sz) aW bW rb.rflags.cf); let q := certAluQuad op sz aW bW rb.rflags.cf rb.rflags.df
                    refine ⟨(rb.writeReg64 info.regGpr res64).setRFlags q.2.1, 0#16, q.2.2.1, fun s hRun hRipS hRb hCan hRead => ?_, fun rbF hAg => ⟨xsW ++ pfxC ++ env, ?_, ?_⟩⟩
                    · have hRbSrc : X86.readOperand s sz (.mem (info.mkAddr disp)) bs.length = .ok (bW.zeroExtend 64) := by simp [X86.readOperand, hEffS s hRipS hRb, hReadMem s.mem eff hCan hRead]
                      have hRSpec := cert_rmRegOfSize_spec s (sz := sz) (dst := if sz == .B8 then .reg8 (Reg8.lowOfReg64 info.regGpr) else .reg info.regGpr) (d := info.regGpr) (n := bs.length) (cert_rmRegOfSize_low sz info.regGpr)
                      have hRaDst : X86.readRmOperand s sz (if sz == .B8 then .reg8 (Reg8.lowOfReg64 info.regGpr) else .reg info.regGpr) bs.length = .ok (aW.zeroExtend 64) := by rw [hRSpec.1, show s.readReg64 info.regGpr = rb.readReg64 info.regGpr by rw [← hRb]; rfl]
                      have hWrtD : X86.writeRmOperand s sz (if sz == .B8 then .reg8 (Reg8.lowOfReg64 info.regGpr) else .reg info.regGpr) ((certAluResW op (opSizeW sz) aW bW rb.rflags.cf).zeroExtend 64) bs.length = .ok (s.writeReg64 info.regGpr res64) := by
                        simpa [show s.readReg64 info.regGpr = rb.readReg64 info.regGpr by rw [← hRb]; rfl, res64] using hRSpec.2 (certAluResW op (opSizeW sz) aW bW rb.rflags.cf)
                      have hNeCmp : op ≠ .cmp := fun he => by subst he; exact absurd (show (X86.AluOp.cmp == .cmp) = true from rfl) hIsCmp
                      cases op <;> try exact absurd rfl hNeCmp
                      all_goals ((simp only [Disp32ExtInfo.mkInstr, hOp] at hmRes ⊢; dsimp only [X86.execInstPure, X86.execInstWithSvc] at hmRes ⊢; simp only [X86.evalAlu, hRaDst, hRbSrc, show s.rflags.df = rb.rflags.df by rw [← hRb]; rfl, show s.rflags.cf = rb.rflags.cf by rw [← hRb]; rfl, q, certAluQuad] at hmRes ⊢); rw [hmRes, hWrtD]; simp [X86.CpuState.setRip, X86.CpuState.setRFlags, X86Regs.setRFlags, X86Regs.writeReg64, X86.CpuState.writeReg64, hRun, hRipS, ← hRb, X86Regs.ofState])
                    · exact X86.Entails.of_eq (by rw [show Val.decodeLE (opSizeMemW sz) memBs :: .int .w64 eff :: (xsA ++ env) = pfx1 ++ env by simp [pfx1], show tOps ++ cOps ++ wOps = tOps ++ (cOps ++ wOps) by simp [List.append_assoc], hWpT, ← List.append_assoc, hWpC, show xsC ++ (xsT ++ pfx1 ++ env) = pfxC ++ env by simp [pfxC, List.append_assoc], show wOps = wOps ++ [] by simp, hWpW, cert_wpOps_nil]; simp [List.append_assoc])
                    · have hSh : ∀ v, envGet ((xsW ++ pfxC) ++ env) (v + nW) = envGet (xsC ++ (xsT ++ pfx1 ++ env)) v := fun v => by rw [List.append_assoc, show v + nW = v + xsW.length by rw [hXsWLen], envGet_append_shift, show pfxC ++ env = xsC ++ (xsT ++ pfx1 ++ env) by simp [pfxC, List.append_assoc]]
                      simpa [List.append_assoc, List.map, SymLocs.killAll] using cert_envAgrees_killAf_reg_flags (n := nA + 1 + nT + nC + nW) (xs := xsW ++ pfxC) hag (by simp [hXsWLen, hPfxCLen]; omega) hAg (certAluQuad_noU op sz aW bW rb.rflags.cf rb.rflags.df) (by rw [List.append_assoc]; exact hGetNew) (by rw [hSh]; exact hCf) (by rw [hSh]; exact hPf) (by rw [hSh]; exact hZf) (by rw [hSh]; exact hSf) (by rw [hSh]; exact hOf) hmCf hmPf hmZf hmSf hmOf hmDf
      | aluMemReg op sz isLock =>
          rw [hOp] at hStep; dsimp only at hStep; split_step; split_step; rename_i vS hLkS
          by_cases hIsCmp : (op == .cmp) = true
          · have hCmpEq : op = .cmp := by cases op <;> first | rfl | exact absurd hIsCmp (by decide)
            subst hCmpEq; simp only [show (X86.AluOp.cmp == .cmp) = true from rfl, ↓reduceIte] at hStep
            generalize hB : truncGprSizeOps sz (vS + nA + 1) = bTup at hStep; rcases bTup with ⟨bOps, nB, vb⟩
            cases hC : aluCoreOps .cmp (opSizeW sz) nB vb none with
            | none => rw [hC] at hStep; cases hStep
            | some cTup =>
                rcases cTup with ⟨cOps, nC, _, vCf, vPf, vZf, vSf, vOf⟩; rw [hC] at hStep; unpack_step
                rw [show aOps ++ [.load (opSizeMemW sz) 0] ++ bOps ++ cOps = aOps ++ (.load (opSizeMemW sz) 0 :: (bOps ++ cOps)) by simp [List.append_assoc]]
                refine cert_l1_mem_load_undef ctx (mw := opSizeMemW sz) hext hpos hle15 hdec (hdet := disp32ExtInfo_isNondetHw info disp) (hnoHi32 := disp32ExtInfo_mayUndefGprHi32 info disp) (hnoLdmxcsr := disp32ExtInfo_isLdmxcsr info disp) fun rb env k hG hag => ?_
                obtain ⟨eff, xsA, hXsLen, hWpA, hEffS⟩ := hEvalAddr rb env k (.load (opSizeMemW sz) 0 :: (bOps ++ cOps)) hG hag
                refine ⟨eff, xsA, hWpA, fun memBs hMemLen => ?_⟩
                obtain ⟨aW, hValDec, hReadMem⟩ := cert_decodeLE_readOpSize hMemLen
                let pfx1 : List Val := Val.decodeLE (opSizeMemW sz) memBs :: .int .w64 eff :: xsA; have hPfx1Len : pfx1.length = nA + 1 := by simp [pfx1, hXsLen]
                have hGetS : envGet (pfx1 ++ env) (vS + nA + 1) = .int .w64 (rb.readReg64 info.regGpr) := by rw [show vS + nA + 1 = vS + pfx1.length by rw [hPfx1Len, Nat.add_assoc], envGet_append_shift]; simpa [x86LocEnv] using hag (.gpr info.regGpr) vS hLkS
                have hTr := cert_wpOps_truncGprSizeOps ctx sz (vS + nA + 1) (rb.readReg64 info.regGpr) (env := pfx1 ++ env) (rest := cOps) (k := k) hGetS
                rw [hB] at hTr; dsimp only at hTr; obtain ⟨xsB, hXsBLen, hWpB, hGetB⟩ := hTr
                have hGetA : envGet (xsB ++ pfx1 ++ env) nB = .int (opSizeW sz) aW := by rw [List.append_assoc, cert_envGet_append_ge (by omega), show nB - xsB.length = 0 by omega]; simpa [pfx1] using hValDec
                let bW := (rb.readReg64 info.regGpr).truncate (opSizeW sz).bits
                obtain ⟨xsC, hXsCLen, hWpC, _, hCf, hPf, hZf, hSf, hOf⟩ := cert_wpOps_aluCoreOps ctx (op := .cmp) (sz := sz) (a := aW) (b := bW) (cin := false) (rest := []) (k := k) hC hGetA (by simpa [List.append_assoc] using hGetB) (by intro _ h; cases h)
                rcases cert_evalAlu_core_match .cmp sz aW bW false rb.rflags.df with ⟨_, hmCf, hmPf, hmZf, hmSf, hmOf, hmDf, _, _⟩
                let pCmp := X86.computeSub sz (aW.zeroExtend 64) (bW.zeroExtend 64) false rb.rflags.df
                refine ⟨rb.setRFlags pCmp.2, 0#16, X86.RFlagsMask.none, fun s hRun hRipS hRb hCan hRead => by
                  have hRSpec := (cert_rmRegOfSize_spec s (sz := sz) (dst := if sz == .B8 then .reg8 (Reg8.lowOfReg64 info.regGpr) else .reg info.regGpr) (d := info.regGpr) (n := bs.length) (cert_rmRegOfSize_low sz info.regGpr)).1
                  rw [show s.readReg64 info.regGpr = rb.readReg64 info.regGpr by rw [← hRb]; rfl] at hRSpec
                  have hRbSrc : X86.readOperand s sz (if sz == .B8 then .reg8 (Reg8.lowOfReg64 info.regGpr) else .reg info.regGpr) bs.length = .ok (bW.zeroExtend 64) := by cases sz <;> exact hRSpec
                  cases isLock <;> (simp only [Disp32ExtInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalAlu, X86.readRmOperand, hEffS s hRipS hRb, hReadMem s.mem eff hCan hRead, hRbSrc, show s.rflags.df = rb.rflags.df by rw [← hRb]; rfl, X86.CpuState.setRip, X86.CpuState.setRFlags, X86Regs.setRFlags, hRun, hRipS, ← hRb, X86Regs.ofState, pCmp]),
                  fun rbF hAg => ⟨xsC ++ xsB ++ pfx1 ++ env,
                    X86.Entails.of_eq (by rw [show Val.decodeLE (opSizeMemW sz) memBs :: .int .w64 eff :: (xsA ++ env) = pfx1 ++ env by simp [pfx1], hWpB, show cOps = cOps ++ [] by simp, ← List.append_assoc, hWpC, cert_wpOps_nil]; simp [List.append_assoc]),
                    by simpa [List.append_assoc, SymLocs.killAll] using cert_envAgrees_killAf_flags (n := nA + 1 + nB + nC) (xs := xsC ++ xsB ++ pfx1) hag (by simp [hXsCLen, hXsBLen, hPfx1Len]; omega) hAg ⟨rfl, rfl, rfl, rfl, rfl⟩ (by simpa [List.append_assoc] using hCf) (by simpa [List.append_assoc] using hPf) (by simpa [List.append_assoc] using hZf) (by simpa [List.append_assoc] using hSf) (by simpa [List.append_assoc] using hOf) hmCf hmPf hmZf hmSf hmOf hmDf⟩⟩
          · simp only [hIsCmp, Bool.false_eq_true, ↓reduceIte] at hStep; split_step; rename_i rop hRop
            generalize hB : truncGprSizeOps sz (vS + nA) = bTup at hStep; rcases bTup with ⟨bOps, nB, vb⟩
            cases hC : aluCoreOps op (opSizeW sz) 0 (vb + 1) none with
            | none => rw [hC] at hStep; cases hStep
            | some cTup =>
                rcases cTup with ⟨cOps, nC, _, vCf, vPf, vZf, vSf, vOf⟩; rw [hC] at hStep; unpack_step
                rw [show aOps ++ bOps ++ [.rmwAtm rop (opSizeMemW sz) .seqCst nB vb] ++ cOps = (aOps ++ bOps) ++ (.rmwAtm rop (opSizeMemW sz) .seqCst nB vb :: cOps) by simp [List.append_assoc]]
                refine cert_l1_mem_rmw_undef ctx (mw := opSizeMemW sz) hext hpos hle15 hdec (hdet := disp32ExtInfo_isNondetHw info disp) (hnoHi32 := disp32ExtInfo_mayUndefGprHi32 info disp) (hnoLdmxcsr := disp32ExtInfo_isLdmxcsr info disp) fun rb env k hG hag => ?_
                obtain ⟨eff, xsA, hXsLen, hWpA, hEffS⟩ := hEvalAddr rb env k (bOps ++ (.rmwAtm rop (opSizeMemW sz) .seqCst nB vb :: cOps)) hG hag
                let pfxA : List Val := .int .w64 eff :: xsA; have hPfxALen : pfxA.length = nA := by simp [pfxA, hXsLen]
                have hGetS : envGet (pfxA ++ env) (vS + nA) = .int .w64 (rb.readReg64 info.regGpr) := by rw [← hPfxALen, envGet_append_shift]; simpa [x86LocEnv] using hag (.gpr info.regGpr) vS hLkS
                have hTr := cert_wpOps_truncGprSizeOps ctx sz (vS + nA) (rb.readReg64 info.regGpr) (env := pfxA ++ env) (rest := .rmwAtm rop (opSizeMemW sz) .seqCst nB vb :: cOps) (k := k) hGetS
                rw [hB] at hTr; dsimp only at hTr; obtain ⟨xsB, hXsBLen, hWpB, hGetB⟩ := hTr; let bW := (rb.readReg64 info.regGpr).truncate (opSizeW sz).bits
                refine ⟨eff, .int (opSizeW sz) bW, xsB ++ pfxA, by rw [List.append_assoc, hWpA]; simpa [pfxA, List.append_assoc] using hWpB,
                  by rw [List.append_assoc, cert_envGet_append_ge (by omega), show nB - xsB.length = 0 by omega]; rfl, by simpa [List.append_assoc] using hGetB, fun memBs hMemLen => ?_⟩
                obtain ⟨aW, hValDec, hReadMem⟩ := cert_decodeLE_readOpSize hMemLen
                let pfx2 : List Val := Val.decodeLE (opSizeMemW sz) memBs :: (xsB ++ pfxA); have hPfx2Len : pfx2.length = nA + nB + 1 := by simp [pfx2, hXsBLen, hPfxALen]; omega
                obtain ⟨xsC, hXsCLen, hWpC, _, hCf, hPf, hZf, hSf, hOf⟩ := cert_wpOps_aluCoreOps ctx (op := op) (sz := sz) (a := aW) (b := bW) (cin := false) (env := pfx2 ++ env) (rest := []) (k := k) hC (by simpa [pfx2, List.cons_append, cert_envGet_zero] using hValDec) (by simpa [pfx2, envGet_cons_succ, List.append_assoc] using hGetB) (by intro _ h; cases h)
                rcases cert_evalAlu_core_match op sz aW bW false rb.rflags.df with ⟨hmRes, hmCf, hmPf, hmZf, hmSf, hmOf, hmDf, _, _⟩
                have hRmwRes : evalRmwVal rop (opSizeMemW sz) (Val.decodeLE (opSizeMemW sz) memBs) (.int (opSizeW sz) bW) = .int (opSizeW sz) (certAluResW op (opSizeW sz) aW bW false) := by rw [hValDec]; exact cert_evalRmwVal_opSize_eq op rop hRop sz aW bW
                let q := certAluQuad op sz aW bW false rb.rflags.df
                refine ⟨rb.setRFlags q.2.1, 0#16, q.2.2.1, fun s hRun hRipS hRb hCanW hCanR hRead => ?_, fun rbF hAg =>
                  ⟨xsC ++ pfx2 ++ env, by simpa [pfx2, List.append_assoc, cert_wpOps_nil] using X86.Entails.of_eq hWpC,
                   by simpa [List.append_assoc, SymLocs.killAll] using cert_envAgrees_killAf_flags (n := nA + nB + 1 + nC) (xs := xsC ++ pfx2) hag (by simp [hXsCLen, hPfx2Len]; omega) hAg (certAluQuad_noU op sz aW bW false rb.rflags.df) (by simpa [List.append_assoc] using hCf) (by simpa [List.append_assoc] using hPf) (by simpa [List.append_assoc] using hZf) (by simpa [List.append_assoc] using hSf) (by simpa [List.append_assoc] using hOf) hmCf hmPf hmZf hmSf hmOf hmDf⟩⟩
                have hRa : X86.readRmOperand s sz (.mem (info.mkAddr disp)) bs.length = .ok (aW.zeroExtend 64) := by simp [X86.readRmOperand, hEffS s hRipS hRb, hReadMem s.mem eff (by rwa [hMemLen] at hCanR) hRead]
                have hRSpec := (cert_rmRegOfSize_spec s (sz := sz) (dst := if sz == .B8 then .reg8 (Reg8.lowOfReg64 info.regGpr) else .reg info.regGpr) (d := info.regGpr) (n := bs.length) (cert_rmRegOfSize_low sz info.regGpr)).1
                rw [show s.readReg64 info.regGpr = rb.readReg64 info.regGpr by rw [← hRb]; rfl] at hRSpec
                have hRbSrc : X86.readOperand s sz (if sz == .B8 then .reg8 (Reg8.lowOfReg64 info.regGpr) else .reg info.regGpr) bs.length = .ok (bW.zeroExtend 64) := by cases sz <;> exact hRSpec
                have hWrt : X86.writeOpSize s.mem sz eff ((certAluResW op (opSizeW sz) aW bW false).zeroExtend 64) = some (s.mem.writeBytes eff (Val.encodeLE (opSizeMemW sz) (evalRmwVal rop (opSizeMemW sz) (Val.decodeLE (opSizeMemW sz) memBs) (.int (opSizeW sz) bW)))) := by
                  rw [hRmwRes]; exact cert_writeOpSize_eq_writeBytes_encodeLE s.mem sz eff _ (by rw [hRmwRes, Val.encodeLE_length, show (opSizeMemW sz).bytes = sz.bytes by cases sz <;> rfl] at hCanW; exact hCanW)
                rw [show X86.execInstPure (info.mkInstr disp) bs.length s = X86.evalAlu op sz (.mem (info.mkAddr disp)) (if sz == .B8 then .reg8 (Reg8.lowOfReg64 info.regGpr) else .reg info.regGpr) bs.length s by cases isLock <;> (simp only [Disp32ExtInfo.mkInstr, hOp, Bool.false_eq_true, ↓reduceIte]; rfl)]
                cases op <;> simp only [aluOpToRmw?, Option.some.injEq, reduceCtorEq] at hRop
                all_goals (dsimp only [q, certAluQuad] at hmRes ⊢; simp only [X86.evalAlu, hRa, hRbSrc, show s.rflags.df = rb.rflags.df by rw [← hRb]; rfl, hmRes, X86.writeRmOperand, hEffS s hRipS hRb, hWrt, hRun, hRipS, X86.CpuState.setMem, X86.CpuState.setRip, X86.CpuState.setRFlags]; subst hRb; simp [X86Regs.ofState, X86Regs.setRFlags])
      | cmpxchgMem sz isLock =>
          rw [hOp] at hStep; dsimp only at hStep; split_step
          exact stepCmpxchgAddrOps?_sound ctx hext hpos hle15 hdec (by intro s; cases isLock <;> (simp only [Disp32ExtInfo.mkInstr, hOp, Bool.false_eq_true, ↓reduceIte]; rfl)) (cert_rmRegOfSize_low sz info.regGpr) hEvalAddr hStep (disp32ExtInfo_isNondetHw info disp) (disp32ExtInfo_mayUndefGprHi32 info disp) (disp32ExtInfo_isLdmxcsr info disp)
      | movMemImm sz imm =>
          rw [hOp] at hStep; unpack_step
          refine hLiftStore (opSizeMemW sz) [constSizeOp sz imm] 1 0 rfl rfl fun rb env xsA eff k hag hXsLen hEffS => ?_
          let immW := imm.truncate (opSizeW sz).bits
          refine ⟨.int (opSizeW sz) immW :: .int .w64 eff :: xsA, .int (opSizeW sz) immW, by rw [List.cons_append, List.nil_append, cert_wpOps_constSizeOp]; simp only [wpOps, wpOp, cert_envGet_cons_succ, cert_envGet_cons_zero, Val.as64]; cases hlm : ctx.lm with | erased => rfl | traced => simp only [ctx.emitLeakTraced_eq hlm]; rfl, by simp [hXsLen], fun s hRun hRipS hRb hCan => ?_⟩
          have hW := cert_writeOpSize_eq_writeBytes_encodeLE s.mem sz eff immW (by rwa [show (opSizeMemW sz).bytes = sz.bytes by cases sz <;> rfl] at hCan)
          (simp only [Disp32ExtInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.readOperand, X86.writeRmOperand, hEffS s hRipS hRb, cert_and_opSizeMask sz imm, show (imm.truncate (opSizeW sz).bits) = immW from rfl, hW, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.setMem, hRun, hRipS])
          refine ⟨?_, ?_, by subst hRb; rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl
      | aluMemImm op sz imm isLock =>
          rw [hOp] at hStep; dsimp only at hStep; split_step; let bW := imm.truncate (opSizeW sz).bits; have hMaskB : imm &&& X86.opSizeMask sz = bW.zeroExtend 64 := cert_and_opSizeMask sz imm
          by_cases hIsCmp : (op == .cmp) = true
          · have hCmpEq : op = .cmp := by cases op <;> first | rfl | exact absurd hIsCmp (by decide)
            subst hCmpEq; simp only [show (X86.AluOp.cmp == .cmp) = true from rfl, ↓reduceIte] at hStep
            cases hC : aluCoreOps .cmp (opSizeW sz) 1 0 none with
            | none => rw [hC] at hStep; cases hStep
            | some cTup =>
                rcases cTup with ⟨cOps, nC, _, vCf, vPf, vZf, vSf, vOf⟩; rw [hC] at hStep; unpack_step
                rw [show aOps ++ [.load (opSizeMemW sz) 0, constSizeOp sz imm] ++ cOps = aOps ++ (.load (opSizeMemW sz) 0 :: constSizeOp sz imm :: cOps) by simp [List.append_assoc]]
                refine cert_l1_mem_load_undef ctx (mw := opSizeMemW sz) hext hpos hle15 hdec (hdet := disp32ExtInfo_isNondetHw info disp) (hnoHi32 := disp32ExtInfo_mayUndefGprHi32 info disp) (hnoLdmxcsr := disp32ExtInfo_isLdmxcsr info disp) fun rb env k hG hag => ?_
                obtain ⟨eff, xsA, hXsLen, hWpA, hEffS⟩ := hEvalAddr rb env k (.load (opSizeMemW sz) 0 :: constSizeOp sz imm :: cOps) hG hag
                refine ⟨eff, xsA, hWpA, fun memBs hMemLen => ?_⟩
                obtain ⟨aW, hValDec, hReadMem⟩ := cert_decodeLE_readOpSize hMemLen
                let pfx1 : List Val := .int (opSizeW sz) bW :: Val.decodeLE (opSizeMemW sz) memBs :: .int .w64 eff :: xsA; have hPfx1Len : pfx1.length = nA + 2 := by simp [pfx1, hXsLen]
                obtain ⟨xsC, hXsCLen, hWpC, _, hCf, hPf, hZf, hSf, hOf⟩ := cert_wpOps_aluCoreOps ctx (op := .cmp) (sz := sz) (a := aW) (b := bW) (cin := false) (env := pfx1 ++ env) (rest := []) (k := k) hC (by simpa [pfx1, List.cons_append, cert_envGet_cons_succ, cert_envGet_zero] using hValDec) rfl (by intro _ h; cases h)
                rcases cert_evalAlu_core_match .cmp sz aW bW false rb.rflags.df with ⟨_, hmCf, hmPf, hmZf, hmSf, hmOf, hmDf, _, _⟩
                let pCmp := X86.computeSub sz (aW.zeroExtend 64) (bW.zeroExtend 64) false rb.rflags.df
                refine ⟨rb.setRFlags pCmp.2, 0#16, X86.RFlagsMask.none, fun s hRun hRipS hRb hCan hRead => by
                  cases isLock <;> (simp only [Disp32ExtInfo.mkInstr, hOp]; dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalAlu, X86.readOperand, X86.readRmOperand, hEffS s hRipS hRb, hReadMem s.mem eff hCan hRead, hMaskB, show s.rflags.df = rb.rflags.df by rw [← hRb]; rfl, X86.CpuState.setRip, X86.CpuState.setRFlags, X86Regs.setRFlags, hRun, hRipS, ← hRb, X86Regs.ofState, pCmp]),
                  fun rbF hAg => ⟨xsC ++ pfx1 ++ env,
                    X86.Entails.of_eq (by rw [cert_wpOps_constSizeOp, show cOps = cOps ++ [] by simp, show Val.int (opSizeW sz) (imm.truncate (opSizeW sz).bits) :: Val.decodeLE (opSizeMemW sz) memBs :: .int .w64 eff :: (xsA ++ env) = pfx1 ++ env by simp [pfx1, bW], hWpC, cert_wpOps_nil]; simp [List.append_assoc]),
                    by simpa [List.append_assoc, SymLocs.killAll] using cert_envAgrees_killAf_flags (n := nA + 2 + nC) (xs := xsC ++ pfx1) hag (by simp [hXsCLen, hPfx1Len]; omega) hAg ⟨rfl, rfl, rfl, rfl, rfl⟩ (by simpa [List.append_assoc] using hCf) (by simpa [List.append_assoc] using hPf) (by simpa [List.append_assoc] using hZf) (by simpa [List.append_assoc] using hSf) (by simpa [List.append_assoc] using hOf) hmCf hmPf hmZf hmSf hmOf hmDf⟩⟩
          · simp only [hIsCmp, Bool.false_eq_true, ↓reduceIte] at hStep; split_step; rename_i rop hRop
            cases hC : aluCoreOps op (opSizeW sz) 0 1 none with
            | none => rw [hC] at hStep; cases hStep
            | some cTup =>
                rcases cTup with ⟨cOps, nC, _, vCf, vPf, vZf, vSf, vOf⟩; rw [hC] at hStep; unpack_step
                rw [show aOps ++ [constSizeOp sz imm, .rmwAtm rop (opSizeMemW sz) .seqCst 1 0] ++ cOps = (aOps ++ [constSizeOp sz imm]) ++ (.rmwAtm rop (opSizeMemW sz) .seqCst 1 0 :: cOps) by simp [List.append_assoc]]
                refine cert_l1_mem_rmw_undef ctx (mw := opSizeMemW sz) hext hpos hle15 hdec (hdet := disp32ExtInfo_isNondetHw info disp) (hnoHi32 := disp32ExtInfo_mayUndefGprHi32 info disp) (hnoLdmxcsr := disp32ExtInfo_isLdmxcsr info disp) fun rb env k hG hag => ?_
                obtain ⟨eff, xsA, hXsLen, hWpA, hEffS⟩ := hEvalAddr rb env k (constSizeOp sz imm :: .rmwAtm rop (opSizeMemW sz) .seqCst 1 0 :: cOps) hG hag
                let pfxA : List Val := .int (opSizeW sz) bW :: .int .w64 eff :: xsA; have hPfxALen : pfxA.length = nA + 1 := by simp [pfxA, hXsLen]
                refine ⟨eff, .int (opSizeW sz) bW, pfxA, by rw [List.append_assoc, List.cons_append, List.nil_append, hWpA]; simpa [pfxA, List.append_assoc] using cert_wpOps_constSizeOp ctx sz imm (env := .int .w64 eff :: (xsA ++ env)) (rest := .rmwAtm rop (opSizeMemW sz) .seqCst 1 0 :: cOps) (k := k), rfl, rfl, fun memBs hMemLen => ?_⟩
                obtain ⟨aW, hValDec, hReadMem⟩ := cert_decodeLE_readOpSize hMemLen
                let pfx2 : List Val := Val.decodeLE (opSizeMemW sz) memBs :: pfxA; have hPfx2Len : pfx2.length = nA + 2 := by simp [pfx2, hPfxALen]
                obtain ⟨xsC, hXsCLen, hWpC, _, hCf, hPf, hZf, hSf, hOf⟩ := cert_wpOps_aluCoreOps ctx (op := op) (sz := sz) (a := aW) (b := bW) (cin := false) (env := pfx2 ++ env) (rest := []) (k := k) hC (by simpa [pfx2, List.cons_append, cert_envGet_zero] using hValDec) rfl (by intro _ h; cases h)
                rcases cert_evalAlu_core_match op sz aW bW false rb.rflags.df with ⟨hmRes, hmCf, hmPf, hmZf, hmSf, hmOf, hmDf, _, _⟩
                have hRmwRes : evalRmwVal rop (opSizeMemW sz) (Val.decodeLE (opSizeMemW sz) memBs) (.int (opSizeW sz) bW) = .int (opSizeW sz) (certAluResW op (opSizeW sz) aW bW false) := by rw [hValDec]; exact cert_evalRmwVal_opSize_eq op rop hRop sz aW bW
                let q := certAluQuad op sz aW bW false rb.rflags.df
                refine ⟨rb.setRFlags q.2.1, 0#16, q.2.2.1, fun s hRun hRipS hRb hCanW hCanR hRead => ?_, fun rbF hAg =>
                  ⟨xsC ++ pfx2 ++ env, by simpa [pfx2, List.append_assoc, cert_wpOps_nil] using X86.Entails.of_eq hWpC,
                   by simpa [List.append_assoc, SymLocs.killAll] using cert_envAgrees_killAf_flags (n := nA + 2 + nC) (xs := xsC ++ pfx2) hag (by simp [hXsCLen, hPfx2Len]; omega) hAg (certAluQuad_noU op sz aW bW false rb.rflags.df) (by simpa [List.append_assoc] using hCf) (by simpa [List.append_assoc] using hPf) (by simpa [List.append_assoc] using hZf) (by simpa [List.append_assoc] using hSf) (by simpa [List.append_assoc] using hOf) hmCf hmPf hmZf hmSf hmOf hmDf⟩⟩
                have hRa : X86.readRmOperand s sz (.mem (info.mkAddr disp)) bs.length = .ok (aW.zeroExtend 64) := by simp [X86.readRmOperand, hEffS s hRipS hRb, hReadMem s.mem eff (by rwa [hMemLen] at hCanR) hRead]
                have hWrt : X86.writeOpSize s.mem sz eff ((certAluResW op (opSizeW sz) aW bW false).zeroExtend 64) = some (s.mem.writeBytes eff (Val.encodeLE (opSizeMemW sz) (evalRmwVal rop (opSizeMemW sz) (Val.decodeLE (opSizeMemW sz) memBs) (.int (opSizeW sz) bW)))) := by
                  rw [hRmwRes]; exact cert_writeOpSize_eq_writeBytes_encodeLE s.mem sz eff _ (by rw [hRmwRes, Val.encodeLE_length, show (opSizeMemW sz).bytes = sz.bytes by cases sz <;> rfl] at hCanW; exact hCanW)
                rw [show X86.execInstPure (info.mkInstr disp) bs.length s = X86.evalAlu op sz (.mem (info.mkAddr disp)) (.imm imm) bs.length s by cases isLock <;> (simp only [Disp32ExtInfo.mkInstr, hOp, Bool.false_eq_true, ↓reduceIte]; rfl)]
                cases op <;> simp only [aluOpToRmw?, Option.some.injEq, reduceCtorEq] at hRop
                all_goals (dsimp only [q, certAluQuad] at hmRes ⊢; simp only [X86.evalAlu, X86.readOperand, hRa, hMaskB, show s.rflags.df = rb.rflags.df by rw [← hRb]; rfl, hmRes, X86.writeRmOperand, hEffS s hRipS hRb, hWrt, hRun, hRipS, X86.CpuState.setMem, X86.CpuState.setRip, X86.CpuState.setRFlags]; subst hRb; simp [X86Regs.ofState, X86Regs.setRFlags])
      | sseMovqLoad | ssePackedIntMem _ | ssePackedIntExtMem _
      | vexMoveLoad _ _ | vexMoveStore _ _ | vexBitwiseMem _ _
      | vexPackedIntMem _ _ | vexPackedIntExtMem _ _ | vexBlendImmMem _ _ _
      | vexBroadcastMem _ _ | vexPermMem _ _ | vexTestMem _ =>
          simp [isAvxOp, hOp] at hAvx

/-- Soundness of `stepAbs32sMovMemImm?` (`[48?] C7 /0 [mem], imm32s`). -/
public theorem stepAbs32sMovMemImm?_sound (ctx : X86L1Ctx x86V4Arch)
    {pc imm : BitVec 64} {bs : List (BitVec 8)} {symId : SymId} {sz : OpSize} {addr : X86.MemAddr}
    {m mNext : SymLocs} {rspAllocaOff? : Option Int} {nPush : Nat} {expOps : List Op}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov sz (.mem addr) (.imm imm), bs.length))
    (hImm : imm = ctx.envCtx.symAddr symId)
    (hStep : stepAbs32sMovMemImm? m rspAllocaOff? symId sz addr = some (expOps, nPush, mNext)) :
    X86L1StepSimG ctx (X86.codeAt pc bs) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  unfold stepAbs32sMovMemImm? at hStep
  cases hAddr : memAddrOps m rspAllocaOff? addr with
  | none => rw [hAddr] at hStep; cases hStep
  | some pA =>
      rcases pA with ⟨aOps, nA⟩
      rw [hAddr] at hStep; dsimp only at hStep
      cases sz with
      | B8 | W16 => cases hStep
      | Q64 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, _, rfl⟩
          rw [show m.shift (nA + 1) = m.shift ([Op.pure (.symAddr symId 0) []].length + nA) by simp [Nat.add_comm]]
          refine cert_l1_sib_store ctx (mw := .w64) (pre := [.pure (.symAddr symId 0) []]) hext hpos hle15 hdec hAddr
            fun rb env xs k hSeg hRip hA32 hag hXsLen => ?_
          let eff := addrEff rb addr
          refine ⟨.int .w64 imm :: .int .w64 eff :: xs, .int .w64 imm, ?_, by simp [hXsLen]; omega, fun s hRun hRipS hRb hCan => ?_⟩
          · have hSym : x86V4Arch.symAddr ctx.envCtx symId = imm := hImm.symm
            simp only [List.cons_append, List.nil_append, cert_wpOps_pure_cons, CorePureOp.isDiv,
              evalCorePureOp, hSym, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
              wpOps, wpOp, cert_envGet_cons_succ, cert_envGet_cons_zero, Val.as64]; cases hlm : ctx.lm with | erased => rfl | traced => simp only [ctx.emitLeakTraced_eq hlm]; rfl
          · have hEff : X86.evalAddr s addr bs.length = eff := by
              rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
            have hMask : imm &&& X86.opSizeMask .Q64 = imm := by
              rw [show X86.opSizeMask .Q64 = BitVec.allOnes 64 by decide]; exact BitVec.and_allOnes
            have hW : X86.writeOpSize s.mem .Q64 eff imm =
                some (s.mem.writeBytes eff (Val.encodeLE .w64 (.int .w64 imm))) := by
              simpa [cert_zeroExtend64_eq, opSizeW, opSizeMemW] using
                cert_writeOpSize_eq_writeBytes_encodeLE s.mem .Q64 eff imm
                  (show s.mem.canWrite eff OpSize.Q64.bytes = true from hCan)
            (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.readOperand, X86.writeRmOperand, hEff,
              hMask, hW, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.setMem, hRun, hRipS])
            exact ⟨trivial, trivial, by subst hRb; rfl, rfl, trivial, trivial, trivial, trivial, trivial⟩
      | D32 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, _, rfl⟩
          rw [show m.shift (nA + 2) = m.shift ([Op.pure (.symAddr symId 0) [], Op.pure (.trunc .w64 .w32) [0]].length + nA) by simp [Nat.add_comm]]
          refine cert_l1_sib_store ctx (mw := .w32) (pre := [.pure (.symAddr symId 0) [], .pure (.trunc .w64 .w32) [0]])
            hext hpos hle15 hdec hAddr fun rb env xs k hSeg hRip hA32 hag hXsLen => ?_
          let eff := addrEff rb addr
          let imm32 := imm.truncate 32
          refine ⟨.int .w32 imm32 :: .int .w64 imm :: .int .w64 eff :: xs, .int .w32 imm32, ?_, by simp [hXsLen]; omega,
            fun s hRun hRipS hRb hCan => ?_⟩
          · have hSym : x86V4Arch.symAddr ctx.envCtx symId = imm := hImm.symm
            simp only [List.cons_append, List.nil_append, cert_wpOps_pure_cons, CorePureOp.isDiv,
              evalCorePureOp, hSym, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
              envGetList, List.map_cons, List.map_nil, argAt, List.getD,
              List.getElem?_cons_zero, Option.getD_some, Val.asInt, ↓reduceDIte, wpOps, wpOp,
              cert_envGet_cons_succ, cert_envGet_cons_zero, Val.as64]; cases hlm : ctx.lm with | erased => rfl | traced => simp only [ctx.emitLeakTraced_eq hlm]; rfl
          · have hEff : X86.evalAddr s addr bs.length = eff := by
              rw [cert_evalAddr_of_none s hSeg hRip hA32, cert_eff_eq_of_ofState hRb addr]
            have hMask : imm &&& X86.opSizeMask .D32 = imm32.zeroExtend 64 := cert_and_opSizeMask .D32 imm
            have hW : X86.writeOpSize s.mem .D32 eff (imm32.zeroExtend 64) =
                some (s.mem.writeBytes eff (Val.encodeLE .w32 (.int .w32 imm32))) :=
              cert_writeOpSize_eq_writeBytes_encodeLE s.mem .D32 eff imm32
                (show s.mem.canWrite eff OpSize.D32.bytes = true from hCan)
            (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp only [X86.readOperand, X86.writeRmOperand, hEff,
              hMask, hW, X86.EvalResult.pure, X86.CpuState.setRip, X86.CpuState.setMem, hRun, hRipS])
            exact ⟨trivial, trivial, by subst hRb; rfl, rfl, trivial, trivial, trivial, trivial, trivial⟩

/-- Unified dispatch proving that every accepted arm of `stepNormalInsn?` satisfies `X86L1StepSimG`
    by delegating directly to the modular steppers and `l1_rule_*` theorems. -/
public theorem stepNormalInsn?_sound (ctx : X86L1Ctx x86V4Arch)
    {cpu : Option X86.CpuProfile} {reqCpu : X86CpuReq}
    {pc : BitVec 64} {bs : List (BitVec 8)} {inst : X86.Instr}
    {m mNext : SymLocs} {depth nPush : Nat} {expOps : List Op}
    {rspAllocaOff? : Option Int}
    (hext : ctx.runCfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hcpu : reqCpu.holds cpu)
    (hStep : stepNormalInsn? ctx.lm m depth inst rspAllocaOff? reqCpu = some (expOps, nPush, mNext)) :
    X86L1StepSimG ctx (X86.codeAt pc bs ∗ cpuRes cpu) pc
      (fun rb _ => ∀ off, rspAllocaOff? = some off → rb.readReg64 .rsp = ctx.ab 0 + BitVec.ofInt 64 off)
      (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) m.toMap mNext.toMap expOps := by
  unfold stepNormalInsn? at hStep
  cases inst with
  | nop =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, _, rfl⟩
      exact l1Step_frame_codeCtx (cert_stepSim_to_guard (l1_rule_nop ctx hext hpos hle15 hdec))
  | alu op sz dst src =>
      cases h1 : stepAluInsn? m op sz dst src with
      | some r =>
          simp only [h1, Option.some.injEq] at hStep; subst hStep
          exact l1Step_frame_codeCtx (cert_stepSim_to_guard (stepAluInsn?_sound ctx hext hpos hle15 hdec h1))
      | none =>
          simp only [h1] at hStep
          exact l1Step_frame_codeCtx (stepAluExtInsn?_sound ctx hext hpos hle15 hdec (fun _ => rfl) hStep)
  | lockAlu op sz addr src =>
      dsimp only at hStep; split_step
      exact l1Step_frame_codeCtx (stepAluExtInsn?_sound ctx hext hpos hle15 hdec (fun _ => rfl) hStep)
  | lockIncDec op sz addr =>
      dsimp only at hStep; split_step
      exact l1Step_frame_codeCtx (stepUnaryMemIncDec_sound ctx hext hpos hle15 hdec (fun _ => rfl) hStep)
  | test sz lhs rhs =>
      cases h1 : stepTestInsn? m sz lhs rhs with
      | some r =>
          simp only [h1, Option.some.injEq] at hStep; subst hStep
          exact l1Step_frame_codeCtx (cert_stepSim_to_guard (stepTestInsn?_sound ctx hext hpos hle15 hdec h1))
      | none =>
          simp only [h1] at hStep
          exact l1Step_frame_codeCtx (stepTestMemInsn?_sound ctx hext hpos hle15 hdec hStep)
  | mov sz dst src => exact l1Step_frame_codeCtx (stepMovInsn?_sound ctx hext hpos hle15 hdec hStep)
  | movabs dst imm =>
      dsimp only at hStep
      split_step
      unpack_step
      rw [SymLocs.toMap_set, SymLocs.toMap_shift]
      exact l1Step_frame_codeCtx (cert_stepSim_to_guard (l1_rule_movabs_reg64_imm ctx hext hpos hle15 hdec))
  | movzx dstSz srcSz dst src => exact l1Step_frame_codeCtx (stepMovzxInsn?_sound ctx hext hpos hle15 hdec hStep)
  | movsx dstSz srcSz dst src => exact l1Step_frame_codeCtx (stepMovsxInsn?_sound ctx hext hpos hle15 hdec hStep)
  | movsxd dstSz dst src => exact l1Step_frame_codeCtx (stepMovsxdInsn?_sound ctx hext hpos hle15 hdec hStep)
  | lea sz dst addr => exact l1Step_frame_codeCtx (stepLeaInsn?_sound ctx hext hpos hle15 hdec hStep)
  | unary op sz dst => exact l1Step_frame_codeCtx (stepUnaryInsn?_sound ctx hext hpos hle15 hdec hStep)
  | shift op sz dst cnt => exact l1Step_frame_codeCtx (stepShiftInsn?_sound ctx hext hpos hle15 hdec hStep)
  | shld sz dst src cnt => exact l1Step_frame_codeCtx (cert_stepSim_to_guard (stepShldShrdInsn?_sound (isLeft := true) ctx hext hpos hle15 hdec hStep))
  | shrd sz dst src cnt => exact l1Step_frame_codeCtx (cert_stepSim_to_guard (stepShldShrdInsn?_sound (isLeft := false) ctx hext hpos hle15 hdec hStep))
  | imul2 _ _ _ | imul3 _ _ _ _ | mulDiv _ _ _ | signExt _ =>
      exact l1Step_frame_codeCtx (stepMulDivInsn?_sound ctx hext hpos hle15 hdec hStep)
  | ssePackedIntExt _ _ _ | vzeroupper
  | vexMoveLoad _ _ _ _ | vexMoveStore _ _ _ _
  | vexBitwise _ _ _ _ _ _ | vexPackedInt _ _ _ _ _ | vexPackedIntExt _ _ _ _ _
  | vexShiftImm _ _ _ _ _ | vexBlendImm _ _ _ _ _ _
  | vexBroadcast _ _ _ _ | vexPerm _ _ _ _ _ _ | vexTest _ _ _ _ =>
      exact stepAvxInsn?_sound ctx hext hpos hle15 hdec hcpu hStep
  | _ => exact l1Step_frame_codeCtx (stepMiscInsn?_sound ctx hext hpos hle15 hdec hStep)


end ProofLib.X86.Lowering
