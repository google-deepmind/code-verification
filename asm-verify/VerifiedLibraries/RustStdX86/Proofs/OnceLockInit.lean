/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec
public import VerifiedLibraries.RustStdX86.Proofs.RawVecGrowDefs
public import VerifiedLibraries.RustStdX86.Proofs.OnceLeaves
public import VerifiedLibraries.RustStdX86.Proofs.OnceCall

import ProofLib.Core.ABI.RodataRelocCore

import ProofLib.X86.Lowering.CertReloc
import ProofLib.Core.Object.ElfSliceRelocCore
import ProofLib.X86.Lowering.Placement
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
import VerifiedLibraries.RustStdX86.Proofs.StepExtras
import VerifiedLibraries.RustStdX86.Proofs.StepExtrasW5
import VerifiedLibraries.RustStdX86.Proofs.StepCommon

/-!
# `OnceLock::initialize` & Cold `stdin`/`stdout` Init Proofs (`VerifiedLibraries.RustStdX86.Proofs.OnceLockInit`)

Placement-generic symbolic execution of `OnceLock::initialize` (shared 84-byte proof for
`stdin::INSTANCE` and `STDOUT`, plus the 88-byte `STDOUT` cleanup initializer) and turnkey
cold-init theorems `stdin_cold_end_to_end_fnSpecAt` and `stdout_cold_end_to_end_fnSpecAt`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

-- ═════════════════════════════════════════════════════════════════════════════
-- 2. Shared 84-Byte `OnceLock::initialize` Proof (`stdin` & `stdout`) + 88-Byte `cleanup`
-- ═════════════════════════════════════════════════════════════════════════════

private theorem codeTargetBase_atom0 (pl : LinkPlacement) (id : AtomId) :
    pl.codeTargetBase (.atom id 0) = pl.atomAddr id := by
  simp [LinkPlacement.codeTargetBase, LinkPlacement.isUndefWeakTarget, LinkPlacement.targetBase]

private theorem le64_pow64_oli : 64 ≤ 2 ^ 64 :=
  Nat.le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by decide))

private theorem le_pow64_oli {n : Nat} (h : n ≤ 64) : n ≤ 2 ^ 64 :=
  Nat.le_trans h le64_pow64_oli

private theorem rflags_df_writeReg64 (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags.df = rb.rflags.df := rfl

private theorem sysvPreserved_gpr {rb rb' : X86Regs} (h : SysvPreserved sysv6Cc rb rb')
    {r : Reg64} (hr : X86Loc.gpr r ∈ sysv6Cc.preservedLocs) :
    rb'.readReg64 r = rb.readReg64 r := by
  have h1 := h.2.2 (.gpr r) hr
  simp only [x86LocEnv] at h1
  injection h1

private theorem matchVerbatimGap_drop_oli {n : Nat} {a s a' s' : List (BitVec 8)}
    (h : matchVerbatimGap n a s = some (a', s')) :
    a' = a.drop n ∧ s' = s.drop n := by
  induction n generalizing a s with
  | zero => simp [matchVerbatimGap] at h; exact ⟨h.1.symm, h.2.symm⟩
  | succ k ih =>
    cases a with
    | nil => simp [matchVerbatimGap] at h
    | cons ah at_ =>
      cases s with
      | nil => simp [matchVerbatimGap] at h
      | cons sh st =>
        simp only [matchVerbatimGap] at h
        split at h
        · exact ih h
        · cases h

private theorem checkGotWindow7_call_extract
    {kind : X86.Obj.RelocKind} {pc sBase gAddr : BitVec 64} {addend : Int}
    {a0 s0 s1 s2 s3 s4 s5 s6 : BitVec 8}
    (h : checkGotWindow7 kind pc sBase gAddr addend a0 0xff#8 0x15#8 s0 s1 s2 s3 s4 s5 s6 = true) :
    s0 = a0 ∧
    checkGotWindow6 kind pc sBase gAddr addend 0xff#8 0x15#8 s1 s2 s3 s4 s5 s6 = true := by
  have hdet : detectGotRelaxBytes 0xff#8 0x15#8 s1 s2 s6 (some a0) (some s0) =
      detectGotRelaxBytes 0xff#8 0x15#8 s1 s2 s6 none none := by
    simp [detectGotRelaxBytes]
  unfold checkGotWindow7 at h
  unfold checkGotWindow6
  rw [hdet] at h
  cases hd : detectGotRelaxBytes 0xff#8 0x15#8 s1 s2 s6 none none with
  | none =>
    rw [hd] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨h.1.1.1.1, ⟨⟨⟨h.1.1.1.2, h.1.1.2⟩, h.1.2⟩, h.2⟩⟩
  | some rk =>
    rw [hd] at h
    cases rk with
    | movToImm32 _ =>
      unfold detectGotRelaxBytes at hd; simp at hd; split at hd <;> simp at hd
    | movToLea | callAddr32 | callNop | jmpAddr32 | jmpNop =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1, h.2⟩

/-- Extract the preceding byte `s[r.offset - 3]` (`= a0`) AND the 6-byte `call [rip+got]`
    window `[s1..s6]` from `codeAtomRealizesBytes` when the target `.gotpcrel` is preceded only by
    non-GOT, non-TLS relocations ending at `≤ r.offset - 3`. -/
private theorem codeAtomRealizesBytes_got7_call {pl : LinkPlacement} {base : BitVec 64}
    {pos : Nat} {a s : List (BitVec 8)} {rs : List RelocSite}
    (h : codeAtomRealizesBytes pl base pos a s rs = true)
    (hsorted : rs.Pairwise (fun x y => x.offset < y.offset))
    (hnoTls : ∀ r' ∈ rs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    {r : RelocSite} (hr : r ∈ rs) (hgot : r.kind.isGotPcRel = true)
    (hPriorNotGot : ∀ r' ∈ rs, r'.offset < r.offset → r'.kind.isGotPcRel = false)
    (hClear3 : ∀ r' ∈ rs, r'.offset < r.offset → r'.offset + relocWidth r'.kind ≤ r.offset - 3)
    (hPos3 : pos ≤ r.offset - 3) (hOff3 : 3 ≤ r.offset)
    {a0 : BitVec 8}
    (hOrig : (a.drop (r.offset - 3 - pos)).take 3 = [a0, 0xff#8, 0x15#8]) :
    (s.drop (r.offset - 3 - pos)).take 1 = [a0] ∧
    ∃ s1 s2 s3 s4 s5 s6,
      (s.drop (r.offset - 2 - pos)).take 6 = [s1, s2, s3, s4, s5, s6] ∧
      checkGotWindow6 r.kind (base + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) (pl.gotSlot r.target) r.addend
        0xff#8 0x15#8 s1 s2 s3 s4 s5 s6 = true := by
  induction rs generalizing pos a s with
  | nil => cases hr
  | cons r0 rs ih =>
    rcases List.pairwise_cons.mp hsorted with ⟨hltRest, hsortedTail⟩
    unfold codeAtomRealizesBytes at h
    rcases List.mem_cons.mp hr with rfl | hrTail
    · simp only [hgot, ↓reduceIte, decide_eq_true (show r.offset ≥ 3 ∧ pos ≤ r.offset - 3 by omega)] at h
      split at h
      · rename_i a0' a1 a2 _ _ _ _ _ s0 s1 s2 s3 s4 s5 s6 _ hgap
        obtain ⟨haDrop, hsDrop⟩ := matchVerbatimGap_drop_oli hgap
        simp only [Bool.and_eq_true] at h
        have hdrop3 : (a.drop (r.offset - 3 - pos)).take 3 = [a0', a1, a2] := by
          have := congrArg (List.take 3) haDrop; simpa using this.symm
        rw [hOrig] at hdrop3
        have ha0Eq : a0' = a0 := by have := congrArg (fun l => l.getD 0 0#8) hdrop3; simpa using this.symm
        have ha1Eq : a1 = 0xff#8 := by have := congrArg (fun l => l.getD 1 0#8) hdrop3; simpa using this.symm
        have ha2Eq : a2 = 0x15#8 := by have := congrArg (fun l => l.getD 2 0#8) hdrop3; simpa using this.symm
        subst ha0Eq; subst ha1Eq; subst ha2Eq
        obtain ⟨hs0Eq, hchk6⟩ := checkGotWindow7_call_extract h.1
        rw [hs0Eq] at hsDrop
        have hsTake1 : (s.drop (r.offset - 3 - pos)).take 1 = [a0'] := by
          have := congrArg (List.take 1) hsDrop; simpa using this.symm
        have hsTake6 : (s.drop (r.offset - 2 - pos)).take 6 = [s1, s2, s3, s4, s5, s6] := by
          have := congrArg (fun l => (l.drop 1).take 6) hsDrop
          rw [List.drop_drop, show r.offset - 3 - pos + 1 = r.offset - 2 - pos by omega] at this
          simpa using this.symm
        exact ⟨hsTake1, s1, s2, s3, s4, s5, s6, hsTake6, hchk6⟩
      · cases h
    · have hlt0 : r0.offset < r.offset := hltRest r hrTail
      have hng0 : r0.kind.isGotPcRel = false := hPriorNotGot r0 (List.mem_cons_self ..) hlt0
      have hnt0 := hnoTls r0 (List.mem_cons_self ..)
      have hclr0 : r0.offset + relocWidth r0.kind ≤ r.offset - 3 :=
        hClear3 r0 (List.mem_cons_self ..) hlt0
      have hnt0gd : (r0.kind == .tlsgd) = false := by simp [hnt0.1]
      have hnt0ld : (r0.kind == .tlsld) = false := by simp [hnt0.2]
      simp only [hng0, hnt0gd, hnt0ld, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hpos0 : decide (pos ≤ r0.offset) = true
      · rw [hpos0] at h; simp only [↓reduceIte] at h
        have hpos0p := of_decide_eq_true hpos0
        split at h
        · rename_i aNext sNext hgap
          obtain ⟨haDrop, hsDrop⟩ := matchVerbatimGap_drop_oli hgap
          split at h
          · simp only [Bool.and_eq_true] at h
            have hNextPos : r0.offset + relocWidth r0.kind ≤ r.offset - 3 := hclr0
            have hda : (aNext.drop (relocWidth r0.kind)).drop (r.offset - 3 - (r0.offset + relocWidth r0.kind)) =
                a.drop (r.offset - 3 - pos) := by
              rw [List.drop_drop, haDrop, List.drop_drop]; congr 1; omega
            have hds1 : (sNext.drop (relocWidth r0.kind)).drop (r.offset - 3 - (r0.offset + relocWidth r0.kind)) =
                s.drop (r.offset - 3 - pos) := by
              rw [List.drop_drop, hsDrop, List.drop_drop]; congr 1; omega
            have hds2 : (sNext.drop (relocWidth r0.kind)).drop (r.offset - 2 - (r0.offset + relocWidth r0.kind)) =
                s.drop (r.offset - 2 - pos) := by
              rw [List.drop_drop, hsDrop, List.drop_drop]; congr 1; omega
            have hOrig' : ((aNext.drop (relocWidth r0.kind)).drop
                (r.offset - 3 - (r0.offset + relocWidth r0.kind))).take 3 = [a0, 0xff#8, 0x15#8] := by
              rw [hda]; exact hOrig
            obtain ⟨ht1, s1, s2, s3, s4, s5, s6, ht6, hchk⟩ :=
              ih h.2 hsortedTail (fun r' hr' => hnoTls r' (List.mem_cons_of_mem _ hr'))
                hrTail (fun r' hr' => hPriorNotGot r' (List.mem_cons_of_mem _ hr'))
                (fun r' hr' => hClear3 r' (List.mem_cons_of_mem _ hr')) hNextPos hOrig'
            rw [hds1] at ht1; rw [hds2] at ht6
            exact ⟨ht1, s1, s2, s3, s4, s5, s6, ht6, hchk⟩
          · cases h
        · cases h
      · rw [Bool.eq_false_iff.mpr hpos0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h

/-- Shared parametric proof for the byte-identical 84-byte `OnceLock::initialize` atoms
    (`stdin::INSTANCE` and `STDOUT`): handles both `onceVal = 0#32` (warm fast-return) and
    `onceVal = 3#32` (cold path calling `Once::call` with `ignore_poisoning = true`). -/
private theorem onceLockInit84_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (atom : CodeAtom) (globalAtomId vtableAtomId locAtomId : AtomId)
    (onceOff : Int) (onceVal : BitVec 32)
    (P Q : X86.SepProp) (onceCallStackNeed : Nat)
    (hLen : atom.bytes.length = 84)
    (hRelocs : atom.relocs =
      [ { offset := 0x2, kind := .pc32, target := .atom globalAtomId 0, addend := onceOff - 4 },
        { offset := 0x16, kind := .pc32, target := .atom globalAtomId 0, addend := -4 },
        { offset := 0x33, kind := .pc32, target := .atom globalAtomId 0, addend := onceOff - 4 },
        { offset := 0x3a, kind := .pc32, target := .atom vtableAtomId 0, addend := -4 },
        { offset := 0x41, kind := .pc32, target := .atom locAtomId 0, addend := -4 },
        { offset := 0x4a, kind := .gotpcrel, target := .sym onceCallSym false, addend := -4 } ])
    (hBytesEq : atom.bytes = onceLockInitStdoutAtom.bytes)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hOnceCallDef : pl.isUndefWeakTarget (.sym onceCallSym false) = false)
    (hOnceCallGot : ctx ⊢ GotSlotFrozen pl (.sym onceCallSym false))
    (hWarm : onceVal = 0#32 →
      (X86.ptsToU32 (pl.atomAddr globalAtomId + BitVec.ofInt 64 onceOff) .full 0#32 ∗ P) ⊢
        (X86.ptsToU32 (pl.atomAddr globalAtomId + BitVec.ofInt 64 onceOff) .full 0#32 ∗ Q))
    (hCold : onceVal ≠ 0#32 →
      onceVal = 3#32 ∧
      ∀ (slotPtr argPtr : BitVec 64) (p2 : BitVec 64),
        FnSpecAt runCfg (pl.symAddr onceCallSym) ctx
          (onceCallColdFnSpec
            (pl.atomAddr globalAtomId + BitVec.ofInt 64 onceOff)
            argPtr (pl.atomAddr vtableAtomId) true
            (X86.ptsToU64 argPtr .full slotPtr ∗
             X86.ptsToU64 slotPtr .full (pl.atomAddr globalAtomId) ∗
             X86.ptsToU64 (slotPtr + 8#64) .full p2 ∗ P)
            (X86.ptsToU64 argPtr .full slotPtr ∗
             X86.ptsToU64 slotPtr .full 0#64 ∗
             X86.ptsToU64 (slotPtr + 8#64) .full p2 ∗ Q)
            onceCallStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr atom.id) ctx
      (onceLockInitZeroArgFnSpec
        (X86.ptsToU32 (pl.atomAddr globalAtomId + BitVec.ofInt 64 onceOff) .full onceVal ∗ P)
        (X86.ptsToU32 (pl.atomAddr globalAtomId + BitVec.ofInt 64 onceOff) .full 0#32 ∗ Q)
        (onceCallStackNeed + 48) tls) := by
  intro rb0 retAddr cap hAlign0 hDf0 hCap
  dsimp only [onceLockInitZeroArgFnSpec] at hCap ⊢
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
  refine X86.Reaches.mono_pre
    (X86.sepConj_mono_left _ (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_right ctx hCode))) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded atom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  let base := pl.atomAddr atom.id
  let rsp0 := rb0.readReg64 .rsp
  let onceAddr := pl.atomAddr globalAtomId + BitVec.ofInt 64 onceOff
  have hcode : ∀ off len sub,
      sliceHasNoReloc atom.relocs off len = true →
      off + len ≤ 84 →
      (onceLockInitStdoutAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := fun off len sub hno hoff heq =>
    codeAt_atom_noReloc_eq hreal hno (by omega) (by rw [hBytesEq]; exact heq)
  have hNoRel : ∀ off len,
      sliceHasNoReloc onceLockInitStdoutAtom.relocs off len = true →
      sliceHasNoReloc atom.relocs off len = true := by
    intro off len h; rw [hRelocs]; exact h
  -- 0x0: mov eax, DWORD [rip + pc32(onceAddr)]
  have hPc0 := codeAt_pc32_bytes hreal
    (r := { offset := 0x2, kind := .pc32, target := .atom globalAtomId 0, addend := onceOff - 4 })
    (by rw [hRelocs]; simp) (Or.inl rfl)
    (by intro r' hr'; rw [hRelocs] at hr'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    (off := 0) (len := 6) (by simp) (by simp) (by omega)
    (hNoRel 0 2 (by decide)) (Or.inl (by simp))
  simp only [] at hPc0
  rcases hPc0 with ⟨hw0Len, hAddr0Eq, hSlice0⟩
  obtain ⟨a0, a1, a2, a3, haEq⟩ := list_eq_four hw0Len
  have hPre0 : (atom.bytes.drop 0).take 2 = [0x8b#8, 0x05#8] := by rw [hBytesEq]; decide +kernel
  have hSuf0 : (atom.bytes.drop 6).take 0 = [] := rfl
  rw [hPre0, hSuf0, haEq] at hSlice0; rw [haEq] at hAddr0Eq
  have hOnceEq0 : base + 6#64 + (a3 ++ a2 ++ a1 ++ a0 : BitVec 32).signExtend 64 = onceAddr := by
    have h1 : pl.codeTargetBase (.atom globalAtomId 0) +
        BitVec.ofInt 64 (onceOff - 4 + (↑(0 : Nat) + ↑(6 : Nat) - ↑(2 : Nat))) = onceAddr := by
      have hi : onceOff - 4 + (↑(0 : Nat) + ↑(6 : Nat) - ↑(2 : Nat)) = onceOff := by omega
      rw [hi, codeTargetBase_atom0]
    rw [bv32_append_eq_word32OfBytesLE]
    have h6 : BitVec.ofNat 64 (0 + 6) = 6#64 := rfl; rw [h6, h1] at hAddr0Eq; exact hAddr0Eq
  have hS0 := step_mov_reg32_rip_mem32 (cfg := runCfg) (pc := base)
    (disp := (a3 ++ a2 ++ a1 ++ a0 : BitVec 32).signExtend 64) (dst := .rax)
    (rb := rb0) (q := .full) (v := onceVal)
    (bs := [0x8b#8, 0x05#8, a0, a1, a2, a3]) (hNoExt _) (by simp) (by simp) (by
      change X86.decode [0x8b#8, 0x05#8, a0, a1, a2, a3] = _; rfl)
  simp only [List.length] at hS0
  rw [show base + BitVec.ofNat 64 6 = base + 6#64 from rfl, hOnceEq0] at hS0
  refine step_bind (by simpa [base] using hSlice0) hS0 (by sep_perm) ?_
  let rb1 := rb0.writeReg64 .rax (onceVal.zeroExtend 64)
  -- 0x6: test eax, eax
  have hS1 := step_test_reg32_reg32 (cfg := runCfg) (pc := base + 6#64) (r1 := .rax) (r2 := .rax)
    (rb := rb1) (bs := [0x85#8, 0xc0#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hS1
  rw [bv64_add_ofNat_const base 6#64 2 8#64] at hS1
  refine step_bind_exists_pure (hcode 6 2 _ (hNoRel 6 2 (by decide)) (by decide +kernel) (by decide +kernel))
    hS1 (by sep_perm) fun rb2 hAg2 => ?_
  -- 0x8: jne 0xb
  have hZf2 : rb2.rflags.zf = decide (onceVal = 0#32) := by
    have hZ := (agreeExcept_preserves_zf (by decide : ({ af := true } : RFlagsMask).zf = false) hAg2).symm
    rw [hZ, X86Regs.setRFlags]
    simp only [rb1, readReg64_writeReg64_self, computeLogicFlags, opSizeMask, BitVec.and_self]
    have hM : ((onceVal.zeroExtend 64).truncate 32).zeroExtend 64 = onceVal.zeroExtend 64 := bv64_zext32_trunc32 onceVal
    have hM2 := bv32_zext64_and_mask onceVal
    rw [hM, hM2]
    by_cases h0 : onceVal = 0#32
    · rw [h0]; decide
    · have hNe : (onceVal.zeroExtend 64 == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; apply h0; bv_omega
      simp [h0, hNe]
  by_cases hZero : onceVal = 0#32
  · -- Warm fast path: 0x8 not taken -> 0xa ret!
    subst hZero
    have hJne := step_jcc_rel (cfg := runCfg) (pc := base + 8#64) (disp := 1#64)
      (cc := .ne) (rb := rb2) (bs := [0x75#8, 0x01#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only at hJne; simp only [List.length] at hJne; rw [show X86.evalCond .ne rb2.rflags = false from by simp [X86.evalCond, hZf2],
      ite_eq_right (by decide),
      bv64_add_ofNat_const base 8#64 2 0xa#64] at hJne
    refine step_bind (hcode 8 2 _ (hNoRel 8 2 (by decide)) (by decide +kernel) (by decide +kernel)) hJne (by sep_perm) ?_
    have hRsp2 : rb2.readReg64 .rsp = rsp0 := by
      have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rsp.toNat) = false) hAg2).symm
      simpa [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
    have hRet := X86.step_ret (cfg := runCfg) (pc := base + 0xa#64) (rb := rb2)
      (retAddr := retAddr) (q := .full) (hNoExt _)
    rw [hRsp2] at hRet
    have hPres : SysvPreserved sysv6Cc rb0 (rb2.writeReg64 .rsp (rsp0 + 8#64)) := by
      refine sysvPreserved_of_same_calleeSaved (by simp [readReg64_writeReg64_self, rsp0]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · have h := (agreeExcept_preserves_df hAg2).symm
        simpa [rb1, X86Regs.writeReg64, X86Regs.setRFlags, computeLogicFlags] using h
      · have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbx.toNat) = false) hAg2).symm
        simpa [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
      · have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbp.toNat) = false) hAg2).symm
        simpa [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
      · have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r12.toNat) = false) hAg2).symm
        simpa [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
      · have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r13.toNat) = false) hAg2).symm
        simpa [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
      · have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r14.toNat) = false) hAg2).symm
        simpa [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
      · have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r15.toNat) = false) hAg2).symm
        simpa [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
    have hStepRet := step_with_code (hcode 0xa 1 _ (hNoRel 0xa 1 (by decide)) (by decide +kernel) (by decide +kernel)) hRet
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb2 ∗ X86.retSlot rsp0 retAddr) ∗ _)) ?_
    refine X86.Reaches.mono_post (fun pc' => ?_) (X86.Reaches.frame _ hStepRet)
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToU32 onceAddr .full 0#32 ∗ P) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (hWarm rfl)) ?_
    refine X86.Entails.trans (by dsimp only [X86.retSlot, rsp0, base, onceAddr]; sep_perm : _ ⊢
      ((⌜pc' = retAddr⌝ ∗ X86.regsOwn (rb2.writeReg64 .rsp (rsp0 + 8#64)) ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap ∗
        (X86.ptsToU32 onceAddr .full 0#32 ∗ Q)) ∗ _)) ?_
    exact finish_fnSpec_post hPres X86.Entails.rfl
  · -- Cold path: 0x8 taken -> 0xb..0x53 calling Once::call
    rcases hCold hZero with ⟨hVal3, hOnceCallSpec⟩
    subst hVal3
    have hJne := step_jcc_rel (cfg := runCfg) (pc := base + 8#64) (disp := 1#64)
      (cc := .ne) (rb := rb2) (bs := [0x75#8, 0x01#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only at hJne; simp only [List.length] at hJne; rw [show X86.evalCond .ne rb2.rflags = true from by simp [X86.evalCond, hZf2],
      ite_eq_left rfl,
      show base + 8#64 + BitVec.ofNat 64 2 + 1#64 = base + 0xb#64 from by rw [bv64_add_ofNat_const base 8#64 2 (8#64 + BitVec.ofNat 64 2) rfl, bv64_add_add_const base _ 1#64 0xb#64]] at hJne
    refine step_bind (hcode 8 2 _ (hNoRel 8 2 (by decide)) (by decide +kernel) (by decide +kernel)) hJne (by sep_perm) ?_
    -- Split 48 bytes from stackBytes rsp0 cap:
    -- `[rsp0-48 .. rsp0-40)` (8B scratch for push 1; pop rsi),
    -- `[rsp0-40 .. rsp0-32)` (= rbp-0x20, slot 0), `[rsp0-32 .. rsp0-24)` (= rbp-0x18, slot 1),
    -- `[rsp0-24 .. rsp0-16)` (= rbp-0x10, argPtr), `[rsp0-16 .. rsp0-8)` (= rbp-0x8, unused),
    -- `[rsp0-8 .. rsp0)` (saved rbp)
    let rbp0 := rsp0 - 8#64
    have hStkSplit : X86.stackBytes rsp0 cap ⊢
        ⌜cap ≤ rsp0.toNat⌝ ∗
        X86.ptsToUninit (rsp0 - 8#64) 8 ∗
        X86.ptsToUninit (rbp0 - 0x20#64) 8 ∗
        X86.ptsToUninit (rbp0 - 0x18#64) 8 ∗
        X86.ptsToUninit (rbp0 - 0x10#64) 8 ∗
        X86.ptsToUninit (rbp0 - 0x8#64) 8 ∗
        X86.ptsToUninit (rsp0 - 48#64) 8 ∗
        X86.stackBytes (rsp0 - 48#64) (cap - 48) := by
      have hB := X86.extract_pers (stackBytes_cap_le_rsp rsp0 cap)
      have hSp := X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 48) (by omega)
      refine X86.Entails.trans hB (X86.pure_sepConj_elim_left fun ⟨hLe, _⟩ => ?_)
      refine X86.pure_sepConj_intro_left hLe ?_
      refine X86.Entails.trans hSp ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rsp0 - 48#64) 48 ∗ _)) ?_
      have h1 := uninit_split (a := rsp0 - 48#64) (n := 8) (m := 40) (le_pow64_oli (by decide))
      have h2 := uninit_split (a := rbp0 - 0x20#64) (n := 8) (m := 32) (le_pow64_oli (by decide))
      have h3 := uninit_split (a := rbp0 - 0x18#64) (n := 8) (m := 24) (le_pow64_oli (by decide))
      have h4 := uninit_split (a := rbp0 - 0x10#64) (n := 8) (m := 16) (le_pow64_oli (by decide))
      have h5 := uninit_split (a := rbp0 - 0x8#64) (n := 8) (m := 8) (le_pow64_oli (by decide))
      rw [show rsp0 - 48#64 + BitVec.ofNat 64 8 = rbp0 - 0x20#64 from (bv64_sub_add_ofNat_const rsp0 48#64 8 (8#64 + 0x20#64)).trans (bv64_sub_sub_const_eq rsp0 8#64 0x20#64 (8#64 + 0x20#64)).symm] at h1
      rw [bv64_sub_add_ofNat_const rbp0 0x20#64 8 0x18#64] at h2
      rw [bv64_sub_add_ofNat_const rbp0 0x18#64 8 0x10#64] at h3
      rw [bv64_sub_add_ofNat_const rbp0 0x10#64 8 0x8#64] at h4
      rw [show rbp0 - 0x8#64 + BitVec.ofNat 64 8 = rsp0 - 8#64 from by rw [show rbp0 - 0x8#64 = rsp0 - (8#64 + 0x8#64) from bv64_sub_sub_const_eq rsp0 8#64 0x8#64 (8#64 + 0x8#64)]; exact bv64_sub_add_ofNat_const rsp0 (8#64 + 0x8#64) 8 8#64] at h5
      refine X86.Entails.trans (X86.sepConj_mono_left _ h1) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rbp0 - 0x20#64) 40 ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ h2) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rbp0 - 0x18#64) 32 ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ h3) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rbp0 - 0x10#64) 24 ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ h4) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rbp0 - 0x8#64) 16 ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ h5) ?_
      sep_perm
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp0 cap ∗ _)) ?_
    refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hStkSplit) ?_
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜cap ≤ rsp0.toNat⌝ ∗ _)) ?_
    refine X86.Reaches.pure_left fun hRspCap => ?_
    -- 0xb: push rbp; 0xc: mov rbp, rsp; 0xf: sub rsp, 0x20
    have hRsp2 : rb2.readReg64 .rsp = rsp0 := by
      have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rsp.toNat) = false) hAg2).symm
      simpa [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
    have hRbp2 : rb2.readReg64 .rbp = rb0.readReg64 .rbp := by
      have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbp.toNat) = false) hAg2).symm
      simpa [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
    have hDf2 : rb2.rflags.df = false := by
      have h := (agreeExcept_preserves_df hAg2).symm
      simpa [rb1, X86Regs.writeReg64, X86Regs.setRFlags, computeLogicFlags, hDf0] using h
    have hC0 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 0xb#64) (src := .rbp) (rb := rb2)
      (bs := [0x55#8]) (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hC0; rw [hRsp2, hRbp2, bv64_add_ofNat_const base 0xb#64 1 0xc#64] at hC0
    refine step_bind (hcode 0xb 1 _ (hNoRel 0xb 1 (by decide)) (by decide +kernel) (by decide +kernel)) hC0 (by sep_perm) ?_
    let rb3 := rb2.writeReg64 .rsp rbp0
    have hC1 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xc#64) (dst := .rbp) (src := .rsp)
      (rb := rb3) (bs := [0x48#8, 0x89#8, 0xe5#8]) (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only [List.length] at hC1; rw [show rb3.readReg64 .rsp = rbp0 by simp [rb3, readReg64_writeReg64_self],
      bv64_add_ofNat_const base 0xc#64 3 0xf#64] at hC1
    refine step_bind (hcode 0xc 3 _ (hNoRel 0xc 3 (by decide)) (by decide +kernel) (by decide +kernel)) hC1 (by sep_perm) ?_
    let rb4 := rb3.writeReg64 .rbp rbp0
    have hC2 := step_sub_reg64_imm (cfg := runCfg) (pc := base + 0xf#64) (imm := 0x20#64)
      (r := .rsp) (rb := rb4) (bs := [0x48#8, 0x83#8, 0xec#8, 0x20#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hC2
    rw [show rb4.readReg64 .rsp = rbp0 by simp [rb4, rb3, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
      show rbp0 - 0x20#64 = rsp0 - 40#64 from bv64_sub_sub_const_eq rsp0 8#64 0x20#64 40#64,
      bv64_add_ofNat_const base 0xf#64 4 0x13#64] at hC2
    refine step_bind (hcode 0xf 4 _ (hNoRel 0xf 4 (by decide)) (by decide +kernel) (by decide +kernel)) hC2 (by sep_perm) ?_
    let rb5 := (rb4.writeReg64 .rsp (rsp0 - 40#64)).setRFlags
      (computeSub .Q64 rbp0 0x20#64 false rb4.rflags.df).2
    -- 0x13: lea rax, [rip + pc32(globalAtomId)]
    have hPc1 := codeAt_pc32_bytes hreal
      (r := { offset := 0x16, kind := .pc32, target := .atom globalAtomId 0, addend := -4 })
      (by rw [hRelocs]; simp) (Or.inl rfl)
      (by intro r' hr'; rw [hRelocs] at hr'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (off := 0x13) (len := 7) (by simp) (by simp) (by omega)
      (hNoRel 0x13 3 (by decide)) (Or.inl (by simp))
    simp only [] at hPc1; rcases hPc1 with ⟨hw1Len, hAddr1Eq, hSlice1⟩
    obtain ⟨b0, b1, b2, b3, hbEq⟩ := list_eq_four hw1Len
    have hPre1 : (atom.bytes.drop 0x13).take 3 = [0x48#8, 0x8d#8, 0x05#8] := by rw [hBytesEq]; decide +kernel
    have hSuf1 : (atom.bytes.drop 0x1a).take 0 = [] := rfl
    rw [hPre1, hSuf1, hbEq] at hSlice1; rw [hbEq] at hAddr1Eq
    have hGlobEq : base + 0x1a#64 + (b3 ++ b2 ++ b1 ++ b0 : BitVec 32).signExtend 64 =
        pl.atomAddr globalAtomId := by
      have h1 : pl.codeTargetBase (.atom globalAtomId 0) +
          BitVec.ofInt 64 (-4 + (↑(0x13 : Nat) + ↑(7 : Nat) - ↑(0x16 : Nat))) = pl.atomAddr globalAtomId := by
        rw [codeTargetBase_atom0, show (-4 + (↑(0x13 : Nat) + ↑(7 : Nat) - ↑(0x16 : Nat)) : Int) = 0 by omega,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rw [bv32_append_eq_word32OfBytesLE]
      rw [show BitVec.ofNat 64 (0x13 + 7) = 0x1a#64 from rfl, h1] at hAddr1Eq; exact hAddr1Eq
    have hC3 := step_lea_rip (cfg := runCfg) (pc := base + 0x13#64)
      (disp := (b3 ++ b2 ++ b1 ++ b0 : BitVec 32).signExtend 64) (dst := .rax) (rb := rb5)
      (bs := [0x48#8, 0x8d#8, 0x05#8, b0, b1, b2, b3]) (hNoExt _) (by simp) (by simp) (by
        change X86.decode [0x48#8, 0x8d#8, 0x05#8, b0, b1, b2, b3] = _; rfl)
    simp only [List.length] at hC3; rw [bv64_add_ofNat_const base 0x13#64 7 0x1a#64, hGlobEq] at hC3
    refine step_bind (by simpa [base] using hSlice1) hC3 (by sep_perm) ?_
    let rb6 := rb5.writeReg64 .rax (pl.atomAddr globalAtomId)
    -- 0x1a: lea rcx, [rbp-0x20]
    have hRbp6 : rb6.readReg64 .rbp = rbp0 := by
      simp [rb6, rb5, rb4, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    have hC4 := step_lea_baseDisp (cfg := runCfg) (pc := base + 0x1a#64) (disp := (-0x20#64))
      (dst := .rcx) (base := .rbp) (rb := rb6) (bs := [0x48#8, 0x8d#8, 0x4d#8, 0xe0#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hC4; rw [hRbp6, bv64_add_neg_eq_sub rbp0 0x20#64,
      bv64_add_ofNat_const base 0x1a#64 4 0x1e#64] at hC4
    refine step_bind (hcode 0x1a 4 _ (hNoRel 0x1a 4 (by decide)) (by decide +kernel) (by decide +kernel)) hC4 (by sep_perm) ?_
    let rb7 := rb6.writeReg64 .rcx (rbp0 - 0x20#64)
    -- 0x1e: mov [rcx], rax
    have hC5 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x1e#64) (disp := 0#64)
      (base := .rcx) (src := .rax) (rb := rb7) (bs := [0x48#8, 0x89#8, 0x01#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hC5
    rw [show rb7.readReg64 .rcx = rbp0 - 0x20#64 by simp [rb7, readReg64_writeReg64_self],
      BitVec.add_zero,
      show rb7.readReg64 .rax = pl.atomAddr globalAtomId by
        simp [rb7, rb6, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
      bv64_add_ofNat_const base 0x1e#64 3 0x21#64] at hC5
    refine step_bind (hcode 0x1e 3 _ (hNoRel 0x1e 3 (by decide)) (by decide +kernel) (by decide +kernel)) hC5 (by sep_perm) ?_
    -- 0x21: lea rax, [rbp-1]
    have hRbp7 : rb7.readReg64 .rbp = rbp0 := by simp [rb7, hRbp6, readReg64_writeReg64_of_ne]
    have hC6 := step_lea_baseDisp (cfg := runCfg) (pc := base + 0x21#64) (disp := (-1#64))
      (dst := .rax) (base := .rbp) (rb := rb7) (bs := [0x48#8, 0x8d#8, 0x45#8, 0xff#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hC6; rw [hRbp7, bv64_add_ofNat_const base 0x21#64 4 0x25#64] at hC6
    refine step_bind (hcode 0x21 4 _ (hNoRel 0x21 4 (by decide)) (by decide +kernel) (by decide +kernel)) hC6 (by sep_perm) ?_
    let rb8 := rb7.writeReg64 .rax (rbp0 + (-1#64))
    -- 0x25: mov [rcx+8], rax
    have hC7 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x25#64) (disp := 8#64)
      (base := .rcx) (src := .rax) (rb := rb8) (bs := [0x48#8, 0x89#8, 0x41#8, 0x08#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hC7
    rw [show rb8.readReg64 .rcx = rbp0 - 0x20#64 by
        simp [rb8, rb7, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
      bv64_sub_add_const rbp0 0x20#64 8#64 0x18#64,
      show rb8.readReg64 .rax = rbp0 + (-1#64) by simp [rb8, readReg64_writeReg64_self],
      bv64_add_ofNat_const base 0x25#64 4 0x29#64] at hC7
    refine step_bind (hcode 0x25 4 _ (hNoRel 0x25 4 (by decide)) (by decide +kernel) (by decide +kernel)) hC7 (by sep_perm) ?_
    -- 0x29: lea rdx, [rbp-0x10]
    have hRbp8 : rb8.readReg64 .rbp = rbp0 := by simp [rb8, hRbp7, readReg64_writeReg64_of_ne]
    have hC8 := step_lea_baseDisp (cfg := runCfg) (pc := base + 0x29#64) (disp := (-0x10#64))
      (dst := .rdx) (base := .rbp) (rb := rb8) (bs := [0x48#8, 0x8d#8, 0x55#8, 0xf0#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hC8; rw [hRbp8, bv64_add_neg_eq_sub rbp0 0x10#64,
      bv64_add_ofNat_const base 0x29#64 4 0x2d#64] at hC8
    refine step_bind (hcode 0x29 4 _ (hNoRel 0x29 4 (by decide)) (by decide +kernel) (by decide +kernel)) hC8 (by sep_perm) ?_
    let rb9 := rb8.writeReg64 .rdx (rbp0 - 0x10#64)
    -- 0x2d: mov [rdx], rcx
    have hC9 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x2d#64) (disp := 0#64)
      (base := .rdx) (src := .rcx) (rb := rb9) (bs := [0x48#8, 0x89#8, 0x0a#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hC9
    rw [show rb9.readReg64 .rdx = rbp0 - 0x10#64 by simp [rb9, readReg64_writeReg64_self],
      BitVec.add_zero,
      show rb9.readReg64 .rcx = rbp0 - 0x20#64 by
        simp [rb9, rb8, rb7, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
      bv64_add_ofNat_const base 0x2d#64 3 0x30#64] at hC9
    refine step_bind (hcode 0x2d 3 _ (hNoRel 0x2d 3 (by decide)) (by decide +kernel) (by decide +kernel)) hC9 (by sep_perm) ?_
    -- 0x30: lea rdi, [rip+pc32(onceAddr)]
    have hPc2 := codeAt_pc32_bytes hreal
      (r := { offset := 0x33, kind := .pc32, target := .atom globalAtomId 0, addend := onceOff - 4 })
      (by rw [hRelocs]; simp) (Or.inl rfl)
      (by intro r' hr'; rw [hRelocs] at hr'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (off := 0x30) (len := 7) (by simp) (by simp) (by omega)
      (hNoRel 0x30 3 (by decide)) (Or.inl (by simp))
    simp only [] at hPc2; rcases hPc2 with ⟨hw2Len, hAddr2Eq, hSlice2⟩
    obtain ⟨c0, c1, c2, c3, hcEq⟩ := list_eq_four hw2Len
    have hPre2 : (atom.bytes.drop 0x30).take 3 = [0x48#8, 0x8d#8, 0x3d#8] := by rw [hBytesEq]; decide +kernel
    have hSuf2 : (atom.bytes.drop 0x37).take 0 = [] := rfl
    rw [hPre2, hSuf2, hcEq] at hSlice2; rw [hcEq] at hAddr2Eq
    have hOnceEq2 : base + 0x37#64 + (c3 ++ c2 ++ c1 ++ c0 : BitVec 32).signExtend 64 = onceAddr := by
      have h1 : pl.codeTargetBase (.atom globalAtomId 0) +
          BitVec.ofInt 64 (onceOff - 4 + (↑(0x30 : Nat) + ↑(7 : Nat) - ↑(0x33 : Nat))) = onceAddr := by
        have hi : onceOff - 4 + (↑(0x30 : Nat) + ↑(7 : Nat) - ↑(0x33 : Nat)) = onceOff := by omega
        rw [hi, codeTargetBase_atom0]
      rw [bv32_append_eq_word32OfBytesLE]
      rw [show BitVec.ofNat 64 (0x30 + 7) = 0x37#64 from rfl, h1] at hAddr2Eq; exact hAddr2Eq
    have hC10 := step_lea_rip (cfg := runCfg) (pc := base + 0x30#64)
      (disp := (c3 ++ c2 ++ c1 ++ c0 : BitVec 32).signExtend 64) (dst := .rdi) (rb := rb9)
      (bs := [0x48#8, 0x8d#8, 0x3d#8, c0, c1, c2, c3]) (hNoExt _) (by simp) (by simp) (by
        change X86.decode [0x48#8, 0x8d#8, 0x3d#8, c0, c1, c2, c3] = _; rfl)
    simp only [List.length] at hC10; rw [bv64_add_ofNat_const base 0x30#64 7 0x37#64, hOnceEq2] at hC10
    refine step_bind (by simpa [base] using hSlice2) hC10 (by sep_perm) ?_
    let rb10 := rb9.writeReg64 .rdi onceAddr
    -- 0x37: lea rcx, [rip+pc32(vtableAtomId)]
    have hPc3 := codeAt_pc32_bytes hreal
      (r := { offset := 0x3a, kind := .pc32, target := .atom vtableAtomId 0, addend := -4 })
      (by rw [hRelocs]; simp) (Or.inl rfl)
      (by intro r' hr'; rw [hRelocs] at hr'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (off := 0x37) (len := 7) (by simp) (by simp) (by omega)
      (hNoRel 0x37 3 (by decide)) (Or.inl (by simp))
    simp only [] at hPc3; rcases hPc3 with ⟨hw3Len, hAddr3Eq, hSlice3⟩
    obtain ⟨d0, d1, d2, d3, hdEq⟩ := list_eq_four hw3Len
    have hPre3 : (atom.bytes.drop 0x37).take 3 = [0x48#8, 0x8d#8, 0x0d#8] := by rw [hBytesEq]; decide +kernel
    have hSuf3 : (atom.bytes.drop 0x3e).take 0 = [] := rfl
    rw [hPre3, hSuf3, hdEq] at hSlice3; rw [hdEq] at hAddr3Eq
    have hVtEq : base + 0x3e#64 + (d3 ++ d2 ++ d1 ++ d0 : BitVec 32).signExtend 64 =
        pl.atomAddr vtableAtomId := by
      have h1 : pl.codeTargetBase (.atom vtableAtomId 0) +
          BitVec.ofInt 64 (-4 + (↑(0x37 : Nat) + ↑(7 : Nat) - ↑(0x3a : Nat))) = pl.atomAddr vtableAtomId := by
        rw [codeTargetBase_atom0, show (-4 + (↑(0x37 : Nat) + ↑(7 : Nat) - ↑(0x3a : Nat)) : Int) = 0 by omega,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rw [bv32_append_eq_word32OfBytesLE]
      rw [show BitVec.ofNat 64 (0x37 + 7) = 0x3e#64 from rfl, h1] at hAddr3Eq; exact hAddr3Eq
    have hC11 := step_lea_rip (cfg := runCfg) (pc := base + 0x37#64)
      (disp := (d3 ++ d2 ++ d1 ++ d0 : BitVec 32).signExtend 64) (dst := .rcx) (rb := rb10)
      (bs := [0x48#8, 0x8d#8, 0x0d#8, d0, d1, d2, d3]) (hNoExt _) (by simp) (by simp) (by
        change X86.decode [0x48#8, 0x8d#8, 0x0d#8, d0, d1, d2, d3] = _; rfl)
    simp only [List.length] at hC11; rw [bv64_add_ofNat_const base 0x37#64 7 0x3e#64, hVtEq] at hC11
    refine step_bind (by simpa [base] using hSlice3) hC11 (by sep_perm) ?_
    let rb11 := rb10.writeReg64 .rcx (pl.atomAddr vtableAtomId)
    -- 0x3e: lea r8, [rip+pc32(locAtomId)]
    have hPc4 := codeAt_pc32_bytes hreal
      (r := { offset := 0x41, kind := .pc32, target := .atom locAtomId 0, addend := -4 })
      (by rw [hRelocs]; simp) (Or.inl rfl)
      (by intro r' hr'; rw [hRelocs] at hr'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (off := 0x3e) (len := 7) (by simp) (by simp) (by omega)
      (hNoRel 0x3e 3 (by decide)) (Or.inl (by simp))
    simp only [] at hPc4; rcases hPc4 with ⟨hw4Len, hAddr4Eq, hSlice4⟩
    obtain ⟨e0, e1, e2, e3, heEq⟩ := list_eq_four hw4Len
    have hPre4 : (atom.bytes.drop 0x3e).take 3 = [0x4c#8, 0x8d#8, 0x05#8] := by rw [hBytesEq]; decide +kernel
    have hSuf4 : (atom.bytes.drop 0x45).take 0 = [] := rfl
    rw [hPre4, hSuf4, heEq] at hSlice4; rw [heEq] at hAddr4Eq
    have hC12 := step_lea_rip (cfg := runCfg) (pc := base + 0x3e#64)
      (disp := (e3 ++ e2 ++ e1 ++ e0 : BitVec 32).signExtend 64) (dst := .r8) (rb := rb11)
      (bs := [0x4c#8, 0x8d#8, 0x05#8, e0, e1, e2, e3]) (hNoExt _) (by simp) (by simp) (by
        change X86.decode [0x4c#8, 0x8d#8, 0x05#8, e0, e1, e2, e3] = _; rfl)
    simp only [List.length] at hC12; rw [bv64_add_ofNat_const base 0x3e#64 7 0x45#64] at hC12
    refine step_bind (by simpa [base] using hSlice4) hC12 (by sep_perm) ?_
    let rb12 := rb11.writeReg64 .r8 (base + 0x45#64 + (e3 ++ e2 ++ e1 ++ e0 : BitVec 32).signExtend 64)
    -- 0x45: push 1; 0x47: pop rsi
    have hRsp12 : rb12.readReg64 .rsp = rsp0 - 40#64 := by
      simp [rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, readReg64_setRFlags,
        readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    have hC13 := step_push_imm_w5 (cfg := runCfg) (pc := base + 0x45#64) (imm := 1#64) (rb := rb12)
      (bs := [0x6a#8, 0x01#8]) (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hC13
    rw [hRsp12, bv64_sub_sub_const_eq rsp0 40#64 8#64 48#64,
      bv64_add_ofNat_const base 0x45#64 2 0x47#64] at hC13
    refine step_bind (hcode 0x45 2 _ (hNoRel 0x45 2 (by decide)) (by decide +kernel) (by decide +kernel)) hC13 (by sep_perm) ?_
    let rb13 := rb12.writeReg64 .rsp (rsp0 - 48#64)
    -- Extract `0x47: pop rsi` (`0x5e`) AND `0x48..0x4e: call [rip + got(Once::call)]` together
    have hBytesCall : codeAtomRealizesBytes pl base 0 atom.bytes slice atom.relocs = true := by
      unfold codeAtomRealizesSlice at hreal
      simp only [Bool.and_eq_true] at hreal
      have hSort : sortRelocsByOffset atom.relocs = atom.relocs := by
        rw [hRelocs]; simp [sortRelocsByOffset, relocsSortedByOffset]
      simpa [hSort] using hreal.2
    obtain ⟨hsPop, s1, s2, s3, s4, s5, s6, hsTake, hChkGot⟩ := codeAtomRealizesBytes_got7_call hBytesCall
      (by rw [hRelocs]; simp)
      (by intro r' hr'; rw [hRelocs] at hr'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (r := { offset := 0x4a, kind := .gotpcrel, target := .sym onceCallSym false, addend := -4 })
      (by rw [hRelocs]; simp) rfl
      (by intro r' hr' hlt; rw [hRelocs] at hr'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp [X86.Obj.RelocKind.isGotPcRel] at hlt ⊢; try omega))
      (by intro r' hr' hlt; rw [hRelocs] at hr'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (dsimp only at hlt ⊢; first | decide | omega))
      (by simp) (by simp)
      (a0 := 0x5e#8) (by rw [hBytesEq]; decide)
    dsimp only at hsPop hsTake
    have hCodePop : X86.codeAt base slice ⊢ X86.codeAt (base + 0x47#64) [0x5e#8] := by
      have hsub := codeAt_atom_subslice hreal (off := 0x47) (len := 1) (by omega)
      simpa [base, hsPop] using hsub
    have hC14 := X86.step_pop_reg64 (cfg := runCfg) (pc := base + 0x47#64) (dst := .rsi)
      (rb := rb13) (q := .full) (v := 1#64) (bs := [0x5e#8]) (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only at hC14; simp only [List.length] at hC14; rw [show rb13.readReg64 .rsp = rsp0 - 48#64 by simp [rb13, readReg64_writeReg64_self],
      bv64_sub_add_const rsp0 48#64 8#64 40#64,
      bv64_add_ofNat_const base 0x47#64 1 0x48#64] at hC14
    refine step_bind hCodePop hC14 (by sep_perm) ?_
    let rb14 := (rb13.writeReg64 .rsp (rsp0 - 40#64)).writeReg64 .rsi 1#64
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsToU64 (rsp0 - 48#64) .full 1#64 ∗ _)) ?_
    refine bupd_step (ptsToU64_to_uninit (rsp0 - 48#64) 1#64) ?_
    -- Merge `[rsp0 - 48 .. rsp0 - 40)` back into `stackBytes (rsp0 - 40) (cap - 40)` for `call Once::call`!
    have hStk40 : (X86.stackBytes (rsp0 - 48#64) (cap - 48) ∗ X86.ptsToUninit (rsp0 - 48#64) 8) ⊢
        X86.stackBytes (rsp0 - 40#64) (cap - 40) := by
      have h := X86.stackBytes_join_entails (rsp := rsp0 - 40#64) (cap := cap - 40) (frame := 8)
        (by omega) (Nat.le_trans (by omega : cap - 40 ≤ rsp0.toNat) (Nat.le_of_lt (BitVec.isLt _)))
      rw [bv64_sub_sub_const_eq rsp0 40#64 (BitVec.ofNat 64 8) 48#64,
        show cap - 40 - 8 = cap - 48 by omega] at h
      exact X86.Entails.trans (by sep_perm) h
    -- 0x48: call [rip + got(Once::call)]
    have hCodeGot : X86.codeAt base slice ⊢ X86.codeAt (base + 0x48#64) [s1, s2, s3, s4, s5, s6] := by
      have hsub := codeAt_atom_subslice hreal (off := 0x48) (len := 6) (by omega)
      simpa [base, hsTake] using hsub
    have hRsp14 : rb14.readReg64 .rsp = rsp0 - 40#64 := by
      simp [rb14, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    have hAlign14 : X86.rspAligned16 (rb14.readReg64 .rsp) := by
      rw [hRsp14]; dsimp only [rsp0]; unfold X86.rspAligned16; unfold X86.rspAlignedEntry at hAlign0; bv_omega
    have hRspGe14 : 8 ≤ (rb14.readReg64 .rsp).toNat := by
      rw [hRsp14, bv64_toNat_sub_of_le (by omega)]; omega
    have hDf14 : rb14.rflags.df = false := by
      simp [rb14, rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3,
        X86Regs.writeReg64, X86Regs.setRFlags, computeSub, hDf2]
    have hOnceSym : pl.codeTargetBase (.sym onceCallSym false) = pl.symAddr onceCallSym := by
      simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hOnceCallDef]
    have hCallOnce := step_got_call (runCfg := runCfg) (pl := pl) (base := base) (off := 0x48)
      (r := { offset := 0x4a, kind := .gotpcrel, target := .sym onceCallSym false, addend := -4 })
      (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6)
      (ctx := ctx)
      (fnSpec := onceCallColdFnSpec
        (pl.atomAddr globalAtomId + BitVec.ofInt 64 onceOff)
        (rbp0 - 0x10#64) (pl.atomAddr vtableAtomId) true
        (X86.ptsToU64 (rbp0 - 0x10#64) .full (rbp0 - 0x20#64) ∗
         X86.ptsToU64 (rbp0 - 0x20#64) .full (pl.atomAddr globalAtomId) ∗
         X86.ptsToU64 ((rbp0 - 0x20#64) + 8#64) .full (rbp0 + (-1#64)) ∗ P)
        (X86.ptsToU64 (rbp0 - 0x10#64) .full (rbp0 - 0x20#64) ∗
         X86.ptsToU64 (rbp0 - 0x20#64) .full 0#64 ∗
         X86.ptsToU64 ((rbp0 - 0x20#64) + 8#64) .full (rbp0 + (-1#64)) ∗ Q)
        onceCallStackNeed tls)
      (rb := rb14) (cap := cap - 40)
      (hNoExt _) (hNoExt _) rfl rfl rfl hOnceCallDef hOnceCallGot
      (by simp [onceCallColdFnSpec, sysv6Cc, mkX86Cc])
      hAlign14 hRspGe14 hDf14 (by dsimp only [onceCallColdFnSpec]; omega)
      (by rw [hOnceSym]; exact hOnceCallSpec (rbp0 - 0x20#64) (rbp0 - 0x10#64) (rbp0 + (-1#64)))
      hChkGot
    dsimp only [onceCallColdFnSpec] at hCallOnce
    simp only [↓reduceIte] at hCallOnce
    rw [hRsp14, Helpers.readCallConvArgs_sysv6,
      show rb14.readReg64 .rdi = onceAddr by
        simp [rb14, rb13, rb12, rb11, rb10, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
      show rb14.readReg64 .rsi = 1#64 by
        simp [rb14, readReg64_writeReg64_self],
      show rb14.readReg64 .rdx = rbp0 - 0x10#64 by
        simp [rb14, rb13, rb12, rb11, rb10, rb9, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
      show rb14.readReg64 .rcx = pl.atomAddr vtableAtomId by
        simp [rb14, rb13, rb12, rb11, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
      bv64_sub_add_const rbp0 0x20#64 8#64 0x18#64,
      show base + BitVec.ofNat 64 _ = base + 0x4e#64 from rfl] at hCallOnce
    refine X86.Reaches.mono_pre (P' :=
      (X86.codeAt (pl.atomAddr atom.id + 0x48#64) [s1, s2, s3, s4, s5, s6] ∗ ctx ∗ tlsRes tls ∗
        x86V4Arch.ditInv .erased ∗ X86.regsOwn rb14 ∗
        X86.stackBytes (rb0.readReg64 .rsp - 40#64) (cap - 40) ∗
        (⌜pl.atomAddr globalAtomId + BitVec.ofInt 64 onceOff =
            pl.atomAddr globalAtomId + BitVec.ofInt 64 onceOff ∧
          (1#64 : BitVec 64).truncate 32 ≠ 0#32 ∧
          rb0.readReg64 .rsp - 8#64 - 0x10#64 = rb0.readReg64 .rsp - 8#64 - 0x10#64 ∧
          pl.atomAddr vtableAtomId = pl.atomAddr vtableAtomId⌝ ∗
         X86.ptsToU32 (pl.atomAddr globalAtomId + BitVec.ofInt 64 onceOff) .full 3#32 ∗
         X86.ptsToU64 (rb0.readReg64 .rsp - 8#64 - 0x10#64) .full (rb0.readReg64 .rsp - 8#64 - 0x20#64) ∗
         X86.ptsToU64 (rb0.readReg64 .rsp - 8#64 - 0x20#64) .full (pl.atomAddr globalAtomId) ∗
         X86.ptsToU64 (rb0.readReg64 .rsp - 8#64 - 0x18#64) .full (rb0.readReg64 .rsp - 8#64 + (-1#64)) ∗ P)) ∗ _)
      (by
        have hCodeDup : X86.codeAt base slice ⊢
            (X86.codeAt base slice ∗ X86.codeAt (base + 0x48#64) [s1, s2, s3, s4, s5, s6]) :=
          X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) (X86.sepConj_mono_right _ hCodeGot)
        refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hCodeDup) ?_
        refine X86.Entails.trans (by sep_perm : _ ⊢
          ((X86.stackBytes (rsp0 - 48#64) (cap - 48) ∗ X86.ptsToUninit (rsp0 - 48#64) 8) ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hStk40) ?_
        refine X86.Entails.trans (by sep_perm : _ ⊢ (P ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _
          (X86.pure_sepConj_intro_left
            (φ := onceAddr = onceAddr ∧ (1#64 : BitVec 64).truncate 32 ≠ 0#32 ∧
              rbp0 - 0x10#64 = rbp0 - 0x10#64 ∧ pl.atomAddr vtableAtomId = pl.atomAddr vtableAtomId)
            ⟨rfl, by bv_omega, rfl, rfl⟩ X86.Entails.rfl)) ?_
        dsimp only [onceAddr, rbp0, rsp0, base]
        sep_perm) ?_
    refine step_call_bind_frame_w5 (nextPc := base + 0x4e#64) X86.Entails.rfl hCallOnce fun rb15 => ?_
    refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.Reaches.pure_left fun ⟨hRsp15, hPres15⟩ => ?_
    have hDf15 : rb15.rflags.df = false :=
      hPres15.2.1.trans ((rflags_df_writeReg64 rb14 .rsp _).trans hDf14)
    -- 0x4e: add rsp, 0x20
    have hE0 := step_add_reg64_imm (cfg := runCfg) (pc := base + 0x4e#64) (imm := 0x20#64)
      (r := .rsp) (rb := rb15) (bs := [0x48#8, 0x83#8, 0xc4#8, 0x20#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hE0; rw [hRsp15, bv64_sub_add_const rsp0 40#64 0x20#64 8#64,
      bv64_add_ofNat_const base 0x4e#64 4 0x52#64] at hE0
    refine step_bind (hcode 0x4e 4 _ (hNoRel 0x4e 4 (by decide)) (by decide +kernel) (by decide +kernel)) hE0 (by sep_perm) ?_
    let rb16 := (rb15.writeReg64 .rsp (rsp0 - 8#64)).setRFlags
      (computeAdd .Q64 (rsp0 - 40#64) 0x20#64 false rb15.rflags.df).2
    -- 0x52: pop rbp
    have hE1 := X86.step_pop_reg64 (cfg := runCfg) (pc := base + 0x52#64) (dst := .rbp)
      (rb := rb16) (q := .full) (v := rb0.readReg64 .rbp) (bs := [0x5d#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only at hE1; simp only [List.length] at hE1; rw [show rb16.readReg64 .rsp = rsp0 - 8#64 by simp [rb16, readReg64_setRFlags, readReg64_writeReg64_self],
      bv64_sub_add_cancel rsp0 8#64,
      bv64_add_ofNat_const base 0x52#64 1 0x53#64] at hE1
    refine step_bind (hcode 0x52 1 _ (hNoRel 0x52 1 (by decide)) (by decide +kernel) (by decide +kernel)) hE1 (by sep_perm) ?_
    let rb17 := (rb16.writeReg64 .rsp rsp0).writeReg64 .rbp (rb0.readReg64 .rbp)
    -- Reassemble `stackBytes rsp0 cap` via bupd
    have hFrameBupd :
        (X86.ptsToU64 (rbp0 - 0x20#64) .full 0#64 ∗
         X86.ptsToU64 (rbp0 - 0x18#64) .full (rbp0 + (-1#64)) ∗
         X86.ptsToU64 (rbp0 - 0x10#64) .full (rbp0 - 0x20#64) ∗
         X86.ptsToUninit (rbp0 - 0x8#64) 8 ∗
         X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
         X86.stackBytes (rsp0 - 40#64) (cap - 40)) ⊢
        |==> X86.stackBytes rsp0 cap := by
      have hB1 : (X86.ptsToU64 (rbp0 - 0x20#64) .full 0#64 ∗
          X86.ptsToU64 (rbp0 - 0x18#64) .full (rbp0 + (-1#64)) ∗
          X86.ptsToU64 (rbp0 - 0x10#64) .full (rbp0 - 0x20#64) ∗
          X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp)) ⊢
          |==> (X86.ptsToUninit (rbp0 - 0x20#64) 8 ∗
                X86.ptsToUninit (rbp0 - 0x18#64) 8 ∗
                X86.ptsToUninit (rbp0 - 0x10#64) 8 ∗
                X86.ptsToUninit (rsp0 - 8#64) 8) :=
        X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit _ _)
          (X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit _ _)
            (X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _))
              (X86.bupd_sepConj _ _))) (X86.bupd_sepConj _ _))) (X86.bupd_sepConj _ _)
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsToU64 (rbp0 - 0x20#64) .full 0#64 ∗
          X86.ptsToU64 (rbp0 - 0x18#64) .full (rbp0 + (-1#64)) ∗
          X86.ptsToU64 (rbp0 - 0x10#64) .full (rbp0 - 0x20#64) ∗
          X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp)) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hB1) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
      refine X86.bupd_mono ?_
      have hJ1 : (X86.ptsToUninit (rbp0 - 0x20#64) 8 ∗ X86.ptsToUninit (rbp0 - 0x18#64) 8) ⊢
          X86.ptsToUninit (rbp0 - 0x20#64) 16 := by
        simpa [bv64_sub_add_ofNat_const rbp0 0x20#64 8 0x18#64]
          using uninit_join (a := rbp0 - 0x20#64) (n := 8) (m := 8) (le_pow64_oli (by decide))
      have hJ2 : (X86.ptsToUninit (rbp0 - 0x20#64) 16 ∗ X86.ptsToUninit (rbp0 - 0x10#64) 8) ⊢
          X86.ptsToUninit (rbp0 - 0x20#64) 24 := by
        simpa [bv64_sub_add_ofNat_const rbp0 0x20#64 16 0x10#64]
          using uninit_join (a := rbp0 - 0x20#64) (n := 16) (m := 8) (le_pow64_oli (by decide))
      have hJ3 : (X86.ptsToUninit (rbp0 - 0x20#64) 24 ∗ X86.ptsToUninit (rbp0 - 0x8#64) 8) ⊢
          X86.ptsToUninit (rbp0 - 0x20#64) 32 := by
        simpa [bv64_sub_add_ofNat_const rbp0 0x20#64 24 0x8#64]
          using uninit_join (a := rbp0 - 0x20#64) (n := 24) (m := 8) (le_pow64_oli (by decide))
      have hJ4 : (X86.ptsToUninit (rbp0 - 0x20#64) 32 ∗ X86.ptsToUninit (rsp0 - 8#64) 8) ⊢
          X86.ptsToUninit (rsp0 - 40#64) 40 := by
        have h := uninit_join (a := rbp0 - 0x20#64) (n := 32) (m := 8) (le_pow64_oli (by decide))
        rw [show rbp0 - 0x20#64 + BitVec.ofNat 64 32 = rsp0 - 8#64 from by rw [show rbp0 - 0x20#64 = rsp0 - (8#64 + 0x20#64) from bv64_sub_sub_const_eq rsp0 8#64 0x20#64 (8#64 + 0x20#64)]; exact bv64_sub_add_ofNat_const rsp0 (8#64 + 0x20#64) 32 8#64] at h
        refine X86.Entails.trans h ?_
        rw [show rbp0 - 0x20#64 = rsp0 - 40#64 from bv64_sub_sub_const_eq rsp0 8#64 0x20#64 40#64]; exact X86.Entails.rfl
      have hStk := X86.stackBytes_join_entails (rsp := rsp0) (cap := cap) (frame := 40)
        (by omega) (Nat.le_trans (by omega : cap ≤ rsp0.toNat) (Nat.le_of_lt (BitVec.isLt _)))
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rbp0 - 0x20#64) 8 ∗ X86.ptsToUninit (rbp0 - 0x18#64) 8) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hJ1) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rbp0 - 0x20#64) 16 ∗ X86.ptsToUninit (rbp0 - 0x10#64) 8) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hJ2) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rbp0 - 0x20#64) 24 ∗ X86.ptsToUninit (rbp0 - 0x8#64) 8) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hJ3) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rbp0 - 0x20#64) 32 ∗ X86.ptsToUninit (rsp0 - 8#64) 8) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hJ4) ?_
      exact X86.Entails.trans (by sep_perm) hStk
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ((X86.ptsToU64 (rbp0 - 0x20#64) .full 0#64 ∗
         X86.ptsToU64 (rbp0 - 0x18#64) .full (rbp0 + (-1#64)) ∗
         X86.ptsToU64 (rbp0 - 0x10#64) .full (rbp0 - 0x20#64) ∗
         X86.ptsToUninit (rbp0 - 0x8#64) 8 ∗
         X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
         X86.stackBytes (rsp0 - 40#64) (cap - 40)) ∗ _)) ?_
    refine bupd_step hFrameBupd ?_
    -- 0x53: ret
    have hRet := X86.step_ret (cfg := runCfg) (pc := base + 0x53#64) (rb := rb17)
      (retAddr := retAddr) (q := .full) (hNoExt _)
    rw [show rb17.readReg64 .rsp = rsp0 by
      simp [rb17, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]] at hRet
    have hPresOut : SysvPreserved sysv6Cc rb0 (rb17.writeReg64 .rsp (rsp0 + 8#64)) := by
      refine sysvPreserved_of_same_calleeSaved (by simp [rsp0, readReg64_writeReg64_self])
        (by simp [rb17, rb16, X86Regs.writeReg64, X86Regs.setRFlags, computeAdd, hDf15, hDf0]) ?_
        (by simp [rb17, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]) ?_ ?_ ?_ ?_
      · have h15 := sysvPreserved_gpr hPres15 (r := .rbx) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h2 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbx.toNat) = false) hAg2).symm
        simp only [rb17, rb16, readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true] at h15 ⊢
        rw [h15]; simp only [rb14, rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3,
          readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h2, rb1]
      · have h15 := sysvPreserved_gpr hPres15 (r := .r12) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h2 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r12.toNat) = false) hAg2).symm
        simp only [rb17, rb16, readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true] at h15 ⊢
        rw [h15]; simp only [rb14, rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3,
          readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h2, rb1]
      · have h15 := sysvPreserved_gpr hPres15 (r := .r13) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h2 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r13.toNat) = false) hAg2).symm
        simp only [rb17, rb16, readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true] at h15 ⊢
        rw [h15]; simp only [rb14, rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3,
          readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h2, rb1]
      · have h15 := sysvPreserved_gpr hPres15 (r := .r14) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h2 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r14.toNat) = false) hAg2).symm
        simp only [rb17, rb16, readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true] at h15 ⊢
        rw [h15]; simp only [rb14, rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3,
          readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h2, rb1]
      · have h15 := sysvPreserved_gpr hPres15 (r := .r15) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h2 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r15.toNat) = false) hAg2).symm
        simp only [rb17, rb16, readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true] at h15 ⊢
        rw [h15]; simp only [rb14, rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3,
          readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h2, rb1]
    have hStepRet := step_with_code (hcode 0x53 1 _ (hNoRel 0x53 1 (by decide)) (by decide +kernel) (by decide +kernel)) hRet
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb17 ∗ X86.retSlot rsp0 retAddr) ∗ _)) ?_
    refine X86.Reaches.mono_post (fun pc' => ?_) (X86.Reaches.frame _ hStepRet)
    refine X86.Entails.trans (by dsimp only [X86.retSlot, rsp0, base, onceAddr]; sep_perm : _ ⊢
      ((⌜pc' = retAddr⌝ ∗ X86.regsOwn (rb17.writeReg64 .rsp (rsp0 + 8#64)) ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap ∗
        (X86.ptsToU32 onceAddr .full 0#32 ∗ Q)) ∗ _)) ?_
    exact finish_fnSpec_post hPresOut X86.Entails.rfl

public section

/-- `FnSpec` for the 88-byte `OnceLock::initialize` used by `std::rt::cleanup`:
    takes `rdi = flagPtr`, transitions `STDOUT` `Once = 3 → 0` (setting `*flagPtr := 1#8`
    and installing a zero-capacity dummy `LineWriter`), or leaves `STDOUT` unchanged if
    `Once = 0`. -/
@[expose] def onceLockInitCleanupFnSpec (pl : LinkPlacement) (flagPtr : BitVec 64)
    (flag0 : BitVec 8) (onceVal : BitVec 32) (P Q : X86.SepProp) (stackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ =>
          ⌜a0 = flagPtr ∧ flagPtr ≠ 0#64⌝ ∗
          X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full onceVal ∗
          X86.ptsTo flagPtr .full [flag0] ∗ P
        | _ => ⌜False⌝
      post := fun _ _ => X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗ Q }

/-- Placement-generic proof of the 88-byte `OnceLock::initialize` used by `std::rt::cleanup`
    (handles both warm `onceVal = 0#32` and cold `onceVal = 3#32` paths). -/
theorem onceLockInitStdoutCleanup_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (flagPtr : BitVec 64) (flag0 : BitVec 8) (onceVal : BitVec 32)
    (P Q : X86.SepProp) (onceCallStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded onceLockInitCleanupAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hOnceCallDef : pl.isUndefWeakTarget (.sym onceCallSym false) = false)
    (hOnceCallGot : ctx ⊢ GotSlotFrozen pl (.sym onceCallSym false))
    (hWarm : onceVal = 0#32 →
      (X86.ptsTo flagPtr .full [flag0] ∗ P) ⊢ Q)
    (hCold : onceVal ≠ 0#32 →
      onceVal = 3#32 ∧
      ∀ (tuplePtr argPtr p3 : BitVec 64),
        FnSpecAt runCfg (pl.symAddr onceCallSym) ctx
          (onceCallColdFnSpec
            (stdoutGlobalAddr pl + 0x38#64)
            argPtr (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_6AtomId) true
            (X86.ptsToU64 argPtr .full tuplePtr ∗
             X86.ptsToU64 tuplePtr .full flagPtr ∗
             X86.ptsToU64 (tuplePtr + 8#64) .full (stdoutGlobalAddr pl) ∗
             X86.ptsToU64 (tuplePtr + 0x10#64) .full p3 ∗
             X86.ptsTo flagPtr .full [flag0] ∗ P)
            (X86.ptsToU64 argPtr .full tuplePtr ∗
             X86.ptsToU64 tuplePtr .full 0#64 ∗
             X86.ptsToU64 (tuplePtr + 8#64) .full (stdoutGlobalAddr pl) ∗
             X86.ptsToU64 (tuplePtr + 0x10#64) .full p3 ∗ Q)
            onceCallStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr onceLockInitCleanupAtom.id) ctx
      (onceLockInitCleanupFnSpec pl flagPtr flag0 onceVal P Q (onceCallStackNeed + 64) tls) := by
  intro rb0 retAddr cap hAlign0 hDf0 hCap
  dsimp only [onceLockInitCleanupFnSpec] at hCap ⊢
  rw [Helpers.readCallConvArgs_sysv6]
  dsimp only
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
    (⌜rb0.readReg64 .rdi = flagPtr ∧ flagPtr ≠ 0#64⌝ ∗ _)) ?_
  refine X86.Reaches.pure_left fun ⟨hRdi0, hFlagNe⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (ctx ∗ _)) ?_
  refine X86.Reaches.mono_pre
    (X86.sepConj_mono_left _ (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_right ctx hCode))) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded onceLockInitCleanupAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  let base := pl.atomAddr onceLockInitCleanupAtom.id
  let rsp0 := rb0.readReg64 .rsp
  let onceAddr := stdoutGlobalAddr pl + 0x38#64
  have hcode : ∀ off len sub,
      sliceHasNoReloc onceLockInitCleanupAtom.relocs off len = true →
      off + len ≤ onceLockInitCleanupAtom.bytes.length →
      (onceLockInitCleanupAtom.bytes.drop off).take len = sub →
      X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub :=
    fun off len sub hno hoff heq => codeAt_atom_noReloc_eq hreal hno hoff heq
  -- 0x0: mov eax, DWORD [rip + pc32(onceAddr)]
  have hPc0 := codeAt_pc32_bytes hreal
    (r := { offset := 0x2, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := 52 })
    (by decide) (Or.inl rfl) (by intro r' hr'; simp only [onceLockInitCleanupAtom, rINvMNtNtCsiaXzZB6mOEP_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2e_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2V_7cleanup0E0zEB7Atom, List.mem_cons, List.not_mem_nil, or_false] at hr'; rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (off := 0) (len := 6)
    (by decide) (by decide) (by decide) (by decide) (Or.inl (by simp))
  simp only [] at hPc0; rcases hPc0 with ⟨hw0Len, hAddr0Eq, hSlice0⟩
  obtain ⟨a0, a1, a2, a3, haEq⟩ := list_eq_four hw0Len
  have hPre0 : (onceLockInitCleanupAtom.bytes.drop 0).take 2 = [0x8b#8, 0x05#8] := by decide +kernel
  have hSuf0 : (onceLockInitCleanupAtom.bytes.drop 6).take 0 = [] := rfl
  rw [hPre0, hSuf0, haEq] at hSlice0; rw [haEq] at hAddr0Eq
  have hOnceEq0 : base + 6#64 + (a3 ++ a2 ++ a1 ++ a0 : BitVec 32).signExtend 64 = onceAddr := by
    have h1 : pl.codeTargetBase (.atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0) +
        BitVec.ofInt 64 (52 + (↑(0 : Nat) + ↑(6 : Nat) - ↑(2 : Nat))) = onceAddr := by
      rw [codeTargetBase_atom0, show (52 + (↑(0 : Nat) + ↑(6 : Nat) - ↑(2 : Nat)) : Int) = 56 by omega,
        show BitVec.ofInt 64 56 = 56#64 from BitVec.ofInt_natCast 64 56]; rfl
    rw [bv32_append_eq_word32OfBytesLE]; have h6 : BitVec.ofNat 64 (0 + 6) = 6#64 := rfl; rw [h6, h1] at hAddr0Eq; exact hAddr0Eq
  have hS0 := step_mov_reg32_rip_mem32 (cfg := runCfg) (pc := base)
    (disp := (a3 ++ a2 ++ a1 ++ a0 : BitVec 32).signExtend 64) (dst := .rax)
    (rb := rb0) (q := .full) (v := onceVal)
    (bs := [0x8b#8, 0x05#8, a0, a1, a2, a3]) (hNoExt _) (by simp) (by simp) (by
      change X86.decode [0x8b#8, 0x05#8, a0, a1, a2, a3] = _; rfl)
  simp only [List.length] at hS0
  rw [show base + BitVec.ofNat 64 6 = base + 6#64 from rfl, hOnceEq0] at hS0
  refine step_bind (by simpa [base] using hSlice0) hS0 (by sep_perm) ?_
  let rb1 := rb0.writeReg64 .rax (onceVal.zeroExtend 64)
  -- 0x6: test eax, eax
  have hS1 := step_test_reg32_reg32 (cfg := runCfg) (pc := base + 6#64) (r1 := .rax) (r2 := .rax)
    (rb := rb1) (bs := [0x85#8, 0xc0#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hS1
  rw [bv64_add_ofNat_const base 6#64 2 8#64] at hS1
  refine step_bind_exists_pure (hcode 6 2 _ (by decide) (by decide +kernel) (by decide +kernel))
    hS1 (by sep_perm) fun rb2 hAg2 => ?_
  have hZf2 : rb2.rflags.zf = decide (onceVal = 0#32) := by
    have hZ := (agreeExcept_preserves_zf (by decide : ({ af := true } : RFlagsMask).zf = false) hAg2).symm
    rw [hZ, X86Regs.setRFlags]
    simp only [rb1, readReg64_writeReg64_self, computeLogicFlags, opSizeMask, BitVec.and_self]
    have hM : ((onceVal.zeroExtend 64).truncate 32).zeroExtend 64 = onceVal.zeroExtend 64 := bv64_zext32_trunc32 onceVal
    have hM2 := bv32_zext64_and_mask onceVal
    rw [hM, hM2]
    by_cases h0 : onceVal = 0#32
    · rw [h0]; decide
    · have hNe : (onceVal.zeroExtend 64 == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; apply h0; bv_omega
      simp [h0, hNe]
  by_cases hZero : onceVal = 0#32
  · subst hZero
    have hJne := step_jcc_rel (cfg := runCfg) (pc := base + 8#64) (disp := 1#64)
      (cc := .ne) (rb := rb2) (bs := [0x75#8, 0x01#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only at hJne; simp only [List.length] at hJne; rw [show X86.evalCond .ne rb2.rflags = false from by simp [X86.evalCond, hZf2],
      ite_eq_right (by decide),
      bv64_add_ofNat_const base 8#64 2 0xa#64] at hJne
    refine step_bind (hcode 8 2 _ (by decide) (by decide +kernel) (by decide +kernel)) hJne (by sep_perm) ?_
    have hRsp2 : rb2.readReg64 .rsp = rsp0 := by
      have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rsp.toNat) = false) hAg2).symm
      simpa [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
    have hRet := X86.step_ret (cfg := runCfg) (pc := base + 0xa#64) (rb := rb2)
      (retAddr := retAddr) (q := .full) (hNoExt _)
    rw [hRsp2] at hRet
    have hPres : SysvPreserved sysv6Cc rb0 (rb2.writeReg64 .rsp (rsp0 + 8#64)) := by
      refine sysvPreserved_of_same_calleeSaved (by simp [readReg64_writeReg64_self, rsp0]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · have h := (agreeExcept_preserves_df hAg2).symm
        simpa [rb1, X86Regs.writeReg64, X86Regs.setRFlags, computeLogicFlags] using h
      · have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbx.toNat) = false) hAg2).symm
        simpa [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
      · have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbp.toNat) = false) hAg2).symm
        simpa [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
      · have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r12.toNat) = false) hAg2).symm
        simpa [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
      · have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r13.toNat) = false) hAg2).symm
        simpa [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
      · have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r14.toNat) = false) hAg2).symm
        simpa [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
      · have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r15.toNat) = false) hAg2).symm
        simpa [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
    have hStepRet := step_with_code (hcode 0xa 1 _ (by decide) (by decide +kernel) (by decide +kernel)) hRet
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb2 ∗ X86.retSlot rsp0 retAddr) ∗ _)) ?_
    refine X86.Reaches.mono_post (fun pc' => ?_) (X86.Reaches.frame _ hStepRet)
    refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsTo flagPtr .full [flag0] ∗ P) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (hWarm rfl)) ?_
    refine X86.Entails.trans (by dsimp only [X86.retSlot, rsp0, base, onceAddr]; sep_perm : _ ⊢
      ((⌜pc' = retAddr⌝ ∗ X86.regsOwn (rb2.writeReg64 .rsp (rsp0 + 8#64)) ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap ∗
        (X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗ Q)) ∗ _)) ?_
    exact finish_fnSpec_post hPres X86.Entails.rfl
  · rcases hCold hZero with ⟨hVal3, hOnceCallSpec⟩
    subst hVal3
    have hJne := step_jcc_rel (cfg := runCfg) (pc := base + 8#64) (disp := 1#64)
      (cc := .ne) (rb := rb2) (bs := [0x75#8, 0x01#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only at hJne; simp only [List.length] at hJne; rw [show X86.evalCond .ne rb2.rflags = true from by simp [X86.evalCond, hZf2],
      ite_eq_left rfl,
      show base + 8#64 + BitVec.ofNat 64 2 + 1#64 = base + 0xb#64 from by rw [bv64_add_ofNat_const base 8#64 2 (8#64 + BitVec.ofNat 64 2) rfl, bv64_add_add_const base _ 1#64 0xb#64]] at hJne
    refine step_bind (hcode 8 2 _ (by decide) (by decide +kernel) (by decide +kernel)) hJne (by sep_perm) ?_
    let rbp0 := rsp0 - 8#64
    -- Split 64 bytes: `[rsp0-64..rsp0-56)` (8B push scratch), `[rbp-0x30..rbp-0x28)` (8B unused),
    -- `[rbp-0x28..rbp-0x20)` (flagPtr), `[rbp-0x20..rbp-0x18)` (STDOUT), `[rbp-0x18..rbp-0x10)` (rbp-1),
    -- `[rbp-0x10..rbp-0x8)` (argPtr), `[rbp-0x8..rbp)` (unused), `[rsp0-8..rsp0)` (saved rbp)
    have hStkSplit : X86.stackBytes rsp0 cap ⊢
        ⌜cap ≤ rsp0.toNat⌝ ∗
        X86.ptsToUninit (rsp0 - 8#64) 8 ∗
        X86.ptsToUninit (rbp0 - 0x30#64) 8 ∗
        X86.ptsToUninit (rbp0 - 0x28#64) 8 ∗
        X86.ptsToUninit (rbp0 - 0x20#64) 8 ∗
        X86.ptsToUninit (rbp0 - 0x18#64) 8 ∗
        X86.ptsToUninit (rbp0 - 0x10#64) 8 ∗
        X86.ptsToUninit (rbp0 - 0x8#64) 8 ∗
        X86.ptsToUninit (rsp0 - 64#64) 8 ∗
        X86.stackBytes (rsp0 - 64#64) (cap - 64) := by
      have hB := X86.extract_pers (stackBytes_cap_le_rsp rsp0 cap)
      have hSp := X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 64) (by omega)
      refine X86.Entails.trans hB (X86.pure_sepConj_elim_left fun ⟨hLe, _⟩ => ?_)
      refine X86.pure_sepConj_intro_left hLe ?_
      refine X86.Entails.trans hSp ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rsp0 - 64#64) 64 ∗ _)) ?_
      have h1 := uninit_split (a := rsp0 - 64#64) (n := 8) (m := 56) (le_pow64_oli (by decide))
      have h2 := uninit_split (a := rbp0 - 0x30#64) (n := 8) (m := 48) (le_pow64_oli (by decide))
      have h3 := uninit_split (a := rbp0 - 0x28#64) (n := 8) (m := 40) (le_pow64_oli (by decide))
      have h4 := uninit_split (a := rbp0 - 0x20#64) (n := 8) (m := 32) (le_pow64_oli (by decide))
      have h5 := uninit_split (a := rbp0 - 0x18#64) (n := 8) (m := 24) (le_pow64_oli (by decide))
      have h6 := uninit_split (a := rbp0 - 0x10#64) (n := 8) (m := 16) (le_pow64_oli (by decide))
      have h7 := uninit_split (a := rbp0 - 0x8#64) (n := 8) (m := 8) (le_pow64_oli (by decide))
      rw [show rsp0 - 64#64 + BitVec.ofNat 64 8 = rbp0 - 0x30#64 from (bv64_sub_add_ofNat_const rsp0 64#64 8 (8#64 + 0x30#64)).trans (bv64_sub_sub_const_eq rsp0 8#64 0x30#64 (8#64 + 0x30#64)).symm] at h1
      rw [bv64_sub_add_ofNat_const rbp0 0x30#64 8 0x28#64] at h2
      rw [bv64_sub_add_ofNat_const rbp0 0x28#64 8 0x20#64] at h3
      rw [bv64_sub_add_ofNat_const rbp0 0x20#64 8 0x18#64] at h4
      rw [bv64_sub_add_ofNat_const rbp0 0x18#64 8 0x10#64] at h5
      rw [bv64_sub_add_ofNat_const rbp0 0x10#64 8 0x8#64] at h6
      rw [show rbp0 - 0x8#64 + BitVec.ofNat 64 8 = rsp0 - 8#64 from by rw [show rbp0 - 0x8#64 = rsp0 - (8#64 + 0x8#64) from bv64_sub_sub_const_eq rsp0 8#64 0x8#64 (8#64 + 0x8#64)]; exact bv64_sub_add_ofNat_const rsp0 (8#64 + 0x8#64) 8 8#64] at h7
      refine X86.Entails.trans (X86.sepConj_mono_left _ h1) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rbp0 - 0x30#64) 56 ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ h2) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rbp0 - 0x28#64) 48 ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ h3) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rbp0 - 0x20#64) 40 ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ h4) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rbp0 - 0x18#64) 32 ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ h5) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rbp0 - 0x10#64) 24 ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ h6) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit (rbp0 - 0x8#64) 16 ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ h7) ?_
      sep_perm
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp0 cap ∗ _)) ?_
    refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hStkSplit) ?_
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜cap ≤ rsp0.toNat⌝ ∗ _)) ?_
    refine X86.Reaches.pure_left fun hRspCap => ?_
    have hRsp2 : rb2.readReg64 .rsp = rsp0 := by
      have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rsp.toNat) = false) hAg2).symm
      simpa [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
    have hRbp2 : rb2.readReg64 .rbp = rb0.readReg64 .rbp := by
      have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbp.toNat) = false) hAg2).symm
      simpa [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne] using h
    have hRdi2 : rb2.readReg64 .rdi = flagPtr := by
      have h := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rdi.toNat) = false) hAg2).symm
      simpa [rb1, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRdi0] using h
    have hDf2 : rb2.rflags.df = false := by
      have h := (agreeExcept_preserves_df hAg2).symm
      simpa [rb1, X86Regs.writeReg64, X86Regs.setRFlags, computeLogicFlags, hDf0] using h
    -- 0xb..0xf: push rbp; mov rbp, rsp; sub rsp, 0x30
    have hC0 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 0xb#64) (src := .rbp) (rb := rb2)
      (bs := [0x55#8]) (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hC0; rw [hRsp2, hRbp2, bv64_add_ofNat_const base 0xb#64 1 0xc#64] at hC0
    refine step_bind (hcode 0xb 1 _ (by decide) (by decide +kernel) (by decide +kernel)) hC0 (by sep_perm) ?_
    let rb3 := rb2.writeReg64 .rsp rbp0
    have hC1 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xc#64) (dst := .rbp) (src := .rsp)
      (rb := rb3) (bs := [0x48#8, 0x89#8, 0xe5#8]) (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only [List.length] at hC1; rw [show rb3.readReg64 .rsp = rbp0 by simp [rb3, readReg64_writeReg64_self],
      bv64_add_ofNat_const base 0xc#64 3 0xf#64] at hC1
    refine step_bind (hcode 0xc 3 _ (by decide) (by decide +kernel) (by decide +kernel)) hC1 (by sep_perm) ?_
    let rb4 := rb3.writeReg64 .rbp rbp0
    have hC2 := step_sub_reg64_imm (cfg := runCfg) (pc := base + 0xf#64) (imm := 0x30#64)
      (r := .rsp) (rb := rb4) (bs := [0x48#8, 0x83#8, 0xec#8, 0x30#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hC2
    rw [show rb4.readReg64 .rsp = rbp0 by simp [rb4, rb3, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
      show rbp0 - 0x30#64 = rsp0 - 56#64 from bv64_sub_sub_const_eq rsp0 8#64 0x30#64 56#64,
      bv64_add_ofNat_const base 0xf#64 4 0x13#64] at hC2
    refine step_bind (hcode 0xf 4 _ (by decide) (by decide +kernel) (by decide +kernel)) hC2 (by sep_perm) ?_
    let rb5 := (rb4.writeReg64 .rsp (rsp0 - 56#64)).setRFlags
      (computeSub .Q64 rbp0 0x30#64 false rb4.rflags.df).2
    -- 0x13: lea rax, [rbp-0x28]; 0x17: mov [rax], rdi
    have hRbp5 : rb5.readReg64 .rbp = rbp0 := by
      simp [rb5, rb4, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    have hC3 := step_lea_baseDisp (cfg := runCfg) (pc := base + 0x13#64) (disp := (-0x28#64))
      (dst := .rax) (base := .rbp) (rb := rb5) (bs := [0x48#8, 0x8d#8, 0x45#8, 0xd8#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hC3; rw [hRbp5, bv64_add_neg_eq_sub rbp0 0x28#64,
      bv64_add_ofNat_const base 0x13#64 4 0x17#64] at hC3
    refine step_bind (hcode 0x13 4 _ (by decide) (by decide +kernel) (by decide +kernel)) hC3 (by sep_perm) ?_
    let rb6 := rb5.writeReg64 .rax (rbp0 - 0x28#64)
    have hC4 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x17#64) (disp := 0#64)
      (base := .rax) (src := .rdi) (rb := rb6) (bs := [0x48#8, 0x89#8, 0x38#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hC4
    rw [show rb6.readReg64 .rax = rbp0 - 0x28#64 by simp [rb6, readReg64_writeReg64_self],
      BitVec.add_zero,
      show rb6.readReg64 .rdi = flagPtr by
        simp [rb6, rb5, rb4, rb3, readReg64_setRFlags, readReg64_writeReg64_of_ne, hRdi2],
      bv64_add_ofNat_const base 0x17#64 3 0x1a#64] at hC4
    refine step_bind (hcode 0x17 3 _ (by decide) (by decide +kernel) (by decide +kernel)) hC4 (by sep_perm) ?_
    -- 0x1a: lea rcx, [rip+pc32(STDOUT)]; 0x21: mov [rax+8], rcx
    have hPc1 := codeAt_pc32_bytes hreal
      (r := { offset := 0x1d, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := -4 })
      (by decide) (Or.inl rfl) (by intro r' hr'; simp only [onceLockInitCleanupAtom, rINvMNtNtCsiaXzZB6mOEP_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2e_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2V_7cleanup0E0zEB7Atom, List.mem_cons, List.not_mem_nil, or_false] at hr'; rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (off := 0x1a) (len := 7)
      (by decide) (by decide) (by decide) (by decide) (Or.inl (by simp))
    simp only [] at hPc1; rcases hPc1 with ⟨hw1Len, hAddr1Eq, hSlice1⟩
    obtain ⟨b0, b1, b2, b3, hbEq⟩ := list_eq_four hw1Len
    have hPre1 : (onceLockInitCleanupAtom.bytes.drop 0x1a).take 3 = [0x48#8, 0x8d#8, 0x0d#8] := by decide +kernel
    have hSuf1 : (onceLockInitCleanupAtom.bytes.drop 0x21).take 0 = [] := rfl
    rw [hPre1, hSuf1, hbEq] at hSlice1; rw [hbEq] at hAddr1Eq
    have hStdEq : base + 0x21#64 + (b3 ++ b2 ++ b1 ++ b0 : BitVec 32).signExtend 64 =
        stdoutGlobalAddr pl := by
      have h1 : pl.codeTargetBase (.atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0) +
          BitVec.ofInt 64 (-4 + (↑(0x1a : Nat) + ↑(7 : Nat) - ↑(0x1d : Nat))) = stdoutGlobalAddr pl := by
        rw [codeTargetBase_atom0, show (-4 + (↑(0x1a : Nat) + ↑(7 : Nat) - ↑(0x1d : Nat)) : Int) = 0 by omega,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
      rw [bv32_append_eq_word32OfBytesLE]
      rw [show BitVec.ofNat 64 (0x1a + 7) = 0x21#64 from rfl, h1] at hAddr1Eq; exact hAddr1Eq
    have hC5 := step_lea_rip (cfg := runCfg) (pc := base + 0x1a#64)
      (disp := (b3 ++ b2 ++ b1 ++ b0 : BitVec 32).signExtend 64) (dst := .rcx) (rb := rb6)
      (bs := [0x48#8, 0x8d#8, 0x0d#8, b0, b1, b2, b3]) (hNoExt _) (by simp) (by simp) (by
        change X86.decode [0x48#8, 0x8d#8, 0x0d#8, b0, b1, b2, b3] = _; rfl)
    simp only [List.length] at hC5; rw [bv64_add_ofNat_const base 0x1a#64 7 0x21#64, hStdEq] at hC5
    refine step_bind (by simpa [base] using hSlice1) hC5 (by sep_perm) ?_
    let rb7 := rb6.writeReg64 .rcx (stdoutGlobalAddr pl)
    have hC6 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x21#64) (disp := 8#64)
      (base := .rax) (src := .rcx) (rb := rb7) (bs := [0x48#8, 0x89#8, 0x48#8, 0x08#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hC6
    rw [show rb7.readReg64 .rax = rbp0 - 0x28#64 by
        simp [rb7, rb6, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
      bv64_sub_add_const rbp0 0x28#64 8#64 0x20#64,
      show rb7.readReg64 .rcx = stdoutGlobalAddr pl by simp [rb7, readReg64_writeReg64_self],
      bv64_add_ofNat_const base 0x21#64 4 0x25#64] at hC6
    refine step_bind (hcode 0x21 4 _ (by decide) (by decide +kernel) (by decide +kernel)) hC6 (by sep_perm) ?_
    -- 0x25: lea rcx, [rbp-1]; 0x29: mov [rax+0x10], rcx
    have hRbp7 : rb7.readReg64 .rbp = rbp0 := by simp [rb7, rb6, hRbp5, readReg64_writeReg64_of_ne]
    have hC7 := step_lea_baseDisp (cfg := runCfg) (pc := base + 0x25#64) (disp := (-1#64))
      (dst := .rcx) (base := .rbp) (rb := rb7) (bs := [0x48#8, 0x8d#8, 0x4d#8, 0xff#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hC7; rw [hRbp7, bv64_add_ofNat_const base 0x25#64 4 0x29#64] at hC7
    refine step_bind (hcode 0x25 4 _ (by decide) (by decide +kernel) (by decide +kernel)) hC7 (by sep_perm) ?_
    let rb8 := rb7.writeReg64 .rcx (rbp0 + (-1#64))
    have hC8 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x29#64) (disp := 0x10#64)
      (base := .rax) (src := .rcx) (rb := rb8) (bs := [0x48#8, 0x89#8, 0x48#8, 0x10#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hC8
    rw [show rb8.readReg64 .rax = rbp0 - 0x28#64 by
        simp [rb8, rb7, rb6, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
      bv64_sub_add_const rbp0 0x28#64 0x10#64 0x18#64,
      show rb8.readReg64 .rcx = rbp0 + (-1#64) by simp [rb8, readReg64_writeReg64_self],
      bv64_add_ofNat_const base 0x29#64 4 0x2d#64] at hC8
    refine step_bind (hcode 0x29 4 _ (by decide) (by decide +kernel) (by decide +kernel)) hC8 (by sep_perm) ?_
    -- 0x2d: lea rdx, [rbp-0x10]; 0x31: mov [rdx], rax
    have hRbp8 : rb8.readReg64 .rbp = rbp0 := by simp [rb8, hRbp7, readReg64_writeReg64_of_ne]
    have hC9 := step_lea_baseDisp (cfg := runCfg) (pc := base + 0x2d#64) (disp := (-0x10#64))
      (dst := .rdx) (base := .rbp) (rb := rb8) (bs := [0x48#8, 0x8d#8, 0x55#8, 0xf0#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hC9; rw [hRbp8, bv64_add_neg_eq_sub rbp0 0x10#64,
      bv64_add_ofNat_const base 0x2d#64 4 0x31#64] at hC9
    refine step_bind (hcode 0x2d 4 _ (by decide) (by decide +kernel) (by decide +kernel)) hC9 (by sep_perm) ?_
    let rb9 := rb8.writeReg64 .rdx (rbp0 - 0x10#64)
    have hC10 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x31#64) (disp := 0#64)
      (base := .rdx) (src := .rax) (rb := rb9) (bs := [0x48#8, 0x89#8, 0x02#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hC10
    rw [show rb9.readReg64 .rdx = rbp0 - 0x10#64 by simp [rb9, readReg64_writeReg64_self],
      BitVec.add_zero,
      show rb9.readReg64 .rax = rbp0 - 0x28#64 by
        simp [rb9, rb8, rb7, rb6, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
      bv64_add_ofNat_const base 0x31#64 3 0x34#64] at hC10
    refine step_bind (hcode 0x31 3 _ (by decide) (by decide +kernel) (by decide +kernel)) hC10 (by sep_perm) ?_
    -- 0x34: lea rdi, [rip+pc32(onceAddr)]
    have hPc2 := codeAt_pc32_bytes hreal
      (r := { offset := 0x37, kind := .pc32, target := .atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0, addend := 52 })
      (by decide) (Or.inl rfl) (by intro r' hr'; simp only [onceLockInitCleanupAtom, rINvMNtNtCsiaXzZB6mOEP_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2e_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2V_7cleanup0E0zEB7Atom, List.mem_cons, List.not_mem_nil, or_false] at hr'; rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (off := 0x34) (len := 7)
      (by decide) (by decide) (by decide) (by decide) (Or.inl (by simp))
    simp only [] at hPc2; rcases hPc2 with ⟨hw2Len, hAddr2Eq, hSlice2⟩
    obtain ⟨c0, c1, c2, c3, hcEq⟩ := list_eq_four hw2Len
    have hPre2 : (onceLockInitCleanupAtom.bytes.drop 0x34).take 3 = [0x48#8, 0x8d#8, 0x3d#8] := by decide +kernel
    have hSuf2 : (onceLockInitCleanupAtom.bytes.drop 0x3b).take 0 = [] := rfl
    rw [hPre2, hSuf2, hcEq] at hSlice2; rw [hcEq] at hAddr2Eq
    have hOnceEq2 : base + 0x3b#64 + (c3 ++ c2 ++ c1 ++ c0 : BitVec 32).signExtend 64 = onceAddr := by
      have h1 : pl.codeTargetBase (.atom rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId 0) +
          BitVec.ofInt 64 (52 + (↑(0x34 : Nat) + ↑(7 : Nat) - ↑(0x37 : Nat))) = onceAddr := by
        rw [codeTargetBase_atom0, show (52 + (↑(0x34 : Nat) + ↑(7 : Nat) - ↑(0x37 : Nat)) : Int) = 56 by omega,
          show BitVec.ofInt 64 56 = 56#64 from BitVec.ofInt_natCast 64 56]; rfl
      rw [bv32_append_eq_word32OfBytesLE]
      rw [show BitVec.ofNat 64 (0x34 + 7) = 0x3b#64 from rfl, h1] at hAddr2Eq; exact hAddr2Eq
    have hC11 := step_lea_rip (cfg := runCfg) (pc := base + 0x34#64)
      (disp := (c3 ++ c2 ++ c1 ++ c0 : BitVec 32).signExtend 64) (dst := .rdi) (rb := rb9)
      (bs := [0x48#8, 0x8d#8, 0x3d#8, c0, c1, c2, c3]) (hNoExt _) (by simp) (by simp) (by
        change X86.decode [0x48#8, 0x8d#8, 0x3d#8, c0, c1, c2, c3] = _; rfl)
    simp only [List.length] at hC11; rw [bv64_add_ofNat_const base 0x34#64 7 0x3b#64, hOnceEq2] at hC11
    refine step_bind (by simpa [base] using hSlice2) hC11 (by sep_perm) ?_
    let rb10 := rb9.writeReg64 .rdi onceAddr
    -- 0x3b: lea rcx, [rip+pc32(lanon_6)]
    have hPc3 := codeAt_pc32_bytes hreal
      (r := { offset := 0x3e, kind := .pc32, target := .atom lanon_0563f8ce440dee261f897387ebbb08db_6AtomId 0, addend := -4 })
      (by decide) (Or.inl rfl) (by intro r' hr'; simp only [onceLockInitCleanupAtom, rINvMNtNtCsiaXzZB6mOEP_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2e_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2V_7cleanup0E0zEB7Atom, List.mem_cons, List.not_mem_nil, or_false] at hr'; rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (off := 0x3b) (len := 7)
      (by decide) (by decide) (by decide) (by decide) (Or.inl (by simp))
    simp only [] at hPc3; rcases hPc3 with ⟨hw3Len, hAddr3Eq, hSlice3⟩
    obtain ⟨d0, d1, d2, d3, hdEq⟩ := list_eq_four hw3Len
    have hPre3 : (onceLockInitCleanupAtom.bytes.drop 0x3b).take 3 = [0x48#8, 0x8d#8, 0x0d#8] := by decide +kernel
    have hSuf3 : (onceLockInitCleanupAtom.bytes.drop 0x42).take 0 = [] := rfl
    rw [hPre3, hSuf3, hdEq] at hSlice3; rw [hdEq] at hAddr3Eq
    have hVtEq : base + 0x42#64 + (d3 ++ d2 ++ d1 ++ d0 : BitVec 32).signExtend 64 =
        pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_6AtomId := by
      have h1 : pl.codeTargetBase (.atom lanon_0563f8ce440dee261f897387ebbb08db_6AtomId 0) +
          BitVec.ofInt 64 (-4 + (↑(0x3b : Nat) + ↑(7 : Nat) - ↑(0x3e : Nat))) =
          pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_6AtomId := by
        rw [codeTargetBase_atom0, show (-4 + (↑(0x3b : Nat) + ↑(7 : Nat) - ↑(0x3e : Nat)) : Int) = 0 by omega,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rw [bv32_append_eq_word32OfBytesLE]
      rw [show BitVec.ofNat 64 (0x3b + 7) = 0x42#64 from rfl, h1] at hAddr3Eq; exact hAddr3Eq
    have hC12 := step_lea_rip (cfg := runCfg) (pc := base + 0x3b#64)
      (disp := (d3 ++ d2 ++ d1 ++ d0 : BitVec 32).signExtend 64) (dst := .rcx) (rb := rb10)
      (bs := [0x48#8, 0x8d#8, 0x0d#8, d0, d1, d2, d3]) (hNoExt _) (by simp) (by simp) (by
        change X86.decode [0x48#8, 0x8d#8, 0x0d#8, d0, d1, d2, d3] = _; rfl)
    simp only [List.length] at hC12; rw [bv64_add_ofNat_const base 0x3b#64 7 0x42#64, hVtEq] at hC12
    refine step_bind (by simpa [base] using hSlice3) hC12 (by sep_perm) ?_
    let rb11 := rb10.writeReg64 .rcx (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_6AtomId)
    -- 0x42: lea r8, [rip+pc32(lanon_5)]
    have hPc4 := codeAt_pc32_bytes hreal
      (r := { offset := 0x45, kind := .pc32, target := .atom lanon_0563f8ce440dee261f897387ebbb08db_5AtomId 0, addend := -4 })
      (by decide) (Or.inl rfl) (by intro r' hr'; simp only [onceLockInitCleanupAtom, rINvMNtNtCsiaXzZB6mOEP_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2e_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2V_7cleanup0E0zEB7Atom, List.mem_cons, List.not_mem_nil, or_false] at hr'; rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (off := 0x42) (len := 7)
      (by decide) (by decide) (by decide) (by decide) (Or.inl (by simp))
    simp only [] at hPc4; rcases hPc4 with ⟨hw4Len, _, hSlice4⟩
    obtain ⟨e0, e1, e2, e3, heEq⟩ := list_eq_four hw4Len
    have hPre4 : (onceLockInitCleanupAtom.bytes.drop 0x42).take 3 = [0x4c#8, 0x8d#8, 0x05#8] := by decide +kernel
    have hSuf4 : (onceLockInitCleanupAtom.bytes.drop 0x49).take 0 = [] := rfl
    rw [hPre4, hSuf4, heEq] at hSlice4
    have hC13 := step_lea_rip (cfg := runCfg) (pc := base + 0x42#64)
      (disp := (e3 ++ e2 ++ e1 ++ e0 : BitVec 32).signExtend 64) (dst := .r8) (rb := rb11)
      (bs := [0x4c#8, 0x8d#8, 0x05#8, e0, e1, e2, e3]) (hNoExt _) (by simp) (by simp) (by
        change X86.decode [0x4c#8, 0x8d#8, 0x05#8, e0, e1, e2, e3] = _; rfl)
    simp only [List.length] at hC13; rw [bv64_add_ofNat_const base 0x42#64 7 0x49#64] at hC13
    refine step_bind (by simpa [base] using hSlice4) hC13 (by sep_perm) ?_
    let rb12 := rb11.writeReg64 .r8 (base + 0x49#64 + (e3 ++ e2 ++ e1 ++ e0 : BitVec 32).signExtend 64)
    -- 0x49: push 1; 0x4b: pop rsi
    have hRsp12 : rb12.readReg64 .rsp = rsp0 - 56#64 := by
      simp [rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, readReg64_setRFlags,
        readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    have hC14 := step_push_imm_w5 (cfg := runCfg) (pc := base + 0x49#64) (imm := 1#64) (rb := rb12)
      (bs := [0x6a#8, 0x01#8]) (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hC14
    rw [hRsp12, bv64_sub_sub_const_eq rsp0 56#64 8#64 64#64,
      bv64_add_ofNat_const base 0x49#64 2 0x4b#64] at hC14
    refine step_bind (hcode 0x49 2 _ (by decide) (by decide +kernel) (by decide +kernel)) hC14 (by sep_perm) ?_
    let rb13 := rb12.writeReg64 .rsp (rsp0 - 64#64)
    -- Extract `0x4b: pop rsi` (`0x5e`) AND `0x4c..0x52: call [rip + got(Once::call)]` together
    have hBytesCall : codeAtomRealizesBytes pl base 0 onceLockInitCleanupAtom.bytes slice
        onceLockInitCleanupAtom.relocs = true := by
      unfold codeAtomRealizesSlice at hreal
      simp only [Bool.and_eq_true] at hreal
      have hSort : sortRelocsByOffset onceLockInitCleanupAtom.relocs = onceLockInitCleanupAtom.relocs := by decide
      simpa [hSort] using hreal.2
    obtain ⟨hsPop, s1, s2, s3, s4, s5, s6, hsTake, hChkGot⟩ := codeAtomRealizesBytes_got7_call hBytesCall
      (by decide) (by decide)
      (r := { offset := 0x4e, kind := .gotpcrel, target := .sym onceCallSym false, addend := -4 })
      (by decide) rfl
      (by decide) (by decide) (by decide) (by decide)
      (a0 := 0x5e#8) (by decide)
    dsimp only at hsPop hsTake
    have hCodePop : X86.codeAt base slice ⊢ X86.codeAt (base + 0x4b#64) [0x5e#8] := by
      have hsub := codeAt_atom_subslice hreal (off := 0x4b) (len := 1) (by decide)
      simpa [base, hsPop] using hsub
    have hC15 := X86.step_pop_reg64 (cfg := runCfg) (pc := base + 0x4b#64) (dst := .rsi)
      (rb := rb13) (q := .full) (v := 1#64) (bs := [0x5e#8]) (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only at hC15; simp only [List.length] at hC15; rw [show rb13.readReg64 .rsp = rsp0 - 64#64 by simp [rb13, readReg64_writeReg64_self],
      bv64_sub_add_const rsp0 64#64 8#64 56#64,
      bv64_add_ofNat_const base 0x4b#64 1 0x4c#64] at hC15
    refine step_bind hCodePop hC15 (by sep_perm) ?_
    let rb14 := (rb13.writeReg64 .rsp (rsp0 - 56#64)).writeReg64 .rsi 1#64
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsToU64 (rsp0 - 64#64) .full 1#64 ∗ _)) ?_
    refine bupd_step (ptsToU64_to_uninit (rsp0 - 64#64) 1#64) ?_
    have hStk56 : (X86.stackBytes (rsp0 - 64#64) (cap - 64) ∗ X86.ptsToUninit (rsp0 - 64#64) 8) ⊢
        X86.stackBytes (rsp0 - 56#64) (cap - 56) := by
      have h := X86.stackBytes_join_entails (rsp := rsp0 - 56#64) (cap := cap - 56) (frame := 8)
        (by omega) (Nat.le_trans (by omega : cap - 56 ≤ rsp0.toNat) (Nat.le_of_lt (BitVec.isLt _)))
      rw [bv64_sub_sub_const_eq rsp0 56#64 (BitVec.ofNat 64 8) 64#64,
        show cap - 56 - 8 = cap - 64 by omega] at h
      exact X86.Entails.trans (by sep_perm) h
    -- 0x4c: call [rip + got(Once::call)]
    have hCodeGot : X86.codeAt base slice ⊢ X86.codeAt (base + 0x4c#64) [s1, s2, s3, s4, s5, s6] := by
      have hsub := codeAt_atom_subslice hreal (off := 0x4c) (len := 6) (by decide)
      simpa [base, hsTake] using hsub
    have hRsp14 : rb14.readReg64 .rsp = rsp0 - 56#64 := by
      simp [rb14, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    have hAlign14 : X86.rspAligned16 (rb14.readReg64 .rsp) := by
      rw [hRsp14]; dsimp only [rsp0]; unfold X86.rspAligned16; unfold X86.rspAlignedEntry at hAlign0; bv_omega
    have hRspGe14 : 8 ≤ (rb14.readReg64 .rsp).toNat := by
      rw [hRsp14, bv64_toNat_sub_of_le (by omega)]; omega
    have hDf14 : rb14.rflags.df = false := by
      simp [rb14, rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3,
        X86Regs.writeReg64, X86Regs.setRFlags, computeSub, hDf2]
    have hOnceSym : pl.codeTargetBase (.sym onceCallSym false) = pl.symAddr onceCallSym := by
      simp [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, hOnceCallDef]
    have hCallOnce := step_got_call (runCfg := runCfg) (pl := pl) (base := base) (off := 0x4c)
      (r := { offset := 0x4e, kind := .gotpcrel, target := .sym onceCallSym false, addend := -4 })
      (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6)
      (ctx := ctx)
      (fnSpec := onceCallColdFnSpec
        (stdoutGlobalAddr pl + 56#64)
        (rbp0 - 0x10#64) (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_6AtomId) true
        (X86.ptsToU64 (rbp0 - 0x10#64) .full (rbp0 - 0x28#64) ∗
         X86.ptsToU64 (rbp0 - 0x28#64) .full flagPtr ∗
         X86.ptsToU64 ((rbp0 - 0x28#64) + 8#64) .full (stdoutGlobalAddr pl) ∗
         X86.ptsToU64 ((rbp0 - 0x28#64) + 0x10#64) .full (rbp0 + (-1#64)) ∗
         X86.ptsTo flagPtr .full [flag0] ∗ P)
        (X86.ptsToU64 (rbp0 - 0x10#64) .full (rbp0 - 0x28#64) ∗
         X86.ptsToU64 (rbp0 - 0x28#64) .full 0#64 ∗
         X86.ptsToU64 ((rbp0 - 0x28#64) + 8#64) .full (stdoutGlobalAddr pl) ∗
         X86.ptsToU64 ((rbp0 - 0x28#64) + 0x10#64) .full (rbp0 + (-1#64)) ∗ Q)
        onceCallStackNeed tls)
      (rb := rb14) (cap := cap - 56)
      (hNoExt _) (hNoExt _) rfl rfl rfl hOnceCallDef hOnceCallGot
      (by simp [onceCallColdFnSpec, sysv6Cc, mkX86Cc])
      hAlign14 hRspGe14 hDf14 (by dsimp only [onceCallColdFnSpec]; omega)
      (by rw [hOnceSym]; exact hOnceCallSpec (rbp0 - 0x28#64) (rbp0 - 0x10#64) (rbp0 + (-1#64)))
      hChkGot
    dsimp only [onceCallColdFnSpec] at hCallOnce
    simp only [↓reduceIte] at hCallOnce
    rw [hRsp14, Helpers.readCallConvArgs_sysv6,
      show rb14.readReg64 .rdi = onceAddr by
        simp [rb14, rb13, rb12, rb11, rb10, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
      show rb14.readReg64 .rsi = 1#64 by
        simp [rb14, readReg64_writeReg64_self],
      show rb14.readReg64 .rdx = rbp0 - 0x10#64 by
        simp [rb14, rb13, rb12, rb11, rb10, rb9, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
      show rb14.readReg64 .rcx = pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_6AtomId by
        simp [rb14, rb13, rb12, rb11, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
      bv64_sub_add_const rbp0 0x28#64 8#64 0x20#64,
      bv64_sub_add_const rbp0 0x28#64 0x10#64 0x18#64,
      show base + BitVec.ofNat 64 _ = base + 0x52#64 from rfl] at hCallOnce
    refine X86.Reaches.mono_pre (P' :=
      (X86.codeAt (pl.atomAddr onceLockInitCleanupAtom.id + 0x4c#64) [s1, s2, s3, s4, s5, s6] ∗ ctx ∗ tlsRes tls ∗
        x86V4Arch.ditInv .erased ∗ X86.regsOwn rb14 ∗
        X86.stackBytes (rb0.readReg64 .rsp - 56#64) (cap - 56) ∗
        (⌜stdoutGlobalAddr pl + 0x38#64 = stdoutGlobalAddr pl + 0x38#64 ∧
          (1#64 : BitVec 64).truncate 32 ≠ 0#32 ∧
          rb0.readReg64 .rsp - 8#64 - 0x10#64 = rb0.readReg64 .rsp - 8#64 - 0x10#64 ∧
          pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_6AtomId =
            pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_6AtomId⌝ ∗
         X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 3#32 ∗
         X86.ptsToU64 (rb0.readReg64 .rsp - 8#64 - 0x10#64) .full (rb0.readReg64 .rsp - 8#64 - 0x28#64) ∗
         X86.ptsToU64 (rb0.readReg64 .rsp - 8#64 - 0x28#64) .full flagPtr ∗
         X86.ptsToU64 (rb0.readReg64 .rsp - 8#64 - 0x20#64) .full (stdoutGlobalAddr pl) ∗
         X86.ptsToU64 (rb0.readReg64 .rsp - 8#64 - 0x18#64) .full (rb0.readReg64 .rsp - 8#64 + (-1#64)) ∗
         X86.ptsTo flagPtr .full [flag0] ∗ P)) ∗ _)
      (by
        have hCodeDup : X86.codeAt base slice ⊢
            (X86.codeAt base slice ∗ X86.codeAt (base + 0x4c#64) [s1, s2, s3, s4, s5, s6]) :=
          X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) (X86.sepConj_mono_right _ hCodeGot)
        refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hCodeDup) ?_
        refine X86.Entails.trans (by sep_perm : _ ⊢
          ((X86.stackBytes (rsp0 - 64#64) (cap - 64) ∗ X86.ptsToUninit (rsp0 - 64#64) 8) ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _ hStk56) ?_
        refine X86.Entails.trans (by sep_perm : _ ⊢ (P ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_mono_left _
          (X86.pure_sepConj_intro_left
            (φ := onceAddr = onceAddr ∧ (1#64 : BitVec 64).truncate 32 ≠ 0#32 ∧
              rbp0 - 0x10#64 = rbp0 - 0x10#64 ∧
              pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_6AtomId =
                pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_6AtomId)
            ⟨rfl, by bv_omega, rfl, rfl⟩ X86.Entails.rfl)) ?_
        dsimp only [onceAddr, rbp0, rsp0, base]
        sep_perm) ?_
    refine step_call_bind_frame_w5 (nextPc := base + 0x52#64) X86.Entails.rfl hCallOnce fun rb15 => ?_
    refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.Reaches.pure_left fun ⟨hRsp15, hPres15⟩ => ?_
    have hDf15 : rb15.rflags.df = false :=
      hPres15.2.1.trans ((rflags_df_writeReg64 rb14 .rsp _).trans hDf14)
    -- 0x52: add rsp, 0x30; 0x56: pop rbp; 0x57: ret
    have hE0 := step_add_reg64_imm (cfg := runCfg) (pc := base + 0x52#64) (imm := 0x30#64)
      (r := .rsp) (rb := rb15) (bs := [0x48#8, 0x83#8, 0xc4#8, 0x30#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    simp only [List.length] at hE0; rw [hRsp15, bv64_sub_add_const rsp0 56#64 0x30#64 8#64,
      bv64_add_ofNat_const base 0x52#64 4 0x56#64] at hE0
    refine step_bind (hcode 0x52 4 _ (by decide) (by decide +kernel) (by decide +kernel)) hE0 (by sep_perm) ?_
    let rb16 := (rb15.writeReg64 .rsp (rsp0 - 8#64)).setRFlags
      (computeAdd .Q64 (rsp0 - 56#64) 0x30#64 false rb15.rflags.df).2
    have hE1 := X86.step_pop_reg64 (cfg := runCfg) (pc := base + 0x56#64) (dst := .rbp)
      (rb := rb16) (q := .full) (v := rb0.readReg64 .rbp) (bs := [0x5d#8])
      (hNoExt _) (by decide) (by decide) (by decide)
    dsimp only at hE1; simp only [List.length] at hE1; rw [show rb16.readReg64 .rsp = rsp0 - 8#64 by simp [rb16, readReg64_setRFlags, readReg64_writeReg64_self],
      bv64_sub_add_cancel rsp0 8#64,
      bv64_add_ofNat_const base 0x56#64 1 0x57#64] at hE1
    refine step_bind (hcode 0x56 1 _ (by decide) (by decide +kernel) (by decide +kernel)) hE1 (by sep_perm) ?_
    let rb17 := (rb16.writeReg64 .rsp rsp0).writeReg64 .rbp (rb0.readReg64 .rbp)
    have hFrameBupd :
        (X86.ptsToUninit (rbp0 - 0x30#64) 8 ∗
         X86.ptsToU64 (rbp0 - 0x28#64) .full 0#64 ∗
         X86.ptsToU64 (rbp0 - 0x20#64) .full (stdoutGlobalAddr pl) ∗
         X86.ptsToU64 (rbp0 - 0x18#64) .full (rbp0 + (-1#64)) ∗
         X86.ptsToU64 (rbp0 - 0x10#64) .full (rbp0 - 0x28#64) ∗
         X86.ptsToUninit (rbp0 - 0x8#64) 8 ∗
         X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
         X86.stackBytes (rsp0 - 56#64) (cap - 56)) ⊢
        |==> X86.stackBytes rsp0 cap := by
      have hB1 : (X86.ptsToU64 (rbp0 - 0x28#64) .full 0#64 ∗
          X86.ptsToU64 (rbp0 - 0x20#64) .full (stdoutGlobalAddr pl) ∗
          X86.ptsToU64 (rbp0 - 0x18#64) .full (rbp0 + (-1#64)) ∗
          X86.ptsToU64 (rbp0 - 0x10#64) .full (rbp0 - 0x28#64) ∗
          X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp)) ⊢
          |==> (X86.ptsToUninit (rbp0 - 0x28#64) 8 ∗
                X86.ptsToUninit (rbp0 - 0x20#64) 8 ∗
                X86.ptsToUninit (rbp0 - 0x18#64) 8 ∗
                X86.ptsToUninit (rbp0 - 0x10#64) 8 ∗
                X86.ptsToUninit (rsp0 - 8#64) 8) :=
        X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit _ _)
          (X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit _ _)
            (X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit _ _)
              (X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _))
                (X86.bupd_sepConj _ _))) (X86.bupd_sepConj _ _))) (X86.bupd_sepConj _ _))) (X86.bupd_sepConj _ _)
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ((X86.ptsToU64 (rbp0 - 0x28#64) .full 0#64 ∗
          X86.ptsToU64 (rbp0 - 0x20#64) .full (stdoutGlobalAddr pl) ∗
          X86.ptsToU64 (rbp0 - 0x18#64) .full (rbp0 + (-1#64)) ∗
          X86.ptsToU64 (rbp0 - 0x10#64) .full (rbp0 - 0x28#64) ∗
          X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp)) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hB1) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
      refine X86.bupd_mono ?_
      have hJ1 : (X86.ptsToUninit (rbp0 - 0x30#64) 8 ∗ X86.ptsToUninit (rbp0 - 0x28#64) 8) ⊢
          X86.ptsToUninit (rbp0 - 0x30#64) 16 := by
        simpa [bv64_sub_add_ofNat_const rbp0 0x30#64 8 0x28#64]
          using uninit_join (a := rbp0 - 0x30#64) (n := 8) (m := 8) (le_pow64_oli (by decide))
      have hJ2 : (X86.ptsToUninit (rbp0 - 0x30#64) 16 ∗ X86.ptsToUninit (rbp0 - 0x20#64) 8) ⊢
          X86.ptsToUninit (rbp0 - 0x30#64) 24 := by
        simpa [bv64_sub_add_ofNat_const rbp0 0x30#64 16 0x20#64]
          using uninit_join (a := rbp0 - 0x30#64) (n := 16) (m := 8) (le_pow64_oli (by decide))
      have hJ3 : (X86.ptsToUninit (rbp0 - 0x30#64) 24 ∗ X86.ptsToUninit (rbp0 - 0x18#64) 8) ⊢
          X86.ptsToUninit (rbp0 - 0x30#64) 32 := by
        simpa [bv64_sub_add_ofNat_const rbp0 0x30#64 24 0x18#64]
          using uninit_join (a := rbp0 - 0x30#64) (n := 24) (m := 8) (le_pow64_oli (by decide))
      have hJ4 : (X86.ptsToUninit (rbp0 - 0x30#64) 32 ∗ X86.ptsToUninit (rbp0 - 0x10#64) 8) ⊢
          X86.ptsToUninit (rbp0 - 0x30#64) 40 := by
        simpa [bv64_sub_add_ofNat_const rbp0 0x30#64 32 0x10#64]
          using uninit_join (a := rbp0 - 0x30#64) (n := 32) (m := 8) (le_pow64_oli (by decide))
      have hJ5 : (X86.ptsToUninit (rbp0 - 0x30#64) 40 ∗ X86.ptsToUninit (rbp0 - 0x8#64) 8) ⊢
          X86.ptsToUninit (rbp0 - 0x30#64) 48 := by
        simpa [bv64_sub_add_ofNat_const rbp0 0x30#64 40 0x8#64]
          using uninit_join (a := rbp0 - 0x30#64) (n := 40) (m := 8) (le_pow64_oli (by decide))
      have hJ6 : (X86.ptsToUninit (rbp0 - 0x30#64) 48 ∗ X86.ptsToUninit (rsp0 - 8#64) 8) ⊢
          X86.ptsToUninit (rsp0 - 56#64) 56 := by
        have h := uninit_join (a := rbp0 - 0x30#64) (n := 48) (m := 8) (le_pow64_oli (by decide))
        rw [show rbp0 - 0x30#64 + BitVec.ofNat 64 48 = rsp0 - 8#64 from by rw [show rbp0 - 0x30#64 = rsp0 - (8#64 + 0x30#64) from bv64_sub_sub_const_eq rsp0 8#64 0x30#64 (8#64 + 0x30#64)]; exact bv64_sub_add_ofNat_const rsp0 (8#64 + 0x30#64) 48 8#64] at h
        refine X86.Entails.trans h ?_
        rw [show rbp0 - 0x30#64 = rsp0 - 56#64 from bv64_sub_sub_const_eq rsp0 8#64 0x30#64 56#64]; exact X86.Entails.rfl
      have hStk := X86.stackBytes_join_entails (rsp := rsp0) (cap := cap) (frame := 56)
        (by omega) (Nat.le_trans (by omega : cap ≤ rsp0.toNat) (Nat.le_of_lt (BitVec.isLt _)))
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rbp0 - 0x30#64) 8 ∗ X86.ptsToUninit (rbp0 - 0x28#64) 8) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hJ1) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rbp0 - 0x30#64) 16 ∗ X86.ptsToUninit (rbp0 - 0x20#64) 8) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hJ2) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rbp0 - 0x30#64) 24 ∗ X86.ptsToUninit (rbp0 - 0x18#64) 8) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hJ3) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rbp0 - 0x30#64) 32 ∗ X86.ptsToUninit (rbp0 - 0x10#64) 8) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hJ4) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rbp0 - 0x30#64) 40 ∗ X86.ptsToUninit (rbp0 - 0x8#64) 8) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hJ5) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((X86.ptsToUninit (rbp0 - 0x30#64) 48 ∗ X86.ptsToUninit (rsp0 - 8#64) 8) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hJ6) ?_
      exact X86.Entails.trans (by sep_perm) hStk
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ((X86.ptsToUninit (rbp0 - 0x30#64) 8 ∗
         X86.ptsToU64 (rbp0 - 0x28#64) .full 0#64 ∗
         X86.ptsToU64 (rbp0 - 0x20#64) .full (stdoutGlobalAddr pl) ∗
         X86.ptsToU64 (rbp0 - 0x18#64) .full (rbp0 + (-1#64)) ∗
         X86.ptsToU64 (rbp0 - 0x10#64) .full (rbp0 - 0x28#64) ∗
         X86.ptsToUninit (rbp0 - 0x8#64) 8 ∗
         X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
         X86.stackBytes (rsp0 - 56#64) (cap - 56)) ∗ _)) ?_
    refine bupd_step hFrameBupd ?_
    have hRet := X86.step_ret (cfg := runCfg) (pc := base + 0x57#64) (rb := rb17)
      (retAddr := retAddr) (q := .full) (hNoExt _)
    rw [show rb17.readReg64 .rsp = rsp0 by
      simp [rb17, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]] at hRet
    have hPresOut : SysvPreserved sysv6Cc rb0 (rb17.writeReg64 .rsp (rsp0 + 8#64)) := by
      refine sysvPreserved_of_same_calleeSaved (by simp [rsp0, readReg64_writeReg64_self])
        (by simp [rb17, rb16, X86Regs.writeReg64, X86Regs.setRFlags, computeAdd, hDf15, hDf0]) ?_
        (by simp [rb17, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]) ?_ ?_ ?_ ?_
      · have h15 := sysvPreserved_gpr hPres15 (r := .rbx) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h2 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.rbx.toNat) = false) hAg2).symm
        simp only [rb17, rb16, readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true] at h15 ⊢
        rw [h15]; simp only [rb14, rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3,
          readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h2, rb1]
      · have h15 := sysvPreserved_gpr hPres15 (r := .r12) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h2 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r12.toNat) = false) hAg2).symm
        simp only [rb17, rb16, readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true] at h15 ⊢
        rw [h15]; simp only [rb14, rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3,
          readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h2, rb1]
      · have h15 := sysvPreserved_gpr hPres15 (r := .r13) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h2 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r13.toNat) = false) hAg2).symm
        simp only [rb17, rb16, readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true] at h15 ⊢
        rw [h15]; simp only [rb14, rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3,
          readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h2, rb1]
      · have h15 := sysvPreserved_gpr hPres15 (r := .r14) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h2 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r14.toNat) = false) hAg2).symm
        simp only [rb17, rb16, readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true] at h15 ⊢
        rw [h15]; simp only [rb14, rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3,
          readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h2, rb1]
      · have h15 := sysvPreserved_gpr hPres15 (r := .r15) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
        have h2 := (agreeExcept_preserves_reg (by decide : ((0#16 : BitVec 16).getLsbD Reg64.r15.toNat) = false) hAg2).symm
        simp only [rb17, rb16, readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true] at h15 ⊢
        rw [h15]; simp only [rb14, rb13, rb12, rb11, rb10, rb9, rb8, rb7, rb6, rb5, rb4, rb3,
          readReg64_setRFlags, readReg64_writeReg64_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, h2, rb1]
    have hStepRet := step_with_code (hcode 0x57 1 _ (by decide) (by decide +kernel) (by decide +kernel)) hRet
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb17 ∗ X86.retSlot rsp0 retAddr) ∗ _)) ?_
    refine X86.Reaches.mono_post (fun pc' => ?_) (X86.Reaches.frame _ hStepRet)
    refine X86.Entails.trans (by dsimp only [X86.retSlot, rsp0, base, onceAddr]; sep_perm : _ ⊢
      ((⌜pc' = retAddr⌝ ∗ X86.regsOwn (rb17.writeReg64 .rsp (rsp0 + 8#64)) ∗
        X86.retSlot (rb0.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb0.readReg64 .rsp) cap ∗
        (X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗ Q)) ∗ _)) ?_
    exact finish_fnSpec_post hPresOut X86.Entails.rfl

-- ═════════════════════════════════════════════════════════════════════════════
-- 3. Turnkey End-to-End Cold `stdin()` and `stdout()` Theorems (Gap 1 Complete!)
-- ═════════════════════════════════════════════════════════════════════════════

private theorem onceLockInitStdin_bytes_eq :
    onceLockInitStdinAtom.bytes = onceLockInitStdoutAtom.bytes := by decide

/-- Placement-generic turnkey cold-init proof of `std::io::stdio::stdin()`:
    transitions `stdin::INSTANCE` from initial `.data` (`Once = 3#32` + `stdinMutexUninitFields`)
    to initialized (`Once = 0#32` + existentially `stdinMutexInitFields (stdinInstanceAddr pl) bufPtr`),
    returning `stdinInstanceAddr pl` with tight parametric stack! -/
theorem stdin_cold_end_to_end_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp)
    (shimStackNeed allocStackNeed : Nat)
    (hStdinNe : stdinInstanceAddr pl ≠ 0#64)
    (hOnceCallAddr : pl.symAddr onceCallSym = pl.atomAddr onceCallAtom.id)
    (hCodeStdin : ctx ⊢ CodeAtomLoaded rNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdinAtom pl)
    (hCodeInit : ctx ⊢ CodeAtomLoaded onceLockInitStdinAtom pl)
    (hCodeOnceCall : ctx ⊢ CodeAtomLoaded onceCallAtom pl)
    (hCodeClosure : ctx ⊢ CodeAtomLoaded
      rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtNtBa_6poison5mutex5MutexINtNtNtNtBc_2io8buffered9bufreader9BufReaderNtNtB2g_5stdio8StdinRawEEE10initializeNCINvB1a_11get_or_initNCNvB2T_5stdin0E0zE0E0BcAtom pl)
    (hVtable : ctx ⊢ RODataAtomLoaded lanon_0563f8ce440dee261f897387ebbb08db_7Atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hOnceCallDef : pl.isUndefWeakTarget (.sym onceCallSym false) = false)
    (hOnceCallGot : ctx ⊢ GotSlotFrozen pl (.sym onceCallSym false))
    (hSysDef : pl.isUndefWeakTarget (.sym "syscall" false) = false)
    (hErrLocDef : pl.isUndefWeakTarget (.sym "__errno_location" false) = false)
    (hSysGot : ctx ⊢ GotSlotFrozen pl (.sym "syscall" false))
    (hErrLocGot : ctx ⊢ GotSlotFrozen pl (.sym "__errno_location" false))
    (hShimDef : pl.isUndefWeakTarget (.sym rustNoAllocShimSym false) = false)
    (hShimGot : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false))
    (hAllocDef : pl.isUndefWeakTarget (.sym rustAllocSym false) = false)
    (hAllocGot : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false))
    (hUnwrapDef : pl.isUndefWeakTarget (.sym optionUnwrapFailedSym false) = false)
    (hUnwrapGot : ctx ⊢ GotSlotFrozen pl (.sym optionUnwrapFailedSym false))
    (hErrDef : pl.isUndefWeakTarget (.sym rawVecHandleErrorSym false) = false)
    (hErrGot : ctx ⊢ GotSlotFrozen pl (.sym rawVecHandleErrorSym false))
    (hShim : FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
      (rustNoAllocShimTlsFnSpec shimStackNeed tls))
    (hAlloc : FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
      (rustAllocBytesOkFnSpec 8192 P Q allocStackNeed tls)) :
    let clStack := max 256 (max (shimStackNeed + 48) (allocStackNeed + 48))
    let totalStack := clStack + 208
    FnSpecAt runCfg (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdinAtomId) ctx
      (stdinColdOrWarmFnSpec pl
        (X86.ptsToU32 (stdinInstanceAddr pl + 0x30#64) .full 3#32 ∗
         stdinMutexUninitFields (stdinInstanceAddr pl) ∗ P)
        (X86.ptsToU32 (stdinInstanceAddr pl + 0x30#64) .full 0#32 ∗
         (∃ₛ bufPtr : BitVec 64,
           stdinMutexInitFields (stdinInstanceAddr pl) bufPtr ∗ Q bufPtr))
        totalStack tls) := by
  intro clStack totalStack
  have hVtSlot := X86.Entails.trans hVtable
    (roData_vtable_slot20 lanon_0563f8ce440dee261f897387ebbb08db_7Atom pl
      rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtNtBa_6poison5mutex5MutexINtNtNtNtBc_2io8buffered9bufreader9BufReaderNtNtB2g_5stdio8StdinRawEEE10initializeNCINvB1a_11get_or_initNCNvB2T_5stdin0E0zE0E0BcAtomId)
  have hInit := onceLockInit84_fnSpecAt (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
    onceLockInitStdinAtom
    rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtomId
    lanon_0563f8ce440dee261f897387ebbb08db_7AtomId
    lanon_0563f8ce440dee261f897387ebbb08db_5AtomId
    48 3#32 (stdinMutexUninitFields (stdinInstanceAddr pl) ∗ P)
    (∃ₛ bufPtr : BitVec 64, stdinMutexInitFields (stdinInstanceAddr pl) bufPtr ∗ Q bufPtr)
    (clStack + 112) rfl rfl onceLockInitStdin_bytes_eq hCodeInit hNoExt hOnceCallDef hOnceCallGot
    (fun h => by cases h)
    (fun _ => ⟨rfl, fun slotPtr argPtr p2 => by
      have hCl := stdinInitClosure_fnSpecAt (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
        argPtr slotPtr (stdinInstanceAddr pl)
        (X86.ptsToU64 (slotPtr + 8#64) .full p2 ∗ P)
        (fun bufPtr => X86.ptsToU64 (slotPtr + 8#64) .full p2 ∗ Q bufPtr)
        shimStackNeed allocStackNeed clStack
        (by omega) (by omega) (by omega)
        hCodeClosure hNoExt hShimDef hShimGot hAllocDef hAllocGot hUnwrapDef hUnwrapGot
        hErrDef hErrGot hShim
        (fnSpecAt_conseq (fnSpecAt_frame_r_w5 (X86.ptsToU64 (slotPtr + 8#64) .full p2) hAlloc)
          rfl (Nat.le_refl _) rfl rfl
          (fun args => by
            dsimp only [rustAllocBytesOkFnSpec]; split
            · refine X86.pure_sepConj_elim_left fun h => ?_
              refine X86.Entails.trans (by sep_perm : _ ⊢ (P ∗ _)) ?_
              exact X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left h X86.Entails.rfl)) (by sep_perm)
            · exact X86.pure_elim False.elim)
          (fun _ rets => by
            dsimp only [rustAllocBytesOkFnSpec]
            rw [X86.sepExists_sepConj_left]
            refine X86.sepExists_mono fun bufPtr => ?_
            refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜rets = [.int .w64 bufPtr] ∧ bufPtr ≠ 0#64⌝ ∗ _)) ?_
            refine X86.pure_sepConj_elim_left fun h => X86.pure_sepConj_intro_left h (by sep_perm)))
      have hCl' : FnSpecAt runCfg
          (pl.atomAddr rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtNtBa_6poison5mutex5MutexINtNtNtNtBc_2io8buffered9bufreader9BufReaderNtNtB2g_5stdio8StdinRawEEE10initializeNCINvB1a_11get_or_initNCNvB2T_5stdin0E0zE0E0BcAtomId)
          ctx
          { cc := sysv6Cc, stackNeed := clStack, tls := tls
            spec :=
              { cc := ccSysv6
                pre := fun args => match args with
                  | .int .w64 a0 :: _ =>
                    ⌜a0 = argPtr⌝ ∗
                    X86.ptsToU64 argPtr .full slotPtr ∗
                    X86.ptsToU64 slotPtr .full (stdinInstanceAddr pl) ∗
                    X86.ptsToU64 (slotPtr + 8#64) .full p2 ∗
                    stdinMutexUninitFields (stdinInstanceAddr pl) ∗ P
                  | _ => ⌜False⌝
                post := fun _ _ =>
                  X86.ptsToU64 argPtr .full slotPtr ∗
                  X86.ptsToU64 slotPtr .full 0#64 ∗
                  X86.ptsToU64 (slotPtr + 8#64) .full p2 ∗
                  (∃ₛ bufPtr : BitVec 64,
                    stdinMutexInitFields (stdinInstanceAddr pl) bufPtr ∗ Q bufPtr) } } := by
        refine fnSpecAt_conseq hCl rfl (Nat.le_refl _) rfl rfl (fun args => ?_) (fun _ _ => ?_)
        · dsimp only [stdinInitClosureFnSpec]; split
          · refine X86.pure_sepConj_elim_left fun h0 => ?_
            exact X86.pure_sepConj_intro_left ⟨h0, hStdinNe⟩ (by sep_perm)
          · exact X86.pure_elim False.elim
        · dsimp only [stdinInitClosureFnSpec]
          refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
          refine X86.sepExists_elim fun bufPtr => ?_
          refine X86.Entails.trans (by sep_perm : _ ⊢
            (X86.ptsToU64 (slotPtr + 8#64) .full p2 ∗
             (stdinMutexInitFields (stdinInstanceAddr pl) bufPtr ∗ Q bufPtr))) ?_
          exact X86.sepConj_mono_right _
            (X86.sepExists_intro (fun bp => stdinMutexInitFields (stdinInstanceAddr pl) bp ∗ Q bp) bufPtr)
      have hOC := onceCall_cold_fnSpecAt (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
        (stdinInstanceAddr pl + 0x30#64) argPtr
        (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_7AtomId)
        (pl.atomAddr rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtNtBa_6poison5mutex5MutexINtNtNtNtBc_2io8buffered9bufreader9BufReaderNtNtB2g_5stdio8StdinRawEEE10initializeNCINvB1a_11get_or_initNCNvB2T_5stdin0E0zE0E0BcAtomId)
        true
        (X86.ptsToU64 argPtr .full slotPtr ∗
         X86.ptsToU64 slotPtr .full (stdinInstanceAddr pl) ∗
         X86.ptsToU64 (slotPtr + 8#64) .full p2 ∗
         stdinMutexUninitFields (stdinInstanceAddr pl) ∗ P)
        (X86.ptsToU64 argPtr .full slotPtr ∗
         X86.ptsToU64 slotPtr .full 0#64 ∗
         X86.ptsToU64 (slotPtr + 8#64) .full p2 ∗
         (∃ₛ bufPtr : BitVec 64,
           stdinMutexInitFields (stdinInstanceAddr pl) bufPtr ∗ Q bufPtr))
        clStack hCodeOnceCall hNoExt hVtSlot
        (fun _ => ⟨hSysDef, hErrLocDef, hSysGot, hErrLocGot⟩)
        (fun h => by cases h) hCl'
      rw [hOnceCallAddr]
      refine fnSpecAt_conseq hOC rfl (Nat.le_refl _) rfl rfl (fun args => ?_) (fun _ _ => ?_)
      · dsimp only [onceCallColdFnSpec]; split
        · refine X86.pure_sepConj_elim_left fun h => ?_
          exact X86.pure_sepConj_intro_left h (by sep_perm)
        · exact X86.pure_elim False.elim
      · dsimp only [onceCallColdFnSpec]; sep_perm⟩)
  exact stdin_coldOrWarm_fnSpecAt (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
    3#32 (stdinMutexUninitFields (stdinInstanceAddr pl) ∗ P)
    (X86.ptsToU32 (stdinInstanceAddr pl + 0x30#64) .full 0#32 ∗
     (∃ₛ bufPtr : BitVec 64,
       stdinMutexInitFields (stdinInstanceAddr pl) bufPtr ∗ Q bufPtr))
    (clStack + 160) totalStack (by omega) (by omega) hCodeStdin hNoExt
    (fun h => by cases h) (fun _ => hInit)

/-- Placement-generic turnkey cold-init proof of `STDOUT`'s `OnceLock::initialize`:
    transitions `STDOUT` from initial `.data` (`Once = 3#32` + `stdoutLockUninitFields`)
    to initialized (`Once = 0#32` + existentially `stdoutLockInitFields (stdoutGlobalAddr pl) 0x400#64 bufPtr`)
    with tight parametric stack (`clStack + 160`). -/
theorem onceLockInitStdout_end_to_end_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp)
    (shimStackNeed allocStackNeed : Nat)
    (hStdoutNe : stdoutGlobalAddr pl ≠ 0#64)
    (hOnceCallAddr : pl.symAddr onceCallSym = pl.atomAddr onceCallAtom.id)
    (hCodeInit : ctx ⊢ CodeAtomLoaded onceLockInitStdoutAtom pl)
    (hCodeOnceCall : ctx ⊢ CodeAtomLoaded onceCallAtom pl)
    (hCodeClosure : ctx ⊢ CodeAtomLoaded
      rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_6stdout0E0zE0E0BcAtom pl)
    (hVtable : ctx ⊢ RODataAtomLoaded lanon_0563f8ce440dee261f897387ebbb08db_3Atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hOnceCallDef : pl.isUndefWeakTarget (.sym onceCallSym false) = false)
    (hOnceCallGot : ctx ⊢ GotSlotFrozen pl (.sym onceCallSym false))
    (hSysDef : pl.isUndefWeakTarget (.sym "syscall" false) = false)
    (hErrLocDef : pl.isUndefWeakTarget (.sym "__errno_location" false) = false)
    (hSysGot : ctx ⊢ GotSlotFrozen pl (.sym "syscall" false))
    (hErrLocGot : ctx ⊢ GotSlotFrozen pl (.sym "__errno_location" false))
    (hShimDef : pl.isUndefWeakTarget (.sym rustNoAllocShimSym false) = false)
    (hShimGot : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false))
    (hAllocDef : pl.isUndefWeakTarget (.sym rustAllocSym false) = false)
    (hAllocGot : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false))
    (hUnwrapDef : pl.isUndefWeakTarget (.sym optionUnwrapFailedSym false) = false)
    (hUnwrapGot : ctx ⊢ GotSlotFrozen pl (.sym optionUnwrapFailedSym false))
    (hErrDef : pl.isUndefWeakTarget (.sym rawVecHandleErrorSym false) = false)
    (hErrGot : ctx ⊢ GotSlotFrozen pl (.sym rawVecHandleErrorSym false))
    (hShim : FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
      (rustNoAllocShimTlsFnSpec shimStackNeed tls))
    (hAlloc : FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
      (rustAllocBytesOkFnSpec 1024 P Q allocStackNeed tls)) :
    let clStack := max 256 (max (shimStackNeed + 48) (allocStackNeed + 48))
    FnSpecAt runCfg (pl.atomAddr onceLockInitStdoutAtom.id) ctx
      (onceLockInitZeroArgFnSpec
        (X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 3#32 ∗
         (stdoutLockUninitFields (stdoutGlobalAddr pl) ∗ P))
        (X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗
         (∃ₛ bufPtr : BitVec 64,
           stdoutLockInitFields (stdoutGlobalAddr pl) 0x400#64 bufPtr ∗ Q bufPtr))
        (clStack + 160) tls) := by
  intro clStack
  have hVtSlot := X86.Entails.trans hVtable
    (roData_vtable_slot20 lanon_0563f8ce440dee261f897387ebbb08db_3Atom pl
      rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_6stdout0E0zE0E0BcAtomId)
  exact onceLockInit84_fnSpecAt (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
    onceLockInitStdoutAtom
    rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId
    lanon_0563f8ce440dee261f897387ebbb08db_3AtomId
    lanon_0563f8ce440dee261f897387ebbb08db_5AtomId
    56 3#32 (stdoutLockUninitFields (stdoutGlobalAddr pl) ∗ P)
    (∃ₛ bufPtr : BitVec 64, stdoutLockInitFields (stdoutGlobalAddr pl) 0x400#64 bufPtr ∗ Q bufPtr)
    (clStack + 112) rfl rfl rfl hCodeInit hNoExt hOnceCallDef hOnceCallGot
    (fun h => by cases h)
    (fun _ => ⟨rfl, fun slotPtr argPtr p2 => by
      have hCl := stdoutInitClosure_fnSpecAt (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
        argPtr slotPtr (stdoutGlobalAddr pl)
        (X86.ptsToU64 (slotPtr + 8#64) .full p2 ∗ P)
        (fun bufPtr => X86.ptsToU64 (slotPtr + 8#64) .full p2 ∗ Q bufPtr)
        shimStackNeed allocStackNeed clStack
        (by omega) (by omega) (by omega)
        hCodeClosure hNoExt hShimDef hShimGot hAllocDef hAllocGot hUnwrapDef hUnwrapGot
        hErrDef hErrGot hShim
        (fnSpecAt_conseq (fnSpecAt_frame_r_w5 (X86.ptsToU64 (slotPtr + 8#64) .full p2) hAlloc)
          rfl (Nat.le_refl _) rfl rfl
          (fun args => by
            dsimp only [rustAllocBytesOkFnSpec]; split
            · refine X86.pure_sepConj_elim_left fun h => ?_
              refine X86.Entails.trans (by sep_perm : _ ⊢ (P ∗ _)) ?_
              exact X86.Entails.trans (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left h X86.Entails.rfl)) (by sep_perm)
            · exact X86.pure_elim False.elim)
          (fun _ rets => by
            dsimp only [rustAllocBytesOkFnSpec]
            rw [X86.sepExists_sepConj_left]
            refine X86.sepExists_mono fun bufPtr => ?_
            refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜rets = [.int .w64 bufPtr] ∧ bufPtr ≠ 0#64⌝ ∗ _)) ?_
            refine X86.pure_sepConj_elim_left fun h => X86.pure_sepConj_intro_left h (by sep_perm)))
      have hCl' : FnSpecAt runCfg
          (pl.atomAddr rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_6stdout0E0zE0E0BcAtomId)
          ctx
          { cc := sysv6Cc, stackNeed := clStack, tls := tls
            spec :=
              { cc := ccSysv6
                pre := fun args => match args with
                  | .int .w64 a0 :: _ =>
                    ⌜a0 = argPtr⌝ ∗
                    X86.ptsToU64 argPtr .full slotPtr ∗
                    X86.ptsToU64 slotPtr .full (stdoutGlobalAddr pl) ∗
                    X86.ptsToU64 (slotPtr + 8#64) .full p2 ∗
                    stdoutLockUninitFields (stdoutGlobalAddr pl) ∗ P
                  | _ => ⌜False⌝
                post := fun _ _ =>
                  X86.ptsToU64 argPtr .full slotPtr ∗
                  X86.ptsToU64 slotPtr .full 0#64 ∗
                  X86.ptsToU64 (slotPtr + 8#64) .full p2 ∗
                  (∃ₛ bufPtr : BitVec 64,
                    stdoutLockInitFields (stdoutGlobalAddr pl) 0x400#64 bufPtr ∗ Q bufPtr) } } := by
        refine fnSpecAt_conseq hCl rfl (Nat.le_refl _) rfl rfl (fun args => ?_) (fun _ _ => ?_)
        · dsimp only [stdoutInitClosureFnSpec]; split
          · refine X86.pure_sepConj_elim_left fun h0 => ?_
            exact X86.pure_sepConj_intro_left ⟨h0, hStdoutNe⟩ (by sep_perm)
          · exact X86.pure_elim False.elim
        · dsimp only [stdoutInitClosureFnSpec]
          refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
          refine X86.sepExists_elim fun bufPtr => ?_
          refine X86.Entails.trans (by sep_perm : _ ⊢
            (X86.ptsToU64 (slotPtr + 8#64) .full p2 ∗
             (stdoutLockInitFields (stdoutGlobalAddr pl) 0x400#64 bufPtr ∗ Q bufPtr))) ?_
          exact X86.sepConj_mono_right _
            (X86.sepExists_intro (fun bp => stdoutLockInitFields (stdoutGlobalAddr pl) 0x400#64 bp ∗ Q bp) bufPtr)
      have hOC := onceCall_cold_fnSpecAt (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
        (stdoutGlobalAddr pl + 0x38#64) argPtr
        (pl.atomAddr lanon_0563f8ce440dee261f897387ebbb08db_3AtomId)
        (pl.atomAddr rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_6stdout0E0zE0E0BcAtomId)
        true
        (X86.ptsToU64 argPtr .full slotPtr ∗
         X86.ptsToU64 slotPtr .full (stdoutGlobalAddr pl) ∗
         X86.ptsToU64 (slotPtr + 8#64) .full p2 ∗
         stdoutLockUninitFields (stdoutGlobalAddr pl) ∗ P)
        (X86.ptsToU64 argPtr .full slotPtr ∗
         X86.ptsToU64 slotPtr .full 0#64 ∗
         X86.ptsToU64 (slotPtr + 8#64) .full p2 ∗
         (∃ₛ bufPtr : BitVec 64,
           stdoutLockInitFields (stdoutGlobalAddr pl) 0x400#64 bufPtr ∗ Q bufPtr))
        clStack hCodeOnceCall hNoExt hVtSlot
        (fun _ => ⟨hSysDef, hErrLocDef, hSysGot, hErrLocGot⟩)
        (fun h => by cases h) hCl'
      rw [hOnceCallAddr]
      refine fnSpecAt_conseq hOC rfl (Nat.le_refl _) rfl rfl (fun args => ?_) (fun _ _ => ?_)
      · dsimp only [onceCallColdFnSpec]; split
        · refine X86.pure_sepConj_elim_left fun h => ?_
          exact X86.pure_sepConj_intro_left h (by sep_perm)
        · exact X86.pure_elim False.elim
      · dsimp only [onceCallColdFnSpec]; sep_perm⟩)

/-- Placement-generic turnkey cold-init proof of `std::io::stdio::stdout()`:
    transitions `STDOUT` from initial `.data` (`Once = 3#32` + `stdoutLockUninitFields`)
    to initialized (`Once = 0#32` + existentially `stdoutLockInitFields (stdoutGlobalAddr pl) 0x400#64 bufPtr`),
    returning `stdoutGlobalAddr pl` with tight parametric stack! -/
theorem stdout_cold_end_to_end_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp)
    (shimStackNeed allocStackNeed : Nat)
    (hStdoutNe : stdoutGlobalAddr pl ≠ 0#64)
    (hOnceCallAddr : pl.symAddr onceCallSym = pl.atomAddr onceCallAtom.id)
    (hCodeStdout : ctx ⊢ CodeAtomLoaded rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stdoutAtom pl)
    (hCodeInit : ctx ⊢ CodeAtomLoaded onceLockInitStdoutAtom pl)
    (hCodeOnceCall : ctx ⊢ CodeAtomLoaded onceCallAtom pl)
    (hCodeClosure : ctx ⊢ CodeAtomLoaded
      rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtBa_14reentrant_lock13ReentrantLockINtNtCs9L9tuJX2du2_4core4cell7RefCellINtNtNtNtBc_2io8buffered10linewriter10LineWriterNtNtB31_5stdio9StdoutRawEEEE10initializeNCINvB1a_11get_or_initNCNvB3I_6stdout0E0zE0E0BcAtom pl)
    (hVtable : ctx ⊢ RODataAtomLoaded lanon_0563f8ce440dee261f897387ebbb08db_3Atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hOnceCallDef : pl.isUndefWeakTarget (.sym onceCallSym false) = false)
    (hOnceCallGot : ctx ⊢ GotSlotFrozen pl (.sym onceCallSym false))
    (hSysDef : pl.isUndefWeakTarget (.sym "syscall" false) = false)
    (hErrLocDef : pl.isUndefWeakTarget (.sym "__errno_location" false) = false)
    (hSysGot : ctx ⊢ GotSlotFrozen pl (.sym "syscall" false))
    (hErrLocGot : ctx ⊢ GotSlotFrozen pl (.sym "__errno_location" false))
    (hShimDef : pl.isUndefWeakTarget (.sym rustNoAllocShimSym false) = false)
    (hShimGot : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false))
    (hAllocDef : pl.isUndefWeakTarget (.sym rustAllocSym false) = false)
    (hAllocGot : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false))
    (hUnwrapDef : pl.isUndefWeakTarget (.sym optionUnwrapFailedSym false) = false)
    (hUnwrapGot : ctx ⊢ GotSlotFrozen pl (.sym optionUnwrapFailedSym false))
    (hErrDef : pl.isUndefWeakTarget (.sym rawVecHandleErrorSym false) = false)
    (hErrGot : ctx ⊢ GotSlotFrozen pl (.sym rawVecHandleErrorSym false))
    (hShim : FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
      (rustNoAllocShimTlsFnSpec shimStackNeed tls))
    (hAlloc : FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
      (rustAllocBytesOkFnSpec 1024 P Q allocStackNeed tls)) :
    let clStack := max 256 (max (shimStackNeed + 48) (allocStackNeed + 48))
    let totalStack := clStack + 208
    FnSpecAt runCfg (pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stdoutAtomId) ctx
      (stdoutColdOrWarmFnSpec pl
        (X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 3#32 ∗
         stdoutLockUninitFields (stdoutGlobalAddr pl) ∗ P)
        (X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗
         (∃ₛ bufPtr : BitVec 64,
           stdoutLockInitFields (stdoutGlobalAddr pl) 0x400#64 bufPtr ∗ Q bufPtr))
        totalStack tls) := by
  intro clStack totalStack
  have hInit := onceLockInitStdout_end_to_end_fnSpecAt (runCfg := runCfg) (tls := tls)
    (pl := pl) (ctx := ctx) P Q shimStackNeed allocStackNeed hStdoutNe hOnceCallAddr
    hCodeInit hCodeOnceCall hCodeClosure hVtable hNoExt hOnceCallDef hOnceCallGot
    hSysDef hErrLocDef hSysGot hErrLocGot hShimDef hShimGot hAllocDef hAllocGot
    hUnwrapDef hUnwrapGot hErrDef hErrGot hShim hAlloc
  exact stdout_coldOrWarm_fnSpecAt (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
    3#32 (stdoutLockUninitFields (stdoutGlobalAddr pl) ∗ P)
    (X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗
     (∃ₛ bufPtr : BitVec 64,
       stdoutLockInitFields (stdoutGlobalAddr pl) 0x400#64 bufPtr ∗ Q bufPtr))
    (clStack + 160) totalStack (by omega) (by omega) hCodeStdout hNoExt
    (fun h => by cases h) (fun _ => hInit)

end

end VerifiedLibraries.RustStdX86
