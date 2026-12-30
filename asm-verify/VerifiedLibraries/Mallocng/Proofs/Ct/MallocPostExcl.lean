/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Ct.MallocDelta

import VerifiedLibraries.Mallocng.Proofs.Pure.Enframe
import ProofLib.Arm64.Effects.Tactics
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.BV.MemEval
import ProofLib.Core.Pure.Bytes
import ProofLib.Core.Pure.Align
import ProofLib.Core.BV.Solve
import ProofLib.Core.Process.FastElfCore

/-!
# Post-Excl Fast-Path `malloc` CT & Functional Proofs (`VerifiedLibraries.Mallocng.Proofs.Ct.MallocPostExcl`)

Mode-polymorphic (`AllocEffMode.ct` and `.erased`), placement-generic (`LinkPlacement`) proofs for
the post-LL/SC half of fast-path `malloc`:
1. `allocSlot_postExcl_m_ok`: `alloc_slot + 0x1e0` → `ret` (`__libc_malloc_impl + 0x300`), covering
   both `7 ≤ sc.val ≤ 38` (`ctx.bounces[sc - 7] = 0`) and outside;
2. `libcMallocImpl_postExcl_m_ok`: `__libc_malloc_impl + 0x300` → `__unlock` (`unlockFast_m_ok`) →
   inlined `enframe` across all offset-wrap, zero/nonzero-offset, and `rem = 4` vs `rem ≥ 12`
   branches → `ret` (`rb0.x30`);
3. `malloc_postExcl_m_ok`: combined proof from `alloc_slot + 0x1e0` to `rb0.x30` matching the exact
   postcondition of `MallocPreExcl` + `ExclLoop.allocSlot_exclLoop_reaches`;
4. Specializations: `malloc_postExcl_reachesEff_ct`, `libcMallocImpl_postExcl_reachesEff_ct`,
   `malloc_postExcl_erased_ok`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Proofs.Ct

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Effects
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

/-! ## 1. Public Seam Predicates (`alloc_slot` Exit ↔ `__libc_malloc_impl + 0x300`) -/

/-- Saved 80-byte (`0x50`) `__libc_malloc_impl` call-stack frame after `alloc_slot` returns. -/
@[expose] public def allocImplSavedStack (sp : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  let sp1 := sp - 0x50#64
  ptsTo sp1 .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp1 + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
  ptsTo (sp1 + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
  ptsTo (sp1 + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
  ptsToU64 (sp1 + 0x40#64) .full rb0.x25 ∗
  ptsToAny (sp1 + 0x48#64) 8

/-- Register invariant immediately after `alloc_slot` returns to `__libc_malloc_impl + 0x300`. -/
@[expose] public def AllocPostSlotRegs (pl : LinkPlacement) (rb0 rb : MachineRegs)
    (metaAddr : BitVec 64) (n : Nat) : Prop :=
  rb.x0 = 1#64 ∧
  rb.x19 = BitVec.ofNat 64 (mallocngSizeClass n).val ∧
  rb.x20 = BitVec.ofNat 64 n ∧
  rb.x21 = BitVec.ofNat 64 (mallocngSizeClass n).val ∧
  rb.x22 = metaAddr ∧
  rb.x23 = rb0.x23 ∧
  rb.x24 = Arm64.Obj.pageOf (pl.atomAddr malloc_lockAtom.id) ∧
  rb.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) ∧
  rb.x26 = rb0.x26 ∧
  rb.x27 = rb0.x27 ∧
  rb.x28 = rb0.x28 ∧
  rb.x29 = rb0.sp - 0x50#64 ∧
  rb.x30 = pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x300#64 ∧
  rb.sp = rb0.sp - 0x50#64 ∧
  rb.simd = rb0.simd

/-! ## 2. Private Pure, BitVec, Memory-Carving, & Separation-Logic Helpers -/

private theorem evalPureInstrs_nil {pc : BitVec 64} {rb : MachineRegs} :
    evalPureInstrs pc [] rb = some rb := rfl

private theorem evalPureInstrs_cons {pc : BitVec 64} {inst : Instr} {rest : List Instr}
    {rb rb1 rb2 : MachineRegs}
    (h1 : evalPureInstr? pc inst rb = some (pc + 4#64, rb1))
    (h2 : evalPureInstrs (pc + 4#64) rest rb1 = some rb2) :
    evalPureInstrs pc (inst :: rest) rb = some rb2 := by
  simp only [evalPureInstrs, h1, beq_self_eq_true, ↓reduceIte, h2]

/-! ### Fast Kernel-Replay Helpers (Strided `fastDropBytes` + `rfl`) -/

private theorem alloc_slotAtom_len : alloc_slotAtom.bytes.length = 2360 :=
  (FastElfCore.fastLenBytes_eq_length _).symm.trans rfl
private theorem malloc_implAtom_len : mallocng_malloc_libc_malloc_implAtom.bytes.length = 1112 :=
  (FastElfCore.fastLenBytes_eq_length _).symm.trans rfl
private theorem debruijn_len : debruijn32_4681Atom.bytes.length = 32 :=
  (FastElfCore.fastLenBytes_eq_length _).symm.trans rfl
private theorem size_classes_len : malloc_size_classesAtom.bytes.length = 96 :=
  (FastElfCore.fastLenBytes_eq_length _).symm.trans rfl

private theorem as_bound {off : Nat} (h : Nat.ble (off + 4) 2360 = true := by rfl) :
    off + 4 ≤ alloc_slotAtom.bytes.length := alloc_slotAtom_len ▸ Nat.le_of_ble_eq_true h
private theorem mi_bound {off : Nat} (h : Nat.ble (off + 4) 1112 = true := by rfl) :
    off + 4 ≤ mallocng_malloc_libc_malloc_implAtom.bytes.length :=
  malloc_implAtom_len ▸ Nat.le_of_ble_eq_true h

private def headWord32LE : List (BitVec 8) → BitVec 32
  | b0 :: b1 :: b2 :: b3 :: _ => b3 ++ b2 ++ b1 ++ b0
  | xs => word32OfBytesLE xs 0

private theorem headWord32LE_eq (xs : List (BitVec 8)) :
    headWord32LE xs = word32OfBytesLE xs 0 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> rfl

private theorem word32OfBytesLE_drop0 (xs : List (BitVec 8)) (off : Nat) :
    word32OfBytesLE (xs.drop off) 0 = word32OfBytesLE xs off := by
  simp only [word32OfBytesLE, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]

private noncomputable def fastWord32At (bs : List (BitVec 8)) (off : Nat) : BitVec 32 :=
  headWord32LE (FastElfCore.fastDropBytes off bs)

private theorem fastWord32At_eq (bs : List (BitVec 8)) (off : Nat) :
    fastWord32At bs off = word32OfBytesLE bs off := by
  rw [fastWord32At, headWord32LE_eq, FastElfCore.fastDropBytes_eq_drop, word32OfBytesLE_drop0]

private noncomputable def fastDecodeAt (bs : List (BitVec 8)) (off : Nat) : Option Instr :=
  FastElfCore.withNat (fastWord32At bs off).toNat fun n => Arm64.decode (BitVec.ofNat 32 n)

private theorem fast_decode {atom : CodeAtom} {off : Nat} {inst : Instr}
    (h : fastDecodeAt atom.bytes off = some inst := by rfl) :
    Arm64.decode (word32OfBytesLE atom.bytes off) = some inst := by
  simpa only [fastDecodeAt, FastElfCore.withNat_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    fastWord32At_eq] using h

private theorem fast_word32 {atom : CodeAtom} {off : Nat} {w : BitVec 32}
    (h : fastWord32At atom.bytes off = w := by rfl) : word32OfBytesLE atom.bytes off = w :=
  (fastWord32At_eq atom.bytes off).symm.trans h

private theorem fast_word32_mask {atom : CodeAtom} {off : Nat} {mask expected : BitVec 32}
    (h : fastWord32At atom.bytes off &&& mask = expected := by rfl) :
    word32OfBytesLE atom.bytes off &&& mask = expected := by
  rw [← fastWord32At_eq]; exact h

private theorem fast_relaxableAdrpAddAt {atom : CodeAtom} {off : Nat}
    {rd : BitVec 32} {r1 : RelocSite}
    (h : (match relocSiteAt atom.relocs off with
      | none => none
      | some r1 => if r1.kind != .adrpHi21 then none else match relocSiteAt atom.relocs (off + 4) with
        | none => none
        | some r2 =>
          FastElfCore.withNat (fastWord32At atom.bytes off).toNat fun wn0 =>
          FastElfCore.withNat (fastWord32At atom.bytes (off + 4)).toNat fun wn1 =>
            let w0 := BitVec.ofNat 32 wn0; let w1 := BitVec.ofNat 32 wn1; let rd := w0 &&& 0x1f#32
            if r2.kind == .addLo12 && r1.target == r2.target && r1.addend == r2.addend &&
               isAdrpWord w0 && isAdrpWord (0x90000000#32 ||| rd) && isAddImm64Word w1 &&
               rd == (w1 &&& 0x1f#32) && rd == ((w1 >>> 5) &&& 0x1f#32) && rd != 0x1f#32 then
              some (rd, r1) else none) = some (rd, r1) := by rfl) :
    relaxableAdrpAddAt atom off = some (rd, r1) := by
  simp only [FastElfCore.withNat_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq, fastWord32At_eq] at h
  exact h

private def fastDecodePureRunAux (relocs : List RelocSite) :
    Nat → Nat → List (BitVec 8) → Option (List Instr)
  | _, 0, _ => some []
  | off, k + 1, b0 :: b1 :: b2 :: b3 :: rest =>
    if (relocSiteAt relocs off).isNone then
      FastElfCore.withNat (b3 ++ b2 ++ b1 ++ b0).toNat fun w =>
        match Arm64.decode (BitVec.ofNat 32 w) with
        | some inst =>
          if isCtPureNoEff inst && isZeroMemNoSvc inst && !isMsrDitInstr inst &&
              instrSupportedBy .baseline inst then
            match fastDecodePureRunAux relocs (off + 4) k rest with
            | some tail => some (inst :: tail) | none => none
          else none
        | none => none
    else none
  | _, _ + 1, _ => none

private theorem decodeAtomPureRun_of_fastAux {atom : CodeAtom} :
    ∀ (off n : Nat) (insts : List Instr), off % 4 = 0 → off + 4 * n ≤ atom.bytes.length →
      fastDecodePureRunAux atom.relocs off n (atom.bytes.drop off) = some insts →
      decodeAtomPureRun atom off n = some insts
  | _, 0, _, _, _, h => by simpa only [fastDecodePureRunAux, decodeAtomPureRun] using h
  | off, k + 1, insts, hal, hbnd, h => by
    have hdl : 4 ≤ (atom.bytes.drop off).length := by rw [List.length_drop]; omega
    rcases hd : atom.bytes.drop off with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
    · simp [hd] at hdl
    · simp [hd] at hdl
    · simp [hd] at hdl
    · simp [hd] at hdl
    · rw [hd] at h; unfold fastDecodePureRunAux at h
      simp only [FastElfCore.withNat_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
      have hw : b3 ++ b2 ++ b1 ++ b0 = word32OfBytesLE atom.bytes off := by rw [← word32OfBytesLE_drop0, hd]; rfl
      have hr : rest = atom.bytes.drop (off + 4) := by
        have h4 : (atom.bytes.drop off).drop 4 = atom.bytes.drop (off + 4) := by rw [List.drop_drop]
        rw [hd] at h4; exact h4
      rw [hw, hr] at h; unfold decodeAtomPureRun
      simp only [hal, beq_self_eq_true, show off + 4 ≤ atom.bytes.length by omega, decide_true, Bool.true_and]
      split at h
      · rename_i hrel; simp only [hrel, ↓reduceIte]
        cases hd0 : Arm64.decode (word32OfBytesLE atom.bytes off) with
        | none => rw [hd0] at h; cases h
        | some inst =>
          rw [hd0] at h; dsimp only at h ⊢
          split at h
          · rename_i hf; simp only [hf, ↓reduceIte]
            cases ht : fastDecodePureRunAux atom.relocs (off + 4) k (atom.bytes.drop (off + 4)) with
            | none => rw [ht] at h; cases h
            | some tail =>
              rw [ht] at h; rw [decodeAtomPureRun_of_fastAux (off + 4) k tail (by omega) (by omega) ht]; exact h
          · cases h
      · cases h

private theorem decodeAtomPureRun_of_fast {atom : CodeAtom} {len off n : Nat} {insts : List Instr}
    (hlen : atom.bytes.length = len) (hal : Nat.beq (off % 4) 0 = true := by rfl)
    (hbnd : Nat.ble (off + 4 * n) len = true := by rfl)
    (hfast : FastElfCore.withList (FastElfCore.fastDropBytes off atom.bytes)
        (fastDecodePureRunAux atom.relocs off n) = some insts := by rfl) :
    decodeAtomPureRun atom off n = some insts := by
  rw [FastElfCore.withList_eq, FastElfCore.fastDropBytes_eq_drop] at hfast
  exact decodeAtomPureRun_of_fastAux off n insts (Nat.eq_of_beq_eq_true hal) (hlen ▸ Nat.le_of_ble_eq_true hbnd) hfast

private theorem as_pureSeq {off n : Nat} {insts : List Instr}
    (hal : Nat.beq (off % 4) 0 = true := by rfl) (hbnd : Nat.ble (off + 4 * n) 2360 = true := by rfl)
    (hfast : FastElfCore.withList (FastElfCore.fastDropBytes off alloc_slotAtom.bytes)
        (fastDecodePureRunAux alloc_slotAtom.relocs off n) = some insts := by rfl) :
    decodeAtomPureRun alloc_slotAtom off n = some insts := decodeAtomPureRun_of_fast alloc_slotAtom_len hal hbnd hfast

private theorem mi_pureSeq {off n : Nat} {insts : List Instr}
    (hal : Nat.beq (off % 4) 0 = true := by rfl) (hbnd : Nat.ble (off + 4 * n) 1112 = true := by rfl)
    (hfast : FastElfCore.withList (FastElfCore.fastDropBytes off mallocng_malloc_libc_malloc_implAtom.bytes)
        (fastDecodePureRunAux mallocng_malloc_libc_malloc_implAtom.relocs off n) = some insts := by rfl) :
    decodeAtomPureRun mallocng_malloc_libc_malloc_implAtom off n = some insts :=
  decodeAtomPureRun_of_fast malloc_implAtom_len hal hbnd hfast

private def checkSizeClasses : Nat → List (BitVec 8) → Bool
  | _, [] => true
  | i, b0 :: b1 :: rest =>
    let u := BitVec.ofNat 16 (Pure.sizeClassUnits i)
    Nat.beq b0.toFin.val (u.extractLsb' 0 8).toFin.val &&
    Nat.beq b1.toFin.val (u.extractLsb' 8 8).toFin.val && checkSizeClasses (i + 1) rest
  | _, _ => false

private theorem checkSizeClasses_sound :
    ∀ (k i : Nat) (bs : List (BitVec 8)), checkSizeClasses i bs = true → 2 * k + 2 ≤ bs.length →
      (bs.drop (2 * k)).take 2 = leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits (i + k)))
  | 0, i, b0 :: b1 :: _, hchk, _ => by
    simp only [checkSizeClasses, Bool.and_eq_true, Nat.beq_eq] at hchk
    simp only [Nat.mul_zero, List.drop_zero, List.take_succ_cons, List.take_zero, Nat.add_zero,
      leBytes16, List.cons.injEq, and_true]
    exact ⟨BitVec.eq_of_toFin_eq (Fin.ext hchk.1.1), BitVec.eq_of_toFin_eq (Fin.ext hchk.1.2)⟩
  | k + 1, i, b0 :: b1 :: rest, hchk, hlen => by
    simp only [checkSizeClasses, Bool.and_eq_true] at hchk
    have hih := checkSizeClasses_sound k (i + 1) rest hchk.2 (by simp at hlen; omega)
    rw [show i + 1 + k = i + (k + 1) by omega] at hih
    rw [show (b0 :: b1 :: rest).drop (2 * (k + 1)) = rest.drop (2 * k) by
      rw [show 2 * (k + 1) = (2 * k) + 1 + 1 by omega]; rfl]; exact hih
  | _, _, [], _, hlen | _, _, [_], _, hlen => by simp at hlen

private theorem entails_exists_regs (rb : MachineRegs) {Φ : MachineRegs → Prop} (h : Φ rb) :
    regsOwn rb ⊢ (∃ₛ r, ⌜Φ r⌝ ∗ regsOwn r) :=
  Entails.trans (pure_sepConj_intro_left h Entails.rfl)
    (sepExists_intro (fun r => ⌜Φ r⌝ ∗ regsOwn r) rb)

private theorem cps_unpack_regs_tail {onExit : ProcessOutcome → List Effect → Prop}
    {pc targetPc : BitVec 64} {Φ : MachineRegs → Prop} {A1 A2 Rest Q : SepProp}
    (h : ∀ rb, Φ rb → ReachesEffAt onExit pc (A1 ∗ A2 ∗ regsOwn rb ∗ Rest) targetPc Q) :
    ReachesEffAt onExit pc (A1 ∗ A2 ∗ Rest ∗ (∃ₛ rb, ⌜Φ rb⌝ ∗ regsOwn rb)) targetPc Q := by
  refine ReachesEffAt.conseq (by sep_perm :
      (A1 ∗ A2 ∗ Rest ∗ (∃ₛ rb, ⌜Φ rb⌝ ∗ regsOwn rb)) ⊢
      ((∃ₛ rb, ⌜Φ rb⌝ ∗ regsOwn rb) ∗ (A1 ∗ A2 ∗ Rest))) ?_ Entails.rfl
  rw [sepExists_sepConj_left]
  refine ReachesEffAt.exists_left fun rb => ?_
  refine ReachesEffAt.conseq (by sep_perm :
      ((⌜Φ rb⌝ ∗ regsOwn rb) ∗ (A1 ∗ A2 ∗ Rest)) ⊢
      (⌜Φ rb⌝ ∗ (A1 ∗ A2 ∗ regsOwn rb ∗ Rest))) ?_ Entails.rfl
  exact ReachesEffAt.pure_left (h rb)

private theorem step_atom_read {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx H F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {nextPc ea pcEnd : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {width : Nat} {bs : List (BitVec 8)} {ct0 effs : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by rfl)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some inst := by exact fast_decode)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some (ea, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb bs = some (nextPc, rb'))
    (heff : evalMemReadEff? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some effs)
    (hditCov : isDitCovered inst = true := by decide)
    (hfocus : H ⊢ ptsTo ea dq bs ∗ F)
    (hrepack : (ptsTo ea dq bs ∗ F) ⊢ H)
    (hcont : ReachesEffAt onExit nextPc
      (ctx ∗ allocTrace m (ct0 ++ (.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off) :: effs)) ∗
        regsOwn rb' ∗ H)
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ H) pcEnd (ctx ∗ R) := by
  refine ReachesEffAt.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hfocus))) ?_ Entails.rfl
  refine cps_atom_read hcode hmode hoff_align hoff_bound hnone halign_atom hdec hsp had hlen hfin heff hditCov ?_
  exact ReachesEffAt.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hrepack))) hcont Entails.rfl

private theorem step_atom_write {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx H H' F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {nextPc ea pcEnd : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)} {ct0 effs : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by rfl)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some inst := by exact fast_decode)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
      some (ea, newBs, nextPc, rb'))
    (hlen : oldBs.length = newBs.length)
    (heff : evalMemWriteEff? inst rb = some effs)
    (hfocus : H ⊢ ptsTo ea .full oldBs ∗ F)
    (hrepack : (ptsTo ea .full newBs ∗ F) ⊢ H')
    (hcont : ReachesEffAt onExit nextPc
      (ctx ∗ allocTrace m (ct0 ++ (.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off) :: effs)) ∗
        regsOwn rb' ∗ H')
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ H) pcEnd (ctx ∗ R) := by
  refine ReachesEffAt.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hfocus))) ?_ Entails.rfl
  refine cps_atom_write hcode hmode hoff_align hoff_bound hnone halign_atom hdec hsp heval hlen heff ?_
  exact ReachesEffAt.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hrepack))) hcont Entails.rfl

private theorem step_atom_writeAny {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx H H' F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off n : Nat}
    {nextPc ea pcEnd : BitVec 64} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)} {ct0 effs : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by rfl)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some inst := by exact fast_decode)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
      some (ea, newBs, nextPc, rb'))
    (hlen : n = newBs.length)
    (heff : evalMemWriteEff? inst rb = some effs)
    (hfocus : H ⊢ ptsToAny ea n ∗ F)
    (hrepack : (ptsTo ea .full newBs ∗ F) ⊢ H')
    (hcont : ReachesEffAt onExit nextPc
      (ctx ∗ allocTrace m (ct0 ++ (.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off) :: effs)) ∗
        regsOwn rb' ∗ H')
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ H) pcEnd (ctx ∗ R) := by
  refine ReachesEffAt.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hfocus))) ?_ Entails.rfl
  refine cps_atom_writeAny hcode hmode hoff_align hoff_bound hnone halign_atom hdec hsp heval hlen heff ?_
  exact ReachesEffAt.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hrepack))) hcont Entails.rfl

private theorem bv64_add_off (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem word64OfBytesLE_pair_lo (a b : BitVec 64) :
    Arm64.word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by
  rw [AtomSep.word64OfBytesLE_append_leBytes64_zero]

private theorem word64OfBytesLE_pair_hi (a b : BitVec 64) :
    Arm64.word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by
  rw [AtomSep.word64OfBytesLE_append_leBytes64_eight, decodeMem_u64]

private theorem step_ldp_sp_offset {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx H F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {spVal eaOff v1 v2 pcEnd : BitVec 64} {rt1 rt2 : Reg} {rb : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by rfl)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.ldp .W64 false rt1 rt2 (.Offset .sp eaOff)) := by exact fast_decode)
    (hrb_sp : rb.sp = spVal)
    (hsp_chk : ((spVal &&& 15#64) == 0#64) = true)
    (hfocus : H ⊢ ptsTo (spVal + eaOff) .full (leBytes64 v1 ++ leBytes64 v2) ∗ F)
    (hrepack : (ptsTo (spVal + eaOff) .full (leBytes64 v1 ++ leBytes64 v2) ∗ F) ⊢ H)
    (hcont : ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ allocTrace m (ct0 ++ [.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off),
          .memRead (spVal + eaOff) 8, .memRead (spVal + eaOff + 8#64) 8]) ∗
        regsOwn ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗ H)
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ H) pcEnd (ctx ∗ R) := by
  refine step_atom_read hcode hmode hoff_align hoff_bound hnone halign_atom hdec
    (hsp := by
      dsimp only [checkMemSPAligned, checkAddrSPAlignedPure, AddrMode.baseReg, checkRegSPAlignedPure,
        MachineRegs.spAligned]
      rw [hrb_sp]; exact hsp_chk)
    (ea := spVal + eaOff) (width := 16)
    (had := by
      dsimp only [evalMemReadAddr?, evalAddrModePure, pairMemWidth, MemWidth.bytes,
        MachineRegs.readReg64]
      rw [hrb_sp]; rfl)
    (bs := leBytes64 v1 ++ leBytes64 v2)
    (hlen := by simp [leBytes64])
    (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
    (rb' := (rb.writeReg64 rt1 v1).writeReg64 rt2 v2)
    (hfin := by
      eff_eval_gpr
      simp only [word64OfBytesLE_pair_lo, word64OfBytesLE_pair_hi, bv64_add_off])
    (effs := [.memRead (spVal + eaOff) 8, .memRead (spVal + eaOff + 8#64) 8])
    (heff := by
      dsimp only [evalMemReadEff?, evalAddrModePure, pairMemWidth, MemWidth.bytes,
        MachineRegs.readReg64]
      rw [hrb_sp]; rfl)
    (hditCov := rfl)
    hfocus hrepack hcont

private theorem step_ldp_sp_post {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx H F R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {spVal inc v1 v2 pcEnd : BitVec 64} {rb : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by rfl)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.ldp .W64 false .x29 .x30 (.PostIndex .sp inc)) := by exact fast_decode)
    (hrb_sp : rb.sp = spVal)
    (hsp_chk : ((spVal &&& 15#64) == 0#64) = true)
    (hfocus : H ⊢ ptsTo spVal .full (leBytes64 v1 ++ leBytes64 v2) ∗ F)
    (hrepack : (ptsTo spVal .full (leBytes64 v1 ++ leBytes64 v2) ∗ F) ⊢ H)
    (hcont : ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ allocTrace m (ct0 ++ [.pc (pl.atomAddr atom.id + BitVec.ofNat 64 off),
          .memRead spVal 8, .memRead (spVal + 8#64) 8]) ∗
        regsOwn { rb with x29 := v1, x30 := v2, sp := spVal + inc } ∗ H)
      pcEnd (ctx ∗ R)) :
    ReachesEffAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ H) pcEnd (ctx ∗ R) := by
  refine step_atom_read hcode hmode hoff_align hoff_bound hnone halign_atom hdec
    (hsp := by
      dsimp only [checkMemSPAligned, checkAddrSPAlignedPure, AddrMode.baseReg, checkRegSPAlignedPure,
        MachineRegs.spAligned]
      rw [hrb_sp]; exact hsp_chk)
    (ea := spVal) (width := 16)
    (had := by eff_eval_gpr; rw [hrb_sp])
    (bs := leBytes64 v1 ++ leBytes64 v2)
    (hlen := by simp [leBytes64])
    (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
    (rb' := { rb with x29 := v1, x30 := v2, sp := spVal + inc })
    (hfin := by
      eff_eval_gpr
      simp only [hrb_sp, word64OfBytesLE_pair_lo, word64OfBytesLE_pair_hi, bv64_add_off])
    (effs := [.memRead spVal 8, .memRead (spVal + 8#64) 8])
    (heff := by eff_eval_gpr; rw [hrb_sp])
    (hditCov := rfl)
    hfocus hrepack hcont

private theorem ptsToAny_split_eq (addr : BitVec 64) (m n : Nat) (h64 : m + n ≤ 2 ^ 64) :
    ptsToAny addr (m + n) = (ptsToAny addr m ∗ ptsToAny (addr + BitVec.ofNat 64 m) n) :=
  Entails.antisymm (ptsToAny_split h64) (ptsToAny_join h64)

private theorem stack96_split (sp2 : BitVec 64) :
    ptsToAny sp2 0x60 =
      (ptsToAny sp2 16 ∗ ptsToAny (sp2 + 0x10#64) 16 ∗ ptsToAny (sp2 + 0x20#64) 16 ∗
       ptsToAny (sp2 + 0x30#64) 16 ∗ ptsToAny (sp2 + 0x40#64) 16 ∗ ptsToAny (sp2 + 0x50#64) 16) := by
  have h1 := ptsToAny_split_eq sp2 16 80 (by decide)
  have h2 := ptsToAny_split_eq (sp2 + 0x10#64) 16 64 (by decide)
  have h3 := ptsToAny_split_eq (sp2 + 0x20#64) 16 48 (by decide)
  have h4 := ptsToAny_split_eq (sp2 + 0x30#64) 16 32 (by decide)
  have h5 := ptsToAny_split_eq (sp2 + 0x40#64) 16 16 (by decide)
  have ha2 : (sp2 + 0x10#64) + BitVec.ofNat 64 16 = sp2 + 0x20#64 := by bv_omega
  have ha3 : (sp2 + 0x20#64) + BitVec.ofNat 64 16 = sp2 + 0x30#64 := by bv_omega
  have ha4 : (sp2 + 0x30#64) + BitVec.ofNat 64 16 = sp2 + 0x40#64 := by bv_omega
  have ha5 : (sp2 + 0x40#64) + BitVec.ofNat 64 16 = sp2 + 0x50#64 := by bv_omega
  rw [ha2] at h2; rw [ha3] at h3; rw [ha4] at h4; rw [ha5] at h5
  exact h1.trans (by rw [h2, h3, h4, h5])

private theorem stack80_split (sp1 : BitVec 64) :
    ptsToAny sp1 0x50 =
      (ptsToAny sp1 16 ∗ ptsToAny (sp1 + 0x10#64) 16 ∗ ptsToAny (sp1 + 0x20#64) 16 ∗
       ptsToAny (sp1 + 0x30#64) 16 ∗ ptsToAny (sp1 + 0x40#64) 8 ∗ ptsToAny (sp1 + 0x48#64) 8) := by
  have h1 := ptsToAny_split_eq sp1 16 64 (by decide)
  have h2 := ptsToAny_split_eq (sp1 + 0x10#64) 16 48 (by decide)
  have h3 := ptsToAny_split_eq (sp1 + 0x20#64) 16 32 (by decide)
  have h4 := ptsToAny_split_eq (sp1 + 0x30#64) 16 16 (by decide)
  have h5 := ptsToAny_split_eq (sp1 + 0x40#64) 8 8 (by decide)
  have ha2 : (sp1 + 0x10#64) + BitVec.ofNat 64 16 = sp1 + 0x20#64 := by bv_omega
  have ha3 : (sp1 + 0x20#64) + BitVec.ofNat 64 16 = sp1 + 0x30#64 := by bv_omega
  have ha4 : (sp1 + 0x30#64) + BitVec.ofNat 64 16 = sp1 + 0x40#64 := by bv_omega
  have ha5 : (sp1 + 0x40#64) + BitVec.ofNat 64 8 = sp1 + 0x48#64 := by bv_omega
  rw [ha2] at h2; rw [ha3] at h3; rw [ha4] at h4; rw [ha5] at h5
  exact h1.trans (by rw [h2, h3, h4, h5])

private theorem allocSlot_carve_pre {start : BitVec 64} {stride off' : Nat}
    (hoff : 0 < off') (hle : 16 * off' ≤ stride - 4) (hst : stride ≤ 131056) :
    let rawPtr := start + BitVec.ofNat 64 (16 * off')
    ptsToAny start (stride - 4) =
      (ptsToAny start (16 * off' - 4) ∗
       ptsToAny (rawPtr - 4#64) 1 ∗
       ptsToAny (rawPtr - 3#64) 1 ∗
       ptsToAny (rawPtr - 2#64) 2 ∗
       ptsToAny rawPtr (stride - 4 - 16 * off')) := by
  intro rawPtr
  have h1 := ptsToAny_split_eq start (16 * off' - 4) (stride - 16 * off') (by omega)
  have h2 := ptsToAny_split_eq (rawPtr - 4#64) 1 (stride - 16 * off' - 1) (by omega)
  have h3 := ptsToAny_split_eq (rawPtr - 3#64) 1 (stride - 16 * off' - 2) (by omega)
  have h4 := ptsToAny_split_eq (rawPtr - 2#64) 2 (stride - 4 - 16 * off') (by omega)
  have ha1 : start + BitVec.ofNat 64 (16 * off' - 4) = rawPtr - 4#64 := by
    dsimp only [rawPtr]
    have hs : BitVec.ofNat 64 (16 * off' - 4) + 4#64 = BitVec.ofNat 64 (16 * off') := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [← hs]; bv_omega
  have ha2 : (rawPtr - 4#64) + BitVec.ofNat 64 1 = rawPtr - 3#64 := by bv_omega
  have ha3 : (rawPtr - 3#64) + BitVec.ofNat 64 1 = rawPtr - 2#64 := by bv_omega
  have ha4 : (rawPtr - 2#64) + BitVec.ofNat 64 2 = rawPtr := by bv_omega
  rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3; rw [ha4] at h4
  calc ptsToAny start (stride - 4)
      = ptsToAny start ((16 * off' - 4) + (stride - 16 * off')) := by congr 1; omega
    _ = ptsToAny start (16 * off' - 4) ∗ ptsToAny (rawPtr - 4#64) (stride - 16 * off') := h1
    _ = ptsToAny start (16 * off' - 4) ∗ ptsToAny (rawPtr - 4#64) (1 + (stride - 16 * off' - 1)) := by
          congr 2; omega
    _ = ptsToAny start (16 * off' - 4) ∗ ptsToAny (rawPtr - 4#64) 1 ∗
          ptsToAny (rawPtr - 3#64) (stride - 16 * off' - 1) := by rw [h2]
    _ = ptsToAny start (16 * off' - 4) ∗ ptsToAny (rawPtr - 4#64) 1 ∗
          ptsToAny (rawPtr - 3#64) (1 + (stride - 16 * off' - 2)) := by congr 3; omega
    _ = ptsToAny start (16 * off' - 4) ∗ ptsToAny (rawPtr - 4#64) 1 ∗
          ptsToAny (rawPtr - 3#64) 1 ∗ ptsToAny (rawPtr - 2#64) (stride - 16 * off' - 2) := by rw [h3]
    _ = ptsToAny start (16 * off' - 4) ∗ ptsToAny (rawPtr - 4#64) 1 ∗
          ptsToAny (rawPtr - 3#64) 1 ∗ ptsToAny (rawPtr - 2#64) (2 + (stride - 4 - 16 * off')) := by
          congr 4; omega
    _ = _ := by rw [h4]

private theorem allocSlot_carve_body {rawPtr : BitVec 64} {n rem bodyLen : Nat}
    (hhi : n ≤ 131048) (hrem_pos : 4 ≤ rem)
    (hbody : bodyLen = n + rem) (hrem_hi : rem ≤ 131056) :
    ptsToAny rawPtr bodyLen =
      (ptsToAny rawPtr n ∗
       ptsToAny (rawPtr + BitVec.ofNat 64 n) 1 ∗
       ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 1)) := by
  have h1 := ptsToAny_split_eq rawPtr n rem (by omega)
  have h2 := ptsToAny_split_eq (rawPtr + BitVec.ofNat 64 n) 1 (rem - 1) (by omega)
  have ha2 : (rawPtr + BitVec.ofNat 64 n) + BitVec.ofNat 64 1 =
      rawPtr + BitVec.ofNat 64 (n + 1) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 n + BitVec.ofNat 64 1 = BitVec.ofNat 64 (n + 1) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]]
  rw [ha2] at h2
  calc ptsToAny rawPtr bodyLen
      = ptsToAny rawPtr (n + rem) := by rw [hbody]
    _ = ptsToAny rawPtr n ∗ ptsToAny (rawPtr + BitVec.ofNat 64 n) rem := h1
    _ = ptsToAny rawPtr n ∗ ptsToAny (rawPtr + BitVec.ofNat 64 n) (1 + (rem - 1)) := by
          congr 2; omega
    _ = _ := by rw [h2]

private theorem allocSlot_carve_rem_ge12 {rawPtr slotEnd : BitVec 64} {n rem : Nat}
    (hhi : n ≤ 131048) (hrem12 : 12 ≤ rem) (hrem_hi : rem ≤ 131056)
    (hend : rawPtr + BitVec.ofNat 64 n + BitVec.ofNat 64 rem = slotEnd) :
    ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 1) =
      (ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 6) ∗
       ptsToAny (slotEnd - 5#64) 1 ∗
       ptsToAny (slotEnd - 4#64) 4) := by
  have h1 := ptsToAny_split_eq (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 6) 5 (by omega)
  have h2 := ptsToAny_split_eq (slotEnd - 5#64) 1 4 (by decide)
  have ha1 : (rawPtr + BitVec.ofNat 64 (n + 1)) + BitVec.ofNat 64 (rem - 6) = slotEnd - 5#64 := by
    rw [← hend, BitVec.add_assoc, BitVec.add_assoc]
    have hsum : BitVec.ofNat 64 (n + 1) + BitVec.ofNat 64 (rem - 6) =
        BitVec.ofNat 64 n + BitVec.ofNat 64 rem - 5#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_sub_of_le]
      · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      · rw [BitVec.le_def, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rw [hsum]; bv_omega
  have ha2 : (slotEnd - 5#64) + BitVec.ofNat 64 1 = slotEnd - 4#64 := by bv_omega
  rw [ha1] at h1; rw [ha2] at h2
  calc ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 1)
      = ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) ((rem - 6) + 5) := by congr 1; omega
    _ = ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 6) ∗ ptsToAny (slotEnd - 5#64) 5 := h1
    _ = ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 6) ∗ ptsToAny (slotEnd - 5#64) (1 + 4) := rfl
    _ = _ := by rw [h2]

private theorem leBytes64_split2 (v : BitVec 64) :
    leBytes64 v = leBytes16 (v.truncate 16) ++ (leBytes64 v).drop 2 := by
  simp only [leBytes64, leBytes16, List.drop_succ_cons, List.drop_zero, List.cons_append,
    List.nil_append, List.cons.injEq, and_true]
  constructor <;> bv_solve

private theorem leBytes64_split1 (v : BitVec 64) :
    leBytes64 v = [v.truncate 8] ++ (leBytes64 v).drop 1 := by
  simp only [leBytes64, List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  bv_solve

private theorem ptsToU64_split_u16 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v =
      (ptsTo addr dq (leBytes16 (v.truncate 16)) ∗
        ptsTo (addr + 2#64) dq ((leBytes64 v).drop 2)) := by
  unfold ptsToU64
  rw [leBytes64_split2 v]
  exact ptsTo_append (addr := addr) (dq := dq) (bs1 := leBytes16 (v.truncate 16))
    (bs2 := (leBytes64 v).drop 2) (by simp [leBytes16, leBytes64])

private theorem ptsToU64_split_u8 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v =
      (ptsTo addr dq [v.truncate 8] ∗
        ptsTo (addr + 1#64) dq ((leBytes64 v).drop 1)) := by
  unfold ptsToU64
  rw [leBytes64_split1 v]
  exact ptsTo_append (addr := addr) (dq := dq) (bs1 := [v.truncate 8])
    (bs2 := (leBytes64 v).drop 1) (by simp [leBytes64])

private theorem evalBitfield_ubfx64_6_6 (rd rn : BitVec 64) :
    evalBitfield .W64 .UBFM rd rn 6 11 = (rn >>> 6) &&& 0x3f#64 := by
  unfold evalBitfield; bv_solve

private theorem evalBitfield_lsr64_4 (rd rn : BitVec 64) :
    evalBitfield .W64 .UBFM rd rn 4 63 = rn >>> 4 := by
  unfold evalBitfield; bv_solve

private theorem evalBitfield_lsl32_4 (rd rn : BitVec 32) :
    (evalBitfield .W32 .UBFM (rd.zeroExtend 64) (rn.zeroExtend 64) 28 27).truncate 32 = rn <<< 4 := by
  unfold evalBitfield; bv_solve

private theorem evalBitfield_ubfiz32_5_3 (rd rn : BitVec 32) :
    (evalBitfield .W32 .UBFM (rd.zeroExtend 64) (rn.zeroExtend 64) 27 2).truncate 32 =
      (rn &&& 7#32) <<< 5 := by
  unfold evalBitfield; bv_solve

private theorem evalBitfield_ubfiz64_4_16 (rd rn : BitVec 64) :
    evalBitfield .W64 .UBFM rd rn 60 15 = (rn &&& 0xffff#64) <<< 4 := by
  unfold evalBitfield; bv_solve

private theorem sc_sub7_ls_iff (sc : Fin 48) :
    ConditionHolds .LS (subPState (BitVec.ofNat 32 sc.val - 7#32) 31#32) =
      decide (7 ≤ sc.val ∧ sc.val ≤ 38) := by
  revert sc; decide

private theorem ro_debruijn_1 :
    (debruijn32_4681Atom.bytes.drop 1).take 1 = [1#8] := rfl

private theorem ro_size_classes_u16 (sc : Fin 48) :
    (malloc_size_classesAtom.bytes.drop (2 * sc.val)).take 2 =
      leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc.val)) := by
  simpa only [Nat.zero_add] using checkSizeClasses_sound sc.val 0 malloc_size_classesAtom.bytes
    rfl (by rw [size_classes_len]; have := sc.isLt; omega)

private theorem allocMetaFlags_lo16_word (sc : Fin 48) :
    (Arm64.word16OfBytesLE (leBytes16 ((allocMetaFlags sc).truncate 16)) 0).zeroExtend 64 =
      ((allocMetaFlags sc).truncate 16).zeroExtend 64 := by
  rw [decodeMem_u16]

private theorem allocMetaFlags_lo8_tst (sc : Fin 48) :
    ConditionHolds .NE (logicalPState (((allocMetaFlags sc).truncate 8).zeroExtend 64 &&& 0x1f#64)) =
      true := by
  revert sc; decide

private theorem bv64_add_neg2 (x : BitVec 64) : x + (-2#64) = x - 2#64 :=
  (BitVec.sub_eq_add_neg x 2#64).symm
private theorem bv64_add_neg3 (x : BitVec 64) : x + (-3#64) = x - 3#64 :=
  (BitVec.sub_eq_add_neg x 3#64).symm
private theorem bv64_add_neg4 (x : BitVec 64) : x + (-4#64) = x - 4#64 :=
  (BitVec.sub_eq_add_neg x 4#64).symm
private theorem bv64_add_neg5 (x : BitVec 64) : x + (-5#64) = x - 5#64 :=
  (BitVec.sub_eq_add_neg x 5#64).symm

private theorem bv64_extract32_ofNat {k : Nat} (hk : k < 2 ^ 32) :
    (BitVec.ofNat 64 k).truncate 32 = BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk]

private theorem bv32_zext64_ofNat {k : Nat} (hk : k < 2 ^ 32) :
    (BitVec.ofNat 32 k).zeroExtend 64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]

private theorem bv64_zext32_of_u16 (v : BitVec 16) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (v.zeroExtend 64)) = v.zeroExtend 64 := by
  bv_solve

private theorem bv64_zext32_of_u8 (v : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (v.zeroExtend 64)) = v.zeroExtend 64 := by
  bv_solve

private theorem bv_trunc32_zext64 (x : BitVec 32) :
    (x.zeroExtend 64).truncate 32 = x := by
  bv_solve

private theorem bv32_signExtend_ofNat {k : Nat} (hk : k < 2 ^ 31) :
    (BitVec.ofNat 32 k).signExtend 64 = BitVec.ofNat 64 k := by
  have hlt : k < 2 ^ 32 := by omega
  have hmsb : (BitVec.ofNat 32 k).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact decide_eq_false (by omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  exact bv32_zext64_ofNat hlt

private theorem bv64_zext32_ofNat {k : Nat} (hk : k < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k)) = BitVec.ofNat 64 k := by
  rw [bv64_extract32_ofNat hk, bv32_zext64_ofNat hk]

private theorem bv64_shiftRight_ofNat {k s : Nat} (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 k) >>> s = BitVec.ofNat 64 (k >>> s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self k _) hk

private theorem bv64_or_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.or_lt_two_pow ha hb)]

private theorem bv32_and_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a &&& BitVec.ofNat 32 b = BitVec.ofNat 32 (a &&& b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left ha)]

private theorem bv32_add_not_of_lt {w8 maxOff : Nat} (hmax : maxOff < 256) (hw8 : w8 < 256)
    (hlt : maxOff < w8) :
    BitVec.ofNat 32 w8 + ~~~BitVec.ofNat 32 maxOff = BitVec.ofNat 32 (w8 - maxOff - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w8 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : maxOff < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : w8 - maxOff - 1 < 2 ^ 32)]
  omega

private theorem neg32_signExtend64 {k : Nat} (hk1 : 0 < k) (hk2 : k < 2 ^ 31) :
    (0#32 - BitVec.ofNat 32 k).signExtend 64 = -BitVec.ofNat 64 k := by
  have h1 : 0#32 - BitVec.ofNat 32 k = -BitVec.ofNat 32 k := BitVec.zero_sub _
  rw [h1]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)]
  have h32 : (-BitVec.ofNat 32 k).toNat = 2 ^ 32 - k := by
    rw [BitVec.toNat_neg]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]; omega
  have h64 : (-BitVec.ofNat 64 k).toNat = 2 ^ 64 - k := by
    rw [BitVec.toNat_neg]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, h32, h64]
  have hc1 : ¬(2 * (2 ^ 32 - k) < 2 ^ 32) := by omega
  have hc2 : ¬(2 * (2 ^ 64 - k) < 2 ^ 64) := by omega
  simp only [hc1, hc2, ↓reduceIte]; omega

private theorem bv64_add3_neg_cancel (s a b c : BitVec 64) :
    s + (a + b + c) + -c = s + a + b := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero,
    ← BitVec.add_assoc]

private theorem bv8_add1_mask_eq (off : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (off.zeroExtend 64) + BitVec.truncate 32 (BitVec.zeroExtend 64 1#12)) &&&
      0x000000ff000000ff#64)) = (off + 1#8).zeroExtend 64 := by
  have h1 : (off.zeroExtend 64).truncate 32 = BitVec.ofNat 32 off.toNat := by
    apply BitVec.eq_of_toNat_eq
    have ho := off.isLt
    simp [BitVec.toNat_setWidth]
  rw [h1, show (BitVec.zeroExtend 64 1#12).truncate 32 = 1#32 from rfl]
  have h2 : (BitVec.ofNat 32 off.toNat + 1#32).zeroExtend 64 &&& 0x000000ff000000ff#64 =
      BitVec.ofNat 64 ((off.toNat + 1) % 256) := by
    apply BitVec.eq_of_toNat_eq
    have ho := off.isLt
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
      show (1#32 : BitVec 32).toNat = 1 from rfl,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : off.toNat + 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : off.toNat + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (off.toNat + 1) % 256 < 2 ^ 64)]
    have hlo : (off.toNat + 1) &&& (0x000000ff000000ff % 2 ^ 64) = (off.toNat + 1) % 256 := by
      rw [show (0x000000ff000000ff : Nat) % 2 ^ 64 = 0x000000ff000000ff from rfl]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
      by_cases hi8 : i < 8
      · have hm : (0x000000ff000000ff : Nat).testBit i = true := by
          match i, hi8 with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
        simp [hi8, hm]
      · by_cases hi9 : i = 8
        · subst hi9
          simp [show (0x000000ff000000ff : Nat).testBit 8 = false from rfl]
        · have hx0 : (off.toNat + 1).testBit i = false := by
            apply Nat.testBit_lt_two_pow
            have hpow : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          simp [hi8, hx0]
    exact hlo
  rw [h2, bv64_zext32_ofNat (by omega)]
  apply BitVec.eq_of_toNat_eq
  have ho := off.isLt
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_add,
    show (1#8 : BitVec 8).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega : (off.toNat + 1) % 256 < 2 ^ 64)]

private theorem encodeMem_u16_byte (b : BitVec 8) :
    leBytes16 (BitVec.truncate 16 (b.zeroExtend 64)) = [b, 0#8] := by
  simp only [leBytes16, List.cons.injEq, and_true]
  constructor <;> bv_solve

private theorem word16OfBytesLE_byte0 (b : BitVec 8) :
    (Arm64.word16OfBytesLE [b, 0#8] 0).zeroExtend 64 = b.zeroExtend 64 := by
  have hb := b.isLt
  unfold Arm64.word16OfBytesLE
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]

private theorem condHolds_cs_sub64 (a b : BitVec 64) :
    ConditionHolds .CS (subPState a b) = decide (b.toNat ≤ a.toNat) := by
  simp only [AtomSep.conditionHolds_CS_subPState, BitVec.le_def]

private theorem condHolds_cc_sub64 (a b : BitVec 64) :
    ConditionHolds .CC (subPState a b) = decide (a.toNat < b.toNat) := by
  simp only [AtomSep.conditionHolds_CC_subPState, BitVec.lt_def]

private theorem condHolds_eq_sub32 (a b : BitVec 32) :
    ConditionHolds .EQ (subPState a b) = decide (a = b) := by
  rw [AtomSep.conditionHolds_EQ_subPState]
  by_cases h : a = b <;> simp [h]

private theorem condHolds_le_sub32_pos {rem : Nat} (hrem : 12 ≤ rem) (hhi : rem < 2 ^ 31) :
    ConditionHolds .LE (subPState (BitVec.ofNat 32 rem) 4#32) = false := by
  rw [AtomSep.conditionHolds_LE_subPState, BitVec.sle_eq_decide]
  have hr : (BitVec.ofNat 32 rem).toInt = (rem : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 32)]
    have hc : 2 * rem < 2 ^ 32 := by omega
    simp only [hc, ↓reduceIte]
  rw [hr, show (4#32 : BitVec 32).toInt = 4 from rfl]
  exact decide_eq_false (by omega)

private theorem enframe_mask_lt256 {v : Nat} (hv : v < 256) :
    let m1 := v ||| (v >>> 1)
    let m2 := m1 ||| (m1 >>> 2)
    m2 ||| (m2 >>> 4) < 256 := by
  have hv8 : v < 2 ^ 8 := hv
  have h1 : v ||| (v >>> 1) < 2 ^ 8 :=
    Nat.or_lt_two_pow hv8 (by rw [Nat.shiftRight_eq_div_pow]; omega)
  have h2 : (v ||| (v >>> 1)) ||| ((v ||| (v >>> 1)) >>> 2) < 2 ^ 8 :=
    Nat.or_lt_two_pow h1 (by rw [Nat.shiftRight_eq_div_pow]; omega)
  exact Nat.or_lt_two_pow h2 (by rw [Nat.shiftRight_eq_div_pow]; omega)

private def efMask1 (maxOff slack : Nat) : Nat := maxOff ||| (slack >>> 5)
private def efMask2 (maxOff slack : Nat) : Nat := efMask1 maxOff slack ||| (efMask1 maxOff slack >>> 2)
private def efMask3 (maxOff slack : Nat) : Nat := efMask2 maxOff slack ||| (efMask2 maxOff slack >>> 4)

private theorem efMask_eq_reduce {n : Nat} {off : BitVec 8}
    (hlt : (mallocngStride (mallocngSizeClass n) - 4 - n) / 16 < (off + 1#8).toNat) :
    let slack := mallocngStride (mallocngSizeClass n) - 4 - n
    let maxOff := slack / 16
    let w8 := (off + 1#8).toNat &&& efMask3 maxOff slack
    efMask3 maxOff slack < 256 ∧
    (if maxOff < w8 then w8 - maxOff - 1 else w8) = (nextAllocOff n off).toNat := by
  intro slack maxOff w8
  have hmax_lt : maxOff < 256 := by have := (off + 1#8).isLt; omega
  have hsh : slack >>> 5 = maxOff >>> 1 := by
    simp only [Nat.shiftRight_eq_div_pow, maxOff]; omega
  have hm_eq : efMask3 maxOff slack =
      let m1 := maxOff ||| (maxOff >>> 1)
      let m2 := m1 ||| (m1 >>> 2)
      m2 ||| (m2 >>> 4) := by
    simp only [efMask3, efMask2, efMask1, hsh]
  have hm3_lt : efMask3 maxOff slack < 256 := by rw [hm_eq]; exact enframe_mask_lt256 hmax_lt
  have hm1_lt : maxOff ||| (slack / 32) < 256 := by
    have h1 : slack / 32 = maxOff >>> 1 := by simp only [Nat.shiftRight_eq_div_pow, maxOff]; omega
    rw [h1]
    exact Nat.or_lt_two_pow (by omega : maxOff < 2 ^ 8) (by rw [Nat.shiftRight_eq_div_pow]; omega)
  have hred_eq : Pure.reduceCyclingOff slack (off + 1#8) =
      if maxOff < w8 then w8 - maxOff - 1 else w8 := by
    unfold Pure.reduceCyclingOff
    have hnot : ¬((off + 1#8).toNat ≤ slack / 16) := by omega
    simp only [hnot, ↓reduceIte]
    have hmod : (slack / 16 ||| slack / 32) % 256 = efMask1 maxOff slack := by
      rw [Nat.mod_eq_of_lt hm1_lt]
      simp only [efMask1, maxOff, Nat.shiftRight_eq_div_pow]
    have hdiv2 : efMask1 maxOff slack / 4 = efMask1 maxOff slack >>> 2 := by
      simp [Nat.shiftRight_eq_div_pow]
    have hdiv4 : efMask2 maxOff slack / 16 = efMask2 maxOff slack >>> 4 := by
      simp [Nat.shiftRight_eq_div_pow]
    simp only [hmod, hdiv2]
    change (if maxOff < (off + 1#8).toNat &&& (efMask2 maxOff slack ||| efMask2 maxOff slack / 16) then
      ((off + 1#8).toNat &&& (efMask2 maxOff slack ||| efMask2 maxOff slack / 16)) - (maxOff + 1)
      else (off + 1#8).toNat &&& (efMask2 maxOff slack ||| efMask2 maxOff slack / 16)) = _
    rw [hdiv4]
    change (if maxOff < w8 then w8 - (maxOff + 1) else w8) = _
    split <;> omega
  refine ⟨hm3_lt, ?_⟩
  unfold nextAllocOff
  dsimp only []
  rw [hred_eq, BitVec.toNat_ofNat]
  have hw8_lt : w8 < 256 := Nat.lt_of_le_of_lt Nat.and_le_right hm3_lt
  rw [Nat.mod_eq_of_lt (by split <;> omega)]

/-! ## 3. `alloc_slot` Post-Excl (`+0x1e0` → `ret` at `__libc_malloc_impl + 0x300`) -/

private theorem eval_allocSlot_1f0_1f8 (pc : BitVec 64) (sc : Fin 48) (rb : MachineRegs)
    (hx1 : rb.x1 = ((allocMetaFlags sc).truncate 16).zeroExtend 64) :
    evalPureInstrs pc
      [.bitfield .W64 .UBFM .x1 .x1 6 11,
       .addSubImm .W32 .SUB .x1 .x1 7#12 false,
       .addSubImm .W32 .SUBS .xzr .x1 0x1f#12 false] rb =
    some { rb with
      x1 := (BitVec.ofNat 32 sc.val - 7#32).zeroExtend 64,
      pstate := subPState (BitVec.ofNat 32 sc.val - 7#32) 31#32 } := by
  let rb1 : MachineRegs := { rb with x1 := BitVec.ofNat 64 sc.val }
  let rb2 : MachineRegs := { rb with x1 := (BitVec.ofNat 32 sc.val - 7#32).zeroExtend 64 }
  let rb3 : MachineRegs := { rb with
    x1 := (BitVec.ofNat 32 sc.val - 7#32).zeroExtend 64,
    pstate := subPState (BitVec.ofNat 32 sc.val - 7#32) 31#32 }
  refine evalPureInstrs_cons (rb1 := rb1) (by
    eff_eval_gpr
    have hext := allocMetaFlags_sc_extract sc
    simp only [rb1, hx1, evalBitfield_ubfx64_6_6, hext]) ?_
  refine evalPureInstrs_cons (rb1 := rb2) (by
    eff_eval_gpr
    have htr : (BitVec.ofNat 64 sc.val).truncate 32 = BitVec.ofNat 32 sc.val :=
      bv64_extract32_ofNat (by have := sc.isLt; omega)
    simp only [rb1, rb2, htr, bv_trunc32_zext64,
      show (BitVec.zeroExtend 64 7#12).truncate 32 = 7#32 from rfl]) ?_
  refine evalPureInstrs_cons (rb1 := rb3) (by
    eff_eval_gpr
    simp only [rb2, rb3, bv_trunc32_zext64,
      show (BitVec.zeroExtend 64 0x1f#12).truncate 32 = 31#32 from rfl]) ?_
  exact evalPureInstrs_nil

private theorem eval_allocSlot_208_20c (pc : BitVec 64) (rb : MachineRegs) (hx0 : rb.x0 = 2#64) :
    evalPureInstrs pc
      [.addSubShift .W32 .SUB .x3 .xzr .x0 .LSL 0,
       .logicalShift .W32 .BIC .x1 .x0 .x3 .LSL 0] rb =
    some { rb with x1 := 0#64, x3 := 0xfffffffe#64 } := by
  let rb1 : MachineRegs := { rb with x3 := 0xfffffffe#64 }
  let rb2 : MachineRegs := { rb with x1 := 0#64, x3 := 0xfffffffe#64 }
  refine evalPureInstrs_cons (rb1 := rb1) (by eff_eval_gpr; simp only [rb1, hx0, bv_trunc32_zext64]; rfl) ?_
  refine evalPureInstrs_cons (rb1 := rb2) (by eff_eval_gpr; simp only [rb1, rb2, hx0, bv_trunc32_zext64]; rfl) ?_
  exact evalPureInstrs_nil

private theorem eval_allocSlot_21c_228 (pc : BitVec 64) (rb : MachineRegs) (hx0 : rb.x0 = 2#64) :
    evalPureInstrs pc
      [.addSubShift .W32 .SUB .x3 .xzr .x0 .LSL 0,
       .moveWide .W32 .MOVZ .x2 0xe629#16 0,
       .logicalShift .W32 .AND .x0 .x3 .x0 .LSL 0,
       .moveWide .W32 .MOVK .x2 0x076b#16 16] rb =
    some { rb with x0 := 2#64, x2 := 0x076be629#64, x3 := 0xfffffffe#64 } := by
  let rb1 : MachineRegs := { rb with x3 := 0xfffffffe#64 }
  let rb2 : MachineRegs := { rb with x2 := 0xe629#64, x3 := 0xfffffffe#64 }
  let rb3 : MachineRegs := { rb with x0 := 2#64, x2 := 0xe629#64, x3 := 0xfffffffe#64 }
  let rb4 : MachineRegs := { rb with x0 := 2#64, x2 := 0x076be629#64, x3 := 0xfffffffe#64 }
  refine evalPureInstrs_cons (rb1 := rb1) (by eff_eval_gpr; simp only [rb1, hx0, bv_trunc32_zext64]; rfl) ?_
  refine evalPureInstrs_cons (rb1 := rb2) (by eff_eval_gpr; simp only [rb1, rb2]; rfl) ?_
  refine evalPureInstrs_cons (rb1 := rb3) (by eff_eval_gpr; simp only [rb2, rb3, hx0, bv_trunc32_zext64]; rfl) ?_
  refine evalPureInstrs_cons (rb1 := rb4) (by eff_eval_gpr; simp only [rb3, rb4]; rfl) ?_
  exact evalPureInstrs_nil

private theorem eval_allocSlot_234_238 (pc : BitVec 64) (rb : MachineRegs)
    (hx0 : rb.x0 = 2#64) (hx2 : rb.x2 = 0x076be629#64) :
    evalPureInstrs pc
      [.dataProc3 .W32 .MADD .x0 .x0 .x2 .xzr,
       .bitfield .W32 .UBFM .x0 .x0 27 31] rb =
    some { rb with x0 := 1#64 } := by
  let rb1 : MachineRegs := { rb with x0 := 0x0ed7cc52#64 }
  let rb2 : MachineRegs := { rb with x0 := 1#64 }
  refine evalPureInstrs_cons (rb1 := rb1) (by eff_eval_gpr; simp only [rb1, hx0, hx2]; rfl) ?_
  refine evalPureInstrs_cons (rb1 := rb2) (by eff_eval_gpr; simp only [rb1, rb2]; rfl) ?_
  exact evalPureInstrs_nil

/-- Shared `alloc_slot` post-excl epilogue (`+0x200` → `ret` at `__libc_malloc_impl + 0x300`). -/
private theorem allocSlot_epilogue_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64} {n : Nat}
    {rb0 rbIn : MachineRegs} {ct0 : List Effect}
    (hcode_as : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hro_deb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hin_x0 : rbIn.x0 = 2#64)
    (hin_x2 : rbIn.x2 = metaAddr)
    (hin_sp : rbIn.sp = rb0.sp - 0xb0#64)
    (hin_simd : rbIn.simd = rb0.simd) :
    let a := pl.atomAddr alloc_slotAtom.id
    let roDeb := pl.atomAddr debruijn32_4681Atom.id
    let sc := mallocngSizeClass n
    let sp1 := rb0.sp - 0x50#64
    let sp2 := rb0.sp - 0xb0#64
    let ctxPage := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id)
    let lockPage := Arm64.Obj.pageOf (pl.atomAddr malloc_lockAtom.id)
    let retPc := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x300#64
    let epDelta : List Effect :=
      [.pc (a + 0x200#64), .memRead (sp2 + 0x10#64) 8, .memRead (sp2 + 0x18#64) 8,
       .pc (a + 0x204#64), .memRead (sp2 + 0x50#64) 8, .memRead (sp2 + 0x58#64) 8] ++
      pcRangeEffects a 0x208 2 ++
      [.pc (a + 0x210#64), .memWrite (metaAddr + 0x18#64) 4,
       .pc (a + 0x214#64),
       .pc (a + 0x218#64), .branch false] ++
      pcRangeEffects a 0x21c 8 ++
      [.pc (a + 0x23c#64), .memRead (roDeb + 1#64) 1,
       .pc (a + 0x240#64), .memRead (sp2 + 0x20#64) 8, .memRead (sp2 + 0x28#64) 8,
       .pc (a + 0x244#64), .memRead (sp2 + 0x30#64) 8, .memRead (sp2 + 0x38#64) 8,
       .pc (a + 0x248#64), .memRead (sp2 + 0x40#64) 8, .memRead (sp2 + 0x48#64) 8,
       .pc (a + 0x24c#64), .memRead sp2 8, .memRead (sp2 + 8#64) 8,
       .pc (a + 0x250#64)]
    ReachesEffAt onExit (a + 0x200#64)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗
        (ptsTo sp2 .full (leBytes64 sp1 ++ leBytes64 retPc) ∗
         ptsTo (sp2 + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 sc.val) ++ leBytes64 (BitVec.ofNat 64 n)) ∗
         ptsTo (sp2 + 0x20#64) .full (leBytes64 (BitVec.ofNat 64 sc.val) ++ leBytes64 metaAddr) ∗
         ptsTo (sp2 + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 lockPage) ∗
         ptsTo (sp2 + 0x40#64) .full (leBytes64 ctxPage ++ leBytes64 rb0.x26) ∗
         ptsTo (sp2 + 0x50#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28)) ∗
        allocMetaOwn2 arenaBase metaAddr group sc 2#32 4#32 ∗ F)
      retPc
      (ctx ∗ allocTrace m (ct0 ++ epDelta) ∗
        ptsToAny sp2 0x60 ∗ allocMetaOwn arenaBase metaAddr group sc 4#32 ∗ F ∗
        (∃ₛ rbOut, ⌜AllocPostSlotRegs pl rb0 rbOut metaAddr n⌝ ∗ regsOwn rbOut)) := by
  intro a roDeb sc sp1 sp2 ctxPage lockPage retPc epDelta
  have hsp2_chk : ((sp2 &&& 15#64) == 0#64) = true :=
    checkSP_aligned_sp sp2 (mod16_sub_aligned hsp (by decide))
  have hsp2_add60 : sp2 + 0x60#64 = sp1 := by
    dsimp only [sp1, sp2]; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  let stackSaved : SepProp :=
    ptsTo sp2 .full (leBytes64 sp1 ++ leBytes64 retPc) ∗
    ptsTo (sp2 + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 sc.val) ++ leBytes64 (BitVec.ofNat 64 n)) ∗
    ptsTo (sp2 + 0x20#64) .full (leBytes64 (BitVec.ofNat 64 sc.val) ++ leBytes64 metaAddr) ∗
    ptsTo (sp2 + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 lockPage) ∗
    ptsTo (sp2 + 0x40#64) .full (leBytes64 ctxPage ++ leBytes64 rb0.x26) ∗
    ptsTo (sp2 + 0x50#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28)
  change ReachesEffAt onExit (a + 0x200#64)
    (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗
      (stackSaved ∗ allocMetaOwn2 arenaBase metaAddr group sc 2#32 4#32 ∗ F)) retPc _
  -- +0x200: ldp x19, x20, [sp, #0x10]
  refine step_ldp_sp_offset (atom := alloc_slotAtom) (off := 0x200) (spVal := sp2) (eaOff := 0x10#64)
    (v1 := BitVec.ofNat 64 sc.val) (v2 := BitVec.ofNat 64 n) (rt1 := .x19) (rt2 := .x20) (rb := rbIn)
    hcode_as hmode (hoff_bound := as_bound) (hnone := rfl) (hdec := fast_decode)
    (hrb_sp := hin_sp) (hsp_chk := hsp2_chk)
    (hfocus := by dsimp only [stackSaved]; sep_perm) (hrepack := by dsimp only [stackSaved]; sep_perm)
    (hcont := ?_)
  let rb204 : MachineRegs := { rbIn with x19 := BitVec.ofNat 64 sc.val, x20 := BitVec.ofNat 64 n }
  rw [show (rbIn.writeReg64 .x19 (BitVec.ofNat 64 sc.val)).writeReg64 .x20 (BitVec.ofNat 64 n) = rb204 from rfl]
  -- +0x204: ldp x27, x28, [sp, #0x50]
  refine step_ldp_sp_offset (atom := alloc_slotAtom) (off := 0x204) (spVal := sp2) (eaOff := 0x50#64)
    (v1 := rb0.x27) (v2 := rb0.x28) (rt1 := .x27) (rt2 := .x28) (rb := rb204)
    hcode_as hmode (hoff_bound := as_bound) (hnone := rfl) (hdec := fast_decode)
    (hrb_sp := hin_sp) (hsp_chk := hsp2_chk)
    (hfocus := by dsimp only [stackSaved]; sep_perm) (hrepack := by dsimp only [stackSaved]; sep_perm)
    (hcont := ?_)
  let rb208 : MachineRegs := { rb204 with x27 := rb0.x27, x28 := rb0.x28 }
  rw [show (rb204.writeReg64 .x27 rb0.x27).writeReg64 .x28 rb0.x28 = rb208 from rfl]
  -- +0x208..+0x20c: neg w3, w0; bic w1, w0, w3
  let rb210 : MachineRegs := { rb208 with x1 := 0#64, x3 := 0xfffffffe#64 }
  refine cps_atom_pureSeq (atom := alloc_slotAtom) (off := 0x208) (n := 2)
    (insts := [.addSubShift .W32 .SUB .x3 .xzr .x0 .LSL 0,
               .logicalShift .W32 .BIC .x1 .x0 .x3 .LSL 0])
    (rb := rb208) hcode_as hmode (hdec := as_pureSeq)
    (rb' := rb210) (heval := eval_allocSlot_208_20c _ rb208 hin_x0) (hcont := ?_)
  -- +0x210: str w1, [x2, #0x18] (avail_mask := 0)
  refine step_atom_write (atom := alloc_slotAtom) (off := 0x210)
    (inst := .str .W32 .x1 (.Offset .x2 0x18#64)) (rb := rb210) hcode_as hmode
    (hoff_bound := as_bound) (hnone := rfl) (hdec := fast_decode) (hsp := rfl)
    (ea := metaAddr + 0x18#64) (oldBs := leBytes32 2#32) (newBs := leBytes32 0#32)
    (nextPc := a + 0x214#64) (rb' := rb210)
    (heval := by
      eff_eval_gpr
      simp only [show rb210.x1 = 0#64 from rfl, show rb210.x2 = metaAddr from hin_x2,
        show BitVec.truncate 32 0#64 = 0#32 from rfl, a, bv64_add_off])
    (hlen := by simp [leBytes32])
    (effs := [.memWrite (metaAddr + 0x18#64) 4])
    (heff := by eff_eval_gpr; rw [show rb210.x2 = metaAddr from hin_x2])
    (F := stackSaved ∗
      ptsToU64 arenaBase .full 0#64 ∗ ptsToU64 metaAddr .full metaAddr ∗
      ptsToU64 (metaAddr + 8#64) .full metaAddr ∗ ptsToU64 (metaAddr + 0x10#64) .full group ∗
      ptsToU32 (metaAddr + 0x1c#64) .full 4#32 ∗ ptsToU64 (metaAddr + 0x20#64) .full (allocMetaFlags sc) ∗
      ptsToU64 group .full metaAddr ∗ ptsToU8 (group + 8#64) .full 1#8 ∗ F)
    (H' := stackSaved ∗ allocMetaOwn arenaBase metaAddr group sc 4#32 ∗ F)
    (hfocus := by unfold allocMetaOwn2 ptsToU32; sep_perm)
    (hrepack := by unfold allocMetaOwn allocMetaOwn2 ptsToU32; sep_perm)
    (hcont := ?_)
  -- +0x214: ands w0, w3, w0
  let rb218 : MachineRegs := { rb210 with x0 := 2#64, pstate := logicalPState 2#32 }
  refine cps_atom_pure (atom := alloc_slotAtom) (off := 0x214)
    (inst := .logicalShift .W32 .ANDS .x0 .x3 .x0 .LSL 0) (rb := rb210) hcode_as hmode
    (hoff_bound := as_bound) (hnone := rfl) (hdec := fast_decode)
    (nextPc := a + 0x218#64) (rb' := rb218)
    (heval := by
      eff_eval_gpr
      simp only [rb218, show rb210.x0 = 2#64 from hin_x0, show rb210.x3 = 0xfffffffe#64 from rfl,
        bv_trunc32_zext64, a, bv64_add_off]; rfl)
    (hcont := ?_)
  -- +0x218: b.eq +0x278 (not taken)
  refine cps_atom_condBr (atom := alloc_slotAtom) (off := 0x218)
    (inst := .bCond .EQ 0x60#64) (rb := rb218) hcode_as hmode
    (hoff_bound := as_bound) (hnone := rfl) (hdec := fast_decode)
    (nextPc := a + 0x21c#64) (rb' := rb218) (taken := false)
    (heval := by
      eff_eval_gpr
      simp only [rb218, show ConditionHolds .EQ (logicalPState 2#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte, a, bv64_add_off])
    (htaken := by simp [condBrTaken?, rb218, logicalPState, ConditionHolds])
    (hcont := ?_)
  -- +0x21c..+0x228: neg, mov, and, movk
  let rb22c : MachineRegs := { rb218 with x0 := 2#64, x2 := 0x076be629#64, x3 := 0xfffffffe#64 }
  refine cps_atom_pureSeq (atom := alloc_slotAtom) (off := 0x21c) (n := 4)
    (insts := [.addSubShift .W32 .SUB .x3 .xzr .x0 .LSL 0,
               .moveWide .W32 .MOVZ .x2 0xe629#16 0,
               .logicalShift .W32 .AND .x0 .x3 .x0 .LSL 0,
               .moveWide .W32 .MOVK .x2 0x076b#16 16])
    (rb := rb218) hcode_as hmode (hdec := as_pureSeq)
    (rb' := rb22c) (heval := eval_allocSlot_21c_228 _ rb218 rfl) (hcont := ?_)
  -- +0x22c..+0x230: adrp x1, debruijn32_4681Atom; add x1, x1, :lo12:debruijn32_4681Atom
  refine cps_atom_adrpAdd (atom := alloc_slotAtom) (off := 0x22c)
    (rdBits := 1#32)
    (r1 := { offset := 0x22c, kind := .adrpHi21, target := .atom debruijn32_4681Atom.id 0, addend := 0 })
    (rb := rb22c) hcode_as hmode (hpair := fast_relaxableAdrpAddAt) (hcont := ?_)
  -- +0x234..+0x238: mul w0, w0, w2; lsr w0, w0, #27
  let rb234 : MachineRegs := { rb22c with x1 := roDeb }
  let rb23c : MachineRegs := { rb234 with x0 := 1#64 }
  have h234_reg :
      rb22c.writeReg64 (Reg.fromZRBits ((1#32 : BitVec 32).setWidth 5))
        (pl.resolveTarget (.atom debruijn32_4681Atom.id 0) 0) = rb234 := by
    simp only [rb234, roDeb, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
      show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero, show Reg.fromZRBits ((1#32 : BitVec 32).setWidth 5) = .x1 by decide,
      MachineRegs.writeReg64, eff_writeGpr_1]
  rw [h234_reg]
  refine cps_atom_pureSeq (atom := alloc_slotAtom) (off := 0x234) (n := 2)
    (insts := [.dataProc3 .W32 .MADD .x0 .x0 .x2 .xzr,
               .bitfield .W32 .UBFM .x0 .x0 27 31])
    (rb := rb234) hcode_as hmode (hdec := as_pureSeq)
    (rb' := rb23c) (heval := eval_allocSlot_234_238 _ rb234 rfl rfl) (hcont := ?_)
  -- +0x23c: ldrb w0, [x1, w0, uxtw] (debruijn32_4681[1] = 1#8)
  let rb240 : MachineRegs := { rb23c with x0 := 1#64 }
  refine cps_atom_roRead (atom := alloc_slotAtom) (roAtom := debruijn32_4681Atom)
    (off := 0x23c) (roOff := 1)
    (inst := .ldr .W32 .B8 false .x0 (.RegOffset .x1 .x0 .UXTW 0)) (rb := rb23c)
    hcode_as hro_deb hmode
    (hroBound := debruijn_len ▸ Nat.le_of_ble_eq_true rfl) (hea := rfl) (subBs := [1#8]) (hsub := ro_debruijn_1)
    (hoff_bound := as_bound) (hnone := rfl) (hdec := fast_decode) (hsp := rfl)
    (ea := roDeb + 1#64) (width := 1)
    (had := by
      eff_eval_gpr
      simp only [rb23c, rb234, roDeb, show extendVal .W64 1#64 .UXTW 0 = 1#64 by decide])
    (nextPc := a + 0x240#64) (rb' := rb240)
    (hfin := by
      eff_eval_gpr
      simp only [rb240, a, bv64_add_off]; rfl)
    (effs := [.memRead (roDeb + 1#64) 1])
    (heff := by
      eff_eval_gpr
      simp only [rb23c, rb234, roDeb, show extendVal .W64 1#64 .UXTW 0 = 1#64 by decide])
    (hcont := ?_)
  -- +0x240: ldp x21, x22, [sp, #0x20]
  refine step_ldp_sp_offset (atom := alloc_slotAtom) (off := 0x240) (spVal := sp2) (eaOff := 0x20#64)
    (v1 := BitVec.ofNat 64 sc.val) (v2 := metaAddr) (rt1 := .x21) (rt2 := .x22) (rb := rb240)
    hcode_as hmode (hoff_bound := as_bound) (hnone := rfl) (hdec := fast_decode)
    (hrb_sp := hin_sp) (hsp_chk := hsp2_chk)
    (hfocus := by dsimp only [stackSaved]; sep_perm) (hrepack := by dsimp only [stackSaved]; sep_perm)
    (hcont := ?_)
  let rb244 : MachineRegs := { rb240 with x21 := BitVec.ofNat 64 sc.val, x22 := metaAddr }
  rw [show (rb240.writeReg64 .x21 (BitVec.ofNat 64 sc.val)).writeReg64 .x22 metaAddr = rb244 from rfl]
  -- +0x244: ldp x23, x24, [sp, #0x30]
  refine step_ldp_sp_offset (atom := alloc_slotAtom) (off := 0x244) (spVal := sp2) (eaOff := 0x30#64)
    (v1 := rb0.x23) (v2 := lockPage) (rt1 := .x23) (rt2 := .x24) (rb := rb244)
    hcode_as hmode (hoff_bound := as_bound) (hnone := rfl) (hdec := fast_decode)
    (hrb_sp := hin_sp) (hsp_chk := hsp2_chk)
    (hfocus := by dsimp only [stackSaved]; sep_perm) (hrepack := by dsimp only [stackSaved]; sep_perm)
    (hcont := ?_)
  let rb248 : MachineRegs := { rb244 with x23 := rb0.x23, x24 := lockPage }
  rw [show (rb244.writeReg64 .x23 rb0.x23).writeReg64 .x24 lockPage = rb248 from rfl]
  -- +0x248: ldp x25, x26, [sp, #0x40]
  refine step_ldp_sp_offset (atom := alloc_slotAtom) (off := 0x248) (spVal := sp2) (eaOff := 0x40#64)
    (v1 := ctxPage) (v2 := rb0.x26) (rt1 := .x25) (rt2 := .x26) (rb := rb248)
    hcode_as hmode (hoff_bound := as_bound) (hnone := rfl) (hdec := fast_decode)
    (hrb_sp := hin_sp) (hsp_chk := hsp2_chk)
    (hfocus := by dsimp only [stackSaved]; sep_perm) (hrepack := by dsimp only [stackSaved]; sep_perm)
    (hcont := ?_)
  let rb24c : MachineRegs := { rb248 with x25 := ctxPage, x26 := rb0.x26 }
  rw [show (rb248.writeReg64 .x25 ctxPage).writeReg64 .x26 rb0.x26 = rb24c from rfl]
  -- +0x24c: ldp x29, x30, [sp], #0x60
  refine step_ldp_sp_post (atom := alloc_slotAtom) (off := 0x24c) (spVal := sp2) (inc := 0x60#64)
    (v1 := sp1) (v2 := retPc) (rb := rb24c)
    hcode_as hmode (hoff_bound := as_bound) (hnone := rfl) (hdec := fast_decode)
    (hrb_sp := hin_sp) (hsp_chk := hsp2_chk)
    (hfocus := by dsimp only [stackSaved]; sep_perm) (hrepack := by dsimp only [stackSaved]; sep_perm)
    (hcont := ?_)
  rw [hsp2_add60]
  let rb250 : MachineRegs := { rb24c with x29 := sp1, x30 := retPc, sp := sp1 }
  -- +0x250: ret
  refine cps_atom_ret (atom := alloc_slotAtom) (off := 0x250) (rb := rb250) hcode_as hmode
    (hoff_bound := as_bound) (hnone := rfl) (hdec := fast_decode) (hcont := ?_)
  change ReachesEffAt onExit retPc _ _ _
  refine cps_finish_trace (ct2 := ct0 ++ epDelta)
    (by
      dsimp only [epDelta, pcRangeEffects]
      simp only [List.append_assoc, List.cons_append, List.nil_append, a, roDeb, BitVec.add_assoc]; rfl) ?_
  have hst96 : stackSaved ⊢ ptsToAny sp2 0x60 := by
    dsimp only [stackSaved]; rw [stack96_split sp2]
    exact sepConj_mono (ptsTo_to_ptsToAny_len _ _ 16 (by simp [leBytes64]))
      (sepConj_mono (ptsTo_to_ptsToAny_len _ _ 16 (by simp [leBytes64]))
        (sepConj_mono (ptsTo_to_ptsToAny_len _ _ 16 (by simp [leBytes64]))
          (sepConj_mono (ptsTo_to_ptsToAny_len _ _ 16 (by simp [leBytes64]))
            (sepConj_mono (ptsTo_to_ptsToAny_len _ _ 16 (by simp [leBytes64]))
              (ptsTo_to_ptsToAny_len _ _ 16 (by simp [leBytes64]))))))
  have hrbOut : AllocPostSlotRegs pl rb0 rb250 metaAddr n :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hin_simd⟩
  refine Entails.trans (by sep_perm :
      (ctx ∗ allocTrace m (ct0 ++ epDelta) ∗ regsOwn rb250 ∗
        stackSaved ∗ allocMetaOwn arenaBase metaAddr group sc 4#32 ∗ F) ⊢
      (ctx ∗ allocTrace m (ct0 ++ epDelta) ∗
        stackSaved ∗ allocMetaOwn arenaBase metaAddr group sc 4#32 ∗ F ∗ regsOwn rb250)) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono hst96 (sepConj_mono_right _ (sepConj_mono_right _
      (entails_exists_regs rb250 hrbOut)))))

/-- Mode-polymorphic post-excl proof for `alloc_slot` (`+0x1e0` → `ret` at `__libc_malloc_impl + 0x300`),
    covering both `7 ≤ sc.val ≤ 38` (`ctx.bounces[sc - 7] = 0`) and outside. -/
public theorem allocSlot_postExcl_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {n : Nat} {off : BitVec 8} {dq : Dfrac}
    {rb0 rbPost : MachineRegs} {ct0 : List Effect}
    (hcode_as : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hro_deb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hregs : AllocMallocExclRegs pl rb0 rbPost metaAddr) :
    let sc := mallocngSizeClass n
    let sp2 := rb0.sp - 0xb0#64
    let retPc := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x300#64
    ReachesEffAt onExit (pl.atomAddr alloc_slotAtom.id + 0x1e0#64)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbPost ∗
        allocEnvWithoutFreedMask pl arenaBase metaAddr group sc off dq ∗
        ptsToU32 (metaAddr + 0x1c#64) .full 4#32 ∗
        AllocMallocExclStack pl rb0.sp rb0 metaAddr n ∗ F)
      retPc
      (ctx ∗ allocTrace m (ct0 ++ allocSlotPostExclCtDelta pl metaAddr sc sp2) ∗
        allocEnvExclMid pl arenaBase metaAddr group sc off dq ∗
        ptsToAny sp2 0x60 ∗ allocImplSavedStack rb0.sp rb0 ∗ F ∗
        (∃ₛ rbOut, ⌜AllocPostSlotRegs pl rb0 rbOut metaAddr n⌝ ∗ regsOwn rbOut)) := by
  intro sc sp2 retPc
  let a := pl.atomAddr alloc_slotAtom.id
  let ctxAddr := pl.atomAddr malloc_contextAtom.id
  rcases hregs with ⟨hx0, hx1, hx2, _, _, hx22, hsp_rb, hsimd⟩
  -- +0x1e0: and w0, w0, w1 (3 &&& 6 = 2)
  let rb1e4 : MachineRegs := { rbPost with x0 := 2#64 }
  refine cps_atom_pure (atom := alloc_slotAtom) (off := 0x1e0)
    (inst := .logicalShift .W32 .AND .x0 .x0 .x1 .LSL 0) (rb := rbPost) hcode_as hmode
    (hoff_bound := as_bound) (hnone := rfl) (hdec := fast_decode)
    (nextPc := a + 0x1e4#64) (rb' := rb1e4)
    (heval := by
      eff_eval_gpr
      simp only [rb1e4, hx0, hx1, bv_trunc32_zext64, a, bv64_add_off]; rfl)
    (hcont := ?_)
  -- +0x1e4: str w0, [x2, #0x18] (avail_mask := 2)
  let envTail : SepProp :=
    ⌜AllocArenaValid arenaBase metaAddr group sc⌝ ∗
    allocGlobalsOwn pl metaAddr sc dq ∗
    ptsToU8 (allocSlotStart group sc - 4#64) .full 0#8 ∗
    (∃ₛ tag : BitVec 8, ⌜tag ≠ 0#8⌝ ∗ ptsToU8 (allocSlotStart group sc - 3#64) .full tag) ∗
    ptsTo (allocSlotStart group sc - 2#64) .full [off, 0#8] ∗
    ptsToAny (allocSlotStart group sc) (mallocngStride sc - 4) ∗
    ptsToU8 (allocSlotEnd group sc) .full 0#8 ∗
    AllocMallocExclStack pl rb0.sp rb0 metaAddr n ∗ F
  refine step_atom_write (atom := alloc_slotAtom) (off := 0x1e4)
    (inst := .str .W32 .x0 (.Offset .x2 0x18#64)) (rb := rb1e4) hcode_as hmode
    (hoff_bound := as_bound) (hnone := rfl) (hdec := fast_decode) (hsp := rfl)
    (ea := metaAddr + 0x18#64) (oldBs := leBytes32 0#32) (newBs := leBytes32 2#32)
    (nextPc := a + 0x1e8#64) (rb' := rb1e4)
    (heval := by
      eff_eval_gpr
      simp only [rb1e4, hx2, show BitVec.truncate 32 2#64 = 2#32 from rfl, a, bv64_add_off])
    (hlen := by simp [leBytes32])
    (effs := [.memWrite (metaAddr + 0x18#64) 4])
    (heff := by eff_eval_gpr; rw [show rb1e4.x2 = metaAddr from hx2])
    (F := ptsToU64 arenaBase .full 0#64 ∗ ptsToU64 metaAddr .full metaAddr ∗
      ptsToU64 (metaAddr + 8#64) .full metaAddr ∗ ptsToU64 (metaAddr + 0x10#64) .full group ∗
      ptsToU32 (metaAddr + 0x1c#64) .full 4#32 ∗ ptsToU64 (metaAddr + 0x20#64) .full (allocMetaFlags sc) ∗
      ptsToU64 group .full metaAddr ∗ ptsToU8 (group + 8#64) .full 1#8 ∗ envTail)
    (H' := allocMetaOwn2 arenaBase metaAddr group sc 2#32 4#32 ∗ envTail)
    (hfocus := by unfold allocEnvWithoutFreedMask ptsToU32; dsimp only [envTail]; sep_perm)
    (hrepack := by unfold allocMetaOwn2 ptsToU32; sep_perm)
    (hcont := ?_)
  -- +0x1e8: cbz w0, +0x528 (not taken since w0 = 2)
  refine cps_atom_condBr (atom := alloc_slotAtom) (off := 0x1e8)
    (inst := .cbz .W32 false .x0 0x340#64) (rb := rb1e4) hcode_as hmode
    (hoff_bound := as_bound) (hnone := rfl) (hdec := fast_decode)
    (nextPc := a + 0x1ec#64) (rb' := rb1e4) (taken := false)
    (heval := by
      eff_eval_gpr
      simp only [rb1e4,
        show ((BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)) == 0#64) = false by decide,
        Bool.false_eq_true, ↓reduceIte, a, bv64_add_off])
    (htaken := by simp [condBrTaken?, rb1e4, MachineRegs.readReg, MachineRegs.readReg32,
      MachineRegs.readReg64, eff_readGpr_0])
    (hcont := ?_)
  -- +0x1ec: ldrh w1, [x2, #0x20]
  let rb1f0 : MachineRegs := { rb1e4 with x1 := ((allocMetaFlags sc).truncate 16).zeroExtend 64 }
  refine step_atom_read (atom := alloc_slotAtom) (off := 0x1ec)
    (inst := .ldr .W32 .H16 false .x1 (.Offset .x2 0x20#64)) (rb := rb1e4) (dq := .full) hcode_as hmode
    (hoff_bound := as_bound) (hnone := rfl) (hdec := fast_decode) (hsp := rfl)
    (ea := metaAddr + 0x20#64) (width := 2)
    (had := by eff_eval_gpr; rw [show rb1e4.x2 = metaAddr from hx2])
    (bs := leBytes16 ((allocMetaFlags sc).truncate 16))
    (hlen := by simp [leBytes16])
    (nextPc := a + 0x1f0#64) (rb' := rb1f0)
    (hfin := by
      eff_eval_gpr
      simp only [rb1f0, allocMetaFlags_lo16_word, bv64_zext32_of_u16, a, bv64_add_off])
    (effs := [.memRead (metaAddr + 0x20#64) 2])
    (heff := by eff_eval_gpr; rw [show rb1e4.x2 = metaAddr from hx2])
    (F := ptsTo (metaAddr + 0x20#64 + 2#64) .full ((leBytes64 (allocMetaFlags sc)).drop 2) ∗
      ptsToU64 arenaBase .full 0#64 ∗ ptsToU64 metaAddr .full metaAddr ∗
      ptsToU64 (metaAddr + 8#64) .full metaAddr ∗ ptsToU64 (metaAddr + 0x10#64) .full group ∗
      ptsToU32 (metaAddr + 0x18#64) .full 2#32 ∗ ptsToU32 (metaAddr + 0x1c#64) .full 4#32 ∗
      ptsToU64 group .full metaAddr ∗ ptsToU8 (group + 8#64) .full 1#8 ∗ envTail)
    (hfocus := by
      unfold allocMetaOwn2
      rw [ptsToU64_split_u16 (metaAddr + 0x20#64) .full (allocMetaFlags sc)]
      sep_perm)
    (hrepack := by
      unfold allocMetaOwn2
      rw [ptsToU64_split_u16 (metaAddr + 0x20#64) .full (allocMetaFlags sc)]
      sep_perm)
    (hcont := ?_)
  -- +0x1f0..+0x1f8: ubfx x1, x1, #6, #6; sub w1, w1, #7; cmp w1, #0x1f
  let ps1fc := subPState (BitVec.ofNat 32 sc.val - 7#32) 31#32
  let rb1fc : MachineRegs := { rb1f0 with
    x1 := (BitVec.ofNat 32 sc.val - 7#32).zeroExtend 64, pstate := ps1fc }
  refine cps_atom_pureSeq (atom := alloc_slotAtom) (off := 0x1f0) (n := 3)
    (insts := [.bitfield .W64 .UBFM .x1 .x1 6 11,
               .addSubImm .W32 .SUB .x1 .x1 7#12 false,
               .addSubImm .W32 .SUBS .xzr .x1 0x1f#12 false])
    (rb := rb1f0) hcode_as hmode (hdec := as_pureSeq)
    (rb' := rb1fc) (heval := eval_allocSlot_1f0_1f8 _ sc rb1f0 rfl) (hcont := ?_)
  -- Branch on `7 ≤ sc.val ∧ sc.val ≤ 38`
  by_cases hsc_mid : 7 ≤ sc.val ∧ sc.val ≤ 38
  · have hls : ConditionHolds .LS ps1fc = true := by
      dsimp only [ps1fc]; rw [sc_sub7_ls_iff]; exact decide_eq_true hsc_mid
    -- +0x1fc: b.ls +0x254 (taken)
    refine cps_atom_condBr (atom := alloc_slotAtom) (off := 0x1fc)
      (inst := .bCond .LS 0x58#64) (rb := rb1fc) hcode_as hmode
      (hoff_bound := as_bound) (hnone := rfl) (hdec := fast_decode)
      (nextPc := a + 0x254#64) (rb' := rb1fc) (taken := true)
      (heval := by
        eff_eval_gpr
        simp only [rb1fc, hls, ↓reduceIte, a, bv64_add_off])
      (htaken := by simp only [condBrTaken?, rb1fc, hls])
      (hcont := ?_)
    -- +0x254: add x3, x22, :lo12:malloc_contextAtom
    refine cps_atom_single_addLo12 (atom := alloc_slotAtom) (off := 0x254)
      (r := { offset := 0x254, kind := .addLo12, target := .atom malloc_contextAtom.id 0, addend := 0 })
      (rb := rb1fc) hcode_as hmode (hrel := rfl) (hnot_pair := rfl)
      (hw0 := fast_word32_mask) (hcont := ?_)
    let rb258 : MachineRegs := { rb1fc with x3 := ctxAddr }
    have h258_reg :
        rb1fc.writeReg64
          (Reg.fromSPBits ((word32OfBytesLE alloc_slotAtom.bytes 0x254).extractLsb' 0 5))
          (rb1fc.readReg64 (Reg.fromSPBits ((word32OfBytesLE alloc_slotAtom.bytes 0x254).extractLsb' 5 5)) +
            Arm64.Obj.lo12Of (pl.resolveTarget (.atom malloc_contextAtom.id 0) 0)) = rb258 := by
      have hw : word32OfBytesLE alloc_slotAtom.bytes 0x254 = 0x910002c3#32 := fast_word32
      rw [hw]
      simp only [rb258, ctxAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero,
        show Reg.fromSPBits ((0x910002c3#32 : BitVec 32).extractLsb' 0 5) = .x3 by decide,
        show Reg.fromSPBits ((0x910002c3#32 : BitVec 32).extractLsb' 5 5) = .x22 by decide,
        MachineRegs.readReg64, MachineRegs.writeReg64, eff_readGpr_22, eff_writeGpr_3,
        show rb1fc.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) from hx22,
        AtomSep.Pure.pageOf_add_lo12Of]
    rw [h258_reg]
    -- +0x258: add x1, x3, w1, sxtw
    let rb25c : MachineRegs := { rb258 with x1 := ctxAddr + BitVec.ofNat 64 (sc.val - 7) }
    have h258_ext :
        extendVal .W64 ((BitVec.ofNat 32 sc.val - 7#32).zeroExtend 64) .SXTW 0 =
          BitVec.ofNat 64 (sc.val - 7) := by
      change (((BitVec.ofNat 32 sc.val - 7#32).zeroExtend 64).truncate 32).signExtend 64 <<< 0 = _
      have htz : ((BitVec.ofNat 32 sc.val - 7#32).zeroExtend 64).truncate 32 =
          BitVec.ofNat 32 (sc.val - 7) := by
        rw [bv_trunc32_zext64]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
        simp [BitVec.toNat_ofNat]; omega
      rw [htz, BitVec.shiftLeft_zero]
      exact bv32_signExtend_ofNat (by omega)
    refine cps_atom_pure (atom := alloc_slotAtom) (off := 0x258)
      (inst := .addSubExt .W64 .ADD .x1 .x3 .x1 .SXTW 0) (rb := rb258) hcode_as hmode
      (hoff_bound := as_bound) (hnone := rfl) (hdec := fast_decode)
      (nextPc := a + 0x25c#64) (rb' := rb25c)
      (heval := by
        eff_eval_gpr
        simp only [rb25c, rb258, show rb1fc.x1 = (BitVec.ofNat 32 sc.val - 7#32).zeroExtend 64 from rfl,
          h258_ext, a, bv64_add_off])
      (hcont := ?_)
    -- +0x25c: ldrb w3, [x1, #0x370] (ctx.bounces[sc - 7] = 0#8)
    let rb260 : MachineRegs := { rb25c with x3 := 0#64 }
    have hea25c : (ctxAddr + BitVec.ofNat 64 (sc.val - 7)) + 0x370#64 =
        ctxAddr + BitVec.ofNat 64 (0x370 + (sc.val - 7)) := by
      rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (sc.val - 7)) 0x370#64,
        ← BitVec.ofNat_add]
    refine step_atom_read (atom := alloc_slotAtom) (off := 0x25c)
      (inst := .ldr .W32 .B8 false .x3 (.Offset .x1 0x370#64)) (rb := rb25c) (dq := dq) hcode_as hmode
      (hoff_bound := as_bound) (hnone := rfl) (hdec := fast_decode) (hsp := rfl)
      (ea := ctxAddr + BitVec.ofNat 64 (0x370 + (sc.val - 7))) (width := 1)
      (had := by eff_eval_gpr; simp only [rb25c, hea25c])
      (bs := [0#8]) (hlen := rfl)
      (nextPc := a + 0x260#64) (rb' := rb260)
      (hfin := by
        eff_eval_gpr
        simp only [rb260, a, bv64_add_off]; rfl)
      (effs := [.memRead (ctxAddr + BitVec.ofNat 64 (0x370 + (sc.val - 7))) 1])
      (heff := by eff_eval_gpr; simp only [rb25c, hea25c])
      (F := allocMetaOwn2 arenaBase metaAddr group sc 2#32 4#32 ∗
        ⌜AllocArenaValid arenaBase metaAddr group sc⌝ ∗
        ptsToU64 ctxAddr dq 0#64 ∗ ptsToU32 (ctxAddr + 0xc#64) dq 0#32 ∗
        ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc.val)) .full metaAddr ∗
        ptsToU8 (pl.symAddr "__libc" + 3#64) dq 0#8 ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) dq 0#32 ∗
        ptsToU8 (allocSlotStart group sc - 4#64) .full 0#8 ∗
        (∃ₛ tag : BitVec 8, ⌜tag ≠ 0#8⌝ ∗ ptsToU8 (allocSlotStart group sc - 3#64) .full tag) ∗
        ptsTo (allocSlotStart group sc - 2#64) .full [off, 0#8] ∗
        ptsToAny (allocSlotStart group sc) (mallocngStride sc - 4) ∗
        ptsToU8 (allocSlotEnd group sc) .full 0#8 ∗
        AllocMallocExclStack pl rb0.sp rb0 metaAddr n ∗ F)
      (hfocus := by
        dsimp only [envTail]; unfold allocGlobalsOwn ptsToU8
        simp only [hsc_mid, and_self, ↓reduceIte, ctxAddr]; sep_perm)
      (hrepack := by
        dsimp only [envTail]; unfold allocGlobalsOwn ptsToU8
        simp only [hsc_mid, and_self, ↓reduceIte, ctxAddr]; sep_perm)
      (hcont := ?_)
    -- +0x260: cbz w3, +0x200 (taken)
    refine cps_atom_condBr (atom := alloc_slotAtom) (off := 0x260)
      (inst := .cbz .W32 false .x3 (-0x60#64)) (rb := rb260) hcode_as hmode
      (hoff_bound := as_bound) (hnone := rfl) (hdec := fast_decode)
      (nextPc := a + 0x200#64) (rb' := rb260) (taken := true)
      (heval := by
        eff_eval_gpr
        simp only [rb260, Bool.false_eq_true, ↓reduceIte,
          show ((BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)) == 0#64) = true by decide, a,
          show (pl.atomAddr alloc_slotAtom.id + 0x260#64) + (-0x60#64) =
            pl.atomAddr alloc_slotAtom.id + 0x200#64 by bv_omega])
      (htaken := by simp [condBrTaken?, rb260, MachineRegs.readReg, MachineRegs.readReg32,
        MachineRegs.readReg64, eff_readGpr_3])
      (hcont := ?_)
    -- Finish via shared epilogue
    let ctPre :=
      ((((((((((ct0 ++ [.pc (a + 0x1e0#64)]) ++
        [.pc (a + 0x1e4#64), .memWrite (metaAddr + 0x18#64) 4]) ++
        [.pc (a + 0x1e8#64), .branch false]) ++
        [.pc (a + 0x1ec#64), .memRead (metaAddr + 0x20#64) 2]) ++
        pcRangeEffects a 0x1f0 3) ++
        [.pc (a + 0x1fc#64), .branch true]) ++
        [.pc (a + 0x254#64)]) ++
        [.pc (a + 0x258#64)]) ++
        [.pc (a + 0x25c#64), .memRead (ctxAddr + BitVec.ofNat 64 (0x370 + (sc.val - 7))) 1]) ++
        [.pc (a + 0x260#64), .branch true])
    refine (allocSlot_epilogue_m_ok (arenaBase := arenaBase) (metaAddr := metaAddr) (group := group)
      (n := n) (rb0 := rb0) (rbIn := rb260) (ct0 := ctPre)
      (F := ⌜AllocArenaValid arenaBase metaAddr group sc⌝ ∗
        allocGlobalsOwn pl metaAddr sc dq ∗
        ptsToU8 (allocSlotStart group sc - 4#64) .full 0#8 ∗
        (∃ₛ tag : BitVec 8, ⌜tag ≠ 0#8⌝ ∗ ptsToU8 (allocSlotStart group sc - 3#64) .full tag) ∗
        ptsTo (allocSlotStart group sc - 2#64) .full [off, 0#8] ∗
        ptsToAny (allocSlotStart group sc) (mallocngStride sc - 4) ∗
        ptsToU8 (allocSlotEnd group sc) .full 0#8 ∗
        allocImplSavedStack rb0.sp rb0 ∗ F)
      hcode_as hro_deb hmode hsp rfl hx2 hsp_rb hsimd).conseq ?_ ?_
    · dsimp only [envTail, ctPre, a, sc, sp2]
      unfold AllocMallocExclStack allocImplSavedStack
      dsimp only []
      sep_perm
    · have htr :
          ctPre ++
            ([.pc (a + 0x200#64), .memRead (sp2 + 0x10#64) 8, .memRead (sp2 + 0x18#64) 8,
              .pc (a + 0x204#64), .memRead (sp2 + 0x50#64) 8, .memRead (sp2 + 0x58#64) 8] ++
             pcRangeEffects a 0x208 2 ++
             [.pc (a + 0x210#64), .memWrite (metaAddr + 0x18#64) 4,
              .pc (a + 0x214#64),
              .pc (a + 0x218#64), .branch false] ++
             pcRangeEffects a 0x21c 8 ++
             [.pc (a + 0x23c#64), .memRead (pl.atomAddr debruijn32_4681Atom.id + 1#64) 1,
              .pc (a + 0x240#64), .memRead (sp2 + 0x20#64) 8, .memRead (sp2 + 0x28#64) 8,
              .pc (a + 0x244#64), .memRead (sp2 + 0x30#64) 8, .memRead (sp2 + 0x38#64) 8,
              .pc (a + 0x248#64), .memRead (sp2 + 0x40#64) 8, .memRead (sp2 + 0x48#64) 8,
              .pc (a + 0x24c#64), .memRead sp2 8, .memRead (sp2 + 8#64) 8,
              .pc (a + 0x250#64)]) =
          ct0 ++ allocSlotPostExclCtDelta pl metaAddr sc sp2 := by
        unfold allocSlotPostExclCtDelta
        simp only [ctPre, hsc_mid, and_self, ↓reduceIte, a, ctxAddr, List.append_assoc, List.cons_append, List.nil_append]
      rw [htr]
      unfold allocEnvExclMid
      dsimp only [sp2, sc]
      sep_perm
  · have hls : ConditionHolds .LS ps1fc = false := by
      dsimp only [ps1fc]; rw [sc_sub7_ls_iff]; exact decide_eq_false hsc_mid
    -- +0x1fc: b.ls +0x254 (not taken)
    refine cps_atom_condBr (atom := alloc_slotAtom) (off := 0x1fc)
      (inst := .bCond .LS 0x58#64) (rb := rb1fc) hcode_as hmode
      (hoff_bound := as_bound) (hnone := rfl) (hdec := fast_decode)
      (nextPc := a + 0x200#64) (rb' := rb1fc) (taken := false)
      (heval := by
        eff_eval_gpr
        simp only [rb1fc, hls, Bool.false_eq_true, ↓reduceIte, a, bv64_add_off])
      (htaken := by simp only [condBrTaken?, rb1fc, hls])
      (hcont := ?_)
    -- Finish via shared epilogue
    let ctPre :=
      ((((((ct0 ++ [.pc (a + 0x1e0#64)]) ++
        [.pc (a + 0x1e4#64), .memWrite (metaAddr + 0x18#64) 4]) ++
        [.pc (a + 0x1e8#64), .branch false]) ++
        [.pc (a + 0x1ec#64), .memRead (metaAddr + 0x20#64) 2]) ++
        pcRangeEffects a 0x1f0 3) ++
        [.pc (a + 0x1fc#64), .branch false])
    refine (allocSlot_epilogue_m_ok (arenaBase := arenaBase) (metaAddr := metaAddr) (group := group)
      (n := n) (rb0 := rb0) (rbIn := rb1fc) (ct0 := ctPre)
      (F := ⌜AllocArenaValid arenaBase metaAddr group sc⌝ ∗
        allocGlobalsOwn pl metaAddr sc dq ∗
        ptsToU8 (allocSlotStart group sc - 4#64) .full 0#8 ∗
        (∃ₛ tag : BitVec 8, ⌜tag ≠ 0#8⌝ ∗ ptsToU8 (allocSlotStart group sc - 3#64) .full tag) ∗
        ptsTo (allocSlotStart group sc - 2#64) .full [off, 0#8] ∗
        ptsToAny (allocSlotStart group sc) (mallocngStride sc - 4) ∗
        ptsToU8 (allocSlotEnd group sc) .full 0#8 ∗
        allocImplSavedStack rb0.sp rb0 ∗ F)
      hcode_as hro_deb hmode hsp rfl hx2 hsp_rb hsimd).conseq ?_ ?_
    · dsimp only [envTail, ctPre, a, sc, sp2]
      unfold AllocMallocExclStack allocImplSavedStack
      dsimp only []
      sep_perm
    · have htr :
          ctPre ++
            ([.pc (a + 0x200#64), .memRead (sp2 + 0x10#64) 8, .memRead (sp2 + 0x18#64) 8,
              .pc (a + 0x204#64), .memRead (sp2 + 0x50#64) 8, .memRead (sp2 + 0x58#64) 8] ++
             pcRangeEffects a 0x208 2 ++
             [.pc (a + 0x210#64), .memWrite (metaAddr + 0x18#64) 4,
              .pc (a + 0x214#64),
              .pc (a + 0x218#64), .branch false] ++
             pcRangeEffects a 0x21c 8 ++
             [.pc (a + 0x23c#64), .memRead (pl.atomAddr debruijn32_4681Atom.id + 1#64) 1,
              .pc (a + 0x240#64), .memRead (sp2 + 0x20#64) 8, .memRead (sp2 + 0x28#64) 8,
              .pc (a + 0x244#64), .memRead (sp2 + 0x30#64) 8, .memRead (sp2 + 0x38#64) 8,
              .pc (a + 0x248#64), .memRead (sp2 + 0x40#64) 8, .memRead (sp2 + 0x48#64) 8,
              .pc (a + 0x24c#64), .memRead sp2 8, .memRead (sp2 + 8#64) 8,
              .pc (a + 0x250#64)]) =
          ct0 ++ allocSlotPostExclCtDelta pl metaAddr sc sp2 := by
        unfold allocSlotPostExclCtDelta
        simp only [ctPre, hsc_mid, ↓reduceIte, a, List.append_assoc, List.cons_append, List.nil_append]
      rw [htr]
      unfold allocEnvExclMid
      dsimp only [sp2, sc]
      sep_perm

/-! ## 4. `__libc_malloc_impl` Post-Excl (`+0x300` → `__unlock` → `enframe` → `ret`) -/

private theorem eval_mi_30c_310 (pc ctx : BitVec 64) (sc : Fin 48) (rb : MachineRegs)
    (hx0 : rb.x0 = ctx) (hx19 : rb.x19 = BitVec.ofNat 64 sc.val) (hx23 : rb.x23 = 1#64) :
    evalPureInstrs pc
      [.bitfield .W64 .SBFM .x21 .x23 0 31,
       .addSubExt .W64 .ADD .x2 .x0 .x19 .SXTW 3] rb =
    some { rb with x2 := ctx + BitVec.ofNat 64 (8 * sc.val), x21 := 1#64 } := by
  have hsx1 : evalBitfield .W64 .SBFM rb.x21 1#64 0 31 = 1#64 := by
    unfold evalBitfield; bv_solve
  have hext : extendVal .W64 (BitVec.ofNat 64 sc.val) .SXTW 3 = BitVec.ofNat 64 (8 * sc.val) := by
    change ((BitVec.ofNat 64 sc.val).truncate 32).signExtend 64 <<< 3 = _
    rw [bv64_extract32_ofNat (by omega), bv32_signExtend_ofNat (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  let rb1 : MachineRegs := { rb with x21 := 1#64 }
  let rb2 : MachineRegs := { rb with x2 := ctx + BitVec.ofNat 64 (8 * sc.val), x21 := 1#64 }
  refine evalPureInstrs_cons (rb1 := rb1) (by
    eff_eval_gpr; simp only [rb1, hx23, hsx1]) ?_
  refine evalPureInstrs_cons (rb1 := rb2) (by
    eff_eval_gpr; simp only [rb1, rb2, hx0, hx19, hext]) ?_
  exact evalPureInstrs_nil

private theorem eval_mi_348_364 (pc group : BitVec 64) (stride n : Nat) (rb : MachineRegs)
    (hge : n + 4 ≤ stride) (hst : stride ≤ 131056)
    (hx2 : rb.x2 = group) (hx4 : rb.x4 = BitVec.ofNat 64 stride)
    (hx19 : rb.x19 = 0#64) (hx20 : rb.x20 = BitVec.ofNat 64 n) (hx21 : rb.x21 = 1#64) :
    let slack := stride - 4 - n
    let maxOff := slack / 16
    let start := group + 0x10#64 + BitVec.ofNat 64 stride
    let slotEnd := start + BitVec.ofNat 64 (stride - 4)
    evalPureInstrs pc
      [.addSubShift .W64 .SUB .x3 .x4 .x20 .LSL 0,
       .addSubImm .W64 .SUB .x6 .x4 4#12 false,
       .addSubImm .W64 .SUB .x3 .x3 4#12 false,
       .addSubImm .W64 .ADD .x2 .x2 0x10#12 false,
       .logicalImm .W32 .AND .x1 .x19 0x000000ff000000ff#64,
       .bitfield .W64 .UBFM .x5 .x3 4 63,
       .dataProc3 .W64 .MADD .x0 .x4 .x21 .x2,
       .addSubShift .W64 .ADD .x6 .x0 .x6 .LSL 0] rb =
    some { rb with
      x0 := start, x1 := 0#64, x2 := group + 0x10#64,
      x3 := BitVec.ofNat 64 slack, x5 := BitVec.ofNat 64 maxOff, x6 := slotEnd } := by
  intro slack maxOff start slotEnd
  have hsub1 : BitVec.ofNat 64 stride - BitVec.ofNat 64 n = BitVec.ofNat 64 (stride - n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  have hsub2 : BitVec.ofNat 64 stride - 4#64 = BitVec.ofNat 64 (stride - 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  have hsub3 : BitVec.ofNat 64 (stride - n) - 4#64 = BitVec.ofNat 64 slack := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat, slack]; omega
  have hlsr4 : (BitVec.ofNat 64 slack) >>> 4 = BitVec.ofNat 64 maxOff := by
    rw [bv64_shiftRight_ofNat (by omega)]
    simp [maxOff, Nat.shiftRight_eq_div_pow]
  have hmadd : (group + 0x10#64) + BitVec.ofNat 64 stride * 1#64 = start := by
    simp [start]
  have hand0 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) &&&
      0x000000ff000000ff#64)) = 0#64 := by decide
  let rb1 : MachineRegs := { rb with x3 := BitVec.ofNat 64 (stride - n) }
  let rb2 : MachineRegs := { rb1 with x6 := BitVec.ofNat 64 (stride - 4) }
  let rb3 : MachineRegs := { rb2 with x3 := BitVec.ofNat 64 slack }
  let rb4 : MachineRegs := { rb3 with x2 := group + 0x10#64 }
  let rb5 : MachineRegs := { rb4 with x1 := 0#64 }
  let rb6 : MachineRegs := { rb5 with x5 := BitVec.ofNat 64 maxOff }
  let rb7 : MachineRegs := { rb6 with x0 := start }
  let rb8 : MachineRegs := { rb7 with x6 := slotEnd }
  refine evalPureInstrs_cons (rb1 := rb1) (by eff_eval_gpr; simp only [rb1, hx4, hx20, hsub1]) ?_
  refine evalPureInstrs_cons (rb1 := rb2) (by
    eff_eval_gpr; simp only [rb1, rb2, hx4, show BitVec.zeroExtend 64 4#12 = 4#64 from rfl, hsub2]) ?_
  refine evalPureInstrs_cons (rb1 := rb3) (by
    eff_eval_gpr; simp only [rb1, rb2, rb3, show BitVec.zeroExtend 64 4#12 = 4#64 from rfl, hsub3]) ?_
  refine evalPureInstrs_cons (rb1 := rb4) (by
    eff_eval_gpr; simp only [rb1, rb2, rb3, rb4, hx2, show BitVec.zeroExtend 64 0x10#12 = 0x10#64 from rfl]) ?_
  refine evalPureInstrs_cons (rb1 := rb5) (by
    eff_eval_gpr; simp only [rb1, rb2, rb3, rb4, rb5, hx19, hand0]; rfl) ?_
  refine evalPureInstrs_cons (rb1 := rb6) (by
    eff_eval_gpr; simp only [rb1, rb2, rb3, rb4, rb5, rb6, evalBitfield_lsr64_4, hlsr4]) ?_
  refine evalPureInstrs_cons (rb1 := rb7) (by
    eff_eval_gpr; simp only [rb1, rb2, rb3, rb4, rb5, rb6, rb7, hx4, hx21, hmadd]) ?_
  refine evalPureInstrs_cons (rb1 := rb8) (by
    eff_eval_gpr; simp only [rb1, rb2, rb3, rb4, rb5, rb6, rb7, rb8, slotEnd]) ?_
  exact evalPureInstrs_nil

private theorem eval_mi_374_378 (pc : BitVec 64) (off : BitVec 8) (rb : MachineRegs)
    (hx1 : rb.x1 = off.zeroExtend 64) :
    evalPureInstrs pc
      [.addSubImm .W32 .ADD .x1 .x1 1#12 false,
       .logicalImm .W32 .AND .x1 .x1 0x000000ff000000ff#64] rb =
    some { rb with x1 := (off + 1#8).zeroExtend 64 } := by
  let rb1 : MachineRegs := { rb with
    x1 := BitVec.zeroExtend 64 (BitVec.truncate 32 (off.zeroExtend 64) + BitVec.truncate 32 (BitVec.zeroExtend 64 1#12)) }
  let rb2 : MachineRegs := { rb with x1 := (off + 1#8).zeroExtend 64 }
  refine evalPureInstrs_cons (rb1 := rb1) (by
    eff_eval_gpr; simp only [rb1, hx1, bv_trunc32_zext64]) ?_
  refine evalPureInstrs_cons (rb1 := rb2) (by
    eff_eval_gpr; simp only [rb1, rb2, bv_trunc32_zext64, bv8_add1_mask_eq, bv64_zext32_of_u8]) ?_
  exact evalPureInstrs_nil

private theorem eval_mi_398_3a4 (pc : BitVec 64) (maxOff slack : Nat) (rb : MachineRegs)
    (hmax : maxOff < 256) (hsl : slack < 4096)
    (hx3 : rb.x3 = BitVec.ofNat 64 slack) (hx5 : rb.x5 = BitVec.ofNat 64 maxOff) :
    evalPureInstrs pc
      [.logicalShift .W64 .ORR .x3 .x5 .x3 .LSR 5,
       .logicalShift .W32 .ORN .x7 .xzr .x5 .LSL 0,
       .logicalShift .W64 .ORR .x3 .x3 .x3 .LSR 2,
       .logicalShift .W64 .ORR .x3 .x3 .x3 .LSR 4] rb =
    some { rb with
      x3 := BitVec.ofNat 64 (efMask3 maxOff slack),
      x7 := (~~~BitVec.ofNat 32 maxOff).zeroExtend 64 } := by
  have hmax8 : maxOff < 2 ^ 8 := hmax
  have hm1_lt : efMask1 maxOff slack < 2 ^ 8 := by
    unfold efMask1
    exact Nat.or_lt_two_pow hmax8 (by rw [Nat.shiftRight_eq_div_pow]; omega)
  have hm2_lt : efMask2 maxOff slack < 2 ^ 8 := by
    unfold efMask2
    exact Nat.or_lt_two_pow hm1_lt (by rw [Nat.shiftRight_eq_div_pow]; omega)
  have h1 : BitVec.ofNat 64 maxOff ||| (BitVec.ofNat 64 slack >>> 5) =
      BitVec.ofNat 64 (efMask1 maxOff slack) := by
    rw [bv64_shiftRight_ofNat (by omega),
      bv64_or_ofNat (by omega) (by rw [Nat.shiftRight_eq_div_pow]; omega)]; rfl
  have h2 : BitVec.ofNat 64 (efMask1 maxOff slack) ||| (BitVec.ofNat 64 (efMask1 maxOff slack) >>> 2) =
      BitVec.ofNat 64 (efMask2 maxOff slack) := by
    rw [bv64_shiftRight_ofNat (by omega),
      bv64_or_ofNat (by omega) (by rw [Nat.shiftRight_eq_div_pow]; omega)]; rfl
  have h3 : BitVec.ofNat 64 (efMask2 maxOff slack) ||| (BitVec.ofNat 64 (efMask2 maxOff slack) >>> 4) =
      BitVec.ofNat 64 (efMask3 maxOff slack) := by
    rw [bv64_shiftRight_ofNat (by omega),
      bv64_or_ofNat (by omega) (by rw [Nat.shiftRight_eq_div_pow]; omega)]; rfl
  have h7 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      ~~~BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 maxOff)))) =
      (~~~BitVec.ofNat 32 maxOff).zeroExtend 64 := by
    rw [bv64_extract32_ofNat (by omega)]
    ext i; simp
  let rb1 : MachineRegs := { rb with x3 := BitVec.ofNat 64 (efMask1 maxOff slack) }
  let rb2 : MachineRegs := { rb with
    x3 := BitVec.ofNat 64 (efMask1 maxOff slack),
    x7 := (~~~BitVec.ofNat 32 maxOff).zeroExtend 64 }
  let rb3 : MachineRegs := { rb with
    x3 := BitVec.ofNat 64 (efMask2 maxOff slack),
    x7 := (~~~BitVec.ofNat 32 maxOff).zeroExtend 64 }
  let rb4 : MachineRegs := { rb with
    x3 := BitVec.ofNat 64 (efMask3 maxOff slack),
    x7 := (~~~BitVec.ofNat 32 maxOff).zeroExtend 64 }
  refine evalPureInstrs_cons (rb1 := rb1) (by eff_eval_gpr; simp only [rb1, hx3, hx5, shift64, h1]) ?_
  refine evalPureInstrs_cons (rb1 := rb2) (by
    eff_eval_gpr; simp only [rb1, rb2, hx5, bv_trunc32_zext64, h7]) ?_
  refine evalPureInstrs_cons (rb1 := rb3) (by eff_eval_gpr; simp only [rb2, rb3, shift64, h2]) ?_
  refine evalPureInstrs_cons (rb1 := rb4) (by eff_eval_gpr; simp only [rb3, rb4, shift64, h3]) ?_
  exact evalPureInstrs_nil

private theorem eval_mi_3a8_3bc (pc : BitVec 64) (off : BitVec 8) (maxOff slack : Nat) (rb : MachineRegs)
    (hmax : maxOff < 256) (hm3 : efMask3 maxOff slack < 256)
    (hx1 : rb.x1 = (off + 1#8).zeroExtend 64)
    (hx3 : rb.x3 = BitVec.ofNat 64 (efMask3 maxOff slack))
    (hx5 : rb.x5 = BitVec.ofNat 64 maxOff)
    (hx7 : rb.x7 = (~~~BitVec.ofNat 32 maxOff).zeroExtend 64) :
    let w8 := (off + 1#8).toNat &&& efMask3 maxOff slack
    let off' := if maxOff < w8 then w8 - maxOff - 1 else w8
    evalPureInstrs pc
      [.logicalShift .W32 .AND .x8 .x1 .x3 .LSL 0,
       .logicalShift .W32 .AND .x1 .x1 .x3 .LSL 0,
       .addSubShift .W64 .SUBS .xzr .x5 .x1 .LSL 0,
       .addSubShift .W32 .ADD .x1 .x8 .x7 .LSL 0,
       .condSelect .W32 .CSEL .x1 .x1 .x8 .CC,
       .addSubExt .W64 .SUBS .xzr .x5 .x1 .SXTW 0] rb =
    some { rb with
      x1 := BitVec.ofNat 64 off',
      x8 := BitVec.ofNat 64 w8,
      pstate := subPState (BitVec.ofNat 64 maxOff) (BitVec.ofNat 64 off') } := by
  intro w8 off'
  have hw8_lt : w8 < 256 := Nat.lt_of_le_of_lt Nat.and_le_right hm3
  have hand : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 ((off + 1#8).zeroExtend 64)) &&&
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (efMask3 maxOff slack))))) =
      BitVec.ofNat 64 w8 := by
    have h1 : BitVec.truncate 32 ((off + 1#8).zeroExtend 64) = BitVec.ofNat 32 (off + 1#8).toNat := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
    have h2 : BitVec.truncate 32 (BitVec.ofNat 64 (efMask3 maxOff slack)) = BitVec.ofNat 32 (efMask3 maxOff slack) :=
      bv64_extract32_ofNat (by omega)
    rw [h1, h2]
    have h3 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 (off + 1#8).toNat) &&&
        BitVec.zeroExtend 64 (BitVec.ofNat 32 (efMask3 maxOff slack))).truncate 32 =
        BitVec.ofNat 32 (off + 1#8).toNat &&& BitVec.ofNat 32 (efMask3 maxOff slack) := by
      ext i; simp
    rw [h3, bv32_and_ofNat (by have := (off + 1#8).isLt; omega) (by omega)]
    exact bv32_zext64_ofNat (by omega)
  have hlo : ConditionHolds .CC (subPState (BitVec.ofNat 64 maxOff) (BitVec.ofNat 64 w8)) = decide (maxOff < w8) := by
    rw [condHolds_cc_sub64, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : maxOff < 2 ^ 64), Nat.mod_eq_of_lt (by omega : w8 < 2 ^ 64)]
  have htr1 : BitVec.truncate 32 (BitVec.ofNat 64 w8) = BitVec.ofNat 32 w8 := bv64_extract32_ofNat (by omega)
  have htr2 : BitVec.truncate 32 ((~~~BitVec.ofNat 32 maxOff).zeroExtend 64) = ~~~BitVec.ofNat 32 maxOff := by
    ext i; simp
  let sumVal : BitVec 64 := (BitVec.ofNat 32 w8 + ~~~BitVec.ofNat 32 maxOff).zeroExtend 64
  have hsum_zext : BitVec.zeroExtend 64 (BitVec.truncate 32 sumVal) = sumVal := by
    dsimp only [sumVal]; rw [bv_trunc32_zext64]
  have hw8_zext : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 w8)) = BitVec.ofNat 64 w8 :=
    bv64_zext32_ofNat (by omega)
  have hcsel : BitVec.zeroExtend 64 (BitVec.truncate 32
      (if ConditionHolds .CC (subPState (BitVec.ofNat 64 maxOff) (BitVec.ofNat 64 w8)) = true then
        sumVal
      else BitVec.ofNat 64 w8)) = BitVec.ofNat 64 off' := by
    rw [hlo]; dsimp only [off', sumVal]
    by_cases hlt : maxOff < w8
    · simp only [hlt, decide_true, ↓reduceIte, bv_trunc32_zext64]
      rw [bv32_add_not_of_lt hmax hw8_lt hlt]
      exact bv32_zext64_ofNat (by omega)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, htr1]
      exact bv32_zext64_ofNat (by omega)
  have hoff'_lt : off' < 256 := by dsimp only [off']; split <;> omega
  have hext : extendVal .W64 (BitVec.ofNat 64 off') .SXTW 0 = BitVec.ofNat 64 off' := by
    change ((BitVec.ofNat 64 off').truncate 32).signExtend 64 <<< 0 = _
    rw [BitVec.shiftLeft_zero, bv64_extract32_ofNat (by omega)]
    exact bv32_signExtend_ofNat (by omega)
  let rb1 : MachineRegs := { rb with x8 := BitVec.ofNat 64 w8 }
  let rb2 : MachineRegs := { rb with x1 := BitVec.ofNat 64 w8, x8 := BitVec.ofNat 64 w8 }
  let rb3 : MachineRegs := { rb with
    x1 := BitVec.ofNat 64 w8, x8 := BitVec.ofNat 64 w8,
    pstate := subPState (BitVec.ofNat 64 maxOff) (BitVec.ofNat 64 w8) }
  let rb4 : MachineRegs := { rb with
    x1 := sumVal, x8 := BitVec.ofNat 64 w8,
    pstate := subPState (BitVec.ofNat 64 maxOff) (BitVec.ofNat 64 w8) }
  let rb5 : MachineRegs := { rb with
    x1 := BitVec.ofNat 64 off', x8 := BitVec.ofNat 64 w8,
    pstate := subPState (BitVec.ofNat 64 maxOff) (BitVec.ofNat 64 w8) }
  let rb6 : MachineRegs := { rb with
    x1 := BitVec.ofNat 64 off', x8 := BitVec.ofNat 64 w8,
    pstate := subPState (BitVec.ofNat 64 maxOff) (BitVec.ofNat 64 off') }
  refine evalPureInstrs_cons (rb1 := rb1) (by
    eff_eval_gpr; simp only [rb1, hx1, hx3, bv_trunc32_zext64, hand, bv64_zext32_ofNat (by omega : w8 < 2 ^ 32)]) ?_
  refine evalPureInstrs_cons (rb1 := rb2) (by
    eff_eval_gpr; simp only [rb1, rb2, hx1, hx3, bv_trunc32_zext64, hand, bv64_zext32_ofNat (by omega : w8 < 2 ^ 32)]) ?_
  refine evalPureInstrs_cons (rb1 := rb3) (by eff_eval_gpr; simp only [rb2, rb3, hx5]) ?_
  refine evalPureInstrs_cons (rb1 := rb4) (by
    eff_eval_gpr; simp only [rb3, rb4, hx7, bv_trunc32_zext64, htr1, htr2, sumVal]) ?_
  refine evalPureInstrs_cons (rb1 := rb5) (by eff_eval_gpr; simp only [rb4, rb5, hsum_zext, hw8_zext, hcsel]) ?_
  refine evalPureInstrs_cons (rb1 := rb6) (by eff_eval_gpr; simp only [rb5, rb6, hx5, hext]) ?_
  exact evalPureInstrs_nil

private theorem eval_mi_3c8_3cc (pc : BitVec 64) (offB : BitVec 8) (rb : MachineRegs)
    (hx1 : rb.x1 = offB.zeroExtend 64) :
    evalPureInstrs pc
      [.bitfield .W32 .UBFM .x2 .x1 28 27,
       .moveWide .W32 .MOVN .x3 0x001f#16 0] rb =
    some { rb with x2 := BitVec.ofNat 64 (16 * offB.toNat), x3 := 0xffffffe0#64 } := by
  have h1 : offB.zeroExtend 64 = (offB.zeroExtend 32).zeroExtend 64 := by ext i; simp
  have hlsl : ((offB.zeroExtend 32) <<< 4).zeroExtend 64 = BitVec.ofNat 64 (16 * offB.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; have := offB.isLt; omega
  have hmovn : BitVec.zeroExtend 64 (BitVec.truncate 32 (~~~(BitVec.zeroExtend 64 0x001f#16 <<< 0))) =
      0xffffffe0#64 := by decide
  let rb1 : MachineRegs := { rb with x2 := BitVec.ofNat 64 (16 * offB.toNat) }
  let rb2 : MachineRegs := { rb with x2 := BitVec.ofNat 64 (16 * offB.toNat), x3 := 0xffffffe0#64 }
  refine evalPureInstrs_cons (rb1 := rb1) (by
    eff_eval_gpr
    have hbf : (evalBitfield .W32 .UBFM (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x2))
        (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x1)) 28 27).truncate 32 =
        offB.zeroExtend 32 <<< 4 := by
      rw [hx1, h1, bv_trunc32_zext64]
      exact evalBitfield_lsl32_4 (rb.x2.truncate 32) (offB.zeroExtend 32)
    simp only [rb1, hbf, hlsl]) ?_
  refine evalPureInstrs_cons (rb1 := rb2) (by eff_eval_gpr; simp only [rb1, rb2, hmovn]) ?_
  exact evalPureInstrs_nil

private theorem eval_mi_3e8_3ec (pc group : BitVec 64) (stride off' : Nat) (rb : MachineRegs)
    (hx0 : rb.x0 = (group + 0x10#64 + BitVec.ofNat 64 stride) + BitVec.ofNat 64 (16 * off'))
    (hx2 : rb.x2 = group + 0x10#64) (hx23 : rb.x23 = 1#64) :
    evalPureInstrs pc
      [.addSubShift .W64 .SUB .x2 .x0 .x2 .LSL 0,
       .logicalImm .W32 .AND .x1 .x23 0x000000ff000000ff#64] rb =
    some { rb with x1 := 1#64, x2 := BitVec.ofNat 64 (stride + 16 * off') } := by
  have hsub : ((group + 0x10#64 + BitVec.ofNat 64 stride) + BitVec.ofNat 64 (16 * off')) - (group + 0x10#64) =
      BitVec.ofNat 64 (stride + 16 * off') := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm (group + 0x10#64), BitVec.add_sub_cancel]
  have hand1 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) &&&
      0x000000ff000000ff#64)) = 1#64 := by decide
  let rb1 : MachineRegs := { rb with x2 := BitVec.ofNat 64 (stride + 16 * off') }
  let rb2 : MachineRegs := { rb with x1 := 1#64, x2 := BitVec.ofNat 64 (stride + 16 * off') }
  refine evalPureInstrs_cons (rb1 := rb1) (by eff_eval_gpr; simp only [rb1, hx0, hx2, hsub]) ?_
  refine evalPureInstrs_cons (rb1 := rb2) (by
    eff_eval_gpr; simp only [rb1, rb2, hx23, hand1]; rfl) ?_
  exact evalPureInstrs_nil

private theorem eval_mi_3f4_3f8 (pc start : BitVec 64) (stride off' : Nat) (rb : MachineRegs)
    (hst_mod : stride % 16 = 0) (hle : 16 * off' ≤ stride - 4) (hst : stride ≤ 131056)
    (hx0 : rb.x0 = start + BitVec.ofNat 64 (16 * off'))
    (hx2 : rb.x2 = BitVec.ofNat 64 (stride + 16 * off'))
    (hx6 : rb.x6 = start + BitVec.ofNat 64 (stride - 4)) :
    evalPureInstrs pc
      [.addSubShift .W64 .SUB .x3 .x6 .x0 .LSL 0,
       .bitfield .W64 .UBFM .x2 .x2 4 63] rb =
    some { rb with
      x2 := BitVec.ofNat 64 (stride / 16 + off'),
      x3 := BitVec.ofNat 64 (stride - 4 - 16 * off') } := by
  have hsub : (start + BitVec.ofNat 64 (stride - 4)) - (start + BitVec.ofNat 64 (16 * off')) =
      BitVec.ofNat 64 (stride - 4 - 16 * off') := by
    have h1 : BitVec.ofNat 64 (stride - 4) - BitVec.ofNat 64 (16 * off') =
        BitVec.ofNat 64 (stride - 4 - 16 * off') := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
      simp [BitVec.toNat_ofNat]; omega
    rw [← h1, BitVec.sub_eq_add_neg (start + _), BitVec.neg_add, BitVec.sub_eq_add_neg (-start),
      BitVec.add_comm start, ← BitVec.add_assoc, BitVec.add_assoc (BitVec.ofNat 64 (stride - 4)),
      ← BitVec.sub_eq_add_neg start, BitVec.sub_self, BitVec.add_zero, ← BitVec.sub_eq_add_neg]
  have hlsr : (BitVec.ofNat 64 (stride + 16 * off')) >>> 4 = BitVec.ofNat 64 (stride / 16 + off') := by
    rw [bv64_shiftRight_ofNat (by omega), Nat.shiftRight_eq_div_pow]
    congr 1; omega
  let rb1 : MachineRegs := { rb with x3 := BitVec.ofNat 64 (stride - 4 - 16 * off') }
  let rb2 : MachineRegs := { rb with
    x2 := BitVec.ofNat 64 (stride / 16 + off'),
    x3 := BitVec.ofNat 64 (stride - 4 - 16 * off') }
  refine evalPureInstrs_cons (rb1 := rb1) (by eff_eval_gpr; simp only [rb1, hx0, hx6, hsub]) ?_
  refine evalPureInstrs_cons (rb1 := rb2) (by
    eff_eval_gpr; simp only [rb1, rb2, hx2, evalBitfield_lsr64_4, hlsr]) ?_
  exact evalPureInstrs_nil

private theorem eval_mi_408_40c (pc : BitVec 64) (rem : Nat) (rb : MachineRegs)
    (hrem : rem < 2 ^ 31) (hx20 : rb.x20 = BitVec.ofNat 64 rem) :
    evalPureInstrs pc
      [.addSubShift .W32 .SUB .x1 .xzr .x20 .LSL 0,
       .addSubImm .W32 .SUBS .xzr .x20 4#12 false] rb =
    some { rb with
      x1 := (0#32 - BitVec.ofNat 32 rem).zeroExtend 64,
      pstate := subPState (BitVec.ofNat 32 rem) 4#32 } := by
  have htr : (BitVec.ofNat 64 rem).truncate 32 = BitVec.ofNat 32 rem := bv64_extract32_ofNat (by omega)
  let rb1 : MachineRegs := { rb with x1 := (0#32 - BitVec.ofNat 32 rem).zeroExtend 64 }
  let rb2 : MachineRegs := { rb with
    x1 := (0#32 - BitVec.ofNat 32 rem).zeroExtend 64,
    pstate := subPState (BitVec.ofNat 32 rem) 4#32 }
  refine evalPureInstrs_cons (rb1 := rb1) (by
    eff_eval_gpr
    simp only [rb1, hx20, bv_trunc32_zext64, htr, show BitVec.truncate 32 0#64 = 0#32 from rfl]) ?_
  refine evalPureInstrs_cons (rb1 := rb2) (by
    eff_eval_gpr
    simp only [rb1, rb2, hx20, bv_trunc32_zext64, htr,
      show BitVec.truncate 32 (BitVec.zeroExtend 64 4#12) = 4#32 from rfl]) ?_
  exact evalPureInstrs_nil

private theorem eval_mi_428_42c (pc : BitVec 64) (hi : BitVec 8) (rb : MachineRegs)
    (hx1 : rb.x1 = 1#64) (hx4 : rb.x4 = hi.zeroExtend 64) :
    evalPureInstrs pc
      [.logicalImm .W32 .AND .x1 .x1 0x0000001f0000001f#64,
       .addSubShift .W32 .ADD .x1 .x4 .x1 .LSL 0] rb =
    some { rb with x1 := ((hi.zeroExtend 32) + 1#32).zeroExtend 64 } := by
  have htr : (hi.zeroExtend 64).truncate 32 = hi.zeroExtend 32 := by ext i; simp
  have hand1 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) &&&
      0x0000001f0000001f#64)) = 1#64 := by decide
  let rb1 : MachineRegs := { rb with x1 := 1#64 }
  let rb2 : MachineRegs := { rb with x1 := ((hi.zeroExtend 32) + 1#32).zeroExtend 64 }
  refine evalPureInstrs_cons (rb1 := rb1) (by
    eff_eval_gpr; simp only [rb1, hx1, hand1]; rfl) ?_
  refine evalPureInstrs_cons (rb1 := rb2) (by
    eff_eval_gpr
    simp only [rb1, rb2, hx4, bv_trunc32_zext64, htr, show BitVec.truncate 32 1#64 = 1#32 from rfl]) ?_
  exact evalPureInstrs_nil

private def EnframeOffRegs (rb0 rb : MachineRegs) (metaAddr group : BitVec 64) (n : Nat)
    (off : BitVec 8) : Prop :=
  let sc := mallocngSizeClass n
  rb.x0 = allocSlotStart group sc ∧
  rb.x1 = (nextAllocOff n off).zeroExtend 64 ∧
  rb.x2 = group + 0x10#64 ∧
  rb.x6 = allocSlotEnd group sc ∧
  rb.x20 = BitVec.ofNat 64 n ∧
  rb.x22 = metaAddr ∧
  rb.x23 = 1#64 ∧
  rb.x26 = rb0.x26 ∧
  rb.x27 = rb0.x27 ∧
  rb.x28 = rb0.x28 ∧
  rb.sp = rb0.sp - 0x50#64 ∧
  rb.simd = rb0.simd

private def miUnlockOffCtDelta (pl : LinkPlacement)
    (metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) : List Effect :=
  let mi := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
  let ctx := pl.atomAddr malloc_contextAtom.id
  let lockAddr := pl.atomAddr malloc_lockAtom.id
  let roSc := pl.atomAddr malloc_size_classesAtom.id
  let sc := mallocngSizeClass n
  let stride := mallocngStride sc
  let start := allocSlotStart group sc
  [.pc (mi + 0x300#64),
   .pc (mi + 0x304#64), .branch false] ++
  pcRangeEffects mi 0x308 3 ++
  [.pc (mi + 0x314#64), .memRead (ctx + 0xc#64) 4,
   .pc (mi + 0x318#64), .memRead (ctx + BitVec.ofNat 64 (0x50 + 8 * sc.val)) 8,
   .pc (mi + 0x31c#64),
   .pc (mi + 0x19c#64),
   .pc (mi + 0x1a0#64)] ++
  unlockFastCtDelta pl lockAddr ++
  [.pc (mi + 0x1a4#64), .memRead (metaAddr + 0x20#64) 1,
   .pc (mi + 0x1a8#64),
   .pc (mi + 0x1ac#64), .branch true,
   .pc (mi + 0x32c#64), .memRead (metaAddr + 0x20#64) 2] ++
  pcRangeEffects mi 0x330 3 ++
  [.pc (mi + 0x33c#64), .memRead (roSc + BitVec.ofNat 64 (2 * sc.val)) 2,
   .pc (mi + 0x340#64),
   .pc (mi + 0x344#64), .memRead (metaAddr + 0x10#64) 8] ++
  pcRangeEffects mi 0x348 8 ++
  [.pc (mi + 0x368#64), .memRead (start - 3#64) 1,
   .pc (mi + 0x36c#64), .branch false,
   .pc (mi + 0x370#64), .memRead (start - 2#64) 2] ++
  pcRangeEffects mi 0x374 2 ++
  [.pc (mi + 0x37c#64), .memRead (start - 4#64) 1,
   .pc (mi + 0x380#64), .branch true,
   .pc (mi + 0x390#64)] ++
  (if (off + 1#8).toNat ≤ (stride - 4 - n) / 16 then
     [.pc (mi + 0x394#64), .branch true]
   else
     [.pc (mi + 0x394#64), .branch false] ++
     pcRangeEffects mi 0x398 10 ++
     [.pc (mi + 0x3c0#64), .branch false])

private theorem libcMallocImpl_unlock_and_off_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {n : Nat} {off tag : BitVec 8} {dq : Dfrac}
    {rb0 rbIn : MachineRegs} {ct0 : List Effect}
    (hcode_mi : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hcode_ul : ctx ⊢ CodeAtomLoaded unlockAtom pl)
    (hro_sc : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hpl : MallocngCtPlacement pl)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048) (hn8 : n % 8 = 0)
    (htag : tag ≠ 0#8)
    (hregs : AllocPostSlotRegs pl rb0 rbIn metaAddr n) :
    let sc := mallocngSizeClass n
    let start := allocSlotStart group sc
    let mi := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
    let H : SepProp :=
      allocGlobalsOwn pl metaAddr sc dq ∗
      allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
      ptsToU8 (start - 4#64) .full 0#8 ∗
      ptsToU8 (start - 3#64) .full tag ∗
      ptsTo (start - 2#64) .full [off, 0#8] ∗
      F
    ReachesEffAt onExit (mi + 0x300#64)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗ H)
      (mi + 0x3c4#64)
      (ctx ∗ allocTrace m (ct0 ++ miUnlockOffCtDelta pl metaAddr group n off) ∗
        H ∗ (∃ₛ rbMid, ⌜EnframeOffRegs rb0 rbMid metaAddr group n off⌝ ∗ regsOwn rbMid)) := by
  intro sc start mi H
  let ctxAddr := pl.atomAddr malloc_contextAtom.id
  let lockAddr := pl.atomAddr malloc_lockAtom.id
  let roSc := pl.atomAddr malloc_size_classesAtom.id
  let stride := mallocngStride sc
  let slack := stride - 4 - n
  let maxOff := slack / 16
  let slotEnd := allocSlotEnd group sc
  have ⟨hx0, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hx30, hsp_in, hsimd⟩ := hregs
  have hsc1 : 1 ≤ sc.val := mallocngSizeClass_ge1 hlo hhi
  have ⟨hst_lo, hst_hi, hst_mod, _, _⟩ := mallocngStride_bounds sc hsc1
  have hge_st : n + 4 ≤ stride := mallocngSizeClass_stride_ge hhi
  -- +0x300: mov w23, w0
  let rb304 : MachineRegs := { rbIn with x23 := 1#64 }
  refine cps_atom_pure hcode_mi hmode (off := 0x300) (rb := rbIn)
    (hoff_bound := mi_bound) (hnone := rfl)
    (inst := .logicalShift .W32 .ORR .x23 .xzr .x0 .LSL 0) (hdec := fast_decode)
    (nextPc := mi + 0x304#64) (rb' := rb304)
    (heval := by
      eff_eval_gpr
      simp only [rb304, hx0, bv64_add_off]; rfl) (hcont := ?_)
  -- +0x304: tbnz w0, #0x1f, 0x320 (not taken since x0 = 1)
  refine cps_atom_condBr hcode_mi hmode (off := 0x304) (rb := rb304)
    (hoff_bound := mi_bound) (hnone := rfl) (inst := .tbz .W32 true .x0 31 0x1c#64) (hdec := fast_decode)
    (nextPc := mi + 0x308#64) (rb' := rb304) (taken := false)
    (heval := by
      eff_eval_gpr
      simp only [rb304, hx0, bv64_add_off]; rfl)
    (htaken := by
      dsimp only [condBrTaken?, MachineRegs.readReg32, MachineRegs.readReg64]
      simp only [rb304, hx0, eff_readGpr_0]; rfl) (hcont := ?_)
  -- +0x308: add x0, x25, #0x0  (reloc: .addLo12 .atom malloc_contextAtom.id 0)
  let r308 : RelocSite := { offset := 0x308, kind := .addLo12, target := .atom malloc_contextAtom.id 0, addend := 0 }
  refine cps_atom_single_addLo12 hcode_mi hmode (off := 0x308) (r := r308) (rb := rb304)
    (hrel := rfl) (hnot_pair := rfl) (hw0 := fast_word32_mask) (hcont := ?_)
  have hrb30c_eq :
      rb304.writeReg64
        (Reg.fromSPBits ((word32OfBytesLE mallocng_malloc_libc_malloc_implAtom.bytes 0x308).extractLsb' 0 5))
        (rb304.readReg64 (Reg.fromSPBits ((word32OfBytesLE mallocng_malloc_libc_malloc_implAtom.bytes 0x308).extractLsb' 5 5)) +
          Arm64.Obj.lo12Of (pl.resolveTarget r308.target r308.addend)) =
      { rb304 with x0 := ctxAddr } := by
    have hrd : Reg.fromSPBits ((word32OfBytesLE mallocng_malloc_libc_malloc_implAtom.bytes 0x308).extractLsb' 0 5) = .x0 := by
      rw [← fastWord32At_eq]; rfl
    have hrn : Reg.fromSPBits ((word32OfBytesLE mallocng_malloc_libc_malloc_implAtom.bytes 0x308).extractLsb' 5 5) = .x25 := by
      rw [← fastWord32At_eq]; rfl
    rw [hrd, hrn]
    have hrt : pl.resolveTarget r308.target r308.addend = ctxAddr := by
      dsimp only [r308, LinkPlacement.resolveTarget, LinkPlacement.targetBase, ctxAddr]
      simp
    rw [hrt]
    have hrx25 : rb304.readReg64 .x25 = Arm64.Obj.pageOf ctxAddr := hx25
    rw [hrx25, AtomSep.Pure.pageOf_add_lo12Of]; rfl
  rw [hrb30c_eq]
  let rb30c : MachineRegs := { rb304 with x0 := ctxAddr }
  -- +0x30c..+0x310: sxtw x21, w23; add x2, x0, w19, sxtw #3
  let rb314 : MachineRegs := { rb30c with x2 := ctxAddr + BitVec.ofNat 64 (8 * sc.val), x21 := 1#64 }
  refine cps_atom_pureSeq hcode_mi hmode (off := 0x30c) (n := 2) (rb := rb30c)
    (insts := [.bitfield .W64 .SBFM .x21 .x23 0 31, .addSubExt .W64 .ADD .x2 .x0 .x19 .SXTW 3])
    (hdec := mi_pureSeq) (rb' := rb314)
    (heval := eval_mi_30c_310 (mi + 0x30c#64) ctxAddr sc rb30c rfl hx19 rfl) (hcont := ?_)
  -- +0x314: ldr w19, [x0, #0xc]
  let rb318 : MachineRegs := { rb314 with x19 := 0#64 }
  refine step_atom_read hcode_mi hmode (off := 0x314) (dq := dq) (rb := rb314)
    (hoff_bound := mi_bound) (inst := .ldr .W32 .W32 false .x19 (.Offset .x0 0xc#64))
    (hsp := rfl) (ea := ctxAddr + 0xc#64) (width := 4)
    (had := by eff_eval_gpr; simp only [rb314, rb30c])
    (bs := leBytes32 0#32) (hlen := rfl)
    (nextPc := mi + 0x318#64) (rb' := rb318)
    (hfin := by eff_eval_gpr; simp only [rb318, bv64_add_off]; rfl)
    (effs := [.memRead (ctxAddr + 0xc#64) 4]) (heff := by eff_eval_gpr; simp only [rb314, rb30c])
    (hfocus := by dsimp only [H]; unfold allocGlobalsOwn ptsToU32; dsimp only; sep_perm)
    (hrepack := by dsimp only [H]; unfold allocGlobalsOwn ptsToU32; dsimp only; sep_perm)
    (hcont := ?_)
  -- +0x318: ldr x22, [x2, #0x50]
  have hea318 : (ctxAddr + BitVec.ofNat 64 (8 * sc.val)) + 0x50#64 =
      ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc.val) := by
    rw [show (0x50#64 : BitVec 64) = BitVec.ofNat 64 0x50 from rfl, bv64_add_off, Nat.add_comm]
  let rb31c : MachineRegs := { rb318 with x22 := metaAddr }
  refine step_atom_read hcode_mi hmode (off := 0x318) (dq := .full) (rb := rb318)
    (hoff_bound := mi_bound) (inst := .ldr .W64 .X64 false .x22 (.Offset .x2 0x50#64))
    (hsp := rfl) (ea := ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc.val)) (width := 8)
    (had := by eff_eval_gpr; simp only [rb318, rb314, hea318])
    (bs := leBytes64 metaAddr) (hlen := rfl)
    (nextPc := mi + 0x31c#64) (rb' := rb31c)
    (hfin := by eff_eval_gpr; simp only [rb31c, decodeMem_u64, bv64_add_off]; rfl)
    (effs := [.memRead (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc.val)) 8])
    (heff := by eff_eval_gpr; simp only [rb318, rb314, hea318])
    (hfocus := by dsimp only [H]; unfold allocGlobalsOwn ptsToU64; dsimp only; sep_perm)
    (hrepack := by dsimp only [H]; unfold allocGlobalsOwn ptsToU64; dsimp only; sep_perm)
    (hcont := ?_)
  -- +0x31c: b 0x19c
  refine cps_atom_pure hcode_mi hmode (off := 0x31c) (rb := rb31c)
    (hoff_bound := mi_bound) (hnone := rfl) (inst := .b (-0x180#64)) (hdec := fast_decode)
    (nextPc := mi + 0x19c#64) (rb' := rb31c)
    (heval := by
      eff_eval_gpr
      have hpc : (mi + 0x31c#64) + (-0x180#64) = mi + 0x19c#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [hpc]) (hcont := ?_)
  -- +0x19c: add x0, x24, #0x0  (reloc: .addLo12 .sym "__malloc_lock" false)
  let r19c : RelocSite := { offset := 0x19c, kind := .addLo12, target := .sym "__malloc_lock" false, addend := 0 }
  refine cps_atom_single_addLo12 hcode_mi hmode (off := 0x19c) (r := r19c) (rb := rb31c)
    (hrel := rfl) (hnot_pair := rfl) (hw0 := fast_word32_mask) (hcont := ?_)
  have hrb1a0_eq :
      rb31c.writeReg64
        (Reg.fromSPBits ((word32OfBytesLE mallocng_malloc_libc_malloc_implAtom.bytes 0x19c).extractLsb' 0 5))
        (rb31c.readReg64 (Reg.fromSPBits ((word32OfBytesLE mallocng_malloc_libc_malloc_implAtom.bytes 0x19c).extractLsb' 5 5)) +
          Arm64.Obj.lo12Of (pl.resolveTarget r19c.target r19c.addend)) =
      { rb31c with x0 := lockAddr } := by
    have hrd : Reg.fromSPBits ((word32OfBytesLE mallocng_malloc_libc_malloc_implAtom.bytes 0x19c).extractLsb' 0 5) = .x0 := by
      rw [← fastWord32At_eq]; rfl
    have hrn : Reg.fromSPBits ((word32OfBytesLE mallocng_malloc_libc_malloc_implAtom.bytes 0x19c).extractLsb' 5 5) = .x24 := by
      rw [← fastWord32At_eq]; rfl
    rw [hrd, hrn]
    have hrt : pl.resolveTarget r19c.target r19c.addend = lockAddr := by
      dsimp only [r19c, LinkPlacement.resolveTarget, LinkPlacement.targetBase, lockAddr]
      rw [hpl.sym_malloc_lock]; simp
    rw [hrt]
    have hrx24 : rb31c.readReg64 .x24 = Arm64.Obj.pageOf lockAddr := hx24
    rw [hrx24, AtomSep.Pure.pageOf_add_lo12Of]; rfl
  rw [hrb1a0_eq]
  let rb1a0 : MachineRegs := { rb31c with x0 := lockAddr }
  -- +0x1a0: bl __unlock
  let r1a0 : RelocSite := { offset := 0x1a0, kind := .call26, target := .sym "__unlock" false, addend := 0 }
  refine cps_atom_call26 hcode_mi hmode (off := 0x1a0) (r := r1a0) (rb := rb1a0)
    (hrel := rfl) (hndef := rfl) (hven := hpl.ven_mi_unlock1)
    (dest := pl.atomAddr unlockAtom.id)
    (hdest := by dsimp only [r1a0, LinkPlacement.targetBase]; exact hpl.sym_unlock)
    (hnot_pair := rfl) (hw0 := fast_word32_mask) (hcont := ?_)
  -- Call unlockFast_m_ok
  let rbCallUl : MachineRegs := { rb1a0 with x30 := mi + BitVec.ofNat 64 (0x1a0 + 4) }
  let rb1a4 : MachineRegs := { rbCallUl with x0 := 0#64, x3 := lockAddr }
  let HNoLock : SepProp :=
    ptsToU64 ctxAddr dq 0#64 ∗
    ptsToU32 (ctxAddr + 0xc#64) dq 0#32 ∗
    ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc.val)) .full metaAddr ∗
    (if 7 ≤ sc.val ∧ sc.val ≤ 38 then
      ptsToU8 (ctxAddr + BitVec.ofNat 64 (0x370 + (sc.val - 7))) dq 0#8
     else emp) ∗
    ptsToU8 (pl.symAddr "__libc" + 3#64) dq 0#8 ∗
    allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
    ptsToU8 (start - 4#64) .full 0#8 ∗
    ptsToU8 (start - 3#64) .full tag ∗
    ptsTo (start - 2#64) .full [off, 0#8] ∗
    F
  have hH_lock : H = (ptsToU32 lockAddr dq 0#32 ∗ HNoLock) := by
    dsimp only [H, HNoLock, ctxAddr, lockAddr]; unfold allocGlobalsOwn; dsimp only; sep_perm
  rw [hH_lock]
  refine ReachesEffAt.bind
    (unlockFast_m_ok (m := m) (onExit := onExit) (ctx := ctx) (F := HNoLock)
      (pl := pl) (lockAddr := lockAddr) (dq := dq) (rb := rbCallUl) hcode_ul hmode (hx0 := rfl)) ?_
  rw [← hH_lock]
  change ReachesEffAt onExit (mi + 0x1a4#64) (_ ∗ _ ∗ regsOwn rb1a4 ∗ H) _ _
  -- +0x1a4: ldrb w0, [x22, #0x20]
  let rb1a8 : MachineRegs := { rb1a4 with x0 := ((allocMetaFlags sc).truncate 8).zeroExtend 64 }
  refine step_atom_read hcode_mi hmode (off := 0x1a4) (dq := .full) (rb := rb1a4)
    (hoff_bound := mi_bound) (inst := .ldr .W32 .B8 false .x0 (.Offset .x22 0x20#64))
    (hsp := rfl) (ea := metaAddr + 0x20#64) (width := 1)
    (had := by eff_eval_gpr; simp only [rb1a4, rbCallUl, rb1a0, rb31c])
    (bs := [(allocMetaFlags sc).truncate 8]) (hlen := rfl)
    (nextPc := mi + 0x1a8#64) (rb' := rb1a8)
    (hfin := by
      eff_eval_gpr
      simp only [rb1a8, decodeMem_u8, bv64_zext32_of_u8, bv64_add_off]; rfl)
    (effs := [.memRead (metaAddr + 0x20#64) 1])
    (heff := by eff_eval_gpr; simp only [rb1a4, rbCallUl, rb1a0, rb31c])
    (hfocus := by
      dsimp only [H]; unfold allocMetaOwn allocMetaOwn2
      rw [ptsToU64_split_u8 (metaAddr + 0x20#64) .full (allocMetaFlags sc)]; sep_perm)
    (hrepack := by
      dsimp only [H]; unfold allocMetaOwn allocMetaOwn2
      rw [ptsToU64_split_u8 (metaAddr + 0x20#64) .full (allocMetaFlags sc)]; sep_perm)
    (hcont := ?_)
  -- +0x1a8: tst x0, #0x1f
  let ps1a8 := logicalPState (((allocMetaFlags sc).truncate 8).zeroExtend 64 &&& 0x1f#64)
  let rb1ac : MachineRegs := { rb1a8 with pstate := ps1a8 }
  refine cps_atom_pure hcode_mi hmode (off := 0x1a8) (rb := rb1a8)
    (hoff_bound := mi_bound) (hnone := rfl) (inst := .logicalImm .W64 .ANDS .xzr .x0 0x1f#64) (hdec := fast_decode)
    (nextPc := mi + 0x1ac#64) (rb' := rb1ac)
    (heval := by eff_eval_gpr; simp only [rb1ac, rb1a8, ps1a8, bv64_add_off]; rfl) (hcont := ?_)
  -- +0x1ac: b.ne 0x32c (taken via allocMetaFlags_lo8_tst sc)
  refine cps_atom_condBr hcode_mi hmode (off := 0x1ac) (rb := rb1ac)
    (hoff_bound := mi_bound) (hnone := rfl) (inst := .bCond .NE 0x180#64) (hdec := fast_decode)
    (nextPc := mi + 0x32c#64) (rb' := rb1ac) (taken := true)
    (heval := by
      eff_eval_gpr
      have ht : ConditionHolds .NE ps1a8 = true := allocMetaFlags_lo8_tst sc
      simp only [rb1ac, ht, ↓reduceIte, bv64_add_off]; rfl)
    (htaken := by
      dsimp only [condBrTaken?]
      have ht : ConditionHolds .NE ps1a8 = true := allocMetaFlags_lo8_tst sc
      simp only [rb1ac, ht]) (hcont := ?_)
  -- +0x32c: ldrh w1, [x22, #0x20]
  let rb330 : MachineRegs := { rb1ac with x1 := ((allocMetaFlags sc).truncate 16).zeroExtend 64 }
  refine step_atom_read hcode_mi hmode (off := 0x32c) (dq := .full) (rb := rb1ac)
    (hoff_bound := mi_bound) (inst := .ldr .W32 .H16 false .x1 (.Offset .x22 0x20#64))
    (hsp := rfl) (ea := metaAddr + 0x20#64) (width := 2)
    (had := by eff_eval_gpr; simp only [rb1ac, rb1a8, rb1a4, rbCallUl, rb1a0, rb31c])
    (bs := leBytes16 ((allocMetaFlags sc).truncate 16)) (hlen := rfl)
    (nextPc := mi + 0x330#64) (rb' := rb330)
    (hfin := by
      eff_eval_gpr
      simp only [rb330, allocMetaFlags_lo16_word, bv64_zext32_of_u16, bv64_add_off]; rfl)
    (effs := [.memRead (metaAddr + 0x20#64) 2])
    (heff := by eff_eval_gpr; simp only [rb1ac, rb1a8, rb1a4, rbCallUl, rb1a0, rb31c])
    (hfocus := by
      dsimp only [H]; unfold allocMetaOwn allocMetaOwn2
      rw [ptsToU64_split_u16 (metaAddr + 0x20#64) .full (allocMetaFlags sc)]; sep_perm)
    (hrepack := by
      dsimp only [H]; unfold allocMetaOwn allocMetaOwn2
      rw [ptsToU64_split_u16 (metaAddr + 0x20#64) .full (allocMetaFlags sc)]; sep_perm)
    (hcont := ?_)
  -- +0x330..+0x334: adrp/add x0, malloc_size_classesAtom
  let r330 : RelocSite := { offset := 0x330, kind := .adrpHi21, target := .atom malloc_size_classesAtom.id 0, addend := 0 }
  refine cps_atom_adrpAdd hcode_mi hmode (off := 0x330) (rdBits := 0#32) (r1 := r330) (rb := rb330)
    (hpair := fast_relaxableAdrpAddAt) (hcont := ?_)
  have hrb338_eq :
      rb330.writeReg64 (Reg.fromZRBits ((0#32 : BitVec 32).setWidth 5))
        (pl.resolveTarget r330.target r330.addend) =
      { rb330 with x0 := roSc } := by
    simp only [r330, roSc, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      show Reg.fromZRBits ((0#32 : BitVec 32).setWidth 5) = .x0 by decide,
      MachineRegs.writeReg64, eff_writeGpr_0]
  rw [hrb338_eq]
  let rb338 : MachineRegs := { rb330 with x0 := roSc }
  -- +0x338: ubfx x1, x1, #6, #6
  let rb33c : MachineRegs := { rb338 with x1 := BitVec.ofNat 64 sc.val }
  refine cps_atom_pure hcode_mi hmode (off := 0x338) (rb := rb338)
    (hoff_bound := mi_bound) (hnone := rfl) (inst := .bitfield .W64 .UBFM .x1 .x1 6 11) (hdec := fast_decode)
    (nextPc := mi + 0x33c#64) (rb' := rb33c)
    (heval := by
      eff_eval_gpr
      have hx : evalBitfield .W64 .UBFM (((allocMetaFlags sc).truncate 16).zeroExtend 64)
          (((allocMetaFlags sc).truncate 16).zeroExtend 64) 6 11 = BitVec.ofNat 64 sc.val := by
        rw [evalBitfield_ubfx64_6_6, allocMetaFlags_sc_extract sc]
      simp only [rb33c, rb338, rb330, hx, bv64_add_off]; rfl) (hcont := ?_)
  -- +0x33c: ldrh w4, [x0, x1, lsl #1]  (ROData read from malloc_size_classesAtom)
  have hsh_sc : extendVal .W64 (BitVec.ofNat 64 sc.val) .UXTX 1 = BitVec.ofNat 64 (2 * sc.val) := by
    change BitVec.ofNat 64 sc.val <<< 1 = _
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  let rb340 : MachineRegs := { rb33c with x4 := (BitVec.ofNat 16 (Pure.sizeClassUnits sc.val)).zeroExtend 64 }
  refine cps_atom_roRead hcode_mi hro_sc hmode (off := 0x33c) (roOff := 2 * sc.val) (width := 2) (rb := rb33c)
    (hroBytes := rfl) (hroBound := by have := sc.isLt; show 2 * sc.val + 2 ≤ 96; omega)
    (hoff_bound := mi_bound) (hnone := rfl)
    (inst := .ldr .W32 .H16 false .x4 (.RegOffset .x0 .x1 .UXTX 1)) (hdec := fast_decode)
    (hsp := rfl) (ea := roSc + BitVec.ofNat 64 (2 * sc.val))
    (had := by eff_eval_gpr; simp only [rb33c, rb338, hsh_sc])
    (hea := rfl)
    (subBs := leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc.val)))
    (hsub := ro_size_classes_u16 sc)
    (nextPc := mi + 0x340#64) (rb' := rb340)
    (hfin := by
      eff_eval_gpr
      simp only [rb340, decodeMem_u16, bv64_zext32_of_u16, bv64_add_off]; rfl)
    (effs := [.memRead (roSc + BitVec.ofNat 64 (2 * sc.val)) 2])
    (heff := by eff_eval_gpr; simp only [rb33c, rb338, hsh_sc]) (hcont := ?_)
  -- +0x340: ubfiz x4, x4, #4, #16
  let rb344 : MachineRegs := { rb340 with x4 := BitVec.ofNat 64 stride }
  refine cps_atom_pure hcode_mi hmode (off := 0x340) (rb := rb340)
    (hoff_bound := mi_bound) (hnone := rfl) (inst := .bitfield .W64 .UBFM .x4 .x4 60 15) (hdec := fast_decode)
    (nextPc := mi + 0x344#64) (rb' := rb344)
    (heval := by
      eff_eval_gpr
      have hst_eq : stride = 16 * Pure.sizeClassUnits sc.val :=
        (by decide : ∀ s : Fin 48, mallocngStride s = 16 * Pure.sizeClassUnits s.val) sc
      have hu : Pure.sizeClassUnits sc.val < 2 ^ 16 := by omega
      have hub : evalBitfield .W64 .UBFM
          ((BitVec.ofNat 16 (Pure.sizeClassUnits sc.val)).zeroExtend 64)
          ((BitVec.ofNat 16 (Pure.sizeClassUnits sc.val)).zeroExtend 64) 60 15 =
          BitVec.ofNat 64 stride := by
        rw [evalBitfield_ubfiz64_4_16]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits sc.val < 2 ^ 64),
          show (0xffff : Nat) % 2 ^ 64 = 2 ^ 16 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hu,
          Nat.mod_eq_of_lt (by omega : stride < 2 ^ 64)]
        rw [hst_eq]; omega
      simp only [rb344, rb340, hub, bv64_add_off]; rfl) (hcont := ?_)
  -- +0x344: ldr x2, [x22, #0x10]
  let rb348 : MachineRegs := { rb344 with x2 := group }
  refine step_atom_read hcode_mi hmode (off := 0x344) (dq := .full) (rb := rb344)
    (hoff_bound := mi_bound) (inst := .ldr .W64 .X64 false .x2 (.Offset .x22 0x10#64))
    (hsp := rfl) (ea := metaAddr + 0x10#64) (width := 8)
    (had := by eff_eval_gpr; simp only [rb344, rb340, rb33c, rb338, rb330, rb1ac, rb1a8, rb1a4, rbCallUl, rb1a0, rb31c])
    (bs := leBytes64 group) (hlen := rfl)
    (nextPc := mi + 0x348#64) (rb' := rb348)
    (hfin := by eff_eval_gpr; simp only [rb348, decodeMem_u64, bv64_add_off]; rfl)
    (effs := [.memRead (metaAddr + 0x10#64) 8])
    (heff := by eff_eval_gpr; simp only [rb344, rb340, rb33c, rb338, rb330, rb1ac, rb1a8, rb1a4, rbCallUl, rb1a0, rb31c])
    (hfocus := by dsimp only [H]; unfold allocMetaOwn allocMetaOwn2 ptsToU64; sep_perm)
    (hrepack := by dsimp only [H]; unfold allocMetaOwn allocMetaOwn2 ptsToU64; sep_perm)
    (hcont := ?_)
  -- +0x348..+0x364: 8-instruction pure sequence
  let rb368 : MachineRegs := { rb348 with
    x0 := start, x1 := 0#64, x2 := group + 0x10#64,
    x3 := BitVec.ofNat 64 slack, x5 := BitVec.ofNat 64 maxOff, x6 := slotEnd }
  refine cps_atom_pureSeq hcode_mi hmode (off := 0x348) (n := 8) (rb := rb348)
    (insts := [.addSubShift .W64 .SUB .x3 .x4 .x20 .LSL 0,
      .addSubImm .W64 .SUB .x6 .x4 4#12 false,
      .addSubImm .W64 .SUB .x3 .x3 4#12 false,
      .addSubImm .W64 .ADD .x2 .x2 0x10#12 false,
      .logicalImm .W32 .AND .x1 .x19 0x000000ff000000ff#64,
      .bitfield .W64 .UBFM .x5 .x3 4 63,
      .dataProc3 .W64 .MADD .x0 .x4 .x21 .x2,
      .addSubShift .W64 .ADD .x6 .x0 .x6 .LSL 0])
    (hdec := mi_pureSeq) (rb' := rb368)
    (heval := eval_mi_348_364 (mi + 0x348#64) group stride n rb348 hge_st hst_hi rfl rfl rfl hx20 rfl) (hcont := ?_)
  -- +0x368: ldurb w4, [x0, #-3]
  let rb36c : MachineRegs := { rb368 with x4 := tag.zeroExtend 64 }
  refine step_atom_read hcode_mi hmode (off := 0x368) (dq := .full) (rb := rb368)
    (hoff_bound := mi_bound) (inst := .ldr .W32 .B8 false .x4 (.UnscaledOffset .x0 (-3#64)))
    (hsp := rfl) (ea := start - 3#64) (width := 1)
    (had := by eff_eval_gpr; simp only [rb368, bv64_add_neg3])
    (bs := [tag]) (hlen := rfl)
    (nextPc := mi + 0x36c#64) (rb' := rb36c)
    (hfin := by eff_eval_gpr; simp only [rb36c, decodeMem_u8, bv64_zext32_of_u8, bv64_add_off]; rfl)
    (effs := [.memRead (start - 3#64) 1])
    (heff := by eff_eval_gpr; simp only [rb368, bv64_add_neg3])
    (hfocus := by dsimp only [H]; unfold ptsToU8; sep_perm)
    (hrepack := by dsimp only [H]; unfold ptsToU8; sep_perm)
    (hcont := ?_)
  -- +0x36c: cbz w4, 0x37c (not taken since tag ≠ 0)
  have htag64 : tag.zeroExtend 64 ≠ 0#64 := by
    intro h0
    apply htag
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h0
    have ht := tag.isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : tag.toNat < 2 ^ 64)] at this
    exact this
  refine cps_atom_condBr hcode_mi hmode (off := 0x36c) (rb := rb36c)
    (hoff_bound := mi_bound) (hnone := rfl) (inst := .cbz .W32 false .x4 0x10#64) (hdec := fast_decode)
    (nextPc := mi + 0x370#64) (rb' := rb36c) (taken := false)
    (heval := by
      eff_eval_gpr
      have hb : (tag.zeroExtend 64 == 0#64) = false := beq_false_of_ne htag64
      simp only [rb36c, bv64_zext32_of_u8, hb, Bool.false_eq_true, ↓reduceIte, bv64_add_off]; rfl)
    (htaken := by
      dsimp only [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64]
      rw [show rb36c.readGpr 4#5 = tag.zeroExtend 64 from rfl, bv64_zext32_of_u8]
      have hb : (tag.zeroExtend 64 == 0#64) = false := beq_false_of_ne htag64
      simp only [Bool.false_eq_true, ↓reduceIte, hb]) (hcont := ?_)
  -- +0x370: ldurh w1, [x0, #-2]
  let rb374 : MachineRegs := { rb36c with x1 := off.zeroExtend 64 }
  refine step_atom_read hcode_mi hmode (off := 0x370) (dq := .full) (rb := rb36c)
    (hoff_bound := mi_bound) (inst := .ldr .W32 .H16 false .x1 (.UnscaledOffset .x0 (-2#64)))
    (hsp := rfl) (ea := start - 2#64) (width := 2)
    (had := by eff_eval_gpr; simp only [rb36c, rb368, bv64_add_neg2])
    (bs := [off, 0#8]) (hlen := rfl)
    (nextPc := mi + 0x374#64) (rb' := rb374)
    (hfin := by
      eff_eval_gpr
      simp only [rb374, word16OfBytesLE_byte0, bv64_zext32_of_u8, bv64_add_off]; rfl)
    (effs := [.memRead (start - 2#64) 2])
    (heff := by eff_eval_gpr; simp only [rb36c, rb368, bv64_add_neg2])
    (hfocus := by dsimp only [H]; sep_perm)
    (hrepack := by dsimp only [H]; sep_perm)
    (hcont := ?_)
  -- +0x374..+0x378: add w1, w1, #1; and w1, w1, #0xff
  let rb37c : MachineRegs := { rb374 with x1 := (off + 1#8).zeroExtend 64 }
  refine cps_atom_pureSeq hcode_mi hmode (off := 0x374) (n := 2) (rb := rb374)
    (insts := [.addSubImm .W32 .ADD .x1 .x1 1#12 false,
      .logicalImm .W32 .AND .x1 .x1 0x000000ff000000ff#64])
    (hdec := mi_pureSeq) (rb' := rb37c)
    (heval := eval_mi_374_378 (mi + 0x374#64) off rb374 rfl) (hcont := ?_)
  -- +0x37c: ldurb w4, [x0, #-4]
  let rb380 : MachineRegs := { rb37c with x4 := 0#64 }
  refine step_atom_read hcode_mi hmode (off := 0x37c) (dq := .full) (rb := rb37c)
    (hoff_bound := mi_bound) (inst := .ldr .W32 .B8 false .x4 (.UnscaledOffset .x0 (-4#64)))
    (hsp := rfl) (ea := start - 4#64) (width := 1)
    (had := by eff_eval_gpr; simp only [rb37c, rb374, rb36c, rb368, bv64_add_neg4])
    (bs := [0#8]) (hlen := rfl)
    (nextPc := mi + 0x380#64) (rb' := rb380)
    (hfin := by eff_eval_gpr; simp only [rb380, bv64_add_off]; rfl)
    (effs := [.memRead (start - 4#64) 1])
    (heff := by eff_eval_gpr; simp only [rb37c, rb374, rb36c, rb368, bv64_add_neg4])
    (hfocus := by dsimp only [H]; unfold ptsToU8; sep_perm)
    (hrepack := by dsimp only [H]; unfold ptsToU8; sep_perm)
    (hcont := ?_)
  -- +0x380: cbz w4, 0x390 (taken since w4 = 0)
  refine cps_atom_condBr hcode_mi hmode (off := 0x380) (rb := rb380)
    (hoff_bound := mi_bound) (hnone := rfl) (inst := .cbz .W32 false .x4 0x10#64) (hdec := fast_decode)
    (nextPc := mi + 0x390#64) (rb' := rb380) (taken := true)
    (heval := by eff_eval_gpr; simp only [rb380, bv64_add_off]; rfl)
    (htaken := by dsimp only [condBrTaken?, MachineRegs.readReg32, MachineRegs.readReg64]; simp only [rb380]; rfl)
    (hcont := ?_)
  -- +0x390: cmp x5, w1, sxtw
  let ps390 := subPState (BitVec.ofNat 64 maxOff) ((off + 1#8).zeroExtend 64)
  let rb394 : MachineRegs := { rb380 with pstate := ps390 }
  have hext_off1 : extendVal .W64 ((off + 1#8).zeroExtend 64) .SXTW 0 = (off + 1#8).zeroExtend 64 := by
    change (((off + 1#8).zeroExtend 64).truncate 32).signExtend 64 <<< 0 = _
    rw [BitVec.shiftLeft_zero]
    have ht : ((off + 1#8).zeroExtend 64).truncate 32 = BitVec.ofNat 32 (off + 1#8).toNat := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
    rw [ht, bv32_signExtend_ofNat (by have := (off + 1#8).isLt; omega)]
    apply BitVec.eq_of_toNat_eq
    have := (off + 1#8).isLt
    simp [BitVec.toNat_setWidth]
  refine cps_atom_pure hcode_mi hmode (off := 0x390) (rb := rb380)
    (hoff_bound := mi_bound) (hnone := rfl)
    (inst := .addSubExt .W64 .SUBS .xzr .x5 .x1 .SXTW 0) (hdec := fast_decode)
    (nextPc := mi + 0x394#64) (rb' := rb394)
    (heval := by
      eff_eval_gpr
      simp only [rb394, rb380, rb37c, rb374, rb36c, rb368, ps390, hext_off1, bv64_add_off]; rfl) (hcont := ?_)
  -- +0x394: b.hs 0x3c4 (branch on (off + 1#8).toNat ≤ maxOff)
  have hcs390 : ConditionHolds .CS ps390 = decide ((off + 1#8).toNat ≤ maxOff) := by
    dsimp only [ps390]
    rw [condHolds_cs_sub64, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : maxOff < 2 ^ 64),
      Nat.mod_eq_of_lt (by have := (off + 1#8).isLt; omega : (off + 1#8).toNat < 2 ^ 64)]
  by_cases hle : (off + 1#8).toNat ≤ maxOff
  · -- Branch taken: off + 1 ≤ maxOff -> nextAllocOff n off = off + 1#8
    have hnext_eq : nextAllocOff n off = off + 1#8 := by
      unfold nextAllocOff Pure.reduceCyclingOff
      have hle' : (off + 1#8).toNat ≤ (mallocngStride (mallocngSizeClass n) - 4 - n) / 16 := hle
      simp only [hle', ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (off + 1#8).isLt]
    refine cps_atom_condBr hcode_mi hmode (off := 0x394) (rb := rb394)
      (hoff_bound := mi_bound) (hnone := rfl) (inst := .bCond .CS 0x30#64) (hdec := fast_decode)
      (nextPc := mi + 0x3c4#64) (rb' := rb394) (taken := true)
      (heval := by
        eff_eval_gpr
        simp only [rb394, hcs390, hle, decide_true, ↓reduceIte, bv64_add_off]; rfl)
      (htaken := by
        dsimp only [condBrTaken?]
        simp only [rb394, hcs390, hle, decide_true]) (hcont := ?_)
    refine cps_finish_trace
      (ct2 := ct0 ++ miUnlockOffCtDelta pl metaAddr group n off)
      (htr := by
        unfold miUnlockOffCtDelta
        have hle' : (off + 1#8).toNat ≤ (stride - 4 - n) / 16 := hle
        simp only [hle', ↓reduceIte, sc, stride, start, ctxAddr, lockAddr, roSc,
          pcRangeEffects, List.append_assoc, List.cons_append, List.nil_append]) ?_
    have hreg_ok : EnframeOffRegs rb0 rb394 metaAddr group n off := by
      refine ⟨rfl, ?_, rfl, rfl, hx20, rfl, rfl, hx26, hx27, hx28, hsp_in, hsimd⟩
      rw [hnext_eq]
    have he := entails_exists_regs rb394 (Φ := fun rbMid => EnframeOffRegs rb0 rbMid metaAddr group n off) hreg_ok
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (Entails.rfl (P := ctx ∗ allocTrace m (ct0 ++ miUnlockOffCtDelta pl metaAddr group n off) ∗ H)) he) (by sep_perm))
  · -- Branch not taken: maxOff < (off + 1#8).toNat -> cycling bitmask reduction
    have hlt : maxOff < (off + 1#8).toNat := by omega
    have hmax_lt : maxOff < 256 := by have := (off + 1#8).isLt; omega
    have hsl_lt : slack < 4096 := by dsimp only [maxOff] at hmax_lt; omega
    have ⟨hm3_lt, hred_eq⟩ := efMask_eq_reduce (n := n) (off := off) hlt
    refine cps_atom_condBr hcode_mi hmode (off := 0x394) (rb := rb394)
      (hoff_bound := mi_bound) (hnone := rfl) (inst := .bCond .CS 0x30#64) (hdec := fast_decode)
      (nextPc := mi + 0x398#64) (rb' := rb394) (taken := false)
      (heval := by
        eff_eval_gpr
        simp only [rb394, hcs390, hle, decide_false, Bool.false_eq_true, ↓reduceIte, bv64_add_off]; rfl)
      (htaken := by
        dsimp only [condBrTaken?]
        simp only [rb394, hcs390, hle, decide_false]) (hcont := ?_)
    -- +0x398..+0x3a4: 4-instruction bitmask construction
    let rb3a8 : MachineRegs := { rb394 with
      x3 := BitVec.ofNat 64 (efMask3 maxOff slack),
      x7 := (~~~BitVec.ofNat 32 maxOff).zeroExtend 64 }
    refine cps_atom_pureSeq hcode_mi hmode (off := 0x398) (n := 4) (rb := rb394)
      (insts := [.logicalShift .W64 .ORR .x3 .x5 .x3 .LSR 5,
        .logicalShift .W32 .ORN .x7 .xzr .x5 .LSL 0,
        .logicalShift .W64 .ORR .x3 .x3 .x3 .LSR 2,
        .logicalShift .W64 .ORR .x3 .x3 .x3 .LSR 4])
      (hdec := mi_pureSeq) (rb' := rb3a8)
      (heval := eval_mi_398_3a4 (mi + 0x398#64) maxOff slack rb394 hmax_lt hsl_lt rfl rfl) (hcont := ?_)
    -- +0x3a8..+0x3bc: 6-instruction wrap + cmp
    let w8 := (off + 1#8).toNat &&& efMask3 maxOff slack
    let off' := if maxOff < w8 then w8 - maxOff - 1 else w8
    let rb3c0 : MachineRegs := { rb3a8 with
      x1 := BitVec.ofNat 64 off',
      x8 := BitVec.ofNat 64 w8,
      pstate := subPState (BitVec.ofNat 64 maxOff) (BitVec.ofNat 64 off') }
    refine cps_atom_pureSeq hcode_mi hmode (off := 0x3a8) (n := 6) (rb := rb3a8)
      (insts := [.logicalShift .W32 .AND .x8 .x1 .x3 .LSL 0,
        .logicalShift .W32 .AND .x1 .x1 .x3 .LSL 0,
        .addSubShift .W64 .SUBS .xzr .x5 .x1 .LSL 0,
        .addSubShift .W32 .ADD .x1 .x8 .x7 .LSL 0,
        .condSelect .W32 .CSEL .x1 .x1 .x8 .CC,
        .addSubExt .W64 .SUBS .xzr .x5 .x1 .SXTW 0])
      (hdec := mi_pureSeq) (rb' := rb3c0)
      (heval := eval_mi_3a8_3bc (mi + 0x3a8#64) off maxOff slack rb3a8 hmax_lt hm3_lt rfl rfl rfl rfl) (hcont := ?_)
    -- +0x3c0: b.lo 0x384 (not taken since off' = (nextAllocOff n off).toNat ≤ maxOff)
    have hoff'_eq : off' = (nextAllocOff n off).toNat := hred_eq
    have hoff'_le : off' ≤ maxOff := by
      rw [hoff'_eq]
      exact (nextAllocOff_le_maxOff off hlo hhi).1
    have hcc3c0 : ConditionHolds .CC (subPState (BitVec.ofNat 64 maxOff) (BitVec.ofNat 64 off')) = false := by
      rw [condHolds_cc_sub64, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : maxOff < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : off' < 2 ^ 64)]
      exact decide_eq_false (by omega)
    refine cps_atom_condBr hcode_mi hmode (off := 0x3c0) (rb := rb3c0)
      (hoff_bound := mi_bound) (hnone := rfl) (inst := .bCond .CC (-0x3c#64)) (hdec := fast_decode)
      (nextPc := mi + 0x3c4#64) (rb' := rb3c0) (taken := false)
      (heval := by
        eff_eval_gpr
        simp only [rb3c0, hcc3c0, Bool.false_eq_true, ↓reduceIte, bv64_add_off]; rfl)
      (htaken := by
        dsimp only [condBrTaken?]
        simp only [rb3c0, hcc3c0]) (hcont := ?_)
    refine cps_finish_trace
      (ct2 := ct0 ++ miUnlockOffCtDelta pl metaAddr group n off)
      (htr := by
        unfold miUnlockOffCtDelta
        have hle' : ¬((off + 1#8).toNat ≤ (stride - 4 - n) / 16) := hle
        simp only [hle', ↓reduceIte, sc, stride, start, ctxAddr, lockAddr, roSc,
          pcRangeEffects, List.append_assoc, List.cons_append, List.nil_append]) ?_
    have hreg_ok : EnframeOffRegs rb0 rb3c0 metaAddr group n off := by
      refine ⟨rfl, ?_, rfl, rfl, hx20, rfl, rfl, hx26, hx27, hx28, hsp_in, hsimd⟩
      change BitVec.ofNat 64 off' = (nextAllocOff n off).zeroExtend 64
      rw [hoff'_eq]
      apply BitVec.eq_of_toNat_eq
      have hlt8 := (nextAllocOff n off).isLt
      simp [BitVec.toNat_setWidth]
    have he := entails_exists_regs rb3c0 (Φ := fun rbMid => EnframeOffRegs rb0 rbMid metaAddr group n off) hreg_ok
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (Entails.rfl (P := ctx ∗ allocTrace m (ct0 ++ miUnlockOffCtDelta pl metaAddr group n off) ∗ H)) he) (by sep_perm))

private theorem allocImplSavedStack_to_ptsToAny (sp : BitVec 64) (rb0 : MachineRegs) :
    allocImplSavedStack sp rb0 ⊢ ptsToAny (sp - 0x50#64) 0x50 := by
  let sp1 := sp - 0x50#64
  rw [stack80_split sp1]
  unfold allocImplSavedStack ptsToU64
  dsimp only []
  have h1 : ptsTo sp1 .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ⊢ ptsToAny sp1 16 := by
    have hl : (leBytes64 rb0.x29 ++ leBytes64 rb0.x30).length = 16 := by simp [leBytes64]
    simpa only [hl] using ptsTo_to_ptsToAny sp1 (leBytes64 rb0.x29 ++ leBytes64 rb0.x30)
  have h2 : ptsTo (sp1 + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ⊢ ptsToAny (sp1 + 0x10#64) 16 := by
    have hl : (leBytes64 rb0.x19 ++ leBytes64 rb0.x20).length = 16 := by simp [leBytes64]
    simpa only [hl] using ptsTo_to_ptsToAny (sp1 + 0x10#64) (leBytes64 rb0.x19 ++ leBytes64 rb0.x20)
  have h3 : ptsTo (sp1 + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ⊢ ptsToAny (sp1 + 0x20#64) 16 := by
    have hl : (leBytes64 rb0.x21 ++ leBytes64 rb0.x22).length = 16 := by simp [leBytes64]
    simpa only [hl] using ptsTo_to_ptsToAny (sp1 + 0x20#64) (leBytes64 rb0.x21 ++ leBytes64 rb0.x22)
  have h4 : ptsTo (sp1 + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ⊢ ptsToAny (sp1 + 0x30#64) 16 := by
    have hl : (leBytes64 rb0.x23 ++ leBytes64 rb0.x24).length = 16 := by simp [leBytes64]
    simpa only [hl] using ptsTo_to_ptsToAny (sp1 + 0x30#64) (leBytes64 rb0.x23 ++ leBytes64 rb0.x24)
  have h5 : ptsTo (sp1 + 0x40#64) .full (leBytes64 rb0.x25) ⊢ ptsToAny (sp1 + 0x40#64) 8 := by
    have hl : (leBytes64 rb0.x25).length = 8 := by simp [leBytes64]
    simpa only [hl] using ptsTo_to_ptsToAny (sp1 + 0x40#64) (leBytes64 rb0.x25)
  exact sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3 (sepConj_mono h4 (sepConj_mono h5 Entails.rfl))))

private def EnframePart1Regs (rb0 rb : MachineRegs) (group : BitVec 64) (n : Nat)
    (off : BitVec 8) : Prop :=
  let sc := mallocngSizeClass n
  rb.x0 = allocRawPtr group n off ∧
  rb.x2 = group + 0x10#64 ∧
  rb.x6 = allocSlotEnd group sc ∧
  rb.x20 = BitVec.ofNat 64 n ∧
  rb.x23 = 1#64 ∧
  rb.x26 = rb0.x26 ∧
  rb.x27 = rb0.x27 ∧
  rb.x28 = rb0.x28 ∧
  rb.sp = rb0.sp - 0x50#64 ∧
  rb.simd = rb0.simd

private def miEnframePart1CtDelta (pl : LinkPlacement)
    (metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) : List Effect :=
  let mi := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
  let sc := mallocngSizeClass n
  let start := allocSlotStart group sc
  let offB := nextAllocOff n off
  let rawPtr := allocRawPtr group n off
  if offB = 0#8 then
    [.pc (mi + 0x3c4#64), .branch true]
  else
    [.pc (mi + 0x3c4#64), .branch false,
     .pc (mi + 0x3c8#64), .pc (mi + 0x3cc#64),
     .pc (mi + 0x3d0#64), .memWrite (start - 3#64) 1,
     .pc (mi + 0x3d4#64), .memWrite (start - 2#64) 2,
     .pc (mi + 0x3d8#64),
     .pc (mi + 0x3dc#64), .memWrite (rawPtr - 4#64) 1,
     .pc (mi + 0x3e0#64), .memRead (metaAddr + 0x10#64) 8,
     .pc (mi + 0x3e4#64)]

private theorem enframe_part1_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {n : Nat} {off tag : BitVec 8}
    {rb0 rbIn : MachineRegs} {ct0 : List Effect}
    (hcode_mi : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048)
    (hregs : EnframeOffRegs rb0 rbIn metaAddr group n off) :
    let sc := mallocngSizeClass n
    let stride := mallocngStride sc
    let start := allocSlotStart group sc
    let offB := nextAllocOff n off
    let off' := offB.toNat
    let rawPtr := allocRawPtr group n off
    let mi := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
    ReachesEffAt onExit (mi + 0x3c4#64)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗
        allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
        ptsToU8 (start - 4#64) .full 0#8 ∗
        ptsToU8 (start - 3#64) .full tag ∗
        ptsTo (start - 2#64) .full [off, 0#8] ∗
        ptsToAny start (stride - 4) ∗ F)
      (mi + 0x3e8#64)
      (ctx ∗ allocTrace m (ct0 ++ miEnframePart1CtDelta pl metaAddr group n off) ∗
        allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
        (if off' = 0 then emp
         else
           ptsToU8 (start - 4#64) .full 0#8 ∗
           ptsToU8 (start - 3#64) .full 0xe0#8 ∗
           ptsTo (start - 2#64) .full [offB, 0#8] ∗
           ptsToAny start (16 * off' - 4)) ∗
        ptsToU8 (rawPtr - 4#64) .full 0#8 ∗
        ptsToAny (rawPtr - 3#64) 1 ∗
        ptsToAny (rawPtr - 2#64) 2 ∗
        ptsToAny rawPtr (stride - 4 - 16 * off') ∗ F ∗
        (∃ₛ rbOut, ⌜EnframePart1Regs rb0 rbOut group n off⌝ ∗ regsOwn rbOut)) := by
  intro sc stride start offB off' rawPtr mi
  have ⟨hx0, hx1, hx2, hx6, hx20, hx22, hx23, hx26, hx27, hx28, hsp_in, hsimd⟩ := hregs
  have hsc1 : 1 ≤ sc.val := mallocngSizeClass_ge1 hlo hhi
  have ⟨hst_lo, hst_hi, _, _, _⟩ := mallocngStride_bounds sc hsc1
  have hge_st : n + 4 ≤ stride := mallocngSizeClass_stride_ge hhi
  have ⟨hoff_le_max, _⟩ := nextAllocOff_le_maxOff off hlo hhi
  have hle_off : 16 * off' ≤ stride - 4 := by
    have : off' ≤ (stride - 4 - n) / 16 := hoff_le_max
    omega
  by_cases hoff0 : offB = 0#8
  · -- offB = 0#8: cbz w1, 0x3e8 taken!
    have hoff'_zero : off' = 0 := by dsimp only [off']; rw [hoff0]; rfl
    have hraw_eq : rawPtr = start := by
      dsimp only [rawPtr, allocRawPtr, start, sc]
      change allocSlotStart group sc + BitVec.ofNat 64 (16 * off') = allocSlotStart group sc
      rw [hoff'_zero]; simp
    have hx1_0 : rbIn.x1 = 0#64 := by
      rw [hx1, show nextAllocOff n off = 0#8 from hoff0]; rfl
    refine cps_atom_condBr hcode_mi hmode (off := 0x3c4) (rb := rbIn)
      (hoff_bound := mi_bound) (hnone := rfl) (inst := .cbz .W32 false .x1 0x24#64) (hdec := fast_decode)
      (nextPc := mi + 0x3e8#64) (rb' := rbIn) (taken := true)
      (heval := by
        eff_eval_gpr
        have hcond : (BitVec.zeroExtend 64 (BitVec.truncate 32 rbIn.x1) == 0#64) = true := by
          rw [hx1_0]; rfl
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, bv64_add_off]; rfl)
      (htaken := by
        dsimp only [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64]
        have hr1 : rbIn.readGpr 1#5 = offB.zeroExtend 64 := hx1
        rw [hr1, hoff0]; rfl) (hcont := ?_)
    refine cps_finish_trace
      (ct2 := ct0 ++ miEnframePart1CtDelta pl metaAddr group n off)
      (htr := by
        unfold miEnframePart1CtDelta
        have h0 : nextAllocOff n off = 0#8 := hoff0
        simp only [h0, ↓reduceIte]) ?_
    have hreg_ok : EnframePart1Regs rb0 rbIn group n off :=
      ⟨by rw [hx0]; exact hraw_eq.symm, hx2, hx6, hx20, hx23, hx26, hx27, hx28, hsp_in, hsimd⟩
    have he := entails_exists_regs rbIn (Φ := fun r => EnframePart1Regs rb0 r group n off) hreg_ok
    have htag_any : ptsToU8 (start - 3#64) .full tag ⊢ ptsToAny (start - 3#64) 1 := by
      unfold ptsToU8; exact ptsTo_to_ptsToAny (start - 3#64) [tag]
    have hoff_any : ptsTo (start - 2#64) .full [off, 0#8] ⊢ ptsToAny (start - 2#64) 2 :=
      ptsTo_to_ptsToAny (start - 2#64) [off, 0#8]
    simp only [hoff'_zero, ↓reduceIte, Nat.mul_zero, Nat.sub_zero, hraw_eq]
    refine Entails.trans (by sep_perm :
      (ctx ∗ allocTrace m (ct0 ++ miEnframePart1CtDelta pl metaAddr group n off) ∗ regsOwn rbIn ∗
        allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
        ptsToU8 (start - 4#64) .full 0#8 ∗ ptsToU8 (start - 3#64) .full tag ∗
        ptsTo (start - 2#64) .full [off, 0#8] ∗ ptsToAny start (stride - 4) ∗ F) ⊢
      ((ctx ∗ allocTrace m (ct0 ++ miEnframePart1CtDelta pl metaAddr group n off) ∗
        allocMetaOwn arenaBase metaAddr group sc 4#32 ∗ ptsToU8 (start - 4#64) .full 0#8 ∗
        ptsToAny start (stride - 4) ∗ F) ∗
       (ptsToU8 (start - 3#64) .full tag ∗ ptsTo (start - 2#64) .full [off, 0#8] ∗ regsOwn rbIn))) ?_
    refine Entails.trans
      (sepConj_mono Entails.rfl (sepConj_mono htag_any (sepConj_mono hoff_any he))) ?_
    sep_perm
  · -- offB ≠ 0#8: cbz w1, 0x3e8 not taken!
    have hoff'_pos : 0 < off' := by
      rcases Nat.eq_zero_or_pos off' with h0 | hpos
      · exact absurd (BitVec.eq_of_toNat_eq h0) hoff0
      · exact hpos
    have hoff'_nz : off' ≠ 0 := by omega
    have hoff64_nz : offB.zeroExtend 64 ≠ 0#64 := by
      intro h0
      apply hoff0
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h0
      have hlt := offB.isLt
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : offB.toNat < 2 ^ 64)] at this
      exact this
    have hx1_nz : rbIn.x1 = offB.zeroExtend 64 := hx1
    refine cps_atom_condBr hcode_mi hmode (off := 0x3c4) (rb := rbIn)
      (hoff_bound := mi_bound) (hnone := rfl) (inst := .cbz .W32 false .x1 0x24#64) (hdec := fast_decode)
      (nextPc := mi + 0x3c8#64) (rb' := rbIn) (taken := false)
      (heval := by
        eff_eval_gpr
        have hcond : (BitVec.zeroExtend 64 (BitVec.truncate 32 rbIn.x1) == 0#64) = false := by
          rw [hx1_nz, bv64_zext32_of_u8]; exact beq_false_of_ne hoff64_nz
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, bv64_add_off]; rfl)
      (htaken := by
        dsimp only [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64]
        have hr1 : rbIn.readGpr 1#5 = offB.zeroExtend 64 := hx1
        rw [hr1, bv64_zext32_of_u8]
        have hb : (offB.zeroExtend 64 == 0#64) = false := beq_false_of_ne hoff64_nz
        simp only [Bool.false_eq_true, ↓reduceIte, hb]) (hcont := ?_)
    -- +0x3c8..+0x3cc: lsl w2, w1, #4; mov w3, #-0x20
    let rb3d0 : MachineRegs := { rbIn with x2 := BitVec.ofNat 64 (16 * off'), x3 := 0xffffffe0#64 }
    refine cps_atom_pureSeq hcode_mi hmode (off := 0x3c8) (n := 2) (rb := rbIn)
      (insts := [.bitfield .W32 .UBFM .x2 .x1 28 27, .moveWide .W32 .MOVN .x3 0x001f#16 0])
      (hdec := mi_pureSeq) (rb' := rb3d0)
      (heval := eval_mi_3c8_3cc (mi + 0x3c8#64) offB rbIn hx1) (hcont := ?_)
    -- +0x3d0: sturb w3, [x0, #-3]  (writes 0xe0#8 to start - 3)
    refine step_atom_write hcode_mi hmode (off := 0x3d0) (rb := rb3d0)
      (hoff_bound := mi_bound) (inst := .str .B8 .x3 (.UnscaledOffset .x0 (-3#64)))
      (hsp := rfl) (ea := start - 3#64) (oldBs := [tag]) (newBs := [0xe0#8])
      (hlen := rfl) (nextPc := mi + 0x3d4#64) (rb' := rb3d0)
      (heval := by
        eff_eval_gpr
        simp only [rb3d0, hx0, bv64_add_neg3, bv64_add_off]; rfl)
      (effs := [.memWrite (start - 3#64) 1])
      (heff := by eff_eval_gpr; simp only [rb3d0, hx0, bv64_add_neg3]; rfl)
      (hfocus := by unfold ptsToU8; sep_perm)
      (hrepack := Entails.rfl) (hcont := ?_)
    -- +0x3d4: sturh w1, [x0, #-2]  (writes [offB, 0#8] to start - 2)
    refine step_atom_write hcode_mi hmode (off := 0x3d4) (rb := rb3d0)
      (hoff_bound := mi_bound) (inst := .str .H16 .x1 (.UnscaledOffset .x0 (-2#64)))
      (hsp := rfl) (ea := start - 2#64) (oldBs := [off, 0#8]) (newBs := [offB, 0#8])
      (hlen := rfl) (nextPc := mi + 0x3d8#64) (rb' := rb3d0)
      (heval := by
        eff_eval_gpr
        simp only [rb3d0, hx0, hx1, bv64_add_neg2, encodeMem_u16_byte, bv64_add_off]; rfl)
      (effs := [.memWrite (start - 2#64) 2])
      (heff := by eff_eval_gpr; simp only [rb3d0, hx0, bv64_add_neg2]; rfl)
      (hfocus := by sep_perm) (hrepack := Entails.rfl) (hcont := ?_)
    -- +0x3d8: add x0, x0, w2, sxtw  (x0 := rawPtr)
    have hext_off : extendVal .W64 (BitVec.ofNat 64 (16 * off')) .SXTW 0 = BitVec.ofNat 64 (16 * off') := by
      change ((BitVec.ofNat 64 (16 * off')).truncate 32).signExtend 64 <<< 0 = _
      have hlt : 16 * off' < 2 ^ 31 := by have := offB.isLt; omega
      rw [BitVec.shiftLeft_zero, bv64_extract32_ofNat (by omega), bv32_signExtend_ofNat hlt]
    let rb3dc : MachineRegs := { rb3d0 with x0 := rawPtr }
    refine cps_atom_pure hcode_mi hmode (off := 0x3d8) (rb := rb3d0)
      (hoff_bound := mi_bound) (hnone := rfl)
      (inst := .addSubExt .W64 .ADD .x0 .x0 .x2 .SXTW 0) (hdec := fast_decode)
      (nextPc := mi + 0x3dc#64) (rb' := rb3dc)
      (heval := by
        eff_eval_gpr
        simp only [rb3dc, rb3d0, hx0, hext_off, bv64_add_off]; rfl) (hcont := ?_)
    -- Carve ptsToAny start (stride - 4) around rawPtr - 4 .. rawPtr
    rw [allocSlot_carve_pre (start := start) (stride := stride) (off' := off') hoff'_pos hle_off hst_hi]
    -- +0x3dc: sturb wzr, [x0, #-4]  (writes 0#8 to rawPtr - 4)
    refine step_atom_writeAny hcode_mi hmode (off := 0x3dc) (n := 1) (rb := rb3dc)
      (hoff_bound := mi_bound) (inst := .str .B8 .xzr (.UnscaledOffset .x0 (-4#64)))
      (hsp := rfl) (ea := rawPtr - 4#64) (newBs := [0#8]) (hlen := rfl)
      (nextPc := mi + 0x3e0#64) (rb' := rb3dc)
      (heval := by eff_eval_gpr; simp only [rb3dc, bv64_add_neg4, bv64_add_off]; rfl)
      (effs := [.memWrite (rawPtr - 4#64) 1])
      (heff := by eff_eval_gpr; simp only [rb3dc, bv64_add_neg4])
      (hfocus := by dsimp only [rawPtr, allocRawPtr, start, sc, off', offB]; sep_perm)
      (hrepack := Entails.rfl) (hcont := ?_)
    -- +0x3e0: ldr x2, [x22, #0x10]  (x2 := group)
    let rb3e4 : MachineRegs := { rb3dc with x2 := group }
    refine step_atom_read hcode_mi hmode (off := 0x3e0) (dq := .full) (rb := rb3dc)
      (hoff_bound := mi_bound) (inst := .ldr .W64 .X64 false .x2 (.Offset .x22 0x10#64))
      (hsp := rfl) (ea := metaAddr + 0x10#64) (width := 8)
      (had := by eff_eval_gpr; simp only [rb3dc, rb3d0, hx22])
      (bs := leBytes64 group) (hlen := rfl)
      (nextPc := mi + 0x3e4#64) (rb' := rb3e4)
      (hfin := by eff_eval_gpr; simp only [rb3e4, decodeMem_u64, bv64_add_off]; rfl)
      (effs := [.memRead (metaAddr + 0x10#64) 8])
      (heff := by eff_eval_gpr; simp only [rb3dc, rb3d0, hx22])
      (hfocus := by unfold allocMetaOwn allocMetaOwn2 ptsToU64; sep_perm)
      (hrepack := by unfold allocMetaOwn allocMetaOwn2 ptsToU64; sep_perm) (hcont := ?_)
    -- +0x3e4: add x2, x2, #0x10  (x2 := group + 0x10#64)
    let rb3e8 : MachineRegs := { rb3e4 with x2 := group + 0x10#64 }
    refine cps_atom_pure hcode_mi hmode (off := 0x3e4) (rb := rb3e4)
      (hoff_bound := mi_bound) (hnone := rfl)
      (inst := .addSubImm .W64 .ADD .x2 .x2 0x10#12 false) (hdec := fast_decode)
      (nextPc := mi + 0x3e8#64) (rb' := rb3e8)
      (heval := by
        eff_eval_gpr
        simp only [rb3e8, rb3e4, show BitVec.zeroExtend 64 0x10#12 = 0x10#64 from rfl, bv64_add_off]; rfl)
      (hcont := ?_)
    refine cps_finish_trace
      (ct2 := ct0 ++ miEnframePart1CtDelta pl metaAddr group n off)
      (htr := by
        unfold miEnframePart1CtDelta
        have hnz : nextAllocOff n off ≠ 0#8 := hoff0
        simp only [hnz, ↓reduceIte, sc, start, rawPtr, pcRangeEffects,
          List.append_assoc, List.cons_append, List.nil_append]) ?_
    have hreg_ok : EnframePart1Regs rb0 rb3e8 group n off :=
      ⟨rfl, rfl, hx6, hx20, hx23, hx26, hx27, hx28, hsp_in, hsimd⟩
    have he := entails_exists_regs rb3e8 (Φ := fun r => EnframePart1Regs rb0 r group n off) hreg_ok
    simp only [hoff'_nz, ↓reduceIte]
    unfold ptsToU8
    dsimp only [rawPtr, allocRawPtr, start, sc, off', offB, stride]
    let P1 : SepProp :=
      ctx ∗ allocTrace m (ct0 ++ miEnframePart1CtDelta pl metaAddr group n off) ∗
      allocMetaOwn arenaBase metaAddr group (mallocngSizeClass n) 4#32 ∗
      ptsTo (allocSlotStart group (mallocngSizeClass n) - 4#64) .full [0#8] ∗
      ptsTo (allocSlotStart group (mallocngSizeClass n) - 3#64) .full [0xe0#8] ∗
      ptsTo (allocSlotStart group (mallocngSizeClass n) - 2#64) .full [nextAllocOff n off, 0#8] ∗
      ptsToAny (allocSlotStart group (mallocngSizeClass n)) (16 * (nextAllocOff n off).toNat - 4) ∗
      ptsTo (allocSlotStart group (mallocngSizeClass n) + BitVec.ofNat 64 (16 * (nextAllocOff n off).toNat) - 4#64) .full [0#8] ∗
      ptsToAny (allocSlotStart group (mallocngSizeClass n) + BitVec.ofNat 64 (16 * (nextAllocOff n off).toNat) - 3#64) 1 ∗
      ptsToAny (allocSlotStart group (mallocngSizeClass n) + BitVec.ofNat 64 (16 * (nextAllocOff n off).toNat) - 2#64) 2 ∗
      ptsToAny (allocSlotStart group (mallocngSizeClass n) + BitVec.ofNat 64 (16 * (nextAllocOff n off).toNat))
        (mallocngStride (mallocngSizeClass n) - 4 - 16 * (nextAllocOff n off).toNat) ∗ F
    exact Entails.trans (by dsimp only [P1]; sep_perm)
      (Entails.trans (sepConj_mono (Entails.rfl (P := P1)) he) (by dsimp only [P1]; sep_perm))

private def EnframePart2aRegs (rb0 rb : MachineRegs) (group : BitVec 64) (n : Nat)
    (off : BitVec 8) : Prop :=
  let sc := mallocngSizeClass n
  let rem := allocRem n off
  rb.x0 = allocRawPtr group n off ∧
  rb.x6 = allocSlotEnd group sc ∧
  rb.x20 = BitVec.ofNat 64 rem ∧
  rb.pstate = subPState (BitVec.ofNat 32 rem) 4#32 ∧
  rb.x26 = rb0.x26 ∧
  rb.x27 = rb0.x27 ∧
  rb.x28 = rb0.x28 ∧
  rb.sp = rb0.sp - 0x50#64 ∧
  rb.simd = rb0.simd

private def miEnframePart2aCtDelta (pl : LinkPlacement)
    (group : BitVec 64) (n : Nat) (off : BitVec 8) : List Effect :=
  let mi := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
  let rawPtr := allocRawPtr group n off
  pcRangeEffects mi 0x3e8 2 ++
  [.pc (mi + 0x3f0#64), .memWrite (rawPtr - 3#64) 1] ++
  pcRangeEffects mi 0x3f4 2 ++
  [.pc (mi + 0x3fc#64), .memWrite (rawPtr - 2#64) 2,
   .pc (mi + 0x400#64),
   .pc (mi + 0x404#64), .branch false] ++
  pcRangeEffects mi 0x408 2 ++
  [.pc (mi + 0x410#64), .memWrite (rawPtr + BitVec.ofNat 64 n) 1]

private theorem enframe_part2a_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {group : BitVec 64}
    {n : Nat} {off : BitVec 8}
    {rb0 rbIn : MachineRegs} {ct0 : List Effect}
    (hcode_mi : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048) (hn8 : n % 8 = 0)
    (hregs : EnframePart1Regs rb0 rbIn group n off) :
    let sc := mallocngSizeClass n
    let stride := mallocngStride sc
    let off' := (nextAllocOff n off).toNat
    let rawPtr := allocRawPtr group n off
    let rem := allocRem n off
    let mi := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
    ReachesEffAt onExit (mi + 0x3e8#64)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗
        ptsToAny (rawPtr - 3#64) 1 ∗
        ptsToAny (rawPtr - 2#64) 2 ∗
        ptsToAny rawPtr (stride - 4 - 16 * off') ∗ F)
      (mi + 0x414#64)
      (ctx ∗ allocTrace m (ct0 ++ miEnframePart2aCtDelta pl group n off) ∗
        ptsToU8 (rawPtr - 3#64) .full 1#8 ∗
        ptsTo (rawPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 (stride / 16 + off'))) ∗
        ptsToAny rawPtr n ∗
        ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗
        ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 1) ∗ F ∗
        (∃ₛ rbOut, ⌜EnframePart2aRegs rb0 rbOut group n off⌝ ∗ regsOwn rbOut)) := by
  intro sc stride off' rawPtr rem mi
  have ⟨hx0, hx2, hx6, hx20, hx23, hx26, hx27, hx28, hsp_in, hsimd⟩ := hregs
  have hsc1 : 1 ≤ sc.val := mallocngSizeClass_ge1 hlo hhi
  have ⟨hst_lo, hst_hi, hst_mod, _, _⟩ := mallocngStride_bounds sc hsc1
  have hge_st : n + 4 ≤ stride := mallocngSizeClass_stride_ge hhi
  have ⟨hoff_le_max, hoff_lt256⟩ := nextAllocOff_le_maxOff off hlo hhi
  have hle_off : 16 * off' ≤ stride - 4 := by
    have : off' ≤ (stride - 4 - n) / 16 := hoff_le_max
    omega
  have ⟨_, hrem_ge4, _, _, _⟩ := allocRem_props off hlo hhi hn8
  have hrem_hi : rem ≤ stride - 4 := by
    dsimp only [rem, allocRem, stride, sc, off']; omega
  have hbody_eq : stride - 4 - 16 * off' = n + rem := by
    dsimp only [rem, allocRem, stride, sc, off']
    have : off' ≤ (stride - 4 - n) / 16 := hoff_le_max
    omega
  let start := allocSlotStart group sc
  let slotEnd := allocSlotEnd group sc
  -- +0x3e8..+0x3ec: sub x2, x0, x2; and w1, w23, #0xff
  let rb3f0 : MachineRegs := { rbIn with x1 := 1#64, x2 := BitVec.ofNat 64 (stride + 16 * off') }
  refine cps_atom_pureSeq hcode_mi hmode (off := 0x3e8) (n := 2) (rb := rbIn)
    (insts := [.addSubShift .W64 .SUB .x2 .x0 .x2 .LSL 0,
      .logicalImm .W32 .AND .x1 .x23 0x000000ff000000ff#64])
    (hdec := mi_pureSeq) (rb' := rb3f0)
    (heval := eval_mi_3e8_3ec (mi + 0x3e8#64) group stride off' rbIn hx0 hx2 hx23) (hcont := ?_)
  -- +0x3f0: sturb w1, [x0, #-3]  (writes 1#8 to rawPtr - 3)
  refine step_atom_writeAny hcode_mi hmode (off := 0x3f0) (n := 1) (rb := rb3f0)
    (hoff_bound := mi_bound) (inst := .str .B8 .x1 (.UnscaledOffset .x0 (-3#64)))
    (hsp := rfl) (ea := rawPtr - 3#64) (newBs := [1#8]) (hlen := rfl)
    (nextPc := mi + 0x3f4#64) (rb' := rb3f0)
    (heval := by eff_eval_gpr; simp only [rb3f0, hx0, bv64_add_neg3, bv64_add_off]; rfl)
    (effs := [.memWrite (rawPtr - 3#64) 1])
    (heff := by eff_eval_gpr; simp only [rb3f0, hx0, bv64_add_neg3]; rfl)
    (hfocus := by sep_perm) (hrepack := Entails.rfl) (hcont := ?_)
  -- +0x3f4..+0x3f8: sub x3, x6, x0; lsr x2, x2, #4
  let rb3fc : MachineRegs := { rb3f0 with
    x2 := BitVec.ofNat 64 (stride / 16 + off'),
    x3 := BitVec.ofNat 64 (stride - 4 - 16 * off') }
  refine cps_atom_pureSeq hcode_mi hmode (off := 0x3f4) (n := 2) (rb := rb3f0)
    (insts := [.addSubShift .W64 .SUB .x3 .x6 .x0 .LSL 0,
      .bitfield .W64 .UBFM .x2 .x2 4 63])
    (hdec := mi_pureSeq) (rb' := rb3fc)
    (heval := eval_mi_3f4_3f8 (mi + 0x3f4#64) start stride off' rb3f0 hst_mod hle_off hst_hi hx0 rfl hx6)
    (hcont := ?_)
  -- +0x3fc: sturh w2, [x0, #-2]  (writes leBytes16 (stride / 16 + off') to rawPtr - 2)
  have htr16_u : BitVec.truncate 16 (BitVec.ofNat 64 (stride / 16 + off')) =
      BitVec.ofNat 16 (stride / 16 + off') := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : stride / 16 + off' < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : stride / 16 + off' < 2 ^ 16)]
  refine step_atom_writeAny hcode_mi hmode (off := 0x3fc) (n := 2) (rb := rb3fc)
    (hoff_bound := mi_bound) (inst := .str .H16 .x2 (.UnscaledOffset .x0 (-2#64)))
    (hsp := rfl) (ea := rawPtr - 2#64) (newBs := leBytes16 (BitVec.ofNat 16 (stride / 16 + off')))
    (hlen := rfl) (nextPc := mi + 0x400#64) (rb' := rb3fc)
    (heval := by
      eff_eval_gpr
      simp only [rb3fc, rb3f0, hx0, bv64_add_neg2, htr16_u, bv64_add_off]; rfl)
    (effs := [.memWrite (rawPtr - 2#64) 2])
    (heff := by eff_eval_gpr; simp only [rb3fc, rb3f0, hx0, bv64_add_neg2]; rfl)
    (hfocus := by sep_perm) (hrepack := Entails.rfl) (hcont := ?_)
  -- +0x400: subs w20, w3, w20  (x20 := rem)
  let ps400 := subPState (BitVec.ofNat 32 (stride - 4 - 16 * off')) (BitVec.ofNat 32 n)
  let rb404 : MachineRegs := { rb3fc with x20 := BitVec.ofNat 64 rem, pstate := ps400 }
  refine cps_atom_pure hcode_mi hmode (off := 0x400) (rb := rb3fc)
    (hoff_bound := mi_bound) (hnone := rfl)
    (inst := .addSubShift .W32 .SUBS .x20 .x3 .x20 .LSL 0) (hdec := fast_decode)
    (nextPc := mi + 0x404#64) (rb' := rb404)
    (heval := by
      eff_eval_gpr
      have htr3 : (BitVec.ofNat 64 (stride - 4 - 16 * off')).truncate 32 =
          BitVec.ofNat 32 (stride - 4 - 16 * off') := bv64_extract32_ofNat (by omega)
      have htr20 : (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := bv64_extract32_ofNat (by omega)
      have hsub : BitVec.zeroExtend 64 (BitVec.ofNat 32 (stride - 4 - 16 * off') - BitVec.ofNat 32 n) =
          BitVec.ofNat 64 rem := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
        simp [BitVec.toNat_ofNat]; omega
      simp only [rb404, rb3fc, rb3f0, ps400, hx20, bv_trunc32_zext64, htr3, htr20, hsub,
        bv64_zext32_ofNat (by omega : rem < 2 ^ 32), bv64_add_off]; rfl) (hcont := ?_)
  -- +0x404: b.eq 0x428 (not taken since rem ≥ 4)
  have heq400 : ConditionHolds .EQ ps400 = false := by
    dsimp only [ps400]
    rw [condHolds_eq_sub32, decide_eq_false_iff_not]
    intro heq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : stride - 4 - 16 * off' < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)] at this
    omega
  refine cps_atom_condBr hcode_mi hmode (off := 0x404) (rb := rb404)
    (hoff_bound := mi_bound) (hnone := rfl) (inst := .bCond .EQ 0x24#64) (hdec := fast_decode)
    (nextPc := mi + 0x408#64) (rb' := rb404) (taken := false)
    (heval := by
      eff_eval_gpr
      simp only [rb404, heq400, Bool.false_eq_true, ↓reduceIte, bv64_add_off]; rfl)
    (htaken := by dsimp only [condBrTaken?]; simp only [rb404, heq400]) (hcont := ?_)
  -- +0x408..+0x40c: neg w1, w20; cmp w20, #4
  let ps40c := subPState (BitVec.ofNat 32 rem) 4#32
  let rb410 : MachineRegs := { rb404 with
    x1 := (0#32 - BitVec.ofNat 32 rem).zeroExtend 64, pstate := ps40c }
  refine cps_atom_pureSeq hcode_mi hmode (off := 0x408) (n := 2) (rb := rb404)
    (insts := [.addSubShift .W32 .SUB .x1 .xzr .x20 .LSL 0,
      .addSubImm .W32 .SUBS .xzr .x20 4#12 false])
    (hdec := mi_pureSeq) (rb' := rb410)
    (heval := eval_mi_408_40c (mi + 0x408#64) rem rb404 (by omega) rfl) (hcont := ?_)
  -- Carve ptsToAny rawPtr (stride - 4 - 16 * off') into n + 1 + (rem - 1)
  rw [allocSlot_carve_body (rawPtr := rawPtr) (bodyLen := stride - 4 - 16 * off') hhi hrem_ge4 hbody_eq (by omega)]
  -- +0x410: strb wzr, [x6, w1, sxtw]  (EA = slotEnd - rem = rawPtr + n)
  have h410_ea : allocSlotEnd group (mallocngSizeClass n) +
      extendVal .W64 ((0#32 - BitVec.ofNat 32 rem).zeroExtend 64) .SXTW 0 =
      rawPtr + BitVec.ofNat 64 n := by
    have hext : extendVal .W64 ((0#32 - BitVec.ofNat 32 rem).zeroExtend 64) .SXTW 0 = -BitVec.ofNat 64 rem := by
      change (((0#32 - BitVec.ofNat 32 rem).zeroExtend 64).truncate 32).signExtend 64 <<< 0 = _
      rw [BitVec.shiftLeft_zero, bv_trunc32_zext64]
      exact neg32_signExtend64 (by omega) (by omega)
    rw [hext]
    have hse : allocSlotEnd group (mallocngSizeClass n) =
        start + (BitVec.ofNat 64 (16 * off') + BitVec.ofNat 64 n + BitVec.ofNat 64 rem) := by
      dsimp only [allocSlotEnd, start, sc]
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 1; congr 1; omega
    rw [hse, bv64_add3_neg_cancel]
    rfl
  refine step_atom_writeAny hcode_mi hmode (off := 0x410) (n := 1) (rb := rb410)
    (hoff_bound := mi_bound) (inst := .str .B8 .xzr (.RegOffset .x6 .x1 .SXTW 0))
    (hsp := rfl) (ea := rawPtr + BitVec.ofNat 64 n) (newBs := [0#8]) (hlen := rfl)
    (nextPc := mi + 0x414#64) (rb' := rb410)
    (heval := by eff_eval_gpr; simp only [rb410, rb404, rb3fc, rb3f0, hx6, h410_ea, bv64_add_off]; rfl)
    (effs := [.memWrite (rawPtr + BitVec.ofNat 64 n) 1])
    (heff := by eff_eval_gpr; simp only [rb410, rb404, rb3fc, rb3f0, hx6, h410_ea])
    (hfocus := by sep_perm) (hrepack := Entails.rfl) (hcont := ?_)
  refine cps_finish_trace
    (ct2 := ct0 ++ miEnframePart2aCtDelta pl group n off)
    (htr := by
      unfold miEnframePart2aCtDelta
      simp only [rawPtr, pcRangeEffects, List.append_assoc, List.cons_append, List.nil_append]) ?_
  have hreg_ok : EnframePart2aRegs rb0 rb410 group n off :=
    ⟨hx0, hx6, rfl, rfl, hx26, hx27, hx28, hsp_in, hsimd⟩
  have he := entails_exists_regs rb410 (Φ := fun r => EnframePart2aRegs rb0 r group n off) hreg_ok
  unfold ptsToU8
  dsimp only [rem]
  let P2a : SepProp :=
    ctx ∗ allocTrace m (ct0 ++ miEnframePart2aCtDelta pl group n off) ∗
    ptsTo (rawPtr - 3#64) .full [1#8] ∗
    ptsTo (rawPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 (stride / 16 + off'))) ∗
    ptsToAny rawPtr n ∗
    ptsTo (rawPtr + BitVec.ofNat 64 n) .full [0#8] ∗
    ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (allocRem n off - 1) ∗ F
  exact Entails.trans (by dsimp only [P2a]; sep_perm)
    (Entails.trans (sepConj_mono (Entails.rfl (P := P2a)) he) (by dsimp only [P2a]; sep_perm))

private def miEnframeEpilogueCtDelta (pl : LinkPlacement)
    (group : BitVec 64) (n : Nat) (off : BitVec 8) (sp : BitVec 64) : List Effect :=
  let mi := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
  let rawPtr := allocRawPtr group n off
  let sp1 := sp - 0x50#64
  pcRangeEffects mi 0x428 2 ++
  [.pc (mi + 0x430#64), .memWrite (rawPtr - 3#64) 1,
   .pc (mi + 0x434#64), .memRead (sp1 + 0x10#64) 8, .memRead (sp1 + 0x18#64) 8,
   .pc (mi + 0x438#64), .memRead (sp1 + 0x20#64) 8, .memRead (sp1 + 0x28#64) 8,
   .pc (mi + 0x43c#64), .memRead (sp1 + 0x30#64) 8, .memRead (sp1 + 0x38#64) 8,
   .pc (mi + 0x440#64), .memRead (sp1 + 0x40#64) 8,
   .pc (mi + 0x444#64), .memRead sp1 8, .memRead (sp1 + 8#64) 8,
   .pc (mi + 0x448#64)]

private theorem enframe_epilogue_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {group : BitVec 64}
    {n : Nat} {off hi : BitVec 8}
    {rb0 rbIn : MachineRegs} {ct0 : List Effect}
    (hcode_mi : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hhi_val : hi = 0x80#8 ∨ hi = 0xa0#8)
    (hx0 : rbIn.x0 = allocRawPtr group n off)
    (hx1 : rbIn.x1 = 1#64)
    (hx4 : rbIn.x4 = hi.zeroExtend 64)
    (hx26 : rbIn.x26 = rb0.x26) (hx27 : rbIn.x27 = rb0.x27) (hx28 : rbIn.x28 = rb0.x28)
    (hsp_in : rbIn.sp = rb0.sp - 0x50#64) (hsimd : rbIn.simd = rb0.simd) :
    let rawPtr := allocRawPtr group n off
    let mi := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
    ReachesEffAt onExit (mi + 0x428#64)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗
        ptsToU8 (rawPtr - 3#64) .full 1#8 ∗
        allocImplSavedStack rb0.sp rb0 ∗ F)
      rb0.x30
      (ctx ∗ allocTrace m (ct0 ++ miEnframeEpilogueCtDelta pl group n off rb0.sp) ∗
        ptsToU8 (rawPtr - 3#64) .full (hi + 1#8) ∗
        ptsToAny (rb0.sp - 0x50#64) 0x50 ∗ F ∗
        (∃ₛ rbOut, ⌜GprMaskEq calleeSavedGprMask rb0 rbOut ∧
          rbOut.x0 = rawPtr ∧ rbOut.sp = rb0.sp ∧ rbOut.x30 = rb0.x30 ∧
          rbOut.simd = rb0.simd⌝ ∗ regsOwn rbOut)) := by
  intro rawPtr mi
  let sp1 := rb0.sp - 0x50#64
  have hsp1_chk : ((sp1 &&& 15#64) == 0#64) = true :=
    checkSP_aligned_sp sp1 (mod16_sub_aligned hsp (by decide : 0x50 % 16 = 0))
  -- +0x428..+0x42c: and w1, w1, #0x1f; add w1, w4, w1
  let rb430 : MachineRegs := { rbIn with x1 := ((hi.zeroExtend 32) + 1#32).zeroExtend 64 }
  refine cps_atom_pureSeq hcode_mi hmode (off := 0x428) (n := 2) (rb := rbIn)
    (insts := [.logicalImm .W32 .AND .x1 .x1 0x0000001f0000001f#64,
      .addSubShift .W32 .ADD .x1 .x4 .x1 .LSL 0])
    (hdec := mi_pureSeq) (rb' := rb430)
    (heval := eval_mi_428_42c (mi + 0x428#64) hi rbIn hx1 hx4) (hcont := ?_)
  -- +0x430: sturb w1, [x0, #-3]  (writes hi + 1#8)
  have htr_tag : BitVec.truncate 8 (((hi.zeroExtend 32) + 1#32).zeroExtend 64) = hi + 1#8 := by
    rcases hhi_val with rfl | rfl <;> decide
  refine step_atom_write hcode_mi hmode (off := 0x430) (rb := rb430)
    (hoff_bound := mi_bound) (inst := .str .B8 .x1 (.UnscaledOffset .x0 (-3#64)))
    (hsp := rfl) (ea := rawPtr - 3#64) (oldBs := [1#8]) (newBs := [hi + 1#8])
    (hlen := rfl) (nextPc := mi + 0x434#64) (rb' := rb430)
    (heval := by
      eff_eval_gpr
      simp only [rb430, hx0, bv64_add_neg3, htr_tag, bv64_add_off]; rfl)
    (effs := [.memWrite (rawPtr - 3#64) 1])
    (heff := by eff_eval_gpr; simp only [rb430, hx0, bv64_add_neg3]; rfl)
    (hfocus := by unfold ptsToU8; sep_perm) (hrepack := Entails.rfl) (hcont := ?_)
  -- +0x434: ldp x19, x20, [sp, #0x10]
  refine step_ldp_sp_offset hcode_mi hmode (off := 0x434) (spVal := sp1) (eaOff := 0x10#64)
    (v1 := rb0.x19) (v2 := rb0.x20) (rt1 := .x19) (rt2 := .x20) (rb := rb430)
    (hoff_bound := mi_bound) (hnone := rfl) (hdec := fast_decode) (hrb_sp := hsp_in) (hsp_chk := hsp1_chk)
    (hfocus := by unfold allocImplSavedStack; dsimp only [sp1]; sep_perm)
    (hrepack := by unfold allocImplSavedStack; dsimp only [sp1]; sep_perm) (hcont := ?_)
  let rb438 : MachineRegs := { rb430 with x19 := rb0.x19, x20 := rb0.x20 }
  have hrb438 : (rb430.writeReg64 .x19 rb0.x19).writeReg64 .x20 rb0.x20 = rb438 := rfl
  rw [hrb438]
  -- +0x438: ldp x21, x22, [sp, #0x20]
  refine step_ldp_sp_offset hcode_mi hmode (off := 0x438) (spVal := sp1) (eaOff := 0x20#64)
    (v1 := rb0.x21) (v2 := rb0.x22) (rt1 := .x21) (rt2 := .x22) (rb := rb438)
    (hoff_bound := mi_bound) (hnone := rfl) (hdec := fast_decode) (hrb_sp := hsp_in) (hsp_chk := hsp1_chk)
    (hfocus := by unfold allocImplSavedStack; dsimp only [sp1]; sep_perm)
    (hrepack := by unfold allocImplSavedStack; dsimp only [sp1]; sep_perm) (hcont := ?_)
  let rb43c : MachineRegs := { rb438 with x21 := rb0.x21, x22 := rb0.x22 }
  have hrb43c : (rb438.writeReg64 .x21 rb0.x21).writeReg64 .x22 rb0.x22 = rb43c := rfl
  rw [hrb43c]
  -- +0x43c: ldp x23, x24, [sp, #0x30]
  refine step_ldp_sp_offset hcode_mi hmode (off := 0x43c) (spVal := sp1) (eaOff := 0x30#64)
    (v1 := rb0.x23) (v2 := rb0.x24) (rt1 := .x23) (rt2 := .x24) (rb := rb43c)
    (hoff_bound := mi_bound) (hnone := rfl) (hdec := fast_decode) (hrb_sp := hsp_in) (hsp_chk := hsp1_chk)
    (hfocus := by unfold allocImplSavedStack; dsimp only [sp1]; sep_perm)
    (hrepack := by unfold allocImplSavedStack; dsimp only [sp1]; sep_perm) (hcont := ?_)
  let rb440 : MachineRegs := { rb43c with x23 := rb0.x23, x24 := rb0.x24 }
  have hrb440 : (rb43c.writeReg64 .x23 rb0.x23).writeReg64 .x24 rb0.x24 = rb440 := rfl
  rw [hrb440]
  -- +0x440: ldr x25, [sp, #0x40]
  let rb444 : MachineRegs := { rb440 with x25 := rb0.x25 }
  refine step_atom_read hcode_mi hmode (off := 0x440) (dq := .full) (rb := rb440)
    (hoff_bound := mi_bound) (inst := .ldr .W64 .X64 false .x25 (.Offset .sp 0x40#64))
    (hsp := by
      dsimp only [checkMemSPAligned, checkAddrSPAlignedPure, AddrMode.baseReg, checkRegSPAlignedPure,
        MachineRegs.spAligned]
      rw [show rb440.sp = sp1 from hsp_in]; exact hsp1_chk)
    (ea := sp1 + 0x40#64) (width := 8)
    (had := by eff_eval_gpr; rw [show rb440.sp = sp1 from hsp_in])
    (bs := leBytes64 rb0.x25) (hlen := rfl)
    (nextPc := mi + 0x444#64) (rb' := rb444)
    (hfin := by eff_eval_gpr; simp only [rb444, decodeMem_u64, bv64_add_off]; rfl)
    (effs := [.memRead (sp1 + 0x40#64) 8])
    (heff := by eff_eval_gpr; rw [show rb440.sp = sp1 from hsp_in])
    (hfocus := by unfold allocImplSavedStack ptsToU64; dsimp only [sp1]; sep_perm)
    (hrepack := by unfold allocImplSavedStack ptsToU64; dsimp only [sp1]; sep_perm) (hcont := ?_)
  -- +0x444: ldp x29, x30, [sp], #0x50
  refine step_ldp_sp_post hcode_mi hmode (off := 0x444) (spVal := sp1) (inc := 0x50#64)
    (v1 := rb0.x29) (v2 := rb0.x30) (rb := rb444)
    (hoff_bound := mi_bound) (hnone := rfl) (hdec := fast_decode) (hrb_sp := hsp_in) (hsp_chk := hsp1_chk)
    (hfocus := by unfold allocImplSavedStack; dsimp only [sp1]; sep_perm)
    (hrepack := by unfold allocImplSavedStack; dsimp only [sp1]; sep_perm) (hcont := ?_)
  have hsp_back : sp1 + 0x50#64 = rb0.sp := by
    dsimp only [sp1]; rw [BitVec.sub_add_cancel]
  let rbOut : MachineRegs := { rb444 with x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp }
  rw [hsp_back]
  -- +0x448: ret
  refine cps_atom_ret hcode_mi hmode (off := 0x448) (rb := rbOut)
    (hoff_bound := mi_bound) (hnone := rfl) (hdec := fast_decode) (hcont := ?_)
  refine cps_finish_trace
    (ct2 := ct0 ++ miEnframeEpilogueCtDelta pl group n off rb0.sp)
    (htr := by
      unfold miEnframeEpilogueCtDelta
      have ha1 : sp1 + 0x10#64 + 8#64 = sp1 + 0x18#64 := by rw [BitVec.add_assoc]; rfl
      have ha2 : sp1 + 0x20#64 + 8#64 = sp1 + 0x28#64 := by rw [BitVec.add_assoc]; rfl
      have ha3 : sp1 + 0x30#64 + 8#64 = sp1 + 0x38#64 := by rw [BitVec.add_assoc]; rfl
      simp only [rawPtr, sp1, ha1, ha2, ha3, pcRangeEffects,
        List.append_assoc, List.cons_append, List.nil_append]) ?_
  have hcallee : GprMaskEq calleeSavedGprMask rb0 rbOut :=
    gprMaskEq_callee_of_eq rfl rfl rfl rfl rfl rfl rfl hx26 hx27 hx28 rfl rfl rfl
  have hpost_reg : GprMaskEq calleeSavedGprMask rb0 rbOut ∧
      rbOut.x0 = rawPtr ∧ rbOut.sp = rb0.sp ∧ rbOut.x30 = rb0.x30 ∧ rbOut.simd = rb0.simd :=
    ⟨hcallee, hx0, rfl, rfl, hsimd⟩
  have he := entails_exists_regs rbOut
    (Φ := fun r => GprMaskEq calleeSavedGprMask rb0 r ∧
      r.x0 = rawPtr ∧ r.sp = rb0.sp ∧ r.x30 = rb0.x30 ∧ r.simd = rb0.simd) hpost_reg
  have hstk := allocImplSavedStack_to_ptsToAny rb0.sp rb0
  unfold ptsToU8
  refine Entails.trans (by sep_perm :
    (ctx ∗ allocTrace m (ct0 ++ miEnframeEpilogueCtDelta pl group n off rb0.sp) ∗ regsOwn rbOut ∗
      ptsTo (rawPtr - 3#64) .full [hi + 1#8] ∗ allocImplSavedStack rb0.sp rb0 ∗ F) ⊢
    ((ctx ∗ allocTrace m (ct0 ++ miEnframeEpilogueCtDelta pl group n off rb0.sp) ∗
      ptsTo (rawPtr - 3#64) .full [hi + 1#8] ∗ F) ∗ (allocImplSavedStack rb0.sp rb0 ∗ regsOwn rbOut))) ?_
  exact Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hstk he)) (by sep_perm)

private def miEnframePart2bCtDelta (pl : LinkPlacement)
    (group : BitVec 64) (n : Nat) (off : BitVec 8) (sp : BitVec 64) : List Effect :=
  let mi := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
  let sc := mallocngSizeClass n
  let slotEnd := allocSlotEnd group sc
  let rawPtr := allocRawPtr group n off
  let rem := allocRem n off
  (if rem = 4 then
     [.pc (mi + 0x414#64), .branch true,
      .pc (mi + 0x44c#64), .memRead (rawPtr - 3#64) 1,
      .pc (mi + 0x450#64), .pc (mi + 0x454#64)]
   else
     [.pc (mi + 0x414#64), .branch false,
      .pc (mi + 0x418#64), .memWrite (slotEnd - 5#64) 1,
      .pc (mi + 0x41c#64),
      .pc (mi + 0x420#64), .memWrite (slotEnd - 4#64) 4,
      .pc (mi + 0x424#64), .memRead (rawPtr - 3#64) 1]) ++
  miEnframeEpilogueCtDelta pl group n off sp

private theorem enframe_part2b_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {group : BitVec 64}
    {n : Nat} {off : BitVec 8}
    {rb0 rbIn : MachineRegs} {ct0 : List Effect}
    (hcode_mi : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048) (hn8 : n % 8 = 0)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hregs : EnframePart2aRegs rb0 rbIn group n off) :
    let sc := mallocngSizeClass n
    let slotEnd := allocSlotEnd group sc
    let rawPtr := allocRawPtr group n off
    let rem := allocRem n off
    let tag := allocHdrTag n off
    let mi := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
    ReachesEffAt onExit (mi + 0x414#64)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗
        ptsToU8 (rawPtr - 3#64) .full 1#8 ∗
        ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 1) ∗
        allocImplSavedStack rb0.sp rb0 ∗ F)
      rb0.x30
      (ctx ∗ allocTrace m (ct0 ++ miEnframePart2bCtDelta pl group n off rb0.sp) ∗
        ptsToU8 (rawPtr - 3#64) .full tag ∗
        (if rem = 4 then
           ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) 3
         else
           ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 6) ∗
           ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
           ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 rem)) ∗
        ptsToAny (rb0.sp - 0x50#64) 0x50 ∗ F ∗
        (∃ₛ rbOut, ⌜GprMaskEq calleeSavedGprMask rb0 rbOut ∧
          rbOut.x0 = rawPtr ∧ rbOut.sp = rb0.sp ∧ rbOut.x30 = rb0.x30 ∧
          rbOut.simd = rb0.simd⌝ ∗ regsOwn rbOut)) := by
  intro sc slotEnd rawPtr rem tag mi
  have ⟨hx0, hx6, hx20, hps, hx26, hx27, hx28, hsp_in, hsimd⟩ := hregs
  have hsc1 : 1 ≤ sc.val := mallocngSizeClass_ge1 hlo hhi
  have ⟨_, hst_hi, _, _, _⟩ := mallocngStride_bounds sc hsc1
  have ⟨_, _, hrem_cases, hrem_lt_st, _⟩ := allocRem_props off hlo hhi hn8
  have hrem_hi : rem ≤ 131056 := by dsimp only [rem, sc] at *; omega
  have hps' : rbIn.pstate = subPState (BitVec.ofNat 32 rem) 4#32 := hps
  by_cases hrem4 : rem = 4
  · -- Case rem = 4: b.le 0x44c taken!
    have hle4 : ConditionHolds .LE (subPState (BitVec.ofNat 32 rem) 4#32) = true := by
      rw [hrem4]; decide
    refine cps_atom_condBr hcode_mi hmode (off := 0x414) (rb := rbIn)
      (hoff_bound := mi_bound) (hnone := rfl) (inst := .bCond .LE 0x38#64) (hdec := fast_decode)
      (nextPc := mi + 0x44c#64) (rb' := rbIn) (taken := true)
      (heval := by
        eff_eval_gpr
        rw [hps', hle4]
        simp only [↓reduceIte, bv64_add_off]; rfl)
      (htaken := by dsimp only [condBrTaken?]; rw [hps', hle4]) (hcont := ?_)
    -- +0x44c: ldurb w1, [x0, #-3]  (reads 1#8 -> x1 := 1#64)
    let rb450 : MachineRegs := { rbIn with x1 := 1#64 }
    refine step_atom_read hcode_mi hmode (off := 0x44c) (dq := .full) (rb := rbIn)
      (hoff_bound := mi_bound) (inst := .ldr .W32 .B8 false .x1 (.UnscaledOffset .x0 (-3#64)))
      (hsp := rfl) (ea := rawPtr - 3#64) (width := 1)
      (had := by eff_eval_gpr; simp only [hx0, bv64_add_neg3]; rfl)
      (bs := [1#8]) (hlen := rfl)
      (nextPc := mi + 0x450#64) (rb' := rb450)
      (hfin := by eff_eval_gpr; simp only [rb450, bv64_add_off]; rfl)
      (effs := [.memRead (rawPtr - 3#64) 1])
      (heff := by eff_eval_gpr; simp only [hx0, bv64_add_neg3]; rfl)
      (hfocus := by unfold ptsToU8; sep_perm) (hrepack := by unfold ptsToU8; sep_perm)
      (hcont := ?_)
    -- +0x450: ubfiz w4, w20, #5, #3  (x4 := 0x80#8 zeroExtended)
    let rb454 : MachineRegs := { rb450 with x4 := (0x80#8 : BitVec 8).zeroExtend 64 }
    refine cps_atom_pure hcode_mi hmode (off := 0x450) (rb := rb450)
      (hoff_bound := mi_bound) (hnone := rfl) (inst := .bitfield .W32 .UBFM .x4 .x20 27 2) (hdec := fast_decode)
      (nextPc := mi + 0x454#64) (rb' := rb454)
      (heval := by
        eff_eval_gpr
        have hx20_4 : rb450.x20 = 4#64 := by change rbIn.x20 = 4#64; rw [hx20, show allocRem n off = 4 from hrem4]
        have hbf : (evalBitfield .W32 .UBFM (BitVec.zeroExtend 64 (BitVec.truncate 32 rb450.x4))
            (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) 27 2).truncate 32 =
            0x80#32 := by
          have h := evalBitfield_ubfiz32_5_3 (rb450.x4.truncate 32) 4#32
          simpa only [show BitVec.truncate 32 4#64 = 4#32 from rfl,
            show (4#32 &&& 7#32) <<< 5 = 0x80#32 from rfl] using h
        simp only [rb454, hx20_4, hbf, bv64_add_off]; rfl) (hcont := ?_)
    -- +0x454: b 0x428
    refine cps_atom_pure hcode_mi hmode (off := 0x454) (rb := rb454)
      (hoff_bound := mi_bound) (hnone := rfl) (inst := .b (-0x2c#64)) (hdec := fast_decode)
      (nextPc := mi + 0x428#64) (rb' := rb454)
      (heval := by
        eff_eval_gpr
        have hpc : (mi + 0x454#64) + (-0x2c#64) = mi + 0x428#64 := by rw [BitVec.add_assoc]; rfl
        rw [hpc]) (hcont := ?_)
    -- Finish with enframe_epilogue_m_ok (hi := 0x80#8)
    have htag4 : tag = 0x80#8 + 1#8 := by
      dsimp only [tag]; unfold allocHdrTag; simp only [show allocRem n off = 4 from hrem4, ↓reduceIte]; rfl
    have hepi := enframe_epilogue_m_ok (m := m) (onExit := onExit) (ctx := ctx)
      (F := ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) 3 ∗ F)
      (pl := pl) (group := group) (n := n) (off := off) (hi := 0x80#8)
      (rb0 := rb0) (rbIn := rb454)
      (ct0 := ct0 ++ [.pc (mi + 0x414#64), .branch true] ++
        [.pc (mi + 0x44c#64), .memRead (rawPtr - 3#64) 1] ++
        [.pc (mi + 0x450#64)] ++ [.pc (mi + 0x454#64)])
      hcode_mi hmode hsp (Or.inl rfl) hx0 rfl rfl hx26 hx27 hx28 hsp_in hsimd
    have htr_eq :
        (ct0 ++ [.pc (mi + 0x414#64), .branch true] ++
          [.pc (mi + 0x44c#64), .memRead (rawPtr - 3#64) 1] ++
          [.pc (mi + 0x450#64)] ++ [.pc (mi + 0x454#64)]) ++
        miEnframeEpilogueCtDelta pl group n off rb0.sp =
        ct0 ++ miEnframePart2bCtDelta pl group n off rb0.sp := by
      unfold miEnframePart2bCtDelta
      have h4 : allocRem n off = 4 := hrem4
      simp only [h4, ↓reduceIte, mi, rawPtr, List.append_assoc, List.cons_append, List.nil_append]
    rw [htr_eq] at hepi
    refine ReachesEffAt.conseq ?_ hepi ?_
    · simp only [hrem4]; dsimp only [mi]; sep_perm
    · simp only [hrem4, ↓reduceIte, htag4]; sep_perm
  · -- Case rem ≠ 4 -> 12 ≤ rem: b.le 0x44c not taken!
    have hrem12 : 12 ≤ rem := by
      rcases hrem_cases with h4 | h12
      · exact absurd h4 hrem4
      · exact h12
    have hle12 : ConditionHolds .LE (subPState (BitVec.ofNat 32 rem) 4#32) = false :=
      condHolds_le_sub32_pos hrem12 (by omega)
    refine cps_atom_condBr hcode_mi hmode (off := 0x414) (rb := rbIn)
      (hoff_bound := mi_bound) (hnone := rfl) (inst := .bCond .LE 0x38#64) (hdec := fast_decode)
      (nextPc := mi + 0x418#64) (rb' := rbIn) (taken := false)
      (heval := by
        eff_eval_gpr
        rw [hps', hle12]
        simp only [Bool.false_eq_true, ↓reduceIte, bv64_add_off]; rfl)
      (htaken := by dsimp only [condBrTaken?]; rw [hps', hle12]) (hcont := ?_)
    -- Carve ptsToAny (rawPtr + (n + 1)) (rem - 1) into (rem - 6) + 1 (slotEnd - 5) + 4 (slotEnd - 4)
    have hend : rawPtr + BitVec.ofNat 64 n + BitVec.ofNat 64 rem = slotEnd := by
      have ⟨hoff_le_max, _⟩ := nextAllocOff_le_maxOff off hlo hhi
      have hge_st := mallocngSizeClass_stride_ge hhi
      dsimp only [rawPtr, allocRawPtr, slotEnd, allocSlotEnd, rem, allocRem, sc]
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 1; congr 1
      have : (nextAllocOff n off).toNat ≤ (mallocngStride (mallocngSizeClass n) - 4 - n) / 16 := hoff_le_max
      omega
    rw [allocSlot_carve_rem_ge12 hhi hrem12 hrem_hi hend]
    -- +0x418: sturb wzr, [x6, #-5]  (writes 0#8 to slotEnd - 5)
    refine step_atom_writeAny hcode_mi hmode (off := 0x418) (n := 1) (rb := rbIn)
      (hoff_bound := mi_bound) (inst := .str .B8 .xzr (.UnscaledOffset .x6 (-5#64)))
      (hsp := rfl) (ea := slotEnd - 5#64) (newBs := [0#8]) (hlen := rfl)
      (nextPc := mi + 0x41c#64) (rb' := rbIn)
      (heval := by eff_eval_gpr; simp only [hx6, bv64_add_neg5, bv64_add_off]; rfl)
      (effs := [.memWrite (slotEnd - 5#64) 1])
      (heff := by eff_eval_gpr; simp only [hx6, bv64_add_neg5]; rfl)
      (hfocus := by sep_perm) (hrepack := Entails.rfl) (hcont := ?_)
    -- +0x41c: mov w4, #0xa0
    let rb420 : MachineRegs := { rbIn with x4 := (0xa0#8 : BitVec 8).zeroExtend 64 }
    refine cps_atom_pure hcode_mi hmode (off := 0x41c) (rb := rbIn)
      (hoff_bound := mi_bound) (hnone := rfl) (inst := .moveWide .W32 .MOVZ .x4 0xa0#16 0) (hdec := fast_decode)
      (nextPc := mi + 0x420#64) (rb' := rb420)
      (heval := by eff_eval_gpr; simp only [rb420, bv64_add_off]; rfl) (hcont := ?_)
    -- +0x420: stur w20, [x6, #-4]  (writes leBytes32 rem to slotEnd - 4)
    refine step_atom_writeAny hcode_mi hmode (off := 0x420) (n := 4) (rb := rb420)
      (hoff_bound := mi_bound) (inst := .str .W32 .x20 (.UnscaledOffset .x6 (-4#64)))
      (hsp := rfl) (ea := slotEnd - 4#64) (newBs := leBytes32 (BitVec.ofNat 32 rem)) (hlen := rfl)
      (nextPc := mi + 0x424#64) (rb' := rb420)
      (heval := by
        eff_eval_gpr
        have htr_rem : (BitVec.ofNat 64 (allocRem n off)).truncate 32 = BitVec.ofNat 32 rem :=
          bv64_extract32_ofNat (by omega : rem < 2 ^ 32)
        simp only [rb420, hx6, hx20, bv64_add_neg4, htr_rem, bv64_add_off]; rfl)
      (effs := [.memWrite (slotEnd - 4#64) 4])
      (heff := by eff_eval_gpr; simp only [rb420, hx6, bv64_add_neg4]; rfl)
      (hfocus := by sep_perm) (hrepack := Entails.rfl) (hcont := ?_)
    -- +0x424: ldurb w1, [x0, #-3]  (reads 1#8 -> x1 := 1#64)
    let rb428 : MachineRegs := { rb420 with x1 := 1#64 }
    refine step_atom_read hcode_mi hmode (off := 0x424) (dq := .full) (rb := rb420)
      (hoff_bound := mi_bound) (inst := .ldr .W32 .B8 false .x1 (.UnscaledOffset .x0 (-3#64)))
      (hsp := rfl) (ea := rawPtr - 3#64) (width := 1)
      (had := by eff_eval_gpr; simp only [rb420, hx0, bv64_add_neg3]; rfl)
      (bs := [1#8]) (hlen := rfl)
      (nextPc := mi + 0x428#64) (rb' := rb428)
      (hfin := by eff_eval_gpr; simp only [rb428, bv64_add_off]; rfl)
      (effs := [.memRead (rawPtr - 3#64) 1])
      (heff := by eff_eval_gpr; simp only [rb420, hx0, bv64_add_neg3]; rfl)
      (hfocus := by unfold ptsToU8; sep_perm) (hrepack := by unfold ptsToU8; sep_perm)
      (hcont := ?_)
    -- Finish with enframe_epilogue_m_ok (hi := 0xa0#8)
    have htag12 : tag = 0xa0#8 + 1#8 := by
      dsimp only [tag]; unfold allocHdrTag; simp only [show allocRem n off ≠ 4 from hrem4, ↓reduceIte]; rfl
    let F12 : SepProp :=
      ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 6) ∗
      ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
      ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 rem) ∗ F
    have hepi := enframe_epilogue_m_ok (m := m) (onExit := onExit) (ctx := ctx) (F := F12)
      (pl := pl) (group := group) (n := n) (off := off) (hi := 0xa0#8)
      (rb0 := rb0) (rbIn := rb428)
      (ct0 := ct0 ++ [.pc (mi + 0x414#64), .branch false] ++
        [.pc (mi + 0x418#64), .memWrite (slotEnd - 5#64) 1] ++
        [.pc (mi + 0x41c#64)] ++
        [.pc (mi + 0x420#64), .memWrite (slotEnd - 4#64) 4] ++
        [.pc (mi + 0x424#64), .memRead (rawPtr - 3#64) 1])
      hcode_mi hmode hsp (Or.inr rfl) hx0 rfl rfl hx26 hx27 hx28 hsp_in hsimd
    have htr_eq :
        (ct0 ++ [.pc (mi + 0x414#64), .branch false] ++
          [.pc (mi + 0x418#64), .memWrite (slotEnd - 5#64) 1] ++
          [.pc (mi + 0x41c#64)] ++
          [.pc (mi + 0x420#64), .memWrite (slotEnd - 4#64) 4] ++
          [.pc (mi + 0x424#64), .memRead (rawPtr - 3#64) 1]) ++
        miEnframeEpilogueCtDelta pl group n off rb0.sp =
        ct0 ++ miEnframePart2bCtDelta pl group n off rb0.sp := by
      unfold miEnframePart2bCtDelta
      have h4 : allocRem n off ≠ 4 := hrem4
      simp only [h4, ↓reduceIte, mi, sc, slotEnd, rawPtr, List.append_assoc, List.cons_append, List.nil_append]
    rw [htr_eq] at hepi
    refine ReachesEffAt.conseq ?_ hepi ?_
    · dsimp only [F12, mi]; unfold ptsToU8 ptsToU32; sep_perm
    · simp only [hrem4, ↓reduceIte, htag12]; dsimp only [F12]; sep_perm

/-- Mode-polymorphic post-excl proof for `__libc_malloc_impl` (`+0x300` → `__unlock` →
    inlined `enframe` → `ret`), covering all cycling-offset, header, and footer branches. -/
public theorem libcMallocImpl_postExcl_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {n cap : Nat} {off : BitVec 8} {dq : Dfrac}
    {rb0 rbIn : MachineRegs} {ct0 : List Effect}
    (hpl : MallocngCtPlacement pl)
    (hcode_mi : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hcode_ul : ctx ⊢ CodeAtomLoaded unlockAtom pl)
    (hro_sc : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048) (hn8 : n % 8 = 0)
    (hsp : rb0.sp.toNat % 16 = 0) (hcap : 0x50 ≤ cap) (hcap_sp : cap ≤ rb0.sp.toNat)
    (hregs : AllocPostSlotRegs pl rb0 rbIn metaAddr n) :
    let sc := mallocngSizeClass n
    let rawPtr := allocRawPtr group n off
    let mi := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
    ReachesEffAt onExit (mi + 0x300#64)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗
        allocEnvExclMid pl arenaBase metaAddr group sc off dq ∗
        allocImplSavedStack rb0.sp rb0 ∗
        StackAny (rb0.sp - 0x50#64) (cap - 0x50) ∗ F)
      rb0.x30
      (ctx ∗ allocTrace m (ct0 ++ libcMallocImplPostExclCtDelta pl metaAddr group n off rb0.sp) ∗
        ptsToAny rawPtr n ∗
        allocHeldOwn pl arenaBase metaAddr group sc off n rawPtr dq ∗
        StackAny rb0.sp cap ∗ F ∗
        (∃ₛ rbOut, ⌜GprMaskEq calleeSavedGprMask rb0 rbOut ∧
          rbOut.x0 = rawPtr ∧ rbOut.sp = rb0.sp ∧ rbOut.x30 = rb0.x30 ∧
          rbOut.simd = rb0.simd⌝ ∗ regsOwn rbOut)) := by
  intro sc rawPtr mi
  let stride := mallocngStride sc
  let start := allocSlotStart group sc
  let slotEnd := allocSlotEnd group sc
  let offB := nextAllocOff n off
  let off' := offB.toNat
  let rem := allocRem n off
  let tagHdr := allocHdrTag n off
  -- Unpack `⌜AllocArenaValid ...⌝` and `∃ tag, ⌜tag ≠ 0#8⌝ ∗ ptsToU8 (start - 3) .full tag` from `allocEnvExclMid`
  unfold allocEnvExclMid
  dsimp only []
  refine ReachesEffAt.conseq (by sep_perm :
    (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗
      (⌜AllocArenaValid arenaBase metaAddr group sc⌝ ∗
       allocGlobalsOwn pl metaAddr sc dq ∗
       allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
       ptsToU8 (start - 4#64) .full 0#8 ∗
       (∃ₛ tag : BitVec 8, ⌜tag ≠ 0#8⌝ ∗ ptsToU8 (start - 3#64) .full tag) ∗
       ptsTo (start - 2#64) .full [off, 0#8] ∗
       ptsToAny start (stride - 4) ∗
       ptsToU8 slotEnd .full 0#8) ∗
      allocImplSavedStack rb0.sp rb0 ∗
      StackAny (rb0.sp - 0x50#64) (cap - 0x50) ∗ F) ⊢
    (⌜AllocArenaValid arenaBase metaAddr group sc⌝ ∗
      ((∃ₛ tag : BitVec 8, ⌜tag ≠ 0#8⌝ ∗ ptsToU8 (start - 3#64) .full tag) ∗
        (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗
         allocGlobalsOwn pl metaAddr sc dq ∗
         allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
         ptsToU8 (start - 4#64) .full 0#8 ∗
         ptsTo (start - 2#64) .full [off, 0#8] ∗
         ptsToAny start (stride - 4) ∗
         ptsToU8 slotEnd .full 0#8 ∗
         allocImplSavedStack rb0.sp rb0 ∗
         StackAny (rb0.sp - 0x50#64) (cap - 0x50) ∗ F)))) ?_ Entails.rfl
  refine ReachesEffAt.pure_left fun hva => ?_
  rw [sepExists_sepConj_left]
  refine ReachesEffAt.exists_left fun tag => ?_
  refine ReachesEffAt.conseq (by sep_perm :
    ((⌜tag ≠ 0#8⌝ ∗ ptsToU8 (start - 3#64) .full tag) ∗
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗
       allocGlobalsOwn pl metaAddr sc dq ∗
       allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
       ptsToU8 (start - 4#64) .full 0#8 ∗
       ptsTo (start - 2#64) .full [off, 0#8] ∗
       ptsToAny start (stride - 4) ∗
       ptsToU8 slotEnd .full 0#8 ∗
       allocImplSavedStack rb0.sp rb0 ∗
       StackAny (rb0.sp - 0x50#64) (cap - 0x50) ∗ F)) ⊢
    (⌜tag ≠ 0#8⌝ ∗
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbIn ∗
       allocGlobalsOwn pl metaAddr sc dq ∗
       allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
       ptsToU8 (start - 4#64) .full 0#8 ∗
       ptsToU8 (start - 3#64) .full tag ∗
       ptsTo (start - 2#64) .full [off, 0#8] ∗
       (ptsToAny start (stride - 4) ∗ ptsToU8 slotEnd .full 0#8 ∗
        allocImplSavedStack rb0.sp rb0 ∗
        StackAny (rb0.sp - 0x50#64) (cap - 0x50) ∗ F)))) ?_ Entails.rfl
  refine ReachesEffAt.pure_left fun htag => ?_
  -- Stage 1: +0x300 .. +0x3c4 (`__unlock` + cycling offset reduction)
  let F1 : SepProp :=
    ptsToAny start (stride - 4) ∗ ptsToU8 slotEnd .full 0#8 ∗
    allocImplSavedStack rb0.sp rb0 ∗ StackAny (rb0.sp - 0x50#64) (cap - 0x50) ∗ F
  let F2 : SepProp :=
    allocGlobalsOwn pl metaAddr sc dq ∗ ptsToU8 slotEnd .full 0#8 ∗
    allocImplSavedStack rb0.sp rb0 ∗ StackAny (rb0.sp - 0x50#64) (cap - 0x50) ∗ F
  have h1 := libcMallocImpl_unlock_and_off_m_ok (m := m) (onExit := onExit) (ctx := ctx) (F := F1)
    (pl := pl) (arenaBase := arenaBase) (metaAddr := metaAddr) (group := group)
    (n := n) (off := off) (tag := tag) (dq := dq) (rb0 := rb0) (rbIn := rbIn) (ct0 := ct0)
    hcode_mi hcode_ul hro_sc hmode hpl hlo hhi hn8 htag hregs
  refine h1.bind ?_
  refine ReachesEffAt.conseq (by dsimp only [F1, F2, start, stride, sc]; sep_perm :
    _ ⊢ ctx ∗ allocTrace m (ct0 ++ miUnlockOffCtDelta pl metaAddr group n off) ∗
      (allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
        ptsToU8 (start - 4#64) .full 0#8 ∗
        ptsToU8 (start - 3#64) .full tag ∗
        ptsTo (start - 2#64) .full [off, 0#8] ∗
        ptsToAny start (stride - 4) ∗ F2) ∗
      (∃ₛ rbMid, ⌜EnframeOffRegs rb0 rbMid metaAddr group n off⌝ ∗ regsOwn rbMid)) ?_ Entails.rfl
  refine cps_unpack_regs_tail fun rb1 hregs1 => ?_
  -- Stage 2: +0x3c4 .. +0x3e8 (`enframe_part1`)
  let PreOff : SepProp :=
    if off' = 0 then emp
    else
      ptsToU8 (start - 4#64) .full 0#8 ∗
      ptsToU8 (start - 3#64) .full 0xe0#8 ∗
      ptsTo (start - 2#64) .full [offB, 0#8] ∗
      ptsToAny start (16 * off' - 4)
  let F3 : SepProp :=
    allocGlobalsOwn pl metaAddr sc dq ∗
    allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
    PreOff ∗
    ptsToU8 (rawPtr - 4#64) .full 0#8 ∗
    ptsToU8 slotEnd .full 0#8 ∗
    allocImplSavedStack rb0.sp rb0 ∗ StackAny (rb0.sp - 0x50#64) (cap - 0x50) ∗ F
  let ct1 := ct0 ++ miUnlockOffCtDelta pl metaAddr group n off
  have h2 := enframe_part1_m_ok (m := m) (onExit := onExit) (ctx := ctx) (F := F2)
    (pl := pl) (arenaBase := arenaBase) (metaAddr := metaAddr) (group := group)
    (n := n) (off := off) (tag := tag) (rb0 := rb0) (rbIn := rb1) (ct0 := ct1)
    hcode_mi hmode hlo hhi hregs1
  refine h2.bind ?_
  refine ReachesEffAt.conseq
    (by dsimp only [F2, F3, PreOff, start, stride, sc, off', offB, rawPtr]; sep_perm :
      _ ⊢ ctx ∗ allocTrace m (ct1 ++ miEnframePart1CtDelta pl metaAddr group n off) ∗
        (ptsToAny (rawPtr - 3#64) 1 ∗
          ptsToAny (rawPtr - 2#64) 2 ∗
          ptsToAny rawPtr (stride - 4 - 16 * off') ∗ F3) ∗
        (∃ₛ rbOut, ⌜EnframePart1Regs rb0 rbOut group n off⌝ ∗ regsOwn rbOut)) ?_ Entails.rfl
  refine cps_unpack_regs_tail fun rb2 hregs2 => ?_
  -- Stage 3: +0x3e8 .. +0x414 (`enframe_part2a`)
  let F4 : SepProp :=
    allocGlobalsOwn pl metaAddr sc dq ∗
    allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
    PreOff ∗
    ptsToU8 (rawPtr - 4#64) .full 0#8 ∗
    ptsTo (rawPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 (stride / 16 + off'))) ∗
    ptsToAny rawPtr n ∗
    ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗
    ptsToU8 slotEnd .full 0#8 ∗
    StackAny (rb0.sp - 0x50#64) (cap - 0x50) ∗ F
  let ct2 := ct1 ++ miEnframePart1CtDelta pl metaAddr group n off
  have h3 := enframe_part2a_m_ok (m := m) (onExit := onExit) (ctx := ctx) (F := F3)
    (pl := pl) (group := group) (n := n) (off := off) (rb0 := rb0) (rbIn := rb2) (ct0 := ct2)
    hcode_mi hmode hlo hhi hn8 hregs2
  refine h3.bind ?_
  refine ReachesEffAt.conseq (by dsimp only [F3, F4, rem, sc, stride, off', offB, rawPtr]; sep_perm :
    _ ⊢ ctx ∗ allocTrace m (ct2 ++ miEnframePart2aCtDelta pl group n off) ∗
      (ptsToU8 (rawPtr - 3#64) .full 1#8 ∗
        ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 1) ∗
        allocImplSavedStack rb0.sp rb0 ∗ F4) ∗
      (∃ₛ rbOut, ⌜EnframePart2aRegs rb0 rbOut group n off⌝ ∗ regsOwn rbOut)) ?_ Entails.rfl
  refine cps_unpack_regs_tail fun rb3 hregs3 => ?_
  -- Stage 4: +0x414 .. rb0.x30 (`enframe_part2b` + epilogue)
  let ct3 := ct2 ++ miEnframePart2aCtDelta pl group n off
  have h4 := enframe_part2b_m_ok (m := m) (onExit := onExit) (ctx := ctx) (F := F4)
    (pl := pl) (group := group) (n := n) (off := off) (rb0 := rb0) (rbIn := rb3) (ct0 := ct3)
    hcode_mi hmode hlo hhi hn8 hsp hregs3
  have htr_total :
      ct3 ++ miEnframePart2bCtDelta pl group n off rb0.sp =
      ct0 ++ libcMallocImplPostExclCtDelta pl metaAddr group n off rb0.sp := by
    dsimp only [ct3, ct2, ct1]
    unfold miUnlockOffCtDelta miEnframePart1CtDelta miEnframePart2aCtDelta miEnframePart2bCtDelta
      miEnframeEpilogueCtDelta libcMallocImplPostExclCtDelta
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [htr_total] at h4
  refine ReachesEffAt.conseq Entails.rfl h4 ?_
  -- Repack `allocHeldOwn` and rejoin `StackAny rb0.sp cap`
  have hstk_join :
      (StackAny (rb0.sp - 0x50#64) (cap - 0x50) ∗ ptsToAny (rb0.sp - 0x50#64) 0x50) ⊢
      StackAny rb0.sp cap :=
    stackAny_join (sp := rb0.sp) (cap := cap) (frame := 0x50) hcap hcap_sp
  have hpure_held :
      AllocArenaValid arenaBase metaAddr group sc ∧
      sc = mallocngSizeClass n ∧ 16 ≤ n ∧ n ≤ 131048 ∧ n % 8 = 0 ∧
      rawPtr = allocRawPtr group n off :=
    ⟨hva, rfl, hlo, hhi, hn8, rfl⟩
  let Rest : SepProp :=
    ctx ∗ allocTrace m (ct0 ++ libcMallocImplPostExclCtDelta pl metaAddr group n off rb0.sp) ∗
    ptsToAny rawPtr n ∗
    allocGlobalsOwn pl metaAddr sc dq ∗
    allocMetaOwn arenaBase metaAddr group sc 4#32 ∗
    PreOff ∗
    ptsToU8 (rawPtr - 4#64) .full 0#8 ∗
    ptsToU8 (rawPtr - 3#64) .full tagHdr ∗
    ptsTo (rawPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 (stride / 16 + off'))) ∗
    ptsToU8 (rawPtr + BitVec.ofNat 64 n) .full 0#8 ∗
    (if rem = 4 then
       ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) 3
     else
       ptsToAny (rawPtr + BitVec.ofNat 64 (n + 1)) (rem - 6) ∗
       ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
       ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 rem)) ∗
    ptsToU8 slotEnd .full 0#8 ∗ F ∗
    (∃ₛ rbOut, ⌜GprMaskEq calleeSavedGprMask rb0 rbOut ∧
      rbOut.x0 = rawPtr ∧ rbOut.sp = rb0.sp ∧ rbOut.x30 = rb0.x30 ∧
      rbOut.simd = rb0.simd⌝ ∗ regsOwn rbOut)
  refine Entails.trans (by dsimp only [F4, Rest, PreOff, start, slotEnd, stride, sc, off', offB, rawPtr, rem, tagHdr]; sep_perm :
    _ ⊢ Rest ∗ (StackAny (rb0.sp - 0x50#64) (cap - 0x50) ∗ ptsToAny (rb0.sp - 0x50#64) 0x50)) ?_
  refine Entails.trans (sepConj_mono (Entails.rfl (P := Rest)) hstk_join) ?_
  refine Entails.trans (pure_sepConj_intro_left hpure_held Entails.rfl) ?_
  unfold allocHeldOwn
  dsimp only [Rest, PreOff, start, slotEnd, stride, sc, off', offB, rawPtr, rem, tagHdr]
  sep_perm

/-! ## 5. Combined Post-Excl & Mode Specializations (`alloc_slot + 0x1e0` → `rb0.x30`) -/

/-- Combined mode-polymorphic post-excl proof from `alloc_slot + 0x1e0` (immediately after the
    LL/SC commit of `meta.freed_mask = 4`) through `__libc_malloc_impl`'s return to `rb0.x30`. -/
public theorem malloc_postExcl_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {n cap : Nat} {off : BitVec 8} {dq : Dfrac}
    {rb0 rbPost : MachineRegs} {ct0 : List Effect}
    (hpl : MallocngCtPlacement pl)
    (hraw : ctx ⊢ mallocngCtRawCtx pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048) (hn8 : n % 8 = 0)
    (hsp : rb0.sp.toNat % 16 = 0) (hcap : ctMallocStackNeed ≤ cap) (hcap_sp : cap ≤ rb0.sp.toNat)
    (hregs : AllocMallocExclRegs pl rb0 rbPost metaAddr) :
    let sc := mallocngSizeClass n
    let rawPtr := allocRawPtr group n off
    ReachesEffAt onExit (pl.atomAddr alloc_slotAtom.id + 0x1e0#64)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rbPost ∗
        allocEnvWithoutFreedMask pl arenaBase metaAddr group sc off dq ∗
        ptsToU32 (metaAddr + 0x1c#64) .full 4#32 ∗
        AllocMallocExclStack pl rb0.sp rb0 metaAddr n ∗
        StackAny (rb0.sp - 0xb0#64) (cap - ctMallocStackNeed) ∗ F)
      rb0.x30
      (ctx ∗ allocTrace m (ct0 ++ mallocPostExclCtDelta pl metaAddr group n off rb0.sp) ∗
        ptsToAny rawPtr n ∗
        allocHeldOwn pl arenaBase metaAddr group sc off n rawPtr dq ∗
        StackAny rb0.sp cap ∗ F ∗
        (∃ₛ rbOut, ⌜GprMaskEq calleeSavedGprMask rb0 rbOut ∧
          rbOut.x0 = rawPtr ∧ rbOut.sp = rb0.sp ∧ rbOut.x30 = rb0.x30 ∧
          rbOut.simd = rb0.simd⌝ ∗ regsOwn rbOut)) := by
  intro sc rawPtr
  have hcode_mi : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl :=
    Entails.trans hraw (by unfold mallocngCtRawCtx; sep_frame)
  have hcode_as : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl :=
    Entails.trans hraw (by unfold mallocngCtRawCtx; sep_frame)
  have hcode_ul : ctx ⊢ CodeAtomLoaded unlockAtom pl :=
    Entails.trans hraw (by unfold mallocngCtRawCtx; sep_frame)
  have hro_sc : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hraw (by unfold mallocngCtRawCtx; sep_frame)
  have hro_deb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl :=
    Entails.trans hraw (by unfold mallocngCtRawCtx; sep_frame)
  -- Stage 1: `alloc_slot + 0x1e0` → `__libc_malloc_impl + 0x300`
  have has := allocSlot_postExcl_m_ok (m := m) (onExit := onExit) (ctx := ctx)
    (F := StackAny (rb0.sp - 0xb0#64) (cap - ctMallocStackNeed) ∗ F)
    (pl := pl) (arenaBase := arenaBase) (metaAddr := metaAddr) (group := group)
    (n := n) (off := off) (dq := dq) (rb0 := rb0) (rbPost := rbPost) (ct0 := ct0)
    hcode_as hro_deb hmode hsp hregs
  -- Rejoin `alloc_slot`'s 96-byte frame into `StackAny (rb0.sp - 0x50#64) (cap - 0x50)`
  have hsp_sub50 : (rb0.sp - 0x50#64) - 0x60#64 = rb0.sp - 0xb0#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show (-0x50#64 : BitVec 64) + (-0x60#64) = -0xb0#64 from rfl]
  have hcap50 : 0x50 ≤ cap := by unfold ctMallocStackNeed at hcap; omega
  have hcap60 : 0x60 ≤ cap - 0x50 := by unfold ctMallocStackNeed at hcap; omega
  have hcap_rem : (cap - 0x50) - 0x60 = cap - ctMallocStackNeed := by
    unfold ctMallocStackNeed; omega
  have hcap_sp50 : cap - 0x50 ≤ (rb0.sp - 0x50#64).toNat := by
    have hle50 : (0x50#64 : BitVec 64) ≤ rb0.sp := by
      rw [BitVec.le_def]; change 0x50 ≤ rb0.sp.toNat; omega
    rw [BitVec.toNat_sub_of_le hle50]
    change cap - 0x50 ≤ rb0.sp.toNat - 0x50
    omega
  have hstk96 :
      (StackAny (rb0.sp - 0xb0#64) (cap - ctMallocStackNeed) ∗ ptsToAny (rb0.sp - 0xb0#64) 0x60) ⊢
      StackAny (rb0.sp - 0x50#64) (cap - 0x50) := by
    rw [← hsp_sub50, ← hcap_rem]
    exact stackAny_join (sp := rb0.sp - 0x50#64) (cap := cap - 0x50) (frame := 0x60) hcap60 hcap_sp50
  let ctMid := ct0 ++ allocSlotPostExclCtDelta pl metaAddr sc (rb0.sp - 0xb0#64)
  let R1Keep : SepProp :=
    ctx ∗ allocTrace m ctMid ∗
    allocEnvExclMid pl arenaBase metaAddr group sc off dq ∗
    allocImplSavedStack rb0.sp rb0 ∗ F ∗
    (∃ₛ rbOut, ⌜AllocPostSlotRegs pl rb0 rbOut metaAddr n⌝ ∗ regsOwn rbOut)
  refine has.bind ?_
  refine ReachesEffAt.conseq
    (Entails.trans (by dsimp only [R1Keep, ctMid, sc]; sep_perm :
      _ ⊢ R1Keep ∗ (StackAny (rb0.sp - 0xb0#64) (cap - ctMallocStackNeed) ∗ ptsToAny (rb0.sp - 0xb0#64) 0x60))
      (Entails.trans (sepConj_mono (Entails.rfl (P := R1Keep)) hstk96)
        (by dsimp only [R1Keep, ctMid, sc]; sep_perm :
          R1Keep ∗ StackAny (rb0.sp - 0x50#64) (cap - 0x50) ⊢
          ctx ∗ allocTrace m ctMid ∗
            (allocEnvExclMid pl arenaBase metaAddr group sc off dq ∗
              allocImplSavedStack rb0.sp rb0 ∗
              StackAny (rb0.sp - 0x50#64) (cap - 0x50) ∗ F) ∗
            (∃ₛ rbOut, ⌜AllocPostSlotRegs pl rb0 rbOut metaAddr n⌝ ∗ regsOwn rbOut))))
    ?_ Entails.rfl
  refine cps_unpack_regs_tail fun rbMid hregsMid => ?_
  -- Stage 2: `__libc_malloc_impl + 0x300` → `rb0.x30`
  have hmi := libcMallocImpl_postExcl_m_ok (m := m) (onExit := onExit) (ctx := ctx) (F := F)
    (pl := pl) (arenaBase := arenaBase) (metaAddr := metaAddr) (group := group)
    (n := n) (cap := cap) (off := off) (dq := dq) (rb0 := rb0) (rbIn := rbMid) (ct0 := ctMid)
    hpl hcode_mi hcode_ul hro_sc hmode hlo hhi hn8 hsp hcap50 hcap_sp hregsMid
  have htr_comb :
      ctMid ++ libcMallocImplPostExclCtDelta pl metaAddr group n off rb0.sp =
      ct0 ++ mallocPostExclCtDelta pl metaAddr group n off rb0.sp := by
    dsimp only [ctMid, sc]; unfold mallocPostExclCtDelta; rw [List.append_assoc]
  rw [htr_comb] at hmi
  exact hmi

/-- Constant-time specialization of `libcMallocImpl_postExcl_m_ok` over `mallocngCtCodeCtx .ct pl`. -/
public theorem libcMallocImpl_postExcl_reachesEff_ct
    {onExit : ProcessOutcome → List Effect → Prop} {F : SepProp}
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {n cap : Nat} {off : BitVec 8} {dq : Dfrac}
    {rb0 rbIn : MachineRegs} {ct0 : List Effect}
    (hpl : MallocngCtPlacement pl)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048) (hn8 : n % 8 = 0)
    (hsp : rb0.sp.toNat % 16 = 0) (hcap : 0x50 ≤ cap) (hcap_sp : cap ≤ rb0.sp.toNat)
    (hregs : AllocPostSlotRegs pl rb0 rbIn metaAddr n) :
    let sc := mallocngSizeClass n
    let rawPtr := allocRawPtr group n off
    let mi := pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
    ReachesEffAt onExit (mi + 0x300#64)
      (mallocngCtCodeCtx .ct pl ∗ ctTraceOwn ct0 ∗ regsOwn rbIn ∗
        allocEnvExclMid pl arenaBase metaAddr group sc off dq ∗
        allocImplSavedStack rb0.sp rb0 ∗
        StackAny (rb0.sp - 0x50#64) (cap - 0x50) ∗ F)
      rb0.x30
      (mallocngCtCodeCtx .ct pl ∗
        ctTraceOwn (ct0 ++ libcMallocImplPostExclCtDelta pl metaAddr group n off rb0.sp) ∗
        ptsToAny rawPtr n ∗
        allocHeldOwn pl arenaBase metaAddr group sc off n rawPtr dq ∗
        StackAny rb0.sp cap ∗ F ∗
        (∃ₛ rbOut, ⌜GprMaskEq calleeSavedGprMask rb0 rbOut ∧
          rbOut.x0 = rawPtr ∧ rbOut.sp = rb0.sp ∧ rbOut.x30 = rb0.x30 ∧
          rbOut.simd = rb0.simd⌝ ∗ regsOwn rbOut)) :=
  libcMallocImpl_postExcl_m_ok (m := .ct) (ctx := mallocngCtCodeCtx .ct pl)
    hpl
    (by unfold mallocngCtCodeCtx mallocngCtRawCtx; sep_frame)
    (by unfold mallocngCtCodeCtx mallocngCtRawCtx; sep_frame)
    (by unfold mallocngCtCodeCtx mallocngCtRawCtx; sep_frame)
    (by unfold mallocngCtCodeCtx; sep_frame)
    hlo hhi hn8 hsp hcap hcap_sp hregs

/-- Constant-time specialization of `malloc_postExcl_m_ok` over `mallocngCtCodeCtx .ct pl`. -/
public theorem malloc_postExcl_reachesEff_ct
    {onExit : ProcessOutcome → List Effect → Prop} {F : SepProp}
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {n cap : Nat} {off : BitVec 8} {dq : Dfrac}
    {rb0 rbPost : MachineRegs} {ct0 : List Effect}
    (hpl : MallocngCtPlacement pl)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048) (hn8 : n % 8 = 0)
    (hsp : rb0.sp.toNat % 16 = 0) (hcap : ctMallocStackNeed ≤ cap) (hcap_sp : cap ≤ rb0.sp.toNat)
    (hregs : AllocMallocExclRegs pl rb0 rbPost metaAddr) :
    let sc := mallocngSizeClass n
    let rawPtr := allocRawPtr group n off
    ReachesEffAt onExit (pl.atomAddr alloc_slotAtom.id + 0x1e0#64)
      (mallocngCtCodeCtx .ct pl ∗ ctTraceOwn ct0 ∗ regsOwn rbPost ∗
        allocEnvWithoutFreedMask pl arenaBase metaAddr group sc off dq ∗
        ptsToU32 (metaAddr + 0x1c#64) .full 4#32 ∗
        AllocMallocExclStack pl rb0.sp rb0 metaAddr n ∗
        StackAny (rb0.sp - 0xb0#64) (cap - ctMallocStackNeed) ∗ F)
      rb0.x30
      (mallocngCtCodeCtx .ct pl ∗
        ctTraceOwn (ct0 ++ mallocPostExclCtDelta pl metaAddr group n off rb0.sp) ∗
        ptsToAny rawPtr n ∗
        allocHeldOwn pl arenaBase metaAddr group sc off n rawPtr dq ∗
        StackAny rb0.sp cap ∗ F ∗
        (∃ₛ rbOut, ⌜GprMaskEq calleeSavedGprMask rb0 rbOut ∧
          rbOut.x0 = rawPtr ∧ rbOut.sp = rb0.sp ∧ rbOut.x30 = rb0.x30 ∧
          rbOut.simd = rb0.simd⌝ ∗ regsOwn rbOut)) :=
  malloc_postExcl_m_ok (m := .ct) (ctx := mallocngCtCodeCtx .ct pl)
    hpl
    (by unfold mallocngCtCodeCtx; sep_frame)
    (by unfold mallocngCtCodeCtx; sep_frame)
    hlo hhi hn8 hsp hcap hcap_sp hregs

/-- Track-2 erased `Reaches` specialization of `malloc_postExcl_m_ok` over `mallocngCtRawCtx pl`. -/
public theorem malloc_postExcl_erased_ok
    {onExit : ProcessOutcome → Prop} {F : SepProp}
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {n cap : Nat} {off : BitVec 8} {dq : Dfrac}
    {rb0 rbPost : MachineRegs}
    (hpl : MallocngCtPlacement pl)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048) (hn8 : n % 8 = 0)
    (hsp : rb0.sp.toNat % 16 = 0) (hcap : ctMallocStackNeed ≤ cap) (hcap_sp : cap ≤ rb0.sp.toNat)
    (hregs : AllocMallocExclRegs pl rb0 rbPost metaAddr) :
    let sc := mallocngSizeClass n
    let rawPtr := allocRawPtr group n off
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x1e0#64)
      (mallocngCtRawCtx pl ∗ regsOwn rbPost ∗
        allocEnvWithoutFreedMask pl arenaBase metaAddr group sc off dq ∗
        ptsToU32 (metaAddr + 0x1c#64) .full 4#32 ∗
        AllocMallocExclStack pl rb0.sp rb0 metaAddr n ∗
        StackAny (rb0.sp - 0xb0#64) (cap - ctMallocStackNeed) ∗ F)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        mallocngCtRawCtx pl ∗
        ptsToAny rawPtr n ∗
        allocHeldOwn pl arenaBase metaAddr group sc off n rawPtr dq ∗
        StackAny rb0.sp cap ∗ F ∗
        (∃ₛ rbOut, ⌜GprMaskEq calleeSavedGprMask rb0 rbOut ∧
          rbOut.x0 = rawPtr ∧ rbOut.sp = rb0.sp ∧ rbOut.x30 = rb0.x30 ∧
          rbOut.simd = rb0.simd⌝ ∗ regsOwn rbOut)) := by
  intro sc rawPtr
  have hm := malloc_postExcl_m_ok (m := .erased) (onExit := fun out _ => onExit out)
    (ctx := mallocngCtCodeCtx .erased pl) (F := F)
    (pl := pl) (arenaBase := arenaBase) (metaAddr := metaAddr) (group := group)
    (n := n) (cap := cap) (off := off) (dq := dq) (rb0 := rb0) (rbPost := rbPost) (ct0 := [])
    hpl
    (by unfold mallocngCtCodeCtx; sep_frame)
    (by unfold mallocngCtCodeCtx; sep_frame)
    hlo hhi hn8 hsp hcap hcap_sp hregs
  have hm' :
      ReachesEffAt (fun out _ => onExit out) (pl.atomAddr alloc_slotAtom.id + 0x1e0#64)
        (effErased ∗
          (mallocngCtRawCtx pl ∗ regsOwn rbPost ∗
            allocEnvWithoutFreedMask pl arenaBase metaAddr group sc off dq ∗
            ptsToU32 (metaAddr + 0x1c#64) .full 4#32 ∗
            AllocMallocExclStack pl rb0.sp rb0 metaAddr n ∗
            StackAny (rb0.sp - 0xb0#64) (cap - ctMallocStackNeed) ∗ F))
        rb0.x30
        (mallocngCtRawCtx pl ∗
          ptsToAny rawPtr n ∗
          allocHeldOwn pl arenaBase metaAddr group sc off n rawPtr dq ∗
          StackAny rb0.sp cap ∗ F ∗
          (∃ₛ rbOut, ⌜GprMaskEq calleeSavedGprMask rb0 rbOut ∧
            rbOut.x0 = rawPtr ∧ rbOut.sp = rb0.sp ∧ rbOut.x30 = rb0.x30 ∧
            rbOut.simd = rb0.simd⌝ ∗ regsOwn rbOut)) :=
    ReachesEffAt.conseq
      (by unfold mallocngCtCodeCtx allocModeCtx allocTrace; dsimp only [sc]; sep_perm)
      hm
      (by unfold mallocngCtCodeCtx allocModeCtx allocTrace; dsimp only [sc, rawPtr]; sep_frame)
  exact reaches_of_reachesEffAt_erased hm'

end VerifiedLibraries.Mallocng.Proofs.Ct
