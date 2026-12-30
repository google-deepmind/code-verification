/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.Frame.IsaSound
public import ProofLib.Arm64.ABI.V2.FnSpecAt
public import ProofLib.Arm64.Core.ObjUnit
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.BV.Solve
meta import ProofLib.Core.BV.Solve

/-!
# Separation-Logic Prologue/Epilogue Stripping & `AbiCallOk` / `FnSpecAt` Bridges (`ProofLib.Arm64.ABI.Frame.SepBridge`)

- **Layer / Role**: Untrusted AArch64 ISA-level metatheory (`ProofLib`, `Role::Proof`, `0` TCB).
- **Purpose**: Lifts a decidable `AbiFrameCert` (verified by `checkAbiFrameAtom` or
  `checkAbiFrameBytes` via `by decide`) into one-call separation-logic metatheorems:
  1. `localFrameOwn` & `saveAreaStateOwn` chunked stack ownership with 1-slot/2-slot focusing,
     exact `StackBelow` splitting, and `|==>` stack reclamation.
  2. `CodeBytesInCtx` unifying `CodeAtomLoaded atom pl` and raw `codeAt base bytes`.
  3. `reaches_prologue_of_cert`: executes an entire AArch64 prologue in one theorem call, framing
     the saved callee-saved register area completely out of the body.
  4. `reaches_epilogue_of_cert`: executes an entire AArch64 epilogue + `RET` + `|==>` stack
     reclamation + `CalleeSavedPreservedFor` in one theorem call.
  5. `abiCallOk_of_frameCert` & `fnSpecAt_of_frameCert`: one-call `AbiCallOk` and V2 `FnSpecAt`
     wrappers stripping both the prologue and all epilogues of a function.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.ABI.Frame

open _root_.Arm64
open _root_.Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2

/-! ## 1. Persistent Code-Word Context Abstraction (`CodeBytesInCtx`) -/

/-- Persistent context `ctx` provides every non-relocated 4-byte instruction word of `bytes`
    starting at 4-byte-aligned address `base`. -/
@[expose] def CodeBytesInCtx (ctx : SepProp) (base : BitVec 64)
    (bytes : List (BitVec 8)) (noReloc : Nat → Bool) : Prop :=
  base.toNat % 4 = 0 ∧
  ∀ off : Nat, off % 4 = 0 → off + 4 ≤ bytes.length → noReloc off = true →
    ctx ⊢ codeAt (base + BitVec.ofNat 64 off) (leBytes32 (word32OfBytesLE bytes off))

/-- Any raw `codeAt base bytes` in `ctx` satisfies `CodeBytesInCtx` (with `noReloc := fun _ => true`). -/
theorem codeBytesInCtx_of_codeAt {ctx : SepProp} {base : BitVec 64} {bytes : List (BitVec 8)}
    (halign : base.toNat % 4 = 0)
    (hlen : bytes.length ≤ 2 ^ 64)
    (hcode : ctx ⊢ codeAt base bytes) :
    CodeBytesInCtx ctx base bytes (fun _ => true) := by
  refine ⟨halign, fun off _ hbound _ => ?_⟩
  have hslice : codeAt base bytes ⊢
      codeAt (base + BitVec.ofNat 64 off) (leBytes32 (word32OfBytesLE bytes off)) := by
    have h1 := codeAt_append (addr := base) (bs1 := bytes.take off) (bs2 := bytes.drop off)
      (by rw [← List.length_append, List.take_append_drop]; exact hlen)
    have htake : (bytes.take off).length = off := List.length_take_of_le (by omega)
    rw [List.take_append_drop, htake] at h1
    have h2 := codeAt_append (addr := base + BitVec.ofNat 64 off)
      (bs1 := (bytes.drop off).take 4) (bs2 := (bytes.drop off).drop 4)
      (by rw [← List.length_append, List.take_append_drop, List.length_drop]; omega)
    rw [List.take_append_drop] at h2
    have h4 : (bytes.drop off).take 4 = leBytes32 (word32OfBytesLE bytes off) := by
      have hlt0 : off < bytes.length := by omega
      have hlt1 : off + 1 < bytes.length := by omega
      have hlt2 : off + 2 < bytes.length := by omega
      have hlt3 : off + 3 < bytes.length := by omega
      have hdrop : (bytes.drop off).take 4 =
          [bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]] := by
        rw [List.drop_eq_getElem_cons hlt0, List.take_succ_cons]
        rw [List.drop_eq_getElem_cons hlt1, List.take_succ_cons]
        rw [List.drop_eq_getElem_cons hlt2, List.take_succ_cons]
        rw [List.drop_eq_getElem_cons hlt3, List.take_succ_cons, List.take_zero]
      rw [hdrop]
      simp only [word32OfBytesLE, leBytes32, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt0, List.getElem?_eq_getElem hlt1,
        List.getElem?_eq_getElem hlt2, List.getElem?_eq_getElem hlt3, Option.getD_some]
      congr 1
      · bv_solve
      · congr 1
        · bv_solve
        · congr 1
          · bv_solve
          · bv_solve
    rw [h4] at h2
    refine Entails.trans (Entails.of_eq h1) ?_
    refine Entails.trans (sepConj_elim_right _ _) ?_
    exact Entails.trans (Entails.of_eq h2) (sepConj_elim_left _ _)
  exact Entails.trans hcode hslice

/-- Any `CodeAtomLoaded atom pl` in `ctx` satisfies `CodeBytesInCtx` given base alignment. -/
theorem codeBytesInCtx_of_codeAtom {ctx : SepProp} {atom : CodeAtom} {pl : LinkPlacement}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hbase_align : (pl.atomAddr atom.id).toNat % 4 = 0) :
    CodeBytesInCtx ctx (pl.atomAddr atom.id) atom.bytes
      (fun off => (relocSiteAt atom.relocs off).isNone) := by
  refine ⟨hbase_align, fun off hoff_align hoff_bound hnone => ?_⟩
  have hrel : relocSiteAt atom.relocs off = none := Option.isNone_iff_eq_none.mp hnone
  have hw := codeAtomLoaded_word_noReloc (atom := atom) (pl := pl) (off := off)
    hoff_align hoff_bound hrel halign_atom
  exact Entails.trans hcode (Entails.trans hw (sepConj_elim_right _ _))

/-! ## 2. Chunked Frame Ownership (`localFrameOwn` & `saveAreaStateOwn`) -/

/-- Collect `(offsetFromFrameBase, len)` pairs for all `.local len` chunks in `chunks`. -/
@[expose] def localChunkSpecs (curOff : Nat) : List FrameChunk → List (Nat × Nat)
  | [] => []
  | .local len :: cs => (curOff, len) :: localChunkSpecs (curOff + len) cs
  | .saved r :: cs => localChunkSpecs (curOff + r.byteWidth) cs

/-- Ownership of a list of `(off, len)` uninitialized local stack slots relative to `frameBase`.
    Reduces directly to `emp` when empty and to `ptsToUninit frameBase len` when a single chunk
    starts at offset `0`. -/
@[expose] def localSlotsOwn (frameBase : BitVec 64) : List (Nat × Nat) → SepProp
  | [] => emp
  | [(off, len)] =>
    if off == 0 then ptsToUninit frameBase len
    else ptsToUninit (frameBase + BitVec.ofNat 64 off) len
  | (off, len) :: rest =>
    ptsToUninit (frameBase + BitVec.ofNat 64 off) len ∗ localSlotsOwn frameBase rest

/-- Ownership of all uninitialized local stack chunks in `chunks` relative to `frameBase`. -/
@[expose] def localFrameOwn (chunks : List FrameChunk) (frameBase : BitVec 64) : SepProp :=
  localSlotsOwn frameBase (localChunkSpecs 0 chunks)

/-- Ownership of all `.saved r` slots in `chunks` starting at `curOff`:
    slots whose bit is set in `saved` hold `ptsTo (frameBase + curOff) .full (r.readBytes rb0)`,
    while unsaved slots hold `ptsToUninit (frameBase + curOff) r.byteWidth`. -/
@[expose] def saveAreaStateOwnAux (frameBase : BitVec 64) (rb0 : MachineRegs)
    (saved : AbiRegMask) (curOff : Nat) : List FrameChunk → SepProp
  | [] => emp
  | .local len :: cs => saveAreaStateOwnAux frameBase rb0 saved (curOff + len) cs
  | .saved r :: cs =>
    let slot :=
      if (saved &&& r.mask) != 0#24 then
        ptsTo (frameBase + BitVec.ofNat 64 curOff) .full (r.readBytes rb0)
      else
        ptsToUninit (frameBase + BitVec.ofNat 64 curOff) r.byteWidth
    slot ∗ saveAreaStateOwnAux frameBase rb0 saved (curOff + r.byteWidth) cs

/-- Top-level `saveAreaStateOwn` starting at offset `0`. -/
@[expose] def saveAreaStateOwn (chunks : List FrameChunk) (frameBase : BitVec 64)
    (rb0 : MachineRegs) (saved : AbiRegMask) : SepProp :=
  saveAreaStateOwnAux frameBase rb0 saved 0 chunks

/-- Fully initialized callee-saved register save area (framed out across the function body). -/
@[expose] def saveAreaInit (chunks : List FrameChunk) (frameBase : BitVec 64)
    (rb0 : MachineRegs) : SepProp :=
  saveAreaStateOwn chunks frameBase rb0 (FrameChunk.savedMask chunks)

private theorem localSlotsOwn_cons_eq (frameBase : BitVec 64) (off len : Nat)
    (rest : List (Nat × Nat)) :
    localSlotsOwn frameBase ((off, len) :: rest) =
      (ptsToUninit (frameBase + BitVec.ofNat 64 off) len ∗ localSlotsOwn frameBase rest) := by
  cases rest with
  | nil =>
    cases off with
    | zero => simp [localSlotsOwn, sepConj_emp]
    | succ k => simp [localSlotsOwn, sepConj_emp]
  | cons p ps => rfl

private theorem ptsToUninit_eq_local_sep_saveUninitAux (frameBase : BitVec 64) (rb0 : MachineRegs) :
    ∀ (curOff : Nat) (chunks : List FrameChunk),
      FrameChunk.totalSize chunks ≤ 2 ^ 64 →
      ptsToUninit (frameBase + BitVec.ofNat 64 curOff) (FrameChunk.totalSize chunks) =
        (localSlotsOwn frameBase (localChunkSpecs curOff chunks) ∗
         saveAreaStateOwnAux frameBase rb0 0#24 curOff chunks)
  | curOff, [], _ => by
    simp [FrameChunk.totalSize, localChunkSpecs, localSlotsOwn, saveAreaStateOwnAux,
      ptsToUninit_zero, sepConj_emp]
  | curOff, .local len :: cs, hle => by
    simp only [FrameChunk.totalSize, FrameChunk.size] at hle ⊢
    have hadd := ptsToUninit_add (addr := frameBase + BitVec.ofNat 64 curOff)
      (m := len) (n := FrameChunk.totalSize cs) hle
    have haddr : (frameBase + BitVec.ofNat 64 curOff) + BitVec.ofNat 64 len =
        frameBase + BitVec.ofNat 64 (curOff + len) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd, haddr]
    have ih := ptsToUninit_eq_local_sep_saveUninitAux frameBase rb0 (curOff + len) cs (by omega)
    rw [ih]
    simp only [localChunkSpecs, saveAreaStateOwnAux]
    rw [localSlotsOwn_cons_eq, sepConj_assoc]
  | curOff, .saved r :: cs, hle => by
    simp only [FrameChunk.totalSize, FrameChunk.size] at hle ⊢
    have hadd := ptsToUninit_add (addr := frameBase + BitVec.ofNat 64 curOff)
      (m := r.byteWidth) (n := FrameChunk.totalSize cs) hle
    have haddr : (frameBase + BitVec.ofNat 64 curOff) + BitVec.ofNat 64 r.byteWidth =
        frameBase + BitVec.ofNat 64 (curOff + r.byteWidth) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd, haddr]
    have ih := ptsToUninit_eq_local_sep_saveUninitAux frameBase rb0 (curOff + r.byteWidth) cs (by omega)
    rw [ih]
    simp only [localChunkSpecs, saveAreaStateOwnAux]
    have hzero : ((0#24 : BitVec 24) &&& r.mask != 0#24) = false := by simp
    simp only [hzero, Bool.false_eq_true, ↓reduceIte]
    sep_perm

/-- Split `ptsToUninit frameBase frameSize` into `localFrameOwn chunks frameBase ∗ saveAreaStateOwn chunks frameBase rb0 0#24`. -/
theorem ptsToUninit_eq_localFrame_sep_saveUninit {chunks : List FrameChunk} {frameSize : Nat}
    (frameBase : BitVec 64) (rb0 : MachineRegs)
    (htot : FrameChunk.totalSize chunks = frameSize)
    (hle : frameSize ≤ 2 ^ 64) :
    ptsToUninit frameBase frameSize =
      (localFrameOwn chunks frameBase ∗ saveAreaStateOwn chunks frameBase rb0 0#24) := by
  have h := ptsToUninit_eq_local_sep_saveUninitAux frameBase rb0 0 chunks (by omega)
  simpa [htot, localFrameOwn, saveAreaStateOwn] using h

private theorem saveAreaStateOwnAux_to_uninit (frameBase : BitVec 64) (rb0 : MachineRegs)
    (saved : AbiRegMask) :
    ∀ (curOff : Nat) (chunks : List FrameChunk),
      saveAreaStateOwnAux frameBase rb0 saved curOff chunks ⊢
        |==> saveAreaStateOwnAux frameBase rb0 0#24 curOff chunks
  | _, [] => bupd_intro _
  | curOff, .local len :: cs =>
    saveAreaStateOwnAux_to_uninit frameBase rb0 saved (curOff + len) cs
  | curOff, .saved r :: cs => by
    simp only [saveAreaStateOwnAux]
    have hzero : ((0#24 : BitVec 24) &&& r.mask != 0#24) = false := by simp
    simp only [hzero, Bool.false_eq_true, ↓reduceIte]
    have hrest := saveAreaStateOwnAux_to_uninit frameBase rb0 saved (curOff + r.byteWidth) cs
    have hslot :
        (if (saved &&& r.mask) != 0#24 then
          ptsTo (frameBase + BitVec.ofNat 64 curOff) .full (r.readBytes rb0)
        else
          ptsToUninit (frameBase + BitVec.ofNat 64 curOff) r.byteWidth) ⊢
        |==> ptsToUninit (frameBase + BitVec.ofNat 64 curOff) r.byteWidth := by
      split
      · have hlen := SavedReg.length_readBytes rb0 r
        simpa [hlen] using ptsTo_uninit_of_full (addr := frameBase + BitVec.ofNat 64 curOff) (bs := r.readBytes rb0)
      · exact bupd_intro _
    exact Entails.trans (sepConj_mono hslot hrest) (bupd_sepConj _ _)

/-- Reclaim `localFrameOwn chunks frameBase ∗ saveAreaInit chunks frameBase rb0` back to
    `|==> ptsToUninit frameBase frameSize`. -/
theorem reclaim_frame_to_ptsToUninit {chunks : List FrameChunk} {frameSize : Nat}
    (frameBase : BitVec 64) (rb0 : MachineRegs)
    (htot : FrameChunk.totalSize chunks = frameSize)
    (hle : frameSize ≤ 2 ^ 64) :
    (localFrameOwn chunks frameBase ∗ saveAreaInit chunks frameBase rb0) ⊢
      |==> ptsToUninit frameBase frameSize := by
  rw [ptsToUninit_eq_localFrame_sep_saveUninit frameBase rb0 htot hle]
  exact Entails.trans
    (sepConj_mono (bupd_intro _) (saveAreaStateOwnAux_to_uninit frameBase rb0 _ 0 chunks))
    (bupd_sepConj _ _)

/-! ### Focusing 1 or 2 Save Slots inside `saveAreaStateOwn` & `saveAreaInit` -/

private theorem wellFormedAux_disjoint {flavor : AbiFlavor} :
    ∀ {seen : AbiRegMask} {chunks : List FrameChunk},
      FrameChunk.wellFormedAux flavor seen chunks = true →
      (seen &&& FrameChunk.savedMask chunks) = 0#24 := by
  intro seen chunks
  induction chunks generalizing seen with
  | nil => intro _; simp [FrameChunk.savedMask]
  | cons c cs ih =>
    intro hwf
    cases c with
    | «local» len =>
      unfold FrameChunk.wellFormedAux at hwf
      simp only [Bool.and_eq_true] at hwf
      exact ih hwf.2
    | saved r =>
      unfold FrameChunk.wellFormedAux at hwf
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hwf
      have hrest := ih hwf.2
      simp only [FrameChunk.savedMask]
      have h1 : (seen &&& r.mask) = 0#24 := hwf.1.2
      have h2 : (seen &&& FrameChunk.savedMask cs) = 0#24 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hr := congrArg (fun x => x.getLsbD i) hrest
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hr ⊢
        cases hs : seen.getLsbD i <;> simp [hs] at hr ⊢
        exact hr
      rw [BitVec.and_or_distrib_left, h1, h2]; rfl

private theorem saveAreaStateOwnAux_add_disjoint (frameBase : BitVec 64) (rb0 : MachineRegs)
    (saved extra : AbiRegMask) :
    ∀ (curOff : Nat) (chunks : List FrameChunk),
      (extra &&& FrameChunk.savedMask chunks) = 0#24 →
      saveAreaStateOwnAux frameBase rb0 (saved ||| extra) curOff chunks =
        saveAreaStateOwnAux frameBase rb0 saved curOff chunks
  | _, [], _ => rfl
  | curOff, .local len :: cs, hdisj =>
    saveAreaStateOwnAux_add_disjoint frameBase rb0 saved extra (curOff + len) cs hdisj
  | curOff, .saved r :: cs, hdisj => by
    simp only [FrameChunk.savedMask] at hdisj
    have h1 : (extra &&& r.mask) = 0#24 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h := congrArg (fun x => x.getLsbD i) hdisj
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h ⊢
      cases he : extra.getLsbD i <;> cases hr : r.mask.getLsbD i <;> simp [he, hr] at h ⊢
    have h2 : (extra &&& FrameChunk.savedMask cs) = 0#24 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h := congrArg (fun x => x.getLsbD i) hdisj
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h ⊢
      cases he : extra.getLsbD i <;> cases hr : (FrameChunk.savedMask cs).getLsbD i <;> simp [he, hr] at h ⊢
    simp only [saveAreaStateOwnAux]
    have hcond : (((saved ||| extra) &&& r.mask) != 0#24) = ((saved &&& r.mask) != 0#24) := by
      rw [BitVec.and_or_distrib_right, h1, BitVec.or_zero]
    rw [hcond, saveAreaStateOwnAux_add_disjoint frameBase rb0 saved extra (curOff + r.byteWidth) cs h2]

private theorem hasSavedAtAux_mem_mask {flavor : AbiFlavor} {slotOff : Nat} {r : SavedReg} :
    ∀ {o : Nat} {sn : AbiRegMask} {xs : List FrameChunk},
      FrameChunk.wellFormedAux flavor sn xs = true →
      FrameChunk.hasSavedAtAux o slotOff r xs = true →
      r.mask ≠ 0#24 ∧ (r.mask &&& FrameChunk.savedMask xs) = r.mask := by
  intro o sn xs
  induction xs generalizing o sn with
  | nil => intro _ h; simp [FrameChunk.hasSavedAtAux] at h
  | cons c ys ih =>
    intro hwf h
    cases c with
    | «local» l =>
      unfold FrameChunk.wellFormedAux at hwf; simp only [Bool.and_eq_true] at hwf
      exact ih hwf.2 h
    | saved ry =>
      unfold FrameChunk.wellFormedAux at hwf
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hwf
      unfold FrameChunk.hasSavedAtAux at h
      by_cases he : o == slotOff
      · simp only [he, ↓reduceIte, decide_eq_true_eq] at h; subst h
        refine ⟨hwf.1.1.2, ?_⟩
        simp only [FrameChunk.savedMask]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
        cases ry.mask.getLsbD i <;> rfl
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hnz, hsubY⟩ := ih hwf.2 h
        refine ⟨hnz, ?_⟩
        simp only [FrameChunk.savedMask]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hi' := congrArg (fun x => x.getLsbD i) hsubY
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at hi' ⊢
        cases hm : r.mask.getLsbD i <;> simp [hm] at hi' ⊢
        right; exact hi'

private theorem hasSavedAtAux_le {t : Nat} {r : SavedReg} :
    ∀ {o : Nat} {xs : List FrameChunk},
      FrameChunk.hasSavedAtAux o t r xs = true → o ≤ t := by
  intro o xs
  induction xs generalizing o with
  | nil => intro h; simp [FrameChunk.hasSavedAtAux] at h
  | cons c ys ih =>
    intro h
    cases c with
    | «local» l =>
      have := ih h; omega
    | saved ry =>
      unfold FrameChunk.hasSavedAtAux at h
      by_cases he : o == t
      · have := beq_iff_eq.mp he; omega
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
        have := ih h; omega

/-- Focus a single `.saved r` slot at `slotOff` inside `saveAreaStateOwnAux`. -/
theorem saveAreaStateOwnAux_focus_one {flavor : AbiFlavor}
    (frameBase : BitVec 64) (rb0 : MachineRegs) (saved : AbiRegMask)
    {slotOff : Nat} {r : SavedReg} :
    ∀ {curOff : Nat} {seen : AbiRegMask} {chunks : List FrameChunk},
      FrameChunk.wellFormedAux flavor seen chunks = true →
      FrameChunk.hasSavedAtAux curOff slotOff r chunks = true →
      ∃ Hole : SepProp,
        (saveAreaStateOwnAux frameBase rb0 saved curOff chunks =
          ((if (saved &&& r.mask) != 0#24 then
              ptsTo (frameBase + BitVec.ofNat 64 slotOff) .full (r.readBytes rb0)
            else
              ptsToUninit (frameBase + BitVec.ofNat 64 slotOff) r.byteWidth) ∗ Hole)) ∧
        (saveAreaStateOwnAux frameBase rb0 (saved ||| r.mask) curOff chunks =
          (ptsTo (frameBase + BitVec.ofNat 64 slotOff) .full (r.readBytes rb0) ∗ Hole)) := by
  intro curOff seen chunks
  induction chunks generalizing curOff seen with
  | nil => intro _ hhas; simp [FrameChunk.hasSavedAtAux] at hhas
  | cons c cs ih =>
    intro hwf hhas
    cases c with
    | «local» len =>
      unfold FrameChunk.wellFormedAux at hwf
      simp only [Bool.and_eq_true] at hwf
      exact ih hwf.2 hhas
    | saved r' =>
      unfold FrameChunk.wellFormedAux at hwf
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hwf
      unfold FrameChunk.hasSavedAtAux at hhas
      by_cases heq : curOff == slotOff
      · simp only [heq, ↓reduceIte, decide_eq_true_eq] at hhas
        have hoff : curOff = slotOff := beq_iff_eq.mp heq
        subst hoff; subst r'
        have hdisjAll := wellFormedAux_disjoint hwf.2
        have hdisj : (r.mask &&& FrameChunk.savedMask cs) = 0#24 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have h := congrArg (fun x => x.getLsbD i) hdisjAll
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h ⊢
          cases hr : r.mask.getLsbD i <;> simp [hr] at h ⊢
          exact h
        have hset : (((saved ||| r.mask) &&& r.mask) != 0#24) = true := by
          rw [BitVec.and_or_distrib_right, BitVec.and_self, bne_iff_ne]
          intro hzero
          apply hwf.1.1.2
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have hz := congrArg (fun x => x.getLsbD i) hzero
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hz ⊢
          cases hr : r.mask.getLsbD i <;> simp [hr] at hz ⊢
        refine ⟨saveAreaStateOwnAux frameBase rb0 saved (curOff + r.byteWidth) cs, rfl, ?_⟩
        simp only [saveAreaStateOwnAux, hset, ↓reduceIte]
        rw [saveAreaStateOwnAux_add_disjoint frameBase rb0 saved r.mask (curOff + r.byteWidth) cs hdisj]
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hhas
        obtain ⟨Hole, h1, h2⟩ := ih hwf.2 hhas
        have hdisjAll := wellFormedAux_disjoint hwf.2
        have hrm_sub := (hasSavedAtAux_mem_mask hwf.2 hhas).2
        have hdisj_rr' : (r.mask &&& r'.mask) = 0#24 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have h := congrArg (fun x => x.getLsbD i) hdisjAll
          have hs := congrArg (fun x => x.getLsbD i) hrm_sub
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h hs ⊢
          cases hr : r.mask.getLsbD i <;> cases hr' : r'.mask.getLsbD i <;> simp [hr, hr'] at h hs ⊢
          exact absurd hs (by simp [h])
        have hcond' : (((saved ||| r.mask) &&& r'.mask) != 0#24) = ((saved &&& r'.mask) != 0#24) := by
          rw [BitVec.and_or_distrib_right, hdisj_rr', BitVec.or_zero]
        let headSlot :=
          if (saved &&& r'.mask) != 0#24 then
            ptsTo (frameBase + BitVec.ofNat 64 curOff) .full (r'.readBytes rb0)
          else
            ptsToUninit (frameBase + BitVec.ofNat 64 curOff) r'.byteWidth
        refine ⟨headSlot ∗ Hole, ?_, ?_⟩
        · simp only [saveAreaStateOwnAux, h1, headSlot]; sep_perm
        · simp only [saveAreaStateOwnAux, hcond', h2, headSlot]; sep_perm

/-- Focus two distinct uninitialized `.saved r1`, `.saved r2` slots at `slotOff` and
    `slotOff + r1.byteWidth` for prologue `STP`. -/
theorem saveAreaStateOwn_focus_pair {flavor : AbiFlavor}
    (frameBase : BitVec 64) (rb0 : MachineRegs) (saved : AbiRegMask)
    {chunks : List FrameChunk} {slotOff : Nat} {r1 r2 : SavedReg}
    (hwf : FrameChunk.wellFormedAux flavor 0#24 chunks = true)
    (h1 : FrameChunk.hasSavedAtAux 0 slotOff r1 chunks = true)
    (h2 : FrameChunk.hasSavedAtAux 0 (slotOff + r1.byteWidth) r2 chunks = true)
    (hu1 : (saved &&& r1.mask) = 0#24)
    (hu2 : (saved &&& r2.mask) = 0#24) :
    ∃ Hole : SepProp,
      (saveAreaStateOwn chunks frameBase rb0 saved =
        (ptsToUninit (frameBase + BitVec.ofNat 64 slotOff) (r1.byteWidth + r2.byteWidth) ∗ Hole)) ∧
      (saveAreaStateOwn chunks frameBase rb0 (saved ||| r1.mask ||| r2.mask) =
        (ptsTo (frameBase + BitVec.ofNat 64 slotOff) .full (r1.readBytes rb0 ++ r2.readBytes rb0) ∗ Hole)) := by
  have hu1b : ((saved &&& r1.mask) != 0#24) = false := by simp [hu1]
  have hu2b : ((saved &&& r2.mask) != 0#24) = false := by simp [hu2]
  have hpair : ∀ (curOff : Nat) (seen : AbiRegMask) (cs : List FrameChunk),
      FrameChunk.wellFormedAux flavor seen cs = true →
      FrameChunk.hasSavedAtAux curOff slotOff r1 cs = true →
      FrameChunk.hasSavedAtAux curOff (slotOff + r1.byteWidth) r2 cs = true →
      ∃ H : SepProp,
        (saveAreaStateOwnAux frameBase rb0 saved curOff cs =
          (ptsToUninit (frameBase + BitVec.ofNat 64 slotOff) r1.byteWidth ∗
           ptsToUninit (frameBase + BitVec.ofNat 64 (slotOff + r1.byteWidth)) r2.byteWidth ∗ H)) ∧
        (saveAreaStateOwnAux frameBase rb0 (saved ||| r1.mask ||| r2.mask) curOff cs =
          (ptsTo (frameBase + BitVec.ofNat 64 slotOff) .full (r1.readBytes rb0) ∗
           ptsTo (frameBase + BitVec.ofNat 64 (slotOff + r1.byteWidth)) .full (r2.readBytes rb0) ∗ H)) := by
    intro curOff seen cs
    induction cs generalizing curOff seen with
    | nil => intro _ ha _; simp [FrameChunk.hasSavedAtAux] at ha
    | cons c rest ih =>
      intro hwf' ha hb
      cases c with
      | «local» l =>
        unfold FrameChunk.wellFormedAux at hwf'; simp only [Bool.and_eq_true] at hwf'
        exact ih (curOff + l) seen hwf'.2 ha hb
      | saved r' =>
        unfold FrameChunk.wellFormedAux at hwf'
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hwf'
        unfold FrameChunk.hasSavedAtAux at ha hb
        by_cases hc : curOff == slotOff
        · simp only [hc, ↓reduceIte, decide_eq_true_eq] at ha
          have hoff : curOff = slotOff := beq_iff_eq.mp hc
          subst hoff; subst r'
          have hne_next : (curOff == curOff + r1.byteWidth) = false := by
            have hpos : 0 < r1.byteWidth := by cases r1 <;> simp [SavedReg.byteWidth]
            exact beq_false_of_ne (by omega)
          simp only [hne_next, Bool.false_eq_true, ↓reduceIte] at hb
          obtain ⟨H2, h2a, h2b⟩ := saveAreaStateOwnAux_focus_one frameBase rb0 saved hwf'.2 hb
          simp only [hu2b, Bool.false_eq_true, ↓reduceIte] at h2a
          have hdisjRest := wellFormedAux_disjoint hwf'.2
          have hdisj1Rest : (r1.mask &&& FrameChunk.savedMask rest) = 0#24 := by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            have h := congrArg (fun x => x.getLsbD i) hdisjRest
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h ⊢
            cases hr : r1.mask.getLsbD i <;> simp [hr] at h ⊢
            exact h
          have hset1 : (((saved ||| r1.mask ||| r2.mask) &&& r1.mask) != 0#24) = true := by
            rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, BitVec.and_self, bne_iff_ne]
            intro hz; apply hwf'.1.1.2
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            have h := congrArg (fun x => x.getLsbD i) hz
            simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at h ⊢
            cases hr : r1.mask.getLsbD i <;> simp [hr] at h ⊢
          have hrestEq : saveAreaStateOwnAux frameBase rb0 (saved ||| r1.mask ||| r2.mask)
              (curOff + r1.byteWidth) rest =
              saveAreaStateOwnAux frameBase rb0 (saved ||| r2.mask) (curOff + r1.byteWidth) rest := by
            have hcomm : (saved ||| r1.mask ||| r2.mask) = ((saved ||| r2.mask) ||| r1.mask) := by
              bv_solve
            rw [hcomm]
            exact saveAreaStateOwnAux_add_disjoint frameBase rb0 (saved ||| r2.mask) r1.mask
              (curOff + r1.byteWidth) rest hdisj1Rest
          refine ⟨H2, ?_, ?_⟩
          · simp only [saveAreaStateOwnAux, hu1b, Bool.false_eq_true, ↓reduceIte, h2a]
          · simp only [saveAreaStateOwnAux, hset1, ↓reduceIte, hrestEq, h2b]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at ha
          by_cases hc2 : curOff == slotOff + r1.byteWidth
          · have hge := hasSavedAtAux_le ha
            have he2 := beq_iff_eq.mp hc2
            have hpos : 0 < r1.byteWidth := by cases r1 <;> simp [SavedReg.byteWidth]
            omega
          · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hb
            obtain ⟨H, hRa, hRb⟩ := ih (curOff + r'.byteWidth) (seen ||| r'.mask) hwf'.2 ha hb
            have hdisjRest := wellFormedAux_disjoint hwf'.2
            have hd1 : (r1.mask &&& r'.mask) = 0#24 := by
              have hs := (hasSavedAtAux_mem_mask hwf'.2 ha).2
              apply BitVec.eq_of_getLsbD_eq; intro i hi
              have h := congrArg (fun x => x.getLsbD i) hdisjRest
              have hsi := congrArg (fun x => x.getLsbD i) hs
              simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h hsi ⊢
              cases h1i : r1.mask.getLsbD i <;> cases hri : r'.mask.getLsbD i <;> simp [h1i, hri] at h hsi ⊢
              exact absurd hsi (by simp [h])
            have hd2 : (r2.mask &&& r'.mask) = 0#24 := by
              have hs := (hasSavedAtAux_mem_mask hwf'.2 hb).2
              apply BitVec.eq_of_getLsbD_eq; intro i hi
              have h := congrArg (fun x => x.getLsbD i) hdisjRest
              have hsi := congrArg (fun x => x.getLsbD i) hs
              simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h hsi ⊢
              cases h2i : r2.mask.getLsbD i <;> cases hri : r'.mask.getLsbD i <;> simp [h2i, hri] at h hsi ⊢
              exact absurd hsi (by simp [h])
            have hcond' : (((saved ||| r1.mask ||| r2.mask) &&& r'.mask) != 0#24) =
                ((saved &&& r'.mask) != 0#24) := by
              rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, hd1, hd2,
                BitVec.or_zero, BitVec.or_zero]
            let headSlot :=
              if (saved &&& r'.mask) != 0#24 then
                ptsTo (frameBase + BitVec.ofNat 64 curOff) .full (r'.readBytes rb0)
              else
                ptsToUninit (frameBase + BitVec.ofNat 64 curOff) r'.byteWidth
            refine ⟨headSlot ∗ H, ?_, ?_⟩
            · simp only [saveAreaStateOwnAux, hRa, headSlot]; sep_perm
            · simp only [saveAreaStateOwnAux, hcond', hRb, headSlot]; sep_perm
  obtain ⟨H, hA, hB⟩ := hpair 0 0#24 chunks hwf h1 h2
  have haddr : (frameBase + BitVec.ofNat 64 slotOff) + BitVec.ofNat 64 r1.byteWidth =
      frameBase + BitVec.ofNat 64 (slotOff + r1.byteWidth) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hle32 : r1.byteWidth + r2.byteWidth ≤ 2 ^ 64 := by cases r1 <;> cases r2 <;> simp [SavedReg.byteWidth]
  have hun : ptsToUninit (frameBase + BitVec.ofNat 64 slotOff) (r1.byteWidth + r2.byteWidth) =
      (ptsToUninit (frameBase + BitVec.ofNat 64 slotOff) r1.byteWidth ∗
       ptsToUninit (frameBase + BitVec.ofNat 64 (slotOff + r1.byteWidth)) r2.byteWidth) := by
    rw [ptsToUninit_add hle32, haddr]
  have hpt : ptsTo (frameBase + BitVec.ofNat 64 slotOff) .full
      (r1.readBytes rb0 ++ r2.readBytes rb0) =
      (ptsTo (frameBase + BitVec.ofNat 64 slotOff) .full (r1.readBytes rb0) ∗
       ptsTo (frameBase + BitVec.ofNat 64 (slotOff + r1.byteWidth)) .full (r2.readBytes rb0)) := by
    rw [ptsTo_append (by simp; exact hle32), SavedReg.length_readBytes, haddr]
  refine ⟨H, ?_, ?_⟩
  · simpa [saveAreaStateOwn, hun, sepConj_assoc] using hA
  · simpa [saveAreaStateOwn, hpt, sepConj_assoc] using hB

/-- Focus two initialized `.saved r1`, `.saved r2` slots inside `saveAreaInit` for epilogue `LDP`. -/
theorem saveAreaInit_focus_pair {flavor : AbiFlavor}
    (frameBase : BitVec 64) (rb0 : MachineRegs)
    {chunks : List FrameChunk} {slotOff : Nat} {r1 r2 : SavedReg}
    (hwf : FrameChunk.wellFormedAux flavor 0#24 chunks = true)
    (h1 : FrameChunk.hasSavedAtAux 0 slotOff r1 chunks = true)
    (h2 : FrameChunk.hasSavedAtAux 0 (slotOff + r1.byteWidth) r2 chunks = true) :
    ∃ Hole : SepProp,
      saveAreaInit chunks frameBase rb0 =
        (ptsTo (frameBase + BitVec.ofNat 64 slotOff) .full (r1.readBytes rb0 ++ r2.readBytes rb0) ∗ Hole) := by
  have hpair : ∀ (curOff : Nat) (seen : AbiRegMask) (cs : List FrameChunk) (fullMask : AbiRegMask),
      FrameChunk.wellFormedAux flavor seen cs = true →
      (FrameChunk.savedMask cs &&& fullMask) = FrameChunk.savedMask cs →
      FrameChunk.hasSavedAtAux curOff slotOff r1 cs = true →
      FrameChunk.hasSavedAtAux curOff (slotOff + r1.byteWidth) r2 cs = true →
      ∃ H : SepProp,
        saveAreaStateOwnAux frameBase rb0 fullMask curOff cs =
          (ptsTo (frameBase + BitVec.ofNat 64 slotOff) .full (r1.readBytes rb0) ∗
           ptsTo (frameBase + BitVec.ofNat 64 (slotOff + r1.byteWidth)) .full (r2.readBytes rb0) ∗ H) := by
    intro curOff seen cs fullMask
    induction cs generalizing curOff seen with
    | nil => intro _ _ ha _; simp [FrameChunk.hasSavedAtAux] at ha
    | cons c rest ih =>
      intro hwf' hsub ha hb
      cases c with
      | «local» l =>
        unfold FrameChunk.wellFormedAux at hwf'; simp only [Bool.and_eq_true] at hwf'
        exact ih (curOff + l) seen hwf'.2 hsub ha hb
      | saved r' =>
        unfold FrameChunk.wellFormedAux at hwf'
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hwf'
        have hsubRest : (FrameChunk.savedMask rest &&& fullMask) = FrameChunk.savedMask rest := by
          simp only [FrameChunk.savedMask] at hsub
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have h := congrArg (fun x => x.getLsbD i) hsub
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at h ⊢
          cases hm : (FrameChunk.savedMask rest).getLsbD i <;> simp [hm] at h ⊢
          exact h
        have hset' : ((fullMask &&& r'.mask) != 0#24) = true := by
          simp only [FrameChunk.savedMask] at hsub
          rw [bne_iff_ne]; intro hz
          apply hwf'.1.1.2
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have h := congrArg (fun x => x.getLsbD i) hsub
          have hzi := congrArg (fun x => x.getLsbD i) hz
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h hzi ⊢
          cases hr : r'.mask.getLsbD i <;> simp [hr] at h hzi ⊢
          exact absurd h (by simp [hzi])
        unfold FrameChunk.hasSavedAtAux at ha hb
        by_cases hc : curOff == slotOff
        · simp only [hc, ↓reduceIte, decide_eq_true_eq] at ha
          have hoff : curOff = slotOff := beq_iff_eq.mp hc
          subst hoff; subst r'
          have hne_next : (curOff == curOff + r1.byteWidth) = false := by
            have hpos : 0 < r1.byteWidth := by cases r1 <;> simp [SavedReg.byteWidth]
            exact beq_false_of_ne (by omega)
          simp only [hne_next, Bool.false_eq_true, ↓reduceIte] at hb
          obtain ⟨H2, h2a, _⟩ := saveAreaStateOwnAux_focus_one frameBase rb0 fullMask hwf'.2 hb
          obtain ⟨hnz2, hsub2⟩ := hasSavedAtAux_mem_mask hwf'.2 hb
          have hset2 : ((fullMask &&& r2.mask) != 0#24) = true := by
            rw [bne_iff_ne]; intro hz
            apply hnz2
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            have hs2 := congrArg (fun x => x.getLsbD i) hsub2
            have hsr := congrArg (fun x => x.getLsbD i) hsubRest
            have hzi := congrArg (fun x => x.getLsbD i) hz
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hs2 hsr hzi ⊢
            cases hm : r2.mask.getLsbD i <;> simp [hm] at hs2 hzi ⊢
            simp [hs2, hzi] at hsr
          simp only [hset2, ↓reduceIte] at h2a
          refine ⟨H2, ?_⟩
          simp only [saveAreaStateOwnAux, hset', ↓reduceIte, h2a]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at ha
          by_cases hc2 : curOff == slotOff + r1.byteWidth
          · have hge := hasSavedAtAux_le ha
            have he2 := beq_iff_eq.mp hc2
            have hpos : 0 < r1.byteWidth := by cases r1 <;> simp [SavedReg.byteWidth]
            omega
          · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hb
            obtain ⟨H, hR⟩ := ih (curOff + r'.byteWidth) (seen ||| r'.mask) hwf'.2 hsubRest ha hb
            refine ⟨ptsTo (frameBase + BitVec.ofNat 64 curOff) .full (r'.readBytes rb0) ∗ H, ?_⟩
            simp only [saveAreaStateOwnAux, hset', ↓reduceIte, hR]; sep_perm
  obtain ⟨H, hEq⟩ := hpair 0 0#24 chunks (FrameChunk.savedMask chunks) hwf (by simp) h1 h2
  have haddr : (frameBase + BitVec.ofNat 64 slotOff) + BitVec.ofNat 64 r1.byteWidth =
      frameBase + BitVec.ofNat 64 (slotOff + r1.byteWidth) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hle32 : r1.byteWidth + r2.byteWidth ≤ 2 ^ 64 := by cases r1 <;> cases r2 <;> simp [SavedReg.byteWidth]
  have hpt : ptsTo (frameBase + BitVec.ofNat 64 slotOff) .full
      (r1.readBytes rb0 ++ r2.readBytes rb0) =
      (ptsTo (frameBase + BitVec.ofNat 64 slotOff) .full (r1.readBytes rb0) ∗
       ptsTo (frameBase + BitVec.ofNat 64 (slotOff + r1.byteWidth)) .full (r2.readBytes rb0)) := by
    rw [ptsTo_append (by simp; exact hle32), SavedReg.length_readBytes, haddr]
  exact ⟨H, by simpa [saveAreaInit, saveAreaStateOwn, hpt, sepConj_assoc] using hEq⟩

/-- Focus a single initialized `.saved r` slot inside `saveAreaInit` for epilogue `LDR`. -/
theorem saveAreaInit_focus_one {flavor : AbiFlavor}
    (frameBase : BitVec 64) (rb0 : MachineRegs)
    {chunks : List FrameChunk} {slotOff : Nat} {r : SavedReg}
    (hwf : FrameChunk.wellFormedAux flavor 0#24 chunks = true)
    (h1 : FrameChunk.hasSavedAtAux 0 slotOff r chunks = true) :
    ∃ Hole : SepProp,
      saveAreaInit chunks frameBase rb0 =
        (ptsTo (frameBase + BitVec.ofNat 64 slotOff) .full (r.readBytes rb0) ∗ Hole) := by
  obtain ⟨H, hA, _⟩ := saveAreaStateOwnAux_focus_one frameBase rb0 (FrameChunk.savedMask chunks) hwf h1
  obtain ⟨hnz, hsub⟩ := hasSavedAtAux_mem_mask hwf h1
  have hset : ((FrameChunk.savedMask chunks &&& r.mask) != 0#24) = true := by
    rw [BitVec.and_comm, hsub]; exact bne_iff_ne.mpr hnz
  simp only [hset, ↓reduceIte] at hA
  exact ⟨H, hA⟩

/-! ## 3. Certified Prologue & Epilogue Execution Metatheorems (`Reaches`) -/

private theorem decodeAtBytes_eq {bytes : List (BitVec 8)} {off : Nat} {inst : Instr}
    (h : decodeAtBytes bytes off = some inst) :
    off % 4 = 0 ∧ off + 4 ≤ bytes.length ∧ Arm64.decode (word32OfBytesLE bytes off) = some inst := by
  unfold decodeAtBytes at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    exact ⟨hc.1, hc.2, AtomSep.FastDecode.decodeFastBytes4_sound _ _ _ _ _ h⟩
  · cases h

private theorem savedReg_mask_disjoint_sp (r : SavedReg) : (r.mask &&& spMask) = 0#24 := by
  unfold SavedReg.mask
  cases hb : r.bitIdx? with
  | none => rfl
  | some b =>
    have hbProps : b < 22 ∧ b ≠ 12 := by
      cases r with
      | gpr idx =>
        unfold SavedReg.bitIdx? at hb; dsimp only at hb
        split at hb
        · rename_i h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          injection hb with h; omega
        · split at hb
          · injection hb with h; omega
          · cases hb
      | dreg idx | qreg idx =>
        unfold SavedReg.bitIdx? at hb; dsimp only at hb
        split at hb
        · rename_i h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          injection hb with h; omega
        · cases hb
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, spMask]
    rw [bitMask_getLsbD 12 i (by omega) hi]
    by_cases hi12 : i = 12
    · subst hi12
      change ((bitMask b).getLsbD 12 && decide (12 = 12)) = false
      rw [bitMask_getLsbD b 12 (by omega) (by omega)]
      simp [Ne.symm hbProps.2]
    · simp [hi12]

private theorem regsMatchMask_with_sp {m : AbiRegMask} {rb0 rb : MachineRegs} (v : BitVec 64)
    (hspDisj : (m &&& spMask) = 0#24) (h : RegsMatchMask m rb0 rb) :
    RegsMatchMask m rb0 { rb with sp := v } := by
  intro b hb hm
  have hne12 : b ≠ 12 := by
    intro heq; subst heq
    have hz := congrArg (fun x => x.getLsbD 12) hspDisj
    rw [BitVec.getLsbD_and, hm] at hz
    exact absurd hz (by decide)
  have hprev := h b hb hm
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 => exact hprev
  | 12 => exact absurd rfl hne12
  | _ + 22 => omega

/-- Execute a verified prologue sequence in `Reaches`, transforming `saveAreaStateOwn ... saved`
    into `saveAreaInit chunks frameBase rb0` and advancing `pc` to `base + (off + 4 * ops.length)`. -/
theorem reaches_prologueSteps {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {base : BitVec 64} {bytes : List (BitVec 8)} {noReloc : Nat → Bool}
    {flavor : AbiFlavor} {frameSize : Nat} {chunks : List FrameChunk}
    {rb0 : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : CodeBytesInCtx ctx base bytes noReloc)
    (hwf : FrameChunk.wellFormedAux flavor 0#24 chunks = true)
    (hsp0 : rb0.sp.toNat % 16 = 0) :
    ∀ (ops : List PrologueOp) (off curSp : Nat) (saved clobbered : AbiRegMask) (rb : MachineRegs),
      checkPrologueSteps bytes noReloc frameSize chunks off curSp saved clobbered ops = true →
      curSp ≤ frameSize →
      curSp % 16 = 0 →
      rb.sp = rb0.sp - BitVec.ofNat 64 curSp →
      RegsMatchMask (~~~(clobbered ||| spMask)) rb0 rb →
      rb.simd = rb0.simd →
      Reaches onExit (base + BitVec.ofNat 64 (off + 4 * ops.length))
        (ctx ∗ regsOwn (applyPrologueOpsRegs ops rb) ∗
          saveAreaInit chunks (rb0.sp - BitVec.ofNat 64 frameSize) rb0 ∗ R)
        post →
      Reaches onExit (base + BitVec.ofNat 64 off)
        (ctx ∗ regsOwn rb ∗
          saveAreaStateOwn chunks (rb0.sp - BitVec.ofNat 64 frameSize) rb0 saved ∗ R)
        post
  | [], off, curSp, saved, _, rb, hchk, _, _, _, _, _, hcont => by
    unfold checkPrologueSteps at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨_, hsav⟩ := hchk
    simpa [applyPrologueOpsRegs, saveAreaInit, hsav] using hcont
  | op :: rest, off, curSp, saved, clobbered, rb, hchk, hle, hmod, hspEq, hmatch, hsimd, hcont => by
    unfold checkPrologueSteps at hchk
    split at hchk; · cases hchk
    rename_i hnr_f
    have hnr : noReloc off = true := by cases hn : noReloc off <;> simp [hn] at hnr_f ⊢
    cases hdec : decodeAtBytes bytes off with
    | none => simp [hdec] at hchk
    | some inst =>
      simp only [hdec] at hchk
      split at hchk; · cases hchk
      rename_i hcls_f
      have hcls : classifyPrologueInstr inst = some op := by
        cases hc : classifyPrologueInstr inst <;> simp [hc] at hcls_f ⊢
        simpa [hc] using hcls_f
      have hcpu := instrSupportedBy_of_classifyPrologue hcls
      obtain ⟨hoff4, hoffBnd, hwordDec⟩ := decodeAtBytes_eq hdec
      have hcw := hcode.2 off hoff4 hoffBnd hnr
      have hpcAlign : (base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
        have hk : off = 4 * (off / 4) := by omega
        rw [hk]; exact align4_add_mul4 hcode.1 (off / 4)
      have hpcNext : (base + BitVec.ofNat 64 off) + 4#64 = base + BitVec.ofNat 64 (off + 4) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hpcEnd : off + 4 * (op :: rest).length = (off + 4) + 4 * rest.length := by
        simp [List.length_cons]; omega
      rw [hpcEnd] at hcont
      have hrbSpMod : rb.sp.toNat % 16 = 0 := by
        rw [hspEq]; exact mod16_sub_ofNat hsp0 hmod
      have hspDisjClob : (~~~(clobbered ||| spMask) &&& spMask) = 0#24 := by bv_solve
      have hreadEq : ∀ (r : SavedReg), r.mask ≠ 0#24 → (clobbered &&& r.mask) = 0#24 →
          r.readBytes rb = r.readBytes rb0 := by
        intro r hnz hcl
        refine savedReg_readBytes_eq_of_regsMatchMask hnz ?_ hsimd
        refine regsMatchMask_mono ?_ hmatch
        have hds := savedReg_mask_disjoint_sp r
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hc := congrArg (fun x => x.getLsbD i) hcl
        have hd := congrArg (fun x => x.getLsbD i) hds
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
          BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hc hd ⊢
        cases hr : r.mask.getLsbD i <;> simp [hr] at hc hd ⊢
        exact ⟨hc, hd⟩
      cases op with
      | subSp k =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
        obtain ⟨⟨hle', hk16⟩, hrest⟩ := hchk
        obtain ⟨heval, _, _⟩ := classifyPrologue_subSp_sound hcls (base + BitVec.ofNat 64 off) rb
        refine Reaches.step_pure_in_ctx hcw hpcAlign hwordDec heval ?_ hcpu
        rw [hpcNext]
        have hsp' : { rb with sp := rb.sp - BitVec.ofNat 64 k }.sp =
            rb0.sp - BitVec.ofNat 64 (curSp + k) := by
          simp only [hspEq, BitVec.ofNat_add]; bv_solve
        exact reaches_prologueSteps hcode hwf hsp0 rest (off + 4) (curSp + k) saved clobbered
          { rb with sp := rb.sp - BitVec.ofNat 64 k } hrest hle' (by omega) hsp'
          (regsMatchMask_with_sp _ hspDisjClob hmatch) hsimd hcont
      | stpPre r1 r2 k =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hle', hk16⟩, _⟩, hnz1⟩, hnz2⟩, _⟩, hu1⟩, hu2⟩, hcl1⟩, hcl2⟩, hs1⟩, hs2⟩, hrest⟩ := hchk
        obtain ⟨hspAl, hwrite, _⟩ := classifyPrologue_stpPre_sound hcls (base + BitVec.ofNat 64 off) hrbSpMod
        have hr1Eq := hreadEq r1 hnz1 hcl1
        have hr2Eq := hreadEq r2 hnz2 hcl2
        rw [hr1Eq, hr2Eq] at hwrite
        obtain ⟨Hole, hPre, hPost⟩ := saveAreaStateOwn_focus_pair
          (rb0.sp - BitVec.ofNat 64 frameSize) rb0 saved hwf hs1 hs2 hu1 hu2
        have hea : rb.sp - BitVec.ofNat 64 k =
            (rb0.sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 (frameSize - (curSp + k)) := by
          have h1 : rb.sp - BitVec.ofNat 64 k = rb0.sp - BitVec.ofNat 64 (curSp + k) := by
            rw [hspEq, BitVec.ofNat_add]; bv_solve
          rw [h1]
          simpa using sp_sub_add_frame_eq rb0.sp (cur := curSp + k) (frame := frameSize) (off := 0) hle'
        rw [hea] at hwrite
        have hlen : (r1.readBytes rb0 ++ r2.readBytes rb0).length = r1.byteWidth + r2.byteWidth := by
          simp
        rw [hPre]
        refine Reaches.mono_pre (by sep_perm) ?_
        rw [← hlen]
        refine Reaches.step_evalMemWrite_uninit_in_ctx hcw hpcAlign hwordDec hspAl hwrite ?_ hcpu
        rw [hpcNext]
        have hsp' : { rb with sp := rb.sp - BitVec.ofNat 64 k }.sp =
            rb0.sp - BitVec.ofNat 64 (curSp + k) := by
          simp only [hspEq, BitVec.ofNat_add]; bv_solve
        have hnext := reaches_prologueSteps hcode hwf hsp0 rest (off + 4) (curSp + k)
          (saved ||| r1.mask ||| r2.mask) clobbered
          { rb with sp := rb.sp - BitVec.ofNat 64 k } hrest hle' (by omega) hsp'
          (regsMatchMask_with_sp _ hspDisjClob hmatch) hsimd hcont
        exact Reaches.mono_pre (by rw [hPost, ← hea]; sep_perm) hnext
      | strPre r k =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
        obtain ⟨⟨⟨⟨⟨⟨hle', hk16⟩, hnz⟩, hu⟩, hcl⟩, hs⟩, hrest⟩ := hchk
        obtain ⟨hspAl, hwrite, _⟩ := classifyPrologue_strPre_sound hcls (base + BitVec.ofNat 64 off) hrbSpMod
        rw [hreadEq r hnz hcl] at hwrite
        obtain ⟨Hole, hPre, hPost⟩ := saveAreaStateOwnAux_focus_one
          (rb0.sp - BitVec.ofNat 64 frameSize) rb0 saved hwf hs
        have hub : ((saved &&& r.mask) != 0#24) = false := by simp [hu]
        simp only [hub, Bool.false_eq_true, ↓reduceIte] at hPre
        have hea : rb.sp - BitVec.ofNat 64 k =
            (rb0.sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 (frameSize - (curSp + k)) := by
          have h1 : rb.sp - BitVec.ofNat 64 k = rb0.sp - BitVec.ofNat 64 (curSp + k) := by
            rw [hspEq, BitVec.ofNat_add]; bv_solve
          rw [h1]
          simpa using sp_sub_add_frame_eq rb0.sp (cur := curSp + k) (frame := frameSize) (off := 0) hle'
        rw [hea] at hwrite
        change Reaches _ _ (ctx ∗ regsOwn rb ∗ saveAreaStateOwnAux _ _ _ 0 _ ∗ R) _
        rw [hPre]
        refine Reaches.mono_pre (by sep_perm) ?_
        rw [← SavedReg.length_readBytes rb0 r]
        refine Reaches.step_evalMemWrite_uninit_in_ctx hcw hpcAlign hwordDec hspAl hwrite ?_ hcpu
        rw [hpcNext]
        have hsp' : { rb with sp := rb.sp - BitVec.ofNat 64 k }.sp =
            rb0.sp - BitVec.ofNat 64 (curSp + k) := by
          simp only [hspEq, BitVec.ofNat_add]; bv_solve
        have hnext := reaches_prologueSteps hcode hwf hsp0 rest (off + 4) (curSp + k)
          (saved ||| r.mask) clobbered
          { rb with sp := rb.sp - BitVec.ofNat 64 k } hrest hle' (by omega) hsp'
          (regsMatchMask_with_sp _ hspDisjClob hmatch) hsimd hcont
        exact Reaches.mono_pre (by simp only [saveAreaStateOwn]; rw [hPost, ← hea]; sep_perm) hnext
      | stpOff r1 r2 so =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hle', _⟩, hnz1⟩, hnz2⟩, _⟩, hu1⟩, hu2⟩, hcl1⟩, hcl2⟩, hs1⟩, hs2⟩, hrest⟩ := hchk
        obtain ⟨hspAl, hwrite, _⟩ := classifyPrologue_stpOff_sound hcls (base + BitVec.ofNat 64 off) hrbSpMod
        rw [hreadEq r1 hnz1 hcl1, hreadEq r2 hnz2 hcl2] at hwrite
        obtain ⟨Hole, hPre, hPost⟩ := saveAreaStateOwn_focus_pair
          (rb0.sp - BitVec.ofNat 64 frameSize) rb0 saved hwf hs1 hs2 hu1 hu2
        have hea : rb.sp + BitVec.ofNat 64 so =
            (rb0.sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 (frameSize - curSp + so) := by
          rw [hspEq]; exact sp_sub_add_frame_eq rb0.sp hle'
        rw [hea] at hwrite
        have hlen : (r1.readBytes rb0 ++ r2.readBytes rb0).length = r1.byteWidth + r2.byteWidth := by
          simp
        rw [hPre]
        refine Reaches.mono_pre (by sep_perm) ?_
        rw [← hlen]
        refine Reaches.step_evalMemWrite_uninit_in_ctx hcw hpcAlign hwordDec hspAl hwrite ?_ hcpu
        rw [hpcNext]
        have hnext := reaches_prologueSteps hcode hwf hsp0 rest (off + 4) curSp
          (saved ||| r1.mask ||| r2.mask) clobbered rb hrest hle hmod hspEq hmatch hsimd hcont
        exact Reaches.mono_pre (by rw [hPost, ← hea]; sep_perm) hnext
      | strOff r so =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
        obtain ⟨⟨⟨⟨⟨hle', hnz⟩, hu⟩, hcl⟩, hs⟩, hrest⟩ := hchk
        obtain ⟨hspAl, hwrite, _⟩ := classifyPrologue_strOff_sound hcls (base + BitVec.ofNat 64 off) hrbSpMod
        rw [hreadEq r hnz hcl] at hwrite
        obtain ⟨Hole, hPre, hPost⟩ := saveAreaStateOwnAux_focus_one
          (rb0.sp - BitVec.ofNat 64 frameSize) rb0 saved hwf hs
        have hub : ((saved &&& r.mask) != 0#24) = false := by simp [hu]
        simp only [hub, Bool.false_eq_true, ↓reduceIte] at hPre
        have hea : rb.sp + BitVec.ofNat 64 so =
            (rb0.sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 (frameSize - curSp + so) := by
          rw [hspEq]; exact sp_sub_add_frame_eq rb0.sp hle'
        rw [hea] at hwrite
        change Reaches _ _ (ctx ∗ regsOwn rb ∗ saveAreaStateOwnAux _ _ _ 0 _ ∗ R) _
        rw [hPre]
        refine Reaches.mono_pre (by sep_perm) ?_
        rw [← SavedReg.length_readBytes rb0 r]
        refine Reaches.step_evalMemWrite_uninit_in_ctx hcw hpcAlign hwordDec hspAl hwrite ?_ hcpu
        rw [hpcNext]
        have hnext := reaches_prologueSteps hcode hwf hsp0 rest (off + 4) curSp
          (saved ||| r.mask) clobbered rb hrest hle hmod hspEq hmatch hsimd hcont
        exact Reaches.mono_pre (by simp only [saveAreaStateOwn]; rw [hPost, ← hea]; sep_perm) hnext
      | pureInstr pinst =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨⟨_, _⟩, hrest⟩ := hchk
        obtain ⟨rfl, hpure⟩ := classifyPrologue_pure_sound hcls
        obtain ⟨rb', heval0, hevalAll, hpres, hsp', hsimd'⟩ := evalPureInstr?_of_isPcIndepPureNoSp hpure rb
        refine Reaches.step_pure_in_ctx hcw hpcAlign hwordDec (hevalAll (base + BitVec.ofNat 64 off)) ?_ hcpu
        rw [hpcNext]
        have happly : applyPrologueOpsRegs (.pureInstr inst :: rest) rb =
            applyPrologueOpsRegs rest rb' := by
          simp [applyPrologueOpsRegs, applyPrologueOpRegs, heval0]
        rw [happly] at hcont
        have hmatch' : RegsMatchMask (~~~((clobbered ||| instrWriteMask inst) ||| spMask)) rb0 rb' := by
          have h1 : RegsMatchMask (~~~((clobbered ||| instrWriteMask inst) ||| spMask)) rb0 rb :=
            regsMatchMask_mono (by bv_solve) hmatch
          have h2 : RegsMatchMask (~~~((clobbered ||| instrWriteMask inst) ||| spMask)) rb rb' :=
            regsMatchMask_mono (by bv_solve) hpres
          exact regsMatchMask_trans h1 h2
        exact reaches_prologueSteps hcode hwf hsp0 rest (off + 4) curSp saved
          (clobbered ||| instrWriteMask inst) rb' hrest hle hmod (hsp'.trans hspEq)
          hmatch' (hsimd'.trans hsimd) hcont

/-- Execute a verified epilogue sequence + terminating `RET x30` in `Reaches`, restoring every
    saved register from `saveAreaInit`, restoring `sp = rb0.sp`, jumping to `rb0.x30`, and
    establishing `CalleeSavedPreservedFor flavor rb0 rb'`. -/
theorem reaches_epilogueSteps {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {base : BitVec 64} {bytes : List (BitVec 8)} {noReloc : Nat → Bool}
    {flavor : AbiFlavor} {frameSize : Nat} {chunks : List FrameChunk} {retOff : Nat}
    {rb0 : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : CodeBytesInCtx ctx base bytes noReloc)
    (hwf : FrameChunk.wellFormedAux flavor 0#24 chunks = true)
    (hsp0 : rb0.sp.toNat % 16 = 0) :
    ∀ (ops : List EpilogueOp) (off curSp : Nat) (restored : AbiRegMask) (rb : MachineRegs),
      checkEpilogueSteps bytes noReloc flavor frameSize chunks retOff off curSp restored ops = true →
      curSp ≤ frameSize →
      curSp % 16 = 0 →
      (restored &&& spMask) = 0#24 →
      rb.sp = rb0.sp - BitVec.ofNat 64 curSp →
      RegsMatchMask restored rb0 rb →
      (∀ rbFinal,
        rbFinal = applyEpilogueOpsRegs rb0 ops rb →
        CalleeSavedPreservedFor flavor rb0 rbFinal →
        (ctx ∗ regsOwn rbFinal ∗ saveAreaInit chunks (rb0.sp - BitVec.ofNat 64 frameSize) rb0 ∗ R) ⊢
          |==> post rb0.x30) →
      Reaches onExit (base + BitVec.ofNat 64 off)
        (ctx ∗ regsOwn rb ∗ saveAreaInit chunks (rb0.sp - BitVec.ofNat 64 frameSize) rb0 ∗ R)
        post
  | [], off, curSp, restored, rb, hchk, _, _, _, hspEq, hmatch, hfin => by
    unfold checkEpilogueSteps at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨_, hspZero⟩, hreq⟩, hnr⟩, hdec⟩ := hchk
    obtain ⟨hoff4, hoffBnd, hwordDec⟩ := decodeAtBytes_eq hdec
    have hcw := hcode.2 off hoff4 hoffBnd hnr
    have hpcAlign : (base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
      have hk : off = 4 * (off / 4) := by omega
      rw [hk]; exact align4_add_mul4 hcode.1 (off / 4)
    have hspRestored : rb.sp = rb0.sp := by simpa [hspZero] using hspEq
    have hfull : RegsMatchMask (flavorRetMask flavor) rb0 rb := by
      intro b hb hbit
      by_cases hb12 : b = 12
      · subst hb12; exact hspRestored
      · have hrb : restored.getLsbD b = true := by
          have h1 := congrArg (fun x => x.getLsbD b) hreq
          have hreqBit : (flavorRetMask flavor &&& (~~~spMask)).getLsbD b = true := by
            rw [BitVec.getLsbD_and, hbit, BitVec.getLsbD_not, spMask, bitMask_getLsbD 12 b (by omega) (by omega)]
            simp [hb12, show b < 24 by omega]
          rw [BitVec.getLsbD_and, hreqBit] at h1
          cases hr : restored.getLsbD b <;> simp [hr] at h1 ⊢
        exact hmatch b hb hrb
    have hx30 : rb.x30 = rb0.x30 := hfull 11 (by omega) (by cases flavor <;> decide)
    have hcs : CalleeSavedPreservedFor flavor rb0 rb :=
      calleeSavedPreservedFor_of_regsMatchMask
        (regsMatchMask_mono (by cases flavor <;> decide) hfull)
    have heval : evalPureInstr? (base + BitVec.ofNat 64 off) (.ret (.gpr 30#5)) rb = some (rb.x30, rb) := rfl
    refine Reaches.step_pure_in_ctx hcw hpcAlign hwordDec heval ?_
    rw [hx30]
    exact Reaches.bupd_left (hfin rb rfl hcs)
      (Reaches.mono_post (fun pc' => pure_sepConj_elim_left fun hpc => hpc ▸ Entails.rfl)
        (Reaches.refl onExit rb0.x30 (post rb0.x30)))
  | op :: rest, off, curSp, restored, rb, hchk, hle, hmod, hspDisj, hspEq, hmatch, hfin => by
    unfold checkEpilogueSteps at hchk
    split at hchk; · cases hchk
    rename_i hnr_f
    have hnr : noReloc off = true := by cases hn : noReloc off <;> simp [hn] at hnr_f ⊢
    cases hdec : decodeAtBytes bytes off with
    | none => simp [hdec] at hchk
    | some inst =>
      simp only [hdec] at hchk
      split at hchk; · cases hchk
      rename_i hcls_f
      have hcls : classifyEpilogueInstr inst = some op := by
        cases hc : classifyEpilogueInstr inst <;> simp [hc] at hcls_f ⊢
        simpa [hc] using hcls_f
      have hcpu := instrSupportedBy_of_classifyEpilogue hcls
      obtain ⟨hoff4, hoffBnd, hwordDec⟩ := decodeAtBytes_eq hdec
      have hcw := hcode.2 off hoff4 hoffBnd hnr
      have hpcAlign : (base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
        have hk : off = 4 * (off / 4) := by omega
        rw [hk]; exact align4_add_mul4 hcode.1 (off / 4)
      have hpcNext : (base + BitVec.ofNat 64 off) + 4#64 = base + BitVec.ofNat 64 (off + 4) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hrbSpMod : rb.sp.toNat % 16 = 0 := by
        rw [hspEq]; exact mod16_sub_ofNat hsp0 hmod
      cases op with
      | addSp k =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
        obtain ⟨⟨hkLe, hk16⟩, hrest⟩ := hchk
        obtain ⟨heval, _, _⟩ := classifyEpilogue_addSp_sound hcls (base + BitVec.ofNat 64 off) rb
        refine Reaches.step_pure_in_ctx hcw hpcAlign hwordDec heval ?_ hcpu
        rw [hpcNext]
        have hsp' : { rb with sp := rb.sp + BitVec.ofNat 64 k }.sp =
            rb0.sp - BitVec.ofNat 64 (curSp - k) := by
          simp only [hspEq]; exact sp_sub_add_eq rb0.sp hkLe
        exact reaches_epilogueSteps hcode hwf hsp0 rest (off + 4) (curSp - k) restored
          { rb with sp := rb.sp + BitVec.ofNat 64 k } hrest (by omega) (by omega) hspDisj hsp'
          (regsMatchMask_with_sp _ hspDisj hmatch) hfin
      | ldpPost r1 r2 k =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hkLe⟩, hk16⟩, _⟩, _⟩, _⟩, _⟩, hs1⟩, hs2⟩, hrest⟩ := hchk
        obtain ⟨hspAl, _, haddr, hfinRead, _⟩ :=
          classifyEpilogue_ldpPost_sound hcls (base + BitVec.ofNat 64 off) (rb0 := rb0) hrbSpMod
        obtain ⟨Hole, hFocus⟩ := saveAreaInit_focus_pair
          (rb0.sp - BitVec.ofNat 64 frameSize) rb0 hwf hs1 hs2
        have hea : rb.sp = (rb0.sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 (frameSize - curSp) := by
          rw [hspEq]
          simpa using sp_sub_add_frame_eq rb0.sp (cur := curSp) (frame := frameSize) (off := 0) hle
        rw [hea] at haddr
        rw [hFocus]
        refine Reaches.mono_pre (by sep_perm) ?_
        refine Reaches.step_evalMemRead_in_ctx hcw hpcAlign hwordDec hspAl haddr (by simp) hfinRead ?_ hcpu
        rw [hpcNext]
        have hsp' : (applyEpilogueOpRegs rb0 (.ldpPost r1 r2 k) rb).sp =
            rb0.sp - BitVec.ofNat 64 (curSp - k) := by
          simp only [applyEpilogueOpRegs, savedReg_restoreFrom_sp, hspEq]
          exact sp_sub_add_eq rb0.sp hkLe
        have hdisj' : ((restored ||| r1.mask ||| r2.mask) &&& spMask) = 0#24 := by
          rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, hspDisj,
            savedReg_mask_disjoint_sp r1, savedReg_mask_disjoint_sp r2]; rfl
        have hmatch' : RegsMatchMask (restored ||| r1.mask ||| r2.mask) rb0
            (applyEpilogueOpRegs rb0 (.ldpPost r1 r2 k) rb) :=
          savedReg_restoreFrom_preserves _ rb0 r2
            (savedReg_restoreFrom_preserves _ rb0 r1 (regsMatchMask_with_sp _ hspDisj hmatch))
        have hnext := reaches_epilogueSteps (onExit := onExit) hcode hwf hsp0 rest (off + 4) (curSp - k)
          (restored ||| r1.mask ||| r2.mask) (applyEpilogueOpRegs rb0 (.ldpPost r1 r2 k) rb)
          hrest (by omega) (by omega) hdisj' hsp' hmatch' hfin
        exact Reaches.mono_pre (by rw [hFocus]; sep_perm) hnext
      | ldrPost r k =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
        obtain ⟨⟨⟨⟨⟨_, hkLe⟩, hk16⟩, _⟩, hs⟩, hrest⟩ := hchk
        obtain ⟨hspAl, _, haddr, hfinRead, _⟩ :=
          classifyEpilogue_ldrPost_sound hcls (base + BitVec.ofNat 64 off) (rb0 := rb0) hrbSpMod
        obtain ⟨Hole, hFocus⟩ := saveAreaInit_focus_one
          (rb0.sp - BitVec.ofNat 64 frameSize) rb0 hwf hs
        have hea : rb.sp = (rb0.sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 (frameSize - curSp) := by
          rw [hspEq]
          simpa using sp_sub_add_frame_eq rb0.sp (cur := curSp) (frame := frameSize) (off := 0) hle
        rw [hea] at haddr
        rw [hFocus]
        refine Reaches.mono_pre (by sep_perm) ?_
        refine Reaches.step_evalMemRead_in_ctx hcw hpcAlign hwordDec hspAl haddr (by simp) hfinRead ?_ hcpu
        rw [hpcNext]
        have hsp' : (applyEpilogueOpRegs rb0 (.ldrPost r k) rb).sp =
            rb0.sp - BitVec.ofNat 64 (curSp - k) := by
          simp only [applyEpilogueOpRegs, savedReg_restoreFrom_sp, hspEq]
          exact sp_sub_add_eq rb0.sp hkLe
        have hdisj' : ((restored ||| r.mask) &&& spMask) = 0#24 := by
          rw [BitVec.and_or_distrib_right, hspDisj, savedReg_mask_disjoint_sp r]; rfl
        have hmatch' : RegsMatchMask (restored ||| r.mask) rb0
            (applyEpilogueOpRegs rb0 (.ldrPost r k) rb) :=
          savedReg_restoreFrom_preserves _ rb0 r (regsMatchMask_with_sp _ hspDisj hmatch)
        have hnext := reaches_epilogueSteps (onExit := onExit) hcode hwf hsp0 rest (off + 4) (curSp - k)
          (restored ||| r.mask) (applyEpilogueOpRegs rb0 (.ldrPost r k) rb)
          hrest (by omega) (by omega) hdisj' hsp' hmatch' hfin
        exact Reaches.mono_pre (by rw [hFocus]; sep_perm) hnext
      | ldpOff r1 r2 so =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
        obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hs1⟩, hs2⟩, hrest⟩ := hchk
        obtain ⟨hspAl, _, haddr, hfinRead, _⟩ :=
          classifyEpilogue_ldpOff_sound hcls (base + BitVec.ofNat 64 off) (rb0 := rb0) hrbSpMod
        obtain ⟨Hole, hFocus⟩ := saveAreaInit_focus_pair
          (rb0.sp - BitVec.ofNat 64 frameSize) rb0 hwf hs1 hs2
        have hea : rb.sp + BitVec.ofNat 64 so =
            (rb0.sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 (frameSize - curSp + so) := by
          rw [hspEq]; exact sp_sub_add_frame_eq rb0.sp hle
        rw [hea] at haddr
        rw [hFocus]
        refine Reaches.mono_pre (by sep_perm) ?_
        refine Reaches.step_evalMemRead_in_ctx hcw hpcAlign hwordDec hspAl haddr (by simp) hfinRead ?_ hcpu
        rw [hpcNext]
        have hsp' : (applyEpilogueOpRegs rb0 (.ldpOff r1 r2 so) rb).sp =
            rb0.sp - BitVec.ofNat 64 curSp := by
          simp only [applyEpilogueOpRegs, savedReg_restoreFrom_sp, hspEq]
        have hdisj' : ((restored ||| r1.mask ||| r2.mask) &&& spMask) = 0#24 := by
          rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, hspDisj,
            savedReg_mask_disjoint_sp r1, savedReg_mask_disjoint_sp r2]; rfl
        have hmatch' : RegsMatchMask (restored ||| r1.mask ||| r2.mask) rb0
            (applyEpilogueOpRegs rb0 (.ldpOff r1 r2 so) rb) :=
          savedReg_restoreFrom_preserves _ rb0 r2
            (savedReg_restoreFrom_preserves _ rb0 r1 hmatch)
        have hnext := reaches_epilogueSteps (onExit := onExit) hcode hwf hsp0 rest (off + 4) curSp
          (restored ||| r1.mask ||| r2.mask) (applyEpilogueOpRegs rb0 (.ldpOff r1 r2 so) rb)
          hrest hle hmod hdisj' hsp' hmatch' hfin
        exact Reaches.mono_pre (by rw [hFocus]; sep_perm) hnext
      | ldrOff r so =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hchk
        obtain ⟨⟨⟨_, _⟩, hs⟩, hrest⟩ := hchk
        obtain ⟨hspAl, _, haddr, hfinRead, _⟩ :=
          classifyEpilogue_ldrOff_sound hcls (base + BitVec.ofNat 64 off) (rb0 := rb0) hrbSpMod
        obtain ⟨Hole, hFocus⟩ := saveAreaInit_focus_one
          (rb0.sp - BitVec.ofNat 64 frameSize) rb0 hwf hs
        have hea : rb.sp + BitVec.ofNat 64 so =
            (rb0.sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 (frameSize - curSp + so) := by
          rw [hspEq]; exact sp_sub_add_frame_eq rb0.sp hle
        rw [hea] at haddr
        rw [hFocus]
        refine Reaches.mono_pre (by sep_perm) ?_
        refine Reaches.step_evalMemRead_in_ctx hcw hpcAlign hwordDec hspAl haddr (by simp) hfinRead ?_ hcpu
        rw [hpcNext]
        have hsp' : (applyEpilogueOpRegs rb0 (.ldrOff r so) rb).sp =
            rb0.sp - BitVec.ofNat 64 curSp := by
          simp only [applyEpilogueOpRegs, savedReg_restoreFrom_sp, hspEq]
        have hdisj' : ((restored ||| r.mask) &&& spMask) = 0#24 := by
          rw [BitVec.and_or_distrib_right, hspDisj, savedReg_mask_disjoint_sp r]; rfl
        have hmatch' : RegsMatchMask (restored ||| r.mask) rb0
            (applyEpilogueOpRegs rb0 (.ldrOff r so) rb) :=
          savedReg_restoreFrom_preserves _ rb0 r hmatch
        have hnext := reaches_epilogueSteps (onExit := onExit) hcode hwf hsp0 rest (off + 4) curSp
          (restored ||| r.mask) (applyEpilogueOpRegs rb0 (.ldrOff r so) rb)
          hrest hle hmod hdisj' hsp' hmatch' hfin
        exact Reaches.mono_pre (by rw [hFocus]; sep_perm) hnext
      | pureInstr pinst =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨⟨_, hdisjRest⟩, hrest⟩ := hchk
        obtain ⟨rfl, hpure⟩ := classifyEpilogue_pure_sound hcls
        obtain ⟨rb', heval0, hevalAll, hpres, hsp', _⟩ := evalPureInstr?_of_isPcIndepPureNoSp hpure rb
        refine Reaches.step_pure_in_ctx hcw hpcAlign hwordDec (hevalAll (base + BitVec.ofNat 64 off)) ?_ hcpu
        rw [hpcNext]
        have happly : applyEpilogueOpsRegs rb0 (.pureInstr inst :: rest) rb =
            applyEpilogueOpsRegs rb0 rest rb' := by
          simp [applyEpilogueOpsRegs, applyEpilogueOpRegs, heval0]
        rw [happly] at hfin
        have hmatch' : RegsMatchMask restored rb0 rb' := by
          refine regsMatchMask_trans hmatch (regsMatchMask_mono ?_ hpres)
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have hd := congrArg (fun x => x.getLsbD i) hdisjRest
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
            hi, decide_true, Bool.true_and] at hd ⊢
          cases hr : restored.getLsbD i <;> simp [hr] at hd ⊢
          exact hd
        exact reaches_epilogueSteps hcode hwf hsp0 rest (off + 4) curSp restored rb'
          hrest hle hmod hspDisj (hsp'.trans hspEq) hmatch' hfin

/-! ## 4. One-Call `AbiCallOk` & `FnSpecAt` Frame-Stripping Metatheorems -/

/-- Canonical body-exit postcondition for `abiCallOk_of_frameCert`: the body may terminate at
    any certified epilogue `cert.epilogues[idx]` with `rb1` satisfying `BodyExitRegsOk`,
    reclaimable `|==> localFrameOwn cert.chunks frameBase`, and `spec.post rb0 (epi.epilogueRegs rb0 rb1)`. -/
@[expose] def frameBodyPost (base : BitVec 64) (cert : AbiFrameCert) (flavor : AbiFlavor)
    (subStack : Nat) (rb0 : MachineRegs) (post : MachineRegs → MachineRegs → SepProp)
    (pc' : BitVec 64) : SepProp :=
  ∃ₛ (idx : Nat) (epi : EpiloguePlan),
    ⌜cert.epilogues[idx]? = some epi ∧ pc' = base + BitVec.ofNat 64 epi.entryOff⌝ ∗
    ∃ₛ rb1 : MachineRegs,
      ⌜cert.BodyExitRegsOk flavor rb0 rb1⌝ ∗
      regsOwn rb1 ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
      (|==> localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize)) ∗
      post rb0 (AbiFrameCert.epilogueRegs epi rb0 rb1)

/-- Close a `Reaches` branch at epilogue `idx` of `cert` in one call. -/
theorem reaches_frameExit {onExit : ProcessOutcome → Prop}
    {base : BitVec 64} {cert : AbiFrameCert} {flavor : AbiFlavor}
    {subStack : Nat} {rb0 rb1 : MachineRegs}
    {post : MachineRegs → MachineRegs → SepProp}
    {P : SepProp} {idx : Nat} {epi : EpiloguePlan}
    (hepi : cert.epilogues[idx]? = some epi := by decide)
    (hok : cert.BodyExitRegsOk flavor rb0 rb1)
    (hframe : P ⊢
      |==> (regsOwn rb1 ∗
            StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
            (|==> localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize)) ∗
            post rb0 (AbiFrameCert.epilogueRegs epi rb0 rb1))) :
    Reaches onExit (base + BitVec.ofNat 64 epi.entryOff) P
      (frameBodyPost base cert flavor subStack rb0 post) := by
  refine Reaches.bupd_left hframe ?_
  refine Reaches.mono_post ?_ (Reaches.refl onExit (base + BitVec.ofNat 64 epi.entryOff) _)
  intro pc'
  refine pure_sepConj_elim_left fun hpc => ?_
  unfold frameBodyPost
  refine Entails.trans ?_ (sepExists_intro _ idx)
  refine Entails.trans ?_ (sepExists_intro _ epi)
  refine pure_sepConj_intro_left ⟨hepi, hpc⟩ ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  exact pure_sepConj_intro_left hok Entails.rfl

/-- Master `AbiCallOk` frame-stripping metatheorem over `CodeBytesInCtx`:
    automatically executes the prologue, frames out `saveAreaInit`, executes ANY certified
    epilogue + `RET`, reclaims the stack back into `StackBelow rb0.sp cap`, and discharges
    `CalleeSavedPreservedFor flavor`! -/
theorem abiCallOk_of_frameCert_bytes {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {base : BitVec 64} {bytes : List (BitVec 8)} {noReloc : Nat → Bool}
    {spec : AbiSpec} {flavor : AbiFlavor}
    {cert : AbiFrameCert} {subStack : Nat}
    (hcert : checkAbiFrameBytes bytes noReloc flavor cert = true)
    (hcode : CodeBytesInCtx ctx base bytes noReloc)
    (hneed : cert.frameSize + subStack ≤ spec.stackNeed)
    (hbody : ∀ rb0 : MachineRegs,
      rb0.sp.toNat % 16 = 0 →
      cert.frameSize ≤ rb0.sp.toNat →
      Reaches onExit (base + BitVec.ofNat 64 cert.bodyEntry)
        (ctx ∗ regsOwn (cert.prologueRegs rb0) ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
          localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) ∗
          spec.pre rb0)
        (frameBodyPost base cert flavor subStack rb0 spec.post)) :
    AbiCallOk onExit base ctx spec flavor := by
  have hcert' := hcert
  unfold checkAbiFrameBytes at hcert'
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hcert'
  obtain ⟨⟨⟨⟨⟨⟨hmod16, hlt48⟩, htot⟩, hwf⟩, hbodyOff⟩, hpro⟩, hepis⟩ := hcert'
  have hspecEq : { { spec with stackNeed := cert.frameSize + subStack } with stackNeed := spec.stackNeed } = spec := by
    cases spec; rfl
  rw [← hspecEq]
  refine AbiCallOk.mono_stackNeed (spec := { spec with stackNeed := cert.frameSize + subStack }) hneed
    (AbiCallOk.of_exact_stack fun rb0 hsp0 => ?_)
  dsimp only
  -- Split `StackBelow rb0.sp (cert.frameSize + subStack)` once into `subStack` + `frameSize`
  have hleCap : cert.frameSize ≤ cert.frameSize + subStack := Nat.le_add_right _ _
  have halloc : (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (cert.frameSize + subStack) ∗ spec.pre rb0) ⊢
      (⌜cert.frameSize ≤ rb0.sp.toNat⌝ ∗
        ctx ∗ regsOwn rb0 ∗
        saveAreaStateOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) rb0 0#24 ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
         localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) ∗
         spec.pre rb0)) := by
    refine Entails.trans (by sep_perm : _ ⊢ StackBelow rb0.sp (cert.frameSize + subStack) ∗ (ctx ∗ regsOwn rb0 ∗ spec.pre rb0)) ?_
    refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc hleCap)) ?_
    have hsubEq : cert.frameSize + subStack - cert.frameSize = subStack := by omega
    rw [hsubEq, ptsToUninit_eq_localFrame_sep_saveUninit (rb0.sp - BitVec.ofNat 64 cert.frameSize) rb0 htot (by omega)]
    sep_perm
  refine Reaches.mono_pre halloc (Reaches.pure_left fun hspBnd => ?_)
  have hpc0 : base = base + BitVec.ofNat 64 0 := (BitVec.add_zero base).symm
  rw [hpc0]
  -- Step 1: Execute the entire prologue, framing out `(StackBelow ... subStack ∗ localFrameOwn ∗ spec.pre rb0)`
  refine reaches_prologueSteps hcode hwf hsp0 cert.prologueOps 0 0 0#24 0#24 rb0 hpro
    (Nat.zero_le _) (by decide) (by simp) (regsMatchMask_refl _ rb0) rfl ?_
  rw [Nat.zero_add, ← hbodyOff]
  -- Step 2: Frame `ctx ∗ saveAreaInit` across the body (duplicating persistent `ctx`) and bind!
  have hbodyFramed := Reaches.frame (ctx ∗ saveAreaInit cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) rb0)
    (hbody rb0 hsp0 hspBnd)
  have hdupCtx :
      (ctx ∗ regsOwn (cert.prologueRegs rb0) ∗
        saveAreaInit cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) rb0 ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
         localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) ∗
         spec.pre rb0)) ⊢
      ((ctx ∗ regsOwn (cert.prologueRegs rb0) ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
        localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) ∗
        spec.pre rb0) ∗
       (ctx ∗ saveAreaInit cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) rb0)) := by
    rw [pers_dup_left ctx]
    sep_perm
  refine Reaches.mono_pre hdupCtx ?_
  refine Reaches.bind hbodyFramed fun pc' => ?_
  -- Step 3: Unpack which epilogue `epi` the body reached and execute it + `RET` + reclaim stack!
  unfold frameBodyPost
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun idx => ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun epi => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun hEpi => ?_
  rcases hEpi with ⟨hepiGet, hpcEq⟩
  rw [hpcEq]
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb1 => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun hBodyOk => ?_
  rcases hBodyOk with ⟨hsp1, hmatch1⟩
  -- Eliminate `|==> localFrameOwn` before stepping the epilogue
  refine Reaches.bupd_left
    (Entails.trans (by sep_perm : _ ⊢ (|==> localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize)) ∗ _)
      (bupd_frame_r _ _)) ?_
  have hepiMem : epi ∈ cert.epilogues := List.mem_of_getElem? hepiGet
  have hepiChk := hepis epi hepiMem
  obtain ⟨⟨_, _⟩, hepiSteps⟩ := hepiChk
  have hspDisj : (cert.bodyPreservedMask flavor &&& spMask) = 0#24 := by
    unfold AbiFrameCert.bodyPreservedMask; bv_solve
  refine Reaches.mono_pre (by sep_perm)
    (reaches_epilogueSteps
      (R := localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) ∗
            StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
            spec.post rb0 (AbiFrameCert.epilogueRegs epi rb0 rb1))
      hcode hwf hsp0 epi.ops epi.entryOff cert.frameSize
      (cert.bodyPreservedMask flavor) rb1 hepiSteps (Nat.le_refl _) hmod16 hspDisj hsp1 hmatch1 ?_)
  intro rbFinal hrbFinal hcs
  subst hrbFinal
  -- Reclaim `localFrameOwn ∗ saveAreaInit` → `|==> ptsToUninit` → `StackBelow rb0.sp (cert.frameSize + subStack)`!
  have hrecl : (localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) ∗
      saveAreaInit cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) rb0) ⊢
      |==> ptsToUninit (rb0.sp - BitVec.ofNat 64 cert.frameSize) cert.frameSize :=
    reclaim_frame_to_ptsToUninit (rb0.sp - BitVec.ofNat 64 cert.frameSize) rb0 htot (by omega)
  have hstk : (StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
      ptsToUninit (rb0.sp - BitVec.ofNat 64 cert.frameSize) cert.frameSize) =
      StackBelow rb0.sp (cert.frameSize + subStack) := by
    have h1 := stackBelow_free_uninit (sp := rb0.sp) (rem := subStack) (frame := cert.frameSize) hspBnd
    simpa [Nat.add_comm] using h1
  refine Entails.trans (by sep_perm : _ ⊢
      (localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) ∗
        saveAreaInit cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) rb0) ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
        regsOwn (AbiFrameCert.epilogueRegs epi rb0 rb1) ∗
        spec.post rb0 (AbiFrameCert.epilogueRegs epi rb0 rb1) ∗ ctx)) ?_
  refine Entails.trans (sepConj_mono_left _ hrecl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  refine Entails.trans (by sep_perm : _ ⊢
      (StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 cert.frameSize) cert.frameSize) ∗
      regsOwn (AbiFrameCert.epilogueRegs epi rb0 rb1) ∗
      spec.post rb0 (AbiFrameCert.epilogueRegs epi rb0 rb1) ∗ ctx) ?_
  rw [hstk]
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ (AbiFrameCert.epilogueRegs epi rb0 rb1))
  refine pure_sepConj_intro_left hcs ?_
  refine Entails.trans (by sep_perm : _ ⊢
      (regsOwn (AbiFrameCert.epilogueRegs epi rb0 rb1) ∗
       StackBelow rb0.sp (cert.frameSize + subStack) ∗
       spec.post rb0 (AbiFrameCert.epilogueRegs epi rb0 rb1)) ∗ ctx) ?_
  exact sepConj_elim_left _ _

/-- Master `AbiCallOk` frame-stripping metatheorem directly over `CodeAtomLoaded atom pl`!
    Eliminates `AbiCallOk.of_exact_stack`, `sym_stack_alloc`, all prologue `sym_steps`,
    dead `CalleeSavedAt` framing across the body, all epilogue `sym_steps`, `sym_stack_free`,
    and `sym_ret!` in one certified theorem call. -/
theorem abiCallOk_of_frameCert {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {spec : AbiSpec} {flavor : AbiFlavor}
    {cert : AbiFrameCert} {subStack : Nat}
    (hcert : checkAbiFrameAtom atom flavor cert = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hneed : cert.frameSize + subStack ≤ spec.stackNeed := by omega)
    (hbody : ∀ rb0 : MachineRegs,
      rb0.sp.toNat % 16 = 0 →
      cert.frameSize ≤ rb0.sp.toNat →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 cert.bodyEntry)
        (ctx ∗ regsOwn (cert.prologueRegs rb0) ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
          localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) ∗
          spec.pre rb0)
        (frameBodyPost (pl.atomAddr atom.id) cert flavor subStack rb0 spec.post)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec flavor := by
  unfold checkAbiFrameAtom at hcert
  simp only [Bool.and_eq_true, beq_iff_eq] at hcert
  obtain ⟨halign_atom, hbytes⟩ := hcert
  refine AbiCallOk.def_iff.mpr fun rb cap hsp hcap => ?_
  have hbnd : ctx ⊢ ⌜(pl.atomAddr atom.id).toNat % 4 = 0⌝ := by
    refine Entails.trans hcode (Entails.trans (codeAtomLoaded_bounds atom pl) ?_)
    exact pure_elim fun ⟨_, hbase_al, _⟩ =>
      pure_intro (Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr halign_atom)
        (Nat.dvd_iff_mod_eq_zero.mpr hbase_al)))
  refine Reaches.assert_pure (Entails.trans (sepConj_elim_left _ _) hbnd) fun hbase4 => ?_
  exact AbiCallOk.def_iff.mp
    (abiCallOk_of_frameCert_bytes hbytes (codeBytesInCtx_of_codeAtom hcode halign_atom hbase4) hneed hbody)
    rb cap hsp hcap

/-- One-call V2 `FnSpecAt` frame-stripping metatheorem directly over `CodeAtomLoaded atom pl`. -/
theorem fnSpecAt_of_frameCert {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {spec : CallSpec}
    {cert : AbiFrameCert} {subStack : Nat}
    (hcert : checkAbiFrameAtom atom spec.sig.flavor cert = true := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hneed : cert.frameSize + subStack ≤ spec.sig.stackNeed := by omega)
    (hbody : ∀ rb0 : MachineRegs,
      rb0.sp.toNat % 16 = 0 →
      cert.frameSize ≤ rb0.sp.toNat →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 cert.bodyEntry)
        (ctx ∗ regsOwn (cert.prologueRegs rb0) ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
          localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) ∗
          spec.pre (spec.sig.readArgs rb0))
        (frameBodyPost (pl.atomAddr atom.id) cert spec.sig.flavor subStack rb0
          (fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb')))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) spec :=
  fnSpecAt_of_abiCallOk (abiCallOk_of_frameCert hcert hcode hneed hbody)

/-! ## 5. Ergonomic `BodyExitRegsOk` Helpers -/

/-- Discharge `cert.BodyExitRegsOk flavor rb0 rb1` field-by-field; every saved register has its
    bit cleared in `bodyPreservedMask` (discharged automatically by `cases h`) and every unmodified
    unsaved register is discharged automatically by `rfl`. -/
theorem bodyExitRegsOk_of_fields {cert : AbiFrameCert} {flavor : AbiFlavor}
    {rb0 rb1 : MachineRegs}
    (hsp : rb1.sp = rb0.sp - BitVec.ofNat 64 cert.frameSize)
    (h19 : (cert.bodyPreservedMask flavor).getLsbD 0 = true → rb1.x19 = rb0.x19 := by intro h; first | rfl | cases h)
    (h20 : (cert.bodyPreservedMask flavor).getLsbD 1 = true → rb1.x20 = rb0.x20 := by intro h; first | rfl | cases h)
    (h21 : (cert.bodyPreservedMask flavor).getLsbD 2 = true → rb1.x21 = rb0.x21 := by intro h; first | rfl | cases h)
    (h22 : (cert.bodyPreservedMask flavor).getLsbD 3 = true → rb1.x22 = rb0.x22 := by intro h; first | rfl | cases h)
    (h23 : (cert.bodyPreservedMask flavor).getLsbD 4 = true → rb1.x23 = rb0.x23 := by intro h; first | rfl | cases h)
    (h24 : (cert.bodyPreservedMask flavor).getLsbD 5 = true → rb1.x24 = rb0.x24 := by intro h; first | rfl | cases h)
    (h25 : (cert.bodyPreservedMask flavor).getLsbD 6 = true → rb1.x25 = rb0.x25 := by intro h; first | rfl | cases h)
    (h26 : (cert.bodyPreservedMask flavor).getLsbD 7 = true → rb1.x26 = rb0.x26 := by intro h; first | rfl | cases h)
    (h27 : (cert.bodyPreservedMask flavor).getLsbD 8 = true → rb1.x27 = rb0.x27 := by intro h; first | rfl | cases h)
    (h28 : (cert.bodyPreservedMask flavor).getLsbD 9 = true → rb1.x28 = rb0.x28 := by intro h; first | rfl | cases h)
    (h29 : (cert.bodyPreservedMask flavor).getLsbD 10 = true → rb1.x29 = rb0.x29 := by intro h; first | rfl | cases h)
    (h30 : (cert.bodyPreservedMask flavor).getLsbD 11 = true → rb1.x30 = rb0.x30 := by intro h; first | rfl | cases h)
    (h18 : (cert.bodyPreservedMask flavor).getLsbD 13 = true → rb1.x18 = rb0.x18 := by intro h; first | rfl | cases h)
    (hd8 : (cert.bodyPreservedMask flavor).getLsbD 14 = true → rb1.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 := by intro h; first | rfl | cases h)
    (hd9 : (cert.bodyPreservedMask flavor).getLsbD 15 = true → rb1.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 := by intro h; first | rfl | cases h)
    (hd10 : (cert.bodyPreservedMask flavor).getLsbD 16 = true → rb1.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 := by intro h; first | rfl | cases h)
    (hd11 : (cert.bodyPreservedMask flavor).getLsbD 17 = true → rb1.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 := by intro h; first | rfl | cases h)
    (hd12 : (cert.bodyPreservedMask flavor).getLsbD 18 = true → rb1.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 := by intro h; first | rfl | cases h)
    (hd13 : (cert.bodyPreservedMask flavor).getLsbD 19 = true → rb1.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 := by intro h; first | rfl | cases h)
    (hd14 : (cert.bodyPreservedMask flavor).getLsbD 20 = true → rb1.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 := by intro h; first | rfl | cases h)
    (hd15 : (cert.bodyPreservedMask flavor).getLsbD 21 = true → rb1.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 := by intro h; first | rfl | cases h) :
    cert.BodyExitRegsOk flavor rb0 rb1 := by
  refine ⟨hsp, fun b hb hbit => ?_⟩
  match b with
  | 0 => exact h19 hbit | 1 => exact h20 hbit | 2 => exact h21 hbit | 3 => exact h22 hbit
  | 4 => exact h23 hbit | 5 => exact h24 hbit | 6 => exact h25 hbit | 7 => exact h26 hbit
  | 8 => exact h27 hbit | 9 => exact h28 hbit | 10 => exact h29 hbit | 11 => exact h30 hbit
  | 12 =>
    have hsp0 : (cert.bodyPreservedMask flavor &&& spMask) = 0#24 := by
      unfold AbiFrameCert.bodyPreservedMask; bv_solve
    have hz := congrArg (fun x => x.getLsbD 12) hsp0
    rw [BitVec.getLsbD_and, hbit] at hz
    exact absurd hz (by decide)
  | 13 => exact h18 hbit | 14 => exact hd8 hbit | 15 => exact hd9 hbit | 16 => exact hd10 hbit
  | 17 => exact hd11 hbit | 18 => exact hd12 hbit | 19 => exact hd13 hbit
  | 20 => exact hd14 hbit | 21 => exact hd15 hbit | _ + 22 => omega

/-- Lift a callee's `CalleeSavedPreservedFor flavor rbMid rb1` across `BodyExitRegsOk`:
    if `rbMid` preserved all unsaved callee-saved registers from `rb0` (e.g., at a `BL` site)
    and `CalleeSavedPreservedFor flavor rbMid rb1` holds (with `x30` saved by `cert` or restored),
    then `rb1` satisfies `BodyExitRegsOk`. -/
theorem bodyExitRegsOk_of_calleeSaved {cert : AbiFrameCert} {flavor : AbiFlavor}
    {rb0 rbMid rb1 : MachineRegs}
    (hmid : RegsMatchMask (cert.bodyPreservedMask flavor) rb0 rbMid)
    (hcs : CalleeSavedPreservedFor flavor rbMid rb1)
    (hsp : rb1.sp = rb0.sp - BitVec.ofNat 64 cert.frameSize)
    (hx30 : (cert.bodyPreservedMask flavor).getLsbD 11 = true → rb1.x30 = rb0.x30 := by
      intro h; cases h) :
    cert.BodyExitRegsOk flavor rb0 rb1 := by
  refine ⟨hsp, fun b hb hbit => ?_⟩
  by_cases hb11 : b = 11
  · subst hb11; exact hx30 hbit
  · have hcsMask := regsMatchMask_of_calleeSavedPreservedFor hcs
    have hbitCs : (flavorRequiredMask flavor).getLsbD b = true := by
      unfold AbiFrameCert.bodyPreservedMask at hbit
      have hsub : ((flavorRetMask flavor &&& (~~~spMask)) &&& (~~~bitMask 11)) &&&
          flavorRequiredMask flavor =
          ((flavorRetMask flavor &&& (~~~spMask)) &&& (~~~bitMask 11)) := by
        cases flavor <;> decide
      have h1 := congrArg (fun x => x.getLsbD b) hsub
      have hlt24 : b < 24 := by omega
      have hnb11 : (bitMask 11).getLsbD b = false := by
        rw [bitMask_getLsbD 11 b (by omega) hlt24]; simp [hb11]
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hlt24, decide_true, Bool.true_and,
        Bool.and_eq_true, Bool.not_eq_true'] at hbit h1
      have hret : (flavorRetMask flavor).getLsbD b = true := hbit.1.1
      have hspb : spMask.getLsbD b = false := hbit.1.2
      simp only [hret, hspb, hnb11, Bool.not_false, Bool.and_true, Bool.true_and] at h1
      exact h1
    match b with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
    | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 =>
      exact (hcsMask _ hb hbitCs).trans (hmid _ hb hbit)
    | _ + 22 => omega

/-- One-line `BodyExitRegsOk` discharge after `sym_call` (which substitutes GPR callee-saved
    equalities directly into `regsOwn` while leaving `d8..d15` in `hcs`). -/
theorem bodyExitRegsOk_of_symCall {cert : AbiFrameCert}
    {rb0 rbMid rbRet rb1 : MachineRegs}
    (hsp : rb1.sp = rb0.sp - BitVec.ofNat 64 cert.frameSize)
    (hcs : CalleeSavedPreserved rbMid rbRet)
    (hx19 : (cert.bodyPreservedMask .sysv).getLsbD 0 = true → rb1.x19 = rb0.x19 := by
      intro h; first | rfl | cases h)
    (hx20 : (cert.bodyPreservedMask .sysv).getLsbD 1 = true → rb1.x20 = rb0.x20 := by
      intro h; first | rfl | cases h)
    (hx21 : (cert.bodyPreservedMask .sysv).getLsbD 2 = true → rb1.x21 = rb0.x21 := by
      intro h; first | rfl | cases h)
    (hx22 : (cert.bodyPreservedMask .sysv).getLsbD 3 = true → rb1.x22 = rb0.x22 := by
      intro h; first | rfl | cases h)
    (hx23 : (cert.bodyPreservedMask .sysv).getLsbD 4 = true → rb1.x23 = rb0.x23 := by
      intro h; first | rfl | cases h)
    (hx24 : (cert.bodyPreservedMask .sysv).getLsbD 5 = true → rb1.x24 = rb0.x24 := by
      intro h; first | rfl | cases h)
    (hx25 : (cert.bodyPreservedMask .sysv).getLsbD 6 = true → rb1.x25 = rb0.x25 := by
      intro h; first | rfl | cases h)
    (hx26 : (cert.bodyPreservedMask .sysv).getLsbD 7 = true → rb1.x26 = rb0.x26 := by
      intro h; first | rfl | cases h)
    (hx27 : (cert.bodyPreservedMask .sysv).getLsbD 8 = true → rb1.x27 = rb0.x27 := by
      intro h; first | rfl | cases h)
    (hx28 : (cert.bodyPreservedMask .sysv).getLsbD 9 = true → rb1.x28 = rb0.x28 := by
      intro h; first | rfl | cases h)
    (hx29 : (cert.bodyPreservedMask .sysv).getLsbD 10 = true → rb1.x29 = rb0.x29 := by
      intro h; first | rfl | cases h)
    (hx30 : (cert.bodyPreservedMask .sysv).getLsbD 11 = true → rb1.x30 = rb0.x30 := by
      intro h; first | rfl | cases h)
    (hx18 : (cert.bodyPreservedMask .sysv).getLsbD 13 = true → rb1.x18 = rb0.x18 := by
      intro h; first | rfl | cases h)
    (hd8 : rb1.simd.v8.truncate 64 = rbRet.simd.v8.truncate 64 := by rfl)
    (hd9 : rb1.simd.v9.truncate 64 = rbRet.simd.v9.truncate 64 := by rfl)
    (hd10 : rb1.simd.v10.truncate 64 = rbRet.simd.v10.truncate 64 := by rfl)
    (hd11 : rb1.simd.v11.truncate 64 = rbRet.simd.v11.truncate 64 := by rfl)
    (hd12 : rb1.simd.v12.truncate 64 = rbRet.simd.v12.truncate 64 := by rfl)
    (hd13 : rb1.simd.v13.truncate 64 = rbRet.simd.v13.truncate 64 := by rfl)
    (hd14 : rb1.simd.v14.truncate 64 = rbRet.simd.v14.truncate 64 := by rfl)
    (hd15 : rb1.simd.v15.truncate 64 = rbRet.simd.v15.truncate 64 := by rfl)
    (hm8 : rbMid.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 := by rfl)
    (hm9 : rbMid.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 := by rfl)
    (hm10 : rbMid.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 := by rfl)
    (hm11 : rbMid.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 := by rfl)
    (hm12 : rbMid.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 := by rfl)
    (hm13 : rbMid.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 := by rfl)
    (hm14 : rbMid.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 := by rfl)
    (hm15 : rbMid.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 := by rfl) :
    cert.BodyExitRegsOk .sysv rb0 rb1 :=
  bodyExitRegsOk_of_fields hsp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hx30 hx18
    (fun _ => hd8.trans (hcs.d8_eq.trans hm8))
    (fun _ => hd9.trans (hcs.d9_eq.trans hm9))
    (fun _ => hd10.trans (hcs.d10_eq.trans hm10))
    (fun _ => hd11.trans (hcs.d11_eq.trans hm11))
    (fun _ => hd12.trans (hcs.d12_eq.trans hm12))
    (fun _ => hd13.trans (hcs.d13_eq.trans hm13))
    (fun _ => hd14.trans (hcs.d14_eq.trans hm14))
    (fun _ => hd15.trans (hcs.d15_eq.trans hm15))

/-- Ergonomic `reaches_frameExit` specialization matching the exact `(ctx ∗ regsOwn rb1 ∗
    StackBelow ... ∗ R)` state left by `sym_steps` / `sym_call`, automatically inferring `rb1`
    and dropping `ctx`, `regsOwn rb1`, and `StackBelow`. -/
theorem reaches_frameExit_ctx {onExit : ProcessOutcome → Prop}
    {base : BitVec 64} {cert : AbiFrameCert} {flavor : AbiFlavor}
    {subStack : Nat} {rb0 rb1 : MachineRegs}
    {post : MachineRegs → MachineRegs → SepProp}
    {ctx R : SepProp} {idx : Nat} {epi : EpiloguePlan}
    (hepi : cert.epilogues[idx]? = some epi := by decide)
    (hok : cert.BodyExitRegsOk flavor rb0 rb1)
    (hrest : R ⊢
      |==> ((|==> localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize)) ∗
            post rb0 (AbiFrameCert.epilogueRegs epi rb0 rb1))) :
    Reaches onExit (base + BitVec.ofNat 64 epi.entryOff)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗ R)
      (frameBodyPost base cert flavor subStack rb0 post) := by
  refine reaches_frameExit (cert := cert) (epi := epi) (idx := idx) hepi hok ?_
  refine Entails.trans (sepConj_elim_right ctx _) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hrest)) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) ?_
  exact bupd_frame_l _ _

/-- Ergonomic `reaches_frameExit_ctx` when the local frame ownership `localFrameOwn` is already
    in the state as the next conjunct (`ctx ∗ regsOwn rb1 ∗ StackBelow ... ∗ localFrameOwn ... ∗ R`). -/
theorem reaches_frameExit_withLocal {onExit : ProcessOutcome → Prop}
    {base : BitVec 64} {cert : AbiFrameCert} {flavor : AbiFlavor}
    {subStack : Nat} {rb0 rb1 : MachineRegs}
    {post : MachineRegs → MachineRegs → SepProp}
    {ctx R : SepProp} {idx : Nat} {epi : EpiloguePlan}
    (hepi : cert.epilogues[idx]? = some epi := by decide)
    (hok : cert.BodyExitRegsOk flavor rb0 rb1)
    (hpost : R ⊢ |==> post rb0 (AbiFrameCert.epilogueRegs epi rb0 rb1)) :
    Reaches onExit (base + BitVec.ofNat 64 epi.entryOff)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
        localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) ∗ R)
      (frameBodyPost base cert flavor subStack rb0 post) := by
  refine reaches_frameExit_ctx (cert := cert) (epi := epi) (idx := idx) hepi hok ?_
  refine Entails.trans (sepConj_mono (bupd_intro _) hpost) ?_
  exact bupd_frame_l _ _

end ProofLib.Arm64.ABI.Frame
