/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5

/-!
# ProofLib V5 Single-Block & Multi-Block Patch Transfer (`V5Patch`)

Certifies `checkArm64AtomNoTpidr atom' ccTable hints fn' = true` for a mutated
`atom'` and `fn'` from a pre-certified clean `checkArm64AtomNoTpidr atom ccTable
hints fn = true` by checking ONLY the patched block(s). Also provides per-block
congruence, `wpBlockTerm` block-graph transfer, dead-block `FnRefinesTerm`, and
L2 `raiseFn` preservation/lifting lemmas.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Tier1a.V5Patch

open _root_.Arm64 (word32OfBytesLE)
open AtomSep (AbiFlavor Entails SepPersistent SepProp)
open AtomSep.ObjLink (
  AtomId CodeAtom RelocSite relaxableAdrpAddAt relaxableAdrpAddWords
  relaxableGotPairAt relaxableGotPairWords relaxableTlsIePairAt
  relaxableTlsIePairWords relocSiteAt
)
open ProofLib.V4 (
  AllocaId BlockId CallConv CallConvTable FnRefinesTerm LeakModel MachCFG Op Term
  Ty V4Arch V4Block V4Fn Val wpBlockStep wpBlockTerm wpBlockTerm_ind
  wpBlockTerm_unfold wpOps wpOps_mono wpTerm
)
open ProofLib.V4.L1 (LocMap PreservedMap SavedLocState)
open ProofLib.V4.L2 (
  L2Hints fnHasSyscall raiseBlock raiseFn raiseFn_blocks_eq_map raiseFn_meta
  raiseFn_refines_term
)
open ProofLib.Arm64.V4 (
  Arm64AbiLowerSoundTermNoTpidrWith Arm64AtomBlockHint Arm64AtomHints
  Arm64EnvCtx Arm64Loc Arm64StepState NonRelocStepRes arm64V4Arch
  checkArm64Atom checkArm64AtomAdrpAddRem checkArm64AtomAdrpGotRem
  checkArm64AtomBlock checkArm64AtomBlockInsns checkArm64AtomBlockInsnsFastLoop
  checkArm64AtomBlocksAux checkArm64AtomGoMultiInsnFast checkArm64AtomGotLdrRem
  checkArm64AtomGotPairRem checkArm64AtomHeaderFor checkArm64AtomJumpTableRem
  checkArm64AtomLdstLo12ExtRem checkArm64AtomLdstLo12Rem
  checkArm64AtomNonRelocStepFast checkArm64AtomNoTpidr checkArm64AtomSelfAdr
  checkArm64AtomSelfCall checkArm64AtomSingleAddLo12Rem
  checkArm64AtomSingleAdrpRem checkArm64AtomStackProbeFast
  checkArm64AtomStandaloneRelocRem checkArm64AtomSwitch checkArm64AtomSwitchFast
  checkArm64AtomTlsDesc checkAtomNoTpidr checkAtomNoTpidrBlockInsns
  checkAtomNoTpidrBlockInsnsSlow checkAtomNoTpidrBlockInsns_eq_true_iff
  decodeNoRelocAtFast frameChunksInitSlots hasAtLeastBytes
  isStandaloneRelocOffsetRem mcfgOfBase relaxableAdrpAddPrev relaxableGotPairPrev
  relaxableTlsIePairPrev standaloneRelocOpsRem? takeWord32LE? tlsDescSeqAt
  word32OfRem
)

/-! ## 1. Decidable Safety & Patched-Block Check Predicates -/

/-- True iff byte index `i` falls inside some `[lo, hi)` in `ranges`. -/
@[expose] def byteInRanges (ranges : List (Nat × Nat)) (i : Nat) : Bool :=
  ranges.any fun p => decide (p.1 ≤ i ∧ i < p.2)

/-- True iff `[start, start + len)` is disjoint from every `[lo, hi)` in `ranges`. -/
@[expose] def spanDisjointRanges (ranges : List (Nat × Nat)) (start len : Nat) : Bool :=
  ranges.all fun p => decide (start + len ≤ p.1 ∨ p.2 ≤ start)

/-- True iff `insn` can start an inline 5-instruction stack-probe loop. -/
@[expose] def isStackProbeHeadInstr : _root_.Arm64.Instr → Bool
  | .addSubImm .W64 .SUB (.gpr _) .sp _ true => true
  | _ => false

/-- True iff block `[bOff, bOff + 4 * bCount)` cannot trigger a stack-probe lookahead into
    `ranges`. O(1) for every block not within 16 bytes before a patched range. -/
@[expose] def blockTailStackProbeSafe (atom : CodeAtom)
    (ranges : List (Nat × Nat)) (bOff bCount : Nat) : Bool :=
  let bEnd := bOff + 4 * bCount
  if spanDisjointRanges ranges bEnd 16 then true
  else
    let tailCount := min 4 bCount
    let tailStart := bEnd - 4 * tailCount
    (List.range tailCount).all fun t =>
      let off := tailStart + 4 * t
      spanDisjointRanges ranges (off + 4) 16 ||
        match _root_.Arm64.decode (word32OfBytesLE atom.bytes off) with
        | some insn => !isStackProbeHeadInstr insn
        | none => true

/-- True iff an unpatched block `bh` is unaffected by byte mutations inside `ranges`. -/
@[expose] def blockSafeForRanges (atom : CodeAtom)
    (ranges : List (Nat × Nat)) (bh : Arm64AtomBlockHint) : Bool :=
  if bh.dead || bh.insnsLen == 0 then true
  else
    let bOff := bh.off
    let bEnd := bOff + 4 * bh.insnsLen
    spanDisjointRanges ranges bOff (4 * bh.insnsLen) &&
    (bOff < 4 || spanDisjointRanges ranges (bOff - 4) 4 ||
      (relocSiteAt atom.relocs (bOff - 4)).isNone || (relocSiteAt atom.relocs bOff).isNone) &&
    (spanDisjointRanges ranges bEnd 4 ||
      (relocSiteAt atom.relocs (bEnd - 4)).isNone || (relocSiteAt atom.relocs bEnd).isNone) &&
    blockTailStackProbeSafe atom ranges bOff bh.insnsLen

/-- True iff every block `j ∉ patched` in `hints.blocks` satisfies `blockSafeForRanges`. -/
@[expose] def unpatchedBlocksSafe (atom : CodeAtom) (hints : Arm64AtomHints)
    (patched : List Nat) (ranges : List (Nat × Nat)) : Bool :=
  hints.blocks.zipIdx.all fun (bh, j) => patched.contains j || blockSafeForRanges atom ranges bh

/-- True iff `id1 == id2`, or `hints` contains no self-atom references to `id1` or `id2`. -/
@[expose] def hintsNoSelfAtomRef (id1 id2 : AtomId) (hints : Arm64AtomHints) : Bool :=
  (id1 == id2) ||
  (hints.callees.all (fun c => c.target != .atom id1 0 && c.target != .atom id2 0) &&
   hints.dataRefs.all (fun d => d.target != .atom id1 0 && d.target != .atom id2 0))

/-- Check `checkArm64AtomBlock` on a single block index `k` of `(hints', fn')`. -/
@[expose] def checkArm64AtomBlockAt (atom' : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints' : Arm64AtomHints) (fn' : V4Fn) (k : Nat) : Bool :=
  match ccTable.lookup fn'.cc, hints'.blocks[k]?, fn'.blocks[k]? with
  | some cc, some bh, some blk =>
      checkArm64AtomBlock atom' ccTable cc hints'
        (mcfgOfBase 0#64 fn'.entry hints'.blocks)
        (frameChunksInitSlots (-(hints'.frameSize : Int)) hints'.chunks) bh blk
  | _, _, _ => false

/-- Check `checkAtomNoTpidrBlockInsns` on a single block index `k` of `hints'`. -/
@[expose] def checkAtomNoTpidrBlockAt (atom' : CodeAtom) (hints' : Arm64AtomHints) (k : Nat) : Bool :=
  match hints'.blocks[k]? with
  | some bh => if bh.dead then true else checkAtomNoTpidrBlockInsns atom' bh.insnsLen bh.off
  | none => false

/-- Check both `checkArm64AtomBlockAt` and `checkAtomNoTpidrBlockAt` on every `k ∈ patched`. -/
@[expose] def checkPatchedBlocksNoTpidr (atom' : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints' : Arm64AtomHints) (fn' : V4Fn) (patched : List Nat) : Bool :=
  patched.all fun k =>
    checkArm64AtomBlockAt atom' ccTable hints' fn' k && checkAtomNoTpidrBlockAt atom' hints' k

/-! ## 2. Byte-Slice, Relocation, & Single-Block Congruence Lemmas -/

private theorem byteInRanges_false_of_spanDisjoint {ranges : List (Nat × Nat)}
    {start len i : Nat} (h : spanDisjointRanges ranges start len = true)
    (hlo : start ≤ i) (hhi : i < start + len) : byteInRanges ranges i = false := by
  rw [byteInRanges, List.any_eq_false]; intro p hp
  have hd := List.all_eq_true.mp h p hp; simp only [decide_eq_true_eq] at hd ⊢; omega

private theorem hasAtLeastBytes_drop_congr {bs1 bs2 : List (BitVec 8)} {off k : Nat}
    (hlen : bs1.length = bs2.length) :
    hasAtLeastBytes k (bs1.drop off) = hasAtLeastBytes k (bs2.drop off) := by
  have heq : ∀ n (r : List (BitVec 8)), hasAtLeastBytes n r = decide (n ≤ r.length) := by
    intro n; induction n with
    | zero => intro _; simp [hasAtLeastBytes]
    | succ n ih => intro r; cases r <;> simp [hasAtLeastBytes, ih]
  rw [heq, heq, List.length_drop, List.length_drop, hlen]

private theorem word32OfBytesLE_congr {bs1 bs2 : List (BitVec 8)} {off : Nat}
    (h : ∀ j, j < 4 → bs1[off + j]? = bs2[off + j]?) :
    word32OfBytesLE bs1 off = word32OfBytesLE bs2 off := by
  have hg : ∀ k, k < 4 → bs1.getD (off + k) 0#8 = bs2.getD (off + k) 0#8 := fun k hk => by
    simp only [List.getD_eq_getElem?_getD, h k hk]
  unfold word32OfBytesLE
  rw [show bs1.getD off 0#8 = bs2.getD off 0#8 by simpa using hg 0 (by omega),
    hg 1 (by omega), hg 2 (by omega), hg 3 (by omega)]

private theorem word32OfRem_drop_eq (bs : List (BitVec 8)) (off : Nat) :
    word32OfRem (bs.drop off) = word32OfBytesLE bs off := by
  have h : word32OfBytesLE (bs.drop off) 0 = word32OfBytesLE bs off := by
    unfold word32OfBytesLE; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
  rw [← h]; match bs.drop off with
  | _ :: _ :: _ :: _ :: _ => simp [word32OfRem, word32OfBytesLE]
  | [] | [_] | [_, _] | [_, _, _] => rfl

private theorem word32OfRem_drop_congr {bs1 bs2 : List (BitVec 8)} {off : Nat}
    (h : ∀ j, j < 4 → bs1[off + j]? = bs2[off + j]?) :
    word32OfRem (bs1.drop off) = word32OfRem (bs2.drop off) := by
  rw [word32OfRem_drop_eq, word32OfRem_drop_eq]; exact word32OfBytesLE_congr h

private theorem drop_four_cases {bs1 bs2 : List (BitVec 8)} {off : Nat}
    (hlen : bs1.length = bs2.length) (h4 : ∀ j, j < 4 → bs1[off + j]? = bs2[off + j]?) :
    ((bs1.drop off).length < 4 ∧ (bs2.drop off).length < 4) ∨
    (∃ b0 b1 b2 b3,
      bs1.drop off = b0 :: b1 :: b2 :: b3 :: bs1.drop (off + 4) ∧
      bs2.drop off = b0 :: b1 :: b2 :: b3 :: bs2.drop (off + 4)) := by
  by_cases hlt : off + 4 ≤ bs1.length
  · have hcons : ∀ (bs : List (BitVec 8)) (hle : off + 4 ≤ bs.length),
        bs.drop off = bs[off]'(by omega) :: bs[off + 1]'(by omega) ::
          bs[off + 2]'(by omega) :: bs[off + 3]'(by omega) :: bs.drop (off + 4) := fun bs hle => by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
          List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    have heq : ∀ j (hj : j < 4), bs1[off + j]'(by omega) = bs2[off + j]'(by omega) := fun j hj => by
      have := h4 j hj; rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    have heq0 : bs1[off]'(by omega) = bs2[off]'(by omega) := by simpa using heq 0 (by omega)
    right; refine ⟨_, _, _, _, hcons bs1 hlt, ?_⟩
    rw [hcons bs2 (by omega), ← heq0, ← heq 1 (by omega), ← heq 2 (by omega), ← heq 3 (by omega)]
  · left; simp only [List.length_drop]; omega

private theorem list_lt4_cases {α : Type} {xs : List α} (hlt : xs.length < 4) :
    xs = [] ∨ (∃ a, xs = [a]) ∨ (∃ a b, xs = [a, b]) ∨ (∃ a b c, xs = [a, b, c]) := by
  match xs with
  | [] => exact Or.inl rfl
  | [a] => exact Or.inr (Or.inl ⟨a, rfl⟩)
  | [a, b] => exact Or.inr (Or.inr (Or.inl ⟨a, b, rfl⟩))
  | [a, b, c] => exact Or.inr (Or.inr (Or.inr ⟨a, b, c, rfl⟩))
  | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at hlt; omega

private theorem relaxableWords_congr {relocs : List RelocSite} {off : Nat}
    {w0 w0' w1 w1' : BitVec 32}
    (h : (relocSiteAt relocs off).isNone = true ∨ (relocSiteAt relocs (off + 4)).isNone = true ∨
      (w0 = w0' ∧ w1 = w1')) :
    relaxableAdrpAddWords relocs off w0 w1 = relaxableAdrpAddWords relocs off w0' w1' ∧
    relaxableGotPairWords relocs off w0 w1 = relaxableGotPairWords relocs off w0' w1' ∧
    relaxableTlsIePairWords relocs off w0 w1 = relaxableTlsIePairWords relocs off w0' w1' := by
  rcases h with h1 | h2 | ⟨rfl, rfl⟩
  · refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [relaxableAdrpAddWords, relaxableGotPairWords, relaxableTlsIePairWords]
       cases hr : relocSiteAt relocs off <;> simp [hr] at h1 ⊢)
  · refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [relaxableAdrpAddWords, relaxableGotPairWords, relaxableTlsIePairWords]
       cases relocSiteAt relocs off with
       | none => rfl
       | some _ => dsimp only; split
                   · rfl
                   · cases hr2 : relocSiteAt relocs (off + 4) <;> simp [hr2] at h2 ⊢)
  · exact ⟨rfl, rfl, rfl⟩

private theorem relaxablePrev_congr {a1 a2 : CodeAtom} {off : Nat}
    {prevW1? prevW2? : Option (BitVec 32)} {w0 w0' : BitVec 32}
    (hrel : a1.relocs = a2.relocs) (hge : 4 ≤ off) (hw0 : w0 = w0')
    (hw0_1 : w0 = word32OfBytesLE a1.bytes off) (hw0_2 : w0' = word32OfBytesLE a2.bytes off)
    (h : (relocSiteAt a1.relocs (off - 4)).isNone = true ∨ (relocSiteAt a1.relocs off).isNone = true ∨
         (match prevW1?, prevW2? with
          | some p1, some p2 => p1 = p2
          | none, none => ∀ j < 4, a1.bytes[off - 4 + j]? = a2.bytes[off - 4 + j]?
          | _, _ => False)) :
    relaxableAdrpAddPrev a1 off prevW1? w0 = relaxableAdrpAddPrev a2 off prevW2? w0' ∧
    relaxableGotPairPrev a1 off prevW1? w0 = relaxableGotPairPrev a2 off prevW2? w0' ∧
    relaxableTlsIePairPrev a1 off prevW1? w0 = relaxableTlsIePairPrev a2 off prevW2? w0' := by
  have hadd : off - 4 + 4 = off := by omega
  have hU : ∀ (a : CodeAtom) (pw? : Option (BitVec 32)) (w : BitVec 32), w = word32OfBytesLE a.bytes off →
      relaxableAdrpAddPrev a off pw? w = relaxableAdrpAddWords a.relocs (off - 4) (pw?.getD (word32OfBytesLE a.bytes (off - 4))) w ∧
      relaxableGotPairPrev a off pw? w = relaxableGotPairWords a.relocs (off - 4) (pw?.getD (word32OfBytesLE a.bytes (off - 4))) w ∧
      relaxableTlsIePairPrev a off pw? w = relaxableTlsIePairWords a.relocs (off - 4) (pw?.getD (word32OfBytesLE a.bytes (off - 4))) w := by
    intro a pw? w hw; cases pw? with
    | some _ => exact ⟨rfl, rfl, rfl⟩
    | none => refine ⟨?_, ?_, ?_⟩
              · unfold relaxableAdrpAddPrev; dsimp only [Option.getD]; rw [hw, ← hadd]; rfl
              · unfold relaxableGotPairPrev; dsimp only [Option.getD]; rw [hw, ← hadd]; rfl
              · unfold relaxableTlsIePairPrev; dsimp only [Option.getD]; rw [hw, ← hadd]; rfl
  obtain ⟨ha1, hg1, ht1⟩ := hU a1 prevW1? w0 hw0_1; obtain ⟨ha2, hg2, ht2⟩ := hU a2 prevW2? w0' hw0_2
  rw [ha1, hg1, ht1, ha2, hg2, ht2, ← hrel]; refine relaxableWords_congr ?_
  rcases h with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl (by rwa [hadd]))
  · right; right; refine ⟨?_, hw0⟩
    cases prevW1? <;> cases prevW2?
    · exact word32OfBytesLE_congr h3
    · exact False.elim h3
    · exact False.elim h3
    · exact h3

private theorem selfRef_congr {a1 a2 : CodeAtom} {hints : Arm64AtomHints}
    (hns : hintsNoSelfAtomRef a1.id a2.id hints = true) :
    (∀ ccTable cc off disp st op,
      checkArm64AtomSelfCall a1 ccTable cc hints off disp st op =
      checkArm64AtomSelfCall a2 ccTable cc hints off disp st op) ∧
    (∀ cc off insn st op,
      checkArm64AtomSelfAdr a1 cc hints off insn st op =
      checkArm64AtomSelfAdr a2 cc hints off insn st op) ∧
    (∀ mcfg0 el sp sv rs off insn st remOps term,
      checkArm64AtomSwitch a1 hints mcfg0 el sp sv rs off insn st remOps term =
      checkArm64AtomSwitch a2 hints mcfg0 el sp sv rs off insn st remOps term) := by
  unfold hintsNoSelfAtomRef at hns; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hns
  rcases hns with hid | ⟨hcal, hdat⟩
  · exact ⟨fun _ _ _ _ _ _ => by unfold checkArm64AtomSelfCall; simp only [hid],
           fun _ _ _ _ _ => by unfold checkArm64AtomSelfAdr; simp only [hid],
           fun _ _ _ _ _ _ _ _ _ _ => by unfold checkArm64AtomSwitch; simp only [hid]⟩
  · have hc : ∀ id, (∀ c ∈ hints.callees, c.target ≠ .atom id 0) → ∀ sym ccId,
        (hints.callees.find? fun c => (c.sym == sym) && (c.ccId == ccId) && (c.target == .atom id 0) && (c.addend == 0)) = none :=
      fun id hne sym ccId => List.find?_eq_none.mpr fun c hc => by simp [hne c hc]
    have hd : ∀ id, (∀ d ∈ hints.dataRefs, d.target ≠ .atom id 0) → ∀ sym,
        (hints.dataRefs.any fun d => (d.sym == sym) && (d.target == .atom id 0) && (d.addend == d.symAddend)) = false :=
      fun id hne sym => List.any_eq_false.mpr fun d hd => by simp [hne d hd]
    have hc1 := hc a1.id fun c hm => bne_iff_ne.mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hcal c hm)).1
    have hc2 := hc a2.id fun c hm => bne_iff_ne.mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hcal c hm)).2
    have hd1 := hd a1.id fun d hm => bne_iff_ne.mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hdat d hm)).1
    have hd2 := hd a2.id fun d hm => bne_iff_ne.mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hdat d hm)).2
    refine ⟨fun _ _ _ _ _ op => ?_, fun _ _ insn _ op => ?_, fun _ _ _ _ _ _ insn _ _ term => ?_⟩
    · unfold checkArm64AtomSelfCall
      cases op <;> try rfl
      dsimp only; split
      · rfl
      · simp [hc1, hc2]
    · unfold checkArm64AtomSelfAdr
      cases insn with
      | adr b _ _ => cases b with
        | true => rfl
        | false => cases op with
          | pure p args => cases p with
            | symAddr _ _ => cases args with
              | nil => dsimp only; split
                       · simp [hd1, hd2]
                       · rfl
              | cons _ _ => rfl
            | _ => rfl
          | _ => rfl
      | _ => rfl
    · unfold checkArm64AtomSwitch; cases insn <;> cases term <;> try rfl
      dsimp only; cases hints.jumpTables.find? _ <;> simp [hd1, hd2]

private theorem stackProbeFast_congr {a1 a2 : CodeAtom} {cc : CallConv Arm64Loc}
    {localBaseOff : Option Int} {curOff : Nat} {insn : _root_.Arm64.Instr}
    {st : Arm64StepState} {remOps : List Op}
    (hlen : a1.bytes.length = a2.bytes.length) (hrel : a1.relocs = a2.relocs)
    (h : (∀ j < 16, a1.bytes[curOff + 4 + j]? = a2.bytes[curOff + 4 + j]?) ∨ isStackProbeHeadInstr insn = false) :
    (checkArm64AtomStackProbeFast a1 cc localBaseOff curOff (a1.bytes.drop (curOff + 4)) insn st remOps = none ∧
     checkArm64AtomStackProbeFast a2 cc localBaseOff curOff (a2.bytes.drop (curOff + 4)) insn st remOps = none) ∨
    (∃ st' opsRest,
     checkArm64AtomStackProbeFast a1 cc localBaseOff curOff (a1.bytes.drop (curOff + 4)) insn st remOps =
       some (a1.bytes.drop (curOff + 20), st', opsRest) ∧
     checkArm64AtomStackProbeFast a2 cc localBaseOff curOff (a2.bytes.drop (curOff + 4)) insn st remOps =
       some (a2.bytes.drop (curOff + 20), st', opsRest)) := by
  have hNone : ∀ xs : List (BitVec 8), xs.length < 4 → takeWord32LE? xs = none := fun xs hlt => by
    rcases list_lt4_cases hlt with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] <;> rfl
  have hTake : ∀ off, (∀ j < 4, a1.bytes[off + j]? = a2.bytes[off + j]?) →
      (takeWord32LE? (a1.bytes.drop off) = none ∧ takeWord32LE? (a2.bytes.drop off) = none) ∨
      (∃ w, takeWord32LE? (a1.bytes.drop off) = some (w, a1.bytes.drop (off + 4)) ∧
            takeWord32LE? (a2.bytes.drop off) = some (w, a2.bytes.drop (off + 4))) := fun off h4 => by
    rcases drop_four_cases hlen h4 with ⟨hl1, hl2⟩ | ⟨b0, b1, b2, b3, hd1, hd2⟩
    · exact Or.inl ⟨hNone _ hl1, hNone _ hl2⟩
    · exact Or.inr ⟨b3 ++ b2 ++ b1 ++ b0, by rw [hd1]; rfl, by rw [hd2]; rfl⟩
  rcases h with h16 | hnotsp
  · unfold checkArm64AtomStackProbeFast; cases insn with
    | addSubImm rw op rd rn _ sh =>
        cases rw <;> cases op <;> cases rd <;> cases rn <;> cases sh <;> cases localBaseOff <;>
          try exact Or.inl ⟨rfl, rfl⟩
        dsimp only
        rcases hTake (curOff + 4) (fun j hj => h16 j (by omega)) with ⟨hn1, hn2⟩ | ⟨w1, hs1, hs2⟩
        · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
        · rw [hs1, hs2]; dsimp only; rw [show curOff + 4 + 4 = curOff + 8 by omega]
          rcases hTake (curOff + 8) (fun j hj => by rw [show curOff + 8 + j = curOff + 4 + (4 + j) by omega]; exact h16 (4 + j) (by omega)) with ⟨hn1, hn2⟩ | ⟨w2, hs1, hs2⟩
          · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
          · rw [hs1, hs2]; dsimp only; rw [show curOff + 8 + 4 = curOff + 12 by omega]
            rcases hTake (curOff + 12) (fun j hj => by rw [show curOff + 12 + j = curOff + 4 + (8 + j) by omega]; exact h16 (8 + j) (by omega)) with ⟨hn1, hn2⟩ | ⟨w3, hs1, hs2⟩
            · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
            · rw [hs1, hs2]; dsimp only; rw [show curOff + 12 + 4 = curOff + 16 by omega]
              rcases hTake (curOff + 16) (fun j hj => by rw [show curOff + 16 + j = curOff + 4 + (12 + j) by omega]; exact h16 (12 + j) (by omega)) with ⟨hn1, hn2⟩ | ⟨w4, hs1, hs2⟩
              · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
              · rw [hs1, hs2]; dsimp only; rw [show curOff + 16 + 4 = curOff + 20 by omega, hrel]; split
                · cases ProofLib.Arm64.V4.checkArm64StackProbeLoopWords cc _ _ w1 w2 w3 w4 st remOps with
                  | none => exact Or.inl ⟨rfl, rfl⟩ | some p => exact Or.inr ⟨p.1, p.2, rfl, rfl⟩
                · exact Or.inl ⟨rfl, rfl⟩
    | _ => exact Or.inl ⟨rfl, rfl⟩
  · left
    have hnone : ∀ a rr, checkArm64AtomStackProbeFast a cc localBaseOff curOff rr insn st remOps = none := by
      intro a rr; unfold checkArm64AtomStackProbeFast; cases insn <;> try rfl
      rename_i rw op rd rn _ sh
      cases rw <;> cases op <;> cases rd <;> cases rn <;> cases sh <;> simp [isStackProbeHeadInstr] at hnotsp ⊢
    exact ⟨hnone a1 _, hnone a2 _⟩

private theorem decodeNoRelocAtFast_congr {a1 a2 : CodeAtom} {off : Nat}
    (hlen : a1.bytes.length = a2.bytes.length) (hrel : a1.relocs = a2.relocs)
    (h4 : ∀ j < 4, a1.bytes[off + j]? = a2.bytes[off + j]?) :
    (decodeNoRelocAtFast a1 off (a1.bytes.drop off) = none ∧
     decodeNoRelocAtFast a2 off (a2.bytes.drop off) = none) ∨
    (∃ insn,
     decodeNoRelocAtFast a1 off (a1.bytes.drop off) = some (insn, a1.bytes.drop (off + 4)) ∧
     decodeNoRelocAtFast a2 off (a2.bytes.drop off) = some (insn, a2.bytes.drop (off + 4))) := by
  unfold decodeNoRelocAtFast; rw [← hrel]
  by_cases hr : (relocSiteAt a1.relocs off).isNone = true
  · simp only [hr, ↓reduceIte]
    rcases drop_four_cases hlen h4 with ⟨hl1, hl2⟩ | ⟨b0, b1, b2, b3, hd1, hd2⟩
    · left
      rcases list_lt4_cases hl1 with h1 | ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, _, h1⟩ <;>
        rcases list_lt4_cases hl2 with h2 | ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, h2⟩ <;>
        simp [h1, h2]
    · rw [hd1, hd2]; dsimp only
      cases _root_.Arm64.decode (b3 ++ b2 ++ b1 ++ b0) with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some insn => exact Or.inr ⟨insn, rfl, rfl⟩
  · simp [hr]

private theorem goMultiInsnFast_congr {a1 a2 : CodeAtom} {cc : CallConv Arm64Loc}
    {curOff n : Nat} {insn0 : _root_.Arm64.Instr} {st : Arm64StepState} {freeSlots : List Int}
    (hlen : a1.bytes.length = a2.bytes.length) (hrel : a1.relocs = a2.relocs)
    (hbytes : ∀ i, curOff + 4 ≤ i → i < curOff + 4 * (n + 1) → a1.bytes[i]? = a2.bytes[i]?) :
    (checkArm64AtomGoMultiInsnFast a1 cc curOff n (a1.bytes.drop (curOff + 4)) insn0 st freeSlots = none ∧
     checkArm64AtomGoMultiInsnFast a2 cc curOff n (a2.bytes.drop (curOff + 4)) insn0 st freeSlots = none) ∨
    (∃ extra st' fs',
     checkArm64AtomGoMultiInsnFast a1 cc curOff n (a1.bytes.drop (curOff + 4)) insn0 st freeSlots =
       some (extra, st', fs', a1.bytes.drop (curOff + 4 * (extra + 1))) ∧
     checkArm64AtomGoMultiInsnFast a2 cc curOff n (a2.bytes.drop (curOff + 4)) insn0 st freeSlots =
       some (extra, st', fs', a2.bytes.drop (curOff + 4 * (extra + 1)))) := by
  have hDec : ∀ d, curOff + d + 4 ≤ curOff + 4 * (n + 1) → 4 ≤ d →
      (decodeNoRelocAtFast a1 (curOff + d) (a1.bytes.drop (curOff + d)) = none ∧
       decodeNoRelocAtFast a2 (curOff + d) (a2.bytes.drop (curOff + d)) = none) ∨
      (∃ insn,
       decodeNoRelocAtFast a1 (curOff + d) (a1.bytes.drop (curOff + d)) = some (insn, a1.bytes.drop (curOff + (d + 4))) ∧
       decodeNoRelocAtFast a2 (curOff + d) (a2.bytes.drop (curOff + d)) = some (insn, a2.bytes.drop (curOff + (d + 4)))) := by
    intro d hhi hlo
    simpa only [Nat.add_assoc] using decodeNoRelocAtFast_congr hlen hrel (off := curOff + d)
      (fun j hj => hbytes (curOff + d + j) (by omega) (by omega))
  by_cases hMov : ∃ imm sh, insn0 = .moveWide .W64 .MOVZ (.gpr 27#5) imm sh
  · rcases hMov with ⟨imm, sh, rfl⟩
    unfold checkArm64AtomGoMultiInsnFast
    cases n with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ m =>
        dsimp only
        rcases hDec 4 (by omega) (by omega) with ⟨hn1, hn2⟩ | ⟨insn1, hs1, hs2⟩
        · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
        · rw [hs1, hs2]; dsimp only
          cases ProofLib.Arm64.V4.checkArm64AtomGoLargeEpilogue cc _ insn1 st with
          | some st' => exact Or.inr ⟨1, st', freeSlots, rfl, rfl⟩
          | none =>
              dsimp only
              by_cases h2 : 2 ≤ m + 1
              · simp only [h2, ↓reduceIte]
                rcases hDec 8 (by omega) (by omega) with ⟨hn1, hn2⟩ | ⟨insn2, hs1, hs2⟩
                · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
                · rw [hs1, hs2]; dsimp only
                  cases ProofLib.Arm64.V4.checkArm64AtomGoLargeEpilogueMovk cc _ insn1 insn2 st with
                  | some st' => exact Or.inr ⟨2, st', freeSlots, rfl, rfl⟩
                  | none =>
                      dsimp only
                      by_cases h3 : 3 ≤ m + 1
                      · simp only [h3, ↓reduceIte]
                        rcases hDec 12 (by omega) (by omega) with ⟨hn1, hn2⟩ | ⟨insn3, hs1, hs2⟩
                        · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
                        · rw [hs1, hs2]; dsimp only
                          cases ProofLib.Arm64.V4.checkArm64AtomGoLargePrologue cc _ insn1 insn2 insn3 st freeSlots with
                          | some p => exact Or.inr ⟨3, p.1, p.2, rfl, rfl⟩
                          | none =>
                              dsimp only
                              by_cases h4 : 4 ≤ m + 1
                              · simp only [h4, ↓reduceIte]
                                rcases hDec 16 (by omega) (by omega) with ⟨hn1, hn2⟩ | ⟨insn4, hs1, hs2⟩
                                · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
                                · rw [hs1, hs2]; dsimp only
                                  cases ProofLib.Arm64.V4.checkArm64AtomGoLargePrologueMovk cc _ insn1 insn2 insn3 insn4 st freeSlots with
                                  | some p => exact Or.inr ⟨4, p.1, p.2, rfl, rfl⟩
                                  | none => exact Or.inl ⟨rfl, rfl⟩
                              · simp [h4]
                      · simp [h3]
              · simp [h2]
  · by_cases hSub : ∃ imm sh, insn0 = .addSubImm .W64 .SUB (.gpr 20#5) .sp imm sh
    · rcases hSub with ⟨imm, sh, rfl⟩
      unfold checkArm64AtomGoMultiInsnFast
      match n, hDec with
      | m + 2, hDec =>
          dsimp only
          rcases hDec 4 (by omega) (by omega) with ⟨hn1, hn2⟩ | ⟨insn1, hs1, hs2⟩
          · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
          · rw [hs1, hs2]; dsimp only
            rcases hDec 8 (by omega) (by omega) with ⟨hn1, hn2⟩ | ⟨insn2, hs1, hs2⟩
            · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
            · rw [hs1, hs2]; dsimp only
              cases ProofLib.Arm64.V4.checkArm64AtomGoMedPrologue cc _ insn1 insn2 st freeSlots with
              | some p => exact Or.inr ⟨2, p.1, p.2, rfl, rfl⟩
              | none => exact Or.inl ⟨rfl, rfl⟩
      | 0, _ | 1, _ => exact Or.inl ⟨rfl, rfl⟩
    · left
      have hnone : ∀ a rr, checkArm64AtomGoMultiInsnFast a cc curOff n rr insn0 st freeSlots = none := by
        intro a rr; unfold checkArm64AtomGoMultiInsnFast
        split
        · exact absurd ⟨_, _, rfl⟩ hMov
        · exact absurd ⟨_, _, rfl⟩ hSub
        · rfl
      exact ⟨hnone a1 _, hnone a2 _⟩

private def NonRelocResRel (a1 a2 : CodeAtom) (curOff : Nat) : NonRelocStepRes → NonRelocStepRes → Prop
  | .fail, .fail => True
  | .step1 s1 f1 d1 o1, .step1 s2 f2 d2 o2 => s1 = s2 ∧ f1 = f2 ∧ d1 = d2 ∧ o1 = o2
  | .probe5 r1 s1 o1, .probe5 r2 s2 o2 =>
      r1 = a1.bytes.drop (curOff + 20) ∧ r2 = a2.bytes.drop (curOff + 20) ∧ s1 = s2 ∧ o1 = o2
  | .goMulti e1 r1 s1 f1, .goMulti e2 r2 s2 f2 =>
      e1 = e2 ∧ r1 = a1.bytes.drop (curOff + 4 * (e1 + 1)) ∧ r2 = a2.bytes.drop (curOff + 4 * (e1 + 1)) ∧
      s1 = s2 ∧ f1 = f2
  | _, _ => False

private theorem nonRelocStepFast_congr
    {a1 a2 : CodeAtom} {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {localBaseOff : Option Int} {anyBlkD64 forbidTpidr : Bool}
    {n curOff : Nat} {w : BitVec 32} {insn : _root_.Arm64.Instr}
    {st : Arm64StepState} {freeSlots : List Int}
    {d64Spills : List (Arm64Loc × Int)} {remOps : List Op}
    (hlen : a1.bytes.length = a2.bytes.length) (hrel : a1.relocs = a2.relocs)
    (hns : hintsNoSelfAtomRef a1.id a2.id hints = true)
    (hbytes : ∀ i, curOff + 4 ≤ i → i < curOff + 4 * (n + 1) → a1.bytes[i]? = a2.bytes[i]?)
    (h16 : (∀ j < 16, a1.bytes[curOff + 4 + j]? = a2.bytes[curOff + 4 + j]?) ∨
      isStackProbeHeadInstr insn = false) :
    NonRelocResRel a1 a2 curOff
      (checkArm64AtomNonRelocStepFast a1 ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
        n curOff w (a1.bytes.drop (curOff + 4)) insn st freeSlots d64Spills remOps)
      (checkArm64AtomNonRelocStepFast a2 ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
        n curOff w (a2.bytes.drop (curOff + 4)) insn st freeSlots d64Spills remOps) := by
  have ⟨hSelfCall, hSelfAdr, _⟩ := selfRef_congr hns
  have hNoMulti : ∀ {r : NonRelocStepRes},
      (r = .fail ∨ ∃ s f d o, r = .step1 s f d o) → NonRelocResRel a1 a2 curOff r r := by
    intro r hr; rcases hr with rfl | ⟨_, _, _, _, rfl⟩ <;> simp [NonRelocResRel]
  have hGoGuard (b : Bool) (i0 : _root_.Arm64.Instr) :
      ((if b then checkArm64AtomGoMultiInsnFast a1 cc curOff n (a1.bytes.drop (curOff + 4)) i0 st freeSlots else none) = none ∧
       (if b then checkArm64AtomGoMultiInsnFast a2 cc curOff n (a2.bytes.drop (curOff + 4)) i0 st freeSlots else none) = none) ∨
      (∃ extra st' fs',
       (if b then checkArm64AtomGoMultiInsnFast a1 cc curOff n (a1.bytes.drop (curOff + 4)) i0 st freeSlots else none) =
         some (extra, st', fs', a1.bytes.drop (curOff + 4 * (extra + 1))) ∧
       (if b then checkArm64AtomGoMultiInsnFast a2 cc curOff n (a2.bytes.drop (curOff + 4)) i0 st freeSlots else none) =
         some (extra, st', fs', a2.bytes.drop (curOff + 4 * (extra + 1)))) := by
    cases b
    · exact Or.inl ⟨rfl, rfl⟩
    · exact goMultiInsnFast_congr hlen hrel hbytes
  by_cases hSub : ∃ r imm sh, insn = .addSubImm .W64 .SUB (.gpr r) .sp imm sh
  · rcases hSub with ⟨r, imm, sh, rfl⟩
    have hGo : ∀ goR1 goR2,
        ((goR1 = none ∧ goR2 = none) ∨
         (∃ extra st' fs',
           goR1 = some (extra, st', fs', a1.bytes.drop (curOff + 4 * (extra + 1))) ∧
           goR2 = some (extra, st', fs', a2.bytes.drop (curOff + 4 * (extra + 1))))) →
        let k (goR : Option (Nat × Arm64StepState × List Int × List (BitVec 8))) : NonRelocStepRes :=
          match goR with
          | some (extra, st', fs', remAfter) => .goMulti extra remAfter st' fs'
          | none =>
              match ProofLib.Arm64.V4.checkArm64AtomNoRelocStepFast cc localBaseOff
                  (.addSubImm .W64 .SUB (.gpr r) .sp imm sh) st freeSlots remOps with
              | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
              | none =>
                  match ProofLib.Arm64.V4.checkArm64AtomGoFramePtrSetup cc
                      (.addSubImm .W64 .SUB (.gpr r) .sp imm sh) st with
                  | some st' => .step1 st' freeSlots d64Spills remOps
                  | none => .fail
        NonRelocResRel a1 a2 curOff (k goR1) (k goR2) := by
      intro goR1 goR2 hgo
      rcases hgo with ⟨rfl, rfl⟩ | ⟨extra, st', fs', rfl, rfl⟩
      · dsimp only
        cases ProofLib.Arm64.V4.checkArm64AtomNoRelocStepFast cc localBaseOff _ st freeSlots remOps with
        | some _ => exact ⟨rfl, rfl, rfl, rfl⟩
        | none => cases ProofLib.Arm64.V4.checkArm64AtomGoFramePtrSetup cc _ st <;> simp [NonRelocResRel]
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    cases sh with
    | true =>
        unfold checkArm64AtomNonRelocStepFast; dsimp only
        rcases stackProbeFast_congr hlen hrel h16 with ⟨hsp1, hsp2⟩ | ⟨st', opsRest, hsp1, hsp2⟩
        · rw [hsp1, hsp2]; dsimp only; exact hGo _ _ (hGoGuard (r == 20#5) _)
        · rw [hsp1, hsp2]; exact ⟨rfl, rfl, rfl, rfl⟩
    | false =>
        unfold checkArm64AtomNonRelocStepFast; dsimp only; exact hGo _ _ (hGoGuard (r == 20#5) _)
  · by_cases hMov : ∃ r imm sh, insn = .moveWide .W64 .MOVZ (.gpr r) imm sh
    · rcases hMov with ⟨r, imm, sh, rfl⟩
      unfold checkArm64AtomNonRelocStepFast; dsimp only
      rcases hGoGuard (r == 27#5) (.moveWide .W64 .MOVZ (.gpr r) imm sh) with
          ⟨hg1, hg2⟩ | ⟨extra, st', fs', hg1, hg2⟩
      · rw [hg1, hg2]; dsimp only
        cases ProofLib.Arm64.V4.findArm64InsnSplitFast .erased cc 0#64 _ st remOps <;> simp [NonRelocResRel]
      · rw [hg1, hg2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · have hSame :
          checkArm64AtomNonRelocStepFast a1 ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
            n curOff w (a1.bytes.drop (curOff + 4)) insn st freeSlots d64Spills remOps =
          checkArm64AtomNonRelocStepFast a2 ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
            n curOff w (a2.bytes.drop (curOff + 4)) insn st freeSlots d64Spills remOps := by
        unfold checkArm64AtomNonRelocStepFast
        split <;> try rfl
        · simp only [hSelfCall]
        · simp only [hSelfAdr]
        · split <;> try rfl
          split <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ hSub
        · split <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ hMov
      rw [hSame]; apply hNoMulti
      unfold checkArm64AtomNonRelocStepFast
      split <;>
        repeat (first | exact Or.inl rfl | exact Or.inr ⟨_, _, _, _, rfl⟩ |
          exact absurd ⟨_, _, _, rfl⟩ hSub | exact absurd ⟨_, _, _, rfl⟩ hMov | split | (dsimp only; split))

private theorem checkArm64AtomBlockInsnsFastLoop_congr
    {a1 a2 : CodeAtom} {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {mcfg0 : MachCFG _root_.Arm64.Instr} {initFreeSlots : List Int}
    {entryLocs : BlockId → LocMap Arm64Loc} {blkSpOff : BlockId → Int}
    {blkSaved : BlockId → PreservedMap Arm64Loc} {blkRetState : BlockId → SavedLocState}
    {localBaseOff : Option Int} {anyBlkD64 forbidTpidr : Bool} {term : Term}
    (hlen : a1.bytes.length = a2.bytes.length) (hrel : a1.relocs = a2.relocs)
    (hns : hintsNoSelfAtomRef a1.id a2.id hints = true) :
    ∀ (count curOff : Nat) (prevW1? prevW2? : Option (BitVec 32))
      (st : Arm64StepState) (freeSlots : List Int)
      (d64Spills : List (Arm64Loc × Int)) (remOps : List Op),
      (∀ i, curOff ≤ i → i < curOff + 4 * count → a1.bytes[i]? = a2.bytes[i]?) →
      (count > 0 → 4 ≤ curOff →
        (relocSiteAt a1.relocs (curOff - 4)).isNone = true ∨ (relocSiteAt a1.relocs curOff).isNone = true ∨
        (match prevW1?, prevW2? with
         | some p1, some p2 => p1 = p2
         | none, none => ∀ j < 4, a1.bytes[curOff - 4 + j]? = a2.bytes[curOff - 4 + j]?
         | _, _ => False)) →
      (count > 0 →
        (relocSiteAt a1.relocs (curOff + 4 * count - 4)).isNone = true ∨
        (relocSiteAt a1.relocs (curOff + 4 * count)).isNone = true ∨
        (∀ j < 4, a1.bytes[curOff + 4 * count + j]? = a2.bytes[curOff + 4 * count + j]?)) →
      (∀ t, t < min 4 count →
        let off := curOff + 4 * count - 4 * min 4 count + 4 * t
        (∀ j < 16, a1.bytes[off + 4 + j]? = a2.bytes[off + 4 + j]?) ∨
        (match _root_.Arm64.decode (word32OfBytesLE a1.bytes off) with
         | some insn => isStackProbeHeadInstr insn = false | none => True)) →
      checkArm64AtomBlockInsnsFastLoop a1 ccTable cc hints mcfg0 initFreeSlots
        entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
        count curOff prevW1? (a1.bytes.drop curOff) st freeSlots d64Spills remOps =
      checkArm64AtomBlockInsnsFastLoop a2 ccTable cc hints mcfg0 initFreeSlots
        entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
        count curOff prevW2? (a2.bytes.drop curOff) st freeSlots d64Spills remOps := by
  have ⟨_, _, hSwitch⟩ := selfRef_congr hns
  intro count; induction count using Nat.strongRecOn with | ind count ih =>
  cases count with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _; rfl
  | succ n =>
    intro curOff prevW1? prevW2? st freeSlots d64Spills remOps hbytes hprev hnext htail
    have h4 : ∀ j < 4, a1.bytes[curOff + j]? = a2.bytes[curOff + j]? :=
      fun j hj => hbytes (curOff + j) (by omega) (by omega)
    have hw0 : word32OfRem (a1.bytes.drop curOff) = word32OfRem (a2.bytes.drop curOff) := word32OfRem_drop_congr h4
    have hDrop : ∀ (bs : List (BitVec 8)) d, (bs.drop curOff).drop d = bs.drop (curOff + d) :=
      fun bs d => by rw [List.drop_drop, Nat.add_comm]
    have hRec : ∀ (m step : Nat), m + step = n + 1 → step ≥ 1 →
        ∀ pw1? pw2? st' fs' d64' ops',
        (m > 0 → 4 ≤ curOff + 4 * step → match pw1?, pw2? with
          | some p1, some p2 => p1 = p2
          | none, none => ∀ j < 4, a1.bytes[curOff + 4 * step - 4 + j]? = a2.bytes[curOff + 4 * step - 4 + j]?
          | _, _ => False) →
        checkArm64AtomBlockInsnsFastLoop a1 ccTable cc hints mcfg0 initFreeSlots entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
          m (curOff + 4 * step) pw1? (a1.bytes.drop (curOff + 4 * step)) st' fs' d64' ops' =
        checkArm64AtomBlockInsnsFastLoop a2 ccTable cc hints mcfg0 initFreeSlots entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
          m (curOff + 4 * step) pw2? (a2.bytes.drop (curOff + 4 * step)) st' fs' d64' ops' :=
      fun m step hm _ pw1? pw2? st' fs' d64' ops' hpw =>
        ih m (by omega) (curOff + 4 * step) pw1? pw2? st' fs' d64' ops'
          (fun i hlo hhi => hbytes i (by omega) (by omega))
          (fun hm0 hge => Or.inr (Or.inr (hpw hm0 hge)))
          (fun _ => by simpa [show curOff + 4 * step + 4 * m = curOff + 4 * (n + 1) by omega] using hnext (by omega))
          (fun t ht => by
            have hoff : (curOff + 4 * step) + 4 * m - 4 * min 4 m + 4 * t =
                curOff + 4 * (n + 1) - 4 * min 4 (n + 1) + 4 * (min 4 (n + 1) - min 4 m + t) := by omega
            simpa only [hoff] using htail (min 4 (n + 1) - min 4 m + t) (by omega))
    have hstep1 := fun st' fs' d64' ops' w => hRec n 1 (by omega) (by omega) (some w) (some w) st' fs' d64' ops' (fun _ _ => rfl)
    have hRelFwd : (relocSiteAt a1.relocs curOff).isNone = true ∨ (relocSiteAt a1.relocs (curOff + 4)).isNone = true ∨
        (word32OfRem (a1.bytes.drop curOff) = word32OfRem (a2.bytes.drop curOff) ∧
         word32OfRem ((a1.bytes.drop curOff).drop 4) = word32OfRem ((a2.bytes.drop curOff).drop 4)) := by
      cases n with
      | zero => rcases hnext (by omega) with h1 | h2 | h3
                · exact Or.inl (by simpa using h1)
                · exact Or.inr (Or.inl (by simpa using h2))
                · exact Or.inr (Or.inr ⟨hw0, by rw [hDrop, hDrop]; exact word32OfRem_drop_congr (by simpa using h3)⟩)
      | succ _ => exact Or.inr (Or.inr ⟨hw0, by
          rw [hDrop, hDrop]; exact word32OfRem_drop_congr fun j hj => hbytes (curOff + 4 + j) (by omega) (by omega)⟩)
    have hPrevEq := fun hge => relaxablePrev_congr hrel hge hw0 (word32OfRem_drop_eq a1.bytes curOff)
      (word32OfRem_drop_eq a2.bytes curOff) (hprev (by omega) hge)
    have hStand : ∀ r,
        isStandaloneRelocOffsetRem a1 curOff r prevW1? (word32OfRem (a1.bytes.drop curOff)) (word32OfRem ((a1.bytes.drop curOff).drop 4)) =
        isStandaloneRelocOffsetRem a2 curOff r prevW2? (word32OfRem (a2.bytes.drop curOff)) (word32OfRem ((a2.bytes.drop curOff).drop 4)) := fun r => by
      unfold isStandaloneRelocOffsetRem
      cases r.kind with
      | adrpHi21 => rw [← hrel, (relaxableWords_congr hRelFwd).1]
      | adrGotPage => rw [← hrel, (relaxableWords_congr hRelFwd).2.1]
      | tlsieAdrGottprelPage21 => rw [← hrel, (relaxableWords_congr hRelFwd).2.2]
      | addLo12 => by_cases hge : 4 ≤ curOff <;> simp [hge, hPrevEq]
      | ld64GotLo12Nc => by_cases hge : 4 ≤ curOff <;> simp [hge, hPrevEq]
      | tlsieLd64GottprelLo12Nc => by_cases hge : 4 ≤ curOff <;> simp [hge, hPrevEq]
      | _ => rfl
    unfold checkArm64AtomBlockInsnsFastLoop; dsimp only; rw [← hrel]
    cases hr : relocSiteAt a1.relocs curOff with
    | some r =>
      dsimp only
      have hSAdrp : checkArm64AtomSingleAdrpRem a1 cc hints curOff r prevW1? (word32OfRem (a1.bytes.drop curOff)) (word32OfRem ((a1.bytes.drop curOff).drop 4)) st remOps =
        checkArm64AtomSingleAdrpRem a2 cc hints curOff r prevW2? (word32OfRem (a2.bytes.drop curOff)) (word32OfRem ((a2.bytes.drop curOff).drop 4)) st remOps := by unfold checkArm64AtomSingleAdrpRem; rw [hStand r, hw0]
      have hSAdd : checkArm64AtomSingleAddLo12Rem a1 cc hints curOff r prevW1? (word32OfRem (a1.bytes.drop curOff)) (word32OfRem ((a1.bytes.drop curOff).drop 4)) st remOps =
        checkArm64AtomSingleAddLo12Rem a2 cc hints curOff r prevW2? (word32OfRem (a2.bytes.drop curOff)) (word32OfRem ((a2.bytes.drop curOff).drop 4)) st remOps := by unfold checkArm64AtomSingleAddLo12Rem; rw [hStand r, hw0]
      have hSRel : checkArm64AtomStandaloneRelocRem a1 cc hints curOff r prevW1? (word32OfRem (a1.bytes.drop curOff)) (word32OfRem ((a1.bytes.drop curOff).drop 4)) st remOps =
        checkArm64AtomStandaloneRelocRem a2 cc hints curOff r prevW2? (word32OfRem (a2.bytes.drop curOff)) (word32OfRem ((a2.bytes.drop curOff).drop 4)) st remOps := by
        have hOps : ∀ sym sa,
            standaloneRelocOpsRem? a1 cc curOff r prevW1? (word32OfRem (a1.bytes.drop curOff)) (word32OfRem ((a1.bytes.drop curOff).drop 4)) sym sa st =
            standaloneRelocOpsRem? a2 cc curOff r prevW2? (word32OfRem (a2.bytes.drop curOff)) (word32OfRem ((a2.bytes.drop curOff).drop 4)) sym sa st := fun sym sa => by
          unfold standaloneRelocOpsRem?; rw [hStand r]
          by_cases hge : 4 ≤ curOff
          · simp only [hge, decide_true]; rw [(hPrevEq hge).1, hw0]
          · simp [hge, hw0]
        unfold checkArm64AtomStandaloneRelocRem
        cases remOps with
        | nil => rfl
        | cons op _ => cases op <;> try rfl
                       rename_i p args; cases p <;> cases args <;> try rfl
                       dsimp only; cases hints.dataRefs.find? _ with | none => rfl | some _ => dsimp only; rw [hOps]
      have hLdst : checkArm64AtomLdstLo12Rem a1 cc hints curOff r prevW1? (word32OfRem (a1.bytes.drop curOff)) (word32OfRem ((a1.bytes.drop curOff).drop 4)) st remOps =
        checkArm64AtomLdstLo12Rem a2 cc hints curOff r prevW2? (word32OfRem (a2.bytes.drop curOff)) (word32OfRem ((a2.bytes.drop curOff).drop 4)) st remOps := by unfold checkArm64AtomLdstLo12Rem; rw [hStand r, hw0]
      have hLdstE : checkArm64AtomLdstLo12ExtRem a1 cc hints curOff r prevW1? (word32OfRem (a1.bytes.drop curOff)) (word32OfRem ((a1.bytes.drop curOff).drop 4)) st remOps =
        checkArm64AtomLdstLo12ExtRem a2 cc hints curOff r prevW2? (word32OfRem (a2.bytes.drop curOff)) (word32OfRem ((a2.bytes.drop curOff).drop 4)) st remOps := by unfold checkArm64AtomLdstLo12ExtRem; rw [hStand r, hw0]
      have hAGot : checkArm64AtomAdrpGotRem a1 cc hints curOff r prevW1? (word32OfRem (a1.bytes.drop curOff)) (word32OfRem ((a1.bytes.drop curOff).drop 4)) st remOps =
        checkArm64AtomAdrpGotRem a2 cc hints curOff r prevW2? (word32OfRem (a2.bytes.drop curOff)) (word32OfRem ((a2.bytes.drop curOff).drop 4)) st remOps := by unfold checkArm64AtomAdrpGotRem; rw [hStand r, hw0]
      have hGLdr : checkArm64AtomGotLdrRem a1 cc hints curOff r prevW1? (word32OfRem (a1.bytes.drop curOff)) (word32OfRem ((a1.bytes.drop curOff).drop 4)) st remOps =
        checkArm64AtomGotLdrRem a2 cc hints curOff r prevW2? (word32OfRem (a2.bytes.drop curOff)) (word32OfRem ((a2.bytes.drop curOff).drop 4)) st remOps := by unfold checkArm64AtomGotLdrRem; rw [hStand r, hw0]
      split
      · rw [hw0]
      split
      · have hJtC : ((n == 5) && remOps.isEmpty &&
            checkArm64AtomJumpTableRem a1 cc hints mcfg0 entryLocs blkSpOff blkSaved blkRetState
              curOff (a1.bytes.drop curOff) (word32OfRem (a1.bytes.drop curOff)) (word32OfRem ((a1.bytes.drop curOff).drop 4)) st term) =
          ((n == 5) && remOps.isEmpty &&
            checkArm64AtomJumpTableRem a2 cc hints mcfg0 entryLocs blkSpOff blkSaved blkRetState
              curOff (a2.bytes.drop curOff) (word32OfRem (a2.bytes.drop curOff)) (word32OfRem ((a2.bytes.drop curOff).drop 4)) st term) := by
          by_cases hn5 : n = 5
          · subst hn5; simp only [beq_self_eq_true, Bool.true_and]; congr 1
            unfold checkArm64AtomJumpTableRem; simp only [List.drop_drop, word32OfRem_drop_eq, Nat.add_assoc]
            have hw : ∀ d, d + 4 ≤ 24 → word32OfBytesLE a1.bytes (curOff + d) = word32OfBytesLE a2.bytes (curOff + d) :=
              fun d hd => word32OfBytesLE_congr fun j hj => hbytes (curOff + d + j) (by omega) (by omega)
            rw [hrel, hasAtLeastBytes_drop_congr hlen,
              show word32OfBytesLE a1.bytes curOff = word32OfBytesLE a2.bytes curOff by simpa using hw 0 (by omega),
              hw 4 (by omega), hw 8 (by omega), hw 12 (by omega), hw 16 (by omega), hw 20 (by omega)]
          · simp [beq_false_of_ne hn5]
        rw [hJtC]; split
        · rfl
        rw [hSAdrp]; cases checkArm64AtomSingleAdrpRem a2 cc hints curOff r prevW2? _ _ st remOps with
        | some p => dsimp only; rw [hDrop, hDrop, hw0]; exact hstep1 p.1 freeSlots d64Spills p.2 _
        | none =>
            dsimp only
            match n, remOps, hbytes, hnext, htail, hRec with
            | n' + 1, op :: opsRest, hbytes, _, _, hRec =>
                have hw1 : word32OfRem ((a1.bytes.drop curOff).drop 4) = word32OfRem ((a2.bytes.drop curOff).drop 4) := by
                  rw [hDrop, hDrop]; exact word32OfRem_drop_congr fun j hj => hbytes (curOff + 4 + j) (by omega) (by omega)
                have hAA : checkArm64AtomAdrpAddRem a1 cc hints curOff r (a1.bytes.drop curOff) (word32OfRem (a1.bytes.drop curOff)) (word32OfRem ((a1.bytes.drop curOff).drop 4)) st op =
                  checkArm64AtomAdrpAddRem a2 cc hints curOff r (a2.bytes.drop curOff) (word32OfRem (a2.bytes.drop curOff)) (word32OfRem ((a2.bytes.drop curOff).drop 4)) st op := by
                  unfold checkArm64AtomAdrpAddRem; rw [hrel, hw0, hw1, hasAtLeastBytes_drop_congr hlen]
                dsimp only; rw [hAA]; cases checkArm64AtomAdrpAddRem a2 cc hints curOff r _ _ _ st op with
                | none => rfl
                | some st' =>
                    dsimp only; rw [hw1, List.drop_drop, List.drop_drop, List.drop_drop, List.drop_drop, show curOff + 4 + 4 = curOff + 4 * 2 by omega]
                    exact hRec n' 2 (by omega) (by omega) (some _) (some _) st' freeSlots d64Spills opsRest (fun _ _ => rfl)
            | 0, _, _, _, _, _ | _ + 1, [], _, _, _, _ => rfl
      split
      · rw [hSAdd]; cases checkArm64AtomSingleAddLo12Rem a2 cc hints curOff r prevW2? _ _ st remOps with
        | some p => rw [hDrop, hDrop, hw0]; exact hstep1 p.1 freeSlots d64Spills p.2 _
        | none => rw [hSRel]; cases checkArm64AtomStandaloneRelocRem a2 cc hints curOff r prevW2? _ _ st remOps with
          | some p => rw [hDrop, hDrop, hw0]; exact hstep1 p.1 freeSlots d64Spills p.2 _
          | none => rfl
      split
      · rw [hLdst]; cases checkArm64AtomLdstLo12Rem a2 cc hints curOff r prevW2? _ _ st remOps with
        | some p => rw [hDrop, hDrop, hw0]; exact hstep1 p.1 freeSlots d64Spills p.2 _
        | none => rw [hLdstE]; cases checkArm64AtomLdstLo12ExtRem a2 cc hints curOff r prevW2? _ _ st remOps with
          | some p => rw [hDrop, hDrop, hw0]; exact hstep1 p.1 freeSlots d64Spills p.2 _
          | none => rw [hSRel]; cases checkArm64AtomStandaloneRelocRem a2 cc hints curOff r prevW2? _ _ st remOps with
            | some p => rw [hDrop, hDrop, hw0]; exact hstep1 p.1 freeSlots d64Spills p.2 _
            | none => rfl
      split
      · rw [hAGot]; cases checkArm64AtomAdrpGotRem a2 cc hints curOff r prevW2? _ _ st remOps with
        | some p => rw [hDrop, hDrop, hw0]; exact hstep1 p.1 freeSlots d64Spills p.2 _
        | none => rw [hSAdrp]; cases checkArm64AtomSingleAdrpRem a2 cc hints curOff r prevW2? _ _ st remOps with
          | some p => rw [hDrop, hDrop, hw0]; exact hstep1 p.1 freeSlots d64Spills p.2 _
          | none =>
              match n, hbytes, hRec with
              | 0, _, _ => rfl
              | n' + 1, hbytes, hRec =>
                  have hw1 : word32OfRem ((a1.bytes.drop curOff).drop 4) = word32OfRem ((a2.bytes.drop curOff).drop 4) := by
                    rw [hDrop, hDrop]; exact word32OfRem_drop_congr fun j hj => hbytes (curOff + 4 + j) (by omega) (by omega)
                  have hGP : checkArm64AtomGotPairRem a1 cc hints curOff (word32OfRem (a1.bytes.drop curOff)) (word32OfRem ((a1.bytes.drop curOff).drop 4)) st remOps =
                    checkArm64AtomGotPairRem a2 cc hints curOff (word32OfRem (a2.bytes.drop curOff)) (word32OfRem ((a2.bytes.drop curOff).drop 4)) st remOps := by
                    unfold checkArm64AtomGotPairRem; rw [hrel, hw0, hw1]
                  rw [hGP]; cases checkArm64AtomGotPairRem a2 cc hints curOff _ _ st remOps with
                  | none => rfl
                  | some p =>
                      dsimp only; rw [hw1, List.drop_drop, List.drop_drop, List.drop_drop, List.drop_drop, show curOff + 4 + 4 = curOff + 4 * 2 by omega]
                      exact hRec n' 2 (by omega) (by omega) (some _) (some _) p.1 freeSlots d64Spills p.2 (fun _ _ => rfl)
      split
      · rw [hGLdr]; cases checkArm64AtomGotLdrRem a2 cc hints curOff r prevW2? _ _ st remOps with
        | some p => dsimp only; rw [hDrop, hDrop, hw0]; exact hstep1 p.1 freeSlots d64Spills p.2 _
        | none => rw [hLdstE]; cases checkArm64AtomLdstLo12ExtRem a2 cc hints curOff r prevW2? _ _ st remOps with
          | some p => dsimp only; rw [hDrop, hDrop, hw0]; exact hstep1 p.1 freeSlots d64Spills p.2 _
          | none => rfl
      split
      · match n, remOps, hbytes, hRec with
        | n' + 3, op :: opsRest, hbytes, hRec =>
            have hTD : checkArm64AtomTlsDesc a1 cc hints curOff st op = checkArm64AtomTlsDesc a2 cc hints curOff st op := by
              unfold checkArm64AtomTlsDesc tlsDescSeqAt; rw [hrel]
            dsimp only; rw [hTD]; cases checkArm64AtomTlsDesc a2 cc hints curOff st op with
            | none => rfl
            | some st' =>
                have hw3 : word32OfRem ((a1.bytes.drop curOff).drop 12) = word32OfRem ((a2.bytes.drop curOff).drop 12) := by
                  rw [hDrop, hDrop]; exact word32OfRem_drop_congr fun j hj => hbytes (curOff + 12 + j) (by omega) (by omega)
                dsimp only; rw [hw3, List.drop_drop, List.drop_drop, List.drop_drop, List.drop_drop, show curOff + 12 + 4 = curOff + 4 * 4 by omega]
                exact hRec n' 4 (by omega) (by omega) (some _) (some _) st' freeSlots d64Spills opsRest (fun _ _ => rfl)
        | 0, _, _, _ | 1, _, _, _ | 2, _, _, _ | _ + 3, [], _, _ => rfl
      · rw [hw0]; cases ProofLib.Arm64.V4.checkArm64AtomCall26OpsRem ccTable cc hints curOff r _ st remOps with
        | none => rfl
        | some p => rw [hDrop, hDrop]; exact hstep1 p.1 freeSlots d64Spills p.2 _
    | none =>
      dsimp only
      rcases drop_four_cases hlen h4 with ⟨hl1, hl2⟩ | ⟨b0, b1, b2, b3, hd1, hd2⟩
      · rcases list_lt4_cases hl1 with h1 | ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, _, h1⟩ <;>
          rcases list_lt4_cases hl2 with h2 | ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, h2⟩ <;> rw [h1, h2]
      · rw [hd1, hd2]; dsimp only
        cases hdec : _root_.Arm64.decode (b3 ++ b2 ++ b1 ++ b0) with
        | none => rfl
        | some insn =>
            dsimp only
            have h16_or : (∀ j < 16, a1.bytes[curOff + 4 + j]? = a2.bytes[curOff + 4 + j]?) ∨
                isStackProbeHeadInstr insn = false := by
              by_cases hn4 : 4 ≤ n
              · exact Or.inl fun j hj => hbytes (curOff + 4 + j) (by omega) (by omega)
              · have ht0 := htail 0 (by omega); dsimp only at ht0
                have hoff0 : curOff + 4 * (n + 1) - 4 * min 4 (n + 1) + 4 * 0 = curOff := by omega
                have hwCur : word32OfBytesLE a1.bytes curOff = b3 ++ b2 ++ b1 ++ b0 := by
                  rw [← word32OfRem_drop_eq, hd1]; rfl
                rw [hoff0, hwCur, hdec] at ht0; exact ht0
            have hStep := nonRelocStepFast_congr hlen hrel hns
              (fun i hlo hhi => hbytes i (by omega) (by omega)) h16_or
              (ccTable := ccTable) (cc := cc) (localBaseOff := localBaseOff)
              (anyBlkD64 := anyBlkD64) (forbidTpidr := forbidTpidr)
              (w := b3 ++ b2 ++ b1 ++ b0) (st := st) (freeSlots := freeSlots)
              (d64Spills := d64Spills) (remOps := remOps)
            have hSwFast :
                checkArm64AtomSwitchFast a1 hints mcfg0 entryLocs blkSpOff blkSaved blkRetState
                  curOff insn st remOps term =
                checkArm64AtomSwitchFast a2 hints mcfg0 entryLocs blkSpOff blkSaved blkRetState
                  curOff insn st remOps term := by
              unfold checkArm64AtomSwitchFast; cases insn <;> try rfl
              exact hSwitch ..
            cases n with
            | zero =>
                dsimp only; rw [hSwFast]
                split; · rfl
                split; · rfl
                split; · rfl
                split; · rfl
                cases hr1 : checkArm64AtomNonRelocStepFast a1 ccTable cc hints localBaseOff anyBlkD64
                    forbidTpidr 0 curOff (b3 ++ b2 ++ b1 ++ b0) (a1.bytes.drop (curOff + 4))
                    insn st freeSlots d64Spills remOps <;>
                cases hr2 : checkArm64AtomNonRelocStepFast a2 ccTable cc hints localBaseOff anyBlkD64
                    forbidTpidr 0 curOff (b3 ++ b2 ++ b1 ++ b0) (a2.bytes.drop (curOff + 4))
                    insn st freeSlots d64Spills remOps <;>
                rw [hr1, hr2] at hStep <;> simp only [NonRelocResRel] at hStep <;>
                try contradiction <;> try rfl
                rcases hStep with ⟨rfl, rfl, rfl, rfl⟩
                exact hstep1 _ _ _ _ _
            | succ m =>
                dsimp only
                cases hr1 : checkArm64AtomNonRelocStepFast a1 ccTable cc hints localBaseOff anyBlkD64
                    forbidTpidr (m + 1) curOff (b3 ++ b2 ++ b1 ++ b0) (a1.bytes.drop (curOff + 4))
                    insn st freeSlots d64Spills remOps with
                | fail =>
                    cases hr2 : checkArm64AtomNonRelocStepFast a2 ccTable cc hints localBaseOff anyBlkD64
                        forbidTpidr (m + 1) curOff (b3 ++ b2 ++ b1 ++ b0) (a2.bytes.drop (curOff + 4))
                        insn st freeSlots d64Spills remOps <;>
                      simp only [hr1, hr2, NonRelocResRel] at hStep <;> first | rfl | contradiction
                | step1 st1 fs1 d1 o1 =>
                    cases hr2 : checkArm64AtomNonRelocStepFast a2 ccTable cc hints localBaseOff anyBlkD64
                        forbidTpidr (m + 1) curOff (b3 ++ b2 ++ b1 ++ b0) (a2.bytes.drop (curOff + 4))
                        insn st freeSlots d64Spills remOps <;>
                      simp only [hr1, hr2, NonRelocResRel] at hStep <;> try contradiction
                    rcases hStep with ⟨rfl, rfl, rfl, rfl⟩; exact hstep1 st1 fs1 d1 o1 _
                | probe5 rem1 st1 o1 =>
                    cases hr2 : checkArm64AtomNonRelocStepFast a2 ccTable cc hints localBaseOff anyBlkD64
                        forbidTpidr (m + 1) curOff (b3 ++ b2 ++ b1 ++ b0) (a2.bytes.drop (curOff + 4))
                        insn st freeSlots d64Spills remOps <;>
                      simp only [hr1, hr2, NonRelocResRel] at hStep <;> try contradiction
                    rcases hStep with ⟨rfl, rfl, rfl, rfl⟩
                    match m, hbytes, hRec with
                    | n' + 3, hbytes, hRec =>
                        exact hRec n' 5 (by omega) (by omega) none none st1 freeSlots d64Spills o1
                          (fun _ _ j hj => hbytes (curOff + 16 + j) (by omega) (by omega))
                    | 0, _, _ | 1, _, _ | 2, _, _ => rfl
                | goMulti extra rem1 st1 fs1 =>
                    cases hr2 : checkArm64AtomNonRelocStepFast a2 ccTable cc hints localBaseOff anyBlkD64
                        forbidTpidr (m + 1) curOff (b3 ++ b2 ++ b1 ++ b0) (a2.bytes.drop (curOff + 4))
                        insn st freeSlots d64Spills remOps <;>
                      simp only [hr1, hr2, NonRelocResRel] at hStep <;> try contradiction
                    rcases hStep with ⟨rfl, rfl, rfl, rfl, rfl⟩
                    match extra, m, hbytes, hRec with
                    | 1, n', hbytes, hRec =>
                        exact hRec n' 2 (by omega) (by omega) none none st1 fs1 d64Spills remOps
                          (fun _ _ j hj => hbytes (curOff + 4 + j) (by omega) (by omega))
                    | 2, n' + 1, hbytes, hRec =>
                        exact hRec n' 3 (by omega) (by omega) none none st1 fs1 d64Spills remOps
                          (fun _ _ j hj => hbytes (curOff + 8 + j) (by omega) (by omega))
                    | 3, n' + 2, hbytes, hRec =>
                        exact hRec n' 4 (by omega) (by omega) none none st1 fs1 d64Spills remOps
                          (fun _ _ j hj => hbytes (curOff + 12 + j) (by omega) (by omega))
                    | 4, n' + 3, hbytes, hRec =>
                        exact hRec n' 5 (by omega) (by omega) none none st1 fs1 d64Spills remOps
                          (fun _ _ j hj => hbytes (curOff + 16 + j) (by omega) (by omega))
                    | 0, _, _, _ | _ + 5, _, _, _ | 2, 0, _, _ | 3, 0, _, _ | 3, 1, _, _
                    | 4, 0, _, _ | 4, 1, _, _ | 4, 2, _, _ => rfl

/-- Per-block congruence for `checkArm64AtomBlock`. -/
theorem checkArm64AtomBlock_congr {a1 a2 : CodeAtom}
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {mcfg0 : MachCFG _root_.Arm64.Instr}
    {initFreeSlots : List Int} {bh : Arm64AtomBlockHint} {blk : V4Block} {ranges : List (Nat × Nat)}
    (hlen : a1.bytes.length = a2.bytes.length) (hrel : a1.relocs = a2.relocs)
    (hns : hintsNoSelfAtomRef a1.id a2.id hints = true)
    (houtside : ∀ i, byteInRanges ranges i = false → a1.bytes[i]? = a2.bytes[i]?)
    (hsafe : blockSafeForRanges a1 ranges bh = true) :
    checkArm64AtomBlock a1 ccTable cc hints mcfg0 initFreeSlots bh blk =
    checkArm64AtomBlock a2 ccTable cc hints mcfg0 initFreeSlots bh blk := by
  unfold checkArm64AtomBlock
  by_cases hd : bh.dead
  · simp [hd]
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  by_cases hs : bh.stop
  · simp [hs]
  simp only [hs, Bool.false_eq_true, ↓reduceIte]
  cases ProofLib.Arm64.V4.checkArm64AtomUndefLocs cc bh.undefLocs
    { locMap := bh.entryLocs, spOffset := bh.spOff, savedMap := bh.saved,
      retState := bh.retState, spills := hints.spills } blk.ops with
  | none => rfl
  | some p =>
      unfold checkArm64AtomBlockInsns
      by_cases hz : bh.insnsLen = 0
      · simp only [hz, beq_self_eq_true, ↓reduceIte]; rfl
      simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
      split
      · rfl
      unfold blockSafeForRanges at hsafe
      simp only [hd, beq_false_of_ne hz, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hsafe
      obtain ⟨⟨⟨hSpan, hPrevB⟩, hNextB⟩, hTailB⟩ := hsafe
      have hbytes : ∀ i, bh.off ≤ i → i < bh.off + 4 * bh.insnsLen → a1.bytes[i]? = a2.bytes[i]? :=
        fun i hlo hhi => houtside i (byteInRanges_false_of_spanDisjoint hSpan hlo hhi)
      have hnext : bh.insnsLen > 0 →
          (relocSiteAt a1.relocs (bh.off + 4 * bh.insnsLen - 4)).isNone = true ∨
          (relocSiteAt a1.relocs (bh.off + 4 * bh.insnsLen)).isNone = true ∨
          (∀ j < 4, a1.bytes[bh.off + 4 * bh.insnsLen + j]? = a2.bytes[bh.off + 4 * bh.insnsLen + j]?) := fun _ => by
        simp only [Bool.or_eq_true] at hNextB
        rcases hNextB with (hDisj | hR1) | hR2
        · exact Or.inr (Or.inr fun j hj => houtside _ (byteInRanges_false_of_spanDisjoint hDisj (by omega) (by omega)))
        · exact Or.inl hR1
        · exact Or.inr (Or.inl hR2)
      have htail : ∀ t, t < min 4 bh.insnsLen →
          let off := bh.off + 4 * bh.insnsLen - 4 * min 4 bh.insnsLen + 4 * t
          (∀ j < 16, a1.bytes[off + 4 + j]? = a2.bytes[off + 4 + j]?) ∨
          (match _root_.Arm64.decode (word32OfBytesLE a1.bytes off) with
           | some insn => isStackProbeHeadInstr insn = false | none => True) := fun t ht => by
        unfold blockTailStackProbeSafe at hTailB; dsimp only at hTailB
        by_cases hD16 : spanDisjointRanges ranges (bh.off + 4 * bh.insnsLen) 16 = true
        · left; intro j hj
          by_cases hin : bh.off + 4 * bh.insnsLen - 4 * min 4 bh.insnsLen + 4 * t + 4 + j < bh.off + 4 * bh.insnsLen
          · exact hbytes _ (by omega) hin
          · exact houtside _ (byteInRanges_false_of_spanDisjoint hD16 (by omega) (by omega))
        · simp only [hD16] at hTailB
          have hOk := List.all_eq_true.mp hTailB t (List.mem_range.mpr ht); simp only [Bool.or_eq_true] at hOk
          rcases hOk with hDisj | hNotSp
          · exact Or.inl fun j hj => houtside _ (byteInRanges_false_of_spanDisjoint hDisj (by omega) (by omega))
          · right; cases hdec : _root_.Arm64.decode (word32OfBytesLE a1.bytes _) with
            | none => trivial | some insn => simpa [hdec] using hNotSp
      by_cases hge : 4 ≤ bh.off
      · simp only [hge, ↓reduceIte]
        have hDE : ∀ bs : List (BitVec 8), (bs.drop (bh.off - 4)).drop 4 = bs.drop bh.off :=
          fun bs => by rw [List.drop_drop]; congr 1; omega
        rw [hDE a1.bytes, hDE a2.bytes]
        refine checkArm64AtomBlockInsnsFastLoop_congr hlen hrel hns
          bh.insnsLen bh.off _ _ p.1 bh.freeSlots bh.d64Spills p.2 hbytes ?_ hnext htail
        intro _ _; simp only [Bool.or_eq_true, decide_eq_true_eq] at hPrevB
        rcases hPrevB with ((hLt | hDisj) | hR1) | hR2
        · omega
        · exact Or.inr (Or.inr (word32OfRem_drop_congr fun j hj =>
            houtside _ (byteInRanges_false_of_spanDisjoint hDisj (by omega) (by omega))))
        · exact Or.inl hR1
        · exact Or.inr (Or.inl hR2)
      · simp only [hge, ↓reduceIte]
        exact checkArm64AtomBlockInsnsFastLoop_congr hlen hrel hns
          bh.insnsLen bh.off none none p.1 bh.freeSlots bh.d64Spills p.2 hbytes
          (fun _ h => absurd h hge) hnext htail

private theorem checkAtomNoTpidrBlockInsnsSlow_congr {a1 a2 : CodeAtom}
    (hlen : a1.bytes.length = a2.bytes.length) (hrel : a1.relocs = a2.relocs) :
    ∀ (count curOff : Nat),
      (∀ i, curOff ≤ i → i < curOff + 4 * count → a1.bytes[i]? = a2.bytes[i]?) →
      (count > 0 →
        (relocSiteAt a1.relocs (curOff + 4 * count - 4)).isNone = true ∨
        (relocSiteAt a1.relocs (curOff + 4 * count)).isNone = true ∨
        (∀ j < 4, a1.bytes[curOff + 4 * count + j]? = a2.bytes[curOff + 4 * count + j]?)) →
      checkAtomNoTpidrBlockInsnsSlow a1 count curOff =
      checkAtomNoTpidrBlockInsnsSlow a2 count curOff := by
  intro count; induction count using Nat.strongRecOn with | ind count ih =>
  cases count with
  | zero => intro _ _ _; rfl
  | succ n =>
    intro curOff hbytes hnext
    have hw0 := word32OfBytesLE_congr fun j hj => hbytes (curOff + j) (by omega) (by omega)
    unfold checkAtomNoTpidrBlockInsnsSlow; rw [← hrel]
    cases relocSiteAt a1.relocs curOff with
    | some r =>
      have hStep1 : checkAtomNoTpidrBlockInsnsSlow a1 n (curOff + 4) =
          checkAtomNoTpidrBlockInsnsSlow a2 n (curOff + 4) :=
        ih n (by omega) (curOff + 4) (fun i hlo hhi => hbytes i (by omega) (by omega))
          (fun _ => by simpa [show curOff + 4 + 4 * n = curOff + 4 * (n + 1) by omega] using hnext (by omega))
      dsimp only; split
      · rfl
      split
      · have hRelFwd : (relocSiteAt a1.relocs curOff).isNone = true ∨
            (relocSiteAt a1.relocs (curOff + 4)).isNone = true ∨
            (word32OfBytesLE a1.bytes curOff = word32OfBytesLE a2.bytes curOff ∧
             word32OfBytesLE a1.bytes (curOff + 4) = word32OfBytesLE a2.bytes (curOff + 4)) := by
          cases n with
          | zero => rcases hnext (by omega) with h1 | h2 | h3
                    · exact Or.inl (by simpa using h1)
                    · exact Or.inr (Or.inl (by simpa using h2))
                    · exact Or.inr (Or.inr ⟨hw0, word32OfBytesLE_congr (by simpa using h3)⟩)
          | succ _ => exact Or.inr (Or.inr ⟨hw0, word32OfBytesLE_congr fun j hj => hbytes (curOff + 4 + j) (by omega) (by omega)⟩)
        have hAdrp : relaxableAdrpAddAt a1 curOff = relaxableAdrpAddAt a2 curOff := by
          change relaxableAdrpAddWords a1.relocs _ _ _ = relaxableAdrpAddWords a2.relocs _ _ _
          rw [← hrel]; exact (relaxableWords_congr hRelFwd).1
        rw [hAdrp]; cases relaxableAdrpAddAt a2 curOff with
        | some _ =>
            cases n with
            | zero => rfl
            | succ n' =>
                exact ih n' (by omega) (curOff + 8) (fun i hlo hhi => hbytes i (by omega) (by omega))
                  (fun _ => by simpa [show curOff + 8 + 4 * n' = curOff + 4 * (n' + 2) by omega] using hnext (by omega))
        | none => exact hStep1
      · exact hStep1
    | none =>
      dsimp only; rw [hlen, hw0]; split
      · rfl
      · cases _root_.Arm64.decode (word32OfBytesLE a2.bytes curOff) with
        | none => rfl
        | some _ =>
            dsimp only; congr 1
            exact ih n (by omega) (curOff + 4)
              (fun i hlo hhi => hbytes i (by omega) (by omega))
              (fun _ => by simpa [show curOff + 4 + 4 * n = curOff + 4 * (n + 1) by omega] using hnext (by omega))

/-- Per-block congruence for `checkAtomNoTpidrBlockInsns`. -/
theorem checkAtomNoTpidrBlockInsns_congr {a1 a2 : CodeAtom}
    {bh : Arm64AtomBlockHint} {ranges : List (Nat × Nat)}
    (hlen : a1.bytes.length = a2.bytes.length) (hrel : a1.relocs = a2.relocs)
    (houtside : ∀ i, byteInRanges ranges i = false → a1.bytes[i]? = a2.bytes[i]?)
    (hlive : bh.dead = false) (hsafe : blockSafeForRanges a1 ranges bh = true) :
    checkAtomNoTpidrBlockInsns a1 bh.insnsLen bh.off =
    checkAtomNoTpidrBlockInsns a2 bh.insnsLen bh.off := by
  by_cases hz : bh.insnsLen = 0
  · unfold checkAtomNoTpidrBlockInsns; simp only [hz, beq_self_eq_true, Bool.true_or, Bool.true_and]; rfl
  unfold blockSafeForRanges at hsafe
  simp only [hlive, beq_false_of_ne hz, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hsafe
  have hSlow : checkAtomNoTpidrBlockInsnsSlow a1 bh.insnsLen bh.off =
      checkAtomNoTpidrBlockInsnsSlow a2 bh.insnsLen bh.off := by
    refine checkAtomNoTpidrBlockInsnsSlow_congr hlen hrel bh.insnsLen bh.off
      (fun i hlo hhi => houtside i (byteInRanges_false_of_spanDisjoint hsafe.1.1.1 hlo hhi)) ?_
    intro _; have hNextB := hsafe.1.2; simp only [Bool.or_eq_true] at hNextB
    rcases hNextB with (hDisj | hR1) | hR2
    · exact Or.inr (Or.inr fun j hj => houtside _ (byteInRanges_false_of_spanDisjoint hDisj (by omega) (by omega)))
    · exact Or.inl hR1
    · exact Or.inr (Or.inl hR2)
  exact Bool.eq_iff_iff.mpr (by rw [checkAtomNoTpidrBlockInsns_eq_true_iff,
    checkAtomNoTpidrBlockInsns_eq_true_iff, hSlow])

/-- Header congruence for `checkArm64AtomHeaderFor`: completely independent of `atom.bytes`,
    `atom.relocs`, `atom.id`, and non-entry block bodies. -/
theorem checkArm64AtomHeaderFor_congr {a1 a2 : CodeAtom}
    {cc : CallConv Arm64Loc} {hints : Arm64AtomHints} {fn1 fn2 : V4Fn}
    (halign : a1.align = a2.align) (halloc : fn1.allocas = fn2.allocas)
    (hblen : fn1.blocks.length = fn2.blocks.length) (hentry : fn1.entry = fn2.entry)
    (hentryParams : (fn1.blocks[fn1.entry]?.map (·.params.length)) =
      (fn2.blocks[fn2.entry]?.map (·.params.length))) :
    checkArm64AtomHeaderFor a1 cc hints fn1 =
    checkArm64AtomHeaderFor a2 cc hints fn2 := by
  unfold checkArm64AtomHeaderFor
  rw [halign, halloc, hblen, hentry]
  cases hints.blocks[fn2.entry]? with
  | none => rfl
  | some eh =>
      rw [hentry] at hentryParams
      cases h1 : fn1.blocks[fn2.entry]? <;> cases h2 : fn2.blocks[fn2.entry]?
      · rfl
      · simp [h1, h2] at hentryParams
      · simp [h1, h2] at hentryParams
      · simp only [h1, h2, Option.map_some, Option.some.injEq] at hentryParams
        simp only [hentryParams]

/-! ## 3. Multi-Block & Single-Block `checkArm64AtomNoTpidr` Patch Transfer -/

private theorem checkArm64AtomBlocksAux_patch_aux
    {atom atom' : CodeAtom} {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {mcfg0 : MachCFG _root_.Arm64.Instr} {initFreeSlots : List Int}
    {patched : List Nat} {ranges : List (Nat × Nat)}
    (hlen : atom.bytes.length = atom'.bytes.length) (hrel : atom.relocs = atom'.relocs)
    (hns : hintsNoSelfAtomRef atom.id atom'.id hints = true)
    (houtside : ∀ i, byteInRanges ranges i = false → atom.bytes[i]? = atom'.bytes[i]?) :
    ∀ (idx : Nat) (hs : List Arm64AtomBlockHint) (bs bs' : List V4Block),
      checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs = true →
      bs'.length = bs.length →
      (∀ j, ¬ patched.contains (idx + j) = true → bs'[j]? = bs[j]?) →
      (∀ j bh, hs[j]? = some bh → ¬ patched.contains (idx + j) = true → blockSafeForRanges atom ranges bh = true) →
      (∀ j bh blk', hs[j]? = some bh → bs'[j]? = some blk' → patched.contains (idx + j) = true →
        checkArm64AtomBlock atom' ccTable cc hints mcfg0 initFreeSlots bh blk' = true) →
      checkArm64AtomBlocksAux atom' ccTable cc hints mcfg0 initFreeSlots hs bs' = true
  | _, [], [], [], _, _, _, _, _ => rfl
  | _, [], _ :: _, _, hc, _, _, _, _ | _, _ :: _, [], _, hc, _, _, _, _ => by simp [checkArm64AtomBlocksAux] at hc
  | _, _ :: _, _ :: _, [], _, hbl, _, _, _ | _, [], [], _ :: _, _, hbl, _, _, _ => by simp at hbl
  | idx, h :: hs, b :: bs, b' :: bs', hc, hbl, hsame, hsafe, hpat => by
      simp only [checkArm64AtomBlocksAux, Bool.and_eq_true] at hc ⊢
      refine ⟨?_, checkArm64AtomBlocksAux_patch_aux hlen hrel hns houtside (idx + 1) hs bs bs' hc.2
        (Nat.succ.inj hbl)
        (fun j hj => hsame (j + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1] using hj))
        (fun j bh hbh hj => hsafe (j + 1) bh hbh (by simpa [Nat.add_assoc, Nat.add_comm 1] using hj))
        (fun j bh blk' hbh hbk hj => hpat (j + 1) bh blk' hbh hbk (by simpa [Nat.add_assoc, Nat.add_comm 1] using hj))⟩
      by_cases hp : patched.contains idx = true
      · exact hpat 0 h b' rfl rfl (by simpa using hp)
      · have hbeq : b' = b := Option.some.inj (hsame 0 (by simpa using hp)); subst hbeq
        rw [← checkArm64AtomBlock_congr hlen hrel hns houtside (hsafe 0 h rfl (by simpa using hp))]; exact hc.1

private theorem checkAtomNoTpidr_patch_aux
    {atom atom' : CodeAtom} {patched : List Nat} {ranges : List (Nat × Nat)}
    (hlen : atom.bytes.length = atom'.bytes.length) (hrel : atom.relocs = atom'.relocs)
    (houtside : ∀ i, byteInRanges ranges i = false → atom.bytes[i]? = atom'.bytes[i]?) :
    ∀ (idx : Nat) (hs : List Arm64AtomBlockHint),
      (hs.all fun bh => if bh.dead then true else checkAtomNoTpidrBlockInsns atom bh.insnsLen bh.off) = true →
      (∀ j bh, hs[j]? = some bh → ¬ patched.contains (idx + j) = true → blockSafeForRanges atom ranges bh = true) →
      (∀ j bh, hs[j]? = some bh → patched.contains (idx + j) = true →
        (if bh.dead then true else checkAtomNoTpidrBlockInsns atom' bh.insnsLen bh.off) = true) →
      (hs.all fun bh => if bh.dead then true else checkAtomNoTpidrBlockInsns atom' bh.insnsLen bh.off) = true
  | _, [], _, _, _ => rfl
  | idx, h :: hs, hc, hsafe, hpat => by
      simp only [List.all_cons, Bool.and_eq_true] at hc ⊢
      refine ⟨?_, checkAtomNoTpidr_patch_aux hlen hrel houtside (idx + 1) hs hc.2
        (fun j bh hbh hj => hsafe (j + 1) bh hbh (by simpa [Nat.add_assoc, Nat.add_comm 1] using hj))
        (fun j bh hbh hj => hpat (j + 1) bh hbh (by simpa [Nat.add_assoc, Nat.add_comm 1] using hj))⟩
      by_cases hp : patched.contains idx = true
      · exact hpat 0 h rfl (by simpa using hp)
      · by_cases hd : h.dead
        · simp [hd]
        · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc ⊢
          rw [← checkAtomNoTpidrBlockInsns_congr hlen hrel houtside (Bool.eq_false_iff.mpr hd)
            (hsafe 0 h rfl (by simpa using hp))]; exact hc.1

/-- Multi-block patch transfer for `checkArm64AtomNoTpidr`: certifies a mutated `atom'` and
    `fn'` from a pre-certified clean `checkArm64AtomNoTpidr atom ccTable hints fn = true`
    by checking ONLY the block indices in `patched`. -/
theorem checkArm64AtomNoTpidr_patch
    {atom atom' : CodeAtom} {ccTable : CallConvTable Arm64Loc}
    {hints : Arm64AtomHints} {fn fn' : V4Fn}
    (patched : List Nat) (ranges : List (Nat × Nat))
    (hclean : checkArm64AtomNoTpidr atom ccTable hints fn = true)
    (halign : atom'.align = atom.align) (hlen : atom'.bytes.length = atom.bytes.length)
    (hrel : atom'.relocs = atom.relocs) (hcc : fn'.cc = fn.cc)
    (hentry : fn'.entry = fn.entry) (halloc : fn'.allocas = fn.allocas)
    (hblen : fn'.blocks.length = fn.blocks.length)
    (houtside : ∀ i, byteInRanges ranges i = false → atom.bytes[i]? = atom'.bytes[i]?)
    (hsame : ∀ j, patched.contains j = false → fn'.blocks[j]? = fn.blocks[j]?)
    (hentryParams : (fn'.blocks[fn.entry]?.map (·.params.length)) =
      (fn.blocks[fn.entry]?.map (·.params.length)))
    (hns : hintsNoSelfAtomRef atom.id atom'.id hints = true)
    (hsafe : unpatchedBlocksSafe atom hints patched ranges = true)
    (hpat : checkPatchedBlocksNoTpidr atom' ccTable hints fn' patched = true) :
    checkArm64AtomNoTpidr atom' ccTable hints fn' = true := by
  unfold checkArm64AtomNoTpidr at hclean ⊢; simp only [Bool.and_eq_true] at hclean ⊢
  rcases hclean with ⟨hAtom, hNoTp⟩
  have hsafe' : ∀ j bh, hints.blocks[j]? = some bh → ¬ patched.contains (0 + j) = true →
      blockSafeForRanges atom ranges bh = true := fun j bh hbh hnp =>
    (Bool.or_eq_true _ _).mp
      (List.all_eq_true.mp hsafe (bh, j) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hbh)))
      |>.resolve_left (by simpa using hnp)
  constructor
  · unfold checkArm64Atom at hAtom ⊢; rw [hcc]
    cases hLk : ccTable.lookup fn.cc with
    | none => simp [hLk] at hAtom
    | some cc =>
        simp only [hLk, Bool.and_eq_true] at hAtom ⊢; rcases hAtom with ⟨hHdr, hBlks⟩
        constructor
        · rw [← checkArm64AtomHeaderFor_congr halign.symm halloc.symm hblen.symm hentry.symm
            (by rw [hentry]; exact hentryParams.symm)]
          exact hHdr
        · rw [hentry]
          refine checkArm64AtomBlocksAux_patch_aux hlen.symm hrel.symm hns houtside
            0 hints.blocks fn.blocks fn'.blocks hBlks hblen
            (fun j hj => hsame j (Bool.eq_false_iff.mpr (by simpa using hj))) hsafe' ?_
          intro j bh blk' hbh hbk hmem
          have hba := ((Bool.and_eq_true _ _).mp
            (List.all_eq_true.mp hpat j (List.contains_iff_mem.mp (by simpa using hmem)))).1
          unfold checkArm64AtomBlockAt at hba; rw [hcc, hLk, hentry, hbh, hbk] at hba; exact hba
  · unfold checkAtomNoTpidr at hNoTp ⊢
    refine checkAtomNoTpidr_patch_aux hlen.symm hrel.symm houtside 0 hints.blocks hNoTp hsafe' ?_
    intro j bh hbh hmem
    have hnt := ((Bool.and_eq_true _ _).mp
      (List.all_eq_true.mp hpat j (List.contains_iff_mem.mp (by simpa using hmem)))).2
    unfold checkAtomNoTpidrBlockAt at hnt; rw [hbh] at hnt; exact hnt

/-- Single-block convenience wrapper around `checkArm64AtomNoTpidr_patch`: patches block `k`
    with `blk'` for byte mutations confined to `[lo, hi)`. -/
theorem checkArm64AtomNoTpidr_patch_block
    {atom atom' : CodeAtom} {ccTable : CallConvTable Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn}
    (k lo hi : Nat) (blk' : V4Block)
    (hclean : checkArm64AtomNoTpidr atom ccTable hints fn = true)
    (halign : atom'.align = atom.align) (hlen : atom'.bytes.length = atom.bytes.length)
    (hrel : atom'.relocs = atom.relocs)
    (houtside : ∀ i, i < lo ∨ hi ≤ i → atom.bytes[i]? = atom'.bytes[i]?)
    (hentryParams : (k != fn.entry) ||
      (match fn.blocks[k]? with | some b => blk'.params.length == b.params.length | none => false) = true)
    (hns : hintsNoSelfAtomRef atom.id atom'.id hints = true)
    (hsafe : unpatchedBlocksSafe atom hints [k] [(lo, hi)] = true)
    (hblk : checkArm64AtomBlockAt atom' ccTable hints { fn with blocks := fn.blocks.set k blk' } k = true)
    (hnoTp : checkAtomNoTpidrBlockAt atom' hints k = true) :
    checkArm64AtomNoTpidr atom' ccTable hints { fn with blocks := fn.blocks.set k blk' } = true := by
  refine checkArm64AtomNoTpidr_patch [k] [(lo, hi)] hclean halign hlen hrel
    rfl rfl rfl List.length_set ?_ ?_ ?_ hns hsafe ?_
  · intro i hi'
    simp only [byteInRanges, List.any_cons, List.any_nil, Bool.or_false, decide_eq_false_iff_not] at hi'
    exact houtside i (by omega)
  · intro j hj
    exact List.getElem?_set_ne (Ne.symm fun heq => by
      subst heq; simp only [List.contains_cons, beq_self_eq_true, Bool.true_or] at hj; cases hj)
  · by_cases he : k = fn.entry
    · subst he; simp only [bne_self_eq_false, Bool.false_or] at hentryParams
      cases hb : fn.blocks[fn.entry]? with
      | none => rw [hb] at hentryParams; cases hentryParams
      | some b =>
          rw [hb] at hentryParams; dsimp only at hentryParams; simp only [beq_iff_eq] at hentryParams
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hb).1]
          show some blk'.params.length = some b.params.length
          rw [decide_eq_true_eq.mp hentryParams]
    · rw [List.getElem?_set_ne he]
  · simp [checkPatchedBlocksNoTpidr, hblk, hnoTp]

/-! ## 4. V4/V5 Block-Graph Transfer, Dead-Block Refinement, & L2 `raiseFn` Bridges -/

/-- Direct successor block IDs referenced by a V4 `Term`. -/
@[expose] def v4TermSuccs : Term → List BlockId
  | .br tgt _ => [tgt]
  | .condBr _ tb _ fb _ => [tb, fb]
  | .switch _ arms defTgt => arms.map Prod.fst ++ match defTgt with | some (d, _) => [d] | none => []
  | .ret _ | .tailCall _ _ _ | .tailCallInd _ _ _ | .unreachable => []

/-- Canonical dead V4 basic block (`ops := [], term := .unreachable`). -/
@[expose] def v4DeadBlock (params : List Ty := []) : V4Block :=
  { params := params, ops := [], term := .unreachable }

private theorem wpTerm_mono_succs {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (blkId : BlockId)
    {jump1 jump2 : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    (t : Term) (env : List Val)
    (hJump : ∀ b vs, b ∈ v4TermSuccs t → A.logic.Entails (jump1 b vs) (jump2 b vs)) :
    A.logic.Entails (wpTerm A lm envCtx blkId jump1 post tailPost t env)
      (wpTerm A lm envCtx blkId jump2 post tailPost t env) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  cases t with
  | br tgt _ => exact hJump tgt _ (by simp [v4TermSuccs])
  | condBr cond tb targs fb fargs =>
      unfold wpTerm; dsimp only
      have hb : A.logic.Entails
          (if (ProofLib.V4.envGet env cond).asBool then jump1 tb (ProofLib.V4.envGetList env targs)
           else jump1 fb (ProofLib.V4.envGetList env fargs))
          (if (ProofLib.V4.envGet env cond).asBool then jump2 tb (ProofLib.V4.envGetList env targs)
           else jump2 fb (ProofLib.V4.envGetList env fargs)) := by
        split
        · exact hJump tb _ (by simp [v4TermSuccs])
        · exact hJump fb _ (by simp [v4TermSuccs])
      cases lm with
      | erased => exact AtomSep.IPM.IpmLogic.sepConj_mono_right _ hb
      | traced => exact A.emitLeakTraced_mono _ _ _ hb
  | switch scrut arms defTgt =>
      unfold wpTerm; dsimp only
      cases hArm : arms[(ProofLib.V4.envGet env scrut).asNat]? with
      | some p =>
          rcases p with ⟨tgt, aargs⟩
          have hm : tgt ∈ v4TermSuccs (.switch scrut arms defTgt) := by
            simp only [v4TermSuccs, List.mem_append, List.mem_map]
            exact Or.inl ⟨(tgt, aargs), List.mem_of_getElem? hArm, rfl⟩
          cases lm with
          | erased => exact AtomSep.IPM.IpmLogic.sepConj_mono_right _ (hJump tgt _ hm)
          | traced => exact A.emitLeakTraced_mono _ _ _ (hJump tgt _ hm)
      | none =>
          cases defTgt with
          | none => exact A.logic.entails_refl _
          | some p =>
              rcases p with ⟨tgt, dargs⟩
              have hm : tgt ∈ v4TermSuccs (.switch scrut arms (some (tgt, dargs))) := by simp [v4TermSuccs]
              cases lm with
              | erased => exact AtomSep.IPM.IpmLogic.sepConj_mono_right _ (hJump tgt _ hm)
              | traced => exact A.emitLeakTraced_mono _ _ _ (hJump tgt _ hm)
  | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable => exact A.logic.entails_refl _

/-- Generalized block-graph transfer for `wpBlockTerm` over a successor-closed region `P_blk`,
    requiring a one-block proof ONLY at blocks where `fn1` and `fn2` differ. -/
theorem wpBlockTerm_transfer_region {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) {fn1 fn2 : V4Fn}
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (P_blk : BlockId → Prop)
    (hClosed : ∀ b blk, P_blk b → fn1.blocks[b]? = some blk → ∀ b' ∈ v4TermSuccs blk.term, P_blk b')
    (hBlock : ∀ b blk, P_blk b → fn1.blocks[b]? = some blk →
      fn2.blocks[b]? = some blk ∨
      ∀ vs, A.logic.Entails
        (wpBlockStep A lm envCtx cfg fn1 ab post tailPost onExit
          (wpBlockTerm A lm envCtx cfg fn2 ab post tailPost onExit) b vs)
        (wpBlockTerm A lm envCtx cfg fn2 ab post tailPost onExit b vs))
    {blkId : BlockId} {args : List Val} (hStart : P_blk blkId) :
    A.logic.Entails (wpBlockTerm A lm envCtx cfg fn1 ab post tailPost onExit blkId args)
      (wpBlockTerm A lm envCtx cfg fn2 ab post tailPost onExit blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  let Φ : BlockId → List Val → Prop_ := fun b vs =>
    A.logic.sepImp (A.logic.pure (P_blk b))
      (wpBlockTerm A lm envCtx cfg fn2 ab post tailPost onExit b vs)
  have hInd := wpBlockTerm_ind A lm envCtx cfg fn1 ab post tailPost onExit Φ (fun b vs => by
    refine A.logic.sepImp_intro ?_; rw [A.logic.sepConj_comm]
    refine A.logic.pure_sepConj_elim_left fun hP => ?_; unfold wpBlockStep
    cases h1 : fn1.blocks[b]? with
    | none => exact A.logic.pure_elim False.elim
    | some blk =>
        have hStep1 : A.logic.Entails
            (A.stepLeak lm (.blockEntry b) (wpOps A lm envCtx cfg ab onExit blk.ops vs.reverse fun env' =>
              wpTerm A lm envCtx b Φ post tailPost blk.term env'))
            (A.stepLeak lm (.blockEntry b) (wpOps A lm envCtx cfg ab onExit blk.ops vs.reverse fun env' =>
              wpTerm A lm envCtx b (wpBlockTerm A lm envCtx cfg fn2 ab post tailPost onExit)
                post tailPost blk.term env')) :=
          A.stepLeak_mono lm _ (wpOps_mono A lm envCtx cfg ab (fun _ _ h => h) blk.ops vs.reverse
            fun env' => wpTerm_mono_succs A lm envCtx b blk.term env' fun b' vs' hm =>
              A.logic.entails_trans (A.logic.pure_sepConj_intro_left (hClosed b blk hP h1 b' hm)
                (A.logic.entails_refl _)) (AtomSep.IPM.IpmLogic.sepImp_mp_symm _ _))
        rcases hBlock b blk hP h1 with h2 | hCustom
        · refine A.logic.entails_trans hStep1
            (A.logic.entails_trans ?_ (wpBlockTerm_unfold A lm envCtx cfg fn2 ab post tailPost onExit b vs))
          simp only [wpBlockStep, h2]; exact A.logic.entails_refl _
        · refine A.logic.entails_trans hStep1 ?_
          have hc := hCustom vs; simp only [wpBlockStep, h1] at hc; exact hc) blkId args
  exact A.logic.entails_trans hInd (A.logic.entails_trans
    (A.logic.pure_sepConj_intro_left hStart (A.logic.entails_refl _))
    (AtomSep.IPM.IpmLogic.sepImp_mp_symm _ _))

/-- Direct V5 counterpart of `VDecPatch.irReachesExit_map_fn`: transfers `wpBlockTerm`
    across any successor-closed block region `P_blk` where `fn1` and `fn2` have identical blocks. -/
theorem wpBlockTerm_map_fn {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) {fn1 fn2 : V4Fn}
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (P_blk : BlockId → Prop)
    (hMatch : ∀ b, P_blk b → fn1.blocks[b]? = fn2.blocks[b]?)
    (hClosed : ∀ b blk, P_blk b → fn1.blocks[b]? = some blk → ∀ b' ∈ v4TermSuccs blk.term, P_blk b')
    {blkId : BlockId} {args : List Val} (hStart : P_blk blkId) :
    A.logic.Entails (wpBlockTerm A lm envCtx cfg fn1 ab post tailPost onExit blkId args)
      (wpBlockTerm A lm envCtx cfg fn2 ab post tailPost onExit blkId args) :=
  wpBlockTerm_transfer_region A lm envCtx cfg ab post tailPost onExit P_blk hClosed
    (fun b blk hP h1 => Or.inl (by rw [← hMatch b hP, h1])) hStart

/-- Replacing any subset of blocks with `Term.unreachable` (`ops := []`) refines the original
    `V4Fn` under `.erased` (`FnRefinesTerm`), with zero extra machine-code verification. -/
theorem fnRefinesTerm_of_dead_blocks {Prop_ : Type} (A : V4Arch Prop_)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnDead fnLive : V4Fn}
    (hEntry : fnDead.entry = fnLive.entry)
    (hNone : ∀ (b : BlockId), fnDead.blocks[b]? = none → fnLive.blocks[b]? = none)
    (hBlocks : ∀ (b : BlockId) (bD : V4Block), fnDead.blocks[b]? = some bD →
      (bD.ops = [] ∧ bD.term = Term.unreachable ∧ (fnLive.blocks[b]?).isSome = true) ∨
      fnLive.blocks[b]? = some bD) :
    FnRefinesTerm A .erased ctx hPers fnDead fnLive := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  refine FnRefinesTerm.of_block_equiv A .erased ctx hPers hEntry hNone fun b bD hD => ?_
  rcases hBlocks b bD hD with ⟨hOps, hTerm, hSome⟩ | hEq
  · cases hL : fnLive.blocks[b]? with
    | none => simp [hL] at hSome
    | some bL =>
        refine ⟨bL, rfl, fun _ _ _ _ _ _ _ _ => ?_⟩
        simp only [hOps, hTerm, wpOps, wpTerm]; exact A.logic.pure_elim False.elim
  · exact ⟨bD, hEq, fun _ _ _ _ _ _ _ _ => A.logic.entails_refl _⟩

/-- L2 `raiseFn` preserves every unpatched block `j` unchanged. -/
theorem raiseFn_patch_getElem?_ne (lm : LeakModel) (hints : L2Hints)
    {fn fn' : V4Fn} {j : BlockId}
    (hRo : hints.rodata = [] ∨ (fnHasSyscall fn = false ∧ fnHasSyscall fn' = false))
    (hSame : fn'.blocks[j]? = fn.blocks[j]?) :
    (raiseFn lm fn' hints).blocks[j]? = (raiseFn lm fn hints).blocks[j]? := by
  rw [raiseFn_blocks_eq_map lm fn' hints (hRo.imp id And.right),
      raiseFn_blocks_eq_map lm fn hints (hRo.imp id And.left),
      List.getElem?_map, List.getElem?_map, hSame]

/-- L2 `raiseFn` on a single-block patched `fn'` computes `raiseBlock` ONLY on block `k`. -/
theorem raiseFn_set_getElem?_self (lm : LeakModel) (hints : L2Hints)
    {fn : V4Fn} {k : BlockId} {blk' : V4Block}
    (hRo : hints.rodata = [] ∨ fnHasSyscall { fn with blocks := fn.blocks.set k blk' } = false)
    (hlt : k < fn.blocks.length) :
    (raiseFn lm { fn with blocks := fn.blocks.set k blk' } hints).blocks[k]? =
      some (raiseBlock lm hints blk') := by
  rw [raiseFn_blocks_eq_map lm _ hints hRo, List.getElem?_map, List.getElem?_set_self hlt]; rfl

/-- Lift any `Arm64AbiLowerSoundTermNoTpidrWith` on `l1` to default L2 `raiseFn .erased l1 {}`. -/
theorem abiLowerSoundTermNoTpidrWith_raiseFn {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [hPers : SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {flavor : AbiFlavor} {abPred : (AllocaId → BitVec 64) → Prop} {l1 : V4Fn}
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred l1) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred
      (raiseFn .erased l1 {}) :=
  hLower.of_refines (raiseFn_meta .erased l1 {}).2.2 (Entails.refl _)
    (raiseFn_refines_term arm64V4Arch .erased ctx hPers l1 {}
      (fun _ _ h => by cases h) (fun _ _ h => by cases h))

/-! ## 5. Private End-to-End Self-Test (`checkArm64AtomNoTpidr_patch_block`) -/

private def selfTestCc : CallConv Arm64Loc := ProofLib.Arm64.V4.aapcs64CallConv 0 1 0 0 false
private def selfTestCcTable : CallConvTable Arm64Loc :=
  { lookup := fun id => if id == 0 then some selfTestCc else none }
private def selfTestSaved : PreservedMap Arm64Loc :=
  @PreservedMap.allInReg Arm64Loc ProofLib.Arm64.V4.arm64LocDecEq .sp selfTestCc
private def selfTestAtomClean : CodeAtom :=
  { id := ⟨"v5patch_clean", 0⟩, align := 4, relocs := []
    bytes := [0x20#8, 0x00#8, 0x80#8, 0xd2#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8] }
private def selfTestAtomMut : CodeAtom :=
  { id := ⟨"v5patch_mut", 1⟩, align := 4, relocs := []
    bytes := [0x40#8, 0x00#8, 0x80#8, 0xd2#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8] }
private def selfTestHints : Arm64AtomHints :=
  { frameSize := 0, maxCalleeStack := 0, chunks := [], spills := [], callees := []
    blocks :=
      [ { off := 0, insnsLen := 1, entryLocs := [], spOff := 0, saved := selfTestSaved,
          retState := .inReg, freeSlots := [] },
        { off := 4, insnsLen := 1, entryLocs := [(Arm64Loc.x0, 0)], spOff := 0,
          saved := selfTestSaved, retState := .inReg, freeSlots := [] } ] }
private def selfTestFnClean : V4Fn :=
  { cc := 0, entry := 0, allocas := []
    blocks :=
      [ { params := [], ops := [.pure (.const .w64 1#64) []], term := .br 1 [0] },
        { params := [.int .w64], ops := [], term := .ret [0] } ] }
private def selfTestBlk0Mut : V4Block :=
  { params := [], ops := [.pure (.const .w64 2#64) []], term := .br 1 [0] }

private theorem selfTestClean_ok :
    checkArm64AtomNoTpidr selfTestAtomClean selfTestCcTable selfTestHints selfTestFnClean = true := by
  decide +kernel

example : checkArm64AtomNoTpidr selfTestAtomMut selfTestCcTable selfTestHints
    { selfTestFnClean with blocks := selfTestFnClean.blocks.set 0 selfTestBlk0Mut } = true := by
  refine checkArm64AtomNoTpidr_patch_block 0 0 4 selfTestBlk0Mut
    selfTestClean_ok rfl rfl rfl ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  intro i hi
  rcases hi with hlt | hge
  · omega
  · match i, hge with
    | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    | _ + 8, _ => simp [selfTestAtomClean, selfTestAtomMut]

end BugInjection.Proofs.Computational.Tier1a.V5Patch
