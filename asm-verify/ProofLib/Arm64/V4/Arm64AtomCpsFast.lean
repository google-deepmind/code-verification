/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomBridge.Checkers
import ProofLib.Arm64.V4.Arm64FastRules
import ProofLib.Arm64.V4.Arm64FastRulesMem
import ProofLib.Arm64.V4.Arm64Rules
import ProofLib.Arm64.Object.ElfSlice

/-!
# Kernel-Fast CPS Cert 1 Primitives (`ProofLib.Arm64.V4.Arm64AtomCpsFast`)

Zero-TCB fast primitives and soundness bridges for `ProofLib.Arm64.V4.Arm64AtomCps`:
1. `CpsBytesCursor` (`Nat × List (BitVec 8)`) + `cpsSeekBytes` avoiding `O(curOff)` `List.drop`
   and `O(atomSize)` `List.length` on every instruction.
2. `checkCpsCoreNoRelocStepFast`: single-dispatch fast ALU / Flags / Mem / MemExt step checker
   over `FastStepState`, backed directly by the public soundness theorems in `Arm64FastRules` and
   `Arm64FastRulesMem` (falling back to `checkCpsNoRelocStep` on prologues/epilogues/BFXIL/SVC).
3. `relaxableAdrpAddFast`, `isInRelaxablePair_false_of_call26`, and `checkCpsCall26Rem` (with
   exact `mapCalleeStacks` lifting) avoiding per-instruction `atom.relocs` and `atom.bytes` scans.
4. `l1StepRel_locMap_equiv`: `L1StepRel` invariance under pointwise `LocMap.lookup` equivalence.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open AtomSep.FastDecode

public section

/-! ## 1. `CpsBytesCursor` & Byte-Slice Lemmas -/

/-- Incremental `(offset, remBytes)` cursor into `atom.bytes`. -/
abbrev CpsBytesCursor := Nat × List (BitVec 8)

/-- Seek `cur` to `targetOff`, advancing forward via `v4DropFast` when possible. -/
@[expose] def cpsSeekBytes (bytes : List (BitVec 8)) (targetOff : Nat)
    (cur : CpsBytesCursor) : List (BitVec 8) :=
  if Nat.beq cur.1 targetOff then
    cur.2
  else if Nat.ble cur.1 targetOff then
    v4DropFast (Nat.sub targetOff cur.1) cur.2
  else
    v4DropFast targetOff bytes

theorem cpsSeekBytes_eq (bytes : List (BitVec 8)) (targetOff : Nat)
    {cur : CpsBytesCursor} (hCur : cur.2 = bytes.drop cur.1) :
    cpsSeekBytes bytes targetOff cur = bytes.drop targetOff := by
  unfold cpsSeekBytes
  cases hEq : Nat.beq cur.1 targetOff with
  | true =>
      have hT : cur.1 = targetOff := Nat.eq_of_beq_eq_true hEq
      subst hT
      simpa using hCur
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hLe : Nat.ble cur.1 targetOff with
      | true =>
          have hLe' : cur.1 ≤ targetOff := Nat.le_of_ble_eq_true hLe
          simp only [↓reduceIte, v4DropFast_eq_drop, hCur, List.drop_drop]
          congr 1
          change cur.1 + (targetOff - cur.1) = targetOff
          omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, v4DropFast_eq_drop]

theorem bytes4_drop_len_le {bytes : List (BitVec 8)} {off : Nat} {b0 b1 b2 b3 : BitVec 8}
    {rest : List (BitVec 8)} (h : bytes.drop off = b0 :: b1 :: b2 :: b3 :: rest) :
    off + 4 ≤ bytes.length := by
  have hLen := congrArg List.length h
  simp only [List.length_drop, List.length_cons] at hLen
  omega

theorem word32OfBytesLE_of_drop {bytes : List (BitVec 8)} {off : Nat} {b0 b1 b2 b3 : BitVec 8}
    {rest : List (BitVec 8)} (h : bytes.drop off = b0 :: b1 :: b2 :: b3 :: rest) :
    word32OfBytesLE bytes off = b3 ++ b2 ++ b1 ++ b0 := by
  have hget : ∀ k, bytes[off + k]? = (bytes.drop off)[k]? := fun k => by
    rw [List.getElem?_drop]
  have h0 : bytes[off]? = some b0 := by simpa [h] using hget 0
  have h1 : bytes[off + 1]? = some b1 := by simpa [h] using hget 1
  have h2 : bytes[off + 2]? = some b2 := by simpa [h] using hget 2
  have h3 : bytes[off + 3]? = some b3 := by simpa [h] using hget 3
  unfold word32OfBytesLE
  simp [List.getD_eq_getElem?_getD, h0, h1, h2, h3]

theorem word32Of4Bytes_eq (b0 b1 b2 b3 : BitVec 8) :
    word32Of4Bytes (b0, b1, b2, b3) = b3 ++ b2 ++ b1 ++ b0 :=
  rfl

/-! ## 2. Relocation Fast Paths (`isInRelaxablePair`, `relaxableAdrpAddFast`, `checkCpsCall26Rem`) -/

theorem isInRelaxablePair_false_of_call26 {atom : CodeAtom} {off : Nat} {r : RelocSite}
    (hRel : relocSiteAt atom.relocs off = some r) (hKind : r.kind = .call26) :
    isInRelaxablePair atom off = false := by
  rw [isInRelaxablePair_eq_false_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold relaxableAdrpAddAt; rw [hRel]; simp [hKind]
  · unfold relaxableGotPairAt; rw [hRel]; simp [hKind]
  · unfold relaxableTlsIePairAt; rw [hRel]; simp [hKind]
  · unfold isRelaxableSecondWord
    cases h4 : decide (4 ≤ off) with
    | false => rfl
    | true =>
        have hGe : 4 ≤ off := of_decide_eq_true h4
        have hoff : (off - 4) + 4 = off := by omega
        simp only [Bool.true_and, Bool.or_eq_false_iff, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · cases hp : relaxableAdrpAddAt atom (off - 4) with
          | none => rfl
          | some p =>
              obtain ⟨_, _, r2, hr2, hk2, _, _⟩ := relaxableAdrpAddAt_some hp
              rw [hoff, hRel] at hr2; cases hr2; rw [hKind] at hk2; cases hk2
        · cases hp : relaxableGotPairAt atom (off - 4) with
          | none => rfl
          | some p =>
              obtain ⟨_, _, _, r2, hr2, hk2, _, _⟩ := relaxableGotPairAt_some hp
              rw [hoff, hRel] at hr2; cases hr2; rw [hKind] at hk2; cases hk2
        · cases hp : relaxableTlsIePairAt atom (off - 4) with
          | none => rfl
          | some p =>
              obtain ⟨_, _, _, r2, hr2, hk2, _, _⟩ := relaxableTlsIePairAt_some hp
              rw [hoff, hRel] at hr2; cases hr2; rw [hKind] at hk2; cases hk2

theorem relaxableAdrpAddAt_none_of_reloc_none {atom : CodeAtom} {off : Nat}
    (hRel : relocSiteAt atom.relocs off = none) :
    relaxableAdrpAddAt atom off = none := by
  unfold relaxableAdrpAddAt; rw [hRel]

theorem relaxableAdrpAddAt_none_of_kind_ne {atom : CodeAtom} {off : Nat} {r : RelocSite}
    (hRel : relocSiteAt atom.relocs off = some r) (hNe : r.kind ≠ .adrpHi21) :
    relaxableAdrpAddAt atom off = none := by
  unfold relaxableAdrpAddAt; rw [hRel]
  have hB : (r.kind != .adrpHi21) = true := bne_iff_ne.mpr hNe
  simp [hB]

/-- `RelocIndex` + pre-fetched `(w0, w1)` equivalent of `relaxableAdrpAddAt`. -/
@[expose] def relaxableAdrpAddFast (relocIdx : RelocIndex) (off : Nat) (r1 : RelocSite)
    (w0 w1 : BitVec 32) : Option (BitVec 32 × RelocSite) :=
  if r1.kind != .adrpHi21 then none
  else
    match relocIdx.lookup (off + 4) with
    | none => none
    | some r2 =>
        let rd := w0 &&& 0x1f#32
        if r2.kind == .addLo12 &&
           r1.target == r2.target &&
           r1.addend == r2.addend &&
           isAdrpWord w0 &&
           isAdrpWord (0x90000000#32 ||| rd) &&
           isAddImm64Word w1 &&
           rd == (w1 &&& 0x1f#32) &&
           rd == ((w1 >>> 5) &&& 0x1f#32) &&
           rd != 0x1f#32 then
          some (rd, r1)
        else none

theorem relaxableAdrpAddFast_eq (atom : CodeAtom) (off : Nat) (r1 : RelocSite)
    (w0 w1 : BitVec 32)
    (hRel : relocSiteAt atom.relocs off = some r1)
    (hw0 : w0 = word32OfBytesLE atom.bytes off)
    (hw1 : w1 = word32OfBytesLE atom.bytes (off + 4)) :
    relaxableAdrpAddFast (RelocIndex.ofList atom.relocs) off r1 w0 w1 =
      relaxableAdrpAddAt atom off := by
  unfold relaxableAdrpAddFast relaxableAdrpAddAt
  rw [hRel, RelocIndex.lookup_ofList, hw0, hw1]
  rfl

/-- `RelocSite` + `w0` equivalent of `checkArm64AtomCall26` avoiding `atom.relocs`/`atom.bytes` scans. -/
@[expose] def checkCpsCall26Rem (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (off : Nat)
    (r : RelocSite) (w0 : BitVec 32) (st : Arm64StepState) (op : Op) :
    Option Arm64StepState :=
  match op with
  | .call sym ccId argVars =>
      match hints.callees.find? fun c =>
          (c.sym == sym) && (c.ccId == ccId) &&
          (c.target == r.target) && (c.addend == r.addend) with
      | none => none
      | some desc =>
          match ccTable.lookup ccId with
          | none => none
          | some calleeCc =>
              if (r.kind == .call26) &&
                 decide (r.offset = off) &&
                 ((w0 &&& 0xfc000000#32) == 0x94000000#32) &&
                 !calleeCc.callerReturnSlot &&
                 decide (calleeCc.stackAlign = 16) &&
                 decide (st.spOffset = -(hints.frameSize : Int)) &&
                 decide (desc.stackNeed ≤ hints.maxCalleeStack) &&
                 (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome &&
                 !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30) &&
                 checkLocsVars st.locMap calleeCc.argLocs argVars &&
                 @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                   st.retState [Arm64Loc.x30] &&
                 arm64SavedOkAcrossFnSpecCall st.savedMap &&
                 arm64V8To15InReg st.savedMap then
                some { st with locMap := arm64AtomCallNextLocMap st.locMap calleeCc }
              else none
  | _ => none

theorem checkCpsCall26Rem_eq (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (off : Nat)
    (r : RelocSite) (w0 : BitVec 32) (st : Arm64StepState) (op : Op)
    (hRel : relocSiteAt atom.relocs off = some r)
    (hw0 : w0 = word32OfBytesLE atom.bytes off) :
    checkCpsCall26Rem ccTable cc hints off r w0 st op =
      checkArm64AtomCall26 atom ccTable cc hints off st op := by
  unfold checkCpsCall26Rem checkArm64AtomCall26
  cases op with
  | call sym ccId argVars =>
      dsimp only
      rw [hRel, hw0]
      rfl
  | _ => rfl

private theorem list_find?_map_stackNeed (f : Arm64AtomCalleeDesc → Nat)
    (p : Arm64AtomCalleeDesc → Bool)
    (hp : ∀ d, p { d with stackNeed := f d } = p d) :
    ∀ (l : List Arm64AtomCalleeDesc),
      (l.map fun d => { d with stackNeed := f d }).find? p =
        (l.find? p).map (fun d => { d with stackNeed := f d })
  | [] => rfl
  | d :: ds => by
      simp only [List.map_cons, List.find?_cons, hp d]
      cases p d <;> simp [list_find?_map_stackNeed f p hp ds]

private theorem list_filter_map_stackNeed (f : Arm64AtomCalleeDesc → Nat) :
    ∀ (l : List Arm64AtomCalleeDesc),
      (l.map fun d => { d with stackNeed := f d }).filter (fun c => c.flavor != .goInternal) =
        (l.filter (fun c => c.flavor != .goInternal)).map (fun d => { d with stackNeed := f d })
  | [] => rfl
  | d :: ds => by
      simp only [List.map_cons, List.filter_cons]
      cases (d.flavor != .goInternal) <;> simp [list_filter_map_stackNeed f ds]

private theorem callConvToCallSig?_isSome_stackNeed (cc : CallConv Arm64Loc) (s1 s2 : Nat)
    (fl : AbiFlavor) :
    (callConvToCallSig? cc s2 fl).isSome = (callConvToCallSig? cc s1 fl).isSome := by
  unfold callConvToCallSig? callConvToCallSigAux
  cases List.mapM arm64LocToRegLoc? cc.argLocs <;> cases List.mapM arm64LocToRegLoc? cc.retLocs <;> rfl

theorem checkCpsCall26Rem_mapCalleeStacks (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (maxCallee' : Nat)
    (f : Arm64AtomCalleeDesc → Nat) (off : Nat) (r : RelocSite) (w0 : BitVec 32)
    (st st' : Arm64StepState) (op : Op)
    (hLe : ∀ d ∈ hints.callees, f d ≤ maxCallee')
    (hOk : checkCpsCall26Rem ccTable cc hints off r w0 st op = some st') :
    checkCpsCall26Rem ccTable cc
      { hints with
        maxCalleeStack := maxCallee'
        callees := hints.callees.map (fun d => { d with stackNeed := f d }) }
      off r w0 st op = some st' := by
  unfold checkCpsCall26Rem at hOk ⊢
  cases op with
  | call sym ccId argVars =>
      dsimp only at hOk ⊢
      rw [list_find?_map_stackNeed f _ (fun _ => rfl)]
      cases hFind : hints.callees.find? (fun c =>
          (c.sym == sym) && (c.ccId == ccId) &&
          (c.target == r.target) && (c.addend == r.addend)) with
      | none => rw [hFind] at hOk; cases hOk
      | some desc =>
          rw [hFind] at hOk
          dsimp only [Option.map_some] at hOk ⊢
          have hMem : desc ∈ hints.callees := List.mem_of_find?_eq_some hFind
          have hLe' : f desc ≤ maxCallee' := hLe desc hMem
          cases hCc : ccTable.lookup ccId with
          | none => rw [hCc] at hOk; cases hOk
          | some calleeCc =>
              rw [hCc] at hOk; dsimp only at hOk ⊢
              rw [callConvToCallSig?_isSome_stackNeed calleeCc desc.stackNeed (f desc) desc.flavor]
              split at hOk
              · rename_i hCond
                have hCond' :
                    ((r.kind == .call26) &&
                     decide (r.offset = off) &&
                     ((w0 &&& 0xfc000000#32) == 0x94000000#32) &&
                     !calleeCc.callerReturnSlot &&
                     decide (calleeCc.stackAlign = 16) &&
                     decide (st.spOffset = -(hints.frameSize : Int)) &&
                     decide (f desc ≤ maxCallee') &&
                     (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome &&
                     !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30) &&
                     checkLocsVars st.locMap calleeCc.argLocs argVars &&
                     @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                       st.retState [Arm64Loc.x30] &&
                     arm64SavedOkAcrossFnSpecCall st.savedMap &&
                     arm64V8To15InReg st.savedMap) = true := by
                  simp only [Bool.and_eq_true] at hCond ⊢
                  rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
                  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, decide_eq_true hLe'⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
                simp only [hCond', ↓reduceIte]
                exact hOk
              · cases hOk
  | _ => cases hOk

theorem filter_map_stackNeed_eq (f : Arm64AtomCalleeDesc → Nat) (l : List Arm64AtomCalleeDesc) :
    (l.map fun d => { d with stackNeed := f d }).filter (fun c => c.flavor != .goInternal) =
      (l.filter (fun c => c.flavor != .goInternal)).map (fun d => { d with stackNeed := f d }) :=
  list_filter_map_stackNeed f l

/-! ## 3. Fast Terminator & Free-Slot Soundness Bridges -/

theorem checkTermFreeSlotsFast_eq_cps (blocks : List Arm64AtomBlockHint)
    (initFreeSlots freeSlots : List Int) (term : Term) :
    checkTermFreeSlotsFast (IdxTree.ofList blocks) initFreeSlots freeSlots term =
      checkTermFreeSlots blocks initFreeSlots freeSlots term := by
  cases term with
  | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable => rfl
  | br tgt _ =>
      simp only [checkTermFreeSlotsFast, checkTermFreeSlots, IdxTree.get?_ofList]
  | condBr _ tBlk _ eBlk _ =>
      simp only [checkTermFreeSlotsFast, checkTermFreeSlots, IdxTree.get?_ofList]
  | switch _ arms defTgt =>
      simp only [checkTermFreeSlotsFast, checkTermFreeSlots, IdxTree.get?_ofList]

private theorem cps_mcfgOfBase_blocks_addr (entry : BlockId) (blocks : List Arm64AtomBlockHint) :
    ∀ b : Nat, (mcfgOfBase 0#64 entry blocks).blocks[b]?.map MachBlock.addr =
      blocks[b]?.map fun (h : Arm64AtomBlockHint) => BitVec.ofNat 64 h.off := by
  intro b
  unfold mcfgOfBase
  simp only [List.getElem?_map, Option.map_map]
  cases blocks[b]? with
  | none => rfl
  | some h => simp [BitVec.zero_add]

theorem checkArm64FallthroughFast_sound_cps (entry : BlockId) (blocks : List Arm64AtomBlockHint)
    (nextPc : BitVec 64) {fst : FastStepState} {st : Arm64StepState}
    (ops : List Op) (term : Term)
    (hRel : FastStepState.Rel fst st)
    (hChk : checkArm64FallthroughFast (IdxTree.ofList blocks) nextPc fst ops term = true) :
    checkArm64Fallthrough (mcfgOfBase 0#64 entry blocks)
      (fun id => match blocks[id]? with | some b => b.entryLocs | none => [])
      (fun id => match blocks[id]? with | some b => b.spOff | none => 0)
      (fun id => match blocks[id]? with | some b => b.saved | none => [])
      (fun id => match blocks[id]? with | some b => b.retState | none => .inReg)
      nextPc st ops term = true := by
  have h := checkArm64FallthroughFast_sound (mcfgOfBase 0#64 entry blocks) blocks
    (cps_mcfgOfBase_blocks_addr entry blocks) nextPc ops term hRel hChk
  have he1 : (fun b : BlockId => (blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []) =
      (fun id => match blocks[id]? with | some b => b.entryLocs | none => []) := by
    funext id; cases blocks[id]? <;> rfl
  have he2 : (fun b : BlockId => (blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0) =
      (fun id => match blocks[id]? with | some b => b.spOff | none => 0) := by
    funext id; cases blocks[id]? <;> rfl
  have he3 : (fun b : BlockId => (blocks[b]?.map Arm64AtomBlockHint.saved).getD []) =
      (fun id => match blocks[id]? with | some b => b.saved | none => []) := by
    funext id; cases blocks[id]? <;> rfl
  have he4 : (fun b : BlockId => (blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg) =
      (fun id => match blocks[id]? with | some b => b.retState | none => .inReg) := by
    funext id; cases blocks[id]? <;> rfl
  rwa [he1, he2, he3, he4] at h

theorem checkArm64TermFast_sound_cps (cc : CallConv Arm64Loc) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint) (pc : BitVec 64) (insn : Instr)
    {fst : FastStepState} {st : Arm64StepState} (ops : List Op) (term : Term)
    (hRel : FastStepState.Rel fst st)
    (hChk : checkArm64TermFast cc (IdxTree.ofList blocks)
      (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) pc insn fst ops term = true) :
    checkArm64Term cc (mcfgOfBase 0#64 entry blocks)
      (fun id => match blocks[id]? with | some b => b.entryLocs | none => [])
      (fun id => match blocks[id]? with | some b => b.spOff | none => 0)
      (fun id => match blocks[id]? with | some b => b.saved | none => [])
      (fun id => match blocks[id]? with | some b => b.retState | none => .inReg)
      pc insn st ops term = true := by
  have h := checkArm64TermFast_sound cc (mcfgOfBase 0#64 entry blocks) blocks
    (cps_mcfgOfBase_blocks_addr entry blocks) pc insn ops term hRel hChk
  have he1 : (fun b : BlockId => (blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []) =
      (fun id => match blocks[id]? with | some b => b.entryLocs | none => []) := by
    funext id; cases blocks[id]? <;> rfl
  have he2 : (fun b : BlockId => (blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0) =
      (fun id => match blocks[id]? with | some b => b.spOff | none => 0) := by
    funext id; cases blocks[id]? <;> rfl
  have he3 : (fun b : BlockId => (blocks[b]?.map Arm64AtomBlockHint.saved).getD []) =
      (fun id => match blocks[id]? with | some b => b.saved | none => []) := by
    funext id; cases blocks[id]? <;> rfl
  have he4 : (fun b : BlockId => (blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg) =
      (fun id => match blocks[id]? with | some b => b.retState | none => .inReg) := by
    funext id; cases blocks[id]? <;> rfl
  rwa [he1, he2, he3, he4] at h

/-! ## 4. Fast Non-Relocation Step Dispatcher (`checkCpsCoreNoRelocStepFast`) -/

/-- Result of fast `FastStepState` dispatch for one non-relocated CPS instruction. -/
inductive CpsFastStepRes where
  | stdInsn (fst' : FastStepState) (opsRest : List Op)
  | memExt (fst' : FastStepState) (opsRest : List Op)
  | fallback

@[expose] def wrapCpsStd (r : Option (FastStepState × List Op)) : CpsFastStepRes :=
  match r with
  | some (fst', opsRest) => .stdInsn fst' opsRest
  | none => .fallback

@[expose] def wrapCpsMemExt (r : Option (FastStepState × List Op)) : CpsFastStepRes :=
  match r with
  | some (fst', opsRest) => .memExt fst' opsRest
  | none => .fallback

private theorem wrapCpsStd_eq_stdInsn {r : Option (FastStepState × List Op)} {fst' opsRest}
    (h : wrapCpsStd r = .stdInsn fst' opsRest) : r = some (fst', opsRest) := by
  cases r with
  | none => cases h
  | some p => rcases p with ⟨a, b⟩; cases h; rfl

private theorem wrapCpsStd_ne_memExt {r : Option (FastStepState × List Op)} {fst' opsRest}
    (h : wrapCpsStd r = .memExt fst' opsRest) : False := by
  cases r with
  | none => cases h
  | some p => rcases p with ⟨a, b⟩; cases h

private theorem wrapCpsMemExt_eq_memExt {r : Option (FastStepState × List Op)} {fst' opsRest}
    (h : wrapCpsMemExt r = .memExt fst' opsRest) : r = some (fst', opsRest) := by
  cases r with
  | none => cases h
  | some p => rcases p with ⟨a, b⟩; cases h; rfl

private theorem wrapCpsMemExt_ne_stdInsn {r : Option (FastStepState × List Op)} {fst' opsRest}
    (h : wrapCpsMemExt r = .stdInsn fst' opsRest) : False := by
  cases r with
  | none => cases h
  | some p => rcases p with ⟨a, b⟩; cases h

/-- Single-dispatch fast non-relocation step checker over `FastStepState` covering ALU, Flags,
    FP/SIMD, Mem, and SP-alloca/LDP/STP instructions; returns `.fallback` for prologues,
    epilogues, `BFXIL`, `SVC`, atomics, and untracked `MOVK`. -/
@[expose] def checkCpsCoreNoRelocStepFast (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) (fst : FastStepState) (remOps : List Op) : CpsFastStepRes :=
  match insn with
  | .nop | .hint _ | .prfm _ _ | .prfmLit _ _ | .barrier _ _
  | .dataProc1 .. | .dataProc2 .. | .dataProc3 .. | .bitfield .. | .extr .. | .simdImmShift ..
  | .fmovGprVec .. | .fpDataProc1 .. | .fpDataProc2 .. | .fpDataProc3 .. | .fpImm ..
  | .fpCompare .. | .fpCondCompare .. | .fpFixedConv ..
  | .simdFabdScalar .. | .simdIntToFpScalar .. | .simdFpToIntScalar ..
  | .simdThreeSame .. | .simdTwoRegMisc .. | .simdAcrossLanes .. | .simdPermute ..
  | .simdExt .. | .simdAddpScalar .. | .simdTbl .. | .simdDupScalar ..
  | .simdThreeDiff ..
  | .moveWide .. =>
      wrapCpsStd (checkArm64AluInsnFast .erased cc insn fst remOps)
  | .addSubImm w op rd rn _ _ =>
      match w, rn with
      | .W64, .sp =>
          match op, rd with
          | .ADD, .gpr idx =>
              if !Nat.beq idx.toNat 31 && isAllocaOpHead remOps then
                wrapCpsMemExt (checkArm64MemExtInsnFast cc localBaseOff? insn fst remOps)
              else .fallback
          | _, _ => .fallback
      | _, _ =>
          match op with
          | .ADDS | .SUBS => wrapCpsStd (checkArm64FlagsInsnFast .erased cc insn fst remOps)
          | .ADD | .SUB => wrapCpsStd (checkArm64AluInsnFast .erased cc insn fst remOps)
  | .addSubExt w op _ rn _ _ _ =>
      match w, rn with
      | .W64, .sp => .fallback
      | _, _ =>
          match op with
          | .ADDS | .SUBS => wrapCpsStd (checkArm64FlagsInsnFast .erased cc insn fst remOps)
          | .ADD | .SUB => wrapCpsStd (checkArm64AluInsnFast .erased cc insn fst remOps)
  | .addSubShift _ op _ _ _ _ _ =>
      match op with
      | .ADDS | .SUBS => wrapCpsStd (checkArm64FlagsInsnFast .erased cc insn fst remOps)
      | .ADD | .SUB => wrapCpsStd (checkArm64AluInsnFast .erased cc insn fst remOps)
  | .logicalImm _ op _ _ _ | .logicalShift _ op _ _ _ _ _ =>
      match op with
      | .ANDS | .BICS => wrapCpsStd (checkArm64FlagsInsnFast .erased cc insn fst remOps)
      | _ => wrapCpsStd (checkArm64AluInsnFast .erased cc insn fst remOps)
  | .addSubCarry .. | .condCompareReg .. | .condCompareImm .. | .condSelect .. | .fpCondSelect .. =>
      wrapCpsStd (checkArm64FlagsInsnFast .erased cc insn fst remOps)
  | .str sz rt addr =>
      match addr with
      | .Offset .sp _ | .UnscaledOffset .sp _ =>
          let isX64 := match sz with | .X64 => true | _ => false
          if isX64 && canBePrologueSpillReg fst rt then .fallback
          else if isDirectAllocaMemHead remOps then
            wrapCpsMemExt (checkArm64MemExtInsnFast cc localBaseOff? insn fst remOps)
          else
            wrapCpsStd (checkArm64MemOrSimdFast cc insn fst remOps)
      | .PreIndex .sp _ | .PostIndex .sp _ => .fallback
      | _ => wrapCpsStd (checkArm64MemOrSimdFast cc insn fst remOps)
  | .ldr w sz signed rt addr =>
      match addr with
      | .Offset .sp imm | .UnscaledOffset .sp imm =>
          let isW64X64 := match w, sz, signed with | .W64, .X64, false => true | _, _, _ => false
          if isW64X64 && canBeEpilogueReloadReg fst (fst.spOffset + imm.toInt) rt then .fallback
          else if isDirectAllocaMemHead remOps then
            wrapCpsMemExt (checkArm64MemExtInsnFast cc localBaseOff? insn fst remOps)
          else
            wrapCpsStd (checkArm64MemOrSimdFast cc insn fst remOps)
      | .PostIndex .sp _ => .fallback
      | _ => wrapCpsStd (checkArm64MemOrSimdFast cc insn fst remOps)
  | .stp w rt1 rt2 addr =>
      match w with
      | .W64 =>
          let mayPrologue :=
            match addr with
            | .PreIndex .sp _ | .Offset .sp _ | .UnscaledOffset .sp _ =>
                canBePrologueSpillReg fst rt1 && canBePrologueSpillReg fst rt2
            | _ => false
          if mayPrologue then .fallback
          else wrapCpsMemExt (checkArm64MemExtInsnFast cc localBaseOff? insn fst remOps)
      | .W32 => wrapCpsStd (checkArm64MemOrSimdFast cc insn fst remOps)
  | .ldp w signed rt1 rt2 addr =>
      match w, signed with
      | .W64, false =>
          let mayEpilogue :=
            match addr with
            | .PostIndex .sp _ => true
            | .Offset .sp imm | .UnscaledOffset .sp imm =>
                let ea := fst.spOffset + imm.toInt
                canBeEpilogueReloadReg fst ea rt1 && canBeEpilogueReloadReg fst (ea + 8) rt2
            | _ => false
          if mayEpilogue then .fallback
          else wrapCpsMemExt (checkArm64MemExtInsnFast cc localBaseOff? insn fst remOps)
      | .W32, _ | .W64, true => wrapCpsStd (checkArm64MemOrSimdFast cc insn fst remOps)
  | .ldrSimd _ _ addr | .strSimd _ _ addr | .ldpSimd _ _ _ addr | .stpSimd _ _ _ addr =>
      match addr with
      | .Offset .sp _ | .UnscaledOffset .sp _ =>
          if isDirectAllocaMemHead remOps then
            wrapCpsMemExt (checkArm64MemExtInsnFast cc localBaseOff? insn fst remOps)
          else wrapCpsStd (checkArm64MemOrSimdFast cc insn fst remOps)
      | _ => wrapCpsStd (checkArm64MemOrSimdFast cc insn fst remOps)
  | _ => .fallback

private theorem stdInsn_of_alu {cc : CallConv Arm64Loc} {insn : Instr}
    {fst fst' : FastStepState} {st : Arm64StepState} {remOps opsRest : List Op}
    (hIrrel : insnPcIrrel insn = true) (hBase : AtomSep.instrSupportedBy .baseline insn = true)
    (hRel : FastStepState.Rel fst st)
    (h : wrapCpsStd (checkArm64AluInsnFast .erased cc insn fst remOps) = .stdInsn fst' opsRest) :
    insnPcIrrel insn = true ∧ AtomSep.instrSupportedBy .baseline insn = true ∧
    ∃ ops1 st', remOps = ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
      findArm64InsnSplit .erased cc 0#64 insn st remOps = some (st', ops1, opsRest) := by
  rcases checkArm64AluInsnFast_findSplit .erased cc insn hRel (wrapCpsStd_eq_stdInsn h) with
    ⟨ops1, st', hApp, hRel', hF⟩
  rw [findArm64InsnSplitFast_eq] at hF
  exact ⟨hIrrel, hBase, ops1, st', hApp, hRel', hF⟩

private theorem stdInsn_of_flags {cc : CallConv Arm64Loc} {insn : Instr}
    {fst fst' : FastStepState} {st : Arm64StepState} {remOps opsRest : List Op}
    (hIrrel : insnPcIrrel insn = true) (hBase : AtomSep.instrSupportedBy .baseline insn = true)
    (hRel : FastStepState.Rel fst st)
    (h : wrapCpsStd (checkArm64FlagsInsnFast .erased cc insn fst remOps) = .stdInsn fst' opsRest) :
    insnPcIrrel insn = true ∧ AtomSep.instrSupportedBy .baseline insn = true ∧
    ∃ ops1 st', remOps = ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
      findArm64InsnSplit .erased cc 0#64 insn st remOps = some (st', ops1, opsRest) := by
  rcases checkArm64FlagsInsnFast_findSplit .erased cc insn hRel (wrapCpsStd_eq_stdInsn h) with
    ⟨ops1, st', hApp, hRel', hF⟩
  rw [findArm64InsnSplitFast_eq] at hF
  exact ⟨hIrrel, hBase, ops1, st', hApp, hRel', hF⟩

private theorem stdInsn_of_mem {cc : CallConv Arm64Loc} {insn : Instr}
    {fst fst' : FastStepState} {st : Arm64StepState} {remOps opsRest : List Op}
    (hIrrel : insnPcIrrel insn = true) (hBase : AtomSep.instrSupportedBy .baseline insn = true)
    (hRel : FastStepState.Rel fst st)
    (h : wrapCpsStd (checkArm64MemOrSimdFast cc insn fst remOps) = .stdInsn fst' opsRest) :
    insnPcIrrel insn = true ∧ AtomSep.instrSupportedBy .baseline insn = true ∧
    ∃ ops1 st', remOps = ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
      findArm64InsnSplit .erased cc 0#64 insn st remOps = some (st', ops1, opsRest) := by
  rcases checkArm64MemOrSimdFast_findSplit cc insn fst fst' st remOps opsRest hRel
    (wrapCpsStd_eq_stdInsn h) with ⟨ops1, st', hApp, hRel', hF⟩
  rw [findArm64InsnSplitFast_eq] at hF
  exact ⟨hIrrel, hBase, ops1, st', hApp, hRel', hF⟩

private theorem memExt_of_fast {cc : CallConv Arm64Loc} {localBaseOff? : Option Int} {insn : Instr}
    {fst fst' : FastStepState} {st : Arm64StepState} {remOps opsRest : List Op}
    (hIrrel : insnPcIrrel insn = true) (hRel : FastStepState.Rel fst st)
    (h : wrapCpsMemExt (checkArm64MemExtInsnFast cc localBaseOff? insn fst remOps) = .memExt fst' opsRest) :
    insnPcIrrel insn = true ∧
    ∃ ops1 st', remOps = ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
      checkArm64MemExtInsn cc localBaseOff? insn st ops1 = some st' := by
  rcases checkArm64MemExtInsnFast_sound cc localBaseOff? insn fst fst' st remOps opsRest hRel
    (wrapCpsMemExt_eq_memExt h) with ⟨ops1, st', hApp, hRel', hExt, _⟩
  exact ⟨hIrrel, ops1, st', hApp, hRel', hExt⟩

theorem checkCpsCoreNoRelocStepFast_stdInsn (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) {fst fst' : FastStepState} {st : Arm64StepState} {remOps opsRest : List Op}
    (hRel : FastStepState.Rel fst st)
    (h : checkCpsCoreNoRelocStepFast cc localBaseOff? insn fst remOps = .stdInsn fst' opsRest) :
    insnPcIrrel insn = true ∧ AtomSep.instrSupportedBy .baseline insn = true ∧
    ∃ ops1 st', remOps = ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
      findArm64InsnSplit .erased cc 0#64 insn st remOps = some (st', ops1, opsRest) := by
  unfold checkCpsCoreNoRelocStepFast at h
  repeat' first
    | exact stdInsn_of_alu rfl rfl hRel h
    | exact stdInsn_of_flags rfl rfl hRel h
    | exact stdInsn_of_mem rfl rfl hRel h
    | exact False.elim (wrapCpsMemExt_ne_stdInsn h)
    | cases h
    | split at h
    | dsimp +zetaHave only at h

theorem checkCpsCoreNoRelocStepFast_memExt (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) {fst fst' : FastStepState} {st : Arm64StepState} {remOps opsRest : List Op}
    (hRel : FastStepState.Rel fst st)
    (h : checkCpsCoreNoRelocStepFast cc localBaseOff? insn fst remOps = .memExt fst' opsRest) :
    insnPcIrrel insn = true ∧
    ∃ ops1 st', remOps = ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
      checkArm64MemExtInsn cc localBaseOff? insn st ops1 = some st' := by
  unfold checkCpsCoreNoRelocStepFast at h
  repeat' first
    | exact memExt_of_fast rfl hRel h
    | exact False.elim (wrapCpsStd_ne_memExt h)
    | cases h
    | split at h
    | dsimp +zetaHave only at h

/-! ## 5. `L1StepRel` Lookup-Equivalence Invariance -/

theorem l1StepRel_locMap_equiv (lm : LeakModel) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (fs : FrameState Arm64Loc) {lm1 lm2 : LocMap Arm64Loc}
    (hEq : ∀ l, @LocMap.lookup Arm64Loc arm64LocDecEq lm1 l =
      @LocMap.lookup Arm64Loc arm64LocDecEq lm2 l)
    (savedMap : PreservedMap Arm64Loc) (retState : SavedLocState)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State) :
    L1StepRel arm64L0Machine lm cfg cc fs lm1 savedMap retState env tr s =
      L1StepRel arm64L0Machine lm cfg cc fs lm2 savedMap retState env tr s := by
  have hEnv : @LocMap.EnvMatches _ arm64V4Arch.Loc arm64L0Machine.locDecEq arm64L0Machine.readLoc lm1 env s =
      @LocMap.EnvMatches _ arm64V4Arch.Loc arm64L0Machine.locDecEq arm64L0Machine.readLoc lm2 env s := by
    apply propext
    constructor
    · intro hM l v hLu
      have hLu' : @LocMap.lookup Arm64Loc arm64LocDecEq lm1 l = some v := by
        rw [hEq l]; exact hLu
      exact hM l v hLu'
    · intro hM l v hLu
      have hLu' : @LocMap.lookup Arm64Loc arm64LocDecEq lm2 l = some v := by
        rw [← hEq l]; exact hLu
      exact hM l v hLu'
  unfold L1StepRel
  dsimp +zetaHave only
  rw [hEnv]

end -- public section

end ProofLib.Arm64.V4
