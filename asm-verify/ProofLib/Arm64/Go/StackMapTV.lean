/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Go.StackMapCheck
public import ProofLib.Arm64.Object.Types

/-!
# Go Stack-Map & Async-Preemption Translation Validator (`ProofLib.Arm64.Go.StackMapTV`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib`, `Role::Proof`, `0` TCB).
- **Purpose & Key Exports**:
  - Top-level reflective validators: `checkGoFuncBinaryOnly`, `checkGoFuncStackMaps`,
    `checkGoFuncWords`, `checkGoFuncWordsBinaryOnly`, `checkGoFuncWordsWithRaw`,
    `bytesToWordsLE`, and `checkGoFuncCodeAtom`.
  - Semantic soundness predicates and theorems (zero `sorry`, standard axioms only):
    - `checkPcSp_sound` and multi-step `checkPcSp_intraFnReach` over `IntraFnReach` (backed by
      `spDelta_sound` and `succs_sound` against `Arm64.execInstPure`).
    - `checkUnsafePoints_sound` and `checkUnsafePoints_restartPrefix_exec` (backed by
      `isRestartPrefixSafe_sound`).
    - `checkMorestack_sound`.
    - `checkCallSiteBitmapBounds_sound`, `checkCallSiteBitmaps_sound`, `postGcCallState_slot_spec`,
      and `checkAsyncConservativeSafe_sound`.
    - `checkAbstractTyping_sound` and `checkAbstractTyping_reach` (with explicit
      `HeapLoadTyping` hypothesis for `hint.memLoads`).
    - `checkGoFuncBinaryOnly_sound`, `checkGoFuncStackMaps_sound`, `checkGoFuncWords_sound`,
      `checkGoFuncWordsBinaryOnly_sound`, `checkGoFuncWordsWithRaw_sound`, and
      `checkGoFuncCodeAtom_sound`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Go

open _root_.Arm64

public section

/-! ## Top-Level Reflective Validators -/

/-- Check `stkframe.getStackMap` bitmap bounds at every reachable call site (or `UnsafePointUnsafe`
    for call sites explicitly listed in `noGcCalls`). -/
@[expose] def checkAllCallSiteBitmapBounds (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (reachable : List Nat) (noGcCalls : List Nat := []) : Bool :=
  reachable.all (fun pc =>
    (lookupInstr instrs pc).elim false (fun inst =>
      if isCall inst then
        if memNat pc noGcCalls then isUnsafeAt m pc
        else (lookupPcVal m.pcsp pc).elim false (fun sp => checkCallSiteBitmapBounds m pc sp)
      else true))

/-- Binary-only validator checking `pcsp`, `PCDATA_UnsafePoint`, `morestack` prologues/slow paths,
    and call-site bitmap bounds without requiring pointer-typing hints. -/
@[expose] def checkGoFuncBinaryOnly (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (reachable : List Nat) (wbRegions : List WbRegion := [])
    (morestackStarts : List Nat := []) (noGcCalls : List Nat := []) : Bool :=
  checkPcSp m instrs reachable &&
  checkUnsafePoints m instrs reachable wbRegions &&
  checkMorestack m instrs reachable morestackStarts [] &&
  checkAllCallSiteBitmapBounds m instrs reachable noGcCalls

/-- Full per-function validator combining `pcsp`, `PCDATA_UnsafePoint`, `morestack`, and
    hint-checked abstract pointer typing / call-site stack-map exactness. -/
@[expose] def checkGoFuncStackMaps (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (hint : GoVerifyHint) : Bool :=
  checkPcSp m instrs hint.reachable &&
  checkUnsafePoints m instrs hint.reachable hint.wbRegions &&
  checkMorestack m instrs hint.reachable hint.morestackStarts hint.callees &&
  checkAbstractTyping m instrs hint

/-- Full validator over raw 32-bit AArch64 instruction words and decoded AST witnesses. -/
@[expose] def checkGoFuncWords (m : DecodedGoFuncMeta) (words : List (BitVec 32))
    (instrs : List (Nat × Instr)) (hint : GoVerifyHint) : Bool :=
  checkWordsDecode words instrs && checkGoFuncStackMaps m instrs hint

/-- Binary-only validator over raw 32-bit AArch64 instruction words and decoded AST witnesses. -/
@[expose] def checkGoFuncWordsBinaryOnly (m : DecodedGoFuncMeta) (words : List (BitVec 32))
    (instrs : List (Nat × Instr)) (reachable : List Nat) (wbRegions : List WbRegion := [])
    (morestackStarts : List Nat := []) (noGcCalls : List Nat := []) : Bool :=
  checkWordsDecode words instrs &&
  checkGoFuncBinaryOnly m instrs reachable wbRegions morestackStarts noGcCalls

/-- End-to-end validator checking raw `gopclntab` bytes, raw instruction words, and stack maps. -/
@[expose] def checkGoFuncWordsWithRaw (raw : RawGoFuncBytes) (m : DecodedGoFuncMeta)
    (words : List (BitVec 32)) (instrs : List (Nat × Instr)) (hint : GoVerifyHint) : Bool :=
  checkPclnBytes raw m && checkGoFuncWords m words instrs hint

/-- Pack a little-endian byte list into 32-bit instruction words (trailing `< 4` bytes dropped). -/
@[expose] def bytesToWordsLE : List (BitVec 8) → List (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    BitVec.ofNat 32
      (b0.toNat + (b1.toNat <<< 8) + (b2.toNat <<< 16) + (b3.toNat <<< 24)) ::
      bytesToWordsLE rest
  | _ => []

/-- Convenience wrapper validating a relocation-free `AtomSep.ObjLink.CodeAtom`. -/
@[expose] def checkGoFuncCodeAtom (m : DecodedGoFuncMeta) (atom : AtomSep.ObjLink.CodeAtom)
    (instrs : List (Nat × Instr)) (hint : GoVerifyHint) : Bool :=
  atom.relocs.isEmpty &&
  Nat.beq (atom.bytes.length % 4) 0 &&
  checkGoFuncWords m (bytesToWordsLE atom.bytes) instrs hint

/-! ## Soundness Predicates & Reachability Relations -/

/-- Local `pcsp` and CFG-closure soundness specification. -/
@[expose] def PcSpSound (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (reachable : List Nat) : Prop :=
  m.entryAddr ≤ m.endAddr ∧
  (m.flags &&& funcFlagSPWrite) = 0 ∧
  0 ∈ reachable ∧
  lookupPcVal m.pcsp 0 = some 0 ∧
  ∀ pc ∈ reachable,
    pc % 4 = 0 ∧
    pc < m.endAddr - m.entryAddr ∧
    ∃ inst spCur d ns,
      lookupInstr instrs pc = some inst ∧
      lookupPcVal m.pcsp pc = some spCur ∧
      0 ≤ spCur ∧
      spDelta inst = some d ∧
      cfgSuccs pc inst = some ns ∧
      (isRet inst = true → spCur = 0) ∧
      ∀ t ∈ ns, t ∈ reachable ∧ lookupPcVal m.pcsp t = some (spCur + d)

/-- Multi-step intraprocedural execution from `entry` starting at `(0, s0)`, stepping non-call,
    non-ret, non-trap instructions via `Arm64.execInstPure` and modeling returning calls as
    `SP`-preserving transitions to `pcOff + 4`. -/
inductive IntraFnReach {OsExt VmExt : Type} [VmMeta VmExt]
    (instrs : List (Nat × Instr)) (entry : BitVec 64) :
    CpuState OsExt VmExt → Nat → CpuState OsExt VmExt → Prop where
  | refl (s0 : CpuState OsExt VmExt) (hpc : s0.pc = entry + BitVec.ofNat 64 0) :
    IntraFnReach instrs entry s0 0 s0
  | step {s0 s : CpuState OsExt VmExt} {pcOff pcNext : Nat} {inst : Instr}
    (hreach : IntraFnReach instrs entry s0 pcOff s)
    (hinst : lookupInstr instrs pcOff = some inst)
    (hnc : isCall inst = false) (hnr : isRet inst = false) (hnt : isTrap inst = false)
    (hrun : (_root_.Arm64.execInstPure inst s).status = .Running)
    (hnext : (_root_.Arm64.execInstPure inst s).pc = entry + BitVec.ofNat 64 pcNext)
    (hfit : pcNext < 2 ^ 64) :
    IntraFnReach instrs entry s0 pcNext (_root_.Arm64.execInstPure inst s)
  | callRet {s0 s s' : CpuState OsExt VmExt} {pcOff : Nat} {inst : Instr}
    (hreach : IntraFnReach instrs entry s0 pcOff s)
    (hinst : lookupInstr instrs pcOff = some inst)
    (hc : isCall inst = true)
    (hsp : s'.sp = s.sp)
    (hpc : s'.pc = entry + BitVec.ofNat 64 (pcOff + 4)) :
    IntraFnReach instrs entry s0 (pcOff + 4) s'

/-- Async-preemption `PCDATA_UnsafePoint` soundness specification. -/
@[expose] def UnsafePointsSound (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (reachable : List Nat) (wbRegions : List WbRegion) : Prop :=
  (∀ pc ∈ reachable, ∃ inst up startOff ns,
    lookupInstr instrs pc = some inst ∧
    lookupPcDataWithStart m.unsafePoint pc = some (up, startOff) ∧
    cfgSuccs pc inst = some ns ∧
    (up = unsafePointSafe ∨ up = unsafePointUnsafe ∨
      up = unsafePointRestart1 ∨ up = unsafePointRestart2) ∧
    (up = unsafePointSafe →
      readsR27 inst = false ∧ writesR27 inst = false ∧ isLlSc inst = false) ∧
    (isLlSc inst = true → up = unsafePointUnsafe) ∧
    (isRestartVal up = true →
      0 < m.entryAddr ∧ startOff ≤ pc ∧ pc - startOff ≤ maxRestartDelta ∧
      startOff % 4 = 0 ∧ startOff ∈ reachable ∧
      (∃ i0, lookupInstr instrs startOff = some i0 ∧ readsR27 i0 = false) ∧
      (∀ i < (pc - startOff) / 4,
        ∃ pi, lookupInstr instrs (startOff + i * 4) = some pi ∧
          isRestartPrefixSafe pi = true)) ∧
    (∀ t ∈ ns, ∀ upT startT,
      lookupPcDataWithStart m.unsafePoint t = some (upT, startT) →
      isRestartVal upT = true → startT < t →
      isCall inst = false ∧ pc + 4 = t)) ∧
  (∀ wb ∈ wbRegions,
    wb.unsafeStart ≤ wb.unsafeEnd ∧
    wb.loadOff ∈ reachable ∧
    ∀ pc ∈ reachable, wb.unsafeStart ≤ pc → pc < wb.unsafeEnd →
      lookupPcData m.unsafePoint pc = some unsafePointUnsafe)

/-- Call-site invariant for a `morestack` invocation at `pc`. -/
@[expose] def MorestackCallOk (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (pc : Nat) : Prop :=
  lookupPcVal m.pcsp pc = some 0 ∧
  lookupPcData m.unsafePoint pc = some unsafePointUnsafe ∧
  (∃ smi, lookupPcData m.stackMapIdx (pc + 3) = some smi ∧ (smi = -1 ∨ smi = 0)) ∧
  4 ≤ pc ∧
  ∃ prev, lookupInstr instrs (pc - 4) = some prev ∧ isMovX3X30 prev = true

/-- Straight-line `morestack` slow-path invariant starting at `start`. -/
@[expose] def MorestackWalkOk (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (reachable : List Nat) (start : Nat) : Prop :=
  ∃ steps : Nat,
    (∀ i ≤ steps,
      start + i * 4 ∈ reachable ∧
      lookupPcVal m.pcsp (start + i * 4) = some 0 ∧
      lookupPcData m.unsafePoint (start + i * 4) = some unsafePointUnsafe) ∧
    (∃ cinst, lookupInstr instrs (start + steps * 4) = some cinst ∧ isCall cinst = true) ∧
    MorestackCallOk m instrs (start + steps * 4)

/-- `morestack` and prologue stack-guard soundness specification. -/
@[expose] def MorestackSound (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (reachable morestackStarts : List Nat) (callees : List CalleeAbi) : Prop :=
  (∀ s ∈ morestackStarts, MorestackWalkOk m instrs reachable s) ∧
  (∀ pc ∈ reachable, ∀ inst next target,
    lookupInstr instrs pc = some inst → isCmpSpX16 inst = true →
    lookupInstr instrs (pc + 4) = some next → isBlsTarget (pc + 4) next = some target →
    lookupPcData m.unsafePoint pc = some unsafePointUnsafe ∧
    lookupPcData m.unsafePoint (pc + 4) = some unsafePointUnsafe ∧
    (morestackStarts ≠ [] → target ∈ morestackStarts) ∧
    MorestackWalkOk m instrs reachable target) ∧
  (∀ c ∈ callees, c.kind = .morestack → MorestackCallOk m instrs c.pcOff)

/-- `stkframe.getStackMap` bounds specification at call site `pcOff` with frame depth `pcsp`. -/
@[expose] def CallSiteBitmapBoundsOk (m : DecodedGoFuncMeta) (pcOff : Nat) (pcsp : Int) : Prop :=
  0 ≤ m.argsSize ∧
  (∀ obj ∈ m.stackObjects, obj.wf = true) ∧
  ∃ k, stackMapIndexAt m pcOff = some k ∧
    (localsActive pcsp = true →
      ∃ lm, m.localsMap = some lm ∧ lm.wf = true ∧ 0 < lm.n ∧
        (0 < lm.nbit → k < lm.n ∧ -pcsp ≤ localsBitOff lm.nbit 0)) ∧
    (0 < m.argsSize →
      ∃ am, m.argsMap = some am ∧ am.wf = true ∧ 0 < am.n ∧ k < am.n)

/-- Exact no-spurious-`1`-bit specification at a GC safepoint call site. -/
@[expose] def CallSiteBitmapsOk (m : DecodedGoFuncMeta) (pcOff : Nat) (pcsp : Int)
    (st : AbsState) : Prop :=
  CallSiteBitmapBoundsOk m pcOff pcsp ∧
  ∃ k, stackMapIndexAt m pcOff = some k ∧
    (localsActive pcsp = true → ∀ lm, m.localsMap = some lm → ∀ i < lm.nbit,
      lm.getBit k i = true → (st.getSlot (localsBitOff lm.nbit i)).isValidPtr = true) ∧
    (0 < m.argsSize → ∀ am, m.argsMap = some am → ∀ i < am.nbit,
      am.getBit k i = true → (st.getSlot (argsBitOff i)).isValidPtr = true) ∧
    (∀ obj ∈ m.stackObjects, stkObjAllocated pcsp obj = true → ∀ i < obj.ptrWords,
      obj.getBit i = true → (st.getSlot (stkObjWordOff pcsp obj i)).isValidPtr = true)

/-- Conservative async-preemption derived-pointer base-visibility specification. -/
@[expose] def AsyncConservativeSafe (st : AbsState) : Prop :=
  (∀ r base, st.getReg r = .derivedPtr base → base ≤ 26 ∧ (st.getReg base).isBasePtr = true) ∧
  (∀ off base, st.getSlot off = .derivedPtr base → base ≤ 26 ∧ (st.getReg base).isBasePtr = true)

/-- Explicit external heap-typing assumption for non-stack 64-bit loads: every hint recorded in
    `memLoads` is sound with respect to an external heap-load typing oracle `heapTy`. -/
@[expose] def HeapLoadTyping (memLoads : List (Nat × GoWordTy)) (heapTy : Nat → GoWordTy) : Prop :=
  ∀ pc, GoWordTy.le (heapTy pc) (lookupMemLoad memLoads pc) = true

/-- Inductive abstract-typing soundness specification for `checkAbstractTyping`. -/
@[expose] def AbsTypingSound (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (hint : GoVerifyHint) : Prop :=
  (hint.stkObjs ≠ [] → matchStackObjHints hint.stkObjs m.stackObjects = true) ∧
  (∃ st0, lookupBlockInv hint.blockInvs 0 = some st0 ∧ AbsState.le hint.entryState st0 = true) ∧
  ∀ pc ∈ hint.reachable, ∃ inst pcsp st up,
    lookupInstr instrs pc = some inst ∧
    lookupPcVal m.pcsp pc = some pcsp ∧
    lookupBlockInv hint.blockInvs pc = some st ∧
    lookupPcData m.unsafePoint pc = some up ∧
    (up ≠ unsafePointUnsafe → AsyncConservativeSafe st) ∧
    (isCall inst = true →
      ∃ callee st' stNext,
        lookupCallee hint.callees pc = some callee ∧
        (∀ want, callee.target = some want → blTargetAddr m.entryAddr pc inst = some want) ∧
        (∀ r ty, (r, ty) ∈ callee.inRegs → GoWordTy.le (st.getReg r) ty = true) ∧
        stepAbsCall m instrs pc pcsp inst callee st = some st' ∧
        lookupBlockInv hint.blockInvs (pc + 4) = some stNext ∧
        AbsState.le st' stNext = true ∧
        (callee.kind = .noGc →
          lookupPcData m.unsafePoint pc = some unsafePointUnsafe ∧
          st' = postNoGcCallState callee st) ∧
        (callee.kind = .gcWriteBarrier →
          lookupPcData m.unsafePoint pc = some unsafePointUnsafe ∧
          st' = postGcWriteBarrierCallState callee st) ∧
        (callee.kind = .normal ∨ callee.kind = .morestack →
          CallSiteBitmapsOk m pc pcsp st ∧
          ∃ k, stackMapIndexAt m pc = some k ∧ st' = postGcCallState m pcsp k callee st) ∧
        (callee.kind = .morestack → MorestackCallOk m instrs pc)) ∧
    (isRet inst = true →
      ∀ r ty, (r, ty) ∈ hint.retRegs → GoWordTy.le (st.getReg r) ty = true) ∧
    (isCall inst = false → isRet inst = false → isTrap inst = false →
      ∃ st' ns,
        stepAbsInstr pc pcsp hint.memLoads st inst = some st' ∧
        succs pc inst = some ns ∧
        ∀ t ∈ ns, ∃ stT, lookupBlockInv hint.blockInvs t = some stT ∧
          AbsState.le st' stT = true)

/-- Abstract execution path along a function's CFG starting from `(0, hint.entryState)`. -/
inductive AbsReach (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (hint : GoVerifyHint) : Nat → AbsState → Prop where
  | entry : AbsReach m instrs hint 0 hint.entryState
  | step {pc pcNext : Nat} {st stInv st' : AbsState} {inst : Instr} {pcsp : Int} {ns : List Nat}
    (hreach : AbsReach m instrs hint pc st)
    (hinv : lookupBlockInv hint.blockInvs pc = some stInv)
    (hle : AbsState.le st stInv = true)
    (hinst : lookupInstr instrs pc = some inst)
    (hsp : lookupPcVal m.pcsp pc = some pcsp)
    (hnc : isCall inst = false) (hnr : isRet inst = false) (hnt : isTrap inst = false)
    (hstep : stepAbsInstr pc pcsp hint.memLoads stInv inst = some st')
    (hsucc : succs pc inst = some ns)
    (hmem : pcNext ∈ ns) :
    AbsReach m instrs hint pcNext st'
  | call {pc : Nat} {st stInv st' : AbsState} {inst : Instr} {pcsp : Int} {callee : CalleeAbi}
    (hreach : AbsReach m instrs hint pc st)
    (hinv : lookupBlockInv hint.blockInvs pc = some stInv)
    (hle : AbsState.le st stInv = true)
    (hinst : lookupInstr instrs pc = some inst)
    (hsp : lookupPcVal m.pcsp pc = some pcsp)
    (hc : isCall inst = true)
    (hcal : lookupCallee hint.callees pc = some callee)
    (hstep : stepAbsCall m instrs pc pcsp inst callee stInv = some st') :
    AbsReach m instrs hint (pc + 4) st'

/-- Combined soundness predicate for `checkGoFuncBinaryOnly`. -/
@[expose] def GoFuncBinaryOnlySound (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (reachable : List Nat) (wbRegions : List WbRegion) (morestackStarts noGcCalls : List Nat) :
    Prop :=
  PcSpSound m instrs reachable ∧
  UnsafePointsSound m instrs reachable wbRegions ∧
  MorestackSound m instrs reachable morestackStarts [] ∧
  ∀ pc ∈ reachable, ∀ inst, lookupInstr instrs pc = some inst → isCall inst = true →
    (pc ∈ noGcCalls ∧ lookupPcData m.unsafePoint pc = some unsafePointUnsafe) ∨
    (pc ∉ noGcCalls ∧ ∃ sp, lookupPcVal m.pcsp pc = some sp ∧ CallSiteBitmapBoundsOk m pc sp)

/-- Combined soundness predicate for `checkGoFuncStackMaps`. -/
@[expose] def GoFuncStackMapsSound (m : DecodedGoFuncMeta) (instrs : List (Nat × Instr))
    (hint : GoVerifyHint) : Prop :=
  PcSpSound m instrs hint.reachable ∧
  UnsafePointsSound m instrs hint.reachable hint.wbRegions ∧
  MorestackSound m instrs hint.reachable hint.morestackStarts hint.callees ∧
  AbsTypingSound m instrs hint

/-- Decode-witness soundness predicate for `checkWordsDecode`. -/
@[expose] def WordsDecodeSound (words : List (BitVec 32)) (instrs : List (Nat × Instr)) : Prop :=
  ∀ off inst, (off, inst) ∈ instrs →
    off % 4 = 0 ∧ ∃ w, words[off / 4]? = some w ∧ _root_.Arm64.decode w = some inst

end

/-! ## Helper & Lattice Lemmas -/

private theorem memNat_iff {x : Nat} {xs : List Nat} : memNat x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memNat]
  | cons y ys ih => simp [memNat, Nat.beq_eq, ih]

private theorem allBelow_iff {n : Nat} {f : Nat → Bool} :
    allBelow n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hn, hlt⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | rfl
      · exact hlt i h
      · exact hn
    · intro h; exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

private theorem lookupNat_mem {α : Type} {xs : List (Nat × α)} {k : Nat} {v : α}
    (h : lookupNat xs k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [lookupNat] at h
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [lookupNat] at h
    split at h
    · rename_i ha; rw [Nat.beq_eq.mp ha]; cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem lookupInt_mem {α : Type} {xs : List (Int × α)} {k : Int} {v : α}
    (h : lookupInt xs k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [lookupInt] at h
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [lookupInt] at h
    split at h
    · rename_i ha; rw [of_decide_eq_true ha]; cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem opt_elim_some {α : Type} {o : Option α} {p : α → Bool}
    (h : o.elim false p = true) : ∃ a, o = some a ∧ p a = true := by
  cases o with
  | none => simp [Option.elim] at h
  | some a => exact ⟨a, rfl, h⟩

private theorem isUnsafeAt_spec {m : DecodedGoFuncMeta} {pc : Nat}
    (h : isUnsafeAt m pc = true) : lookupPcData m.unsafePoint pc = some unsafePointUnsafe := by
  rcases opt_elim_some h with ⟨v, hv, heq⟩
  rw [of_decide_eq_true heq] at hv; exact hv

/-- `GoWordTy.uninit` is the top element of `GoWordTy.le`. -/
public theorem GoWordTy.le_uninit (a : GoWordTy) : GoWordTy.le a .uninit = true := by
  cases a <;> rfl

/-- Reflexivity of `GoWordTy.le`. -/
public theorem GoWordTy.le_refl (a : GoWordTy) : GoWordTy.le a a = true := by
  cases a <;> simp [GoWordTy.le]

/-- Transitivity of `GoWordTy.le`. -/
public theorem GoWordTy.le_trans {a b c : GoWordTy}
    (h1 : GoWordTy.le a b = true) (h2 : GoWordTy.le b c = true) :
    GoWordTy.le a c = true := by
  cases a <;> cases b <;> cases c <;>
    simp only [GoWordTy.le, Bool.false_eq_true, decide_eq_true_eq, Nat.beq_eq] at h1 h2 ⊢ <;>
    omega

/-- `isValidPtr` is downward-closed under `GoWordTy.le`. -/
public theorem GoWordTy.isValidPtr_of_le {a b : GoWordTy}
    (hle : GoWordTy.le a b = true) (hb : b.isValidPtr = true) : a.isValidPtr = true := by
  cases a <;> cases b <;> simp [GoWordTy.le, GoWordTy.isValidPtr] at hle hb ⊢

/-- Left upper-bound law for `GoWordTy.join`. -/
public theorem GoWordTy.le_join_left (a b : GoWordTy) :
    GoWordTy.le a (GoWordTy.join a b) = true := by
  unfold GoWordTy.join
  split; · assumption
  split; · exact GoWordTy.le_refl a
  split
  · rename_i h; simp only [Bool.and_eq_true] at h
    cases a <;> simp [GoWordTy.isValidPtr, GoWordTy.le] at h ⊢
  · exact GoWordTy.le_uninit a

/-- Right upper-bound law for `GoWordTy.join`. -/
public theorem GoWordTy.le_join_right (a b : GoWordTy) :
    GoWordTy.le b (GoWordTy.join a b) = true := by
  unfold GoWordTy.join
  split; · exact GoWordTy.le_refl b
  split; · assumption
  split
  · rename_i h; simp only [Bool.and_eq_true] at h
    cases b <;> simp [GoWordTy.isValidPtr, GoWordTy.le] at h ⊢
  · exact GoWordTy.le_uninit b

/-- Pointwise characterization of `AbsState.le`. -/
public theorem AbsState.le_spec {s1 s2 : AbsState} (h : AbsState.le s1 s2 = true) :
    (∀ r, GoWordTy.le (s1.getReg r) (s2.getReg r) = true) ∧
    (∀ o, GoWordTy.le (s1.getSlot o) (s2.getSlot o) = true) := by
  simp only [AbsState.le, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun r => ?_, fun o => ?_⟩
  · cases hr : lookupNat s2.regs r with
    | none => simp [AbsState.getReg, hr, GoWordTy.le_uninit]
    | some v => exact h.1.2 (r, v) (lookupNat_mem hr)
  · cases ho : lookupInt s2.slots o with
    | none => simp [AbsState.getSlot, ho, GoWordTy.le_uninit]
    | some v => exact h.2 (o, v) (lookupInt_mem ho)

private theorem cfgSuccs_eq_succs {pc : Nat} {inst : Instr}
    (hnc : isCall inst = false) (hnr : isRet inst = false) (hnt : isTrap inst = false) :
    cfgSuccs pc inst = succs pc inst := by
  cases inst with
  | bl _ | blr _ => exact Bool.noConfusion hnc
  | ret _ => exact Bool.noConfusion hnr
  | udf _ => exact Bool.noConfusion hnt
  | system isHalt _ =>
    cases isHalt with
    | true => exact Bool.noConfusion hnt
    | false => rfl
  | _ => rfl

private theorem cfgSuccs_of_call {pc : Nat} {inst : Instr} (hc : isCall inst = true) :
    cfgSuccs pc inst = some [pc + 4] ∧ spDelta inst = some 0 := by
  cases inst with
  | bl _ | blr _ => exact ⟨rfl, rfl⟩
  | _ => exact Bool.noConfusion hc

private theorem isCall_not_ret {inst : Instr} (hr : isRet inst = true) : isCall inst = false := by
  cases inst with
  | ret _ => rfl
  | _ => exact Bool.noConfusion hr

/-! ## `checkPcSp` Soundness & `IntraFnReach` -/

/-- Soundness of `checkPcSp`. -/
public theorem checkPcSp_sound {m : DecodedGoFuncMeta} {instrs : List (Nat × Instr)}
    {reachable : List Nat} (h : checkPcSp m instrs reachable = true) :
    PcSpSound m instrs reachable := by
  simp only [checkPcSp, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hle, hflag⟩, h0mem⟩, h0sp⟩, hall⟩
  rcases opt_elim_some h0sp with ⟨v0, hv0, hv0eq⟩
  rw [of_decide_eq_true hv0eq] at hv0
  refine ⟨hle, hflag, memNat_iff.mp h0mem, hv0, fun pc hpc => ?_⟩
  have ha := hall pc hpc
  simp only [checkPcSpAt, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at ha
  rcases ha with ⟨⟨halign, hlt⟩, hrest⟩
  rcases opt_elim_some hrest with ⟨inst, hinst, hrest⟩
  rcases opt_elim_some hrest with ⟨spCur, hsp, hrest⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
  rcases opt_elim_some hrest.2 with ⟨d, hd, hrest2⟩
  rcases opt_elim_some hrest2 with ⟨ns, hns, hrest3⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true] at hrest3
  refine ⟨halign, hlt, inst, spCur, d, ns, hinst, hsp, hrest.1, hd, hns, ?_, ?_⟩
  · intro hret
    rcases hrest3.1 with h | h
    · simp [hret] at h
    · exact h
  · intro t ht
    have ht' := hrest3.2 t ht
    rcases opt_elim_some ht'.2 with ⟨spN, hspN, hspNeq⟩
    rw [of_decide_eq_true hspNeq] at hspN
    exact ⟨memNat_iff.mp ht'.1, hspN⟩

private theorem bv64_sub_ofInt_step (sp0 : BitVec 64) (a d : Int) :
    sp0 - BitVec.ofInt 64 a + BitVec.ofInt 64 (-d) = sp0 - BitVec.ofInt 64 (a + d) := by
  bv_omega

private theorem bv64_entry_add_inj {entry : BitVec 64} {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : entry + BitVec.ofNat 64 a = entry + BitVec.ofNat 64 b) : a = b := by
  have h1 : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by bv_omega
  have h2 := congrArg BitVec.toNat h1
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h2

/-- Multi-step `pcsp` invariant: every state reachable via `IntraFnReach` sits at a `reachable` PC
    with `s.sp = s0.sp - BitVec.ofInt 64 spVal` for `lookupPcVal m.pcsp pcOff = some spVal`. -/
public theorem checkPcSp_intraFnReach {OsExt VmExt : Type} [VmMeta VmExt]
    {m : DecodedGoFuncMeta} {instrs : List (Nat × Instr)} {reachable : List Nat}
    {entry : BitVec 64} {s0 s : CpuState OsExt VmExt} {pcOff : Nat}
    (hchk : checkPcSp m instrs reachable = true)
    (hsize : m.endAddr - m.entryAddr ≤ 2 ^ 64)
    (hreach : IntraFnReach instrs entry s0 pcOff s) :
    pcOff ∈ reachable ∧ s.pc = entry + BitVec.ofNat 64 pcOff ∧
    ∃ spVal, lookupPcVal m.pcsp pcOff = some spVal ∧ 0 ≤ spVal ∧
      s.sp = s0.sp - BitVec.ofInt 64 spVal := by
  have hsound := checkPcSp_sound hchk
  induction hreach with
  | refl hpc =>
    exact ⟨hsound.2.2.1, hpc, 0, hsound.2.2.2.1, by omega, by simp⟩
  | step _ hinst hnc hnr hnt hrun hnext hfit ih =>
    rcases ih with ⟨hpcMem, hpcEq, spVal, hspVal, _, hspEq⟩
    rcases hsound.2.2.2.2 _ hpcMem with ⟨_, _, inst', spCur, d, ns, hi', hsp', _, hd, hcfg, _, hsuccs⟩
    rw [hinst] at hi'; cases hi'
    rw [hspVal] at hsp'; cases hsp'
    rw [cfgSuccs_eq_succs hnc hnr hnt] at hcfg
    rcases succs_sound hcfg hpcEq hrun with ⟨t, htMem, htPc⟩
    rcases hsuccs t htMem with ⟨htReach, htSp⟩
    have htLt : t < 2 ^ 64 := Nat.lt_of_lt_of_le (hsound.2.2.2.2 t htReach).2.1 hsize
    have hteq : _ = t := bv64_entry_add_inj hfit htLt (hnext.symm.trans htPc)
    subst hteq
    rcases hsound.2.2.2.2 _ htReach with ⟨_, _, _, spT, _, _, _, hspT, hspTge, _⟩
    rw [htSp] at hspT; cases hspT
    refine ⟨htReach, hnext, spVal + d, htSp, hspTge, ?_⟩
    rw [spDelta_sound hd hrun, hspEq, bv64_sub_ofInt_step]
  | callRet _ hinst hc hspRet hpcRet ih =>
    rcases ih with ⟨hpcMem, _, spVal, hspVal, hspGe, hspEq⟩
    rcases hsound.2.2.2.2 _ hpcMem with ⟨_, _, inst', spCur, d, ns, hi', hsp', _, hd, hcfg, _, hsuccs⟩
    rw [hinst] at hi'; cases hi'
    rw [hspVal] at hsp'; cases hsp'
    rcases cfgSuccs_of_call (pc := _) hc with ⟨hcfg', hd'⟩
    rw [hcfg'] at hcfg; cases hcfg
    rw [hd'] at hd; cases hd
    rcases hsuccs _ List.mem_cons_self with ⟨htReach, htSp⟩
    simp only [Int.add_zero] at htSp
    exact ⟨htReach, hpcRet, spVal, htSp, hspGe, hspRet.trans hspEq⟩

/-! ## `checkUnsafePoints` Soundness -/

/-- Soundness of `checkUnsafePoints`. -/
public theorem checkUnsafePoints_sound {m : DecodedGoFuncMeta} {instrs : List (Nat × Instr)}
    {reachable : List Nat} {wbRegions : List WbRegion}
    (h : checkUnsafePoints m instrs reachable wbRegions = true) :
    UnsafePointsSound m instrs reachable wbRegions := by
  simp only [checkUnsafePoints, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun pc hpc => ?_, fun wb hwb => ?_⟩
  · have ha := h.1 pc hpc
    rcases opt_elim_some ha with ⟨inst, hinst, ha⟩
    rcases opt_elim_some ha with ⟨⟨up, startOff⟩, hup, ha⟩
    simp only [Bool.and_eq_true] at ha
    rcases ha with ⟨hself, hedges⟩
    rcases opt_elim_some hedges with ⟨ns, hns, hedges⟩
    simp only [List.all_eq_true] at hedges
    have hcases :
        (up = unsafePointSafe ∨ up = unsafePointUnsafe ∨
          up = unsafePointRestart1 ∨ up = unsafePointRestart2) ∧
        (up = unsafePointSafe →
          readsR27 inst = false ∧ writesR27 inst = false ∧ isLlSc inst = false) ∧
        (isLlSc inst = true → up = unsafePointUnsafe) ∧
        (isRestartVal up = true →
          0 < m.entryAddr ∧ startOff ≤ pc ∧ pc - startOff ≤ maxRestartDelta ∧
          startOff % 4 = 0 ∧ startOff ∈ reachable ∧
          (∃ i0, lookupInstr instrs startOff = some i0 ∧ readsR27 i0 = false) ∧
          (∀ i < (pc - startOff) / 4,
            ∃ pi, lookupInstr instrs (startOff + i * 4) = some pi ∧
              isRestartPrefixSafe pi = true)) := by
      split at hself
      · rename_i hs; have hs' := of_decide_eq_true hs
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hself
        refine ⟨Or.inl hs', fun _ => ⟨hself.1.1, hself.1.2, hself.2⟩,
          fun hl => by simp [hself.2] at hl,
          fun hr => by simp [isRestartVal, hs', unsafePointSafe, unsafePointRestart1,
            unsafePointRestart2] at hr⟩
      · split at hself
        · rename_i hu; have hu' := of_decide_eq_true hu
          refine ⟨Or.inr (Or.inl hu'),
            fun hs => by simp [hu', unsafePointSafe, unsafePointUnsafe] at hs,
            fun _ => hu',
            fun hr => by simp [isRestartVal, hu', unsafePointUnsafe, unsafePointRestart1,
              unsafePointRestart2] at hr⟩
        · split at hself
          · rename_i hr
            have hr' := hr
            simp only [isRestartVal, Bool.or_eq_true, decide_eq_true_eq] at hr'
            simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.ble_eq,
              Nat.beq_eq] at hself
            rcases hself with ⟨⟨⟨⟨⟨⟨⟨hll, hentry⟩, hle⟩, hdelta⟩, halign⟩, hsmem⟩, hi0⟩, hpref⟩
            rcases opt_elim_some hi0 with ⟨i0, hi0eq, hi0nr⟩
            simp only [Bool.not_eq_true'] at hi0nr
            have hpref' := allBelow_iff.mp hpref
            refine ⟨Or.inr (Or.inr hr'),
              fun hs => by simp [hs, unsafePointSafe] at *,
              fun hl => by simp [hll] at hl,
              fun _ => ⟨hentry, hle, hdelta, halign, memNat_iff.mp hsmem, ⟨i0, hi0eq, hi0nr⟩,
                fun i hi => opt_elim_some (hpref' i hi)⟩⟩
          · cases hself
    refine ⟨inst, up, startOff, ns, hinst, hup, hns, hcases.1, hcases.2.1, hcases.2.2.1,
      hcases.2.2.2, fun t ht upT startT hupT hrT hltT => ?_⟩
    have he := hedges t ht
    rw [hupT] at he
    simp only [Option.elim, hrT, Nat.blt_eq.mpr hltT, and_self, ↓reduceIte,
      Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at he
    exact he
  · have hw := h.2 wb hwb
    simp only [checkWbRegion, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hw
    refine ⟨hw.1.1, memNat_iff.mp hw.1.2, fun pc hpc hlo hhi => ?_⟩
    have hp := hw.2 pc hpc
    simp only [hlo, Nat.blt_eq.mpr hhi, and_self, ↓reduceIte] at hp
    exact isUnsafeAt_spec hp

/-- Side-effect-freedom corollary for every prefix instruction of a validated `Restart1`/`Restart2`
    sequence, proved directly against `Arm64.execInstPure`. -/
public theorem checkUnsafePoints_restartPrefix_exec {OsExt VmExt : Type} [VmMeta VmExt]
    {m : DecodedGoFuncMeta} {instrs : List (Nat × Instr)} {reachable : List Nat}
    {wbRegions : List WbRegion} {pc startOff i : Nat} {up : Int} {pi : Instr}
    {s : CpuState OsExt VmExt}
    (hchk : checkUnsafePoints m instrs reachable wbRegions = true)
    (hpc : pc ∈ reachable)
    (hup : lookupPcDataWithStart m.unsafePoint pc = some (up, startOff))
    (hr : isRestartVal up = true)
    (hi : i < (pc - startOff) / 4)
    (hpi : lookupInstr instrs (startOff + i * 4) = some pi)
    (hrun : (_root_.Arm64.execInstPure pi s).status = .Running) :
    let s' := _root_.Arm64.execInstPure pi s
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧ s'.vregs = s.vregs ∧
    s'.pc = s.pc + 4#64 ∧ (∀ r : Reg, r ≠ Reg.x27 → s'.readReg64 r = s.readReg64 r) := by
  rcases (checkUnsafePoints_sound hchk).1 pc hpc with ⟨_, up', st', _, _, hup', _, _, _, _, hres, _⟩
  rw [hup] at hup'; cases hup'
  rcases (hres hr).2.2.2.2.2.2 i hi with ⟨pi', hpi', hsafe⟩
  rw [hpi] at hpi'; cases hpi'
  exact isRestartPrefixSafe_sound hsafe hrun

/-! ## `checkMorestack` Soundness -/

private theorem checkMorestackCallAt_sound {m : DecodedGoFuncMeta} {instrs : List (Nat × Instr)}
    {pc : Nat} (h : checkMorestackCallAt m instrs pc = true) :
    MorestackCallOk m instrs pc := by
  simp only [checkMorestackCallAt, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨⟨hsp, hu⟩, hsmi⟩, hge⟩, hprev⟩
  rcases opt_elim_some hsp with ⟨sp, hsp, hspeq⟩
  rw [of_decide_eq_true hspeq] at hsp
  rcases opt_elim_some hsmi with ⟨smi, hsmi, hsmieq⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hsmieq
  rcases opt_elim_some hprev with ⟨prev, hprev, hmov⟩
  exact ⟨hsp, isUnsafeAt_spec hu, ⟨smi, hsmi, hsmieq⟩, hge, ⟨prev, hprev, hmov⟩⟩

private theorem checkMorestackWalk_sound {m : DecodedGoFuncMeta} {instrs : List (Nat × Instr)}
    {reachable : List Nat} {fuel start : Nat}
    (h : checkMorestackWalk m instrs reachable fuel start = true) :
    MorestackWalkOk m instrs reachable start := by
  induction fuel generalizing start with
  | zero => simp [checkMorestackWalk] at h
  | succ fuel ih =>
    simp only [checkMorestackWalk, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hmem, hsp⟩, hu⟩, hrest⟩
    rcases opt_elim_some hsp with ⟨sp, hsp, hspeq⟩
    rw [of_decide_eq_true hspeq] at hsp
    rcases opt_elim_some hrest with ⟨inst, hinst, hrest⟩
    split at hrest
    · rename_i hc
      refine ⟨0, ?_, ⟨inst, by simpa using hinst, hc⟩,
        by simpa using checkMorestackCallAt_sound hrest⟩
      intro i hi
      have : i = 0 := by omega
      subst this
      exact ⟨by simpa using memNat_iff.mp hmem, by simpa using hsp,
        by simpa using isUnsafeAt_spec hu⟩
    · rcases opt_elim_some hrest with ⟨ns, _, hns⟩
      cases ns with
      | nil => simp at hns
      | cons t tl =>
        cases tl with
        | cons _ _ => simp at hns
        | nil =>
          simp only [Bool.and_eq_true] at hns
          rcases ih hns.2 with ⟨steps, hall, hcall, hok⟩
          refine ⟨steps + 1, ?_, ?_, ?_⟩
          · intro i hi
            cases i with
            | zero =>
              exact ⟨by simpa using memNat_iff.mp hmem, by simpa using hsp,
                by simpa using isUnsafeAt_spec hu⟩
            | succ j =>
              have heq : start + (j + 1) * 4 = start + 4 + j * 4 := by omega
              rw [heq]; exact hall j (by omega)
          · have heq : start + (steps + 1) * 4 = start + 4 + steps * 4 := by omega
            rw [heq]; exact hcall
          · have heq : start + (steps + 1) * 4 = start + 4 + steps * 4 := by omega
            rw [heq]; exact hok

/-- Soundness of `checkMorestack`. -/
public theorem checkMorestack_sound {m : DecodedGoFuncMeta} {instrs : List (Nat × Instr)}
    {reachable morestackStarts : List Nat} {callees : List CalleeAbi}
    (h : checkMorestack m instrs reachable morestackStarts callees = true) :
    MorestackSound m instrs reachable morestackStarts callees := by
  simp only [checkMorestack, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun s hs => checkMorestackWalk_sound (h.1.1 s hs), ?_, ?_⟩
  · intro pc hpc inst next target hinst hcmp hnext hbls
    have hg := h.1.2 pc hpc
    simp only [checkStackGuardAt, hinst, Option.elim, hcmp, ↓reduceIte, hnext, hbls,
      Bool.and_eq_true, Bool.or_eq_true] at hg
    refine ⟨isUnsafeAt_spec hg.1.1.1, isUnsafeAt_spec hg.1.1.2, ?_,
      checkMorestackWalk_sound hg.2⟩
    intro hne
    rcases hg.1.2 with hemp | hmem
    · exact absurd (List.isEmpty_iff.mp hemp) hne
    · exact memNat_iff.mp hmem
  · intro c hc hkind
    have hcc := h.2 c hc
    simp only [hkind] at hcc
    exact checkMorestackCallAt_sound hcc

/-! ## Call-Site Bitmap, Post-Call Kill, & Async-Safety Soundness -/

/-- Soundness of `checkCallSiteBitmapBounds`. -/
public theorem checkCallSiteBitmapBounds_sound {m : DecodedGoFuncMeta} {pcOff : Nat} {pcsp : Int}
    (h : checkCallSiteBitmapBounds m pcOff pcsp = true) :
    CallSiteBitmapBoundsOk m pcOff pcsp := by
  simp only [checkCallSiteBitmapBounds, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  rcases opt_elim_some h.2 with ⟨k, hk, hkb⟩
  simp only [Bool.and_eq_true] at hkb
  refine ⟨h.1.1, h.1.2, k, hk, ?_, ?_⟩
  · intro hact
    have hl := hkb.1
    simp only [checkLocalsBounds, hact, ↓reduceIte] at hl
    rcases opt_elim_some hl with ⟨lm, hlm, hl⟩
    simp only [Bool.and_eq_true, Nat.blt_eq] at hl
    refine ⟨lm, hlm, hl.1.1, hl.1.2, fun hnb => ?_⟩
    have hnb' := hl.2
    simp only [hnb, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at hnb'
    exact hnb'
  · intro hpos
    have ha := hkb.2
    simp only [checkArgsBounds, decide_eq_true hpos, ↓reduceIte] at ha
    rcases opt_elim_some ha with ⟨am, ham, ha⟩
    simp only [Bool.and_eq_true, Nat.blt_eq] at ha
    exact ⟨am, ham, ha.1.1, ha.1.2, ha.2⟩

/-- Soundness of `checkCallSiteBitmaps`. -/
public theorem checkCallSiteBitmaps_sound {m : DecodedGoFuncMeta} {pcOff : Nat} {pcsp : Int}
    {st : AbsState} (h : checkCallSiteBitmaps m pcOff pcsp st = true) :
    CallSiteBitmapsOk m pcOff pcsp st := by
  simp only [checkCallSiteBitmaps, Bool.and_eq_true] at h
  rcases opt_elim_some h.2 with ⟨k, hk, hrest⟩
  simp only [Bool.and_eq_true] at hrest
  refine ⟨checkCallSiteBitmapBounds_sound h.1, k, hk, ?_, ?_, ?_⟩
  · intro hact lm hlm i hi hbit
    have hl := hrest.1.1
    simp only [hact, ↓reduceIte, hlm, Option.elim] at hl
    have hi' := (allBelow_iff.mp hl) i hi
    simp only [hbit, Bool.not_true, Bool.false_or] at hi'
    exact hi'
  · intro hpos am ham i hi hbit
    have ha := hrest.1.2
    simp only [decide_eq_true hpos, ↓reduceIte, ham, Option.elim] at ha
    have hi' := (allBelow_iff.mp ha) i hi
    simp only [hbit, Bool.not_true, Bool.false_or] at hi'
    exact hi'
  · intro obj hobj halloc i hi hbit
    have ho := (List.all_eq_true.mp hrest.2) obj hobj
    simp only [halloc, ↓reduceIte] at ho
    have hi' := (allBelow_iff.mp ho) i hi
    simp only [hbit, Bool.not_true, Bool.false_or] at hi'
    exact hi'

private theorem applyOutRegs_slots (st : AbsState) (outs : List (Nat × GoWordTy)) :
    (applyOutRegs st outs).slots = st.slots := by
  induction outs generalizing st with
  | nil => rfl
  | cons p rest ih => exact ih _

private theorem lookupInt_killUncovered (m : DecodedGoFuncMeta) (pcsp : Int) (k : Nat)
    (xs : List (Int × GoWordTy)) (off : Int) :
    lookupInt (killUncoveredSlots m pcsp k xs) off =
      (lookupInt xs off).map (fun ty =>
        if ty.isGcTrackedPtr && !slotCoveredByBitmaps m pcsp k off then .dead else ty) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, ty⟩
    simp only [killUncoveredSlots, lookupInt]
    split
    · rename_i ha; rw [of_decide_eq_true ha]; rfl
    · exact ih

/-- Exact post-call stack-slot kill specification for `postGcCallState`: every GC-tracked pointer
    slot not covered by a `1`-bit in `locals[k]`, `args[k]`, or an allocated `StackObjectRecord`
    becomes `dead`; all other slots keep their pre-call abstract type. -/
public theorem postGcCallState_slot_spec (m : DecodedGoFuncMeta) (pcsp : Int) (k : Nat)
    (callee : CalleeAbi) (st : AbsState) (off : Int) :
    (postGcCallState m pcsp k callee st).getSlot off =
      if (st.getSlot off).isGcTrackedPtr && !slotCoveredByBitmaps m pcsp k off
      then .dead else st.getSlot off := by
  simp only [AbsState.getSlot, postGcCallState, applyOutRegs_slots, AbsState.setReg,
    lookupInt_killUncovered]
  have hgen : ∀ (o : Option GoWordTy),
      (o.map (fun ty =>
        if ty.isGcTrackedPtr && !slotCoveredByBitmaps m pcsp k off then .dead else ty)).getD .uninit =
      if (o.getD .uninit).isGcTrackedPtr && !slotCoveredByBitmaps m pcsp k off
      then .dead else o.getD .uninit := by
    intro o; cases o <;> simp [GoWordTy.isGcTrackedPtr]
  exact hgen (lookupInt st.slots off)

/-- Soundness of `checkAsyncConservativeSafe`. -/
public theorem checkAsyncConservativeSafe_sound {st : AbsState}
    (h : checkAsyncConservativeSafe st = true) : AsyncConservativeSafe st := by
  simp only [checkAsyncConservativeSafe, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun r base hr => ?_, fun off base ho => ?_⟩
  · cases hl : lookupNat st.regs r with
    | none => simp [AbsState.getReg, hl] at hr
    | some v =>
      have hc := h.1 (r, v) (lookupNat_mem hl)
      simpa [hr, checkDerivedBase, Nat.ble_eq] using hc
  · cases hl : lookupInt st.slots off with
    | none => simp [AbsState.getSlot, hl] at ho
    | some v =>
      have hc := h.2 (off, v) (lookupInt_mem hl)
      simpa [ho, checkDerivedBase, Nat.ble_eq] using hc

/-! ## `checkAbstractTyping` Soundness -/

/-- Soundness of `checkAbstractTyping`. -/
public theorem checkAbstractTyping_sound {m : DecodedGoFuncMeta} {instrs : List (Nat × Instr)}
    {hint : GoVerifyHint} (h : checkAbstractTyping m instrs hint = true) :
    AbsTypingSound m instrs hint := by
  simp only [checkAbstractTyping, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨hstk, h0⟩, hall⟩
  rcases opt_elim_some h0 with ⟨st0, hst0, hle0⟩
  refine ⟨?_, ⟨st0, hst0, hle0⟩, fun pc hpc => ?_⟩
  · intro hne
    rcases hstk with hemp | hbeq
    · exact absurd (List.isEmpty_iff.mp hemp) hne
    · exact hbeq
  · have ha := hall pc hpc
    rcases opt_elim_some ha with ⟨inst, hinst, ha⟩
    rcases opt_elim_some ha with ⟨pcsp, hpcsp, ha⟩
    rcases opt_elim_some ha with ⟨st, hst, ha⟩
    simp only [Bool.and_eq_true] at ha
    rcases opt_elim_some ha.1 with ⟨up, hup, hasync⟩
    have hstep := ha.2
    refine ⟨inst, pcsp, st, up, hinst, hpcsp, hst, hup, ?_, ?_, ?_, ?_⟩
    · intro hne
      simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte] at hasync
      exact checkAsyncConservativeSafe_sound hasync
    · intro hc
      simp only [hc, ↓reduceIte] at hstep
      rcases opt_elim_some hstep with ⟨callee, hcal, hstep⟩
      rcases opt_elim_some hstep with ⟨st', hcall, hstep⟩
      rcases opt_elim_some hstep with ⟨stNext, hstNext, hle⟩
      have hcall' := hcall
      unfold stepAbsCall at hcall'
      split at hcall'; · cases hcall'
      rename_i hpre
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hpre
      refine ⟨callee, st', stNext, hcal, ?_, ?_, hcall, hstNext, hle, ?_, ?_, ?_, ?_⟩
      · intro want hw
        have ht := hpre.1
        simp only [checkCalleeTarget, hw, Option.elim] at ht
        rcases opt_elim_some ht with ⟨got, hgot, hgeq⟩
        rw [Nat.beq_eq.mp hgeq] at hgot; exact hgot
      · intro r ty hmem
        exact (List.all_eq_true.mp hpre.2) (r, ty) hmem
      · intro hk
        simp only [hk] at hcall'
        split at hcall'
        · rename_i hu; cases hcall'; exact ⟨isUnsafeAt_spec hu, rfl⟩
        · cases hcall'
      · intro hk
        simp only [hk] at hcall'
        split at hcall'
        · rename_i hu; cases hcall'; exact ⟨isUnsafeAt_spec hu, rfl⟩
        · cases hcall'
      · intro hk
        rcases hk with hk | hk <;> simp only [hk] at hcall' <;> split at hcall'
        · rename_i hbm
          cases hki : stackMapIndexAt m pc <;> simp [hki] at hcall'
          exact ⟨checkCallSiteBitmaps_sound hbm, _, rfl, hcall'.symm⟩
        · cases hcall'
        · rename_i hbm
          simp only [Bool.and_eq_true] at hbm
          cases hki : stackMapIndexAt m pc <;> simp [hki] at hcall'
          exact ⟨checkCallSiteBitmaps_sound hbm.2, _, rfl, hcall'.symm⟩
        · cases hcall'
      · intro hk
        simp only [hk] at hcall'
        split at hcall'
        · rename_i hbm; simp only [Bool.and_eq_true] at hbm
          exact checkMorestackCallAt_sound hbm.1
        · cases hcall'
    · intro hr
      simp only [isCall_not_ret hr, Bool.false_eq_true, ↓reduceIte, hr] at hstep
      intro r ty hmem
      exact (List.all_eq_true.mp hstep) (r, ty) hmem
    · intro hnc hnr hnt
      simp only [hnc, hnr, hnt, Bool.false_eq_true, ↓reduceIte] at hstep
      rcases opt_elim_some hstep with ⟨st', hsi, hstep⟩
      rcases opt_elim_some hstep with ⟨ns, hns, hstep⟩
      exact ⟨st', ns, hsi, hns, fun t ht => opt_elim_some ((List.all_eq_true.mp hstep) t ht)⟩

/-- Inductive invariant preservation along every `AbsReach` path, explicitly parameterized by the
    external `HeapLoadTyping` assumption for `hint.memLoads`. -/
public theorem checkAbstractTyping_reach {m : DecodedGoFuncMeta} {instrs : List (Nat × Instr)}
    {hint : GoVerifyHint} {heapTy : Nat → GoWordTy} {pc : Nat} {st : AbsState}
    (hpcsp : checkPcSp m instrs hint.reachable = true)
    (htyp : checkAbstractTyping m instrs hint = true)
    (_hheap : HeapLoadTyping hint.memLoads heapTy)
    (hreach : AbsReach m instrs hint pc st) :
    pc ∈ hint.reachable ∧
    ∃ stInv, lookupBlockInv hint.blockInvs pc = some stInv ∧ AbsState.le st stInv = true := by
  have hps := checkPcSp_sound hpcsp
  have hts := checkAbstractTyping_sound htyp
  induction hreach with
  | entry => exact ⟨hps.2.2.1, hts.2.1⟩
  | step _ hinv _ hinst hsp hnc hnr hnt hstep hsucc hmem ih =>
    rcases hps.2.2.2.2 _ ih.1 with ⟨_, _, inst', _, _, ns', hi', _, _, _, hcfg, _, hsuccs⟩
    rw [hinst] at hi'; cases hi'
    rw [cfgSuccs_eq_succs hnc hnr hnt, hsucc] at hcfg; cases hcfg
    rcases hts.2.2 _ ih.1 with ⟨inst2, sp2, st2, _, hi2, hsp2, hst2, _, _, _, _, hnon⟩
    rw [hinst] at hi2; cases hi2
    rw [hsp] at hsp2; cases hsp2
    rw [hinv] at hst2; cases hst2
    rcases hnon hnc hnr hnt with ⟨st'2, ns2, hsi2, hns2, hall⟩
    rw [hstep] at hsi2; cases hsi2
    rw [hsucc] at hns2; cases hns2
    exact ⟨(hsuccs _ hmem).1, hall _ hmem⟩
  | call _ hinv _ hinst hsp hc hcal hstep ih =>
    rcases hps.2.2.2.2 _ ih.1 with ⟨_, _, inst', _, _, ns', hi', _, _, _, hcfg, _, hsuccs⟩
    rw [hinst] at hi'; cases hi'
    rw [(cfgSuccs_of_call hc).1] at hcfg; cases hcfg
    rcases hts.2.2 _ ih.1 with ⟨inst2, sp2, st2, _, hi2, hsp2, hst2, _, _, hcall, _, _⟩
    rw [hinst] at hi2; cases hi2
    rw [hsp] at hsp2; cases hsp2
    rw [hinv] at hst2; cases hst2
    rcases hcall hc with ⟨cal2, st'2, stNext, hcal2, _, _, hsc2, hstNext, hle, _⟩
    rw [hcal] at hcal2; cases hcal2
    rw [hstep] at hsc2; cases hsc2
    exact ⟨(hsuccs _ List.mem_cons_self).1, stNext, hstNext, hle⟩

/-! ## Top-Level Soundness Theorems -/

/-- Soundness of `checkGoFuncBinaryOnly`. -/
public theorem checkGoFuncBinaryOnly_sound {m : DecodedGoFuncMeta} {instrs : List (Nat × Instr)}
    {reachable : List Nat} {wbRegions : List WbRegion} {morestackStarts noGcCalls : List Nat}
    (h : checkGoFuncBinaryOnly m instrs reachable wbRegions morestackStarts noGcCalls = true) :
    GoFuncBinaryOnlySound m instrs reachable wbRegions morestackStarts noGcCalls := by
  simp only [checkGoFuncBinaryOnly, Bool.and_eq_true] at h
  refine ⟨checkPcSp_sound h.1.1.1, checkUnsafePoints_sound h.1.1.2,
    checkMorestack_sound h.1.2, ?_⟩
  intro pc hpc inst hinst hc
  have hb := (List.all_eq_true.mp h.2) pc hpc
  simp only [hinst, Option.elim, hc, ↓reduceIte] at hb
  split at hb
  · rename_i hng; exact Or.inl ⟨memNat_iff.mp hng, isUnsafeAt_spec hb⟩
  · rename_i hng
    rcases opt_elim_some hb with ⟨sp, hsp, hbm⟩
    exact Or.inr ⟨fun hm => hng (memNat_iff.mpr hm), sp, hsp, checkCallSiteBitmapBounds_sound hbm⟩

/-- Soundness of `checkGoFuncStackMaps`. -/
public theorem checkGoFuncStackMaps_sound {m : DecodedGoFuncMeta} {instrs : List (Nat × Instr)}
    {hint : GoVerifyHint} (h : checkGoFuncStackMaps m instrs hint = true) :
    GoFuncStackMapsSound m instrs hint := by
  simp only [checkGoFuncStackMaps, Bool.and_eq_true] at h
  exact ⟨checkPcSp_sound h.1.1.1, checkUnsafePoints_sound h.1.1.2,
    checkMorestack_sound h.1.2, checkAbstractTyping_sound h.2⟩

/-- Soundness of `checkGoFuncWords`. -/
public theorem checkGoFuncWords_sound {m : DecodedGoFuncMeta} {words : List (BitVec 32)}
    {instrs : List (Nat × Instr)} {hint : GoVerifyHint}
    (h : checkGoFuncWords m words instrs hint = true) :
    WordsDecodeSound words instrs ∧ GoFuncStackMapsSound m instrs hint := by
  simp only [checkGoFuncWords, Bool.and_eq_true] at h
  exact ⟨checkWordsDecode_sound h.1, checkGoFuncStackMaps_sound h.2⟩

/-- Soundness of `checkGoFuncWordsBinaryOnly`. -/
public theorem checkGoFuncWordsBinaryOnly_sound {m : DecodedGoFuncMeta} {words : List (BitVec 32)}
    {instrs : List (Nat × Instr)} {reachable : List Nat} {wbRegions : List WbRegion}
    {morestackStarts noGcCalls : List Nat}
    (h : checkGoFuncWordsBinaryOnly m words instrs reachable wbRegions morestackStarts
      noGcCalls = true) :
    WordsDecodeSound words instrs ∧
    GoFuncBinaryOnlySound m instrs reachable wbRegions morestackStarts noGcCalls := by
  simp only [checkGoFuncWordsBinaryOnly, Bool.and_eq_true] at h
  exact ⟨checkWordsDecode_sound h.1, checkGoFuncBinaryOnly_sound h.2⟩

/-- Soundness of `checkGoFuncWordsWithRaw`. -/
public theorem checkGoFuncWordsWithRaw_sound {raw : RawGoFuncBytes} {m : DecodedGoFuncMeta}
    {words : List (BitVec 32)} {instrs : List (Nat × Instr)} {hint : GoVerifyHint}
    (h : checkGoFuncWordsWithRaw raw m words instrs hint = true) :
    (decodePctab raw.pcspBytes = some m.pcsp ∧
     decodePctab raw.unsafePointBytes = some m.unsafePoint ∧
     decodePctab raw.stackMapIdxBytes = some m.stackMapIdx ∧
     decodeOptStackMap raw.argsMapBytes = some m.argsMap ∧
     decodeOptStackMap raw.localsMapBytes = some m.localsMap ∧
     decodeOptStackObjects raw.stackObjectsBytes raw.stkObjGcbits = some m.stackObjects) ∧
    WordsDecodeSound words instrs ∧
    GoFuncStackMapsSound m instrs hint := by
  simp only [checkGoFuncWordsWithRaw, Bool.and_eq_true] at h
  rcases checkGoFuncWords_sound h.2 with ⟨hw, hs⟩
  exact ⟨checkPclnBytes_sound h.1, hw, hs⟩

/-- Soundness of `checkGoFuncCodeAtom`. -/
public theorem checkGoFuncCodeAtom_sound {m : DecodedGoFuncMeta}
    {atom : AtomSep.ObjLink.CodeAtom} {instrs : List (Nat × Instr)} {hint : GoVerifyHint}
    (h : checkGoFuncCodeAtom m atom instrs hint = true) :
    atom.relocs = [] ∧ atom.bytes.length % 4 = 0 ∧
    WordsDecodeSound (bytesToWordsLE atom.bytes) instrs ∧
    GoFuncStackMapsSound m instrs hint := by
  simp only [checkGoFuncCodeAtom, Bool.and_eq_true, Nat.beq_eq] at h
  rcases checkGoFuncWords_sound h.2 with ⟨hw, hs⟩
  exact ⟨List.isEmpty_iff.mp h.1.1, h.1.2, hw, hs⟩

end ProofLib.Arm64.Go
