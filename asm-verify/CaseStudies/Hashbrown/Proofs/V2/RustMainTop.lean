/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.V2.RustMain
import ProofLib.Arm64.V5
import CaseStudies.Hashbrown.Generated.RustMainDecomp

/-!
# ProofLib V5 Machine-Code Proof of `hashbrown_cli::main` (`CaseStudies.Hashbrown.Proofs.V2.RustMainTop`)

Layout-generic (`D16.A` — zero `*Placement.lean` imports) verification of `rustMainAtom` (`896` B,
`224` insns, `57` blocks) over `RustMainDecomp.cliRustMain_l2` via ProofLib V5 (`MidProg` +
`MidBlockCtx` + `Arm64ExtSound` + `AtomLiveVeneersLoaded`), proving `rust_main_atom_ok` and
`@[fn_spec] rust_main_sym_ok`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Generated.RustMainDecomp
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5

/-! ## 1. Dead-Block Live-Veneer Bridge & Alloca Geometry -/

private abbrev cliRustMainDeadBlocks : List BlockId := [3, 38, 55]

private def markDeadBlockHint (dead : List BlockId) (i : Nat) (h : Arm64AtomBlockHint) :
    Arm64AtomBlockHint :=
  if i ∈ dead then { h with dead := true } else h

private def markDeadHints (dead : List BlockId) (hints : Arm64AtomHints) : Arm64AtomHints :=
  { hints with blocks := hints.blocks.mapIdx (markDeadBlockHint dead) }

private def markDeadV4Block (dead : List BlockId) (i : Nat) (b : V4Block) : V4Block :=
  if i ∈ dead then { b with ops := [], term := .unreachable } else b

private def markDeadFn (dead : List BlockId) (fn : V4Fn) : V4Fn :=
  { fn with blocks := fn.blocks.mapIdx (markDeadV4Block dead) }

private theorem markDeadBlockHint_off (d : List BlockId) (i : Nat) (h : Arm64AtomBlockHint) :
    (markDeadBlockHint d i h).off = h.off := by unfold markDeadBlockHint; split <;> rfl
private theorem markDeadBlockHint_entryLocs (d : List BlockId) (i : Nat) (h : Arm64AtomBlockHint) :
    (markDeadBlockHint d i h).entryLocs = h.entryLocs := by unfold markDeadBlockHint; split <;> rfl
private theorem markDeadBlockHint_spOff (d : List BlockId) (i : Nat) (h : Arm64AtomBlockHint) :
    (markDeadBlockHint d i h).spOff = h.spOff := by unfold markDeadBlockHint; split <;> rfl
private theorem markDeadBlockHint_saved (d : List BlockId) (i : Nat) (h : Arm64AtomBlockHint) :
    (markDeadBlockHint d i h).saved = h.saved := by unfold markDeadBlockHint; split <;> rfl
private theorem markDeadBlockHint_retState (d : List BlockId) (i : Nat) (h : Arm64AtomBlockHint) :
    (markDeadBlockHint d i h).retState = h.retState := by unfold markDeadBlockHint; split <;> rfl
private theorem markDeadBlockHint_freeSlots (d : List BlockId) (i : Nat) (h : Arm64AtomBlockHint) :
    (markDeadBlockHint d i h).freeSlots = h.freeSlots := by unfold markDeadBlockHint; split <;> rfl
private theorem markDeadBlockHint_d64Spills (d : List BlockId) (i : Nat) (h : Arm64AtomBlockHint) :
    (markDeadBlockHint d i h).d64Spills = h.d64Spills := by unfold markDeadBlockHint; split <;> rfl

private theorem checkTermFreeSlots_markDead (dead : List BlockId) (bs : List Arm64AtomBlockHint)
    (initFreeSlots freeSlots : List Int) (term : Term) :
    checkTermFreeSlots (bs.mapIdx (markDeadBlockHint dead)) initFreeSlots freeSlots term =
      checkTermFreeSlots bs initFreeSlots freeSlots term := by
  cases term with
  | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable => rfl
  | br tgt _ =>
      simp only [checkTermFreeSlots, List.getElem?_mapIdx]
      cases bs[tgt]? with
      | none => rfl
      | some h => simp only [Option.map_some, markDeadBlockHint_freeSlots]
  | condBr _ t _ e _ =>
      simp only [checkTermFreeSlots, List.getElem?_mapIdx]
      cases bs[t]? <;> cases bs[e]? <;> simp only [Option.map_none, Option.map_some, markDeadBlockHint_freeSlots]
  | switch _ arms defTgt =>
      simp only [checkTermFreeSlots]
      congr 1
      · induction arms with
        | nil => rfl
        | cons a rest ih =>
            rcases a with ⟨tgt, _⟩
            simp only [List.all_cons, ih]
            rw [List.getElem?_mapIdx]
            cases bs[tgt]? with
            | none => rfl
            | some h => simp only [Option.map_some, markDeadBlockHint_freeSlots]
      · cases defTgt with
        | none => rfl
        | some d =>
            rcases d with ⟨tgt, _⟩
            simp only [List.getElem?_mapIdx]
            cases bs[tgt]? with
            | none => rfl
            | some h => simp only [Option.map_some, markDeadBlockHint_freeSlots]

private theorem checkTermD64Spills_markDead (dead : List BlockId) (bs : List Arm64AtomBlockHint)
    (d64Spills : List (Arm64Loc × Int)) (term : Term) :
    checkTermD64Spills (bs.mapIdx (markDeadBlockHint dead)) d64Spills term =
      checkTermD64Spills bs d64Spills term := by
  cases term with
  | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable => rfl
  | br tgt _ =>
      simp only [checkTermD64Spills, List.getElem?_mapIdx]
      cases bs[tgt]? with
      | none => rfl
      | some h => simp only [Option.map_some, markDeadBlockHint_d64Spills]
  | condBr _ t _ e _ =>
      simp only [checkTermD64Spills, List.getElem?_mapIdx]
      cases bs[t]? <;> cases bs[e]? <;> simp only [Option.map_none, Option.map_some, markDeadBlockHint_d64Spills]
  | switch _ arms defTgt =>
      simp only [checkTermD64Spills]
      congr 1
      · induction arms with
        | nil => rfl
        | cons a rest ih =>
            rcases a with ⟨tgt, _⟩
            simp only [List.all_cons, ih]
            rw [List.getElem?_mapIdx]
            cases bs[tgt]? with
            | none => rfl
            | some h => simp only [Option.map_some, markDeadBlockHint_d64Spills]
      · cases defTgt with
        | none => rfl
        | some d =>
            rcases d with ⟨tgt, _⟩
            simp only [List.getElem?_mapIdx]
            cases bs[tgt]? with
            | none => rfl
            | some h => simp only [Option.map_some, markDeadBlockHint_d64Spills]

private theorem mcfgOfBase_markDead (base : BitVec 64) (entry : BlockId) (dead : List BlockId)
    (bs : List Arm64AtomBlockHint) :
    mcfgOfBase base entry (bs.mapIdx (markDeadBlockHint dead)) = mcfgOfBase base entry bs := by
  simp only [mcfgOfBase]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_mapIdx]
    have hi : i < bs.length := by simpa using h2
    rw [markDeadBlockHint_off dead i (bs[i]'hi)]

private theorem hints_any_d64_markDead (dead : List BlockId) (bs : List Arm64AtomBlockHint) :
    ((bs.mapIdx (markDeadBlockHint dead)).any fun b => !b.d64Spills.isEmpty) =
      (bs.any fun b => !b.d64Spills.isEmpty) := by
  have hmap : ∀ (k : Nat) (l : List Arm64AtomBlockHint),
      ((l.mapIdx fun i b => markDeadBlockHint dead (k + i) b).any fun b => !b.d64Spills.isEmpty) =
        (l.any fun b => !b.d64Spills.isEmpty) := by
    intro k l
    induction l generalizing k with
    | nil => rfl
    | cons a rest ih =>
        simp only [List.mapIdx_cons, List.any_cons, markDeadBlockHint_d64Spills]
        congr 1
        have hstep : (fun i b => markDeadBlockHint dead (k + (i + 1)) b) =
            (fun i b => markDeadBlockHint dead (k + 1 + i) b) := by
          funext i b; congr 1; omega
        rw [hstep]; exact ih (k + 1)
  have h0 := hmap 0 bs
  have hzero : (fun i b => markDeadBlockHint dead (0 + i) b) = markDeadBlockHint dead := by
    funext i b; simp
  rw [hzero] at h0
  exact h0

private theorem checkArm64AtomTailJump26Rem_markDead (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (dead : List BlockId) (hints : Arm64AtomHints)
    (initFreeSlots : List Int) (curOff : Nat) (r : RelocSite) (w0 : BitVec 32)
    (st : Arm64StepState) (freeSlots : List Int) (remOps : List Op) (term : Term) :
    checkArm64AtomTailJump26Rem ccTable cc (markDeadHints dead hints) initFreeSlots
      curOff r w0 st freeSlots remOps term =
    checkArm64AtomTailJump26Rem ccTable cc hints initFreeSlots
      curOff r w0 st freeSlots remOps term := by
  cases hints
  unfold checkArm64AtomTailJump26Rem markDeadHints
  dsimp only
  cases remOps <;> cases term <;> try rfl

private theorem checkArm64AtomBlockInsnsFastLoop_markDead (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (dead : List BlockId)
    (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr) (initFreeSlots : List Int)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (localBaseOff : Option Int) (anyBlkD64 forbidTpidr : Bool) (term : Term) :
    ∀ (n curOff : Nat) (prevW? : Option (BitVec 32)) (remBytes : List (BitVec 8))
      (st : Arm64StepState) (freeSlots : List Int) (d64Spills : List (Arm64Loc × Int))
      (remOps : List Op),
      checkArm64AtomBlockInsnsFastLoop atom ccTable cc (markDeadHints dead hints) mcfg0 initFreeSlots
        entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
        n curOff prevW? remBytes st freeSlots d64Spills remOps =
      checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
        entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
        n curOff prevW? remBytes st freeSlots d64Spills remOps := by
  intro n
  refine Nat.strongRecOn (motive := fun n =>
      ∀ (curOff : Nat) (prevW? : Option (BitVec 32)) (remBytes : List (BitVec 8))
        (st : Arm64StepState) (freeSlots : List Int) (d64Spills : List (Arm64Loc × Int))
        (remOps : List Op),
        checkArm64AtomBlockInsnsFastLoop atom ccTable cc (markDeadHints dead hints) mcfg0 initFreeSlots
          entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
          n curOff prevW? remBytes st freeSlots d64Spills remOps =
        checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
          entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
          n curOff prevW? remBytes st freeSlots d64Spills remOps) n fun n ih => ?_
  intro curOff prevW? remBytes st freeSlots d64Spills remOps
  cases n with
  | zero =>
      unfold checkArm64AtomBlockInsnsFastLoop
      simp only [markDeadHints, checkTermFreeSlots_markDead, checkTermD64Spills_markDead]
  | succ n =>
      have hsub1 : ∀ {m : Nat}, m ≤ n →
          ∀ curOff' prevW?' remBytes' st' fs' d64' ops',
            checkArm64AtomBlockInsnsFastLoop atom ccTable cc (markDeadHints dead hints) mcfg0 initFreeSlots
              entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
              m curOff' prevW?' remBytes' st' fs' d64' ops' =
            checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
              entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
              m curOff' prevW?' remBytes' st' fs' d64' ops' :=
        fun hm => ih _ (Nat.lt_succ_of_le hm)
      have hTailJ := checkArm64AtomTailJump26Rem_markDead ccTable cc dead hints
      have hNoBlk1 : ∀ curOff remBytes w0 w1 st term,
          checkArm64AtomJumpTableRem atom cc (markDeadHints dead hints) mcfg0
            entryLocs blkSpOff blkSaved blkRetState curOff remBytes w0 w1 st term =
          checkArm64AtomJumpTableRem atom cc hints mcfg0
            entryLocs blkSpOff blkSaved blkRetState curOff remBytes w0 w1 st term := by
        cases hints; intros; rfl
      have hNoBlk2 : ∀ curOff r prevW? w0 w1 st remOps,
          checkArm64AtomSingleAdrpRem atom cc (markDeadHints dead hints) curOff r prevW? w0 w1 st remOps =
          checkArm64AtomSingleAdrpRem atom cc hints curOff r prevW? w0 w1 st remOps := by
        cases hints; intros; rfl
      have hNoBlk3 : ∀ curOff r remBytes w0 w1 st op,
          checkArm64AtomAdrpAddRem atom cc (markDeadHints dead hints) curOff r remBytes w0 w1 st op =
          checkArm64AtomAdrpAddRem atom cc hints curOff r remBytes w0 w1 st op := by
        cases hints; intros; rfl
      have hNoBlk4 : ∀ curOff r prevW? w0 w1 st remOps,
          checkArm64AtomSingleAddLo12Rem atom cc (markDeadHints dead hints) curOff r prevW? w0 w1 st remOps =
          checkArm64AtomSingleAddLo12Rem atom cc hints curOff r prevW? w0 w1 st remOps := by
        cases hints; intros; rfl
      have hNoBlk5 : ∀ curOff r prevW? w0 w1 st remOps,
          checkArm64AtomStandaloneRelocRem atom cc (markDeadHints dead hints) curOff r prevW? w0 w1 st remOps =
          checkArm64AtomStandaloneRelocRem atom cc hints curOff r prevW? w0 w1 st remOps := by
        cases hints; intros; rfl
      have hNoBlk6 : ∀ curOff r prevW? w0 w1 st remOps,
          checkArm64AtomLdstLo12Rem atom cc (markDeadHints dead hints) curOff r prevW? w0 w1 st remOps =
          checkArm64AtomLdstLo12Rem atom cc hints curOff r prevW? w0 w1 st remOps := by
        cases hints; intros; rfl
      have hNoBlk7 : ∀ curOff r prevW? w0 w1 st remOps,
          checkArm64AtomLdstLo12ExtRem atom cc (markDeadHints dead hints) curOff r prevW? w0 w1 st remOps =
          checkArm64AtomLdstLo12ExtRem atom cc hints curOff r prevW? w0 w1 st remOps := by
        cases hints; intros; rfl
      have hNoBlk8 : ∀ curOff r prevW? w0 w1 st remOps,
          checkArm64AtomAdrpGotRem atom cc (markDeadHints dead hints) curOff r prevW? w0 w1 st remOps =
          checkArm64AtomAdrpGotRem atom cc hints curOff r prevW? w0 w1 st remOps := by
        cases hints; intros; rfl
      have hNoBlk9 : ∀ curOff w0 w1 st remOps,
          checkArm64AtomGotPairRem atom cc (markDeadHints dead hints) curOff w0 w1 st remOps =
          checkArm64AtomGotPairRem atom cc hints curOff w0 w1 st remOps := by
        cases hints; intros; rfl
      have hNoBlk10 : ∀ curOff r prevW? w0 w1 st remOps,
          checkArm64AtomGotLdrRem atom cc (markDeadHints dead hints) curOff r prevW? w0 w1 st remOps =
          checkArm64AtomGotLdrRem atom cc hints curOff r prevW? w0 w1 st remOps := by
        cases hints; intros; rfl
      have hNoBlk11 : ∀ curOff st op,
          checkArm64AtomTlsDesc atom cc (markDeadHints dead hints) curOff st op =
          checkArm64AtomTlsDesc atom cc hints curOff st op := by
        cases hints; intros; rfl
      have hNoBlk12 : ∀ curOff r w0 st remOps,
          checkArm64AtomCall26OpsRem ccTable cc (markDeadHints dead hints) curOff r w0 st remOps =
          checkArm64AtomCall26OpsRem ccTable cc hints curOff r w0 st remOps := by
        cases hints; intros; rfl
      have hNoBlk13 : ∀ curOff insn st remOps term,
          checkArm64AtomTailBrFast ccTable cc (markDeadHints dead hints) curOff insn st remOps term =
          checkArm64AtomTailBrFast ccTable cc hints curOff insn st remOps term := by
        cases hints; intros; rfl
      have hNoBlk14 : ∀ curOff insn st remOps term,
          checkArm64AtomSwitchFast atom (markDeadHints dead hints) mcfg0
            entryLocs blkSpOff blkSaved blkRetState curOff insn st remOps term =
          checkArm64AtomSwitchFast atom hints mcfg0
            entryLocs blkSpOff blkSaved blkRetState curOff insn st remOps term := by
        cases hints; intros; rfl
      have hNoBlk15 : ∀ m curOff w remRest insn st freeSlots d64Spills remOps,
          checkArm64AtomNonRelocStepFast atom ccTable cc (markDeadHints dead hints) localBaseOff anyBlkD64
            forbidTpidr m curOff w remRest insn st freeSlots d64Spills remOps =
          checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64
            forbidTpidr m curOff w remRest insn st freeSlots d64Spills remOps := by
        cases hints; intros; rfl
      have hFree : checkTermFreeSlots (markDeadHints dead hints).blocks initFreeSlots freeSlots term =
          checkTermFreeSlots hints.blocks initFreeSlots freeSlots term :=
        checkTermFreeSlots_markDead dead hints.blocks initFreeSlots freeSlots term
      have hD64 : checkTermD64Spills (markDeadHints dead hints).blocks d64Spills term =
          checkTermD64Spills hints.blocks d64Spills term :=
        checkTermD64Spills_markDead dead hints.blocks d64Spills term
      unfold checkArm64AtomBlockInsnsFastLoop
      cases relocSiteAt atom.relocs curOff with
      | some r =>
          dsimp only
          cases (r.kind == .jump26)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases (r.kind == .adrpHi21)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases (r.kind == .addLo12)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases (lo12RelocScale? r.kind).isSome
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  cases (r.kind == .adrGotPage)
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    cases (r.kind == .ld64GotLo12Nc)
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      cases (r.kind == .tlsdescAdrPage21)
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        rw [hNoBlk12]
                        cases checkArm64AtomCall26OpsRem ccTable cc hints curOff r
                            (word32OfRem remBytes) st remOps with
                        | none => rfl
                        | some p => exact hsub1 (Nat.le_refl _) ..
                      · simp only [↓reduceIte]
                        cases n with
                        | zero => rfl
                        | succ n1 =>
                          cases n1 with
                          | zero => rfl
                          | succ n2 =>
                            cases n2 with
                            | zero => rfl
                            | succ n' =>
                              cases remOps with
                              | nil => rfl
                              | cons op opsRest =>
                                dsimp only
                                rw [hNoBlk11]
                                cases checkArm64AtomTlsDesc atom cc hints curOff st op with
                                | none => rfl
                                | some st' => exact hsub1 (by omega) ..
                    · simp only [↓reduceIte]
                      rw [hNoBlk10]
                      cases checkArm64AtomGotLdrRem atom cc hints curOff r prevW?
                          (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                      | some p => exact hsub1 (Nat.le_refl _) ..
                      | none =>
                        dsimp only
                        rw [hNoBlk7]
                        cases checkArm64AtomLdstLo12ExtRem atom cc hints curOff r prevW?
                            (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                        | some p => exact hsub1 (Nat.le_refl _) ..
                        | none => rfl
                  · simp only [↓reduceIte]
                    rw [hNoBlk8]
                    cases checkArm64AtomAdrpGotRem atom cc hints curOff r prevW?
                        (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                    | some p => exact hsub1 (Nat.le_refl _) ..
                    | none =>
                      dsimp only
                      rw [hNoBlk2]
                      cases checkArm64AtomSingleAdrpRem atom cc hints curOff r prevW?
                          (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                      | some p => exact hsub1 (Nat.le_refl _) ..
                      | none =>
                        dsimp only
                        cases n with
                        | zero => rfl
                        | succ n' =>
                          dsimp only
                          rw [hNoBlk9]
                          cases checkArm64AtomGotPairRem atom cc hints curOff
                              (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                          | some p => exact hsub1 (Nat.le_succ _) ..
                          | none => rfl
                · simp only [↓reduceIte]
                  rw [hNoBlk6]
                  cases checkArm64AtomLdstLo12Rem atom cc hints curOff r prevW?
                      (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                  | some p => exact hsub1 (Nat.le_refl _) ..
                  | none =>
                    dsimp only
                    rw [hNoBlk7]
                    cases checkArm64AtomLdstLo12ExtRem atom cc hints curOff r prevW?
                        (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                    | some p => exact hsub1 (Nat.le_refl _) ..
                    | none =>
                      dsimp only
                      rw [hNoBlk5]
                      cases checkArm64AtomStandaloneRelocRem atom cc hints curOff r prevW?
                          (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                      | some p => exact hsub1 (Nat.le_refl _) ..
                      | none => rfl
              · simp only [↓reduceIte]
                rw [hNoBlk4]
                cases checkArm64AtomSingleAddLo12Rem atom cc hints curOff r prevW?
                    (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                | some p => exact hsub1 (Nat.le_refl _) ..
                | none =>
                  dsimp only
                  rw [hNoBlk5]
                  cases checkArm64AtomStandaloneRelocRem atom cc hints curOff r prevW?
                      (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                  | some p => exact hsub1 (Nat.le_refl _) ..
                  | none => rfl
            · simp only [↓reduceIte]
              rw [hNoBlk1]
              cases ((n == 5) && remOps.isEmpty &&
                checkArm64AtomJumpTableRem atom cc hints mcfg0
                  entryLocs blkSpOff blkSaved blkRetState curOff remBytes
                  (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st term)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hNoBlk2]
                cases checkArm64AtomSingleAdrpRem atom cc hints curOff r prevW?
                    (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st remOps with
                | some p => exact hsub1 (Nat.le_refl _) ..
                | none =>
                  dsimp only
                  cases n with
                  | zero => rfl
                  | succ n' =>
                    cases remOps with
                    | nil => rfl
                    | cons op opsRest =>
                      dsimp only
                      rw [hNoBlk3]
                      cases checkArm64AtomAdrpAddRem atom cc hints curOff r remBytes
                          (word32OfRem remBytes) (word32OfRem (remBytes.drop 4)) st op with
                      | some st' => exact hsub1 (Nat.le_succ _) ..
                      | none => rfl
              · simp only [↓reduceIte]
                rw [hFree, hD64]
          · simp only [↓reduceIte]
            rw [hTailJ]
      | none =>
          dsimp only
          cases remBytes with
          | nil => rfl
          | cons b0 r1 =>
            cases r1 with
            | nil => rfl
            | cons b1 r2 =>
              cases r2 with
              | nil => rfl
              | cons b2 r3 =>
                cases r3 with
                | nil => rfl
                | cons b3 remRest =>
                  dsimp only
                  cases _root_.Arm64.decode (b3 ++ b2 ++ b1 ++ b0) with
                  | none => rfl
                  | some insn =>
                    dsimp only
                    cases n with
                    | zero =>
                      dsimp only
                      cases checkArm64AtomBadInsn forbidTpidr (b3 ++ b2 ++ b1 ++ b0) insn
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        rw [hNoBlk13]
                        cases checkArm64AtomTailBrFast ccTable cc hints curOff insn st remOps term
                        · simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [hNoBlk14]
                          cases checkArm64AtomSwitchFast atom hints mcfg0 entryLocs blkSpOff blkSaved
                              blkRetState curOff insn st remOps term
                          · simp only [Bool.false_eq_true, ↓reduceIte]
                            cases checkArm64Term cc mcfg0 entryLocs blkSpOff blkSaved blkRetState
                                (BitVec.ofNat 64 curOff) insn st remOps term
                            · simp only [Bool.false_eq_true, ↓reduceIte]
                              rw [hNoBlk15]
                              cases checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff
                                  anyBlkD64 forbidTpidr 0 curOff (b3 ++ b2 ++ b1 ++ b0) remRest insn
                                  st freeSlots d64Spills remOps with
                              | step1 st' fs' d64' opsRest => exact hsub1 (Nat.le_refl _) ..
                              | probe5 _ _ _ => rfl
                              | goMulti _ _ _ _ => rfl
                              | fail => rfl
                            · simp only [↓reduceIte]; rw [hFree, hD64]
                          · simp only [↓reduceIte]; rw [hFree, hD64]
                        · simp only [↓reduceIte]
                      · simp only [↓reduceIte]
                    | succ m =>
                      dsimp only
                      rw [hNoBlk15]
                      cases checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff
                          anyBlkD64 forbidTpidr (m + 1) curOff (b3 ++ b2 ++ b1 ++ b0) remRest insn
                          st freeSlots d64Spills remOps with
                      | step1 st' fs' d64' opsRest => exact hsub1 (Nat.le_refl _) ..
                      | probe5 remRest20 st' opsRest =>
                        dsimp only
                        cases m with
                        | zero => rfl
                        | succ m1 =>
                          cases m1 with
                          | zero => rfl
                          | succ m2 =>
                            cases m2 with
                            | zero => rfl
                            | succ n' => exact hsub1 (by omega) ..
                      | goMulti extra remAfter st' fs' =>
                        dsimp only
                        cases extra with
                        | zero => rfl
                        | succ e1 =>
                          cases e1 with
                          | zero => exact hsub1 (by omega) ..
                          | succ e2 =>
                            cases e2 with
                            | zero =>
                              cases m with
                              | zero => rfl
                              | succ n' => exact hsub1 (by omega) ..
                            | succ e3 =>
                              cases e3 with
                              | zero =>
                                cases m with
                                | zero => rfl
                                | succ m1 =>
                                  cases m1 with
                                  | zero => rfl
                                  | succ n' => exact hsub1 (by omega) ..
                              | succ e4 =>
                                cases e4 with
                                | zero =>
                                  cases m with
                                  | zero => rfl
                                  | succ m1 =>
                                    cases m1 with
                                    | zero => rfl
                                    | succ m2 =>
                                      cases m2 with
                                      | zero => rfl
                                      | succ n' => exact hsub1 (by omega) ..
                                | succ _ => rfl
                      | fail => rfl

private theorem checkArm64AtomBlockInsns_markDead (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (dead : List BlockId)
    (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr) (initFreeSlots : List Int)
    (term : Term) (count curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op) :
    checkArm64AtomBlockInsns atom ccTable cc (markDeadHints dead hints) mcfg0 initFreeSlots term
      count curOff st freeSlots d64Spills remOps =
    checkArm64AtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
      count curOff st freeSlots d64Spills remOps := by
  have he1 : (fun b : BlockId => ((markDeadHints dead hints).blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []) =
      (fun b : BlockId => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []) := by
    funext b; simp only [markDeadHints, List.getElem?_mapIdx]
    cases hints.blocks[b]? with
    | none => rfl
    | some h => simp only [Option.map_some, markDeadBlockHint_entryLocs]
  have he2 : (fun b : BlockId => ((markDeadHints dead hints).blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0) =
      (fun b : BlockId => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0) := by
    funext b; simp only [markDeadHints, List.getElem?_mapIdx]
    cases hints.blocks[b]? with
    | none => rfl
    | some h => simp only [Option.map_some, markDeadBlockHint_spOff]
  have he3 : (fun b : BlockId => ((markDeadHints dead hints).blocks[b]?.map Arm64AtomBlockHint.saved).getD []) =
      (fun b : BlockId => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []) := by
    funext b; simp only [markDeadHints, List.getElem?_mapIdx]
    cases hints.blocks[b]? with
    | none => rfl
    | some h => simp only [Option.map_some, markDeadBlockHint_saved]
  have he4 : (fun b : BlockId => ((markDeadHints dead hints).blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg) =
      (fun b : BlockId => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg) := by
    funext b; simp only [markDeadHints, List.getElem?_mapIdx]
    cases hints.blocks[b]? with
    | none => rfl
    | some h => simp only [Option.map_some, markDeadBlockHint_retState]
  have he5 : ((markDeadHints dead hints).blocks.any fun b => !b.d64Spills.isEmpty) =
      (hints.blocks.any fun b => !b.d64Spills.isEmpty) :=
    hints_any_d64_markDead dead hints.blocks
  have he6 : frameChunksLocalBaseOffAt (markDeadHints dead hints).frameBaseOff (markDeadHints dead hints).chunks =
      frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks := by
    cases hints; rfl
  unfold checkArm64AtomBlockInsns
  rw [he1, he2, he3, he4, he5, he6]
  split
  · exact checkArm64AtomBlockInsnsFastLoop_markDead ..
  · split
    · rfl
    · split <;> exact checkArm64AtomBlockInsnsFastLoop_markDead ..

private theorem checkArm64Atom_markDead (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (dead : List BlockId) (hints : Arm64AtomHints) (fn : V4Fn)
    (hEntry : fn.entry ∉ dead)
    (hNoStop : ∀ i ∈ dead, ∀ h, hints.blocks[i]? = some h → h.stop = false)
    (hChk : checkArm64Atom atom ccTable hints fn = true) :
    checkArm64Atom atom ccTable (markDeadHints dead hints) (markDeadFn dead fn) = true := by
  unfold checkArm64Atom at hChk ⊢
  cases hcc : ccTable.lookup fn.cc with
  | none => rw [hcc] at hChk; cases hChk
  | some cc =>
      have hFnCc : (markDeadFn dead fn).cc = fn.cc := rfl
      have hFnEntry : (markDeadFn dead fn).entry = fn.entry := rfl
      rw [hFnCc]
      rw [hcc] at hChk ⊢
      rw [Bool.and_eq_true] at hChk ⊢
      rcases hChk with ⟨hHdr, hBlks⟩
      have hMcfg : mcfgOfBase 0#64 (markDeadFn dead fn).entry (markDeadHints dead hints).blocks =
          mcfgOfBase 0#64 fn.entry hints.blocks := by
        rw [hFnEntry]; exact mcfgOfBase_markDead 0#64 fn.entry dead hints.blocks
      have hInit : frameChunksInitSlots (-((markDeadHints dead hints).frameSize : Int))
          (markDeadHints dead hints).chunks =
          frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks := by
        cases hints; rfl
      constructor
      · unfold checkArm64AtomHeaderFor at hHdr ⊢
        rw [hInit, hFnEntry]
        simp only [markDeadHints, markDeadFn, List.length_mapIdx, List.getElem?_mapIdx]
        cases hEB : hints.blocks[fn.entry]? <;> cases hFB : fn.blocks[fn.entry]?
        · simp [hEB, hFB] at hHdr
        · simp [hEB, hFB] at hHdr
        · simp [hEB, hFB] at hHdr
        · simp only [hEB, hFB, Option.map_some] at hHdr ⊢
          simp only [markDeadBlockHint, markDeadV4Block, hEntry, ↓reduceIte]
          exact hHdr
      · rw [hMcfg, hInit]
        have hAux : ∀ (k : Nat) (hs : List Arm64AtomBlockHint) (bs : List V4Block),
            (∀ j ∈ dead, ∀ h, hs[j - k]? = some h → k ≤ j → h.stop = false) →
            checkArm64AtomBlocksAux atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
              (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) hs bs = true →
            checkArm64AtomBlocksAux atom ccTable cc (markDeadHints dead hints)
              (mcfgOfBase 0#64 fn.entry hints.blocks)
              (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
              (hs.mapIdx fun i h => markDeadBlockHint dead (k + i) h)
              (bs.mapIdx fun i b => markDeadV4Block dead (k + i) b) = true := by
          intro k hs
          induction hs generalizing k with
          | nil =>
              intro bs _ hB
              cases bs <;> simp [checkArm64AtomBlocksAux] at hB ⊢
          | cons h hs ih =>
              intro bs hS hB
              cases bs with
              | nil => cases hB
              | cons b bs =>
                  simp only [List.mapIdx_cons, checkArm64AtomBlocksAux, Bool.and_eq_true] at hB ⊢
                  rcases hB with ⟨hOne, hRest⟩
                  constructor
                  · by_cases hk : k ∈ dead
                    · have hstop : h.stop = false := by
                        have := hS k hk h (by simp) (Nat.le_refl k); exact this
                      simp [markDeadBlockHint, markDeadV4Block, hk, checkArm64AtomBlock, hstop]
                    · simp only [Nat.add_zero, markDeadBlockHint, markDeadV4Block, hk, ↓reduceIte]
                      unfold checkArm64AtomBlock at hOne ⊢
                      by_cases hhd : h.dead
                      · simp only [hhd, ↓reduceIte] at hOne ⊢; exact hOne
                      · simp only [hhd, Bool.false_eq_true, ↓reduceIte] at hOne ⊢
                        by_cases hhs : h.stop
                        · simp only [hhs, ↓reduceIte] at hOne ⊢; exact hOne
                        · simp only [hhs, Bool.false_eq_true, ↓reduceIte] at hOne ⊢
                          have hsp : (markDeadHints dead hints).spills = hints.spills := by
                            cases hints; rfl
                          rw [hsp]
                          cases hU : checkArm64AtomUndefLocs cc h.undefLocs
                              { locMap := h.entryLocs, spOffset := h.spOff, savedMap := h.saved,
                                retState := h.retState, spills := hints.spills } b.ops with
                          | none => rw [hU] at hOne; cases hOne
                          | some p =>
                              rw [hU] at hOne
                              dsimp only at hOne ⊢
                              rw [checkArm64AtomBlockInsns_markDead]
                              exact hOne
                  · have hRest' := ih (k + 1) bs
                      (fun j hj h' hget hle => by
                        have hsub : j - k = (j - (k + 1)) + 1 := by
                          dsimp only [BlockId] at hle ⊢; omega
                        have hget' : (h :: hs)[j - k]? = some h' := by rw [hsub]; simpa using hget
                        exact hS j hj h' hget' (Nat.le_of_succ_le hle))
                      hRest
                    have hs1 : (fun i h => markDeadBlockHint dead (k + (i + 1)) h) =
                        (fun i h => markDeadBlockHint dead (k + 1 + i) h) := by
                      funext i h; congr 1; omega
                    have hs2 : (fun i b => markDeadV4Block dead (k + (i + 1)) b) =
                        (fun i b => markDeadV4Block dead (k + 1 + i) b) := by
                      funext i b; congr 1; omega
                    rw [hs1, hs2]
                    exact hRest'
        have h0 := hAux 0 hints.blocks fn.blocks
          (fun j hj h' hget _ => hNoStop j hj h' (by simpa using hget)) hBlks
        have hz1 : (fun i h => markDeadBlockHint dead (0 + i) h) = markDeadBlockHint dead := by
          funext i h; simp
        have hz2 : (fun i b => markDeadV4Block dead (0 + i) b) = markDeadV4Block dead := by
          funext i b; simp
        rw [hz1, hz2] at h0
        exact h0

private abbrev rmFnDead : V4Fn :=
  L2.raiseFn .erased (markDeadFn cliRustMainDeadBlocks cliRustMain_l1) {}

private theorem rustMain_liveVeneers_loaded {pl : LinkPlacement} {ctx : SepProp}
    (hpl : RustMainPlacement pl) :
    ctx ⊢ AtomLiveVeneersLoaded rustMainAtom (markDeadHints cliRustMainDeadBlocks cliRustMain_hints) pl := by
  refine Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_)
  have hall : (rustMainAtom.relocs.all fun r =>
      (r.kind != .call26 && r.kind != .jump26) ||
        r.offset ∈ ([0x02c, 0x03c, 0x070, 0x08c, 0x144, 0x178, 0x1d8, 0x204, 0x208, 0x230, 0x25c,
          0x274, 0x294, 0x298, 0x2a0, 0x2a4, 0x2b4, 0x2bc, 0x2d4, 0x2e0, 0x2f8, 0x30c, 0x340,
          0x374] : List Nat)) = true := by decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  have hnot : (r.kind != .call26 && r.kind != .jump26) = false := by
    rcases hkind with h | h <;> rw [h] <;> rfl
  rw [hnot, Bool.false_or, decide_eq_true_eq] at hmem
  have hdead : ∀ off ∈ ([0x70, 0x25c, 0x374] : List Nat),
      ¬ isLiveAtomOffset (markDeadHints cliRustMainDeadBlocks cliRustMain_hints) off := by
    intro off hoff ⟨b, hb, hnd, hlo, hhi⟩
    have hchk : ((markDeadHints cliRustMainDeadBlocks cliRustMain_hints).blocks.all fun b =>
        b.dead || ([0x70, 0x25c, 0x374] : List Nat).all fun off =>
          !(decide (b.off ≤ off) && decide (off < b.off + b.insnsLen * 4))) = true := by decide +kernel
    have hb' := List.all_eq_true.mp hchk b hb
    rw [hnd, Bool.false_or] at hb'
    have hoff' := List.all_eq_true.mp hb' off hoff
    simp [hlo, hhi] at hoff'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with
    h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hlive ⊢
  · exact hpl.ven_rm_stdin
  · exact hpl.ven_rm_read_to_end
  · exact False.elim (hdead 0x70 (by decide) hlive)
  · exact hpl.ven_rm_dealloc
  · exact hpl.ven_rm_new
  · exact hpl.ven_rm_remove
  · exact hpl.ven_rm_parse_cmd
  · exact hpl.ven_rm_is_empty
  · exact hpl.ven_rm_print_bool1
  · exact hpl.ven_rm_err_inv
  · exact False.elim (hdead 0x25c (by decide) hlive)
  · exact hpl.ven_rm_get
  · exact hpl.ven_rm_contains
  · exact hpl.ven_rm_print_bool2
  · exact hpl.ven_rm_len
  · exact hpl.ven_rm_print_u64
  · exact hpl.ven_rm_insert
  · exact hpl.ven_rm_clear
  · exact hpl.ven_rm_drop_wc
  · exact hpl.ven_rm_with_cap
  · exact hpl.ven_rm_print_none
  · exact hpl.ven_rm_drop_exit
  · exact hpl.ven_rm_err_long
  · exact False.elim (hdead 0x374 (by decide) hlive)

private theorem cliRustMainDead_lowerSoundWith
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hpl : RustMainPlacement pl)
    (hCode : ctx ⊢ CodeAtomLoaded rustMainAtom pl)
    (hStackLe : ∀ d ∈ cliRustMain_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ cliRustMain_hints.callees →
      cliRustMain_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hSyms : ∀ desc ∈ cliRustMain_hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr rustMainAtom.id) ctx envCtx
      cliRustMain_cc (cliRustMain_hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout cliRustMain_hints.frameSize cliRustMain_hints.chunks)
      rmFnDead := by
  have hChkDead : checkArm64Atom rustMainAtom cliRustMain_ccTable
      (markDeadHints cliRustMainDeadBlocks cliRustMain_hints)
      (markDeadFn cliRustMainDeadBlocks cliRustMain_l1) = true :=
    checkArm64Atom_markDead rustMainAtom cliRustMain_ccTable cliRustMainDeadBlocks
      cliRustMain_hints cliRustMain_l1 (by decide +kernel) (by
        have hns : cliRustMainDeadBlocks.all (fun i =>
            match cliRustMain_hints.blocks[i]? with
            | some h => !h.stop
            | none => true) = true := by decide +kernel
        intro i hi h hb
        have hok := List.all_eq_true.mp hns i hi
        rw [hb] at hok
        simpa using hok)
      cliRustMain_atom_ok
  have hNoTls : fnUsesTlsBase (markDeadFn cliRustMainDeadBlocks cliRustMain_l1) = false := by
    decide +kernel
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    onExit rustMainAtom pl ctx cliRustMain_ccTable cliRustMain_cc
    (markDeadHints cliRustMainDeadBlocks cliRustMain_hints)
    (markDeadFn cliRustMainDeadBlocks cliRustMain_l1)
    envCtx maxCalleeStack calleeStack
    rfl (fun _ hl => hl) hNoTls hCode (rustMain_liveVeneers_loaded hpl) hChkDead
    hStackLe hCalls (hSyms := hSyms)
  have hPersEmp : arm64V4Arch.logic.Persistent (emp : SepProp) := by
    change SepPersistent emp; infer_instance
  have hRef : FnRefinesTerm arm64V4Arch .erased (emp : SepProp) hPersEmp
      rmFnDead (markDeadFn cliRustMainDeadBlocks cliRustMain_l1) :=
    L2.raise_sound_pure_term arm64V4Arch .erased (emp : SepProp) hPersEmp
      (markDeadFn cliRustMainDeadBlocks cliRustMain_l1) rmFnDead {} rfl rfl rfl
  exact hL1.of_refines (L2.raiseFn_meta .erased _ {}).2.2 (affine_elim ctx) hRef

/-- Concrete alloca alignment, non-null, and `2^64`-bound invariants derived once from
    `FrameChunksAbLayout` + `(ab 0).toNat + 128 ≤ 2 ^ 64` at entry to `rustMainAtom`.
    Here `ab 0 = sp0 - 224` (`128` B), `ab 0 + 8` corresponds to V2's `allocaBase 0` (`120` B),
    and `ab 1 = sp0 - 72 = ab 0 + 152` (`8` B). -/
private structure RustMainAllocaInvs (ab : AllocaId → BitVec 64) : Prop where
  ab0_al8 : (ab 0).toNat % 8 = 0
  ab0_bnd : (ab 0).toNat + 128 ≤ 2 ^ 64
  ab1_eq  : ab 1 = ab 0 + 152#64
  vec_al8 : (ab 0 + 8#64).toNat % 8 = 0
  vec_bnd : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64
  map_ne  : ab 0 + 32#64 ≠ 0#64
  map_al8 : (ab 0 + 32#64).toNat % 8 = 0
  map_bnd : (ab 0 + 32#64).toNat + 32 ≤ 2 ^ 64
  cmd_al8 : (ab 0 + 72#64).toNat % 8 = 0
  cmd_bnd : (ab 0 + 72#64).toNat + 24 ≤ 2 ^ 64
  tmp_ne  : ab 0 + 96#64 ≠ 0#64
  tmp_al8 : (ab 0 + 96#64).toNat % 8 = 0
  tmp_bnd : (ab 0 + 96#64).toNat + 32 ≤ 2 ^ 64
  err_al8 : (ab 1).toNat % 8 = 0

private theorem rustMainAllocaInvs_of_layout {ab : AllocaId → BitVec 64}
    (hLay : FrameChunksAbLayout cliRustMain_hints.frameSize cliRustMain_hints.chunks ab)
    (hBnd0 : (ab 0).toNat + 128 ≤ 2 ^ 64) :
    RustMainAllocaInvs ab := by
  rcases hLay with ⟨sp0, hsp16, rfl⟩
  have h0_eq : frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0 =
      sp0 + BitVec.ofInt 64 (-224) := rfl
  have h1_eq : frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 1 =
      sp0 + BitVec.ofInt 64 (-72) := rfl
  have hab1 : frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 1 =
      frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0 + 152#64 := by
    rw [h0_eq, h1_eq]; bv_omega
  have hsp_lt := sp0.isLt
  have h0_al8 : (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0).toNat % 8 = 0 := by
    rw [h0_eq]
    have hsub : sp0 + BitVec.ofInt 64 (-224) = sp0 - 224#64 := by bv_omega
    rw [hsub, BitVec.toNat_sub]
    change (2 ^ 64 - 224 + sp0.toNat) % 2 ^ 64 % 8 = 0
    omega
  have h1_al8 : (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 1).toNat % 8 = 0 := by
    rw [h1_eq]
    have hsub : sp0 + BitVec.ofInt 64 (-72) = sp0 - 72#64 := by bv_omega
    rw [hsub, BitVec.toNat_sub]
    change (2 ^ 64 - 72 + sp0.toNat) % 2 ^ 64 % 8 = 0
    omega
  have hadd : ∀ (k : Nat), k < 128 →
      (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0 + BitVec.ofNat 64 k).toNat =
        (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0).toNat + k := by
    intro k hk
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h8 := hadd 8 (by decide)
  have h32 := hadd 32 (by decide)
  have h72 := hadd 72 (by decide)
  have h96 := hadd 96 (by decide)
  have hm_ne : frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0 + 32#64 ≠ 0#64 := fun he => by
    have hz : (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0 + 32#64).toNat = 0 := by rw [he]; rfl
    omega
  have ht_ne : frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0 + 96#64 ≠ 0#64 := fun he => by
    have hz : (frameChunksAb sp0 cliRustMain_hints.frameSize cliRustMain_hints.chunks 0 + 96#64).toNat = 0 := by rw [he]; rfl
    omega
  exact ⟨h0_al8, hBnd0, hab1, by omega, by omega, hm_ne, by omega, by omega,
    by omega, by omega, ht_ne, by omega, by omega, h1_al8⟩

/-! ## 2. External Callee Environment (`rmExt`), `Arm64ExtSound`, & `Arm64ProgLinked` -/

private abbrev rmSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0   => pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio5stdin"
  | 1   => pl.symAddr "_RNvXs3_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5StdinNtB7_4Read11read_to_end"
  | 2   => pl.symAddr "_RNvXsd_NtNtCs2kXltWtc1W_4core2io5errorNtB5_11CustomOwnerNtNtNtB9_3ops4drop4Drop4drop"
  | 3   => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | 4   => pl.symAddr "hashbrown_new"
  | 5   => pl.symAddr "_RNvNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stderr8INSTANCE"
  | 6   => pl.atomAddr invalidCmdMsgAtom.id
  | 7   => pl.atomAddr noneLitAtom.id
  | 8   => pl.symAddr "hashbrown_remove"
  | 9   => pl.atomAddr parseCommandAtom.id
  | 10  => pl.symAddr "hashbrown_is_empty"
  | 11  => pl.atomAddr printBoolAtom.id
  | 12  => pl.symAddr "_RNvXso_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StderrNtB7_5Write9write_all"
  | 13  => pl.symAddr "hashbrown_get"
  | 14  => pl.symAddr "hashbrown_contains_key"
  | 15  => pl.symAddr "hashbrown_len"
  | 16  => pl.atomAddr printU64Atom.id
  | 17  => pl.symAddr "hashbrown_insert"
  | 18  => pl.symAddr "hashbrown_clear"
  | 19  => pl.symAddr "hashbrown_drop"
  | 20  => pl.symAddr "hashbrown_with_capacity"
  | 21  => pl.symAddr stdioPrintSym
  | 22  => pl.atomAddr lineTooLongMsgAtom.id
  | 100 => pl.atomAddr rustMainAtom.id
  | _   => 0#64

private abbrev rmStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) : SymId → Nat
  | 0   => 192 + ta.allocStackNeed
  | 1   => 336 + defaultReadToEndStackRest ta.allocStackNeed ta.reallocStackNeed
  | 3   => rs.deallocStackNeed
  | 9   => 128
  | 11  => stdioPrintCliStackNeed rs
  | 12  => 256
  | 16  => 48 + stdioPrintCliStackNeed rs
  | 17  => 256 + Nat.max m.mallocStackNeed m.freeStackNeed
  | 18  => 64
  | 19  => 64 + m.freeStackNeed
  | 20  => 128 + m.mallocStackNeed
  | 21  => stdioPrintCliStackNeed rs
  | 100 => rustMainStackNeed m ta rs
  | _   => 0

private structure RmDropIdx where
  base    : BitVec 64
  off     : Nat
  h       : RawMapHdr
  entries : List Pure.BucketEntry
  mapM    : CliMap
  net     : Nat
  live    : Nat
  sc      : Bool
  hne     : base + BitVec.ofNat 64 off ≠ 0#64
  hal     : (base + BitVec.ofNat 64 off).toNat % 8 = 0
  hbnd    : (base + BitVec.ofNat 64 off).toNat + 32 ≤ 2 ^ 64
  hst     : Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat
  href    : Pure.RefinesAssocMap entries mapM

private abbrev rmStdinSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (physInit slotsInit : Nat) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec 1 0 1
    (fun _ =>
      ⌜stdinInstanceAddr pl ≠ 0#64 ∧
        Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP ≤ physInit ∧
        Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP ≤ slotsInit⌝ ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      RWDataAtomInit stdinInstanceAtom pl ∗
      ta.InitHeap 0 physInit slotsInit)
    (fun _ rs =>
      ⌜rs.getD 0 0#64 = stdinInstanceAddr pl⌝ ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      StdinInstanceReady pl m ∗
      ta.InitHeap 1
        (physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP)
        (slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP))

private abbrev rmReadToEndSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin : List (BitVec 8)) (physInit slotsInit : Nat)
    (selfPtr vecPtr : BitVec 64) : V4CallSpec SepProp :=
  let phys1 := physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP
  let slots1 := slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP
  Bridges.mkV4GprSpec 2 2 2
    (fun xs =>
      ⌜xs.getD 0 0#64 = selfPtr ∧ xs.getD 1 0#64 = vecPtr ∧
        vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
        origStdin.length ≤ RustStd.Pure.HASHBROWN_MAX_STDIN ∧
        RustStd.Pure.hashbrownStdinPhysBound origStdin.length ≤ phys1 ∧
        RustStd.Pure.stdinReadSlotsBudget ≤ slots1⌝ ∗
      ptsToU64 selfPtr .full (stdinInstanceAddr pl) ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      StdinInstanceReady pl m ∗
      ptsToU64 vecPtr .full 0#64 ∗
      ptsToU64 (vecPtr + 8#64) .full 1#64 ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
      stdinStream origStdin ∗
      ta.InitHeap 1 phys1 slots1)
    (fun _ rs =>
      ∃ₛ finalCap : Nat, ∃ₛ finalPtr : BitVec 64, ∃ₛ physFinal : Nat, ∃ₛ slotsFinal : Nat,
        ⌜rs.getD 0 0#64 = 0#64 ∧
          rs.getD 1 0#64 = BitVec.ofNat 64 origStdin.length ∧
          HashbrownStdinVecResultProps 1#64 finalPtr origStdin
            phys1 slots1 finalCap physFinal slotsFinal⌝ ∗
        ptsToU64 selfPtr .full (stdinInstanceAddr pl) ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
        StdinInstanceReady pl m ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 finalCap) ∗
        ptsToU64 (vecPtr + 8#64) .full finalPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
        ptsTo finalPtr .full origStdin ∗
        ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
        (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
        stdinStream [] ∗
        ta.InitHeap 2 physFinal slotsFinal)

private abbrev rmDeallocSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (origStdin : List (BitVec 8))
    (finalPtr : BitVec 64) (finalCap : Nat) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec 4 3 0
    (fun xs =>
      ⌜xs.getD 0 0#64 = finalPtr ∧ finalPtr ≠ 0#64⌝ ∗
      ptsToUninit finalPtr finalCap ∗
      m.Block finalPtr finalCap ∗
      m.Heap (Pure.hashbrownNetBudget origStdin.length) 64)
    (fun _ _ =>
      m.Heap (Pure.hashbrownNetBudget origStdin.length + Mallocng.Pure.freePhysRefund finalCap) 64)

private abbrev rmNewSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (mapPtr : BitVec 64) : V4CallSpec SepProp :=
  mkV4SretSpec 5 0
    (fun sret _ =>
      ⌜sret = mapPtr ∧ mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit mapPtr 32)
    (fun _ _ => U64MapOwn m.Block mapPtr [] [])

private abbrev rmRemoveSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (mapPtr k : BitVec 64)
    (entries : List Pure.BucketEntry) (mapM : CliMap) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec 2 2 2
    (fun xs => ⌜xs.getD 0 0#64 = mapPtr ∧ xs.getD 1 0#64 = k⌝ ∗ U64MapOwn m.Block mapPtr entries mapM)
    (fun _ rs =>
      ∃ₛ entries' : List Pure.BucketEntry,
        ⌜entries'.length = entries.length ∧
          entries'.countP Pure.BucketEntry.isDeleted ≤
            entries.countP Pure.BucketEntry.isDeleted + (if (cliMapLookup k mapM).isSome then 1 else 0) ∧
          (match cliMapLookup k mapM with
           | some v => rs.getD 0 0#64 = 1#64 ∧ rs.getD 1 0#64 = v
           | none => rs.getD 0 0#64 = 0#64)⌝ ∗
        U64MapOwn m.Block mapPtr entries' (cliMapErase k mapM))

private abbrev rmParseCmdSpec (outPtr linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4SretSpec 6 2
    (fun sret xs =>
      ⌜xs.getD 0 0#64 = linePtr ∧ xs.getD 1 0#64 = BitVec.ofNat 64 line.length ∧
        sret = outPtr ∧ linePtr ≠ 0#64 ∧ linePtr.toNat + line.length < 2 ^ 64 ∧
        outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24)
    (fun _ _ =>
      ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr (Pure.parseCliCommand line))

private abbrev rmIsEmptySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (mapM : CliMap) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec 7 1 1
    (fun xs => ⌜xs.getD 0 0#64 = mapPtr⌝ ∗ U64MapOwn m.Block mapPtr entries mapM)
    (fun _ rs => ⌜rs.getD 0 0#64 = (if mapM.isEmpty then 1#64 else 0#64)⌝ ∗ U64MapOwn m.Block mapPtr entries mapM)

private abbrev rmPrintBoolSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (b : Bool) (net live cnt : Nat) (sc : Bool) (outBytes : List (BitVec 8)) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec 3 1 0
    (fun xs =>
      ⌜xs.getD 0 0#64 = (if b then 1#64 else 0#64) ∧ StdoutCliInvs pl tp tid⌝ ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc outBytes ∗
      ta.Pool net live cnt sc)
    (fun _ _ =>
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m false (outBytes ++ Pure.formatBoolOut b) ∗
      ta.Pool net live cnt false)

private abbrev rmStderrSpec (pl : LinkPlacement)
    (tp tid : BitVec 64) (dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (isLong : Bool) (stderrPtr : BitVec 64) (errBytes : List (BitVec 8)) : V4CallSpec SepProp :=
  let atom := if isLong then lineTooLongMsgAtom else invalidCmdMsgAtom
  Bridges.mkV4GprSpec 8 3 1
    (fun xs =>
      ⌜xs.getD 0 0#64 = stderrPtr ∧
        xs.getD 1 0#64 = pl.atomAddr atom.id ∧
        xs.getD 2 0#64 = BitVec.ofNat 64 atom.bytes.length ∧
        stderrPtr.toNat % 8 = 0 ∧
        StdoutCliInvs pl tp tid⌝ ∗
      ptsToU64 stderrPtr .full (pl.atomAddr stderrInstanceDataAtom.id) ∗
      tpidrOwn dqTp tp ∗
      ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      stderrStream errBytes)
    (fun _ rs =>
      ⌜rs.getD 0 0#64 = 0#64⌝ ∗
      ptsToU64 stderrPtr .full (pl.atomAddr stderrInstanceDataAtom.id) ∗
      tpidrOwn dqTp tp ∗
      ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      stderrStream (errBytes ++ atom.bytes))

private abbrev rmGetSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (mapPtr k : BitVec 64)
    (entries : List Pure.BucketEntry) (mapM : CliMap) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec 2 2 2
    (fun xs => ⌜xs.getD 0 0#64 = mapPtr ∧ xs.getD 1 0#64 = k⌝ ∗ U64MapOwn m.Block mapPtr entries mapM)
    (fun _ rs =>
      ⌜match cliMapLookup k mapM with
       | some v => rs.getD 0 0#64 = 1#64 ∧ rs.getD 1 0#64 = v
       | none => rs.getD 0 0#64 = 0#64⌝ ∗
      U64MapOwn m.Block mapPtr entries mapM)

private abbrev rmContainsSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (mapPtr k : BitVec 64)
    (entries : List Pure.BucketEntry) (mapM : CliMap) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec 9 2 1
    (fun xs => ⌜xs.getD 0 0#64 = mapPtr ∧ xs.getD 1 0#64 = k⌝ ∗ U64MapOwn m.Block mapPtr entries mapM)
    (fun _ rs =>
      ⌜rs.getD 0 0#64 = (if (cliMapLookup k mapM).isSome then 1#64 else 0#64)⌝ ∗
      U64MapOwn m.Block mapPtr entries mapM)

private abbrev rmLenSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (mapM : CliMap) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec 7 1 1
    (fun xs => ⌜xs.getD 0 0#64 = mapPtr⌝ ∗ U64MapOwn m.Block mapPtr entries mapM)
    (fun _ rs => ⌜rs.getD 0 0#64 = BitVec.ofNat 64 mapM.length⌝ ∗ U64MapOwn m.Block mapPtr entries mapM)

private abbrev rmPrintU64Spec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (v : BitVec 64) (net live cnt : Nat) (sc : Bool) (outBytes : List (BitVec 8)) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec 3 1 0
    (fun xs =>
      ⌜xs.getD 0 0#64 = v ∧ StdoutCliInvs pl tp tid⌝ ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc outBytes ∗
      ta.Pool net live cnt sc)
    (fun _ _ =>
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m false (outBytes ++ (formatDecimalNat v.toNat ++ bytesOfString "\n")) ∗
      ta.Pool net live cnt false)

private abbrev rmInsertSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr k v : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap)
    (net live : Nat) (sc : Bool) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec 10 3 2
    (fun xs =>
      ⌜xs.getD 0 0#64 = mapPtr ∧ xs.getD 1 0#64 = k ∧ xs.getD 2 0#64 = v ∧
        InsertBudgetOk entries k mapM net live⌝ ∗
      U64MapOwn m.Block mapPtr entries mapM ∗
      ta.Pool net live (liveTableCount entries) sc)
    (fun _ rs =>
      ∃ₛ entries' : List Pure.BucketEntry,
        ⌜entries'.countP Pure.BucketEntry.isDeleted ≤ entries.countP Pure.BucketEntry.isDeleted ∧
          live - liveTableCost entries + liveTableCost entries' ≤ net ∧
          (match cliMapLookup k mapM with
           | some oldV => rs.getD 0 0#64 = 1#64 ∧ rs.getD 1 0#64 = oldV
           | none => rs.getD 0 0#64 = 0#64)⌝ ∗
        U64MapOwn m.Block mapPtr entries' (cliMapInsert k v mapM) ∗
        ta.Pool net (live - liveTableCost entries + liveTableCost entries') (liveTableCount entries') sc)

private abbrev rmClearSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (mapM : CliMap) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec 3 1 0
    (fun xs => ⌜xs.getD 0 0#64 = mapPtr⌝ ∗ U64MapOwn m.Block mapPtr entries mapM)
    (fun _ _ =>
      ∃ₛ entries' : List Pure.BucketEntry,
        ⌜entries'.length = entries.length ∧
          entries'.countP Pure.BucketEntry.isDeleted ≤ entries.countP Pure.BucketEntry.isDeleted⌝ ∗
        U64MapOwn m.Block mapPtr entries' [])

private abbrev rmDropSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (d : RmDropIdx) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec 3 1 0
    (fun xs =>
      ⌜xs.getD 0 0#64 = d.base + BitVec.ofNat 64 d.off ∧
        liveTableCost d.entries ≤ d.live ∧ d.live ≤ d.net⌝ ∗
      ptsTo (d.base + BitVec.ofNat 64 d.off) .full (leBytes128 (rawMapHdrQ0 d.h)) ∗
      ptsTo (d.base + BitVec.ofNat 64 (d.off + 16)) .full (leBytes128 (rawMapHdrQ1 d.h)) ∗
      TableBackingOwn m.Block d.h d.entries ∗
      ta.Pool d.net d.live (liveTableCount d.entries) d.sc)
    (fun _ _ =>
      ptsToUninit (d.base + BitVec.ofNat 64 d.off) 32 ∗
      ta.Pool d.net (d.live - liveTableCost d.entries) 0 d.sc)

private abbrev rmWithCapSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr cap : BitVec 64) (net live : Nat) (sc : Bool) : V4CallSpec SepProp :=
  let newEntries := List.replicate (Pure.capacityToBuckets cap.toNat) Pure.BucketEntry.empty
  mkV4SretSpec 11 1
    (fun sret xs =>
      ⌜xs.getD 0 0#64 = cap ∧ sret = mapPtr ∧
        cap.toNat ≤ MaxWithCapacity ∧
        mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
        live + liveTableCost newEntries ≤ net⌝ ∗
      ptsToUninit mapPtr 32 ∗
      ta.Pool net live 0 sc)
    (fun _ _ =>
      U64MapOwn m.Block mapPtr newEntries [] ∗
      ta.Pool net (live + liveTableCost newEntries) (liveTableCount newEntries) sc)

private abbrev rmPrintNoneSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (net live cnt : Nat) (sc : Bool) (outBytes : List (BitVec 8)) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec 12 2 0
    (fun xs =>
      ⌜xs.getD 0 0#64 = pl.atomAddr noneLitAtom.id ∧
        xs.getD 1 0#64 = BitVec.ofNat 64 (2 * (bytesOfString "none\n").length + 1) ∧
        StdoutCliInvs pl tp tid⌝ ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc outBytes ∗
      ta.Pool net live cnt sc)
    (fun _ _ =>
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m false (outBytes ++ bytesOfString "none\n") ∗
      ta.Pool net live cnt false)

private def rmExt {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin : List (BitVec 8)) (physInit slotsInit : Nat) : Arm64EnvCtx where
  symAddr := rmSymAddr pl
  callConvs := cliRustMain_ccTable
  calls := fun sym ccId spec =>
    match sym with
    | 0 => ccId = 1 ∧ spec = rmStdinSpec pl m ta dqLse lseFlag physInit slotsInit
    | 1 => ccId = 2 ∧ ∃ selfPtr vecPtr,
        spec = rmReadToEndSpec pl m ta dqLse dqPanic lseFlag origStdin physInit slotsInit selfPtr vecPtr
    | 3 => ccId = 4 ∧ ∃ finalPtr finalCap, spec = rmDeallocSpec m origStdin finalPtr finalCap
    | 4 => ccId = 5 ∧ ∃ mapPtr, spec = rmNewSpec m mapPtr
    | 8 => ccId = 2 ∧ ∃ mapPtr k entries mapM, spec = rmRemoveSpec m mapPtr k entries mapM
    | 9 => ccId = 6 ∧ ∃ outPtr linePtr dqLine line, spec = rmParseCmdSpec outPtr linePtr dqLine line
    | 10 => ccId = 7 ∧ ∃ mapPtr entries mapM, spec = rmIsEmptySpec m mapPtr entries mapM
    | 11 => ccId = 3 ∧ ∃ b net live cnt sc outBytes,
        spec = rmPrintBoolSpec pl m ta tp tid dqCap dqTp dqTid dqLse lseFlag b net live cnt sc outBytes
    | 12 => ccId = 8 ∧ ∃ isLong stderrPtr errBytes,
        spec = rmStderrSpec pl tp tid dqTp dqTid dqLse lseFlag isLong stderrPtr errBytes
    | 13 => ccId = 2 ∧ ∃ mapPtr k entries mapM, spec = rmGetSpec m mapPtr k entries mapM
    | 14 => ccId = 9 ∧ ∃ mapPtr k entries mapM, spec = rmContainsSpec m mapPtr k entries mapM
    | 15 => ccId = 7 ∧ ∃ mapPtr entries mapM, spec = rmLenSpec m mapPtr entries mapM
    | 16 => ccId = 3 ∧ ∃ v net live cnt sc outBytes,
        spec = rmPrintU64Spec pl m ta tp tid dqCap dqTp dqTid dqLse lseFlag v net live cnt sc outBytes
    | 17 => ccId = 10 ∧ ∃ mapPtr k v entries mapM net live sc,
        spec = rmInsertSpec m ta mapPtr k v entries mapM net live sc
    | 18 => ccId = 3 ∧ ∃ mapPtr entries mapM, spec = rmClearSpec m mapPtr entries mapM
    | 19 => ccId = 3 ∧ ∃ d : RmDropIdx, spec = rmDropSpec m ta d
    | 20 => ccId = 11 ∧ ∃ mapPtr cap net live sc, spec = rmWithCapSpec m ta mapPtr cap net live sc
    | 21 => ccId = 12 ∧ ∃ net live cnt sc outBytes,
        spec = rmPrintNoneSpec pl m ta tp tid dqCap dqTp dqTid dqLse lseFlag net live cnt sc outBytes
    | _ => False
  callsInd := fun _ _ _ => False

private abbrev rmProg : MidProg :=
  Arm64ExtCallee.progOf 100 0 rmFnDead
    (FrameChunksAbLayout cliRustMain_hints.frameSize cliRustMain_hints.chunks)

private theorem rmExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) (ops : HashbrownMapOps onExit pl ctx m ta)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin : List (BitVec 8)) (physInit slotsInit : Nat)
    (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hctx_err : ctx ⊢ StderrCodeCtx pl)
    (hta_stdin : ctx ⊢ ta.StdinCtx) (hrs : ctx ⊢ rs.Ctx)
    (hlse : ctx ⊢ lseFlagGuard lseFlag)
    (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b) :
    Arm64ExtSound onExit ctx
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit)
      (rmStackOf m ta rs) .sysv := by
  intro sym ccId cc sig spec hCall hCc hSig
  dsimp only [rmExt] at hCall hCc ⊢
  have hGpr : ∀ {nA nR sn : Nat} {ccId' : CallConvId} {entry : BitVec 64} {abi : AbiSpec}
      {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp},
      cliRustMain_ccTable.lookup ccId' = some cc →
      cliRustMain_ccTable.lookup ccId' = some (aapcs64CallConv nA nR 0 0 false) →
      callConvToCallSig? cc sn .sysv = some sig →
      callConvToCallSig? (aapcs64CallConv nA nR 0 0 false) sn .sysv = some (CallSig.c nA nR sn .sysv) →
      abi.stackNeed ≤ sn →
      (∀ rb, preFn (aapcs64GprVals nA rb) ⊢ abi.pre rb) →
      (∀ rb rb', abi.post rb rb' ⊢ postFn (aapcs64GprVals nA rb) (aapcs64GprVals nR rb')) →
      AbiCallOk onExit entry ctx abi .sysv →
      nA ≤ 8 → nR ≤ 8 →
      ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig (Bridges.mkV4GprSpec ccId' nA nR preFn postFn)) := by
    intro nA nR sn ccId' entry abi preFn postFn h1 h2 h3 h4 hSt hP hQ hOk hA hR
    rw [h2] at h1; cases h1
    rw [h4] at h3; cases h3
    exact ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr hSt hP hQ hOk hA hR
  have hSret : ∀ {nA sn : Nat} {ccId' : CallConvId} {entry : BitVec 64} {abi : AbiSpec}
      {preFn postFn : BitVec 64 → List (BitVec 64) → SepProp},
      cliRustMain_ccTable.lookup ccId' = some cc →
      cliRustMain_ccTable.lookup ccId' = some (aapcs64Sret nA) →
      callConvToCallSig? cc sn .sysv = some sig →
      callConvToCallSig? (aapcs64Sret nA) sn .sysv = some (aapcs64SretCallSig nA sn .sysv) →
      abi.stackNeed ≤ sn →
      (∀ rb, preFn rb.x8 (aapcs64GprVals nA rb) ⊢ abi.pre rb) →
      (∀ rb rb', abi.post rb rb' ⊢ postFn rb.x8 (aapcs64GprVals nA rb)) →
      AbiCallOk onExit entry ctx abi .sysv →
      nA ≤ 8 →
      ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig (mkV4SretSpec ccId' nA preFn postFn)) := by
    intro nA sn ccId' entry abi preFn postFn h1 h2 h3 h4 hSt hP hQ hOk hA
    rw [h2] at h1; cases h1
    rw [h4] at h3; cases h3
    exact ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_sret hSt hP hQ hOk hA
  match sym with
  | 0 =>
      rcases hCall with ⟨rfl, rfl⟩
      exact hGpr hCc rfl hSig rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (AbiCallOk.mono_ctx (ctx_with_lseFlagGuard hta_stdin hlse)
          (ta.stdin_first_init_ok dqLse lseFlag physInit slotsInit))
        (by decide) (by decide)
  | 1 =>
      rcases hCall with ⟨rfl, selfPtr, vecPtr, rfl⟩
      exact hGpr hCc rfl hSig rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (AbiCallOk.mono_ctx (ctx_with_lseFlagGuard hta_stdin hlse)
          (ta.stdin_read_init_ok selfPtr vecPtr 1#64 .full dqLse dqPanic lseFlag origStdin
            (physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP)
            (slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP)))
        (by decide) (by decide)
  | 3 =>
      rcases hCall with ⟨rfl, finalPtr, finalCap, rfl⟩
      exact hGpr hCc rfl hSig rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (rs.rust_dealloc_block_ok_in_ctx hrs finalPtr finalCap (Pure.hashbrownNetBudget origStdin.length) 64)
        (by decide) (by decide)
  | 4 =>
      rcases hCall with ⟨rfl, mapPtr, rfl⟩
      exact hSret hCc rfl hSig rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (ops.new_ok mapPtr) (by decide)
  | 8 =>
      rcases hCall with ⟨rfl, mapPtr, k, entries, mapM, rfl⟩
      exact hGpr hCc rfl hSig rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (ops.remove_ok mapPtr k entries mapM) (by decide) (by decide)
  | 9 =>
      rcases hCall with ⟨rfl, outPtr, linePtr, dqLine, line, rfl⟩
      exact hSret hCc rfl hSig rfl (by change 128 ≤ 128; decide)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (parse_command_atom_ok outPtr linePtr dqLine line hpl_cli hctx_cli) (by decide)
  | 10 =>
      rcases hCall with ⟨rfl, mapPtr, entries, mapM, rfl⟩
      exact hGpr hCc rfl hSig rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (ops.is_empty_ok mapPtr entries mapM) (by decide) (by decide)
  | 11 =>
      rcases hCall with ⟨rfl, b, net, live, cnt, sc, outBytes, rfl⟩
      have hok := hpl_cli.sym_print_bool ▸
        print_bool_sym_ok m ta rs b tp tid dqCap dqTp dqTid dqLse lseFlag
          net live cnt sc outBytes hpl_cli hctx_cli hrs hlse (hfwd outBytes)
      exact hGpr hCc rfl hSig rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        hok (by decide) (by decide)
  | 12 =>
      rcases hCall with ⟨rfl, isLong, stderrPtr, errBytes, rfl⟩
      cases isLong
      · have hro_inv : ctx ⊢ RODataAtomLoaded invalidCmdMsgAtom pl :=
          Entails.trans hctx_cli (by unfold CliHelpersCodeCtx; sep_frame)
        exact hGpr hCc rfl hSig rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (stderr_write_all_ro_ok invalidCmdMsgAtom stderrPtr tp tid .full dqTp dqTid dqLse lseFlag
            errBytes hpl_err hctx_err hlse hro_inv) (by decide) (by decide)
      · have hro_long : ctx ⊢ RODataAtomLoaded lineTooLongMsgAtom pl :=
          Entails.trans hctx_cli (by unfold CliHelpersCodeCtx; sep_frame)
        exact hGpr hCc rfl hSig rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (stderr_write_all_ro_ok lineTooLongMsgAtom stderrPtr tp tid .full dqTp dqTid dqLse lseFlag
            errBytes hpl_err hctx_err hlse hro_long) (by decide) (by decide)
  | 13 =>
      rcases hCall with ⟨rfl, mapPtr, k, entries, mapM, rfl⟩
      exact hGpr hCc rfl hSig rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (ops.get_ok mapPtr k entries mapM) (by decide) (by decide)
  | 14 =>
      rcases hCall with ⟨rfl, mapPtr, k, entries, mapM, rfl⟩
      exact hGpr hCc rfl hSig rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (ops.contains_key_ok mapPtr k entries mapM) (by decide) (by decide)
  | 15 =>
      rcases hCall with ⟨rfl, mapPtr, entries, mapM, rfl⟩
      exact hGpr hCc rfl hSig rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (ops.len_ok mapPtr entries mapM) (by decide) (by decide)
  | 16 =>
      rcases hCall with ⟨rfl, v, net, live, cnt, sc, outBytes, rfl⟩
      have hok := hpl_cli.sym_print_u64 ▸
        print_u64_sym_ok m ta rs v tp tid dqCap dqTp dqTid dqLse lseFlag
          net live cnt sc outBytes hpl_cli hctx_cli hrs hlse
      exact hGpr hCc rfl hSig rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        hok (by decide) (by decide)
  | 17 =>
      rcases hCall with ⟨rfl, mapPtr, k, v, entries, mapM, net, live, sc, rfl⟩
      exact hGpr hCc rfl hSig rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (ops.insert_ok mapPtr k v entries mapM net live sc) (by decide) (by decide)
  | 18 =>
      rcases hCall with ⟨rfl, mapPtr, entries, mapM, rfl⟩
      exact hGpr hCc rfl hSig rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (ops.clear_ok mapPtr entries mapM) (by decide) (by decide)
  | 19 =>
      rcases hCall with ⟨rfl, d, rfl⟩
      exact hGpr hCc rfl hSig rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (drop_ok_hdrQ ops d.off d.h d.entries d.mapM d.net d.live d.sc d.hne d.hal d.hbnd d.hst d.href)
        (by decide) (by decide)
  | 20 =>
      rcases hCall with ⟨rfl, mapPtr, cap, net, live, sc, rfl⟩
      exact hSret hCc rfl hSig rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (ops.with_capacity_ok mapPtr cap net live sc) (by decide)
  | 21 =>
      rcases hCall with ⟨rfl, net, live, cnt, sc, outBytes, rfl⟩
      have hro_none : ctx ⊢ RODataAtomLoaded noneLitAtom pl :=
        Entails.trans hctx_cli (by unfold CliHelpersCodeCtx; sep_frame)
      exact hGpr hCc rfl hSig rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (stdio_print_none_cli_ok m ta rs tp tid dqCap dqTp dqTid dqLse lseFlag
          net live cnt sc outBytes hro_none hrs hlse (hfwd outBytes)) (by decide) (by decide)

private def rmExpectedTarget : SymId → Option TargetRef
  | 0   => some (.sym "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio5stdin" false)
  | 1   => some (.sym "_RNvXs3_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5StdinNtB7_4Read11read_to_end" false)
  | 2   => some (.sym "_RNvXsd_NtNtCs2kXltWtc1W_4core2io5errorNtB5_11CustomOwnerNtNtNtB9_3ops4drop4Drop4drop" false)
  | 3   => some (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false)
  | 4   => some (.sym "hashbrown_new" false)
  | 5   => some (.sym "_RNvNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stderr8INSTANCE" false)
  | 6   => some (.atom invalidCmdMsgAtom.id 0)
  | 7   => some (.atom noneLitAtom.id 0)
  | 8   => some (.sym "hashbrown_remove" false)
  | 9   => some (.atom parseCommandAtom.id 0)
  | 10  => some (.sym "hashbrown_is_empty" false)
  | 11  => some (.atom printBoolAtom.id 0)
  | 12  => some (.sym "_RNvXso_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StderrNtB7_5Write9write_all" false)
  | 13  => some (.sym "hashbrown_get" false)
  | 14  => some (.sym "hashbrown_contains_key" false)
  | 15  => some (.sym "hashbrown_len" false)
  | 16  => some (.atom printU64Atom.id 0)
  | 17  => some (.sym "hashbrown_insert" false)
  | 18  => some (.sym "hashbrown_clear" false)
  | 19  => some (.sym "hashbrown_drop" false)
  | 20  => some (.sym "hashbrown_with_capacity" false)
  | 21  => some (.sym stdioPrintSym false)
  | 22  => some (.atom lineTooLongMsgAtom.id 0)
  | _   => none

private theorem rmExpectedTarget_spec (pl : LinkPlacement) {sym : SymId} {t : TargetRef}
    (h : rmExpectedTarget sym = some t) :
    rmSymAddr pl sym = pl.resolveTarget t 0 ∧ pl.isUndefWeakTarget t = false := by
  match sym with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 =>
    simp only [rmExpectedTarget, Option.some.injEq] at h
    subst h
    exact ⟨by simp [rmSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero], rfl⟩
  | n + 23 => simp [rmExpectedTarget] at h

private theorem rmStackOf_le_callMax {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) {sym : SymId} (h : sym ≠ 100) :
    rmStackOf m ta rs sym ≤ rustMainCallStackMax m ta rs := by
  match sym with
  | 0 => exact le_callMax_stdinFirst m ta rs
  | 1 => exact le_callMax_stdinRead m ta rs
  | 3 => exact le_callMax_dealloc m ta rs
  | 9 => exact le_callMax_256 m ta rs (by change 128 ≤ 256; decide)
  | 11 => exact le_callMax_print m ta rs (Nat.le_add_left _ _)
  | 12 => exact le_callMax_256 m ta rs (Nat.le_refl 256)
  | 16 => exact le_callMax_print m ta rs (Nat.le_refl _)
  | 17 => exact le_callMax_ops m ta rs (Nat.le_refl _)
  | 18 => exact le_callMax_ops m ta rs (Nat.le_trans (by decide : 64 ≤ 256) (Nat.le_add_right _ _))
  | 19 => exact le_callMax_ops m ta rs (Nat.add_le_add (by decide : 64 ≤ 256) (Nat.le_max_right _ _))
  | 20 => exact le_callMax_ops m ta rs (Nat.add_le_add (by decide : 128 ≤ 256) (Nat.le_max_left _ _))
  | 21 => exact le_callMax_print m ta rs (Nat.le_add_left _ _)
  | 100 => exact False.elim (h rfl)
  | 2 | 4 | 5 | 6 | 7 | 8 | 10 | 13 | 14 | 15 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 =>
    exact Nat.zero_le _
  | n + 31 =>
    simp [rmStackOf]

private theorem rmProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m) (ops : HashbrownMapOps onExit pl ctx m ta)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin : List (BitVec 8)) (physInit slotsInit : Nat)
    (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl)
    (hctx_cli : ctx ⊢ CliHelpersCodeCtx pl) (hctx_err : ctx ⊢ StderrCodeCtx pl)
    (hta_stdin : ctx ⊢ ta.StdinCtx) (hrs : ctx ⊢ rs.Ctx)
    (hlse : ctx ⊢ lseFlagGuard lseFlag)
    (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b) :
    Arm64ProgLinked onExit ctx rmProg
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit)
      (rmStackOf m ta rs) .sysv := by
  have hExtSound := rmExt_sound m ta rs ops tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag
    origStdin physInit slotsInit hpl_cli hpl_err hctx_cli hctx_err hta_stdin hrs hlse hfwd
  have hCalleesOk : cliRustMain_hints.callees.all (fun d =>
      d.sym != 100 && d.flavor == .sysv && d.addend == 0 &&
        rmExpectedTarget d.sym == some d.target) = true := by decide +kernel
  have hSymsOk : cliRustMain_hints.syms.all (fun d =>
      d.addend == 0 && rmExpectedTarget d.sym == some d.target) = true := by decide +kernel
  refine (arm64ProgLinked_empty hExtSound).add (sym := 100) (cc := cliRustMain_cc) rfl
    fun envCtx hSym _ _ hEnv => ?_
  exact cliRustMainDead_lowerSoundWith onExit pl ctx envCtx
    (rustMainCallStackMax m ta rs) (fun d => rmStackOf m ta rs d.sym) hpl hcode
    (by
      intro d hd
      have hok := List.all_eq_true.mp hCalleesOk d hd
      simp only [Bool.and_eq_true, bne_iff_ne] at hok
      exact rmStackOf_le_callMax m ta rs hok.1.1.1)
    (by
      intro desc calleeCc sig spec hMem hLk hSig hCall
      have hok := List.all_eq_true.mp hCalleesOk desc hMem
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      rcases hok with ⟨⟨⟨_, hFlavB⟩, hAdd⟩, hTgt⟩
      have hFlav : desc.flavor = .sysv := by
        cases hf : desc.flavor <;> rw [hf] at hFlavB <;> first | rfl | cases hFlavB
      have ⟨hAddr, hWeak⟩ := rmExpectedTarget_spec pl hTgt
      rw [hAdd]
      rw [hFlav] at hSig
      refine ⟨hWeak, ?_⟩
      rw [← hAddr]
      exact hEnv desc.sym desc.ccId calleeCc sig spec hLk hSig hCall)
    (by
      intro d hd
      rw [hSym]
      have hok := List.all_eq_true.mp hSymsOk d hd
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      rw [hok.1]
      exact (rmExpectedTarget_spec pl hok.2).1)

/-! ## 3. Shared Epilogue (`B7, B6, B5`), Line-Too-Long (`B52`), & Byte Scanners (`B12..B17`, `B22..B27`) -/

private abbrev RustMainExitRes {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin outInit errInit : List (BitVec 8)) : SepProp :=
  StdinInstanceReady pl m ∗
  StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
  StdoutCliOwn pl m (cliFinalSc origStdin) (outInit ++ cliFinalOut origStdin) ∗
  BssDataAtomInit stderrInstanceDataAtom pl ∗
  ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
  stdinStream [] ∗
  stderrStream (errInit ++ cliFinalErr origStdin) ∗
  m.Heap (Pure.hashbrownNetBudget origStdin.length) 64

private abbrev rmRetPost {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin outInit errInit : List (BitVec 8))
    (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets =>
    |==> (midAllocaRes instIpmLogicAtomSep rmFnDead.allocas ab ∗
      matchGprList 1 rets (fun rs =>
        ⌜rs.getD 0 0#64 = (cliExitByte origStdin).zeroExtend 64⌝ ∗
        RustMainExitRes pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit))

private abbrev rmBlkCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit : Nat)
    (ab : AllocaId → BitVec 64) : MidBlockCtx arm64V4Arch .erased where
  prog := rmProg
  ext := rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit
  cfg := {}
  onExit := fun o _ => onExit o
  fn := rmFnDead
  ab := ab
  post := rmRetPost pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit ab

private theorem ab0_uninit128_of_8_120 (a0 : BitVec 64) :
    (ptsToUninit a0 8 ∗ ptsToUninit (a0 + 8#64) 120) = ptsToUninit a0 128 :=
  (ptsToUninit_add (addr := a0) (m := 8) (n := 120) (by decide)).symm

private theorem ptsTo_encodeLE_w64 (p v : BitVec 64) :
    ptsTo p .full (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 p .full v := rfl

private theorem rm_vec_to_uninit128 (a0 cap ptr len : BitVec 64) :
    (ptsToUninit a0 8 ∗ ptsToU64 (a0 + 8#64) .full cap ∗ ptsToU64 (a0 + 16#64) .full ptr ∗
      ptsToU64 (a0 + 24#64) .full len ∗ ptsToUninit (a0 + 32#64) 96) ⊢
      |==> ptsToUninit a0 128 := by
  have h120 := vec_and_rest_to_uninit120 (a0 + 8#64) cap ptr len
  have h16 : (a0 + 8#64) + 8#64 = a0 + 16#64 := by rw [BitVec.add_assoc]; rfl
  have h24 : (a0 + 8#64) + 16#64 = a0 + 24#64 := by rw [BitVec.add_assoc]; rfl
  have h32 : (a0 + 8#64) + 24#64 = a0 + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [h16, h24, h32] at h120
  refine Entails.trans (sepConj_mono_right (ptsToUninit a0 8) h120) ?_
  refine Entails.trans (AtomSep.bupd_frame_l (ptsToUninit a0 8) _) (AtomSep.bupd_mono ?_)
  rw [ab0_uninit128_of_8_120]
  exact Entails.rfl

private theorem rm_split96_head8 (a0 : BitVec 64) :
    ptsToUninit (a0 + 32#64) 96 = (ptsToUninit (a0 + 32#64) 8 ∗ ptsToUninit (a0 + 40#64) 88) := by
  have h := split96_alloca0_head8 (a0 + 8#64)
  have h32 : (a0 + 8#64) + 24#64 = a0 + 32#64 := by rw [BitVec.add_assoc]; rfl
  have h40 : (a0 + 8#64) + 32#64 = a0 + 40#64 := by rw [BitVec.add_assoc]; rfl
  rwa [h32, h40] at h

private theorem rm_split96_loop (a0 : BitVec 64) :
    ptsToUninit (a0 + 32#64) 96 =
      (ptsToUninit (a0 + 32#64) 32 ∗ ptsToUninit (a0 + 64#64) 8 ∗
        ptsToUninit (a0 + 72#64) 24 ∗ ptsToUninit (a0 + 96#64) 32) := by
  have h := split96_alloca0_loop (a0 + 8#64)
  have h32 : (a0 + 8#64) + 24#64 = a0 + 32#64 := by rw [BitVec.add_assoc]; rfl
  have h64 : (a0 + 8#64) + 56#64 = a0 + 64#64 := by rw [BitVec.add_assoc]; rfl
  have h72 : (a0 + 8#64) + 64#64 = a0 + 72#64 := by rw [BitVec.add_assoc]; rfl
  have h96 : (a0 + 8#64) + 88#64 = a0 + 96#64 := by rw [BitVec.add_assoc]; rfl
  rwa [h32, h64, h72, h96] at h

/-- Block 7 (`ret [exitCode]`): reclaims allocas and returns `(cliExitByte origStdin).zeroExtend 64`. -/
private theorem rm_ret_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ta : HashbrownTableAlloc onExit pl m}
    {tp tid : BitVec 64} {dqCap dqTp dqTid dqLse dqPanic : Dfrac} {lseFlag : BitVec 8}
    {origStdin outInit errInit : List (BitVec 8)} {physInit slotsInit : Nat}
    {ab : AllocaId → BitVec 64} {exitVal : BitVec 64}
    (hbnd0 : (ab 0).toNat + 128 ≤ 2 ^ 64)
    (hbnd1 : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hexit : exitVal = (cliExitByte origStdin).zeroExtend 64) :
    (RustMainExitRes pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit ∗
      ptsToUninit (ab 0) 128 ∗ ptsToUninit (ab 1) 8) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 7 [.int .w64 exitVal] := by
  prog_steps_block
  dsimp only [rmRetPost, matchGprList]
  prog_reclaim
  refine pure_sepConj_intro_left ?_ Entails.rfl
  exact hexit

/-- Block 6 (`dealloc(vec)` → Block 7): deallocates non-empty `Vec<u8>` buffer and returns exit byte. -/
private theorem rm_dealloc_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ta : HashbrownTableAlloc onExit pl m}
    {tp tid : BitVec 64} {dqCap dqTp dqTid dqLse dqPanic : Dfrac} {lseFlag : BitVec 8}
    {origStdin outInit errInit : List (BitVec 8)} {physInit slotsInit : Nat}
    {ab : AllocaId → BitVec 64} {finalCap : Nat} {finalPtr exitCode : BitVec 64}
    {Q96 : SepProp}
    (hbnd0 : (ab 0).toNat + 128 ≤ 2 ^ 64)
    (hbnd1 : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hQ96 : Q96 ⊢ |==> ptsToUninit (ab 0 + 32#64) 96)
    (hexit : (exitCode.truncate 32).zeroExtend 64 = (cliExitByte origStdin).zeroExtend 64)
    (hptr_ne : finalPtr ≠ 0#64)
    (hle_cap : origStdin.length ≤ finalCap)
    (hcap_max : finalCap ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    (ptsToUninit (ab 0) 8 ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (ab 0 + 16#64) .full finalPtr ∗
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      Q96 ∗
      ptsToUninit (ab 1) 8 ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      m.Block finalPtr finalCap ∗
      RustMainExitRes pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 6 [.int .w64 (BitVec.ofNat 64 finalCap), .int .w64 exitCode] := by
  have hcap_le64 : finalCap ≤ 2 ^ 64 := by
    dsimp only [Mallocng.Pure.MAX_MALLOC_REQ] at hcap_max; omega
  ipm enter as [h0u, hcap, hptr, hlen, h96, ha1, hbuf, htail, hblk, hres]
  ipm have [hstdin, henv, hout, herrBss, hpanic, hsin, hserr, hheap] from hyp hres
  v5_ipm_do prog_steps_block
  ipm update [hbuf_uninit, hblk'] consuming [hbuf, htail, hblk] by
    m.reclaim_vec_prefix (ptr := finalPtr) (bs := origStdin) (req := finalCap) hle_cap hcap_le64
  have hCallDealloc :
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 3 4
        (rmDeallocSpec m origStdin finalPtr finalCap) :=
    ⟨rfl, finalPtr, finalCap, rfl⟩
  v5_ipm_do (prog_ext_call! hCallDealloc => _)
  ipm have hheap' consuming H by
    m.Heap_mono (Nat.le_add_right (Pure.hashbrownNetBudget origStdin.length)
      (Mallocng.Pure.freePhysRefund finalCap)) (Nat.le_refl 64)
  v5_ipm_do prog_steps_block
  ipm update h96' consuming h96 by hQ96
  ipm update ha0 consuming [h0u, hcap, hptr, hlen, h96'] by
    rm_vec_to_uninit128 (ab 0) (BitVec.ofNat 64 finalCap) finalPtr (BitVec.ofNat 64 origStdin.length)
  ipm goal apply by rm_ret_wp hbnd0 hbnd1 hexit
  ipm ctx unfold [RustMainExitRes]
  ipm frame!

/-- Block 5 (`epilogue`): branches on `finalCap = 0` vs `finalCap ≠ 0` and exits cleanly. -/
private theorem rm_epilogue_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ta : HashbrownTableAlloc onExit pl m}
    {tp tid : BitVec 64} {dqCap dqTp dqTid dqLse dqPanic : Dfrac} {lseFlag : BitVec 8}
    {origStdin outInit errInit : List (BitVec 8)} {physInit slotsInit : Nat}
    {oldPtr finalPtr exitCode : BitVec 64} {phys1 slots1 finalCap physFinal slotsFinal : Nat}
    {ab : AllocaId → BitVec 64} {Q96 : SepProp}
    (hbnd0 : (ab 0).toNat + 128 ≤ 2 ^ 64)
    (hbnd1 : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hQ96 : Q96 ⊢ |==> ptsToUninit (ab 0 + 32#64) 96)
    (hexit : (exitCode.truncate 32).zeroExtend 64 = (cliExitByte origStdin).zeroExtend 64)
    (hvec : HashbrownStdinVecResultProps oldPtr finalPtr origStdin
      phys1 slots1 finalCap physFinal slotsFinal) :
    (ptsToUninit (ab 0) 8 ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (ab 0 + 16#64) .full finalPtr ∗
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      Q96 ∗
      ptsToUninit (ab 1) 8 ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      RustMainExitRes pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 5 [.int .w64 exitCode] := by
  have ⟨hle_cap, hcap_max, _, hcap_zero, hcap_nz, _, _, _, _⟩ := hvec
  by_cases hcap0 : finalCap = 0
  · have ⟨horig_nil, _, _, _⟩ := hcap_zero hcap0
    subst hcap0; subst horig_nil
    simp only [↓reduceIte, List.length_nil, Nat.sub_self, ptsTo_nil, ptsToUninit_zero]
    ipm enter as [h0u, hcap, hptr, hlen, h96, ha1, _hbuf, _htail, _hblk, hres]
    v5_ipm_do prog_steps_block
    ipm update h96' consuming h96 by hQ96
    ipm update ha0 consuming [h0u, hcap, hptr, hlen, h96'] by
      rm_vec_to_uninit128 (ab 0) 0#64 finalPtr 0#64
    ipm goal apply by rm_ret_wp hbnd0 hbnd1 hexit
    ipm frame!
  · have ⟨_, hptr_ne, _, _⟩ := hcap_nz hcap0
    have hcap_lt64 : finalCap < 2 ^ 64 := by
      dsimp only [Mallocng.Pure.MAX_MALLOC_REQ] at hcap_max; omega
    have hcap_bv_ne : BitVec.ofNat 64 finalCap ≠ 0#64 := fun he => by
      have h0 : (BitVec.ofNat 64 finalCap).toNat = 0 := by rw [he]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64] at h0; omega
    simp only [hcap0, ↓reduceIte]
    ipm enter as [h0u, hcap, hptr, hlen, h96, ha1, hbuf, htail, hblk, hres]
    v5_ipm_do prog_steps_block
    v5_ipm_do prog_branch
    ipm goal apply by rm_dealloc_wp hbnd0 hbnd1 hQ96 hexit hptr_ne hle_cap hcap_max
    ipm frame!

/-- Block 52 → Block 56 → Block 5: handles `(splitLines origStdin).any (·.length > MaxLineLen) = true`. -/
private theorem rm_line_too_long_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ta : HashbrownTableAlloc onExit pl m}
    {tp tid : BitVec 64} {dqCap dqTp dqTid dqLse dqPanic : Dfrac} {lseFlag : BitVec 8}
    {origStdin outInit errInit : List (BitVec 8)} {physInit slotsInit : Nat}
    {oldPtr finalPtr : BitVec 64} {phys1 slots1 finalCap physFinal slotsFinal : Nat}
    {ab : AllocaId → BitVec 64}
    (hpl : RustMainPlacement pl)
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hab_invs : RustMainAllocaInvs ab)
    (hbnd1 : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hphys_init : hashbrownMainPhysNeed origStdin.length ≤ physInit)
    (hslots_init : hashbrownMainSlotsNeed ≤ slotsInit)
    (hphys1 : phys1 = physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP)
    (hslots1 : slots1 = slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP)
    (hvec : HashbrownStdinVecResultProps oldPtr finalPtr origStdin
      phys1 slots1 finalCap physFinal slotsFinal)
    (hany : ((splitLines origStdin).any (fun l => decide (l.length > MaxLineLen))) = true) :
    (ptsToUninit (ab 0) 8 ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (ab 0 + 16#64) .full finalPtr ∗
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsToUninit (ab 0 + 32#64) 96 ∗
      ptsToUninit (ab 1) 8 ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      StdinInstanceReady pl m ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m true outInit ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream [] ∗
      stderrStream errInit ∗
      ta.InitHeap 2 physFinal slotsFinal) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 52 [.int .w64 (ab 0 + 128#64)] := by
  ipm enter as [h0u, hcap, hptr, hlen, h96, ha1, hbuf, htail, hblk, hstdin, henv, hout, herrBss, hpanic, hsin, hserr, hih]
  rw [rm_split96_head8 (ab 0)]
  ipm have [h32, h40] from hyp h96
  ipm ctx unfold [StdoutCliEnv]
  ipm have [hcap_e, htp_e, htid_e, hlse_e] from hyp henv
  v5_ipm_do prog_steps_block
  have hsym5 : (progArch arm64V4Arch .erased
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).prog
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).ext
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).cfg
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).onExit).symAddr
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).ext 5 =
      pl.atomAddr stderrInstanceDataAtom.id := hpl.sym_stderr_instance
  have hsym22 : (progArch arm64V4Arch .erased
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).prog
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).ext
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).cfg
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).onExit).symAddr
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).ext 22 =
      pl.atomAddr lineTooLongMsgAtom.id := rfl
  rw [hsym5, hsym22, ptsTo_encodeLE_w64]
  have hmap_al8 : (ab 0 + 32#64).toNat % 8 = 0 := hab_invs.map_al8
  have hCallErr :
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 12 8
        (rmStderrSpec pl tp tid dqTp dqTid dqLse lseFlag true (ab 0 + 32#64) errInit) :=
    ⟨rfl, true, ab 0 + 32#64, errInit, rfl⟩
  v5_ipm_do (prog_ext_call! hCallErr => r0)
  ipm have h32' from hyp H
  ipm have pure hr0 from hyp H
  simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hr0
  subst hr0
  v5_ipm_do prog_steps_block
  v5_ipm_do prog_steps_block
  have hQ96 :
      (ptsToU64 (ab 0 + 32#64) .full (pl.atomAddr stderrInstanceDataAtom.id) ∗
        ptsToUninit (ab 0 + 40#64) 88) ⊢ |==> ptsToUninit (ab 0 + 32#64) 96 := by
    rw [rm_split96_head8 (ab 0)]
    refine Entails.trans (sepConj_mono_left (ptsToUninit (ab 0 + 40#64) 88)
      (ptsToU64_to_uninit (ab 0 + 32#64) (pl.atomAddr stderrInstanceDataAtom.id))) ?_
    exact AtomSep.bupd_frame_r _ _
  have ⟨_, _, _, _, _, hpf_lo, _, hsf_lo, _⟩ := hvec
  have hpa_ge : Pure.hashbrownNetBudget origStdin.length ≤ physFinal :=
    ((phys_need_all hphys_init).2.2 hphys1 hpf_lo).2
  have hsa_ge : 64 ≤ slotsFinal :=
    ((slots_need_all hslots_init).2.2 hslots1 hsf_lo).2
  ipm have hheap consuming hih by initHeap_to_heap m ta (k := 2) hpa_ge hsa_ge
  have hout_eq : cliFinalOut origStdin = [] := by simp [cliFinalOut, hany]
  have hsc_eq : cliFinalSc origStdin = true := by simp [cliFinalSc, hout_eq]
  have herr_eq : cliFinalErr origStdin = lineTooLongMsgAtom.bytes := by
    simp only [cliFinalErr, hany, ↓reduceIte]; decide
  have hexit_eq : cliExitByte origStdin = 1#8 := by simp [cliExitByte, hany]
  ipm goal apply by rm_epilogue_wp hab_invs.ab0_bnd hbnd1 hQ96 (by rw [hexit_eq]; rfl) hvec
  ipm ctx unfold [RustMainExitRes, StdoutCliEnv]
  simp only [↓reduceIte]
  rw [hout_eq, hsc_eq, herr_eq, List.append_nil]
  ipm frame!

/-- Inner byte scan (`B14` → `B11`) of the `line.len() > 4096` pre-scan loop. -/
private theorem rm_prescan_byte_loop_wp {bc : MidBlockCtx arm64V4Arch .erased}
    (hfn : bc.fn = rmFnDead)
    {dq : Dfrac} {rem : List (BitVec 8)} {fp remPtr origPtr origBodyLen : BitVec 64}
    (hbnd : remPtr.toNat + rem.length ≤ 2 ^ 64) (hlt64 : rem.length < 2 ^ 64)
    {R : SepProp} :
    ∀ (fuel idx : Nat),
      rem.length - idx ≤ fuel →
      (hidx : idx < rem.length) →
      (∀ j (hj : j < idx), rem[j]'(Nat.lt_trans hj hidx) ≠ 0x0a#8) →
      (∀ (lineLen done nextRemLen nextRemPtr : BitVec 64),
        ((∃ k : Nat, k < rem.length ∧
            Pure.splitOnByte 0x0a#8 rem =
              rem.take k :: Pure.splitOnByte 0x0a#8 (rem.drop (k + 1)) ∧
            lineLen = BitVec.ofNat 64 k ∧ done = 0#64 ∧
            nextRemLen = BitVec.ofNat 64 (rem.drop (k + 1)).length ∧
            nextRemPtr = remPtr + BitVec.ofNat 64 (k + 1)) ∨
          (Pure.splitOnByte 0x0a#8 rem = [rem] ∧
            lineLen = BitVec.ofNat 64 rem.length ∧ done = 1#64)) →
        (ptsTo remPtr dq rem ∗ R) ⊢
          bc.wpBlk 11
            [.int .w64 fp, .int .w64 nextRemLen, .int .w64 origPtr, .int .w64 nextRemPtr,
             .int .w64 done, .int .w64 origBodyLen, .int .w64 lineLen]) →
      (ptsTo remPtr dq rem ∗ R) ⊢
        bc.wpBlk 14
          [.int .w64 fp, .int .w64 (BitVec.ofNat 64 rem.length), .int .w64 origPtr,
           .int .w64 remPtr, .int .w64 origBodyLen, .int .w64 (BitVec.ofNat 64 idx)]
  | 0, idx, hfuel, hidx, _, _ => by exfalso; omega
  | fuel + 1, idx, hfuel, hidx, hno, hk => by
      rcases bc with ⟨prog, ext, cfg, onExit, fn, ab, post, tailPost⟩
      dsimp only at hfn; subst hfn
      ipm enter as [hrem, hR]
      ipm have [hbyte, hback] consuming hrem by ptsTo_byte_ro idx hidx
      v5_ipm_do prog_steps_block
      ipm have hrem from hyp hback with [hyp hbyte]
      v5_ipm_do split
      · rename_i hbr
        have hnl : rem[idx]'hidx = 0x0a#8 := by
          simp only [beq_iff_eq] at hbr
          exact (zext32_eq_0a_iff _).mp hbr
        v5_ipm_do prog_steps_block
        have hsplit := splitOnByte_of_first_sep hidx hnl hno
        have hrem_len :
            ~~~(BitVec.ofNat 64 idx) + BitVec.ofNat 64 rem.length =
              BitVec.ofNat 64 (rem.drop (idx + 1)).length := by
          rw [List.length_drop, not_add_ofNat_eq_sub hidx hlt64]
        have hptr1 : remPtr + BitVec.ofNat 64 idx + 1#64 = remPtr + BitVec.ofNat 64 (idx + 1) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [hrem_len, hptr1]
        ipm exit
        exact Entails.trans (by sep_perm)
          (hk (BitVec.ofNat 64 idx) 0#64 _ (remPtr + BitVec.ofNat 64 (idx + 1))
            (Or.inl ⟨idx, hidx, hsplit, rfl, rfl, rfl, rfl⟩))
      · rename_i hbr
        have hne : rem[idx]'hidx ≠ 0x0a#8 := by
          intro heq; simp [heq] at hbr
        have hno' : ∀ j (hj : j < idx + 1), rem[j]'(by omega) ≠ 0x0a#8 := by
          intro j hj
          by_cases hje : j = idx
          · subst hje; exact hne
          · exact hno j (by omega)
        have hidx1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
          rw [← BitVec.ofNat_add]
        v5_ipm_do prog_steps_block
        v5_ipm_do split
        · rename_i hne_end
          have hlt_next : idx + 1 < rem.length := by
            apply Classical.byContradiction; intro hge
            have heq : idx + 1 = rem.length := by omega
            simp [hidx1, heq] at hne_end
          rw [hidx1]
          ipm exit
          exact Entails.trans (by sep_perm)
            (rm_prescan_byte_loop_wp
              (bc := { prog, ext, cfg, onExit, fn := rmFnDead, ab, post, tailPost })
              rfl hbnd hlt64 fuel (idx + 1) (by omega) hlt_next hno' hk)
        · rename_i hne_end
          have heq_len : idx + 1 = rem.length := by
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne_end
            have ht := congrArg BitVec.toNat (by simpa [hidx1] using hne_end :
              BitVec.ofNat 64 rem.length = BitVec.ofNat 64 (idx + 1))
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
            omega
          have hsplit : Pure.splitOnByte 0x0a#8 rem = [rem] :=
            splitOnByte_of_no_sep fun j hj => hno' j (by omega)
          v5_ipm_do prog_steps_block
          ipm exit
          exact Entails.trans (by sep_perm)
            (hk (BitVec.ofNat 64 rem.length) 1#64 _ _ (Or.inr ⟨hsplit, rfl, rfl⟩))

/-- Outer pre-scan loop (`B12` → `B19` on pass, `B52` on fail). -/
private theorem rm_prescan_loop_wp {bc : MidBlockCtx arm64V4Arch .erased}
    (hfn : bc.fn = rmFnDead)
    {dq : Dfrac} {fp origPtr origBodyLen : BitVec 64} :
    ∀ (fuel : Nat) (rem : List (BitVec 8)) (remPtr : BitVec 64) (R : SepProp),
      rem.length < fuel →
      remPtr.toNat + rem.length ≤ 2 ^ 64 →
      rem.length < 2 ^ 64 →
      (((Pure.splitOnByte 0x0a#8 rem).any (fun l => decide (l.length > 4096))) = false →
        (ptsTo remPtr dq rem ∗ R) ⊢
          bc.wpBlk 19 [.int .w64 fp, .int .w64 origPtr, .int .w64 origBodyLen]) →
      (((Pure.splitOnByte 0x0a#8 rem).any (fun l => decide (l.length > 4096))) = true →
        (ptsTo remPtr dq rem ∗ R) ⊢
          bc.wpBlk 52 [.int .w64 fp]) →
      (ptsTo remPtr dq rem ∗ R) ⊢
        bc.wpBlk 12
          [.int .w64 fp, .int .w64 (BitVec.ofNat 64 rem.length), .int .w64 origPtr,
           .int .w64 remPtr, .int .w64 0#64, .int .w64 origBodyLen]
  | 0, _, _, _, hfuel, _, _, _, _ => by exfalso; omega
  | fuel + 1, rem, remPtr, R, hfuel, hbnd, hlt64, hpass, hfail => by
      rcases bc with ⟨prog, ext, cfg, onExit, fn, ab, post, tailPost⟩
      dsimp only at hfn; subst hfn
      ipm enter as [hrem, hR]
      v5_ipm_do prog_steps_block
      v5_ipm_do prog_steps_block
      v5_ipm_do split
      · rename_i hempty
        have hlen0 : rem.length = 0 := by
          have ht := congrArg BitVec.toNat (beq_iff_eq.mp hempty)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at ht; exact ht
        rcases List.eq_nil_of_length_eq_zero hlen0 with rfl
        v5_ipm_do prog_steps_block
        v5_ipm_do prog_steps_block
        v5_ipm_do prog_steps_block
        ipm goal apply by hpass (by decide)
        ipm frame!
      · rename_i hempty
        have hpos : 0 < rem.length := by
          apply Classical.byContradiction; intro hle0
          have hz : rem.length = 0 := by omega
          simp [hz] at hempty
        have hbl := rm_prescan_byte_loop_wp
          (bc := { prog, ext, cfg, onExit, fn := rmFnDead, ab, post, tailPost })
          rfl (dq := dq) (fp := fp) (origPtr := origPtr) (origBodyLen := origBodyLen) (R := R)
          hbnd hlt64 rem.length 0 (by omega) hpos (fun _ hj => by omega)
          (fun lineLen done nextRemLen nextRemPtr hres => by
            rcases hres with ⟨k, hk_lt, hsplit, rfl, rfl, rfl, rfl⟩ | ⟨hsplit, rfl, rfl⟩
            · ipm enter as [hrem, hR]
              v5_ipm_do prog_steps_block
              v5_ipm_do split
              · rename_i hhi
                have hk_gt : 4096 < k := by
                  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hhi
                  omega
                have hany_true :
                    ((Pure.splitOnByte 0x0a#8 rem).any (fun l => decide (l.length > 4096))) = true := by
                  rw [hsplit, List.any_cons, List.length_take_of_le (Nat.le_of_lt hk_lt)]
                  simp [hk_gt]
                ipm goal apply by hfail hany_true; ipm frame!
              · rename_i hhi
                have hk_le : k ≤ 4096 := by
                  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hhi
                  omega
                have hany_rec :
                    ((Pure.splitOnByte 0x0a#8 rem).any (fun l => decide (l.length > 4096))) =
                      ((Pure.splitOnByte 0x0a#8 (rem.drop (k + 1))).any (fun l => decide (l.length > 4096))) := by
                  rw [hsplit, List.any_cons, List.length_take_of_le (Nat.le_of_lt hk_lt)]
                  simp [show ¬ (4096 < k) by omega]
                have hpts_split : ptsTo remPtr dq rem =
                    (ptsTo remPtr dq (rem.take (k + 1)) ∗
                      ptsTo (remPtr + BitVec.ofNat 64 (k + 1)) dq (rem.drop (k + 1))) := by
                  have htake_len : (rem.take (k + 1)).length = k + 1 :=
                    List.length_take_of_le (Nat.succ_le_of_lt hk_lt)
                  conv => lhs; rw [← List.take_append_drop (k + 1) rem]
                  rw [ptsTo_append (by rw [htake_len, List.length_drop]; omega), htake_len]
                have hbnd_drop :
                    (remPtr + BitVec.ofNat 64 (k + 1)).toNat + (rem.drop (k + 1)).length ≤ 2 ^ 64 := by
                  rw [List.length_drop]
                  by_cases hlt_w : remPtr.toNat + (k + 1) < 2 ^ 64
                  · rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64),
                      Nat.mod_eq_of_lt hlt_w]; omega
                  · have hzero : rem.length - (k + 1) = 0 := by omega
                    rw [hzero]; have := (remPtr + BitVec.ofNat 64 (k + 1)).isLt; omega
                rw [hpts_split]
                ipm have [hpfx, hdrop] from hyp hrem
                ipm goal apply by rm_prescan_loop_wp rfl (dq := dq) (fp := fp)
                  (origPtr := origPtr) (origBodyLen := origBodyLen)
                  fuel (rem.drop (k + 1))
                  (remPtr + BitVec.ofNat 64 (k + 1)) (ptsTo remPtr dq (rem.take (k + 1)) ∗ R)
                  (by rw [List.length_drop]; omega) hbnd_drop (by rw [List.length_drop]; omega)
                  (fun hf => by
                    ipm enter as [hdrop', [hpfx', hR']]
                    ipm goal apply by hpass (by rw [hany_rec]; exact hf)
                    rw [hpts_split]; ipm frame!)
                  (fun ht => by
                    ipm enter as [hdrop', [hpfx', hR']]
                    ipm goal apply by hfail (by rw [hany_rec]; exact ht)
                    rw [hpts_split]; ipm frame!)
                ipm frame!
            · ipm enter as [hrem, hR]
              v5_ipm_do prog_steps_block
              v5_ipm_do split
              · rename_i hhi
                have hk_gt : 4096 < rem.length := by
                  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt hlt64] at hhi
                  omega
                have hany_true :
                    ((Pure.splitOnByte 0x0a#8 rem).any (fun l => decide (l.length > 4096))) = true := by
                  rw [hsplit, List.any_cons, List.any_nil]; simp [hk_gt]
                ipm goal apply by hfail hany_true; ipm frame!
              · rename_i hhi
                have hk_le : rem.length ≤ 4096 := by
                  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt hlt64] at hhi
                  omega
                have hany_false :
                    ((Pure.splitOnByte 0x0a#8 rem).any (fun l => decide (l.length > 4096))) = false := by
                  rw [hsplit, List.any_cons, List.any_nil]; simp [show ¬ (4096 < rem.length) by omega]
                v5_ipm_do prog_steps_block
                ipm goal apply by hpass hany_false; ipm frame!)
        ipm goal apply by hbl
        ipm frame!

/-- Inner byte scan (`B23` → `B28`) of the command loop. -/
private theorem rm_cmd_byte_loop_wp {bc : MidBlockCtx arm64V4Arch .erased}
    (hfn : bc.fn = rmFnDead)
    {dq : Dfrac} {rem : List (BitVec 8)}
    {fp invMsg remPtr noneLit stderrInst tmpPtr : BitVec 64}
    (hbnd : remPtr.toNat + rem.length ≤ 2 ^ 64) (hlt64 : rem.length < 2 ^ 64)
    {R : SepProp} :
    ∀ (fuel idx : Nat),
      rem.length - idx ≤ fuel →
      (hidx : idx < rem.length) →
      (∀ j (hj : j < idx), rem[j]'(Nat.lt_trans hj hidx) ≠ 0x0a#8) →
      (∀ (lineLen nextPtr done nextLen : BitVec 64),
        ((∃ k : Nat, k < rem.length ∧
            Pure.splitOnByte 0x0a#8 rem =
              rem.take k :: Pure.splitOnByte 0x0a#8 (rem.drop (k + 1)) ∧
            lineLen = BitVec.ofNat 64 k ∧ done = 0#64 ∧
            nextPtr = remPtr + BitVec.ofNat 64 (k + 1) ∧
            nextLen = BitVec.ofNat 64 (rem.drop (k + 1)).length) ∨
          (Pure.splitOnByte 0x0a#8 rem = [rem] ∧
            lineLen = BitVec.ofNat 64 rem.length ∧ done = 1#64)) →
        (ptsTo remPtr dq rem ∗ R) ⊢
          bc.wpBlk 28
            [.int .w64 fp, .int .w64 lineLen, .int .w64 invMsg, .int .w64 nextLen,
             .int .w64 remPtr, .int .w64 noneLit, .int .w64 stderrInst,
             .int .w64 tmpPtr, .int .w64 3#64, .int .w64 done, .int .w64 nextPtr]) →
      (ptsTo remPtr dq rem ∗ R) ⊢
        bc.wpBlk 23
          [.int .w64 fp, .int .w64 (BitVec.ofNat 64 idx), .int .w64 invMsg,
           .int .w64 (BitVec.ofNat 64 rem.length), .int .w64 remPtr, .int .w64 noneLit,
           .int .w64 stderrInst, .int .w64 tmpPtr, .int .w64 3#64]
  | 0, idx, hfuel, hidx, _, _ => by exfalso; omega
  | fuel + 1, idx, hfuel, hidx, hno, hk => by
      rcases bc with ⟨prog, ext, cfg, onExit, fn, ab, post, tailPost⟩
      dsimp only at hfn; subst hfn
      ipm enter as [hrem, hR]
      ipm have [hbyte, hback] consuming hrem by ptsTo_byte_ro idx hidx
      v5_ipm_do prog_steps_block
      ipm have hrem from hyp hback with [hyp hbyte]
      v5_ipm_do split
      · rename_i hbr
        have hnl : rem[idx]'hidx = 0x0a#8 := by
          simp only [beq_iff_eq] at hbr
          exact (zext32_eq_0a_iff _).mp hbr
        v5_ipm_do prog_steps_block
        have hsplit := splitOnByte_of_first_sep hidx hnl hno
        have hrem_len :
            ~~~(BitVec.ofNat 64 idx) + BitVec.ofNat 64 rem.length =
              BitVec.ofNat 64 (rem.drop (idx + 1)).length := by
          rw [List.length_drop, not_add_ofNat_eq_sub hidx hlt64]
        have hptr1 : remPtr + BitVec.ofNat 64 idx + 1#64 = remPtr + BitVec.ofNat 64 (idx + 1) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [hrem_len, hptr1]
        ipm exit
        exact Entails.trans (by sep_perm)
          (hk (BitVec.ofNat 64 idx) (remPtr + BitVec.ofNat 64 (idx + 1)) 0#64 _
            (Or.inl ⟨idx, hidx, hsplit, rfl, rfl, rfl, rfl⟩))
      · rename_i hbr
        have hne : rem[idx]'hidx ≠ 0x0a#8 := by
          intro heq; simp [heq] at hbr
        have hno' : ∀ j (hj : j < idx + 1), rem[j]'(by omega) ≠ 0x0a#8 := by
          intro j hj
          by_cases hje : j = idx
          · subst hje; exact hne
          · exact hno j (by omega)
        have hidx1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
          rw [← BitVec.ofNat_add]
        v5_ipm_do prog_steps_block
        v5_ipm_do split
        · rename_i hne_end
          have hlt_next : idx + 1 < rem.length := by
            apply Classical.byContradiction; intro hge
            have heq : idx + 1 = rem.length := by omega
            simp [hidx1, heq] at hne_end
          rw [hidx1]
          ipm exit
          exact Entails.trans (by sep_perm)
            (rm_cmd_byte_loop_wp
              (bc := { prog, ext, cfg, onExit, fn := rmFnDead, ab, post, tailPost })
              rfl hbnd hlt64 fuel (idx + 1) (by omega) hlt_next hno' hk)
        · rename_i hne_end
          have heq_len : idx + 1 = rem.length := by
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne_end
            have ht := congrArg BitVec.toNat (by simpa [hidx1] using hne_end :
              BitVec.ofNat 64 rem.length = BitVec.ofNat 64 (idx + 1))
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
            omega
          have hsplit : Pure.splitOnByte 0x0a#8 rem = [rem] :=
            splitOnByte_of_no_sep fun j hj => hno' j (by omega)
          v5_ipm_do prog_steps_block
          ipm exit
          exact Entails.trans (by sep_perm)
            (hk (BitVec.ofNat 64 rem.length) remPtr 1#64 _ (Or.inr ⟨hsplit, rfl, rfl⟩))

/-- Command scanner entry (`B22` → `B28`). -/
private theorem rm_cmd_scan_wp {bc : MidBlockCtx arm64V4Arch .erased}
    (hfn : bc.fn = rmFnDead)
    {dq : Dfrac} {rem : List (BitVec 8)}
    {fp invMsg remPtr noneLit stderrInst tmpPtr : BitVec 64}
    (hbnd : remPtr.toNat + rem.length ≤ 2 ^ 64) (hlt64 : rem.length < 2 ^ 64)
    {R : SepProp}
    (hk : ∀ (lineLen nextPtr done nextLen : BitVec 64),
      ((∃ k : Nat, k < rem.length ∧
          Pure.splitOnByte 0x0a#8 rem =
            rem.take k :: Pure.splitOnByte 0x0a#8 (rem.drop (k + 1)) ∧
          lineLen = BitVec.ofNat 64 k ∧ done = 0#64 ∧
          nextPtr = remPtr + BitVec.ofNat 64 (k + 1) ∧
          nextLen = BitVec.ofNat 64 (rem.drop (k + 1)).length) ∨
        (Pure.splitOnByte 0x0a#8 rem = [rem] ∧
          lineLen = BitVec.ofNat 64 rem.length ∧ done = 1#64)) →
      (ptsTo remPtr dq rem ∗ R) ⊢
        bc.wpBlk 28
          [.int .w64 fp, .int .w64 lineLen, .int .w64 invMsg, .int .w64 nextLen,
           .int .w64 remPtr, .int .w64 noneLit, .int .w64 stderrInst,
           .int .w64 tmpPtr, .int .w64 3#64, .int .w64 done, .int .w64 nextPtr]) :
    (ptsTo remPtr dq rem ∗ R) ⊢
      bc.wpBlk 22
        [.int .w64 fp, .int .w64 invMsg, .int .w64 (BitVec.ofNat 64 rem.length),
         .int .w64 remPtr, .int .w64 noneLit, .int .w64 stderrInst,
         .int .w64 tmpPtr, .int .w64 3#64] := by
  cases bc; dsimp only at hfn; subst hfn
  ipm enter as [hrem, hR]
  v5_ipm_do prog_steps_block
  v5_ipm_do split
  · rename_i hempty
    have hlen0 : rem.length = 0 := by
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hempty)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at ht; exact ht
    rcases List.eq_nil_of_length_eq_zero hlen0 with rfl
    v5_ipm_do prog_steps_block
    ipm goal apply by hk 0#64 remPtr 1#64 0#64 (Or.inr ⟨rfl, rfl, rfl⟩)
    ipm frame!
  · rename_i hempty
    have hpos : 0 < rem.length := by
      apply Classical.byContradiction; intro hle0
      have hz : rem.length = 0 := by omega
      simp [hz] at hempty
    ipm goal apply by rm_cmd_byte_loop_wp rfl hbnd hlt64 rem.length 0 (by omega) hpos
      (fun _ hj => by omega) hk
    ipm frame!

/-! ## 4. Command Arms (`B45, B46, B20, B40, B43, B48, B44, B32, B47, B35`), Dispatch (`B28`), & Drivers (`B22, B50, B19, B8`) -/

private theorem rm_ab0_72_8 (a0 : BitVec 64) : (a0 + 72#64) + 8#64 = a0 + 80#64 := by bv_omega
private theorem rm_ab0_72_16 (a0 : BitVec 64) : (a0 + 72#64) + 16#64 = a0 + 88#64 := by bv_omega
private theorem ab0_32_16 (a0 : BitVec 64) : (a0 + 32#64) + 16#64 = a0 + 48#64 := by bv_omega
private theorem ab0_96_16 (a0 : BitVec 64) : (a0 + 96#64) + 16#64 = a0 + 112#64 := by bv_omega

private theorem ptsTo_encodeLE_w128 (p : BitVec 64) (v : BitVec 128) :
    ptsTo p .full (Val.encodeLE .w128 (.v128 v)) = ptsTo p .full (leBytes128 v) := rfl

private theorem uninit32_of_16_16 (p : BitVec 64) :
    ptsToUninit p 32 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16) :=
  ptsToUninit_add (addr := p) (m := 16) (n := 16) (by decide)

private theorem cmd_tag_8_8_to_bupd24 (a0 tag : BitVec 64) :
    (ptsToU64 (a0 + 72#64) .full tag ∗ ptsToUninit (a0 + 80#64) 8 ∗ ptsToUninit (a0 + 88#64) 8) ⊢
      |==> ptsToUninit (a0 + 72#64) 24 := by
  rw [uninit24_of_8_8_8, rm_ab0_72_8, rm_ab0_72_16]
  refine Entails.trans (sepConj_mono_left _ (ptsToU64_to_uninit (a0 + 72#64) tag)) ?_
  exact AtomSep.bupd_frame_r _ _

private theorem cmd_tag_16_to_bupd24 (a0 tag : BitVec 64) :
    (ptsToU64 (a0 + 72#64) .full tag ∗ ptsToUninit ((a0 + 72#64) + 8#64) 16) ⊢
      |==> ptsToUninit (a0 + 72#64) 24 := by
  rw [uninit24_of_8_16]
  refine Entails.trans (sepConj_mono_left _ (ptsToU64_to_uninit (a0 + 72#64) tag)) ?_
  exact AtomSep.bupd_frame_r _ _

private abbrev blk21Args (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (nextLen done nextPtr : BitVec 64) : List Val :=
  [.int .w64 (ab 0 + 128#64),
   .int .w64 (pl.atomAddr invalidCmdMsgAtom.id),
   .int .w64 nextLen,
   .int .w64 (pl.atomAddr noneLitAtom.id),
   .int .w64 (pl.atomAddr stderrInstanceDataAtom.id),
   .int .w64 (ab 0 + 96#64),
   .int .w64 3#64,
   .int .w64 done,
   .int .w64 nextPtr]

private abbrev blk45Args (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (nextLen v done nextPtr : BitVec 64) : List Val :=
  [.int .w64 (ab 0 + 128#64),
   .int .w64 (pl.atomAddr invalidCmdMsgAtom.id),
   .int .w64 nextLen,
   .int .w64 v,
   .int .w64 (pl.atomAddr noneLitAtom.id),
   .int .w64 (pl.atomAddr stderrInstanceDataAtom.id),
   .int .w64 (ab 0 + 96#64),
   .int .w64 3#64,
   .int .w64 done,
   .int .w64 nextPtr]

private abbrev blkMapArgs (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (nextLen done nextPtr : BitVec 64) : List Val :=
  [.int .w64 (ab 0 + 128#64),
   .int .w64 (pl.atomAddr invalidCmdMsgAtom.id),
   .int .w64 nextLen,
   .int .w64 (ab 0 + 32#64),
   .int .w64 (pl.atomAddr noneLitAtom.id),
   .int .w64 (pl.atomAddr stderrInstanceDataAtom.id),
   .int .w64 (ab 0 + 96#64),
   .int .w64 3#64,
   .int .w64 done,
   .int .w64 nextPtr]

private abbrev RustMainLoopRes {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (ab : AllocaId → BitVec 64)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (L : Nat) (entries : List Pure.BucketEntry) (mapM : CliMap) (sc : Bool)
    (outInit outAcc errInit errAcc : List (BitVec 8)) : SepProp :=
  U64MapOwn m.Block (ab 0 + 32#64) entries mapM ∗
  ptsToUninit (ab 0 + 64#64) 8 ∗
  (|==> ptsToUninit (ab 0 + 72#64) 24) ∗
  ptsToUninit (ab 0 + 96#64) 32 ∗
  (|==> ptsToUninit (ab 1) 8) ∗
  StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
  StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
  BssDataAtomInit stderrInstanceDataAtom pl ∗
  stderrStream (errInit ++ errAcc) ∗
  ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc

private abbrev LoopCont {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (ab : AllocaId → BitVec 64)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit : Nat)
    (L consumed : Nat) (outAcc errAcc : List (BitVec 8)) (mapM : CliMap)
    (linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8))
    (nextLen done nextPtr : BitVec 64) (R : SepProp) : Prop :=
  ∀ (entries' : List Pure.BucketEntry) (sc' : Bool),
    CliLoopPureInv L consumed entries' mapM outAcc sc' →
    (ptsTo linePtr dqLine line ∗
      RustMainLoopRes pl m ta ab tp tid dqCap dqTp dqTid dqLse lseFlag
        L entries' mapM sc' outInit outAcc errInit errAcc ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 21 (blk21Args pl ab nextLen done nextPtr)

section RmCmdArms

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {m : MallocngIface onExit pl} {ta : HashbrownTableAlloc onExit pl m}
  {tp tid : BitVec 64} {dqCap dqTp dqTid dqLse dqPanic : Dfrac} {lseFlag : BitVec 8}
  {origStdin outInit errInit : List (BitVec 8)} {physInit slotsInit : Nat}
  {ab : Nat → BitVec 64}

/-- Shared `print_u64` tail (`B45` → `B21`), used by `get` (`Some`) and `len`. -/
private theorem rm_print_u64_wp
    {net live cnt : Nat} {sc : Bool} {outPre : List (BitVec 8)}
    {v nextLen done nextPtr : BitVec 64} {R : SepProp}
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hk : (StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m false (outPre ++ (formatDecimalNat v.toNat ++ bytesOfString "\n")) ∗
        ta.Pool net live cnt false ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 21 (blk21Args pl ab nextLen done nextPtr)) :
    (StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc outPre ∗
      ta.Pool net live cnt sc ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 45 (blk45Args pl ab nextLen v done nextPtr) := by
  ipm enter as [henv, houtOwn, hpool, hR]
  v5_ipm_do prog_steps_block
  have hCallPrint :
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 16 3
        (rmPrintU64Spec pl m ta tp tid dqCap dqTp dqTid dqLse lseFlag v net live cnt sc outPre) :=
    ⟨rfl, v, net, live, cnt, sc, outPre, rfl⟩
  v5_ipm_do (prog_ext_call! hCallPrint => _)
  v5_ipm_do (prog_steps_block 1)
  ipm goal apply by hk
  ipm frame!

/-- `insert k v` arm (`B46` → `B21`). -/
private theorem rm_cmd_insert_wp
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {k v nextLen done nextPtr : BitVec 64} {R : SepProp}
    (hcmd : Pure.parseCliCommand line = some (.insert k v))
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hcons : consumed ≤ L) (hmax : L ≤ HashbrownCliMaxStdin)
    (hk : ∀ entries',
      CliLoopPureInv L (consumed + (line.length + 1)) entries' (cliMapInsert k v mapM) outAcc sc →
      (U64MapOwn m.Block (ab 0 + 32#64) entries' (cliMapInsert k v mapM) ∗
        ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries') (liveTableCount entries') sc ∗
        ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 21 (blk21Args pl ab nextLen done nextPtr)) :
    (U64MapOwn m.Block (ab 0 + 32#64) entries mapM ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗
      ptsToU64 (ab 0 + 80#64) .full k ∗ ptsToU64 (ab 0 + 88#64) .full v ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 46 (blk21Args pl ab nextLen done nextPtr) := by
  ipm enter as [hmap, hpool, hkSlot, hvSlot, hR]
  ipm have pure hmapInvs borrowing hmap by u64MapOwn_invs_entails
  rcases hmapInvs with ⟨gl, items, hst, href⟩
  have hb_ok := insertBudgetOk_of_loopInv k hinv hcons hmax hst href
  v5_ipm_do prog_steps_block
  ipm update hkU consuming hkSlot by ptsToU64_to_uninit (ab 0 + 80#64) k
  ipm update hvU consuming hvSlot by ptsToU64_to_uninit (ab 0 + 88#64) v
  have hCallIns :
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 17 10
        (rmInsertSpec m ta (ab 0 + 32#64) k v entries mapM (Pure.hashbrownNetBudget L) (liveTableCost entries) sc) :=
    ⟨rfl, ab 0 + 32#64, k, v, entries, mapM, Pure.hashbrownNetBudget L, liveTableCost entries, sc, rfl⟩
  v5_ipm_do (prog_ext_call! hCallIns => (_r0, _r1))
  ipm have ⟨entries', [pure hpost, hmap', hpool']⟩ from hyp H
  rcases hpost with ⟨hdel', hlive', _⟩
  rw [Nat.sub_self, Nat.zero_add] at hlive' ⊢
  v5_ipm_do (prog_steps_block 1)
  ipm goal apply by hk entries'
    ⟨by rw [← pure_assocInsert_eq]; exact Pure.nodup_keys_assocInsert hinv.nodup, hlive',
     by rw [← pure_assocInsert_eq]; exact Pure.weightInv_step_insert hinv.weight hcmd hdel',
     hinv.sc_eq⟩
  ipm frame!

/-- `remove k` arm (`B20` → `B21`). -/
private theorem rm_cmd_remove_wp
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {k nextLen done nextPtr : BitVec 64} {R : SepProp}
    (hcmd : Pure.parseCliCommand line = some (.remove k))
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : ∀ entries', entries'.length = entries.length →
      CliLoopPureInv L (consumed + (line.length + 1)) entries' (cliMapErase k mapM) outAcc sc →
      (U64MapOwn m.Block (ab 0 + 32#64) entries' (cliMapErase k mapM) ∗
        ptsToUninit (ab 0 + 80#64) 8 ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 21 (blk21Args pl ab nextLen done nextPtr)) :
    (U64MapOwn m.Block (ab 0 + 32#64) entries mapM ∗
      ptsToU64 (ab 0 + 80#64) .full k ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 20 (blk21Args pl ab nextLen done nextPtr) := by
  ipm enter as [hmap, hkSlot, hR]
  v5_ipm_do prog_steps_block
  ipm update hkU consuming hkSlot by ptsToU64_to_uninit (ab 0 + 80#64) k
  have hCallRem :
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 8 2
        (rmRemoveSpec m (ab 0 + 32#64) k entries mapM) :=
    ⟨rfl, ab 0 + 32#64, k, entries, mapM, rfl⟩
  v5_ipm_do (prog_ext_call! hCallRem => (_r0, _r1))
  ipm have ⟨entries', [pure hpost, hmap']⟩ from hyp H
  rcases hpost with ⟨hlen', hdel', _⟩
  v5_ipm_do (prog_steps_block 1)
  ipm goal apply by hk entries' hlen'
    ⟨by rw [← pure_assocErase_eq]; exact Pure.nodup_keys_assocErase hinv.nodup,
     by rw [liveTableCost_of_length_eq hlen']; exact hinv.live,
     by rw [← pure_assocErase_eq]; rw [← pure_assocLookup_eq] at hdel'
        exact Pure.weightInv_step_remove hinv.nodup hinv.weight hcmd hdel',
     hinv.sc_eq⟩
  ipm frame!

/-- `get k` arm (`B40` → `B49` or `B41` → `B45` → `B21`). -/
private theorem rm_cmd_get_wp
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {k nextLen done nextPtr : BitVec 64} {R : SepProp}
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : CliLoopPureInv L (consumed + (line.length + 1)) entries mapM
        (outAcc ++ Pure.formatGetOut (Pure.assocLookup k mapM)) false →
      (U64MapOwn m.Block (ab 0 + 32#64) entries mapM ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m false (outInit ++ (outAcc ++ Pure.formatGetOut (Pure.assocLookup k mapM))) ∗
        ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) false ∗
        ptsToUninit (ab 0 + 80#64) 8 ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 21 (blk21Args pl ab nextLen done nextPtr)) :
    (U64MapOwn m.Block (ab 0 + 32#64) entries mapM ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗
      ptsToU64 (ab 0 + 80#64) .full k ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 40 (blk21Args pl ab nextLen done nextPtr) := by
  ipm enter as [hmap, henv, houtOwn, hpool, hkSlot, hR]
  v5_ipm_do prog_steps_block
  ipm update hkU consuming hkSlot by ptsToU64_to_uninit (ab 0 + 80#64) k
  have hCallGet :
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 13 2
        (rmGetSpec m (ab 0 + 32#64) k entries mapM) :=
    ⟨rfl, ab 0 + 32#64, k, entries, mapM, rfl⟩
  v5_ipm_do (prog_ext_call! hCallGet => (r0, r1))
  ipm have pure hget from hyp H
  cases hlk : cliMapLookup k mapM with
  | none =>
    rw [hlk] at hget
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hget
    subst hget
    v5_ipm_do prog_steps_block
    v5_ipm_do prog_steps_block
    have hnone_len : (11#64 : BitVec 64) = BitVec.ofNat 64 (2 * (bytesOfString "none\n").length + 1) := by decide
    have hCallNone :
        (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 21 12
          (rmPrintNoneSpec pl m ta tp tid dqCap dqTp dqTid dqLse lseFlag
            (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc (outInit ++ outAcc)) :=
      ⟨rfl, Pure.hashbrownNetBudget L, liveTableCost entries, liveTableCount entries, sc, outInit ++ outAcc, rfl⟩
    v5_ipm_do (prog_ext_call! hCallNone => _)
    v5_ipm_do (prog_steps_block 1)
    have hout_eq : outAcc ++ Pure.formatGetOut (Pure.assocLookup k mapM) =
        outAcc ++ bytesOfString "none\n" := by rw [pure_assocLookup_eq, hlk]; rfl
    ipm goal apply by hk ⟨hinv.nodup, hinv.live,
      Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length,
      by rw [hout_eq]; exact (isEmpty_append_nonempty none_lit_ne_nil).symm⟩
    rw [hout_eq, List.append_assoc]
    ipm frame!
  | some v =>
    rw [hlk] at hget
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hget
    rcases hget with ⟨hr0, hr1⟩
    subst hr0
    rw [hr1]
    v5_ipm_do (prog_steps_block 8)
    v5_ipm_do (prog_steps_block 3)
    have hout_eq : outAcc ++ Pure.formatGetOut (Pure.assocLookup k mapM) =
        outAcc ++ (formatDecimalNat v.toNat ++ bytesOfString "\n") := by
      rw [pure_assocLookup_eq, hlk]; rfl
    ipm goal apply by rm_print_u64_wp
      (m := m) (ta := ta) (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid)
      (dqLse := dqLse) (dqPanic := dqPanic) (lseFlag := lseFlag)
      (origStdin := origStdin) (outInit := outInit) (errInit := errInit)
      (physInit := physInit) (slotsInit := slotsInit) (ab := ab)
      (net := Pure.hashbrownNetBudget L) (live := liveTableCost entries) (cnt := liveTableCount entries)
      (sc := sc) (outPre := outInit ++ outAcc) (v := v) (nextLen := nextLen) (done := done) (nextPtr := nextPtr)
      (R := U64MapOwn m.Block (ab 0 + 32#64) entries mapM ∗ ptsToUninit (ab 0 + 80#64) 8 ∗ R)
      hstdout_invs (by
        ipm enter as [he, ho, hp, [hm, hku, hR']]
        ipm goal apply by hk ⟨hinv.nodup, hinv.live,
          Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length,
          by rw [hout_eq]; exact (isEmpty_append_nonempty (formatDecimal_nl_ne_nil v.toNat)).symm⟩
        rw [hout_eq, List.append_assoc]
        ipm frame!)
    ipm frame!

/-- `contains k` arm (`B43` → `B21`). -/
private theorem rm_cmd_contains_wp
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {k nextLen done nextPtr : BitVec 64} {R : SepProp}
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : CliLoopPureInv L (consumed + (line.length + 1)) entries mapM
        (outAcc ++ Pure.formatBoolOut (Pure.assocLookup k mapM).isSome) false →
      (U64MapOwn m.Block (ab 0 + 32#64) entries mapM ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m false (outInit ++ (outAcc ++ Pure.formatBoolOut (Pure.assocLookup k mapM).isSome)) ∗
        ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) false ∗
        ptsToUninit (ab 0 + 80#64) 8 ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 21 (blk21Args pl ab nextLen done nextPtr)) :
    (U64MapOwn m.Block (ab 0 + 32#64) entries mapM ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗
      ptsToU64 (ab 0 + 80#64) .full k ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 43 (blk21Args pl ab nextLen done nextPtr) := by
  ipm enter as [hmap, henv, houtOwn, hpool, hkSlot, hR]
  v5_ipm_do prog_steps_block
  ipm update hkU consuming hkSlot by ptsToU64_to_uninit (ab 0 + 80#64) k
  have hCallCont :
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 14 9
        (rmContainsSpec m (ab 0 + 32#64) k entries mapM) :=
    ⟨rfl, ab 0 + 32#64, k, entries, mapM, rfl⟩
  v5_ipm_do (prog_ext_call! hCallCont => r0)
  ipm have pure hr0 from hyp H
  simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hr0
  have hCallBool :
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 11 3
        (rmPrintBoolSpec pl m ta tp tid dqCap dqTp dqTid dqLse lseFlag (cliMapLookup k mapM).isSome
          (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc (outInit ++ outAcc)) :=
    ⟨rfl, (cliMapLookup k mapM).isSome, Pure.hashbrownNetBudget L, liveTableCost entries,
      liveTableCount entries, sc, outInit ++ outAcc, rfl⟩
  v5_ipm_do (prog_ext_call! hCallBool => _)
  v5_ipm_do (prog_steps_block 1)
  ipm goal apply by hk ⟨hinv.nodup, hinv.live,
    Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length,
    (isEmpty_append_nonempty (formatBoolOut_ne_nil _)).symm⟩
  rw [pure_assocLookup_eq, List.append_assoc]
  ipm frame!

/-- `with_capacity cap` arm (`B48` → `B21`). -/
private theorem rm_cmd_with_cap_wp
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {cap nextLen done nextPtr : BitVec 64} {R : SepProp}
    (hab_invs : RustMainAllocaInvs ab)
    (hcmd : Pure.parseCliCommand line = some (.withCapacity cap))
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : ∀ entries', CliLoopPureInv L (consumed + (line.length + 1)) entries' [] outAcc sc →
      (U64MapOwn m.Block (ab 0 + 32#64) entries' [] ∗
        ptsToUninit (ab 0 + 96#64) 32 ∗
        ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries') (liveTableCount entries') sc ∗
        ptsToUninit (ab 0 + 80#64) 8 ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 21 (blk21Args pl ab nextLen done nextPtr)) :
    (U64MapOwn m.Block (ab 0 + 32#64) entries mapM ∗
      ptsToUninit (ab 0 + 96#64) 32 ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗
      ptsToU64 (ab 0 + 80#64) .full cap ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 48 (blk21Args pl ab nextLen done nextPtr) := by
  have hcap_le := parseCliCommand_withCapacity_le hcmd
  have hnew_live :
      liveTableCost (List.replicate (Pure.capacityToBuckets cap.toNat) Pure.BucketEntry.empty) ≤
        Pure.hashbrownNetBudget L := by
    rw [liveTableCost_eq_pure]; exact Pure.withCapacity_cost_le_netBudget hcap_le L
  ipm enter as [hmap, h96, hpool, hcapSlot, hR]
  ipm have ⟨h, [pure hinvMap, hq0, hq1, hback]⟩ consuming hmap by u64MapOwn_open_hdrQ
  rcases hinvMap with ⟨hst, href⟩
  rw [uninit32_of_16_16 (ab 0 + 96#64), ab0_32_16, ab0_96_16]
  ipm have [h96_0, h96_1] from hyp h96
  v5_ipm_do prog_steps_block
  rw [ptsTo_encodeLE_w128, ptsTo_encodeLE_w128]
  ipm update h32u consuming [hq0, hq1] by hdrQ_to_uninit_off (ab 0) 32 (rawMapHdrQ0 h) (rawMapHdrQ1 h)
  ipm update hcapU consuming hcapSlot by ptsToU64_to_uninit (ab 0 + 80#64) cap
  let d : RmDropIdx :=
    { base := ab 0, off := 96, h := h, entries := entries, mapM := mapM,
      net := Pure.hashbrownNetBudget L, live := liveTableCost entries, sc := sc,
      hne := hab_invs.tmp_ne, hal := hab_invs.tmp_al8, hbnd := hab_invs.tmp_bnd,
      hst := hst, href := href }
  have hlive_refl : liveTableCost d.entries ≤ d.live := Nat.le_refl _
  have hlive_le : d.live ≤ d.net := hinv.live
  have hCallDrop :
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 19 3
        (rmDropSpec m ta d) :=
    ⟨rfl, d, rfl⟩
  v5_ipm_do (prog_ext_call! hCallDrop => _)
  rw [Nat.sub_self]
  v5_ipm_do prog_steps_block
  have htmp_ne := hab_invs.tmp_ne
  have htmp_al8 := hab_invs.tmp_al8
  have htmp_bnd := hab_invs.tmp_bnd
  have hnew_live0 :
      0 + liveTableCost (List.replicate (Pure.capacityToBuckets cap.toNat) Pure.BucketEntry.empty) ≤
        Pure.hashbrownNetBudget L := by rw [Nat.zero_add]; exact hnew_live
  have hCallWc :
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 20 11
        (rmWithCapSpec m ta (ab 0 + 96#64) cap (Pure.hashbrownNetBudget L) 0 sc) :=
    ⟨rfl, ab 0 + 96#64, cap, Pure.hashbrownNetBudget L, 0, sc, rfl⟩
  v5_ipm_do (prog_ext_call! hCallWc => _)
  rw [Nat.zero_add]
  ipm have ⟨h', [pure hinvMap', hq0', hq1', hback']⟩ consuming H by u64MapOwn_open_hdrQ
  rcases hinvMap' with ⟨hst', href'⟩
  rw [uninit32_of_16_16 (ab 0 + 32#64), ab0_32_16, ab0_96_16]
  ipm have [h32_0, h32_1] from hyp h32u
  v5_ipm_do (prog_steps_block 7)
  ipm update h96u' consuming [hq0', hq1'] by hdrQ_to_uninit_off (ab 0) 96 (rawMapHdrQ0 h') (rawMapHdrQ1 h')
  v5_ipm_do (prog_steps_block 5)
  rw [ptsTo_encodeLE_w128, ptsTo_encodeLE_w128]
  ipm goal apply by hk _ ⟨List.nodup_nil, hnew_live,
    by rw [Pure.countP_isDeleted_replicate_empty]; exact Pure.weightInv_step_withCapacity consumed line.length,
    hinv.sc_eq⟩
  ipm frame
  ipm goal apply by pack_u64MapOwn_hdrQ_off (block := m.Block) (off := 32) h'
    hab_invs.map_ne hab_invs.map_al8 hab_invs.map_bnd hst' href'
  ipm frame!

/-- `len` arm (`B44` → `B45` → `B21`). -/
private theorem rm_cmd_len_wp
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {nextLen done nextPtr : BitVec 64} {R : SepProp}
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hcons : consumed ≤ L) (hmax : L ≤ HashbrownCliMaxStdin)
    (hk : CliLoopPureInv L (consumed + (line.length + 1)) entries mapM
        (outAcc ++ formatDecimalNat mapM.length ++ bytesOfString "\n") false →
      (U64MapOwn m.Block (ab 0 + 32#64) entries mapM ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m false (outInit ++ (outAcc ++ formatDecimalNat mapM.length ++ bytesOfString "\n")) ∗
        ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) false ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 21 (blk21Args pl ab nextLen done nextPtr)) :
    (U64MapOwn m.Block (ab 0 + 32#64) entries mapM ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 44 (blkMapArgs pl ab nextLen done nextPtr) := by
  ipm enter as [hmap, henv, houtOwn, hpool, hR]
  v5_ipm_do prog_steps_block
  have hCallLen :
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 15 7
        (rmLenSpec m (ab 0 + 32#64) entries mapM) :=
    ⟨rfl, ab 0 + 32#64, entries, mapM, rfl⟩
  v5_ipm_do (prog_ext_call! hCallLen => r0)
  ipm have pure hr0 from hyp H
  simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hr0
  subst hr0
  v5_ipm_do (prog_steps_block 1)
  have hout_eq : outAcc ++ formatDecimalNat mapM.length ++ bytesOfString "\n" =
      outAcc ++ (formatDecimalNat (BitVec.ofNat 64 mapM.length).toNat ++ bytesOfString "\n") := by
    rw [map_length_toNat_of_inv hinv hcons hmax, List.append_assoc]
  ipm goal apply by rm_print_u64_wp
    (net := Pure.hashbrownNetBudget L) (live := liveTableCost entries) (cnt := liveTableCount entries)
    (sc := sc) (outPre := outInit ++ outAcc) (v := BitVec.ofNat 64 mapM.length)
    (nextLen := nextLen) (done := done) (nextPtr := nextPtr)
    (R := U64MapOwn m.Block (ab 0 + 32#64) entries mapM ∗ R)
    hstdout_invs (by
      ipm enter as [he, ho, hp, [hm, hR']]
      ipm goal apply by hk ⟨hinv.nodup, hinv.live,
        Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length,
        by rw [hout_eq]; exact (isEmpty_append_nonempty (formatDecimal_nl_ne_nil _)).symm⟩
      rw [hout_eq, List.append_assoc]
      ipm frame!)
  ipm frame!

/-- `is_empty` arm (`B32` → `B21`). -/
private theorem rm_cmd_is_empty_wp
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {nextLen done nextPtr : BitVec 64} {R : SepProp}
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : CliLoopPureInv L (consumed + (line.length + 1)) entries mapM
        (outAcc ++ Pure.formatBoolOut mapM.isEmpty) false →
      (U64MapOwn m.Block (ab 0 + 32#64) entries mapM ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m false (outInit ++ (outAcc ++ Pure.formatBoolOut mapM.isEmpty)) ∗
        ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) false ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 21 (blk21Args pl ab nextLen done nextPtr)) :
    (U64MapOwn m.Block (ab 0 + 32#64) entries mapM ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
      ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 32 (blkMapArgs pl ab nextLen done nextPtr) := by
  ipm enter as [hmap, henv, houtOwn, hpool, hR]
  v5_ipm_do prog_steps_block
  have hCallEmp :
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 10 7
        (rmIsEmptySpec m (ab 0 + 32#64) entries mapM) :=
    ⟨rfl, ab 0 + 32#64, entries, mapM, rfl⟩
  v5_ipm_do (prog_ext_call! hCallEmp => r0)
  ipm have pure hr0 from hyp H
  simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hr0
  have hCallBool :
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 11 3
        (rmPrintBoolSpec pl m ta tp tid dqCap dqTp dqTid dqLse lseFlag mapM.isEmpty
          (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc (outInit ++ outAcc)) :=
    ⟨rfl, mapM.isEmpty, Pure.hashbrownNetBudget L, liveTableCost entries,
      liveTableCount entries, sc, outInit ++ outAcc, rfl⟩
  v5_ipm_do (prog_ext_call! hCallBool => _)
  v5_ipm_do (prog_steps_block 1)
  ipm goal apply by hk ⟨hinv.nodup, hinv.live,
    Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length,
    (isEmpty_append_nonempty (formatBoolOut_ne_nil _)).symm⟩
  rw [List.append_assoc]
  ipm frame!

/-- `clear` arm (`B47` → `B21`). -/
private theorem rm_cmd_clear_wp
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {nextLen done nextPtr : BitVec 64} {R : SepProp}
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : ∀ entries', entries'.length = entries.length →
      CliLoopPureInv L (consumed + (line.length + 1)) entries' [] outAcc sc →
      (U64MapOwn m.Block (ab 0 + 32#64) entries' [] ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 21 (blk21Args pl ab nextLen done nextPtr)) :
    (U64MapOwn m.Block (ab 0 + 32#64) entries mapM ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 47 (blkMapArgs pl ab nextLen done nextPtr) := by
  ipm enter as [hmap, hR]
  v5_ipm_do prog_steps_block
  have hCallClr :
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 18 3
        (rmClearSpec m (ab 0 + 32#64) entries mapM) :=
    ⟨rfl, ab 0 + 32#64, entries, mapM, rfl⟩
  v5_ipm_do (prog_ext_call! hCallClr => _)
  ipm have ⟨entries', [pure hclr, hmap']⟩ from hyp H
  rcases hclr with ⟨hlen', hdel'⟩
  v5_ipm_do (prog_steps_block 1)
  ipm goal apply by hk entries' hlen' ⟨List.nodup_nil,
    by rw [liveTableCost_of_length_eq hlen']; exact hinv.live,
    Pure.weightInv_step_clear hinv.weight hdel' line.length, hinv.sc_eq⟩
  ipm frame!

/-- Invalid command arm (`B35` → `B21`). -/
private theorem rm_cmd_invalid_wp
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outAcc errAcc : List (BitVec 8)} {line : List (BitVec 8)}
    {nextLen done nextPtr : BitVec 64} {R : SepProp}
    (hstdout_invs : StdoutCliInvs pl tp tid) (hab_invs : RustMainAllocaInvs ab)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hk : CliLoopPureInv L (consumed + (line.length + 1)) entries mapM outAcc sc →
      ((|==> ptsToUninit (ab 1) 8) ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        BssDataAtomInit stderrInstanceDataAtom pl ∗
        stderrStream (errInit ++ (errAcc ++ bytesOfString "error: invalid command\n")) ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 21 (blk21Args pl ab nextLen done nextPtr)) :
    ((|==> ptsToUninit (ab 1) 8) ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      stderrStream (errInit ++ errAcc) ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 35 (blk21Args pl ab nextLen done nextPtr) := by
  ipm enter as [ha1_b, henv, herrBss, hserr, hR]
  ipm ctx unfold [StdoutCliEnv]
  ipm have [hcap_e, htp_e, htid_e, hlse_e] from hyp henv
  v5_ipm_do prog_steps_block
  rw [← hab_invs.ab1_eq]
  ipm update ha1 consuming ha1_b by Entails.rfl
  v5_ipm_do prog_steps_block
  rw [ptsTo_encodeLE_w64]
  have herr_al8 := hab_invs.err_al8
  have hCallErr :
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 12 8
        (rmStderrSpec pl tp tid dqTp dqTid dqLse lseFlag false (ab 1) (errInit ++ errAcc)) :=
    ⟨rfl, false, ab 1, errInit ++ errAcc, rfl⟩
  v5_ipm_do (prog_ext_call! hCallErr => r0)
  ipm have ha1' from hyp H
  ipm have pure hr0 from hyp H
  simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hr0
  subst hr0
  v5_ipm_do (prog_steps_block 3)
  ipm have ha1u consuming ha1' by ptsToU64_to_uninit (ab 1) (pl.atomAddr stderrInstanceDataAtom.id)
  ipm goal apply by hk ⟨hinv.nodup, hinv.live,
    Pure.weightInv_step_readonly hinv.weight (Nat.le_refl _) line.length, hinv.sc_eq⟩
  ipm ctx unfold [StdoutCliEnv]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [(by decide : invalidCmdMsgAtom.bytes = bytesOfString "error: invalid command\n"),
    List.append_assoc]
  ipm frame!

/-- Single-line `parse_command` and 9-way tag dispatch (`B28` → `B21`). -/
private theorem rm_exec_line_wp
    {L consumed : Nat} {entries : List Pure.BucketEntry} {mapM : CliMap} {sc : Bool}
    {outAcc errAcc : List (BitVec 8)}
    {linePtr : BitVec 64} {dqLine : Dfrac} {line : List (BitVec 8)}
    {nextLen done nextPtr : BitVec 64} {R : SepProp}
    (hstdout_invs : StdoutCliInvs pl tp tid) (hab_invs : RustMainAllocaInvs ab)
    (hline_ne0 : linePtr ≠ 0#64) (hline_bnd : linePtr.toNat + line.length < 2 ^ 64)
    (hinv : CliLoopPureInv L consumed entries mapM outAcc sc)
    (hcons : consumed ≤ L) (hmax : L ≤ HashbrownCliMaxStdin)
    (hk : LoopCont pl m ta ab tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag
      origStdin outInit errInit physInit slotsInit
      L (consumed + (line.length + 1))
      (Pure.evalCliStep (mapM, outAcc, errAcc) line).2.1
      (Pure.evalCliStep (mapM, outAcc, errAcc) line).2.2
      (Pure.evalCliStep (mapM, outAcc, errAcc) line).1
      linePtr dqLine line nextLen done nextPtr R) :
    (ptsTo linePtr dqLine line ∗
      RustMainLoopRes pl m ta ab tp tid dqCap dqTp dqTid dqLse lseFlag
        L entries mapM sc outInit outAcc errInit errAcc ∗ R) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 28
        [.int .w64 (ab 0 + 128#64), .int .w64 (BitVec.ofNat 64 line.length),
         .int .w64 (pl.atomAddr invalidCmdMsgAtom.id), .int .w64 nextLen,
         .int .w64 linePtr, .int .w64 (pl.atomAddr noneLitAtom.id),
         .int .w64 (pl.atomAddr stderrInstanceDataAtom.id), .int .w64 (ab 0 + 96#64),
         .int .w64 3#64, .int .w64 done, .int .w64 nextPtr] := by
  ipm enter as [hline, hloop, hR]
  ipm have [hmap, h64, h72_b, h96, ha1, henv, houtOwn, herrBss, hserr, hpool] from hyp hloop
  v5_ipm_do prog_steps_block
  ipm update h72 consuming h72_b by Entails.rfl
  have hcmd_al8 := hab_invs.cmd_al8
  have hcmd_bnd := hab_invs.cmd_bnd
  have hCallParse :
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 9 6
        (rmParseCmdSpec (ab 0 + 72#64) linePtr dqLine line) :=
    ⟨rfl, ab 0 + 72#64, linePtr, dqLine, line, rfl⟩
  v5_ipm_do (prog_ext_call! hCallParse => _)
  ipm have hcmdSlot from hyp H2
  rw [cliCmdSlotOwn_split]
  ipm have [htag, htail] from hyp hcmdSlot
  v5_ipm_do prog_steps_block
  unfold Pure.evalCliStep at hk
  v5_ipm_do split
  · rename_i h1
    v5_ipm_do prog_steps_block
    v5_ipm_do split
    · rename_i h2
      v5_ipm_do prog_steps_block
      v5_ipm_do split
      · rename_i h3
        rw [bne_iff_ne] at h3
        rcases cliCmd_of_remove h1 h2 h3 with ⟨k, hcmd⟩
        rw [hcmd] at hk ⊢; simp only [] at hk; rw [pure_assocErase_eq] at hk
        dsimp only [cliCmdTail]; rw [rm_ab0_72_8, rm_ab0_72_16]
        ipm have [hkSlot, hvSlot] from hyp htail
        ipm goal apply by rm_cmd_remove_wp (nextLen := nextLen) (done := done) (nextPtr := nextPtr)
            (R := ptsTo linePtr dqLine line ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
            ptsToU64 (ab 0 + 72#64) .full (cliCmdTag (some (.remove k))) ∗ ptsToUninit (ab 0 + 88#64) 8 ∗
            ptsToUninit (ab 0 + 96#64) 32 ∗ (|==> ptsToUninit (ab 1) 8) ∗
            StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
            StdoutCliOwn pl m sc (outInit ++ outAcc) ∗ BssDataAtomInit stderrInstanceDataAtom pl ∗
            stderrStream (errInit ++ errAcc) ∗
            ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗ R)
          hcmd hinv (fun entries' hlen' hinv' => by
            ipm enter as [hm, hkU, [hl, h64', htag', h88, h96', ha1', he', ho', hb', hs', hp', hR']]
            ipm have h72' consuming [htag', hkU, h88] by cmd_tag_8_8_to_bupd24 (ab 0) _
            ipm goal apply by hk entries' sc hinv'
            ipm ctx unfold [RustMainLoopRes]
            rw [liveTableCost_of_length_eq hlen', liveTableCount_of_length_eq hlen']
            ipm frame!)
        ipm frame!
      · rename_i h3
        rw [Bool.not_eq_true] at h3
        rcases cliCmd_of_get h1 h2 h3 with ⟨k, hcmd⟩
        rw [hcmd] at hk ⊢; simp only [] at hk
        dsimp only [cliCmdTail]; rw [rm_ab0_72_8, rm_ab0_72_16]
        ipm have [hkSlot, hvSlot] from hyp htail
        ipm goal apply by rm_cmd_get_wp (line := line) (k := k)
            (nextLen := nextLen) (done := done) (nextPtr := nextPtr)
            (R := ptsTo linePtr dqLine line ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
            ptsToU64 (ab 0 + 72#64) .full (cliCmdTag (some (.get k))) ∗ ptsToUninit (ab 0 + 88#64) 8 ∗
            ptsToUninit (ab 0 + 96#64) 32 ∗ (|==> ptsToUninit (ab 1) 8) ∗
            BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc) ∗ R)
          hstdout_invs hinv (fun hinv' => by
            ipm enter as [hm, he', ho', hp', hkU, [hl, h64', htag', h88, h96', ha1', hb', hs', hR']]
            ipm have h72' consuming [htag', hkU, h88] by cmd_tag_8_8_to_bupd24 (ab 0) _
            ipm goal apply by hk entries false hinv'
            ipm ctx unfold [RustMainLoopRes]
            ipm frame!)
        ipm frame!
    · rename_i h2
      rw [Bool.not_eq_true] at h2
      v5_ipm_do prog_steps_block
      v5_ipm_do split
      · rename_i h3
        rw [bne_iff_ne] at h3
        rcases cliCmd_of_insert h1 h2 h3 with ⟨k, v, hcmd⟩
        rw [hcmd] at hk ⊢; simp only [] at hk; rw [pure_assocInsert_eq] at hk
        dsimp only [cliCmdTail]; rw [rm_ab0_72_8, rm_ab0_72_16]
        ipm have [hkSlot, hvSlot] from hyp htail
        ipm goal apply by rm_cmd_insert_wp (nextLen := nextLen) (done := done) (nextPtr := nextPtr)
            (R := ptsTo linePtr dqLine line ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
            ptsToU64 (ab 0 + 72#64) .full (cliCmdTag (some (.insert k v))) ∗ ptsToUninit (ab 0 + 96#64) 32 ∗
            (|==> ptsToUninit (ab 1) 8) ∗ StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
            StdoutCliOwn pl m sc (outInit ++ outAcc) ∗ BssDataAtomInit stderrInstanceDataAtom pl ∗
            stderrStream (errInit ++ errAcc) ∗ R)
          hcmd hinv hcons hmax (fun entries' hinv' => by
            ipm enter as [hm, hp', hkU, hvU, [hl, h64', htag', h96', ha1', he', ho', hb', hs', hR']]
            ipm have h72' consuming [htag', hkU, hvU] by cmd_tag_8_8_to_bupd24 (ab 0) _
            ipm goal apply by hk entries' sc hinv'
            ipm ctx unfold [RustMainLoopRes]
            ipm frame!)
        ipm frame!
      · rename_i h3
        rw [Bool.not_eq_true] at h3
        have hcmd := cliCmd_of_none h1 h2 h3
        rw [hcmd] at hk ⊢; simp only [] at hk
        dsimp only [cliCmdTail]
        ipm goal apply by rm_cmd_invalid_wp (errAcc := errAcc) (line := line)
            (nextLen := nextLen) (done := done) (nextPtr := nextPtr)
            (R := ptsTo linePtr dqLine line ∗
            U64MapOwn m.Block (ab 0 + 32#64) entries mapM ∗
            ptsToUninit (ab 0 + 64#64) 8 ∗
            ptsToU64 (ab 0 + 72#64) .full (cliCmdTag none) ∗
            ptsToUninit ((ab 0 + 72#64) + 8#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 32 ∗
            StdoutCliOwn pl m sc (outInit ++ outAcc) ∗
            ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗ R)
          hstdout_invs hab_invs hinv (fun hinv' => by
            ipm enter as [ha1', he', hb', hs', [hl, hm, h64', htag', h721, h96', ho', hp', hR']]
            ipm have h72' consuming [htag', h721] by cmd_tag_16_to_bupd24 (ab 0) _
            ipm goal apply by hk entries sc hinv'
            ipm ctx unfold [RustMainLoopRes]
            ipm frame!)
        ipm frame!
  · rename_i h1
    rw [Bool.not_eq_true] at h1
    v5_ipm_do prog_steps_block
    v5_ipm_do split
    · rename_i h2
      v5_ipm_do prog_steps_block
      v5_ipm_do split
      · rename_i h3
        rw [bne_iff_ne] at h3
        rcases cliCmd_of_withCap h1 h2 h3 with ⟨cap, hcmd⟩
        rw [hcmd] at hk ⊢; simp only [] at hk
        dsimp only [cliCmdTail]; rw [rm_ab0_72_8, rm_ab0_72_16]
        ipm have [hcapSlot, hvSlot] from hyp htail
        ipm goal apply by rm_cmd_with_cap_wp (nextLen := nextLen) (done := done) (nextPtr := nextPtr)
            (R := ptsTo linePtr dqLine line ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
            ptsToU64 (ab 0 + 72#64) .full (cliCmdTag (some (.withCapacity cap))) ∗ ptsToUninit (ab 0 + 88#64) 8 ∗
            (|==> ptsToUninit (ab 1) 8) ∗ StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
            StdoutCliOwn pl m sc (outInit ++ outAcc) ∗ BssDataAtomInit stderrInstanceDataAtom pl ∗
            stderrStream (errInit ++ errAcc) ∗ R)
          hab_invs hcmd hinv (fun entries' hinv' => by
            ipm enter as [hm, h96', hp', hcapU, [hl, h64', htag', h88, ha1', he', ho', hb', hs', hR']]
            ipm have h72' consuming [htag', hcapU, h88] by cmd_tag_8_8_to_bupd24 (ab 0) _
            ipm goal apply by hk entries' sc hinv'
            ipm ctx unfold [RustMainLoopRes]
            ipm frame!)
        ipm frame!
      · rename_i h3
        rw [Bool.not_eq_true] at h3
        rcases cliCmd_of_contains h1 h2 h3 with ⟨k, hcmd⟩
        rw [hcmd] at hk ⊢; simp only [] at hk
        dsimp only [cliCmdTail]; rw [rm_ab0_72_8, rm_ab0_72_16]
        ipm have [hkSlot, hvSlot] from hyp htail
        ipm goal apply by rm_cmd_contains_wp (line := line) (k := k)
            (nextLen := nextLen) (done := done) (nextPtr := nextPtr)
            (R := ptsTo linePtr dqLine line ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
            ptsToU64 (ab 0 + 72#64) .full (cliCmdTag (some (.contains k))) ∗ ptsToUninit (ab 0 + 88#64) 8 ∗
            ptsToUninit (ab 0 + 96#64) 32 ∗ (|==> ptsToUninit (ab 1) 8) ∗
            BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc) ∗ R)
          hstdout_invs hinv (fun hinv' => by
            ipm enter as [hm, he', ho', hp', hkU, [hl, h64', htag', h88, h96', ha1', hb', hs', hR']]
            ipm have h72' consuming [htag', hkU, h88] by cmd_tag_8_8_to_bupd24 (ab 0) _
            ipm goal apply by hk entries false hinv'
            ipm ctx unfold [RustMainLoopRes]
            ipm frame!)
        ipm frame!
    · rename_i h2
      rw [Bool.not_eq_true] at h2
      v5_ipm_do prog_steps_block
      v5_ipm_do split
      · rename_i h3
        rw [beq_iff_eq] at h3
        have hcmd := cliCmd_of_len h1 h2 h3
        rw [hcmd] at hk ⊢; simp only [] at hk
        dsimp only [cliCmdTail]
        ipm goal apply by rm_cmd_len_wp (line := line)
            (nextLen := nextLen) (done := done) (nextPtr := nextPtr)
            (R := ptsTo linePtr dqLine line ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
            ptsToU64 (ab 0 + 72#64) .full (cliCmdTag (some .len)) ∗
            ptsToUninit ((ab 0 + 72#64) + 8#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 32 ∗
            (|==> ptsToUninit (ab 1) 8) ∗
            BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc) ∗ R)
          hstdout_invs hinv hcons hmax (fun hinv' => by
            ipm enter as [hm, he', ho', hp', [hl, h64', htag', h721, h96', ha1', hb', hs', hR']]
            ipm have h72' consuming [htag', h721] by cmd_tag_16_to_bupd24 (ab 0) _
            ipm goal apply by hk entries false hinv'
            ipm ctx unfold [RustMainLoopRes]
            ipm frame!)
        ipm frame!
      · rename_i h3
        rw [Bool.not_eq_true] at h3
        v5_ipm_do prog_steps_block
        v5_ipm_do split
        · rename_i h4
          rw [bne_iff_ne] at h4
          have hcmd := cliCmd_of_clear h1 h2 h3 h4
          rw [hcmd] at hk ⊢; simp only [] at hk
          dsimp only [cliCmdTail]
          ipm goal apply by rm_cmd_clear_wp (line := line)
              (nextLen := nextLen) (done := done) (nextPtr := nextPtr)
              (R := ptsTo linePtr dqLine line ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
              ptsToU64 (ab 0 + 72#64) .full (cliCmdTag (some .clear)) ∗
              ptsToUninit ((ab 0 + 72#64) + 8#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 32 ∗
              (|==> ptsToUninit (ab 1) 8) ∗
              StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
              StdoutCliOwn pl m sc (outInit ++ outAcc) ∗ BssDataAtomInit stderrInstanceDataAtom pl ∗
              stderrStream (errInit ++ errAcc) ∗
              ta.Pool (Pure.hashbrownNetBudget L) (liveTableCost entries) (liveTableCount entries) sc ∗ R)
            hinv (fun entries' hlen' hinv' => by
              ipm enter as [hm, [hl, h64', htag', h721, h96', ha1', he', ho', hb', hs', hp', hR']]
              ipm have h72' consuming [htag', h721] by cmd_tag_16_to_bupd24 (ab 0) _
              ipm goal apply by hk entries' sc hinv'
              ipm ctx unfold [RustMainLoopRes]
              rw [liveTableCost_of_length_eq hlen', liveTableCount_of_length_eq hlen']
              ipm frame!)
          ipm frame!
        · rename_i h4
          rw [Bool.not_eq_true] at h4
          have hcmd := cliCmd_of_isEmpty h1 h2 h3 h4
          rw [hcmd] at hk ⊢; simp only [] at hk
          dsimp only [cliCmdTail]
          ipm goal apply by rm_cmd_is_empty_wp (line := line)
              (nextLen := nextLen) (done := done) (nextPtr := nextPtr)
              (R := ptsTo linePtr dqLine line ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
              ptsToU64 (ab 0 + 72#64) .full (cliCmdTag (some .isEmpty)) ∗
              ptsToUninit ((ab 0 + 72#64) + 8#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 32 ∗
              (|==> ptsToUninit (ab 1) 8) ∗
              BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ errAcc) ∗ R)
            hstdout_invs hinv (fun hinv' => by
              ipm enter as [hm, he', ho', hp', [hl, h64', htag', h721, h96', ha1', hb', hs', hR']]
              ipm have h72' consuming [htag', h721] by cmd_tag_16_to_bupd24 (ab 0) _
              ipm goal apply by hk entries false hinv'
              ipm ctx unfold [RustMainLoopRes]
              ipm frame!)
          ipm frame!

/-- Full command-processing loop (`B22` → `B50`) by plain structural recursion on `fuel`. -/
private theorem rm_cmd_loop_wp
    (L : Nat) (dq : Dfrac)
    (hstdout_invs : StdoutCliInvs pl tp tid) (hab_invs : RustMainAllocaInvs ab)
    (hmax : L ≤ HashbrownCliMaxStdin) :
    ∀ (fuel : Nat) (rem : List (BitVec 8)) (remPtr : BitVec 64) (consumed : Nat)
      (entries : List Pure.BucketEntry) (mapM : CliMap) (sc : Bool)
      (outAcc errAcc : List (BitVec 8)) (R : SepProp),
      rem.length < fuel →
      remPtr ≠ 0#64 →
      remPtr.toNat + rem.length < 2 ^ 64 →
      consumed + rem.length ≤ L →
      CliLoopPureInv L consumed entries mapM outAcc sc →
      (∀ (entries_fin : List Pure.BucketEntry) (sc_fin : Bool),
        let fin := (Pure.splitOnByte 0x0a#8 rem).foldl Pure.evalCliStep (mapM, outAcc, errAcc)
        CliLoopPureInv L (consumed + (rem.length + 1)) entries_fin fin.1 fin.2.1 sc_fin →
        (ptsTo remPtr dq rem ∗
          RustMainLoopRes pl m ta ab tp tid dqCap dqTp dqTid dqLse lseFlag L
            entries_fin fin.1 sc_fin outInit fin.2.1 errInit fin.2.2 ∗ R) ⊢
          (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
            physInit slotsInit ab).wpBlk 50 [.int .w64 (ab 0 + 128#64)]) →
      (ptsTo remPtr dq rem ∗
        RustMainLoopRes pl m ta ab tp tid dqCap dqTp dqTid dqLse lseFlag L
          entries mapM sc outInit outAcc errInit errAcc ∗ R) ⊢
        (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
          physInit slotsInit ab).wpBlk 22
          [.int .w64 (ab 0 + 128#64), .int .w64 (pl.atomAddr invalidCmdMsgAtom.id),
           .int .w64 (BitVec.ofNat 64 rem.length), .int .w64 remPtr,
           .int .w64 (pl.atomAddr noneLitAtom.id), .int .w64 (pl.atomAddr stderrInstanceDataAtom.id),
           .int .w64 (ab 0 + 96#64), .int .w64 3#64]
  | 0, _, _, _, _, _, _, _, _, _, hlt, _, _, _, _, _ => by exfalso; omega
  | fuel + 1, rem, remPtr, consumed, entries, mapM, sc, outAcc, errAcc, R,
      hfuel, hrem_ne0, hrem_bnd, hcons, hinv, hk_exit => by
    ipm enter as [hrem, hloop, hR]
    have hscan := rm_cmd_scan_wp
      (bc := rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab)
      rfl (dq := dq) (rem := rem) (remPtr := remPtr)
      (fp := ab 0 + 128#64) (invMsg := pl.atomAddr invalidCmdMsgAtom.id)
      (noneLit := pl.atomAddr noneLitAtom.id) (stderrInst := pl.atomAddr stderrInstanceDataAtom.id)
      (tmpPtr := ab 0 + 96#64)
      (Nat.le_of_lt hrem_bnd) (by omega)
      (R := RustMainLoopRes pl m ta ab tp tid dqCap dqTp dqTid dqLse lseFlag L
        entries mapM sc outInit outAcc errInit errAcc ∗ R)
      (fun lineLen nextPtr done nextLen hres => by
        rcases hres with ⟨k, hk_lt, hsplit, rfl, rfl, rfl, rfl⟩ | ⟨hsplit, rfl, rfl⟩
        · have htake_len : (rem.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk_lt)
          have hdrop_len : (rem.drop (k + 1)).length = rem.length - (k + 1) := List.length_drop
          have hptr_pos : 0 < remPtr.toNat :=
            Nat.pos_of_ne_zero fun hz => hrem_ne0 (BitVec.eq_of_toNat_eq hz)
          have hptr_next_toNat : (remPtr + BitVec.ofNat 64 (k + 1)).toNat = remPtr.toNat + (k + 1) := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
          ipm enter as [hrem', [hloop', hR']]
          rw [ptsTo_focus_byte hk_lt (Nat.le_of_lt hrem_bnd)]
          ipm have [hpreLine, [hnlByte, hdropRem]] from hyp hrem'
          have hexec := rm_exec_line_wp
            (m := m) (ta := ta) (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid)
            (dqLse := dqLse) (dqPanic := dqPanic) (lseFlag := lseFlag)
            (origStdin := origStdin) (outInit := outInit) (errInit := errInit)
            (physInit := physInit) (slotsInit := slotsInit) (ab := ab)
            (outAcc := outAcc) (errAcc := errAcc)
            (line := rem.take k) (linePtr := remPtr) (dqLine := dq)
            (nextLen := BitVec.ofNat 64 (rem.drop (k + 1)).length)
            (done := 0#64) (nextPtr := remPtr + BitVec.ofNat 64 (k + 1))
            (R := ptsTo (remPtr + BitVec.ofNat 64 k) dq [rem[k]'hk_lt] ∗
              ptsTo (remPtr + BitVec.ofNat 64 (k + 1)) dq (rem.drop (k + 1)) ∗ R)
            hstdout_invs hab_invs hrem_ne0 (by rw [htake_len]; omega) hinv (by omega) hmax
            (fun entries1 sc1 hinv1 => by
              rw [htake_len] at hinv1
              ipm enter as [hpre1, hloop1, [hnl1, hdrop1, hR1]]
              v5_ipm_do prog_steps_block
              ipm goal apply by rm_cmd_loop_wp
                L dq hstdout_invs hab_invs hmax
                fuel (rem.drop (k + 1)) (remPtr + BitVec.ofNat 64 (k + 1)) (consumed + (k + 1))
                entries1 (Pure.evalCliStep (mapM, outAcc, errAcc) (rem.take k)).1 sc1
                (Pure.evalCliStep (mapM, outAcc, errAcc) (rem.take k)).2.1
                (Pure.evalCliStep (mapM, outAcc, errAcc) (rem.take k)).2.2
                (ptsTo remPtr dq (rem.take k) ∗ ptsTo (remPtr + BitVec.ofNat 64 k) dq [rem[k]'hk_lt] ∗ R)
                (by omega)
                (fun hz => by have ht := congrArg BitVec.toNat hz; rw [hptr_next_toNat, BitVec.toNat_ofNat] at ht; omega)
                (by rw [hptr_next_toNat]; omega) (by omega) hinv1
                (fun entries_fin sc_fin hinv_fin => by
                  have hcons_eq : consumed + (k + 1) + ((rem.drop (k + 1)).length + 1) =
                      consumed + (rem.length + 1) := by omega
                  rw [hcons_eq] at hinv_fin
                  ipm enter as [hdrop_f, hloop_f, [hpre_f, hnl_f, hR_f]]
                  ipm goal apply by hk_exit entries_fin sc_fin (by rw [hsplit]; exact hinv_fin)
                  rw [ptsTo_focus_byte hk_lt (Nat.le_of_lt hrem_bnd), hsplit]
                  dsimp only [List.foldl]
                  ipm frame!)
              ipm frame!)
          rw [htake_len] at hexec
          ipm goal apply by hexec
          ipm frame!
        · ipm enter as [hrem', [hloop', hR']]
          ipm goal apply by rm_exec_line_wp
            (m := m) (ta := ta) (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid)
            (dqLse := dqLse) (dqPanic := dqPanic) (lseFlag := lseFlag)
            (origStdin := origStdin) (outInit := outInit) (errInit := errInit)
            (physInit := physInit) (slotsInit := slotsInit) (ab := ab)
            (outAcc := outAcc) (errAcc := errAcc)
            (line := rem) (linePtr := remPtr) (dqLine := dq)
            (nextLen := nextLen) (done := 1#64) (nextPtr := nextPtr) (R := R)
            hstdout_invs hab_invs hrem_ne0 hrem_bnd hinv (by omega) hmax
            (fun entries1 sc1 hinv1 => by
              ipm enter as [hrem1, hloop1, hR1]
              v5_ipm_do prog_steps_block
              ipm goal apply by hk_exit entries1 sc1 (by rw [hsplit]; exact hinv1)
              rw [hsplit]; dsimp only [List.foldl]
              ipm frame!)
          ipm frame!)
    ipm goal apply by hscan
    ipm frame!

/-- Loop exit (`B50` → `B6`): drops `RawTable`, converts `ta.Pool` to `m.Heap`, and deallocates `Vec<u8>`. -/
private theorem rm_loop_exit_wp
    {outFin errFin : List (BitVec 8)}
    {consumedFin finalCap : Nat} {finalPtr : BitVec 64}
    {entriesFin : List Pure.BucketEntry} {mapFin : CliMap} {scFin : Bool}
    (hab_invs : RustMainAllocaInvs ab) (hbnd1 : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hinv : CliLoopPureInv origStdin.length consumedFin entriesFin mapFin outFin scFin)
    (hout_eq : outFin = cliFinalOut origStdin) (herr_eq : errFin = cliFinalErr origStdin)
    (hexit_eq : cliExitByte origStdin = 0#8)
    (hptr_ne : finalPtr ≠ 0#64) (hcap_pos : 0 < finalCap)
    (hle_cap : origStdin.length ≤ finalCap) (hcap_max : finalCap ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    (ptsToUninit (ab 0) 8 ∗
      RustMainLoopRes pl m ta ab tp tid dqCap dqTp dqTid dqLse lseFlag
        origStdin.length entriesFin mapFin scFin outInit outFin errInit errFin ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (ab 0 + 16#64) .full finalPtr ∗
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      m.Block finalPtr finalCap ∗
      StdinInstanceReady pl m ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream []) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 50 [.int .w64 (ab 0 + 128#64)] := by
  ipm enter as [h0u, hloop, hcap, hptr, hlen, hbuf, htail, hblk, hstdin, hpanic, hsin]
  ipm have [hmap, h64, h72_b, h96, ha1_b, henv, houtOwn, herrBss, hserr, hpool] from hyp hloop
  ipm have ⟨h, [pure hinvMap, hq0, hq1, hback]⟩ consuming hmap by u64MapOwn_open_hdrQ
  rcases hinvMap with ⟨hst, href⟩
  rw [uninit32_of_16_16 (ab 0 + 96#64), ab0_32_16, ab0_96_16]
  ipm have [h96_0, h96_1] from hyp h96
  v5_ipm_do prog_steps_block
  rw [ptsTo_encodeLE_w128, ptsTo_encodeLE_w128]
  ipm update h72 consuming h72_b by Entails.rfl
  ipm update ha1 consuming ha1_b by Entails.rfl
  ipm update h32u consuming [hq0, hq1] by hdrQ_to_uninit_off (ab 0) 32 (rawMapHdrQ0 h) (rawMapHdrQ1 h)
  let d : RmDropIdx :=
    { base := ab 0, off := 96, h := h, entries := entriesFin, mapM := mapFin,
      net := Pure.hashbrownNetBudget origStdin.length, live := liveTableCost entriesFin, sc := scFin,
      hne := hab_invs.tmp_ne, hal := hab_invs.tmp_al8, hbnd := hab_invs.tmp_bnd,
      hst := hst, href := href }
  have hlive_refl : liveTableCost d.entries ≤ d.live := Nat.le_refl _
  have hlive_le : d.live ≤ d.net := hinv.live
  have hCallDrop :
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 19 3
        (rmDropSpec m ta d) :=
    ⟨rfl, d, rfl⟩
  v5_ipm_do (prog_ext_call! hCallDrop => _)
  rw [Nat.sub_self]
  v5_ipm_do (prog_steps_block 1)
  ipm update hheap consuming H2 by pool_to_heap m ta (Pure.hashbrownNetBudget origStdin.length) scFin
  have hcap_ne0 : BitVec.ofNat 64 finalCap ≠ 0#64 := fun he => by
    have ht := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by dsimp only [Mallocng.Pure.MAX_MALLOC_REQ] at hcap_max; omega)] at ht
    omega
  v5_ipm_do prog_steps_block
  v5_ipm_do prog_branch
  have hsc_eq : scFin = cliFinalSc origStdin := by rw [hinv.sc_eq, hout_eq]; rfl
  ipm goal apply by rm_dealloc_wp hab_invs.ab0_bnd hbnd1
    (AtomSep.bupd_intro (ptsToUninit (ab 0 + 32#64) 96)) (by rw [hexit_eq]; rfl) hptr_ne hle_cap hcap_max
  rw [rm_split96_loop (ab 0), hout_eq, herr_eq, hsc_eq]
  ipm ctx unfold [RustMainExitRes]
  ipm frame!

/-- Valid-input driver (`B19` → `B22` → `B50`). -/
private theorem rm_run_valid_wp
    {bodyLen : Nat} {oldPtr finalPtr : BitVec 64} {phys1 slots1 finalCap physFinal slotsFinal : Nat}
    (hpl : RustMainPlacement pl) (hstdout_invs : StdoutCliInvs pl tp tid)
    (hab_invs : RustMainAllocaInvs ab) (hbnd1 : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hlen_max : origStdin.length ≤ HashbrownCliMaxStdin)
    (hphys_init : hashbrownMainPhysNeed origStdin.length ≤ physInit)
    (hslots_init : hashbrownMainSlotsNeed ≤ slotsInit)
    (hphys1 : phys1 = physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP)
    (hslots1 : slots1 = slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP)
    (hvec : HashbrownStdinVecResultProps oldPtr finalPtr origStdin
      phys1 slots1 finalCap physFinal slotsFinal)
    (hne : origStdin ≠ []) (hbody_le : bodyLen ≤ origStdin.length)
    (hsplit_lines : Pure.splitCliLines origStdin = Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen))
    (hany : ((Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen)).any (fun l => decide (l.length > 4096))) = false) :
    (ptsToUninit (ab 0) 8 ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (ab 0 + 16#64) .full finalPtr ∗
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsToUninit (ab 0 + 32#64) 96 ∗
      ptsToUninit (ab 1) 8 ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      StdinInstanceReady pl m ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m true outInit ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream [] ∗
      stderrStream errInit ∗
      ta.InitHeap 2 physFinal slotsFinal) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 19
        [.int .w64 (ab 0 + 128#64), .int .w64 finalPtr, .int .w64 (BitVec.ofNat 64 bodyLen)] := by
  have hlen_pos : 0 < origStdin.length := List.length_pos_iff.mpr hne
  have ⟨hle_cap, hcap_max, hbnd_cap, _, hcap_nz, hpf_lo, _, hsf_lo, _⟩ := hvec
  have hcap_pos : 0 < finalCap := by omega
  have hcap_ne0 : finalCap ≠ 0 := by omega
  have ⟨_, hptr_ne, _, hva_lim⟩ := hcap_nz hcap_ne0
  have hnb := hashbrownNetBudget_le hlen_max
  have hpa := ((phys_need_all hphys_init).2.2 hphys1 hpf_lo).1
  have hsa := ((slots_need_all hslots_init).2.2 hslots1 hsf_lo).1
  simp only [hcap_ne0, ↓reduceIte]
  ipm enter as [h0u, hcap, hptr, hlen, h96, ha1, hbuf, htail, hblk, hstdin, henv, houtOwn, herrBss, hpanic, hsin, hserr, hih]
  rw [rm_split96_loop (ab 0)]
  ipm have [h32, [h64, [h72, h96']]] from hyp h96
  v5_ipm_do prog_steps_block
  ipm update hpool consuming hih by initHeap2_to_pool m ta hnb hpa hsa
  have hmap_ne := hab_invs.map_ne
  have hmap_al8 := hab_invs.map_al8
  have hmap_bnd := hab_invs.map_bnd
  have hCallNew :
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 4 5
        (rmNewSpec m (ab 0 + 32#64)) :=
    ⟨rfl, ab 0 + 32#64, rfl⟩
  v5_ipm_do (prog_ext_call! hCallNew => _)
  v5_ipm_do (prog_steps_block 9)
  have hsym5 : (progArch arm64V4Arch .erased
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).prog
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).ext
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).cfg
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).onExit).symAddr
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).ext 5 =
      pl.atomAddr stderrInstanceDataAtom.id := hpl.sym_stderr_instance
  have hsym6 : (progArch arm64V4Arch .erased
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).prog
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).ext
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).cfg
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).onExit).symAddr
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).ext 6 =
      pl.atomAddr invalidCmdMsgAtom.id := rfl
  have hsym7 : (progArch arm64V4Arch .erased
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).prog
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).ext
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).cfg
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).onExit).symAddr
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit ab).ext 7 =
      pl.atomAddr noneLitAtom.id := rfl
  rw [hsym5, hsym6, hsym7]
  have htake_len : (origStdin.take bodyLen).length = bodyLen := List.length_take_of_le hbody_le
  have hsplit_pts : ptsTo finalPtr .full origStdin =
      (ptsTo finalPtr .full (origStdin.take bodyLen) ∗
        ptsTo (finalPtr + BitVec.ofNat 64 bodyLen) .full (origStdin.drop bodyLen)) := by
    conv => lhs; rw [← List.take_append_drop bodyLen origStdin]
    rw [ptsTo_append (by rw [htake_len, List.length_drop]; omega), htake_len]
  have hany_spec : ((splitLines origStdin).any (·.length > MaxLineLen)) = false := by
    rw [← pure_splitCliLines_eq, hsplit_lines]; exact hany
  have heval_eq : Pure.evalCliLines (Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen)) =
      evalLines (splitLines origStdin) := by
    rw [← hsplit_lines, pure_splitCliLines_eq, pure_evalCliLines_eq]
  rw [hsplit_pts]
  ipm have [hbody, hrestBuf] from hyp hbuf
  ipm have h72_b consuming h72 by AtomSep.bupd_intro (ptsToUninit (ab 0 + 72#64) 24)
  ipm have ha1_b consuming ha1 by AtomSep.bupd_intro (ptsToUninit (ab 1) 8)
  have hloop := rm_cmd_loop_wp
    (m := m) (ta := ta) (dqCap := dqCap) (dqTp := dqTp) (dqTid := dqTid)
    (dqLse := dqLse) (dqPanic := dqPanic) (lseFlag := lseFlag)
    (origStdin := origStdin) (outInit := outInit) (errInit := errInit)
    (physInit := physInit) (slotsInit := slotsInit) (ab := ab)
    origStdin.length .full hstdout_invs hab_invs hlen_max
    ((origStdin.take bodyLen).length + 1) (origStdin.take bodyLen) finalPtr 0 [] [] true [] []
    (ptsToUninit (ab 0) 8 ∗
      ptsTo (finalPtr + BitVec.ofNat 64 bodyLen) .full (origStdin.drop bodyLen) ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (ab 0 + 16#64) .full finalPtr ∗
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      m.Block finalPtr finalCap ∗
      StdinInstanceReady pl m ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream [])
    (Nat.lt_succ_self _) hptr_ne (by dsimp only [USER_VA_LIMIT] at hva_lim; omega)
    (by omega) (CliLoopPureInv_init origStdin.length)
    (fun entriesFin scFin hinv_fin => by
      ipm enter as [hbody_f, hloop_f, [h0u_f, hrest_f, hcap_f, hptr_f, hlen_f, htail_f, hblk_f, hstdin_f, hpanic_f, hsin_f]]
      ipm goal apply by rm_loop_exit_wp hab_invs hbnd1 hinv_fin
        (by simp only [cliFinalOut, hany_spec, Bool.false_eq_true, ↓reduceIte, ← heval_eq]; rfl)
        (by simp only [cliFinalErr, hany_spec, Bool.false_eq_true, ↓reduceIte, ← heval_eq]; rfl)
        (by simp only [cliExitByte, hany_spec, Bool.false_eq_true, ↓reduceIte])
        hptr_ne hcap_pos hle_cap hcap_max
      rw [hsplit_pts]
      ipm frame!)
  rw [htake_len] at hloop
  ipm goal apply by hloop
  ipm ctx unfold [RustMainLoopRes]
  have hmap_fold :
      (sepExists fun h : RawMapHdr =>
        ⌜ab 0 + 32#64 ≠ 0#64 ∧ (ab 0 + 32#64).toNat % 8 = 0 ∧ (ab 0 + 32#64).toNat + 32 ≤ 2 ^ 64 ∧
          Pure.SwissTableInv [] h.growthLeft.toNat h.items.toNat ∧ Pure.RefinesAssocMap [] []⌝ ∗
        rawMapHdrOwn (ab 0 + 32#64) .full h ∗ TableBackingOwn m.Block h []) ⊢
      U64MapOwn m.Block (ab 0 + 32#64) [] [] := Entails.rfl
  ipm have hmap consuming H by hmap_fold
  have hlc0 : liveTableCost [] = 0 := rfl
  have hcnt0 : liveTableCount [] = 0 := rfl
  rw [hlc0, hcnt0, List.append_nil, List.append_nil]
  ipm frame!

/-- Post-read driver (`B8` → `B18` on empty stdin, or `B9` → `B12` pre-scan). -/
private theorem rm_post_read_wp
    {finalPtr : BitVec 64} {phys1 slots1 finalCap physFinal slotsFinal : Nat}
    (hpl : RustMainPlacement pl) (hstdout_invs : StdoutCliInvs pl tp tid)
    (hab_invs : RustMainAllocaInvs ab) (hbnd1 : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hlen_max : origStdin.length ≤ HashbrownCliMaxStdin)
    (hphys_init : hashbrownMainPhysNeed origStdin.length ≤ physInit)
    (hslots_init : hashbrownMainSlotsNeed ≤ slotsInit)
    (hphys1 : phys1 = physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP)
    (hslots1 : slots1 = slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP)
    (hvec : HashbrownStdinVecResultProps 1#64 finalPtr origStdin
      phys1 slots1 finalCap physFinal slotsFinal) :
    (ptsToUninit (ab 0) 8 ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (ab 0 + 16#64) .full finalPtr ∗
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      (|==> ptsToUninit (ab 0 + 32#64) 96) ∗
      ptsToUninit (ab 1) 8 ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      StdinInstanceReady pl m ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m true outInit ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream [] ∗
      stderrStream errInit ∗
      ta.InitHeap 2 physFinal slotsFinal) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 8 [.int .w64 (ab 0 + 128#64)] := by
  generalize hblk_eq : (if finalCap = 0 then emp else m.Block finalPtr finalCap) = blkRes
  ipm enter as [h0u, hcap, hptr, hlen, h96_b, ha1, hbuf, htail, hblk, hstdin, henv, houtOwn, herrBss, hpanic, hsin, hserr, hih]
  v5_ipm_do (prog_steps_block 1)
  ipm update h96 consuming h96_b by Entails.rfl
  v5_ipm_do prog_steps_block
  v5_ipm_do split
  · rename_i hempty
    subst hblk_eq
    have hlen0 : origStdin.length = 0 := by
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hempty)
      rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by dsimp only [HashbrownCliMaxStdin] at hlen_max; omega)] at ht
      exact ht
    rcases List.eq_nil_of_length_eq_zero hlen0 with rfl
    v5_ipm_do prog_steps_block
    have ⟨_, _, _, _, _, hpf_lo, _, hsf_lo, _⟩ := hvec
    ipm have hheap consuming hih by initHeap_to_heap m ta (k := 2)
      ((phys_need_all hphys_init).2.2 hphys1 hpf_lo).2
      ((slots_need_all hslots_init).2.2 hslots1 hsf_lo).2
    have hsplit_nil : splitLines [] = [] := by rw [← pure_splitCliLines_eq]; rfl
    have hout_nil : cliFinalOut [] = [] := by simp [cliFinalOut, hsplit_nil, ← pure_evalCliLines_eq, Pure.evalCliLines]
    have herr_nil : cliFinalErr [] = [] := by simp [cliFinalErr, hsplit_nil, ← pure_evalCliLines_eq, Pure.evalCliLines]
    have hsc_nil : cliFinalSc [] = true := by simp [cliFinalSc, hout_nil]
    have hexit_nil : cliExitByte [] = 0#8 := by simp [cliExitByte, hsplit_nil]
    ipm goal apply by rm_epilogue_wp hab_invs.ab0_bnd hbnd1
      (AtomSep.bupd_intro (ptsToUninit (ab 0 + 32#64) 96)) (by rw [hexit_nil]; rfl) hvec
    ipm ctx unfold [RustMainExitRes]
    rw [hout_nil, herr_nil, hsc_nil, List.append_nil, List.append_nil]
    ipm frame!
  · rename_i hempty
    subst hblk_eq
    have hlen_pos : 0 < origStdin.length := by
      apply Classical.byContradiction; intro hle0
      have hz : origStdin.length = 0 := by omega
      simp [hz] at hempty
    have hne : origStdin ≠ [] := List.length_pos_iff.mp hlen_pos
    have hlt_last : origStdin.length - 1 < origStdin.length := Nat.sub_lt hlen_pos (by decide)
    let bodyLen := if origStdin[origStdin.length - 1]'hlt_last == 0x0a#8 then origStdin.length - 1 else origStdin.length
    have hbody_le : bodyLen ≤ origStdin.length := by dsimp only [bodyLen]; split <;> omega
    have hsplit_lines : Pure.splitCliLines origStdin = Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen) :=
      splitCliLines_of_nonempty hne
    have hlt64 : origStdin.length < 2 ^ 64 := by dsimp only [HashbrownCliMaxStdin] at hlen_max; omega
    have hbnd_orig : finalPtr.toNat + origStdin.length ≤ 2 ^ 64 := by
      have := hvec.1; have := hvec.2.2.1; omega
    have hsub1 : BitVec.ofNat 64 origStdin.length - 1#64 = BitVec.ofNat 64 (origStdin.length - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega))]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
        Nat.mod_eq_of_lt (show origStdin.length - 1 < 2 ^ 64 by omega)]
    v5_ipm_do prog_steps_block
    rw [hsub1]
    ipm have [hlast_byte, hlast_back] consuming hbuf by ptsTo_byte_ro (origStdin.length - 1) hlt_last
    v5_ipm_do prog_steps_block
    ipm have hbuf from hyp hlast_back with [hyp hlast_byte]
    have hbody_bv :
        (if (BitVec.zeroExtend 32 origStdin[origStdin.length - 1] == 10#32) = true
          then BitVec.ofNat 64 (origStdin.length - 1)
          else BitVec.ofNat 64 origStdin.length) = BitVec.ofNat 64 bodyLen := by
      dsimp only [bodyLen]
      by_cases hnl : origStdin[origStdin.length - 1]'hlt_last = 0x0a#8
      · simp [hnl]
      · have h32 : ¬(BitVec.zeroExtend 32 (origStdin[origStdin.length - 1]'hlt_last) = 10#32) :=
          fun heq => hnl ((zext32_eq_0a_iff _).mp heq)
        have h8 : (origStdin[origStdin.length - 1]'hlt_last == 0x0a#8) = false :=
          beq_eq_false_iff_ne.mpr hnl
        simp [beq_iff_eq, h32, h8]
    simp only [hbody_bv]
    have htake_len : (origStdin.take bodyLen).length = bodyLen := List.length_take_of_le hbody_le
    have hsplit_pts : ptsTo finalPtr .full origStdin =
        (ptsTo finalPtr .full (origStdin.take bodyLen) ∗
          ptsTo (finalPtr + BitVec.ofNat 64 bodyLen) .full (origStdin.drop bodyLen)) := by
      conv => lhs; rw [← List.take_append_drop bodyLen origStdin]
      rw [ptsTo_append (by rw [htake_len, List.length_drop]; omega), htake_len]
    rw [hsplit_pts]
    ipm have [hbody, hrestBuf] from hyp hbuf
    have hpre := rm_prescan_loop_wp
      (bc := rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab)
      rfl (dq := .full) (fp := ab 0 + 128#64)
      (origPtr := finalPtr) (origBodyLen := BitVec.ofNat 64 bodyLen)
      (bodyLen + 1) (origStdin.take bodyLen) finalPtr
      (ptsToUninit (ab 0) 8 ∗
        ptsTo (finalPtr + BitVec.ofNat 64 bodyLen) .full (origStdin.drop bodyLen) ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 finalCap) ∗
        ptsToU64 (ab 0 + 16#64) .full finalPtr ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 origStdin.length) ∗
        ptsToUninit (ab 0 + 32#64) 96 ∗
        ptsToUninit (ab 1) 8 ∗
        ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
        (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
        StdinInstanceReady pl m ∗
        StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
        StdoutCliOwn pl m true outInit ∗
        BssDataAtomInit stderrInstanceDataAtom pl ∗
        ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
        stdinStream [] ∗
        stderrStream errInit ∗
        ta.InitHeap 2 physFinal slotsFinal)
      (by rw [htake_len]; exact Nat.lt_succ_self _)
      (by rw [htake_len]; omega)
      (by rw [htake_len]; omega)
      (fun hany_f => by
        ipm enter as [hbody', [h0u', hrest', hcap', hptr', hlen', h96', ha1', htail', hblk', hstdin', henv', hout', herrBss', hpanic', hsin', hserr', hih']]
        ipm goal apply by rm_run_valid_wp hpl hstdout_invs hab_invs hbnd1 hlen_max hphys_init hslots_init
          hphys1 hslots1 hvec hne hbody_le hsplit_lines hany_f
        rw [hsplit_pts]; ipm frame!)
      (fun hany_t => by
        ipm enter as [hbody', [h0u', hrest', hcap', hptr', hlen', h96', ha1', htail', hblk', hstdin', henv', hout', herrBss', hpanic', hsin', hserr', hih']]
        ipm goal apply by rm_line_too_long_wp hpl hstdout_invs hab_invs hbnd1 hphys_init hslots_init
          hphys1 hslots1 hvec (by rw [← pure_splitCliLines_eq, hsplit_lines]; exact hany_t)
        rw [hsplit_pts]; ipm frame!)
    rw [htake_len] at hpre
    ipm goal apply by hpre
    ipm frame!

end RmCmdArms

/-! ## 5. Top-Level Entry (`B0`) & Public `AbiCallOk` Exports -/

private theorem rm_entry_split128 (a0 : BitVec 64) :
    ptsToUninit a0 128 ⊢
      ptsToUninit a0 8 ∗ ptsToUninit (a0 + 8#64) 8 ∗ ptsToUninit (a0 + 16#64) 8 ∗
        ptsToUninit (a0 + 24#64) 8 ∗ ptsToUninit (a0 + 32#64) 8 ∗ ptsToUninit (a0 + 40#64) 88 := by
  rw [← ab0_uninit128_of_8_120 a0]
  refine sepConj_mono_right (ptsToUninit a0 8) ?_
  refine Entails.trans (split120_entry_entails (a0 + 8#64)) ?_
  have h16 : (a0 + 8#64) + 8#64 = a0 + 16#64 := by rw [BitVec.add_assoc]; rfl
  have h24 : (a0 + 8#64) + 16#64 = a0 + 24#64 := by rw [BitVec.add_assoc]; rfl
  have h32 : (a0 + 8#64) + 24#64 = a0 + 32#64 := by rw [BitVec.add_assoc]; rfl
  have h40 : (a0 + 8#64) + 32#64 = a0 + 40#64 := by rw [BitVec.add_assoc]; rfl
  rw [h24, h32, h40]
  have h01 : ptsToUninit (a0 + 8#64) 16 = (ptsToUninit (a0 + 8#64) 8 ∗ ptsToUninit (a0 + 16#64) 8) := by
    rw [← h16]; exact ptsToUninit_add (addr := a0 + 8#64) (m := 8) (n := 8) (by decide)
  rw [h01]
  sep_perm

private theorem rm_entry_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ta : HashbrownTableAlloc onExit pl m}
    {tp tid : BitVec 64} {dqCap dqTp dqTid dqLse dqPanic : Dfrac} {lseFlag : BitVec 8}
    {origStdin outInit errInit : List (BitVec 8)} {physInit slotsInit : Nat}
    {ab : AllocaId → BitVec 64}
    (hpl : RustMainPlacement pl)
    (hstdin_ne : stdinInstanceAddr pl ≠ 0#64)
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hlen_max : origStdin.length ≤ HashbrownCliMaxStdin)
    (hphys_init : hashbrownMainPhysNeed origStdin.length ≤ physInit)
    (hslots_init : hashbrownMainSlotsNeed ≤ slotsInit)
    (hab_invs : RustMainAllocaInvs ab) (hbnd1 : (ab 1).toNat + 8 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 128 ∗ ptsToUninit (ab 1) 8 ∗
      RWDataAtomInit stdinInstanceAtom pl ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m true outInit ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream origStdin ∗
      stderrStream errInit ∗
      ta.InitHeap 0 physInit slotsInit) ⊢
      (rmBlkCtx pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit
        physInit slotsInit ab).wpBlk 0 [] := by
  ipm enter as [ha0, ha1, hstdinRw, henv, houtOwn, herrBss, hpanic, hsin, hserr, hih0]
  ipm have [h0u, [h8u, [h16u, [h24u, [h32u, h40u]]]]] consuming ha0 by rm_entry_split128 (ab 0)
  ipm ctx unfold [StdoutCliEnv]
  ipm have [hcap_e, htp_e, htid_e, hlse_e] from hyp henv
  v5_ipm_do prog_steps_block
  have hphys_s1 := (phys_need_all (phys1 := 0) (fin := 0) hphys_init).1
  have hslots_s1 := (slots_need_all (slots1 := 0) (fin := 0) hslots_init).1
  have hCallS1 :
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 0 1
        (rmStdinSpec pl m ta dqLse lseFlag physInit slotsInit) :=
    ⟨rfl, rfl⟩
  v5_ipm_do (prog_ext_call! hCallS1 => r0)
  ipm have hv1 from hyp H
  ipm have pure hx0_s1 from hyp H
  simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hx0_s1
  subst hx0_s1
  v5_ipm_do prog_steps_block
  have h16_s2 : ab 0 + 16#64 = (ab 0 + 8#64) + 8#64 := by bv_omega
  have h24_s2 : ab 0 + 24#64 = (ab 0 + 8#64) + 16#64 := by bv_omega
  rw [ptsTo_encodeLE_w64, ptsTo_encodeLE_w64, ptsTo_encodeLE_w64, ptsTo_encodeLE_w64,
    h16_s2, h24_s2]
  have hvec_bnd := hab_invs.vec_bnd
  have hphys_s2 := (phys_need_all (phys1 := 0) (fin := 0) hphys_init).2.1
  have hslots_s2 := (slots_need_all (slots1 := 0) (fin := 0) hslots_init).2.1
  have hCallS2 :
      (rmExt pl m ta tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin physInit slotsInit).calls 1 2
        (rmReadToEndSpec pl m ta dqLse dqPanic lseFlag origStdin physInit slotsInit (ab 0 + 32#64) (ab 0 + 8#64)) :=
    ⟨rfl, ab 0 + 32#64, ab 0 + 8#64, rfl⟩
  ipm have hframe := combine [h0u, h40u, ha1, hcap_e, htp_e, htid_e, houtOwn, herrBss, hserr]
  ipm exit
  prog_ext_call hCallS2 with
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 40#64) 88 ∗ ptsToUninit (ab 1) 8 ∗
      ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
      tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
      StdoutCliOwn pl m true outInit ∗ BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream errInit)
  · dsimp only [rmReadToEndSpec, Bridges.mkV4GprSpec, matchGprList, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    ipm enter as [_hpers, [hpre, hfr]]
    ipm goal split right [hfr]
    · ipm goal split
      · exact ⟨rfl, rfl, hvec_bnd, hlen_max, hphys_s2, hslots_s2⟩
      · ipm exit; sep_perm
    · ipm frame!
  · intro rets
    rcases rets with _ | ⟨r0v, _ | ⟨r1v, _ | _⟩⟩
    · dsimp only [rmReadToEndSpec, Bridges.mkV4GprSpec, matchGprList]
      ipm enter as [hbad, _]; ipm have pure hf from hyp hbad; exact False.elim hf
    · cases r0v with
      | int w0 r0_1 =>
        cases w0 <;> (dsimp only [rmReadToEndSpec, Bridges.mkV4GprSpec, matchGprList]; ipm enter as [hbad, _]; ipm have pure hf from hyp hbad; exact False.elim hf)
      | v128 _ | bool _ =>
        dsimp only [rmReadToEndSpec, Bridges.mkV4GprSpec, matchGprList]; ipm enter as [hbad, _]; ipm have pure hf from hyp hbad; exact False.elim hf
    · cases r0v with
      | int w0 r0_1 =>
        cases w0 with
        | w64 =>
          cases r1v with
          | int w1 r1_1 =>
            cases w1 with
            | w64 =>
              dsimp only [rmReadToEndSpec, Bridges.mkV4GprSpec, matchGprList]
              ipm enter as [hpost, [h0u, [h40u, [ha1, [hcap_e, [htp_e, [htid_e, [houtOwn, [herrBss, hserr]]]]]]]]]
              ipm have ⟨finalCap, finalPtr, physFinal, slotsFinal,
                [pure hs2, h32', hlse'', hpanic', hstdinReady', hcap', hptr', hlen', hbuf', htail', hblk', hsin', hih2]⟩ from hyp hpost
              rw [← h16_s2, ← h24_s2]
              rcases hs2 with ⟨hx0_s2, _, hvec⟩
              simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hx0_s2
              subst hx0_s2
              v5_ipm_do prog_steps_block
              have h96_upd :
                  (ptsToU64 (ab 0 + 32#64) .full (stdinInstanceAddr pl) ∗ ptsToUninit (ab 0 + 40#64) 88) ⊢
                    |==> ptsToUninit (ab 0 + 32#64) 96 := by
                rw [rm_split96_head8 (ab 0)]
                refine Entails.trans (sepConj_mono_left _ (ptsToU64_to_uninit (ab 0 + 32#64) (stdinInstanceAddr pl))) ?_
                exact AtomSep.bupd_frame_r _ _
              ipm have h96_b consuming [h32', h40u] by h96_upd
              ipm goal apply by rm_post_read_wp hpl hstdout_invs hab_invs hbnd1 hlen_max hphys_init hslots_init
                rfl rfl hvec
              ipm ctx unfold [StdoutCliEnv]
              ipm frame!
            | w8 | w16 | w32 =>
              dsimp only [rmReadToEndSpec, Bridges.mkV4GprSpec, matchGprList]; ipm enter as [hbad, _]; ipm have pure hf from hyp hbad; exact False.elim hf
          | v128 _ | bool _ =>
            dsimp only [rmReadToEndSpec, Bridges.mkV4GprSpec, matchGprList]; ipm enter as [hbad, _]; ipm have pure hf from hyp hbad; exact False.elim hf
        | w8 | w16 | w32 =>
          dsimp only [rmReadToEndSpec, Bridges.mkV4GprSpec, matchGprList]; ipm enter as [hbad, _]; ipm have pure hf from hyp hbad; exact False.elim hf
      | v128 _ | bool _ =>
        dsimp only [rmReadToEndSpec, Bridges.mkV4GprSpec, matchGprList]; ipm enter as [hbad, _]; ipm have pure hf from hyp hbad; exact False.elim hf
    · cases r0v with
      | int w0 _ =>
        cases w0 with
        | w64 =>
          cases r1v with
          | int w1 _ =>
            cases w1 <;> (dsimp only [rmReadToEndSpec, Bridges.mkV4GprSpec, matchGprList]; ipm enter as [hbad, _]; ipm have pure hf from hyp hbad; exact False.elim hf)
          | v128 _ | bool _ =>
            dsimp only [rmReadToEndSpec, Bridges.mkV4GprSpec, matchGprList]; ipm enter as [hbad, _]; ipm have pure hf from hyp hbad; exact False.elim hf
        | w8 | w16 | w32 =>
          dsimp only [rmReadToEndSpec, Bridges.mkV4GprSpec, matchGprList]; ipm enter as [hbad, _]; ipm have pure hf from hyp hbad; exact False.elim hf
      | v128 _ | bool _ =>
        dsimp only [rmReadToEndSpec, Bridges.mkV4GprSpec, matchGprList]; ipm enter as [hbad, _]; ipm have pure hf from hyp hbad; exact False.elim hf

public theorem rust_main_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m) (rs : RustStdIface onExit pl m)
    (ops : HashbrownMapOps onExit pl ctx m ta) (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac)
    (lseFlag : BitVec 8) (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit : Nat)
    (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hctx : ctx ⊢ RustMainCodeCtx pl) (hta_stdin : ctx ⊢ ta.StdinCtx) (hrs : ctx ⊢ rs.Ctx) (hlse : ctx ⊢ lseFlagGuard lseFlag) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b) :
    AbiCallOk onExit (pl.atomAddr rustMainAtom.id) ctx
      (rustMainSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit) := by
  have hcode : ctx ⊢ CodeAtomLoaded rustMainAtom pl := Entails.trans hctx (by unfold RustMainCodeCtx; sep_frame)
  have hctx_cli : ctx ⊢ CliHelpersCodeCtx pl := Entails.trans hctx (by unfold RustMainCodeCtx; sep_frame)
  have hctx_err : ctx ⊢ StderrCodeCtx pl := Entails.trans hctx (by unfold RustMainCodeCtx; sep_frame)
  have hLinked := rmProg_linked m ta rs ops tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag
    origStdin physInit slotsInit hpl hpl_cli hpl_err hcode hctx_cli hctx_err hta_stdin hrs hlse hfwd
  refine abiCallOk_of_wpProgCall_gpr (sym := 100) (ccId := 0) (nArgs := 0) (nRets := 1) (tp := 0#64)
    (abiSpec := rustMainSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit)
    hLinked rfl (Nat.le_refl _)
    (fun _ =>
      ⌜stdinInstanceAddr pl ≠ 0#64 ∧
        StdoutCliInvs pl tp tid ∧
        origStdin.length ≤ HashbrownCliMaxStdin ∧
        hashbrownMainPhysNeed origStdin.length ≤ physInit ∧
        hashbrownMainSlotsNeed ≤ slotsInit⌝ ∗
      RWDataAtomInit stdinInstanceAtom pl ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m true outInit ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream origStdin ∗
      stderrStream errInit ∗
      ta.InitHeap 0 physInit slotsInit)
    (fun _ rs =>
      ⌜rs.getD 0 0#64 = (cliExitByte origStdin).zeroExtend 64⌝ ∗
      RustMainExitRes pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit)
    (fun rb => by dsimp only [rustMainSpec, RustMainExitRes]; sep_perm)
    (fun rb rb' => by
      simp only [rustMainSpec, RustMainExitRes, aapcs64GprVals, List.getD,
        List.getElem?_cons_zero, Option.getD_some]
      sep_perm)
    (fun xs hxs => by
      cases xs with
      | cons _ _ => cases hxs
      | nil =>
        ipm enter as [pers _hctx, [pure hpre, hstdinRw, henv, houtOwn, herrBss, hpanic, hsin, hserr, hih0]]
        rcases hpre with ⟨hstdin_ne, hstdout_invs, hlen_max, hphys_init, hslots_init⟩
        v5_ipm_do prog_inline
        intro ab hLay
        ipm enter as [[pers _hctx', [[[[[[[hstdinRw, henv], houtOwn], herrBss], hpanic], hsin], hserr], hih0]], hAlloc]
        have hAlloc_ent : midAllocaRes instIpmLogicAtomSep rmFnDead.allocas ab ⊢
            (⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128 ∗
              ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 1) 8 ∗ emp) := Entails.rfl
        ipm have [pure hbnd0, ha0, pure hbnd1, ha1, _hemp] consuming hAlloc by hAlloc_ent
        have hab_invs := rustMainAllocaInvs_of_layout hLay hbnd0
        ipm goal apply by rm_entry_wp hpl hstdin_ne hstdout_invs hlen_max hphys_init hslots_init hab_invs hbnd1
        ipm frame!)

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli4main"]
public theorem rust_main_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m) (rs : RustStdIface onExit pl m)
    (ops : HashbrownMapOps onExit pl ctx m ta) (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse dqPanic : Dfrac)
    (lseFlag : BitVec 8) (origStdin outInit errInit : List (BitVec 8)) (physInit slotsInit : Nat)
    (hpl : RustMainPlacement pl) (hpl_cli : CliHelpersPlacement pl) (hpl_err : StderrPlacement pl)
    (hctx : ctx ⊢ RustMainCodeCtx pl) (hta_stdin : ctx ⊢ ta.StdinCtx) (hrs : ctx ⊢ rs.Ctx) (hlse : ctx ⊢ lseFlagGuard lseFlag) (hfwd : ∀ b, StdoutFmtWriteDeps onExit pl ctx b) :
    AbiCallOk onExit (pl.symAddr rustMainSym) ctx
      (rustMainSpec pl m ta rs tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit) := by
  rw [hpl.sym_rust_main]
  exact rust_main_atom_ok m ta rs ops tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit physInit slotsInit hpl hpl_cli hpl_err hctx hta_stdin hrs hlse hfwd

end CaseStudies.Hashbrown.Proofs.V2

end
