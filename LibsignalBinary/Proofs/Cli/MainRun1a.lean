/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Arm64.V5
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import GeneratedLean.VDec.CliV5MainRunDecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
import ProofLib.Arm64.V4.Arm64ShallowBridges
import GeneratedLean.VDec.CliV5MainRunDecomp

/-!
# ProofLib V5 Foundation & Tail-Split Certificate for `libsignal_cli::run` (`Cli.MainRun1a`)

Splits block 17's `.tailCall 6 5` (`__rust_dealloc`) onto a dedicated `SymId := 77`
(`cliRunFnSplit`, `cliRunHintsSplit`), derives its Cert-1 `checkArm64Atom` proof from
`cliRun_atom_ok` via `hints.callees`-append monotonicity, and exposes a single polymorphic
`MidProg.empty` + `WithSp` + tail-alloca V5 bridge (`runArch`, `runWpBlock`, `runWpOps`,
`abiCallOk_of_run_wpBlock`, and `run_wp_abi_*` / `run_wp_tail77` call rules) supporting both
outgoing stack arguments (`V4CallSpec.toCallSpecAtSp`) and local-alloca tail-call reclamation
across all four arms (`Keygen`, `Init`, `Send`, `Recv`). Zero `sym_*` tactics.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRun1a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails
  MachineRegs AbiSpec AbiCallOk
  emp ptsTo ptsToUninit
  bupd_intro bupd_mono bupd_frame_r
  sepExists_intro sepExists_elim sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtom RelocSite relocSiteAt CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig FnSpecAt AtomVeneersLoaded)
open ProofLib.V4
open ProofLib.V4.L1
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open LibsignalBinary.Proofs.Cli.HrmSpecs (cliRunAtom)
open GeneratedLean.VDec.CliV5MainRunDecomp (
  cliRun_cc cliRun_ccTable cliRun_hints cliRun_l1 cliRun_atom_ok
)

/-! ## 1. Split Block 17 Tail-Call Onto Dedicated `SymId := 77` -/

/-- Dedicated callee descriptor for block 17's `.jump26` tail-call to `__rust_dealloc`. -/
@[expose] def cliRunTailDeallocDesc : Arm64AtomCalleeDesc :=
  { sym := 77
    target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false
    addend := 0
    ccId := 5
    stackNeed := 0
    flavor := .sysv }

/-- `cliRun_hints` extended with `cliRunTailDeallocDesc` (`sym := 77`). -/
@[expose] def cliRunHintsSplit : Arm64AtomHints :=
  { cliRun_hints with callees := cliRun_hints.callees ++ [cliRunTailDeallocDesc] }

/-- Block 17 with `.tailCall 6 5 [3, 2, 0]` retagged to `sym := 77`. -/
@[expose] def cliRunBlock17Split : V4Block :=
  { params := [(.int .w64), (.int .w64)]
    ops := [
      Op.pure (.const .w32 (1#32)) [],
      Op.pure (.zext .w32 .w64) [0]
    ]
    term := Term.tailCall 77 5 [3, 2, 0] }

/-- `cliRun_l1` with block 17's `.tailCall` retagged to `sym := 77`. -/
@[expose] def cliRunFnSplit : V4Fn :=
  { cliRun_l1 with blocks := cliRun_l1.blocks.set 17 cliRunBlock17Split }

/-! ### Monotonicity of `checkArm64AtomBlock` Under Appending Non-Self Callees -/

private theorem find?_append_some {α : Type} {l1 l2 : List α} {p : α → Bool} {x : α}
    (h : l1.find? p = some x) : (l1 ++ l2).find? p = some x := by
  rw [List.find?_append, h]; rfl

private theorem find?_append_eq_of_all_false {α : Type} {l1 l2 : List α} {p : α → Bool}
    (hAll : l2.all (fun x => !p x) = true) : (l1 ++ l2).find? p = l1.find? p := by
  rw [List.find?_append]
  have hNone : l2.find? p = none := by
    rw [List.find?_eq_none]
    intro x hx
    have h1 := List.all_eq_true.mp hAll x hx
    simp only [Bool.not_eq_true'] at h1
    simp [h1]
  rw [hNone]; cases l1.find? p <;> rfl

private theorem call26D64Rem_append_callees (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (off : Nat) (r : RelocSite) (w0 : BitVec 32) (st : Arm64StepState) (op : Op)
    {st' : Arm64StepState}
    (h : checkArm64AtomCall26D64Rem ccTable cc hints off r w0 st op = some st') :
    checkArm64AtomCall26D64Rem ccTable cc { hints with callees := hints.callees ++ extra }
      off r w0 st op = some st' := by
  cases op with
  | call sym ccId argVars =>
    unfold checkArm64AtomCall26D64Rem at h ⊢
    dsimp only at h ⊢
    cases hf : hints.callees.find? (fun c =>
        (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) with
    | none => rw [hf] at h; cases h
    | some desc =>
      rw [hf] at h
      rw [find?_append_some hf]
      exact h
  | _ => cases h

private theorem call26OpsRem_append_callees (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (off : Nat) (r : RelocSite) (w0 : BitVec 32) (st : Arm64StepState) (remOps : List Op)
    {res : Arm64StepState × List Op}
    (h : checkArm64AtomCall26OpsRem ccTable cc hints off r w0 st remOps = some res) :
    checkArm64AtomCall26OpsRem ccTable cc { hints with callees := hints.callees ++ extra }
      off r w0 st remOps = some res := by
  cases remOps with
  | nil => cases h
  | cons op opsRest =>
    cases op with
    | call sym ccId argVars =>
      unfold checkArm64AtomCall26OpsRem at h ⊢
      dsimp only at h ⊢
      cases hc : checkArm64AtomCall26D64Rem ccTable cc hints off r w0 st (.call sym ccId argVars) with
      | none => rw [hc] at h; cases h
      | some stMid =>
        rw [hc] at h
        rw [call26D64Rem_append_callees ccTable cc hints extra off r w0 st _ hc]
        cases hf : hints.callees.find? (fun c =>
            (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) with
        | none => rw [hf] at h; cases h
        | some desc =>
          rw [hf] at h
          rw [find?_append_some hf]
          exact h
    | _ => cases h

private theorem tailJump26AllocRem_append_callees (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (initFreeSlots : List Int) (off : Nat) (r : RelocSite) (w0 : BitVec 32)
    (st : Arm64StepState) (freeSlots : List Int) (remOps : List Op) (term : Term) :
    checkArm64AtomTailJump26AllocRem ccTable cc { hints with callees := hints.callees ++ extra }
      initFreeSlots off r w0 st freeSlots remOps term =
    checkArm64AtomTailJump26AllocRem ccTable cc hints
      initFreeSlots off r w0 st freeSlots remOps term := by
  cases remOps <;> cases term <;> rfl

private theorem tailJump26Rem_append_callees (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (initFreeSlots : List Int) (off : Nat) (r : RelocSite) (w0 : BitVec 32)
    (st : Arm64StepState) (freeSlots : List Int) (remOps : List Op) (term : Term)
    (h : checkArm64AtomTailJump26Rem ccTable cc hints initFreeSlots off r w0 st freeSlots remOps term = true) :
    checkArm64AtomTailJump26Rem ccTable cc { hints with callees := hints.callees ++ extra }
      initFreeSlots off r w0 st freeSlots remOps term = true := by
  unfold checkArm64AtomTailJump26Rem at h ⊢
  rw [tailJump26AllocRem_append_callees]
  by_cases hA : checkArm64AtomTailJump26AllocRem ccTable cc hints initFreeSlots off r w0 st freeSlots remOps term = true
  · simp only [hA, ↓reduceIte]
  · simp only [hA] at h ⊢
    by_cases hNE : (!hints.tailAllocCallees.isEmpty) = true
    · simp only [hNE, ↓reduceIte] at h; cases h
    · simp only [hNE] at h ⊢
      cases remOps with
      | cons _ _ => cases h
      | nil =>
        cases term with
        | tailCall sym ccId argVars =>
          dsimp only at h ⊢
          cases hf : hints.callees.find? (fun c =>
              (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) with
          | none => rw [hf] at h; cases h
          | some desc =>
            rw [hf] at h
            rw [find?_append_some hf]
            exact h
        | _ => cases h

private theorem selfCall_eq_of_noSelf (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (hNoSelf : extra.all (fun c => !(c.target == .atom atom.id 0)) = true)
    (off : Nat) (disp : BitVec 64) (st : Arm64StepState) (op : Op) :
    checkArm64AtomSelfCall atom ccTable cc { hints with callees := hints.callees ++ extra }
      off disp st op =
    checkArm64AtomSelfCall atom ccTable cc hints off disp st op := by
  unfold checkArm64AtomSelfCall
  cases op with
  | call sym ccId argVars =>
    dsimp only
    have hFind : (hints.callees ++ extra).find? (fun c =>
        (c.sym == sym) && (c.ccId == ccId) &&
        (c.target == .atom atom.id 0) && (c.addend == 0)) =
      hints.callees.find? (fun c =>
        (c.sym == sym) && (c.ccId == ccId) &&
        (c.target == .atom atom.id 0) && (c.addend == 0)) := by
      refine find?_append_eq_of_all_false ?_
      rw [List.all_eq_true]
      intro c hc
      have h1 := List.all_eq_true.mp hNoSelf c hc
      simp only [Bool.not_eq_true'] at h1
      simp [h1]
    rw [hFind]
  | _ => rfl

private theorem jumpTableRem_append_callees (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc) (mcfg0 : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (curOff : Nat) (remBytes : List (BitVec 8)) (w0 w1 : BitVec 32)
    (st : Arm64StepState) (term : Term) :
    checkArm64AtomJumpTableRem atom cc { hints with callees := hints.callees ++ extra }
      mcfg0 entryLocs blkSpOff blkSaved blkRetState curOff remBytes w0 w1 st term =
    checkArm64AtomJumpTableRem atom cc hints
      mcfg0 entryLocs blkSpOff blkSaved blkRetState curOff remBytes w0 w1 st term := rfl

private theorem singleAdrpRem_append_callees (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (curOff : Nat) (r : RelocSite) (prevW? : Option (BitVec 32)) (w0 w1 : BitVec 32)
    (st : Arm64StepState) (remOps : List Op) :
    checkArm64AtomSingleAdrpRem atom cc { hints with callees := hints.callees ++ extra }
      curOff r prevW? w0 w1 st remOps =
    checkArm64AtomSingleAdrpRem atom cc hints curOff r prevW? w0 w1 st remOps := rfl

private theorem adrpAddRem_append_callees (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (curOff : Nat) (r : RelocSite) (remBytes : List (BitVec 8)) (w0 w1 : BitVec 32)
    (st : Arm64StepState) (op : Op) :
    checkArm64AtomAdrpAddRem atom cc { hints with callees := hints.callees ++ extra }
      curOff r remBytes w0 w1 st op =
    checkArm64AtomAdrpAddRem atom cc hints curOff r remBytes w0 w1 st op := rfl

private theorem singleAddLo12Rem_append_callees (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (curOff : Nat) (r : RelocSite) (prevW? : Option (BitVec 32)) (w0 w1 : BitVec 32)
    (st : Arm64StepState) (remOps : List Op) :
    checkArm64AtomSingleAddLo12Rem atom cc { hints with callees := hints.callees ++ extra }
      curOff r prevW? w0 w1 st remOps =
    checkArm64AtomSingleAddLo12Rem atom cc hints curOff r prevW? w0 w1 st remOps := rfl

private theorem standaloneRelocRem_append_callees (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (curOff : Nat) (r : RelocSite) (prevW? : Option (BitVec 32)) (w0 w1 : BitVec 32)
    (st : Arm64StepState) (remOps : List Op) :
    checkArm64AtomStandaloneRelocRem atom cc { hints with callees := hints.callees ++ extra }
      curOff r prevW? w0 w1 st remOps =
    checkArm64AtomStandaloneRelocRem atom cc hints curOff r prevW? w0 w1 st remOps := rfl

private theorem ldstLo12Rem_append_callees (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (curOff : Nat) (r : RelocSite) (prevW? : Option (BitVec 32)) (w0 w1 : BitVec 32)
    (st : Arm64StepState) (remOps : List Op) :
    checkArm64AtomLdstLo12Rem atom cc { hints with callees := hints.callees ++ extra }
      curOff r prevW? w0 w1 st remOps =
    checkArm64AtomLdstLo12Rem atom cc hints curOff r prevW? w0 w1 st remOps := rfl

private theorem ldstLo12ExtRem_append_callees (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (curOff : Nat) (r : RelocSite) (prevW? : Option (BitVec 32)) (w0 w1 : BitVec 32)
    (st : Arm64StepState) (remOps : List Op) :
    checkArm64AtomLdstLo12ExtRem atom cc { hints with callees := hints.callees ++ extra }
      curOff r prevW? w0 w1 st remOps =
    checkArm64AtomLdstLo12ExtRem atom cc hints curOff r prevW? w0 w1 st remOps := rfl

private theorem adrpGotRem_append_callees (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (curOff : Nat) (r : RelocSite) (prevW? : Option (BitVec 32)) (w0 w1 : BitVec 32)
    (st : Arm64StepState) (remOps : List Op) :
    checkArm64AtomAdrpGotRem atom cc { hints with callees := hints.callees ++ extra }
      curOff r prevW? w0 w1 st remOps =
    checkArm64AtomAdrpGotRem atom cc hints curOff r prevW? w0 w1 st remOps := rfl

private theorem gotPairRem_append_callees (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (curOff : Nat) (w0 w1 : BitVec 32) (st : Arm64StepState) (remOps : List Op) :
    checkArm64AtomGotPairRem atom cc { hints with callees := hints.callees ++ extra }
      curOff w0 w1 st remOps =
    checkArm64AtomGotPairRem atom cc hints curOff w0 w1 st remOps := rfl

private theorem gotLdrRem_append_callees (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (curOff : Nat) (r : RelocSite) (prevW? : Option (BitVec 32)) (w0 w1 : BitVec 32)
    (st : Arm64StepState) (remOps : List Op) :
    checkArm64AtomGotLdrRem atom cc { hints with callees := hints.callees ++ extra }
      curOff r prevW? w0 w1 st remOps =
    checkArm64AtomGotLdrRem atom cc hints curOff r prevW? w0 w1 st remOps := rfl

private theorem tlsDesc_append_callees (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (curOff : Nat) (st : Arm64StepState) (op : Op) :
    checkArm64AtomTlsDesc atom cc { hints with callees := hints.callees ++ extra }
      curOff st op =
    checkArm64AtomTlsDesc atom cc hints curOff st op := rfl

private theorem tailBr_append_callees (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (curOff : Nat) (insn : Instr) (st : Arm64StepState) (remOps : List Op) (term : Term) :
    checkArm64AtomTailBr ccTable cc { hints with callees := hints.callees ++ extra }
      curOff insn st remOps term =
    checkArm64AtomTailBr ccTable cc hints curOff insn st remOps term := rfl

private theorem switch_append_callees (atom : CodeAtom)
    (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc) (mcfg0 : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (curOff : Nat) (insn : Instr) (st : Arm64StepState) (remOps : List Op) (term : Term) :
    checkArm64AtomSwitch atom { hints with callees := hints.callees ++ extra }
      mcfg0 entryLocs blkSpOff blkSaved blkRetState curOff insn st remOps term =
    checkArm64AtomSwitch atom hints
      mcfg0 entryLocs blkSpOff blkSaved blkRetState curOff insn st remOps term := rfl

private theorem blr_append_callees (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (curOff : Nat) (insn : Instr) (st : Arm64StepState) (op : Op) :
    checkArm64AtomBlr ccTable cc { hints with callees := hints.callees ++ extra }
      curOff insn st op =
    checkArm64AtomBlr ccTable cc hints curOff insn st op := rfl

private theorem selfAdr_append_callees (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (curOff : Nat) (insn : Instr) (st : Arm64StepState) (op : Op) :
    checkArm64AtomSelfAdr atom cc { hints with callees := hints.callees ++ extra }
      curOff insn st op =
    checkArm64AtomSelfAdr atom cc hints curOff insn st op := rfl

private theorem tailBrFast_append_callees (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (curOff : Nat) (insn : Instr) (st : Arm64StepState) (remOps : List Op) (term : Term) :
    checkArm64AtomTailBrFast ccTable cc { hints with callees := hints.callees ++ extra }
      curOff insn st remOps term =
    checkArm64AtomTailBrFast ccTable cc hints curOff insn st remOps term := by
  cases insn with
  | br _ => exact tailBr_append_callees ccTable cc hints extra curOff _ st remOps term
  | _ => rfl

private theorem switchFast_append_callees (atom : CodeAtom)
    (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc) (mcfg0 : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (curOff : Nat) (insn : Instr) (st : Arm64StepState) (remOps : List Op) (term : Term) :
    checkArm64AtomSwitchFast atom { hints with callees := hints.callees ++ extra }
      mcfg0 entryLocs blkSpOff blkSaved blkRetState curOff insn st remOps term =
    checkArm64AtomSwitchFast atom hints
      mcfg0 entryLocs blkSpOff blkSaved blkRetState curOff insn st remOps term := by
  cases insn with
  | br _ => exact switch_append_callees atom hints extra mcfg0 entryLocs blkSpOff blkSaved blkRetState curOff _ st remOps term
  | _ => rfl

private theorem nonRelocStepFast_eq_of_noSelf (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (hNoSelf : extra.all (fun c => !(c.target == .atom atom.id 0)) = true)
    (localBaseOff : Option Int) (anyBlkD64 forbidTpidr : Bool)
    (n curOff : Nat) (w : BitVec 32) (remRest : List (BitVec 8))
    (insn : Instr) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op) :
    checkArm64AtomNonRelocStepFast atom ccTable cc { hints with callees := hints.callees ++ extra }
      localBaseOff anyBlkD64 forbidTpidr n curOff w remRest insn st freeSlots d64Spills remOps =
    checkArm64AtomNonRelocStepFast atom ccTable cc hints
      localBaseOff anyBlkD64 forbidTpidr n curOff w remRest insn st freeSlots d64Spills remOps := by
  cases insn with
  | bl disp =>
    cases remOps with
    | nil => rfl
    | cons op opsRest =>
      dsimp only [checkArm64AtomNonRelocStepFast]
      rw [selfCall_eq_of_noSelf atom ccTable cc hints extra hNoSelf]
  | blr _ =>
    cases remOps with
    | nil => rfl
    | cons op opsRest =>
      dsimp only [checkArm64AtomNonRelocStepFast]
      rw [blr_append_callees]
  | adr page _ _ =>
    cases page with
    | true => rfl
    | false =>
      cases remOps with
      | nil => rfl
      | cons op opsRest =>
        dsimp only [checkArm64AtomNonRelocStepFast]
        rw [selfAdr_append_callees]
  | _ => rfl

private theorem fastLoop_append_callees (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (hNoSelf : extra.all (fun c => !(c.target == .atom atom.id 0)) = true)
    (mcfg0 : MachCFG Instr) (initFreeSlots : List Int)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (localBaseOff : Option Int) (anyBlkD64 forbidTpidr : Bool) (term : Term) :
    ∀ (n curOff : Nat) (prevW? : Option (BitVec 32)) (remBytes : List (BitVec 8))
      (st : Arm64StepState) (freeSlots : List Int) (d64Spills : List (Arm64Loc × Int))
      (remOps : List Op),
      checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
        entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
        n curOff prevW? remBytes st freeSlots d64Spills remOps = true →
      checkArm64AtomBlockInsnsFastLoop atom ccTable cc { hints with callees := hints.callees ++ extra }
        mcfg0 initFreeSlots entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
        n curOff prevW? remBytes st freeSlots d64Spills remOps = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro curOff prevW? remBytes st freeSlots d64Spills remOps h
    cases n with
    | zero => exact h
    | succ m =>
      unfold checkArm64AtomBlockInsnsFastLoop at h ⊢
      cases hr : relocSiteAt atom.relocs curOff with
      | some r =>
        rw [hr] at h
        dsimp only at h ⊢
        simp only [jumpTableRem_append_callees, singleAdrpRem_append_callees, adrpAddRem_append_callees,
          singleAddLo12Rem_append_callees, standaloneRelocRem_append_callees, ldstLo12Rem_append_callees,
          ldstLo12ExtRem_append_callees, adrpGotRem_append_callees, gotPairRem_append_callees,
          gotLdrRem_append_callees, tlsDesc_append_callees]
        split at h
        · rename_i hJ
          simp only [hJ, ↓reduceIte, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, tailJump26Rem_append_callees ccTable cc hints extra initFreeSlots curOff r _ st freeSlots remOps term h.2⟩
        · rename_i hJ; simp only [hJ]
          split at h
          · rename_i hA; simp only [hA, ↓reduceIte]
            split at h
            · rename_i hJT; simp only [hJT, ↓reduceIte]; exact h
            · rename_i hJT; simp only [hJT]
              cases hs1 : checkArm64AtomSingleAdrpRem atom cc hints curOff r prevW? _ _ st remOps with
              | some p => rw [hs1] at h; exact ih m (by omega) _ _ _ _ _ _ _ h
              | none =>
                rw [hs1] at h
                cases m with
                | zero => cases h
                | succ m' =>
                  cases remOps with
                  | nil => cases h
                  | cons op opsRest =>
                    dsimp only at h ⊢
                    split at h
                    · rename_i st' hs2
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      exact ih m' (by omega) _ _ _ _ _ _ _ h
                    · cases h
          · rename_i hA; simp only [hA]
            split at h
            · rename_i hL; simp only [hL, ↓reduceIte]
              cases hs1 : checkArm64AtomSingleAddLo12Rem atom cc hints curOff r prevW? _ _ st remOps with
              | some p => rw [hs1] at h; exact ih m (by omega) _ _ _ _ _ _ _ h
              | none =>
                rw [hs1] at h
                cases hs2 : checkArm64AtomStandaloneRelocRem atom cc hints curOff r prevW? _ _ st remOps with
                | some p => rw [hs2] at h; exact ih m (by omega) _ _ _ _ _ _ _ h
                | none => rw [hs2] at h; cases h
            · rename_i hL; simp only [hL]
              split at h
              · rename_i hSc; simp only [hSc, ↓reduceIte]
                cases hs1 : checkArm64AtomLdstLo12Rem atom cc hints curOff r prevW? _ _ st remOps with
                | some p => rw [hs1] at h; exact ih m (by omega) _ _ _ _ _ _ _ h
                | none =>
                  rw [hs1] at h
                  cases hs2 : checkArm64AtomLdstLo12ExtRem atom cc hints curOff r prevW? _ _ st remOps with
                  | some p => rw [hs2] at h; exact ih m (by omega) _ _ _ _ _ _ _ h
                  | none =>
                    rw [hs2] at h
                    cases hs3 : checkArm64AtomStandaloneRelocRem atom cc hints curOff r prevW? _ _ st remOps with
                    | some p => rw [hs3] at h; exact ih m (by omega) _ _ _ _ _ _ _ h
                    | none => rw [hs3] at h; cases h
              · rename_i hSc; simp only [hSc]
                split at h
                · rename_i hG; simp only [hG, ↓reduceIte]
                  cases hs1 : checkArm64AtomAdrpGotRem atom cc hints curOff r prevW? _ _ st remOps with
                  | some p => rw [hs1] at h; exact ih m (by omega) _ _ _ _ _ _ _ h
                  | none =>
                    rw [hs1] at h
                    cases hs2 : checkArm64AtomSingleAdrpRem atom cc hints curOff r prevW? _ _ st remOps with
                    | some p => rw [hs2] at h; exact ih m (by omega) _ _ _ _ _ _ _ h
                    | none =>
                      rw [hs2] at h
                      cases m with
                      | zero => cases h
                      | succ m' =>
                        cases hs3 : checkArm64AtomGotPairRem atom cc hints curOff _ _ st remOps with
                        | some p => rw [hs3] at h; exact ih m' (by omega) _ _ _ _ _ _ _ h
                        | none => rw [hs3] at h; cases h
                · rename_i hG; simp only [hG]
                  split at h
                  · rename_i hGL; simp only [hGL, ↓reduceIte]
                    cases hs1 : checkArm64AtomGotLdrRem atom cc hints curOff r prevW? _ _ st remOps with
                    | some p => rw [hs1] at h; exact ih m (by omega) _ _ _ _ _ _ _ h
                    | none =>
                      rw [hs1] at h
                      cases hs2 : checkArm64AtomLdstLo12ExtRem atom cc hints curOff r prevW? _ _ st remOps with
                      | some p => rw [hs2] at h; exact ih m (by omega) _ _ _ _ _ _ _ h
                      | none => rw [hs2] at h; cases h
                  · rename_i hGL; simp only [hGL]
                    split at h
                    · rename_i hT; simp only [hT, ↓reduceIte]
                      cases m with
                      | zero => cases h
                      | succ m1 =>
                        cases m1 with
                        | zero => cases h
                        | succ m2 =>
                          cases m2 with
                          | zero => cases h
                          | succ m' =>
                            cases remOps with
                            | nil => cases h
                            | cons op opsRest =>
                              dsimp only at h ⊢
                              split at h
                              · rename_i st' hs1
                                simp only [Bool.false_eq_true, ↓reduceIte]
                                exact ih m' (by omega) _ _ _ _ _ _ _ h
                              · cases h
                    · rename_i hT; simp only [hT]
                      cases hc : checkArm64AtomCall26OpsRem ccTable cc hints curOff r _ st remOps with
                      | none => rw [hc] at h; cases h
                      | some p =>
                        rw [hc] at h
                        rw [call26OpsRem_append_callees ccTable cc hints extra curOff r _ st remOps hc]
                        exact ih m (by omega) _ _ _ _ _ _ _ h
      | none =>
        rw [hr] at h
        cases remBytes with
        | nil => cases h
        | cons b0 r1 =>
          cases r1 with
          | nil => cases h
          | cons b1 r2 =>
            cases r2 with
            | nil => cases h
            | cons b2 r3 =>
              cases r3 with
              | nil => cases h
              | cons b3 remRest =>
                dsimp only at h ⊢
                cases hd : _root_.Arm64.decode (b3 ++ b2 ++ b1 ++ b0) with
                | none => rw [hd] at h; cases h
                | some insn =>
                  rw [hd] at h
                  dsimp only at h ⊢
                  cases m with
                  | zero =>
                    dsimp only at h ⊢
                    rw [tailBrFast_append_callees, switchFast_append_callees,
                      nonRelocStepFast_eq_of_noSelf atom ccTable cc hints extra hNoSelf]
                    split at h
                    · cases h
                    · rename_i hBad; simp only [hBad]
                      split at h
                      · rename_i hTB; simp only [hTB, ↓reduceIte]; exact h
                      · rename_i hTB; simp only [hTB]
                        split at h
                        · rename_i hSw; simp only [hSw, ↓reduceIte]; exact h
                        · rename_i hSw; simp only [hSw]
                          split at h
                          · rename_i hTm; simp only [hTm, ↓reduceIte]; exact h
                          · rename_i hTm; simp only [hTm]
                            cases hstep : checkArm64AtomNonRelocStepFast atom ccTable cc hints
                                localBaseOff anyBlkD64 forbidTpidr 0 curOff (b3 ++ b2 ++ b1 ++ b0)
                                remRest insn st freeSlots d64Spills remOps with
                            | step1 st' fs' d64' opsRest =>
                              rw [hstep] at h
                              exact ih 0 (by omega) _ _ _ _ _ _ _ h
                            | probe5 _ _ _ => rw [hstep] at h; cases h
                            | goMulti _ _ _ _ => rw [hstep] at h; cases h
                            | fail => rw [hstep] at h; cases h
                  | succ m' =>
                    dsimp only at h ⊢
                    rw [nonRelocStepFast_eq_of_noSelf atom ccTable cc hints extra hNoSelf]
                    cases hstep : checkArm64AtomNonRelocStepFast atom ccTable cc hints
                        localBaseOff anyBlkD64 forbidTpidr (m' + 1) curOff (b3 ++ b2 ++ b1 ++ b0)
                        remRest insn st freeSlots d64Spills remOps with
                    | step1 st' fs' d64' opsRest =>
                      rw [hstep] at h
                      exact ih (m' + 1) (by omega) _ _ _ _ _ _ _ h
                    | probe5 remRest20 st' opsRest =>
                      rw [hstep] at h
                      rcases m' with _ | _ | _ | n' <;> try cases h
                      exact ih n' (by omega) _ _ _ _ _ _ _ h
                    | goMulti extraN remAfter st' fs' =>
                      rw [hstep] at h
                      match extraN, m' with
                      | 1, n' => exact ih n' (by omega) _ _ _ _ _ _ _ h
                      | 2, n' + 1 => exact ih n' (by omega) _ _ _ _ _ _ _ h
                      | 3, n' + 2 => exact ih n' (by omega) _ _ _ _ _ _ _ h
                      | 4, n' + 3 => exact ih n' (by omega) _ _ _ _ _ _ _ h
                      | 0, _ => cases h
                      | 2, 0 => cases h
                      | 3, 0 | 3, 1 => cases h
                      | 4, 0 | 4, 1 | 4, 2 => cases h
                      | _ + 5, _ => cases h
                    | fail => rw [hstep] at h; cases h

private theorem block_append_callees (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (hNoSelf : extra.all (fun c => !(c.target == .atom atom.id 0)) = true)
    (mcfg0 : MachCFG Instr) (initFreeSlots : List Int) (h : Arm64AtomBlockHint) (b : V4Block)
    (hok : checkArm64AtomBlock atom ccTable cc hints mcfg0 initFreeSlots h b = true) :
    checkArm64AtomBlock atom ccTable cc { hints with callees := hints.callees ++ extra }
      mcfg0 initFreeSlots h b = true := by
  unfold checkArm64AtomBlock at hok ⊢
  split at hok
  · rename_i hD; simp only [hD]; exact hok
  · rename_i hD; simp only [hD]
    split at hok
    · cases hok
    · rename_i hS; simp only [hS]
      dsimp only at hok ⊢
      cases hu : checkArm64AtomUndefLocs cc h.undefLocs
          { locMap := h.entryLocs, spOffset := h.spOff, savedMap := h.saved,
            retState := h.retState, spills := hints.spills } b.ops with
      | none => rw [hu] at hok; cases hok
      | some p =>
        rw [hu] at hok
        unfold checkArm64AtomBlockInsns at hok ⊢
        by_cases h0 : (h.insnsLen == 0) = true
        · simp only [h0, ↓reduceIte] at hok ⊢
          exact fastLoop_append_callees atom ccTable cc hints extra hNoSelf mcfg0 initFreeSlots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hok
        · simp only [h0] at hok ⊢
          by_cases hAl : (!decide (h.off % 4 = 0)) = true
          · simp only [hAl, ↓reduceIte] at hok; cases hok
          · simp only [hAl] at hok ⊢
            by_cases h4 : 4 ≤ h.off
            · simp only [h4, ↓reduceIte] at hok ⊢
              exact fastLoop_append_callees atom ccTable cc hints extra hNoSelf mcfg0 initFreeSlots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hok
            · simp only [h4, ↓reduceIte] at hok ⊢
              exact fastLoop_append_callees atom ccTable cc hints extra hNoSelf mcfg0 initFreeSlots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hok

private theorem blocksAux_append_callees (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (extra : List Arm64AtomCalleeDesc)
    (hNoSelf : extra.all (fun c => !(c.target == .atom atom.id 0)) = true)
    (mcfg0 : MachCFG Instr) (initFreeSlots : List Int) :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block),
      checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs = true →
      checkArm64AtomBlocksAux atom ccTable cc { hints with callees := hints.callees ++ extra }
        mcfg0 initFreeSlots hs bs = true
  | [], [], _ => rfl
  | h :: hs, b :: bs, hok => by
    simp only [checkArm64AtomBlocksAux, Bool.and_eq_true] at hok ⊢
    exact ⟨block_append_callees atom ccTable cc hints extra hNoSelf mcfg0 initFreeSlots h b hok.1,
      blocksAux_append_callees atom ccTable cc hints extra hNoSelf mcfg0 initFreeSlots hs bs hok.2⟩
  | [], _ :: _, hok => by simp [checkArm64AtomBlocksAux] at hok
  | _ :: _, [], hok => by simp [checkArm64AtomBlocksAux] at hok

private theorem cliRunFnSplit_header_ok :
    checkArm64AtomHeader cliRunAtom cliRun_ccTable cliRunHintsSplit cliRunFnSplit = true := by
  decide +kernel

private theorem cliRunFnSplit_blk17_ok :
    checkArm64AtomBlocksSlice cliRunAtom cliRun_ccTable cliRun_cc cliRunHintsSplit cliRunFnSplit 17 1 = true := by
  decide +kernel

private theorem cliRunFnSplit_noSelf :
    [cliRunTailDeallocDesc].all (fun c => !(c.target == .atom cliRunAtom.id 0)) = true := by
  decide

/-- Placement-generic Cert-1 soundness check for `cliRunFnSplit` (`cliRun_l1` with block 17
    tail-call split onto `sym := 77`). -/
theorem cliRunFnSplit_atom_ok :
    checkArm64Atom cliRunAtom cliRun_ccTable cliRunHintsSplit cliRunFnSplit = true := by
  have hOrig := cliRun_atom_ok
  unfold checkArm64Atom at hOrig ⊢
  have hCc : cliRun_ccTable.lookup cliRun_l1.cc = some cliRun_cc := rfl
  have hCcS : cliRun_ccTable.lookup cliRunFnSplit.cc = some cliRun_cc := rfl
  rw [hCc] at hOrig
  rw [hCcS]
  dsimp only at hOrig ⊢
  simp only [Bool.and_eq_true] at hOrig ⊢
  refine ⟨?_, ?_⟩
  · have hHdr := cliRunFnSplit_header_ok
    unfold checkArm64AtomHeader at hHdr
    rw [hCcS] at hHdr
    exact hHdr
  · have hBlocks := hOrig.2
    have hLenH : cliRun_hints.blocks.length = 329 := by decide +kernel
    have hLenB : cliRun_l1.blocks.length = 329 := by decide +kernel
    have hSplitH : cliRun_hints.blocks =
        cliRun_hints.blocks.take 17 ++ (cliRun_hints.blocks.drop 17).take 1 ++ cliRun_hints.blocks.drop 18 := by
      have h1 : cliRun_hints.blocks.drop 17 =
          (cliRun_hints.blocks.drop 17).take 1 ++ (cliRun_hints.blocks.drop 17).drop 1 :=
        (List.take_append_drop 1 _).symm
      rw [List.drop_drop] at h1
      conv_lhs => rw [← List.take_append_drop 17 cliRun_hints.blocks, h1]
      rw [List.append_assoc]
    have hSplitB0 : cliRun_l1.blocks =
        cliRun_l1.blocks.take 17 ++ (cliRun_l1.blocks.drop 17).take 1 ++ cliRun_l1.blocks.drop 18 := by
      have h1 : cliRun_l1.blocks.drop 17 =
          (cliRun_l1.blocks.drop 17).take 1 ++ (cliRun_l1.blocks.drop 17).drop 1 :=
        (List.take_append_drop 1 _).symm
      rw [List.drop_drop] at h1
      conv_lhs => rw [← List.take_append_drop 17 cliRun_l1.blocks, h1]
      rw [List.append_assoc]
    have hSplitB1 : cliRunFnSplit.blocks =
        cliRun_l1.blocks.take 17 ++ (cliRunFnSplit.blocks.drop 17).take 1 ++ cliRun_l1.blocks.drop 18 := by
      change cliRun_l1.blocks.set 17 cliRunBlock17Split =
        cliRun_l1.blocks.take 17 ++ ((cliRun_l1.blocks.set 17 cliRunBlock17Split).drop 17).take 1 ++
        cliRun_l1.blocks.drop 18
      have h1 : (cliRun_l1.blocks.set 17 cliRunBlock17Split).take 17 = cliRun_l1.blocks.take 17 := by
        rw [List.take_set_of_le (by omega)]
      have h2 : (cliRun_l1.blocks.set 17 cliRunBlock17Split).drop 18 = cliRun_l1.blocks.drop 18 := by
        rw [List.drop_set_of_lt (by omega)]
      have h3 : (cliRun_l1.blocks.set 17 cliRunBlock17Split).drop 17 =
          ((cliRun_l1.blocks.set 17 cliRunBlock17Split).drop 17).take 1 ++
          ((cliRun_l1.blocks.set 17 cliRunBlock17Split).drop 17).drop 1 :=
        (List.take_append_drop 1 _).symm
      rw [List.drop_drop] at h3
      conv_lhs => rw [← List.take_append_drop 17 (cliRun_l1.blocks.set 17 cliRunBlock17Split), h3, h1, h2]
      rw [List.append_assoc]
    have hL17 : (cliRun_hints.blocks.take 17).length = (cliRun_l1.blocks.take 17).length := by
      simp [hLenH, hLenB]
    have hL1 : ((cliRun_hints.blocks.drop 17).take 1).length = ((cliRun_l1.blocks.drop 17).take 1).length := by
      simp [hLenH, hLenB]
    have hL1' : ((cliRun_hints.blocks.drop 17).take 1).length = ((cliRunFnSplit.blocks.drop 17).take 1).length := by
      have hLenS : cliRunFnSplit.blocks.length = 329 := by simp [cliRunFnSplit, hLenB]
      simp [hLenH, hLenS]
    rw [hSplitH, hSplitB0] at hBlocks
    rw [checkArm64AtomBlocksAux_append _ _ _ _ _ _ _ _ _ _ (by simp [hL17, hL1])] at hBlocks
    rw [checkArm64AtomBlocksAux_append _ _ _ _ _ _ _ _ _ _ hL17] at hBlocks
    simp only [Bool.and_eq_true] at hBlocks
    have hPre := blocksAux_append_callees cliRunAtom cliRun_ccTable cliRun_cc cliRun_hints
      [cliRunTailDeallocDesc] cliRunFnSplit_noSelf _ _ _ _ hBlocks.1.1
    have hPost := blocksAux_append_callees cliRunAtom cliRun_ccTable cliRun_cc cliRun_hints
      [cliRunTailDeallocDesc] cliRunFnSplit_noSelf _ _ _ _ hBlocks.2
    have hMid : checkArm64AtomBlocksAux cliRunAtom cliRun_ccTable cliRun_cc cliRunHintsSplit
        (mcfgOfBase 0#64 cliRunFnSplit.entry cliRunHintsSplit.blocks)
        (frameChunksInitSlots (-(cliRunHintsSplit.frameSize : Int)) cliRunHintsSplit.chunks)
        ((cliRun_hints.blocks.drop 17).take 1) ((cliRunFnSplit.blocks.drop 17).take 1) = true :=
      cliRunFnSplit_blk17_ok
    change checkArm64AtomBlocksAux cliRunAtom cliRun_ccTable cliRun_cc cliRunHintsSplit
      (mcfgOfBase 0#64 cliRun_l1.entry cliRun_hints.blocks)
      (frameChunksInitSlots (-(cliRun_hints.frameSize : Int)) cliRun_hints.chunks)
      cliRun_hints.blocks cliRunFnSplit.blocks = true
    rw [hSplitH, hSplitB1]
    rw [checkArm64AtomBlocksAux_append _ _ _ _ _ _ _ _ _ _ (by simp [hL17, hL1'])]
    rw [checkArm64AtomBlocksAux_append _ _ _ _ _ _ _ _ _ _ hL17]
    simp only [Bool.and_eq_true]
    exact ⟨⟨hPre, hMid⟩, hPost⟩

/-! ## 2. Unified `Arm64EnvCtx`, `MidProg.empty` Bridge, & Alloca Layout -/

/-- Unified symbol address resolver for all 59 callees (`sym ∈ cliRunHintsSplit.callees`)
    and 19 data symbols (`sym ∈ cliRunHintsSplit.syms`). -/
@[expose] def runSymAddr (pl : LinkPlacement) (sym : SymId) : BitVec 64 :=
  match cliRunHintsSplit.callees.find? (fun d => d.sym == sym) with
  | some d => pl.resolveTarget d.target d.addend
  | none =>
      match cliRunHintsSplit.syms.find? (fun d => d.sym == sym) with
      | some d => pl.resolveTarget d.target d.addend
      | none => 0#64

private theorem runSymAddr_callees_nodup :
    (cliRunHintsSplit.callees.map Arm64AtomCalleeDesc.sym).Nodup := by
  decide

private theorem runSymAddr_syms_disjoint :
    cliRunHintsSplit.syms.all (fun s =>
      (cliRunHintsSplit.callees.find? (fun d => d.sym == s.sym)).isNone) = true := by
  decide

private theorem runSymAddr_syms_nodup :
    (cliRunHintsSplit.syms.map Arm64AtomSymDesc.sym).Nodup := by
  decide

private theorem find?_eq_some_of_mem_nodup {α β : Type} [BEq β] [LawfulBEq β]
    {l : List α} {f : α → β} {a : α}
    (hNd : (l.map f).Nodup) (hMem : a ∈ l) :
    l.find? (fun x => f x == f a) = some a := by
  induction l with
  | nil => cases hMem
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hNd
    rcases List.mem_cons.mp hMem with rfl | hIn
    · simp [List.find?]
    · have hNe : (f x == f a) = false := by
        cases hEq : (f x == f a) with
        | false => rfl
        | true =>
          have hfx : f x = f a := beq_iff_eq.mp hEq
          exact absurd (hfx ▸ List.mem_map_of_mem hIn) hNd.1
      simp only [List.find?, hNe]
      exact ih hNd.2 hIn

theorem runSymAddr_callee (pl : LinkPlacement) {d : Arm64AtomCalleeDesc}
    (hd : d ∈ cliRunHintsSplit.callees) :
    runSymAddr pl d.sym = pl.resolveTarget d.target d.addend := by
  unfold runSymAddr
  rw [find?_eq_some_of_mem_nodup runSymAddr_callees_nodup hd]

theorem runSymAddr_sym (pl : LinkPlacement) {d : Arm64AtomSymDesc}
    (hd : d ∈ cliRunHintsSplit.syms) :
    runSymAddr pl d.sym = pl.resolveTarget d.target d.addend := by
  unfold runSymAddr
  have hNone : cliRunHintsSplit.callees.find? (fun c => c.sym == d.sym) = none := by
    have h1 := List.all_eq_true.mp runSymAddr_syms_disjoint d hd
    cases hF : cliRunHintsSplit.callees.find? (fun c => c.sym == d.sym) with
    | none => rfl
    | some _ => rw [hF] at h1; cases h1
  rw [hNone, find?_eq_some_of_mem_nodup runSymAddr_syms_nodup hd]

/-- Non-tail external environment for `cliRunFnSplit`: maps `sym ≠ 77` to outgoing-stack-arg
    `FnSpecAt ... (V4CallSpec.toCallSpecAtSp sig (ab 0) spec)`. -/
@[expose] def runExtEnv {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (maxCallee : Nat) (ab : AllocaId → BitVec 64) : Arm64EnvCtx where
  symAddr := runSymAddr pl
  callConvs := cliRun_ccTable
  calls := fun sym ccId spec =>
    ∃ desc ∈ cliRunHintsSplit.callees, desc.sym = sym ∧ desc.ccId = ccId ∧
      ∀ calleeCc sig,
        cliRun_ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc maxCallee desc.flavor = some sig →
        pl.isUndefWeakTarget desc.target = false ∧
        (if sym = 77 then
          ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
            (V4CallSpec.toCallSpec sig spec)
        else
          ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
            (V4CallSpec.toCallSpecAtSp sig (ab 0) spec))
  callsInd := fun _ _ _ => False

/-- Restricted external environment for tail-call `sym = 77` (`__rust_dealloc`). -/
@[expose] def runExtEnv77 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (maxCallee : Nat) (ab : AllocaId → BitVec 64) : Arm64EnvCtx :=
  { runExtEnv (onExit := onExit) pl ctx maxCallee ab with
    calls := fun s c sp => s = 77 ∧ (runExtEnv (onExit := onExit) pl ctx maxCallee ab).calls s c sp }

/-- `CallHandler` used by all V5 block proofs: regular calls (`sym ≠ 77`) dispatch through
    `wpProgCall ... MidProg.empty (runExtEnv ...)` while tail-call `sym = 77` reclaims
    `allocaRes cliRunFnSplit.allocas ab` before calling `__rust_dealloc`. -/
@[expose] def runChProg {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (maxCallee : Nat) (ab : AllocaId → BitVec 64) : CallHandler SepProp :=
  fun sym ccId args k =>
    if sym = 77 then
      |==> (allocaRes cliRunFnSplit.allocas ab ∗
        wpProgCall arm64V4Arch .erased MidProg.empty (runExtEnv77 (onExit := onExit) pl ctx maxCallee ab)
          { tlsBase := 0#64 } (fun o _ => onExit o) 77 ccId args k)
    else
      wpProgCall arm64V4Arch .erased MidProg.empty (runExtEnv (onExit := onExit) pl ctx maxCallee ab)
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args k

/-- V5 architecture for `cliRunFnSplit` block proofs. -/
abbrev runArch {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (maxCallee : Nat) (ab : AllocaId → BitVec 64) : V4Arch SepProp :=
  midArch arm64V4Arch (runChProg (onExit := onExit) pl ctx maxCallee ab)

/-- Block-level weakest precondition for `cliRunFnSplit`. -/
abbrev runWpBlock {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (maxCallee : Nat) (ab : AllocaId → BitVec 64)
    (retPost tailPost : List Val → SepProp) (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (runArch (onExit := onExit) pl ctx maxCallee ab) .erased
    (runExtEnv (onExit := onExit) pl ctx maxCallee ab) { tlsBase := 0#64 }
    cliRunFnSplit ab retPost tailPost (fun o _ => onExit o) blkId args

/-- Op-list weakest precondition for `cliRunFnSplit`. -/
abbrev runWpOps {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (maxCallee : Nat) (ab : AllocaId → BitVec 64)
    (ops : List Op) (env : List Val) (k : List Val → SepProp) : SepProp :=
  wpOps (runArch (onExit := onExit) pl ctx maxCallee ab) .erased
    (runExtEnv (onExit := onExit) pl ctx maxCallee ab) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) ops env k

/-! ### Alloca & Frame Layout Helpers (`10736` B local alloca, `10832` B frame) -/

theorem run_frameChunksCallerSp_eq_ab0 {ab : AllocaId → BitVec 64} :
    frameChunksCallerSp cliRunHintsSplit.frameSize cliRunHintsSplit.chunks ab = ab 0 :=
  frameChunksCallerSp_eq_ab0 (frameSize := 10832) (chunks := cliRunHintsSplit.chunks) rfl

/-- Alloca layout + non-wraparound / alignment / lower-bound invariant for `cliRun` (`10832` B frame). -/
@[expose] def RunAbOk (maxCallee : Nat) (ab : AllocaId → BitVec 64) : Prop :=
  FrameChunksAbLayout cliRunHintsSplit.frameSize cliRunHintsSplit.chunks ab ∧
  maxCallee ≤ (ab 0).toNat ∧ (ab 0).toNat % 16 = 0 ∧ (ab 0).toNat + 10832 ≤ 2 ^ 64

theorem run_allocaRes_eq {ab : AllocaId → BitVec 64}
    (hBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) :
    allocaRes cliRunFnSplit.allocas ab = ptsToUninit (ab 0) 10736 := by
  have h1 : allocaRes cliRunFnSplit.allocas ab =
      (⌜(ab 0).toNat + 10736 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 10736 ∗ emp) := rfl
  rw [h1]
  exact AtomSep.Entails.antisymm
    (pure_sepConj_elim_left fun _ => by sep_cancel)
    (pure_sepConj_intro_left hBnd (by sep_cancel))

/-! ## 3. Soundness Bridge to `AbiCallOk` (`arm64AtomBridge_abiLowerSoundTermNoTpidrWithSp`) -/

private theorem cliRunFnSplit_no_call77 :
    cliRunFnSplit.blocks.all (fun b =>
      b.ops.all (fun | .call s _ _ => s != 77 | _ => true)) = true := by
  decide +kernel

private theorem cliRunFnSplit_only_tail77 :
    cliRunFnSplit.blocks.all (fun b =>
      match b.term with | .tailCall s _ _ => s == 77 | _ => true) = true := by
  decide +kernel

private theorem cliRunFnSplit_no_tls : fnUsesTlsBase cliRunFnSplit = false := by
  decide +kernel

private theorem runExtEnv_extSoundAtSp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64} :
    Arm64ExtSoundAtSp onExit ctx
      (runExtEnv (onExit := onExit) pl ctx maxCallee ab) (fun _ => maxCallee) (ab 0) .sysv := by
  intro sym ccId cc sig spec hCall hLk hSig
  rcases hCall with ⟨desc, hd, rfl, rfl, hFn⟩
  have hAddr := runSymAddr_callee pl hd
  have hFlav : desc.flavor = .sysv := by
    have hAll : cliRunHintsSplit.callees.all (fun d => d.flavor == .sysv) = true := by decide
    have h1 := List.all_eq_true.mp hAll desc hd
    cases hfl : desc.flavor
    · rfl
    · rw [hfl] at h1; cases h1
    · rw [hfl] at h1; cases h1
  dsimp only [runExtEnv] at hLk ⊢
  rw [hAddr]
  rw [← hFlav] at hSig
  have hRes := (hFn cc sig hLk hSig).2
  by_cases h77 : desc.sym = 77
  · simp only [h77, ↓reduceIte] at hRes
    exact Entails.trans hRes FnSpecAt.toCallSpecAtSp_of_toCallSpec
  · simp only [h77, ↓reduceIte] at hRes
    exact hRes

private theorem runExtEnv77_extSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64} :
    Arm64ExtSound onExit ctx
      (runExtEnv77 (onExit := onExit) pl ctx maxCallee ab) (fun _ => maxCallee) .sysv := by
  intro sym ccId cc sig spec ⟨h77, hCall⟩ hLk hSig
  subst h77
  rcases hCall with ⟨desc, hd, hSym, rfl, hFn⟩
  have hAddr := runSymAddr_callee pl hd
  have hFlav : desc.flavor = .sysv := by
    have hAll : cliRunHintsSplit.callees.all (fun d => d.flavor == .sysv) = true := by decide
    have h1 := List.all_eq_true.mp hAll desc hd
    cases hfl : desc.flavor
    · rfl
    · rw [hfl] at h1; cases h1
    · rw [hfl] at h1; cases h1
  dsimp only [runExtEnv77, runExtEnv] at hLk ⊢
  rw [← hSym, hAddr]
  rw [← hFlav] at hSig
  have hRes := (hFn cc sig hLk hSig).2
  simp only [↓reduceIte] at hRes
  exact hRes

/-- Top-level bridge from `runWpBlock ... 0 args` to `AbiCallOk` on `cliRunAtom`.
    Works identically for `MainRun` (`MallocngIface`) and `MainRunKeygenTop` (`DeserHeap0`). -/
theorem abiCallOk_of_run_wpBlock {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (maxCallee : Nat) (spec : V4CallSpec SepProp)
    (hCode : ctx ⊢ CodeAtomLoaded cliRunAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded cliRunAtom pl)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      RunAbOk maxCallee ab →
      (spec.pre args ∗ ptsToUninit (ab 0) 10736) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab
          (fun rets => |==> (ptsToUninit (ab 0) 10736 ∗ spec.post args rets))
          (fun rets => |==> spec.post args rets)
          0 args) :
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (V4CallSpec.toAbiSpec cliRun_cc (cliRunHintsSplit.frameSize + maxCallee) spec) .sysv := by
  let extOf (ab : AllocaId → BitVec 64) := runExtEnv (onExit := onExit) pl ctx maxCallee ab
  let ext77Of (ab : AllocaId → BitVec 64) := runExtEnv77 (onExit := onExit) pl ctx maxCallee ab
  let chMach (ab : AllocaId → BitVec 64) : CallHandler SepProp :=
    fun sym ccId args k =>
      if sym = 77 then
        |==> (allocaRes cliRunFnSplit.allocas ab ∗
          machCallWp onExit ctx (ext77Of ab) (fun _ => maxCallee) .sysv 77 ccId args k)
      else
        machCallWpAtSp onExit ctx (extOf ab) (fun _ => maxCallee) (ab 0) .sysv sym ccId args k
  let envMach (ab : AllocaId → BitVec 64) : Arm64EnvCtx :=
    { symAddr := runSymAddr pl
      callConvs := cliRun_ccTable
      calls := fun sym ccId sp => ∀ args, sp.pre args ⊢ chMach ab sym ccId args (sp.post args)
      callsInd := fun _ _ _ => False }
  have hLower := arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp onExit cliRunAtom pl ctx
    cliRun_ccTable cliRun_cc cliRunHintsSplit cliRunFnSplit envMach maxCallee (fun _ => maxCallee)
    rfl (fun _ h => h) hCode hVen cliRunFnSplit_atom_ok (fun _ _ => Nat.le_refl _)
    (fun ab desc calleeCc sig sp _hAb hHasCall hd hLk hSig hCall => by
      have hNe77 : desc.sym ≠ 77 := by
        rcases hHasCall with ⟨b, hb, argVars, hOp⟩
        have hbAll := List.all_eq_true.mp cliRunFnSplit_no_call77 b hb
        have hOp1 := List.all_eq_true.mp hbAll (.call desc.sym desc.ccId argVars) hOp
        simpa using hOp1
      have hFlav : desc.flavor = .sysv := by
        have hAll : cliRunHintsSplit.callees.all (fun d => d.flavor == .sysv) = true := by decide
        have h1 := List.all_eq_true.mp hAll desc hd
        cases hfl : desc.flavor
        · rfl
        · rw [hfl] at h1; cases h1
        · rw [hfl] at h1; cases h1
      have hWeak : pl.isUndefWeakTarget desc.target = false := by
        have hAll : cliRunHintsSplit.callees.all (fun d =>
            match d.target with | .sym _ true => false | _ => true) = true := by decide
        have h1 := List.all_eq_true.mp hAll desc hd
        cases ht : desc.target with
        | atom _ _ => rfl
        | sym _ isW => rw [ht] at h1; cases isW <;> simp [LinkPlacement.isUndefWeakTarget] at h1 ⊢
      refine ⟨hWeak, ?_⟩
      rw [run_frameChunksCallerSp_eq_ab0, ← runSymAddr_callee pl hd]
      rw [hFlav] at hSig
      exact machEnvCtxAtSp_fnSpecAt (onExit := onExit) (ctx := ctx) (ext := extOf ab)
        (stackOf := fun _ => maxCallee) (callerSp := ab 0) (flavor := .sysv)
        hLk hSig (fun args => by
          have hc := hCall args
          dsimp only [chMach] at hc
          simpa [hNe77] using hc))
    cliRunFnSplit_no_tls
    (fun ab desc calleeCc sig sp _hAb hHasTail hd hLk hSig hCall => by
      have hEq77 : desc.sym = 77 := by
        rcases hHasTail with ⟨b, hb, argVars, hTm⟩
        have hb1 := List.all_eq_true.mp cliRunFnSplit_only_tail77 b hb
        rw [hTm] at hb1
        exact beq_iff_eq.mp hb1
      have hFlav : desc.flavor = .sysv := by
        have hAll : cliRunHintsSplit.callees.all (fun d => d.flavor == .sysv) = true := by decide
        have h1 := List.all_eq_true.mp hAll desc hd
        cases hfl : desc.flavor
        · rfl
        · rw [hfl] at h1; cases h1
        · rw [hfl] at h1; cases h1
      have hWeak : pl.isUndefWeakTarget desc.target = false := by
        have hAll : cliRunHintsSplit.callees.all (fun d =>
            match d.target with | .sym _ true => false | _ => true) = true := by decide
        have h1 := List.all_eq_true.mp hAll desc hd
        cases ht : desc.target with
        | atom _ _ => rfl
        | sym _ isW => rw [ht] at h1; cases isW <;> simp [LinkPlacement.isUndefWeakTarget] at h1 ⊢
      refine ⟨{ cc := desc.ccId
                pre := fun vs => machCallWp onExit ctx (ext77Of ab) (fun _ => maxCallee) .sysv 77 desc.ccId vs (sp.post vs)
                post := sp.post },
        fun args => by
          have hc := hCall args
          dsimp only [chMach] at hc
          simpa [hEq77] using hc,
        fun _ _ => Entails.rfl, hWeak, ?_⟩
      rw [← runSymAddr_callee pl hd, hEq77]
      rw [hFlav] at hSig
      exact machEnvCtx_fnSpecAt (onExit := onExit) (ctx := ctx) (ext := ext77Of ab)
        (stackOf := fun _ => maxCallee) (flavor := .sysv)
        (sym := 77) (ccId := desc.ccId) hLk hSig (fun _ => Entails.rfl))
    (hSyms := fun _ desc _ hd => runSymAddr_sym pl hd)
  let specAtSp : BitVec 64 → V4CallSpec SepProp := fun sp0 =>
    { cc := spec.cc
      pre := fun args => ⌜10832 + maxCallee ≤ sp0.toNat⌝ ∗ spec.pre args
      post := fun args rets => spec.post args rets }
  have hAbiAtSp := abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAllocaAtSp (spec := specAtSp) hLower fun sp0 args ab hAbAt => by
    have hChLe : CallHandlerLe arm64V4Arch.logic (runChProg (onExit := onExit) pl ctx maxCallee ab) (chMach ab) := by
      intro sym ccId vs k
      dsimp only [runChProg, chMach]
      split_ifs with h77
      · subst h77
        have h77Le := prog_link_sound (tp := 0#64) (arm64ProgLinked_empty
          (runExtEnv77_extSound (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)))
        exact bupd_mono (sepConj_mono_right _ (h77Le 77 ccId vs k))
      · exact wpProgCall_empty_entails_machCallWpAtSp
          (runExtEnv_extSoundAtSp (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab))
          sym ccId vs k
    dsimp only [specAtSp]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hSpLo => ?_
    have hAbLay : FrameChunksAbLayout cliRunHintsSplit.frameSize cliRunHintsSplit.chunks ab :=
      ⟨sp0, hAbAt.1, hAbAt.2⟩
    have hab0 : ab 0 = sp0 - 10832#64 := by
      rw [hAbAt.2]
      dsimp only [frameChunksAb, intToBv64]
      have hOff : (frameChunkAllocaOffAux (-↑cliRunHintsSplit.frameSize) 0 cliRunHintsSplit.chunks).getD
          (-↑cliRunHintsSplit.frameSize) = -10832 := by decide
      rw [hOff]; bv_omega
    have hSub : (ab 0).toNat = sp0.toNat - 10832 := by rw [hab0]; bv_omega
    have hSpAl : sp0.toNat % 16 = 0 := hAbAt.1
    have hSpLt : sp0.toNat < 2 ^ 64 := sp0.isLt
    have hAbOk : RunAbOk maxCallee ab := ⟨hAbLay, by omega, by omega, by omega⟩
    have hAlEq := run_allocaRes_eq (ab := ab) (by omega)
    rw [hAlEq]
    refine Entails.trans (hWp args ab hAbOk) ?_
    exact Entails.trans
      (wpFnTerm_of_call_imp arm64V4Arch .erased hChLe (extOf ab) { tlsBase := 0#64 }
        cliRunFnSplit ab (fun o _ => onExit o) (fun _ => Entails.rfl) (fun _ => Entails.rfl) args)
      (wpFnTerm_midArch_to_env arm64V4Arch .erased (chMach ab) (extOf ab) (envMach ab) { tlsBase := 0#64 }
        cliRunFnSplit ab _ _ (fun o _ => onExit o) rfl (fun _ _ _ h => h) (fun _ _ _ h => h.elim) args)
  rw [AbiCallOk.def_iff] at hAbiAtSp ⊢
  intro rb cap hsp hcap
  apply AtomSep.Reaches.assert_pure (φ := cap ≤ rb.sp.toNat) (by dsimp only [AtomSep.StackBelow]; sep_frame)
  intro hCapLe
  have hNeed : 10832 + maxCallee ≤ rb.sp.toNat := by
    dsimp only [V4CallSpec.toAbiSpec, cliRunHintsSplit, cliRun_hints] at hcap
    omega
  have hR := hAbiAtSp rb cap hsp hcap
  refine AtomSep.Reaches.conseq ?_ (fun _ => Entails.rfl) hR
  dsimp only [V4CallSpec.toAbiSpec, V4CallSpec.toAbiSpecWithSp, specAtSp]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  exact pure_sepConj_intro_left hNeed Entails.rfl

/-! ## 4. Callee Registration & Single-Line `wpOps` Call Rules (`sym ≠ 77` & Tail `sym = 77`) -/

@[expose] def runRegsOfGprs (xs : List (BitVec 64)) : MachineRegs :=
  { (default : MachineRegs) with
    x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64, x2 := xs.getD 2 0#64,
    x3 := xs.getD 3 0#64, x4 := xs.getD 4 0#64, x5 := xs.getD 5 0#64,
    x6 := xs.getD 6 0#64, x7 := xs.getD 7 0#64 }

@[expose] def runRegsOfSret (sret : BitVec 64) (xs : List (BitVec 64)) : MachineRegs :=
  { runRegsOfGprs xs with x8 := sret }

@[expose] def runRegsOfSretAtSp (spVal sret : BitVec 64) (xs : List (BitVec 64)) : MachineRegs :=
  { runRegsOfSret sret xs with sp := spVal }

@[expose] def runCheckCalleeGpr (sym : SymId) (ccId : CallConvId) (nA nR : Nat) : Bool :=
  (sym != 77) && decide (nA ≤ 8) && decide (nR ≤ 2) &&
  (match cliRunHintsSplit.callees.find? (fun d => d.sym == sym) with
   | some d => (d.ccId == ccId) && (d.flavor == .sysv) &&
       (match d.target with | .sym _ true => false | _ => true)
   | none => false) &&
  (cliRun_ccTable.lookup ccId == some (aapcs64CallConv nA nR 0 0 false))

@[expose] def runCheckCalleeSret (sym : SymId) (ccId : CallConvId) (nA : Nat) : Bool :=
  (sym != 77) && decide (nA ≤ 8) &&
  (match cliRunHintsSplit.callees.find? (fun d => d.sym == sym) with
   | some d => (d.ccId == ccId) && (d.flavor == .sysv) &&
       (match d.target with | .sym _ true => false | _ => true)
   | none => false) &&
  (cliRun_ccTable.lookup ccId == some (aapcs64Sret nA))

theorem run_ext_calls_gpr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    (sym : SymId) (ccId nA nR : Nat) {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ maxCallee)
    (hOk : AbiCallOk onExit (runSymAddr pl sym) ctx abi)
    (hChk : runCheckCalleeGpr sym ccId nA nR = true)
    (hPreEq : ∀ rb, abi.pre (runRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (runRegsOfGprs (aapcs64GprVals nA rb))
      (runRegsOfGprs (aapcs64GprVals nR rb')) = abi.post rb rb') :
    sym ≠ 77 ∧
    (runExtEnv (onExit := onExit) pl ctx maxCallee ab).calls sym ccId
      (mkV4GprSpec ccId nA nR (fun xs => abi.pre (runRegsOfGprs xs))
        (fun xs rs => abi.post (runRegsOfGprs xs) (runRegsOfGprs rs))) := by
  unfold runCheckCalleeGpr at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hChk
  rcases hChk with ⟨⟨⟨⟨hNe77, hA⟩, hR⟩, hfind⟩, hcc⟩
  refine ⟨hNe77, ?_⟩
  cases hf : cliRunHintsSplit.callees.find? (fun d => d.sym == sym) with
  | none => rw [hf] at hfind; cases hfind
  | some desc =>
    rw [hf] at hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hfind
    rcases hfind with ⟨⟨hccEq, hflav⟩, hStrong⟩
    have hMem : desc ∈ cliRunHintsSplit.callees := List.mem_of_find?_eq_some hf
    have hSymEq : desc.sym = sym := by have h1 := List.find?_some hf; exact beq_iff_eq.mp h1
    have hFlavEq : desc.flavor = .sysv := by
      cases hfl : desc.flavor
      · rfl
      · rw [hfl] at hflav; exact absurd hflav (by decide)
      · rw [hfl] at hflav; exact absurd hflav (by decide)
    have hWeak : pl.isUndefWeakTarget desc.target = false := by
      cases ht : desc.target with
      | atom _ _ => rfl
      | sym _ isW => rw [ht] at hStrong; cases isW <;> simp [LinkPlacement.isUndefWeakTarget] at hStrong ⊢
    subst hSymEq hccEq
    refine ⟨desc, hMem, rfl, rfl, fun calleeCc sig hLk hSig => ?_⟩
    rw [hcc] at hLk; cases hLk
    rw [hFlavEq] at hSig
    have hSigEq : sig = CallSig.c nA nR maxCallee .sysv :=
      Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C nA nR maxCallee .sysv hA (by omega)))
    subst hSigEq
    refine ⟨hWeak, ?_⟩
    simp only [hNe77, ↓reduceIte]
    rw [← runSymAddr_callee pl hMem]
    have hFn : ctx ⊢ FnSpecAt onExit (runSymAddr pl desc.sym)
        (V4CallSpec.toCallSpec (CallSig.c nA nR maxCallee .sysv)
          (mkV4GprSpec desc.ccId nA nR (fun xs => abi.pre (runRegsOfGprs xs))
            (fun xs rs => abi.post (runRegsOfGprs xs) (runRegsOfGprs rs)))) :=
      fnSpecAt_of_abiCallOk_gpr hStack (fun rb => by rw [hPreEq rb]; exact Entails.rfl)
        (fun rb rb' => by rw [hPostEq rb rb']; exact Entails.rfl) hOk
    exact Entails.trans hFn FnSpecAt.toCallSpecAtSp_of_toCallSpec

private theorem mkV4SretSpec_pre_readArgs (ccId : CallConvId) (nA : Nat) (hA : nA ≤ 8)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp) (rb : MachineRegs) :
    (mkV4SretSpec ccId nA preFn postFn).pre (readCallConvArgs (aapcs64Sret nA) rb) =
      preFn rb.x8 (aapcs64GprVals nA rb) := by
  have hCases : nA = 0 ∨ nA = 1 ∨ nA = 2 ∨ nA = 3 ∨ nA = 4 ∨ nA = 5 ∨ nA = 6 ∨ nA = 7 ∨ nA = 8 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem mkV4SretSpec_post_readArgs (ccId : CallConvId) (nA : Nat) (hA : nA ≤ 8)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp) (rb rb' : MachineRegs) :
    (mkV4SretSpec ccId nA preFn postFn).post
        (readCallConvArgs (aapcs64Sret nA) rb) (readCallConvRets (aapcs64Sret nA) rb') =
      postFn rb.x8 (aapcs64GprVals nA rb) := by
  have hCases : nA = 0 ∨ nA = 1 ∨ nA = 2 ∨ nA = 3 ∨ nA = 4 ∨ nA = 5 ∨ nA = 6 ∨ nA = 7 ∨ nA = 8 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem run_ext_calls_sret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    (sym : SymId) (ccId nA : Nat) {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ maxCallee)
    (hOk : AbiCallOk onExit (runSymAddr pl sym) ctx abi)
    (hChk : runCheckCalleeSret sym ccId nA = true)
    (hPreEq : ∀ rb, abi.pre (runRegsOfSret rb.x8 (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (runRegsOfSret rb.x8 (aapcs64GprVals nA rb)) default = abi.post rb rb') :
    sym ≠ 77 ∧
    (runExtEnv (onExit := onExit) pl ctx maxCallee ab).calls sym ccId
      (mkV4SretSpec ccId nA (fun sret xs => abi.pre (runRegsOfSret sret xs))
        (fun sret xs => abi.post (runRegsOfSret sret xs) default)) := by
  unfold runCheckCalleeSret at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hChk
  rcases hChk with ⟨⟨⟨hNe77, hA⟩, hfind⟩, hcc⟩
  refine ⟨hNe77, ?_⟩
  cases hf : cliRunHintsSplit.callees.find? (fun d => d.sym == sym) with
  | none => rw [hf] at hfind; cases hfind
  | some desc =>
    rw [hf] at hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hfind
    rcases hfind with ⟨⟨hccEq, hflav⟩, hStrong⟩
    have hMem : desc ∈ cliRunHintsSplit.callees := List.mem_of_find?_eq_some hf
    have hSymEq : desc.sym = sym := by have h1 := List.find?_some hf; exact beq_iff_eq.mp h1
    have hFlavEq : desc.flavor = .sysv := by
      cases hfl : desc.flavor
      · rfl
      · rw [hfl] at hflav; exact absurd hflav (by decide)
      · rw [hfl] at hflav; exact absurd hflav (by decide)
    have hWeak : pl.isUndefWeakTarget desc.target = false := by
      cases ht : desc.target with
      | atom _ _ => rfl
      | sym _ isW => rw [ht] at hStrong; cases isW <;> simp [LinkPlacement.isUndefWeakTarget] at hStrong ⊢
    subst hSymEq hccEq
    refine ⟨desc, hMem, rfl, rfl, fun calleeCc sig hLk hSig => ?_⟩
    rw [hcc] at hLk; cases hLk
    rw [hFlavEq] at hSig
    refine ⟨hWeak, ?_⟩
    simp only [hNe77, ↓reduceIte]
    rw [← runSymAddr_callee pl hMem]
    exact fnSpecAt_toCallSpecAtSp_of_abiCallOk hSig hStack hOk
      (fun rb _ => by
        rw [mkV4SretSpec_pre_readArgs desc.ccId nA hA _ _ rb, hPreEq rb]
        exact Entails.rfl)
      (fun rb rb' _ _ => by
        rw [mkV4SretSpec_post_readArgs desc.ccId nA hA _ _ rb rb', hPostEq rb rb']
        exact Entails.rfl)

/-- Outgoing-stack-argument `sret` callee registration (for `handshake::initiate` `sym=72`,
    `ratchet::encrypt` `sym=24`, and `handshake::decrypt_prekey` `sym=36`, whose `AbiSpec` reads
    stack arguments at `rb.sp = ab 0`). -/
theorem run_ext_calls_sret_atSp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    (sym : SymId) (ccId nA : Nat) {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ maxCallee)
    (hOk : AbiCallOk onExit (runSymAddr pl sym) ctx abi)
    (hChk : runCheckCalleeSret sym ccId nA = true)
    (hPreEq : ∀ rb, abi.pre (runRegsOfSretAtSp rb.sp rb.x8 (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (runRegsOfSretAtSp rb.sp rb.x8 (aapcs64GprVals nA rb)) default = abi.post rb rb') :
    sym ≠ 77 ∧
    (runExtEnv (onExit := onExit) pl ctx maxCallee ab).calls sym ccId
      (mkV4SretSpec ccId nA (fun sret xs => abi.pre (runRegsOfSretAtSp (ab 0) sret xs))
        (fun sret xs => abi.post (runRegsOfSretAtSp (ab 0) sret xs) default)) := by
  unfold runCheckCalleeSret at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hChk
  rcases hChk with ⟨⟨⟨hNe77, hA⟩, hfind⟩, hcc⟩
  refine ⟨hNe77, ?_⟩
  cases hf : cliRunHintsSplit.callees.find? (fun d => d.sym == sym) with
  | none => rw [hf] at hfind; cases hfind
  | some desc =>
    rw [hf] at hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hfind
    rcases hfind with ⟨⟨hccEq, hflav⟩, hStrong⟩
    have hMem : desc ∈ cliRunHintsSplit.callees := List.mem_of_find?_eq_some hf
    have hSymEq : desc.sym = sym := by have h1 := List.find?_some hf; exact beq_iff_eq.mp h1
    have hFlavEq : desc.flavor = .sysv := by
      cases hfl : desc.flavor
      · rfl
      · rw [hfl] at hflav; exact absurd hflav (by decide)
      · rw [hfl] at hflav; exact absurd hflav (by decide)
    have hWeak : pl.isUndefWeakTarget desc.target = false := by
      cases ht : desc.target with
      | atom _ _ => rfl
      | sym _ isW => rw [ht] at hStrong; cases isW <;> simp [LinkPlacement.isUndefWeakTarget] at hStrong ⊢
    subst hSymEq hccEq
    refine ⟨desc, hMem, rfl, rfl, fun calleeCc sig hLk hSig => ?_⟩
    rw [hcc] at hLk; cases hLk
    rw [hFlavEq] at hSig
    refine ⟨hWeak, ?_⟩
    simp only [hNe77, ↓reduceIte]
    rw [← runSymAddr_callee pl hMem]
    exact fnSpecAt_toCallSpecAtSp_of_abiCallOk hSig hStack hOk
      (fun rb hSp => by
        rw [mkV4SretSpec_pre_readArgs desc.ccId nA hA _ _ rb, ← hSp, hPreEq rb]
        exact Entails.rfl)
      (fun rb rb' hSp _ => by
        rw [mkV4SretSpec_post_readArgs desc.ccId nA hA _ _ rb rb', ← hSp, hPostEq rb rb']
        exact Entails.rfl)

/-- Tail-call registration for block 17's `sym = 77, ccId = 5` (`__rust_dealloc`). -/
theorem run_ext_calls_tail77 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {abi : AbiSpec} (hStack : abi.stackNeed ≤ maxCallee)
    (hOk : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx abi)
    (hPreEq : ∀ rb, abi.pre (runRegsOfGprs (aapcs64GprVals 3 rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (runRegsOfGprs (aapcs64GprVals 3 rb))
      (runRegsOfGprs (aapcs64GprVals 0 rb')) = abi.post rb rb') :
    (runExtEnv77 (onExit := onExit) pl ctx maxCallee ab).calls 77 5
      (mkV4GprSpec 5 3 0 (fun xs => abi.pre (runRegsOfGprs xs))
        (fun xs rs => abi.post (runRegsOfGprs xs) (runRegsOfGprs rs))) := by
  refine ⟨rfl, cliRunTailDeallocDesc, by simp [cliRunHintsSplit], rfl, rfl, fun calleeCc sig hLk hSig => ?_⟩
  have hcc : calleeCc = aapcs64CallConv 3 0 0 0 false := Option.some.inj hLk.symm
  subst hcc
  have hSigEq : sig = CallSig.c 3 0 maxCallee .sysv :=
    Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C 3 0 maxCallee .sysv (by omega) (by omega)))
  subst hSigEq
  refine ⟨rfl, ?_⟩
  simp only [↓reduceIte, cliRunTailDeallocDesc, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact fnSpecAt_of_abiCallOk_gpr hStack (fun rb => by rw [hPreEq rb]; exact Entails.rfl)
    (fun rb rb' => by rw [hPostEq rb rb']; exact Entails.rfl) hOk

/-! ### Direct `runWpOps` / `wpTerm` Call Rules -/

private theorem runWpOps_call_ne77 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {sym : SymId} {ccId : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} (hNe77 : sym ≠ 77) :
    runWpOps (onExit := onExit) pl ctx maxCallee ab (Op.call sym ccId argVars :: rest) env k =
    wpOps (progArch arm64V4Arch .erased MidProg.empty (runExtEnv (onExit := onExit) pl ctx maxCallee ab)
      { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
      (runExtEnv (onExit := onExit) pl ctx maxCallee ab) { tlsBase := 0#64 } ab (fun o _ => onExit o)
      [Op.call sym ccId argVars] env (fun env' =>
        runWpOps (onExit := onExit) pl ctx maxCallee ab rest env' k) := by
  conv_lhs => unfold runWpOps; dsimp only [wpOps]
  conv_rhs => dsimp only [wpOps]
  dsimp only [wpOp, runArch, midArch, progArch, runChProg]
  simp only [hNe77, ↓reduceIte]
  rfl

theorem run_wp_abi_0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {xs : List (BitVec 64)}
    (sym : SymId) (ccId nA : Nat) {addr : BitVec 64} {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ maxCallee)
    (hOk : AbiCallOk onExit addr ctx abi)
    (hAddr : runSymAddr pl sym = addr)
    (hChk : runCheckCalleeGpr sym ccId nA 0 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (runRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (runRegsOfGprs (aapcs64GprVals nA rb))
      (runRegsOfGprs (aapcs64GprVals 0 rb')) = abi.post rb rb') :
    (abi.pre (runRegsOfGprs xs) ∗
      (abi.post (runRegsOfGprs xs) (runRegsOfGprs []) -∗
        runWpOps (onExit := onExit) pl ctx maxCallee ab rest env k)) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab (Op.call sym ccId argVars :: rest) env k := by
  rw [← hAddr] at hOk
  obtain ⟨hNe77, hExt⟩ := run_ext_calls_gpr (ab := ab) sym ccId nA 0 hStack hOk hChk hPreEq hPostEq
  rw [runWpOps_call_ne77 hNe77]
  exact wpProgOps_call_ext_gpr0 (hNone := rfl) (hExt := hExt) hArgs hLen Entails.rfl
    (Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (AtomSep.sepImp_mp _ _))

theorem run_wp_abi_1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {xs : List (BitVec 64)}
    (sym : SymId) (ccId nA : Nat) {addr : BitVec 64} {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ maxCallee)
    (hOk : AbiCallOk onExit addr ctx abi)
    (hAddr : runSymAddr pl sym = addr)
    (hChk : runCheckCalleeGpr sym ccId nA 1 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (runRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (runRegsOfGprs (aapcs64GprVals nA rb))
      (runRegsOfGprs (aapcs64GprVals 1 rb')) = abi.post rb rb') :
    (abi.pre (runRegsOfGprs xs) ∗
      (∀ₛ r0 : BitVec 64, abi.post (runRegsOfGprs xs) (runRegsOfGprs [r0]) -∗
        runWpOps (onExit := onExit) pl ctx maxCallee ab rest (Val.int .w64 r0 :: env) k)) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab (Op.call sym ccId argVars :: rest) env k := by
  rw [← hAddr] at hOk
  obtain ⟨hNe77, hExt⟩ := run_ext_calls_gpr (ab := ab) sym ccId nA 1 hStack hOk hChk hPreEq hPostEq
  rw [runWpOps_call_ne77 hNe77]
  refine wpProgOps_call_ext_gpr1 (hNone := rfl) (hExt := hExt) hArgs hLen Entails.rfl fun r0 => ?_
  exact Entails.trans (sepConj_mono_right _ (AtomSep.sepForall_elim _ r0))
    (Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (AtomSep.sepImp_mp _ _))

theorem run_wp_abi_2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {xs : List (BitVec 64)}
    (sym : SymId) (ccId nA : Nat) {addr : BitVec 64} {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ maxCallee)
    (hOk : AbiCallOk onExit addr ctx abi)
    (hAddr : runSymAddr pl sym = addr)
    (hChk : runCheckCalleeGpr sym ccId nA 2 = true)
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (runRegsOfGprs (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (runRegsOfGprs (aapcs64GprVals nA rb))
      (runRegsOfGprs (aapcs64GprVals 2 rb')) = abi.post rb rb') :
    (abi.pre (runRegsOfGprs xs) ∗
      (∀ₛ r0 r1 : BitVec 64, abi.post (runRegsOfGprs xs) (runRegsOfGprs [r0, r1]) -∗
        runWpOps (onExit := onExit) pl ctx maxCallee ab rest
          (Val.int .w64 r1 :: Val.int .w64 r0 :: env) k)) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab (Op.call sym ccId argVars :: rest) env k := by
  rw [← hAddr] at hOk
  obtain ⟨hNe77, hExt⟩ := run_ext_calls_gpr (ab := ab) sym ccId nA 2 hStack hOk hChk hPreEq hPostEq
  rw [runWpOps_call_ne77 hNe77]
  refine wpProgOps_call_ext_gpr2 (hNone := rfl) (hExt := hExt) hArgs hLen Entails.rfl fun r0 r1 => ?_
  exact Entails.trans (sepConj_mono_right _ (Entails.trans (AtomSep.sepForall_elim _ r0) (AtomSep.sepForall_elim _ r1)))
    (Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (AtomSep.sepImp_mp _ _))

theorem run_wp_abi_sret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {sretPtr : BitVec 64} {xs : List (BitVec 64)}
    (sym : SymId) (ccId nA : Nat) {addr : BitVec 64} {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ maxCallee)
    (hOk : AbiCallOk onExit addr ctx abi)
    (hAddr : runSymAddr pl sym = addr)
    (hChk : runCheckCalleeSret sym ccId nA = true)
    (hArgs : envGetList env argVars = (xs ++ [sretPtr]).map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (runRegsOfSret rb.x8 (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (runRegsOfSret rb.x8 (aapcs64GprVals nA rb)) default = abi.post rb rb') :
    (abi.pre (runRegsOfSret sretPtr xs) ∗
      (abi.post (runRegsOfSret sretPtr xs) default -∗
        runWpOps (onExit := onExit) pl ctx maxCallee ab rest env k)) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab (Op.call sym ccId argVars :: rest) env k := by
  rw [← hAddr] at hOk
  obtain ⟨hNe77, hExt⟩ := run_ext_calls_sret (ab := ab) sym ccId nA hStack hOk hChk hPreEq hPostEq
  rw [runWpOps_call_ne77 hNe77]
  exact wpProgOps_call_ext_sret (hNone := rfl) (hExt := hExt) hArgs hLen Entails.rfl
    (Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (AtomSep.sepImp_mp _ _))

theorem run_wp_abi_sret_atSp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {sretPtr : BitVec 64} {xs : List (BitVec 64)}
    (sym : SymId) (ccId nA : Nat) {addr : BitVec 64} {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ maxCallee)
    (hOk : AbiCallOk onExit addr ctx abi)
    (hAddr : runSymAddr pl sym = addr)
    (hChk : runCheckCalleeSret sym ccId nA = true)
    (hArgs : envGetList env argVars = (xs ++ [sretPtr]).map (Val.int .w64))
    (hLen : xs.length = nA)
    (hPreEq : ∀ rb, abi.pre (runRegsOfSretAtSp rb.sp rb.x8 (aapcs64GprVals nA rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (runRegsOfSretAtSp rb.sp rb.x8 (aapcs64GprVals nA rb)) default = abi.post rb rb') :
    (abi.pre (runRegsOfSretAtSp (ab 0) sretPtr xs) ∗
      (abi.post (runRegsOfSretAtSp (ab 0) sretPtr xs) default -∗
        runWpOps (onExit := onExit) pl ctx maxCallee ab rest env k)) ⊢
      runWpOps (onExit := onExit) pl ctx maxCallee ab (Op.call sym ccId argVars :: rest) env k := by
  rw [← hAddr] at hOk
  obtain ⟨hNe77, hExt⟩ := run_ext_calls_sret_atSp (ab := ab) sym ccId nA hStack hOk hChk hPreEq hPostEq
  rw [runWpOps_call_ne77 hNe77]
  exact wpProgOps_call_ext_sret (hNone := rfl) (hExt := hExt) hArgs hLen Entails.rfl
    (Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (AtomSep.sepImp_mp _ _))

/-- Tail-call rule for block 17 (`Term.tailCall 77 5`): reclaims `ptsToUninit (ab 0) 10736`
    into `allocaRes` and dispatches `__rust_dealloc` (`sym = 77, ccId = 5`). -/
theorem run_wp_tail77 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {argVars : List VarId} {env : List Val}
    {F : SepProp} {xs : List (BitVec 64)} {abi : AbiSpec}
    (hAb : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hStack : abi.stackNeed ≤ maxCallee)
    (hOk : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx abi)
    (hPreEq : ∀ rb, abi.pre (runRegsOfGprs (aapcs64GprVals 3 rb)) = abi.pre rb)
    (hPostEq : ∀ rb rb', abi.post (runRegsOfGprs (aapcs64GprVals 3 rb))
      (runRegsOfGprs (aapcs64GprVals 0 rb')) = abi.post rb rb')
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = 3)
    (hCont : (abi.post (runRegsOfGprs xs) (runRegsOfGprs []) ∗ F) ⊢ tailPost []) :
    (ptsToUninit (ab 0) 10736 ∗ abi.pre (runRegsOfGprs xs) ∗ F) ⊢
      wpTerm (runArch (onExit := onExit) pl ctx maxCallee ab) .erased
        (runExtEnv (onExit := onExit) pl ctx maxCallee ab) blkId jump post tailPost
        (.tailCall 77 5 argVars) env := by
  dsimp only [wpTerm, runArch, midArch]
  rw [hArgs]
  have hExt := run_ext_calls_tail77 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) hStack hOk hPreEq hPostEq
  let tailSpec : V4CallSpec SepProp :=
    { cc := 5
      pre := fun args => runChProg (onExit := onExit) pl ctx maxCallee ab 77 5 args tailPost
      post := fun _ rets => tailPost rets }
  refine Entails.trans ?_ (sepExists_intro _ tailSpec)
  refine pure_sepConj_intro_left (fun _ => Entails.rfl) ?_
  refine Entails.trans (by sep_cancel :
    (ptsToUninit (ab 0) 10736 ∗ abi.pre (runRegsOfGprs xs) ∗ F) ⊢
      (ptsToUninit (ab 0) 10736 ∗ (abi.pre (runRegsOfGprs xs) ∗ F)) ∗ emp) ?_
  refine AtomSep.sepConj_mono ?_ (AtomSep.sepForall_intro fun rets => AtomSep.sepImp_intro (by sep_cancel))
  dsimp only [tailSpec, runChProg]
  simp only [↓reduceIte]
  rw [run_allocaRes_eq hAb]
  refine Entails.trans ?_ (bupd_intro _)
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_
    (wpProgCall_unfold arm64V4Arch .erased MidProg.empty
      (runExtEnv77 (onExit := onExit) pl ctx maxCallee ab) { tlsBase := 0#64 }
      (fun o _ => onExit o) 77 5 (xs.map (Val.int .w64)) tailPost)
  unfold wpProgCallStep
  refine Entails.trans ?_ (uninitBupd_intro arm64V4Arch.logic _)
  simp only [MidProg.lookup_empty]
  refine Entails.trans ?_ (sepExists_intro _ (mkV4GprSpec 5 3 0 (fun ys => abi.pre (runRegsOfGprs ys))
    (fun ys rs => abi.post (runRegsOfGprs ys) (runRegsOfGprs rs))))
  refine pure_sepConj_intro_left hExt ?_
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hLen
  refine AtomSep.sepConj_mono ?_ (AtomSep.sepForall_intro fun rets => AtomSep.sepImp_intro ?_)
  · dsimp only [mkV4GprSpec, List.map, matchGprList]
    exact Entails.rfl
  · dsimp only [mkV4GprSpec, List.map, matchGprList]
    rcases rets with _ | ⟨r, rs⟩
    · dsimp only [matchGprList]; exact Entails.trans (by sep_perm) hCont
    · dsimp only [matchGprList]; exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)

/-! ### Block Step & `ElimBupd` / `ElimUninit` Helpers -/

theorem runWpBlock_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} {bid : BlockId} {args : List Val}
    {blk : V4Block} (hBlk : cliRunFnSplit.blocks[bid]? = some blk) :
    runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost bid args =
      runWpOps (onExit := onExit) pl ctx maxCallee ab blk.ops args.reverse (fun env =>
        wpTerm (runArch (onExit := onExit) pl ctx maxCallee ab) .erased
          (runExtEnv (onExit := onExit) pl ctx maxCallee ab) bid
          (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost)
          retPost tailPost blk.term env) := by
  dsimp only [runWpBlock]
  rw [wpBlockTerm_eq_step (runArch (onExit := onExit) pl ctx maxCallee ab) .erased
    (runExtEnv (onExit := onExit) pl ctx maxCallee ab) { tlsBase := 0#64 } cliRunFnSplit ab
    retPost tailPost (fun o _ => onExit o) bid args]
  dsimp only [wpBlockStep]
  rw [hBlk]; dsimp only
  change (emp ∗ _) = _
  rw [AtomSep.emp_sepConj]

instance instRunElimBupdWpOpsPure {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {pop : CorePureOp} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    [hRest : AtomSep.IPM.ElimBupd (runWpOps (onExit := onExit) pl ctx maxCallee ab rest
      (evalCorePureOp (runSymAddr pl) ab 0#64 pop (envGetList env argVars) :: env) k)] :
    AtomSep.IPM.ElimBupd (runWpOps (onExit := onExit) pl ctx maxCallee ab (.pure pop argVars :: rest) env k) :=
  @instElimBupdArm64MidWpOpsPure (runChProg (onExit := onExit) pl ctx maxCallee ab)
    (runExtEnv (onExit := onExit) pl ctx maxCallee ab) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) pop argVars rest env k hRest

instance instRunElimBupdWpOpsLoad {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimBupd (runWpOps (onExit := onExit) pl ctx maxCallee ab (.load w addrVar :: rest) env k) := by
  have hEq : runWpOps (onExit := onExit) pl ctx maxCallee ab (.load w addrVar :: rest) env k =
      wpOps arm64V4Arch .erased (runExtEnv (onExit := onExit) pl ctx maxCallee ab) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) [.load w addrVar] env
        (fun env' => runWpOps (onExit := onExit) pl ctx maxCallee ab rest env' k) := rfl
  rw [hEq]
  exact instElimBupdArm64WpOpsLoad (runExtEnv (onExit := onExit) pl ctx maxCallee ab) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) w addrVar [] env _

instance instRunElimUninitWpOpsLoad {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimUninit (runWpOps (onExit := onExit) pl ctx maxCallee ab (.load w addrVar :: rest) env k) := by
  have hEq : runWpOps (onExit := onExit) pl ctx maxCallee ab (.load w addrVar :: rest) env k =
      wpOps arm64V4Arch .erased (runExtEnv (onExit := onExit) pl ctx maxCallee ab) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) [.load w addrVar] env
        (fun env' => runWpOps (onExit := onExit) pl ctx maxCallee ab rest env' k) := rfl
  rw [hEq]
  exact instElimUninitArm64WpOpsLoad (runExtEnv (onExit := onExit) pl ctx maxCallee ab) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) w addrVar [] env _

instance instRunElimBupdWpOpsStore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimBupd (runWpOps (onExit := onExit) pl ctx maxCallee ab (.store w addrVar valVar :: rest) env k) := by
  have hEq : runWpOps (onExit := onExit) pl ctx maxCallee ab (.store w addrVar valVar :: rest) env k =
      wpOps arm64V4Arch .erased (runExtEnv (onExit := onExit) pl ctx maxCallee ab) { tlsBase := 0#64 } ab
        (fun o _ => onExit o) [.store w addrVar valVar] env
        (fun env' => runWpOps (onExit := onExit) pl ctx maxCallee ab rest env' k) := rfl
  rw [hEq]
  exact instElimBupd_wpOps_store_erased (runExtEnv (onExit := onExit) pl ctx maxCallee ab) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) w addrVar valVar [] env _

instance instRunElimBupdWpOpsNil {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {env : List Val} {k : List Val → SepProp} [hK : AtomSep.IPM.ElimBupd (k env)] :
    AtomSep.IPM.ElimBupd (runWpOps (onExit := onExit) pl ctx maxCallee ab [] env k) :=
  instElimBupd_wpOps_nil (runArch (onExit := onExit) pl ctx maxCallee ab) .erased
    (runExtEnv (onExit := onExit) pl ctx maxCallee ab) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) env k

theorem run_wpOps_elimBupd_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} (hNe77 : sym ≠ 77) :
    AtomSep.IPM.ElimBupd (runWpOps (onExit := onExit) pl ctx maxCallee ab (.call sym cc argVars :: rest) env k) := by
  rw [runWpOps_call_ne77 hNe77]
  exact instElimBupdArm64WpOpsProgCall MidProg.empty (runExtEnv (onExit := onExit) pl ctx maxCallee ab)
    { tlsBase := 0#64 } ab (fun o _ => onExit o) sym cc argVars [] env
    (fun env' => runWpOps (onExit := onExit) pl ctx maxCallee ab rest env' k)

theorem run_wpOps_elimUninit_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} (hNe77 : sym ≠ 77) :
    AtomSep.IPM.ElimUninit (runWpOps (onExit := onExit) pl ctx maxCallee ab (.call sym cc argVars :: rest) env k) := by
  rw [runWpOps_call_ne77 hNe77]
  exact instElimUninitArm64WpOpsProgCall MidProg.empty (runExtEnv (onExit := onExit) pl ctx maxCallee ab)
    { tlsBase := 0#64 } ab (fun o _ => onExit o) sym cc argVars [] env
    (fun env' => runWpOps (onExit := onExit) pl ctx maxCallee ab rest env' k)

theorem run_wpTerm_elimBupd_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {bid : BlockId} {jump : BlockId → List Val → SepProp}
    {retPost tailPost : List Val → SepProp} {vs : List VarId} {env : List Val}
    [hR : AtomSep.IPM.ElimBupd (retPost (envGetList env vs))] :
    AtomSep.IPM.ElimBupd (wpTerm (runArch (onExit := onExit) pl ctx maxCallee ab) .erased
      (runExtEnv (onExit := onExit) pl ctx maxCallee ab) bid jump retPost tailPost (.ret vs) env) := by
  dsimp only [wpTerm]; exact hR

theorem run_ab0_add_ne_zero {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    (hAb : RunAbOk maxCallee ab) (hPos : 1 ≤ maxCallee) (off : BitVec 64)
    (hOff : off.toNat ≤ 10736) : ab 0 + off ≠ 0#64 := by
  have h1 := hAb.2.1
  have h2 := hAb.2.2.2
  bv_omega

end LibsignalBinary.Proofs.Cli.MainRun1a

