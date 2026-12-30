/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public meta import ProofLib.Core.IPM.Engine
public meta import ProofLib.Core.V5.MidProg.Tactics
public meta import ProofLib.Core.V5.MidProg.IpmBridge
public import ProofLib.Arm64
public import ProofLib.Arm64.IPM
public import ProofLib.Arm64.V5
public import ProofLib.Arm64.V4.Arm64AtomBridge
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.Sha256

/-!
# Shared ProofLib V5 Helper & Tactic Library (`LibsignalBinary.Proofs.Common.V5Kit`)

Consolidates recurring ProofLib V5 plumbing across `LibsignalBinary/Proofs/{Cli,Spqr,Protocol,Crypto}/`:
1. Dead-block pruning & `checkArm64Atom_markDead` / `checkAtomNoTpidr_markDead` /
   `fnUsesTlsBase_markDead` / `raiseFn_markDead_getElem?`;
2. Generic `ElimBupd` / `ElimUninit` lemmas for `wpBlockTerm` & `wpOps` (both `progArch` and
   raw `arm64V4Arch`, parameterized by `fn.blocks[bid]? = some blk`);
3. Canonical V5 ABI / `V4CallSpec` / runtime specs (`regsOfGpr`, `regsOfGprList`, `gprPre`,
   `gprPost0`/`1`/`2`, `sretPre`/`Post`, `symAddrOfHints`, `resolveTarget_{sym,atom}_zero`,
   `freeBlockNoRefundSpec`, `noAllocShimV4Spec`, `allocV4Spec`, `deallocV4Spec`, `memcpyV4Spec`,
   `memcpyFullV4Spec`, `memmoveV4Spec`, `memmoveFullV4Spec`, `reaches_with_roData`,
   `wpOps_progPure_bupd`, `reaches_pure_4th`);
4. Pointer, byte, word, `ptsTo` slice, and `ptsToUninit` / `bupd` forget-and-merge helpers;
5. High-leverage V5 tactics (`v5_unpack`, `v5_forget_uninit`, `v5_reclaim_sub`, `v5_split_uninit`)
   working seamlessly on both raw `Entails` (`P ⊢ Q`) and IPM (`EnvsEntails Δp Δs Q`) goals.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Common.V5Kit

open Arm64 (USER_VA_LIMIT leBytes16 leBytes32 leBytes64 leBytes128 word64OfBytesLE rev64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs Reaches
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_sepConj
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open AtomSep.ObjLink (
  AtomId CodeAtom ObjDataAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice
)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open ProofLib.V4 (
  AllocaId BlockId CallConv CallConvId CallConvTable CorePureOp MemW Op SymId Term
  V4Block V4CallSpec V4Fn Val VarId
  envGetList evalCorePureOp wpBlockStep wpBlockTerm wpOps wpTerm
)
open ProofLib.Arm64.V4 (
  Arm64AtomBlockHint Arm64AtomCalleeDesc Arm64AtomHints Arm64AtomSymDesc Arm64CallCfg
  Arm64DataRefDesc Arm64EnvCtx Arm64Loc
  arm64V4Arch checkArm64Atom checkAtomNoTpidr fnUsesTlsBase
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg progArch)
open ProofLib.Arm64.V5 (
  aapcs64GprVals fnSpecAt_of_abiCallOk_gpr
  instElimBupdArm64ProgWpOpsLoad instElimBupdArm64WpOpsProgCall
  instElimBupdArm64WpOpsProgCallInd instElimBupdArm64WpOpsPure instElimBupdArm64WpOpsStore
  instElimBupdArm64WpOpsNil
  instElimUninitArm64ProgWpOpsLoad instElimUninitArm64WpOpsProgCall
)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpySpec memmoveUninitSpec memmoveSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rustDeallocSym)
open ByteSpecs (toBEBytes)

/-! ## 1. Dead-Block Pruning & `checkArm64Atom_markDead` -/

/-- Index-passing `List.map` avoiding `List.zipIdx` allocation overhead in kernel reduction. -/
@[expose] def mapIdxFast {α β : Type} (f : Nat → α → β) : Nat → List α → List β
  | _, [] => []
  | i, x :: xs => f i x :: mapIdxFast f (i + 1) xs

theorem mapIdxFast_length {α β : Type} (f : Nat → α → β) :
    ∀ (i : Nat) (l : List α), (mapIdxFast f i l).length = l.length
  | _, [] => rfl
  | i, _ :: xs => congrArg Nat.succ (mapIdxFast_length f (i + 1) xs)

theorem mapIdxFast_getElem? {α β : Type} (f : Nat → α → β) :
    ∀ (i : Nat) (l : List α) (k : Nat), (mapIdxFast f i l)[k]? = l[k]?.map (f (i + k))
  | _, [], _ => rfl
  | _, _ :: _, 0 => by simp [mapIdxFast]
  | i, _ :: xs, k + 1 => by
    simp only [mapIdxFast, List.getElem?_cons_succ, mapIdxFast_getElem?]
    congr 1; funext y; congr 1; omega

theorem mem_mapIdxFast {α β : Type} {f : Nat → α → β} {i : Nat} {l : List α} {y : β} :
    y ∈ mapIdxFast f i l → ∃ k, ∃ (_hk : k < l.length), y = f (i + k) l[k] := by
  induction l generalizing i with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    rcases List.mem_cons.mp h with rfl | hmem
    · exact ⟨0, Nat.zero_lt_succ _, by simp⟩
    · rcases ih hmem with ⟨k, hk, rfl⟩
      exact ⟨k + 1, Nat.succ_lt_succ hk, by simp [Nat.add_assoc, Nat.add_comm 1]⟩

/-- Mark block hint `i` dead when `i ∈ deadIds`. -/
@[expose] def markDeadBlockHint (deadIds : List Nat) (i : Nat)
    (bh : Arm64AtomBlockHint) : Arm64AtomBlockHint :=
  if deadIds.contains i then { bh with dead := true } else bh

/-- Replace block `i`'s body with `ops := [], term := .unreachable` when `i ∈ deadIds`. -/
@[expose] def markDeadBlock (deadIds : List Nat) (i : Nat) (b : V4Block) : V4Block :=
  if deadIds.contains i then { b with ops := [], term := .unreachable } else b

/-- Mark all blocks in `deadIds` dead inside `hints.blocks`. -/
@[expose] def markDeadHints (hints : Arm64AtomHints) (deadIds : List Nat) : Arm64AtomHints :=
  { hints with blocks := mapIdxFast (markDeadBlockHint deadIds) 0 hints.blocks }

/-- Mark all blocks in `deadIds` unreachable inside `fn.blocks`. -/
@[expose] def markDeadFn (fn : V4Fn) (deadIds : List Nat) : V4Fn :=
  { fn with blocks := mapIdxFast (markDeadBlock deadIds) 0 fn.blocks }

private theorem markDeadBlockHint_fields (deadIds : List Nat) (i : Nat) (bh : Arm64AtomBlockHint) :
    (markDeadBlockHint deadIds i bh).off = bh.off ∧
    (markDeadBlockHint deadIds i bh).entryLocs = bh.entryLocs ∧
    (markDeadBlockHint deadIds i bh).spOff = bh.spOff ∧
    (markDeadBlockHint deadIds i bh).saved = bh.saved ∧
    (markDeadBlockHint deadIds i bh).retState = bh.retState ∧
    (markDeadBlockHint deadIds i bh).freeSlots = bh.freeSlots ∧
    (markDeadBlockHint deadIds i bh).d64Spills = bh.d64Spills ∧
    (markDeadBlockHint deadIds i bh).stop = bh.stop ∧
    (markDeadBlockHint deadIds i bh).insnsLen = bh.insnsLen ∧
    (markDeadBlockHint deadIds i bh).undefLocs = bh.undefLocs := by
  dsimp only [markDeadBlockHint]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem checkTermFreeSlots_markDead (bs : List Arm64AtomBlockHint) (deadIds : List Nat)
    (initFreeSlots freeSlots : List Int) (term : Term) :
    ProofLib.Arm64.V4.checkTermFreeSlots (mapIdxFast (markDeadBlockHint deadIds) 0 bs)
        initFreeSlots freeSlots term =
      ProofLib.Arm64.V4.checkTermFreeSlots bs initFreeSlots freeSlots term := by
  have hElem : ∀ (k : Nat), (match (mapIdxFast (markDeadBlockHint deadIds) 0 bs)[k]? with
      | some (h : Arm64AtomBlockHint) => ProofLib.Arm64.V4.permSlots freeSlots h.freeSlots
      | none => false) =
      (match bs[k]? with
      | some (h : Arm64AtomBlockHint) => ProofLib.Arm64.V4.permSlots freeSlots h.freeSlots
      | none => false) := by
    intro k; rw [mapIdxFast_getElem?]
    cases bs[k]? with
    | none => rfl
    | some bh => simp only [Option.map_some, (markDeadBlockHint_fields deadIds _ bh).2.2.2.2.2.1]
  cases term with
  | br t _ => exact hElem t
  | condBr _ t _ e _ =>
    simp only [ProofLib.Arm64.V4.checkTermFreeSlots, mapIdxFast_getElem?]
    cases bs[t]? <;> cases bs[e]? <;> simp only [Option.map_none, Option.map_some]
    simp only [(markDeadBlockHint_fields deadIds _ _).2.2.2.2.2.1]
  | switch _ arms defT =>
    simp only [ProofLib.Arm64.V4.checkTermFreeSlots]
    congr 1
    · induction arms with
      | nil => rfl
      | cons a _ ih => simp only [List.all_cons, ih]; congr 1; exact hElem a.1
    · cases defT with | none => rfl | some p => exact hElem p.1
  | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable => rfl

private theorem checkTermD64Spills_markDead (bs : List Arm64AtomBlockHint) (deadIds : List Nat)
    (d64Spills : List (Arm64Loc × Int)) (term : Term) :
    ProofLib.Arm64.V4.checkTermD64Spills (mapIdxFast (markDeadBlockHint deadIds) 0 bs)
        d64Spills term =
      ProofLib.Arm64.V4.checkTermD64Spills bs d64Spills term := by
  have hElem : ∀ (k : Nat), (match (mapIdxFast (markDeadBlockHint deadIds) 0 bs)[k]? with
      | some (h : Arm64AtomBlockHint) => ProofLib.Arm64.V4.permD64Spills d64Spills h.d64Spills
      | none => false) =
      (match bs[k]? with
      | some (h : Arm64AtomBlockHint) => ProofLib.Arm64.V4.permD64Spills d64Spills h.d64Spills
      | none => false) := by
    intro k; rw [mapIdxFast_getElem?]
    cases bs[k]? with
    | none => rfl
    | some bh => simp only [Option.map_some, (markDeadBlockHint_fields deadIds _ bh).2.2.2.2.2.2.1]
  cases term with
  | br t _ => exact hElem t
  | condBr _ t _ e _ =>
    simp only [ProofLib.Arm64.V4.checkTermD64Spills, mapIdxFast_getElem?]
    cases bs[t]? <;> cases bs[e]? <;> simp only [Option.map_none, Option.map_some]
    simp only [(markDeadBlockHint_fields deadIds _ _).2.2.2.2.2.2.1]
  | switch _ arms defT =>
    simp only [ProofLib.Arm64.V4.checkTermD64Spills]
    congr 1
    · induction arms with
      | nil => rfl
      | cons a _ ih => simp only [List.all_cons, ih]; congr 1; exact hElem a.1
    · cases defT with | none => rfl | some p => exact hElem p.1
  | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable => rfl

private theorem any_d64Spills_markDead (bs : List Arm64AtomBlockHint) (deadIds : List Nat) :
    ((mapIdxFast (markDeadBlockHint deadIds) 0 bs).any fun b => !b.d64Spills.isEmpty) =
      (bs.any fun b => !b.d64Spills.isEmpty) := by
  have aux : ∀ (i : Nat) (l : List Arm64AtomBlockHint),
      ((mapIdxFast (markDeadBlockHint deadIds) i l).any fun b => !b.d64Spills.isEmpty) =
        (l.any fun b => !b.d64Spills.isEmpty) := by
    intro i l; induction l generalizing i with
    | nil => rfl
    | cons x _ ih =>
      simp only [mapIdxFast, List.any_cons, (markDeadBlockHint_fields deadIds _ x).2.2.2.2.2.2.1, ih]
  exact aux 0 bs

private theorem mcfgOfBase_markDead (base : BitVec 64) (entry : BlockId)
    (bs : List Arm64AtomBlockHint) (deadIds : List Nat) :
    ProofLib.Arm64.V4.mcfgOfBase base entry (mapIdxFast (markDeadBlockHint deadIds) 0 bs) =
      ProofLib.Arm64.V4.mcfgOfBase base entry bs := by
  unfold ProofLib.Arm64.V4.mcfgOfBase; congr 1
  have aux : ∀ (i : Nat) (l : List Arm64AtomBlockHint),
      (mapIdxFast (markDeadBlockHint deadIds) i l).map
        (fun h => { addr := base + BitVec.ofNat 64 h.off, insns := [], staticPcs := [] :
          ProofLib.V4.MachBlock Arm64.Instr }) =
      l.map (fun h => { addr := base + BitVec.ofNat 64 h.off, insns := [], staticPcs := [] }) := by
    intro i l; induction l generalizing i with
    | nil => rfl
    | cons x _ ih =>
      simp only [mapIdxFast, List.map_cons, (markDeadBlockHint_fields deadIds _ x).1, ih]
  exact aux 0 bs

private theorem checkArm64AtomBlockInsnsFastLoop_markDead
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (deadIds : List Nat) (mcfg0 : ProofLib.V4.MachCFG Arm64.Instr)
    (initFreeSlots : List Int)
    (entryLocs : BlockId → ProofLib.V4.L1.LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → ProofLib.V4.L1.PreservedMap Arm64Loc)
    (blkRetState : BlockId → ProofLib.V4.L1.SavedLocState)
    (localBaseOff : Option Int) (anyBlkD64 : Bool) (forbidTpidr : Bool) (term : Term)
    (count curOff : Nat) (prevWord : Option (BitVec 32)) (remBytes : List (BitVec 8))
    (st : ProofLib.Arm64.V4.Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op) :
    ProofLib.Arm64.V4.checkArm64AtomBlockInsnsFastLoop atom ccTable cc (markDeadHints hints deadIds)
        mcfg0 initFreeSlots entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64
        forbidTpidr term count curOff prevWord remBytes st freeSlots d64Spills remOps =
      ProofLib.Arm64.V4.checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints mcfg0 initFreeSlots
        entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term
        count curOff prevWord remBytes st freeSlots d64Spills remOps := by
  rcases hints with
    ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21⟩
  let H0 : Arm64AtomHints :=
    ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21⟩
  let H1 : Arm64AtomHints := markDeadHints H0 deadIds
  have hTailJump26 : ∀ a b c d e f g h i j,
      ProofLib.Arm64.V4.checkArm64AtomTailJump26Rem a b H1 c d e f g h i j =
      ProofLib.Arm64.V4.checkArm64AtomTailJump26Rem a b H0 c d e f g h i j := by
    intros
    unfold ProofLib.Arm64.V4.checkArm64AtomTailJump26Rem
      ProofLib.Arm64.V4.checkArm64AtomTailJump26AllocRem
    simp only [H1, H0, markDeadHints, checkTermFreeSlots_markDead]
  have hJumpTable : ∀ a b c d e f g h i j k l m,
      ProofLib.Arm64.V4.checkArm64AtomJumpTableRem a b H1 c d e f g h i j k l m =
      ProofLib.Arm64.V4.checkArm64AtomJumpTableRem a b H0 c d e f g h i j k l m := by intros; rfl
  have hSingleAdrp : ∀ a b c d e f g h i,
      ProofLib.Arm64.V4.checkArm64AtomSingleAdrpRem a b H1 c d e f g h i =
      ProofLib.Arm64.V4.checkArm64AtomSingleAdrpRem a b H0 c d e f g h i := by intros; rfl
  have hAdrpAdd : ∀ a b c d e f g h i,
      ProofLib.Arm64.V4.checkArm64AtomAdrpAddRem a b H1 c d e f g h i =
      ProofLib.Arm64.V4.checkArm64AtomAdrpAddRem a b H0 c d e f g h i := by intros; rfl
  have hSingleAddLo12 : ∀ a b c d e f g h i,
      ProofLib.Arm64.V4.checkArm64AtomSingleAddLo12Rem a b H1 c d e f g h i =
      ProofLib.Arm64.V4.checkArm64AtomSingleAddLo12Rem a b H0 c d e f g h i := by intros; rfl
  have hStandalone : ∀ a b c d e f g h i,
      ProofLib.Arm64.V4.checkArm64AtomStandaloneRelocRem a b H1 c d e f g h i =
      ProofLib.Arm64.V4.checkArm64AtomStandaloneRelocRem a b H0 c d e f g h i := by intros; rfl
  have hLdstLo12 : ∀ a b c d e f g h i,
      ProofLib.Arm64.V4.checkArm64AtomLdstLo12Rem a b H1 c d e f g h i =
      ProofLib.Arm64.V4.checkArm64AtomLdstLo12Rem a b H0 c d e f g h i := by intros; rfl
  have hLdstLo12Ext : ∀ a b c d e f g h i,
      ProofLib.Arm64.V4.checkArm64AtomLdstLo12ExtRem a b H1 c d e f g h i =
      ProofLib.Arm64.V4.checkArm64AtomLdstLo12ExtRem a b H0 c d e f g h i := by intros; rfl
  have hAdrpGot : ∀ a b c d e f g h i,
      ProofLib.Arm64.V4.checkArm64AtomAdrpGotRem a b H1 c d e f g h i =
      ProofLib.Arm64.V4.checkArm64AtomAdrpGotRem a b H0 c d e f g h i := by intros; rfl
  have hGotPair : ∀ a b c d e f g,
      ProofLib.Arm64.V4.checkArm64AtomGotPairRem a b H1 c d e f g =
      ProofLib.Arm64.V4.checkArm64AtomGotPairRem a b H0 c d e f g := by intros; rfl
  have hGotLdr : ∀ a b c d e f g h i,
      ProofLib.Arm64.V4.checkArm64AtomGotLdrRem a b H1 c d e f g h i =
      ProofLib.Arm64.V4.checkArm64AtomGotLdrRem a b H0 c d e f g h i := by intros; rfl
  have hTlsDesc : ∀ a b c d e,
      ProofLib.Arm64.V4.checkArm64AtomTlsDesc a b H1 c d e =
      ProofLib.Arm64.V4.checkArm64AtomTlsDesc a b H0 c d e := by intros; rfl
  have hCall26Ops : ∀ a b c d e f g,
      ProofLib.Arm64.V4.checkArm64AtomCall26OpsRem a b H1 c d e f g =
      ProofLib.Arm64.V4.checkArm64AtomCall26OpsRem a b H0 c d e f g := by intros; rfl
  have hTailBrFast : ∀ a b c d e f g,
      ProofLib.Arm64.V4.checkArm64AtomTailBrFast a b H1 c d e f g =
      ProofLib.Arm64.V4.checkArm64AtomTailBrFast a b H0 c d e f g := by intros; rfl
  have hSwitchFast : ∀ a b c d e f g h i j k,
      ProofLib.Arm64.V4.checkArm64AtomSwitchFast a H1 b c d e f g h i j k =
      ProofLib.Arm64.V4.checkArm64AtomSwitchFast a H0 b c d e f g h i j k := by intros; rfl
  have hNonRelocFast : ∀ a b c d e f g h i j k l m n o,
      ProofLib.Arm64.V4.checkArm64AtomNonRelocStepFast a b c H1 d e f g h i j k l m n o =
      ProofLib.Arm64.V4.checkArm64AtomNonRelocStepFast a b c H0 d e f g h i j k l m n o := by intros; rfl
  have hFree : ∀ a b c,
      ProofLib.Arm64.V4.checkTermFreeSlots H1.blocks a b c =
      ProofLib.Arm64.V4.checkTermFreeSlots H0.blocks a b c := by intros; exact checkTermFreeSlots_markDead ..
  have hD64 : ∀ a b,
      ProofLib.Arm64.V4.checkTermD64Spills H1.blocks a b =
      ProofLib.Arm64.V4.checkTermD64Spills H0.blocks a b := by intros; exact checkTermD64Spills_markDead ..
  change ProofLib.Arm64.V4.checkArm64AtomBlockInsnsFastLoop atom ccTable cc H1 mcfg0 initFreeSlots
      entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term count curOff
      prevWord remBytes st freeSlots d64Spills remOps =
    ProofLib.Arm64.V4.checkArm64AtomBlockInsnsFastLoop atom ccTable cc H0 mcfg0 initFreeSlots
      entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term count curOff
      prevWord remBytes st freeSlots d64Spills remOps
  induction count using Nat.strongRecOn
      generalizing curOff prevWord remBytes st freeSlots d64Spills remOps with
  | ind count ih =>
    match count with
    | 0 =>
      unfold ProofLib.Arm64.V4.checkArm64AtomBlockInsnsFastLoop
      simp only [hFree, hD64]
    | n + 1 =>
      have ih_n := ih n (by omega)
      unfold ProofLib.Arm64.V4.checkArm64AtomBlockInsnsFastLoop
      dsimp only
      have rwStep : ∀ (m : Nat), m < n + 1 → ∀ a b c d e f g,
          ProofLib.Arm64.V4.checkArm64AtomBlockInsnsFastLoop atom ccTable cc H1 mcfg0 initFreeSlots
            entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term m a b c
            d e f g =
          ProofLib.Arm64.V4.checkArm64AtomBlockInsnsFastLoop atom ccTable cc H0 mcfg0 initFreeSlots
            entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 forbidTpidr term m a b c
            d e f g := fun m hm => ih m hm
      simp only [hTailJump26, hJumpTable, hSingleAdrp, hAdrpAdd, hSingleAddLo12, hStandalone,
        hLdstLo12, hLdstLo12Ext, hAdrpGot, hGotPair, hGotLdr, hTlsDesc, hCall26Ops,
        hTailBrFast, hSwitchFast, hNonRelocFast, hFree, hD64]
      cases AtomSep.ObjLink.relocSiteAt atom.relocs curOff with
      | some r =>
        dsimp only
        cases remOps with
        | nil =>
          cases n with
          | zero => dsimp only; simp only [ih_n]
          | succ n1 => have ih_n1 := rwStep n1 (by omega); dsimp only; simp only [ih_n, ih_n1]
        | cons _ _ =>
          cases n with
          | zero => dsimp only; simp only [ih_n]
          | succ n1 =>
            have ih_n1 := rwStep n1 (by omega)
            cases n1 with
            | zero => dsimp only; simp only [ih_n, ih_n1]
            | succ n2 =>
              cases n2 with
              | zero => dsimp only; simp only [ih_n, ih_n1]
              | succ n3 =>
                have ih_n3 := rwStep n3 (by omega)
                dsimp only; simp only [ih_n, ih_n1, ih_n3]
      | none =>
        rcases remBytes with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, remRest⟩⟩⟩⟩
        · rfl
        · rfl
        · rfl
        · rfl
        · dsimp only
          cases Arm64.decode (b3 ++ b2 ++ b1 ++ b0) with
          | none => rfl
          | some insn =>
            dsimp only
            cases n with
            | zero => dsimp only; simp only [ih_n]
            | succ m =>
              dsimp only
              cases ProofLib.Arm64.V4.checkArm64AtomNonRelocStepFast atom ccTable cc H0
                  localBaseOff anyBlkD64 forbidTpidr (m + 1) curOff (b3 ++ b2 ++ b1 ++ b0)
                  remRest insn st freeSlots d64Spills remOps with
              | step1 st' fs' d64' opsRest => exact ih (m + 1) (by omega) ..
              | probe5 remRest20 st' opsRest =>
                dsimp only; split
                · exact ih _ (by omega) ..
                · rfl
              | goMulti extra remAfter st' fs' =>
                dsimp only; split <;> first | rfl | exact ih _ (by omega) ..
              | fail => rfl

private theorem checkArm64AtomBlockInsns_markDead
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (deadIds : List Nat) (mcfg0 : ProofLib.V4.MachCFG Arm64.Instr)
    (initFreeSlots : List Int) (term : Term) (count curOff : Nat)
    (st : ProofLib.Arm64.V4.Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op) :
    ProofLib.Arm64.V4.checkArm64AtomBlockInsns atom ccTable cc (markDeadHints hints deadIds)
        mcfg0 initFreeSlots term count curOff st freeSlots d64Spills remOps =
      ProofLib.Arm64.V4.checkArm64AtomBlockInsns atom ccTable cc hints mcfg0 initFreeSlots
        term count curOff st freeSlots d64Spills remOps := by
  have h1 : (fun (b : BlockId) =>
      ((mapIdxFast (markDeadBlockHint deadIds) 0 hints.blocks)[b]?.map
        Arm64AtomBlockHint.entryLocs).getD []) =
      (fun (b : BlockId) => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []) := by
    funext b; rw [mapIdxFast_getElem?]; cases hints.blocks[b]? with
    | none => rfl | some bh => simp only [Option.map_some, (markDeadBlockHint_fields deadIds _ bh).2.1]
  have h2 : (fun (b : BlockId) =>
      ((mapIdxFast (markDeadBlockHint deadIds) 0 hints.blocks)[b]?.map
        Arm64AtomBlockHint.spOff).getD 0) =
      (fun (b : BlockId) => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0) := by
    funext b; rw [mapIdxFast_getElem?]; cases hints.blocks[b]? with
    | none => rfl | some bh => simp only [Option.map_some, (markDeadBlockHint_fields deadIds _ bh).2.2.1]
  have h3 : (fun (b : BlockId) =>
      ((mapIdxFast (markDeadBlockHint deadIds) 0 hints.blocks)[b]?.map
        Arm64AtomBlockHint.saved).getD []) =
      (fun (b : BlockId) => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []) := by
    funext b; rw [mapIdxFast_getElem?]; cases hints.blocks[b]? with
    | none => rfl | some bh => simp only [Option.map_some, (markDeadBlockHint_fields deadIds _ bh).2.2.2.1]
  have h4 : (fun (b : BlockId) =>
      ((mapIdxFast (markDeadBlockHint deadIds) 0 hints.blocks)[b]?.map
        Arm64AtomBlockHint.retState).getD .inReg) =
      (fun (b : BlockId) => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg) := by
    funext b; rw [mapIdxFast_getElem?]; cases hints.blocks[b]? with
    | none => rfl | some bh => simp only [Option.map_some, (markDeadBlockHint_fields deadIds _ bh).2.2.2.2.1]
  unfold ProofLib.Arm64.V4.checkArm64AtomBlockInsns
  dsimp only [markDeadHints]
  rw [h1, h2, h3, h4, any_d64Spills_markDead]
  split
  · exact checkArm64AtomBlockInsnsFastLoop_markDead ..
  · split
    · rfl
    · split <;> exact checkArm64AtomBlockInsnsFastLoop_markDead ..

/-- Soundness of marking unreachable blocks dead in a verified `checkArm64Atom` certificate. -/
theorem checkArm64Atom_markDead (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (deadIds : List Nat)
    (hEntry : deadIds.contains fn.entry = false)
    (hOk : checkArm64Atom atom ccTable hints fn = true) :
    checkArm64Atom atom ccTable (markDeadHints hints deadIds) (markDeadFn fn deadIds) = true := by
  unfold checkArm64Atom at hOk ⊢
  dsimp only [markDeadFn]
  change (match ccTable.lookup fn.cc with | none => false | some cc => _) = true
  cases hcc : ccTable.lookup fn.cc with
  | none => simp [hcc] at hOk
  | some cc =>
    simp only [hcc, Bool.and_eq_true] at hOk ⊢
    rcases hOk with ⟨hHdr, hBlks⟩
    constructor
    · unfold ProofLib.Arm64.V4.checkArm64AtomHeaderFor at hHdr ⊢
      dsimp only [markDeadHints]
      rw [mapIdxFast_length, mapIdxFast_length, mapIdxFast_getElem?, mapIdxFast_getElem?]
      simp only [Nat.zero_add]
      cases hhe : hints.blocks[fn.entry]? <;> cases hbe : fn.blocks[fn.entry]? <;>
        simp only [hhe, hbe, Option.map_none, Option.map_some] at hHdr ⊢
      · exact hHdr
      · exact hHdr
      · exact hHdr
      · simp only [markDeadBlockHint, markDeadBlock, hEntry, Bool.false_eq_true, ↓reduceIte]
        exact hHdr
    · dsimp only [markDeadHints]
      rw [mcfgOfBase_markDead]
      have aux : ∀ (i : Nat) (hs : List Arm64AtomBlockHint) (bs : List V4Block),
          ProofLib.Arm64.V4.checkArm64AtomBlocksAux atom ccTable cc hints
            (ProofLib.Arm64.V4.mcfgOfBase 0#64 fn.entry hints.blocks)
            (ProofLib.Arm64.V4.frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
            hs bs = true →
          ProofLib.Arm64.V4.checkArm64AtomBlocksAux atom ccTable cc (markDeadHints hints deadIds)
            (ProofLib.Arm64.V4.mcfgOfBase 0#64 fn.entry hints.blocks)
            (ProofLib.Arm64.V4.frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
            (mapIdxFast (markDeadBlockHint deadIds) i hs)
            (mapIdxFast (markDeadBlock deadIds) i bs) = true := by
        intro i hs bs
        induction hs generalizing i bs with
        | nil =>
          cases bs with
          | nil => intro _; rfl
          | cons _ _ => intro h; simp [ProofLib.Arm64.V4.checkArm64AtomBlocksAux] at h
        | cons h hs ih =>
          cases bs with
          | nil => intro h; simp [ProofLib.Arm64.V4.checkArm64AtomBlocksAux] at h
          | cons b bs =>
            intro hAll
            simp only [mapIdxFast, ProofLib.Arm64.V4.checkArm64AtomBlocksAux, Bool.and_eq_true] at hAll ⊢
            refine ⟨?_, ih (i + 1) bs hAll.2⟩
            have hb := hAll.1
            dsimp only [markDeadBlockHint, markDeadBlock]
            by_cases hd : deadIds.contains i
            · simp only [hd, ↓reduceIte, ProofLib.Arm64.V4.checkArm64AtomBlock,
                List.isEmpty_nil, Bool.and_true]
              unfold ProofLib.Arm64.V4.checkArm64AtomBlock at hb
              by_cases hhd : h.dead
              · simp only [hhd, ↓reduceIte, Bool.and_eq_true] at hb; exact hb.1.1
              · simp only [hhd, Bool.false_eq_true, ↓reduceIte] at hb
                by_cases hst : h.stop
                · simp [hst] at hb
                · simp [hst]
            · simp only [hd, Bool.false_eq_true, ↓reduceIte]
              unfold ProofLib.Arm64.V4.checkArm64AtomBlock at hb ⊢
              by_cases hhd : h.dead
              · simp only [hhd, ↓reduceIte] at hb ⊢; exact hb
              · simp only [hhd, Bool.false_eq_true, ↓reduceIte] at hb ⊢
                by_cases hst : h.stop
                · simp [hst] at hb
                · simp only [hst, Bool.false_eq_true, ↓reduceIte] at hb ⊢
                  cases hu : ProofLib.Arm64.V4.checkArm64AtomUndefLocs cc h.undefLocs
                      { locMap := h.entryLocs, spOffset := h.spOff, savedMap := h.saved,
                        retState := h.retState, spills := hints.spills } b.ops with
                  | none => simp [hu] at hb
                  | some p =>
                    simp only [hu] at hb
                    have hu' : ProofLib.Arm64.V4.checkArm64AtomUndefLocs cc h.undefLocs
                        { locMap := h.entryLocs, spOffset := h.spOff, savedMap := h.saved,
                          retState := h.retState, spills := (markDeadHints hints deadIds).spills }
                        b.ops = some p := hu
                    rw [hu']
                    dsimp only
                    rw [checkArm64AtomBlockInsns_markDead]
                    exact hb
      exact aux 0 hints.blocks fn.blocks hBlks

/-- Marking blocks dead preserves `checkAtomNoTpidr`. -/
theorem checkAtomNoTpidr_markDead (atom : CodeAtom) (hints : Arm64AtomHints)
    (deadIds : List Nat) (hOk : checkAtomNoTpidr atom hints = true) :
    checkAtomNoTpidr atom (markDeadHints hints deadIds) = true := by
  unfold checkAtomNoTpidr at hOk ⊢
  dsimp only [markDeadHints]
  simp only [List.all_eq_true] at hOk ⊢
  intro bh' hmem
  rcases mem_mapIdxFast hmem with ⟨k, hk, rfl⟩
  have hbh := hOk hints.blocks[k] (List.getElem_mem hk)
  dsimp only [markDeadBlockHint]
  split
  · simp
  · exact hbh

/-- Marking blocks dead preserves `fnUsesTlsBase = false`. -/
theorem fnUsesTlsBase_markDead (fn : V4Fn) (deadIds : List Nat)
    (h : fnUsesTlsBase fn = false) :
    fnUsesTlsBase (markDeadFn fn deadIds) = false := by
  unfold fnUsesTlsBase at h ⊢
  dsimp only [markDeadFn]
  have aux : ∀ idx (bs : List V4Block),
      (bs.any fun b => b.ops.any ProofLib.Arm64.V4.opUsesTlsBase) = false →
      ((mapIdxFast (markDeadBlock deadIds) idx bs).any
        fun b => b.ops.any ProofLib.Arm64.V4.opUsesTlsBase) = false := by
    intro idx bs
    induction bs generalizing idx with
    | nil => intro _; rfl
    | cons b bs ih =>
      intro hbs
      simp only [mapIdxFast, List.any_cons, Bool.or_eq_false_iff] at hbs ⊢
      refine ⟨?_, ih (idx + 1) hbs.2⟩
      unfold markDeadBlock; split
      · rfl
      · exact hbs.1
  exact aux 0 fn.blocks h

/-- O(1) L2 block lookup for a live block of `markDeadFn fn1 deadIds`. -/
theorem raiseFn_markDead_getElem? (fn1 : V4Fn) (deadIds : List Nat) (bid : BlockId)
    {b1 b2 : V4Block}
    (hLive : deadIds.contains bid = false)
    (h1 : fn1.blocks[bid]? = some b1)
    (h2 : ProofLib.V4.L2.raiseBlock .erased {} b1 = b2) :
    (ProofLib.V4.L2.raiseFn .erased (markDeadFn fn1 deadIds) {}).blocks[bid]? = some b2 := by
  refine ProofLib.V4.L2.raiseFn_blocks_getElem?_eq_of_raiseBlock
    .erased (markDeadFn fn1 deadIds) {} bid (Or.inl rfl) ?_ h2
  dsimp only [markDeadFn]
  rw [mapIdxFast_getElem?, h1]
  simp only [Nat.zero_add, Option.map_some, markDeadBlock, hLive, Bool.false_eq_true, ↓reduceIte]

/-! ## 2. Generic `ElimBupd` / `ElimUninit` Lemmas for `wpBlockTerm` & `wpOps` -/

/-- Decidable check that `ops` starts with zero or more `.pure` ops followed by a `|==>`-absorbing
    op (`.load`, `.store`, `.call`, or `.callInd`). -/
@[expose] def opsStartsWithPureThenBupd : List Op → Bool
  | .load _ _ :: _ | .store _ _ _ :: _ | .call _ _ _ :: _ | .callInd _ _ _ :: _ => true
  | .pure _ _ :: rest => opsStartsWithPureThenBupd rest
  | _ => false

/-- Decidable check that `ops` starts with zero or more `.pure` ops followed by an `ElimUninit` op
    (`.load` or `.call`). -/
@[expose] def opsStartsWithPureThenUninit : List Op → Bool
  | .load _ _ :: _ | .call _ _ _ :: _ => true
  | .pure _ _ :: rest => opsStartsWithPureThenUninit rest
  | _ => false

/-- Decidable check that every op in `ops` is `.pure`. -/
@[expose] def opsAllPure : List Op → Bool
  | [] => true
  | .pure _ _ :: rest => opsAllPure rest
  | _ => false

theorem elimBupd_ite {c : Prop} [Decidable c] {A B : SepProp}
    [hA : AtomSep.IPM.ElimBupd A] [hB : AtomSep.IPM.ElimBupd B] :
    AtomSep.IPM.ElimBupd (if c then A else B) := by
  split
  · exact hA
  · exact hB

theorem elimUninit_ite {c : Prop} [Decidable c] {A B : SepProp}
    [hA : AtomSep.IPM.ElimUninit A] [hB : AtomSep.IPM.ElimUninit B] :
    AtomSep.IPM.ElimUninit (if c then A else B) := by
  split
  · exact hA
  · exact hB

/-- Lift `ElimBupd` on a block's `wpOps` body to `wpBlockTerm` under `progArch arm64V4Arch`. -/
theorem elimBupd_wpBlockTerm_prog_of_blk {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {bid : BlockId} {args : List Val} {blk : V4Block}
    (hBlk : fn.blocks[bid]? = some blk)
    (hOps : AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit blk.ops
        args.reverse
        (fun env' => wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext bid
          (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg fn ab post
            tailPost onExit)
          post tailPost blk.term env'))) :
    AtomSep.IPM.ElimBupd
      (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg fn ab post
        tailPost onExit bid args) := ⟨by
  refine Entails.trans
    (bupd_mono (ProofLib.V4.wpBlockTerm_elim (progArch arm64V4Arch .erased P ext cfg onExit) .erased
      ext cfg fn ab post tailPost onExit bid args)) ?_
  refine Entails.trans ?_
    (ProofLib.V4.wpBlockTerm_unfold (progArch arm64V4Arch .erased P ext cfg onExit) .erased
      ext cfg fn ab post tailPost onExit bid args)
  dsimp only [wpBlockStep]; rw [hBlk]
  have hLeak : (progArch arm64V4Arch .erased P ext cfg onExit).emitLeak .erased (.blockEntry bid) =
      emp := rfl
  rw [hLeak]; change (|==> (emp ∗ _)) ⊢ emp ∗ _; rw [emp_sepConj]
  exact hOps.elim_bupd⟩

/-- Lift `ElimUninit` on a block's `wpOps` body to `wpBlockTerm` under `progArch arm64V4Arch`. -/
theorem elimUninit_wpBlockTerm_prog_of_blk {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {bid : BlockId} {args : List Val} {blk : V4Block}
    (hBlk : fn.blocks[bid]? = some blk)
    (hOps : AtomSep.IPM.ElimUninit
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit blk.ops
        args.reverse
        (fun env' => wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext bid
          (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg fn ab post
            tailPost onExit)
          post tailPost blk.term env'))) :
    AtomSep.IPM.ElimUninit
      (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg fn ab post
        tailPost onExit bid args) := ⟨fun addr n F h => by
  refine Entails.trans ?_
    (ProofLib.V4.wpBlockTerm_unfold (progArch arm64V4Arch .erased P ext cfg onExit) .erased
      ext cfg fn ab post tailPost onExit bid args)
  dsimp only [wpBlockStep]; rw [hBlk]
  have hLeak : (progArch arm64V4Arch .erased P ext cfg onExit).emitLeak .erased (.blockEntry bid) =
      emp := rfl
  rw [hLeak]; change (ptsToUninit addr n ∗ F) ⊢ emp ∗ _; rw [emp_sepConj]
  refine hOps.elim_uninit addr n F fun bs hlen => ?_
  have h1 := Entails.trans (h bs hlen)
    (ProofLib.V4.wpBlockTerm_elim (progArch arm64V4Arch .erased P ext cfg onExit) .erased
      ext cfg fn ab post tailPost onExit bid args)
  dsimp only [wpBlockStep] at h1; rw [hBlk, hLeak] at h1
  change (ptsTo addr .full bs ∗ F) ⊢ emp ∗ _ at h1; rw [emp_sepConj] at h1
  exact h1⟩

/-- Lift `ElimBupd` on a block's `wpOps` body to `wpBlockTerm` under raw `arm64V4Arch`. -/
theorem elimBupd_wpBlockTerm_arm64_of_blk {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {bid : BlockId} {args : List Val} {blk : V4Block}
    (hBlk : fn.blocks[bid]? = some blk)
    (hOps : AtomSep.IPM.ElimBupd
      (wpOps arm64V4Arch .erased ext cfg ab onExit blk.ops args.reverse
        (fun env' => wpTerm arm64V4Arch .erased ext bid
          (wpBlockTerm arm64V4Arch .erased ext cfg fn ab post tailPost onExit)
          post tailPost blk.term env'))) :
    AtomSep.IPM.ElimBupd
      (wpBlockTerm arm64V4Arch .erased ext cfg fn ab post tailPost onExit bid args) := ⟨by
  refine Entails.trans
    (bupd_mono (ProofLib.V4.wpBlockTerm_elim arm64V4Arch .erased
      ext cfg fn ab post tailPost onExit bid args)) ?_
  refine Entails.trans ?_
    (ProofLib.V4.wpBlockTerm_unfold arm64V4Arch .erased
      ext cfg fn ab post tailPost onExit bid args)
  dsimp only [wpBlockStep]; rw [hBlk, arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ emp ∗ _; rw [emp_sepConj]
  exact hOps.elim_bupd⟩

/-- Lift `ElimUninit` on a block's `wpOps` body to `wpBlockTerm` under raw `arm64V4Arch`. -/
theorem elimUninit_wpBlockTerm_arm64_of_blk {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {bid : BlockId} {args : List Val} {blk : V4Block}
    (hBlk : fn.blocks[bid]? = some blk)
    (hOps : AtomSep.IPM.ElimUninit
      (wpOps arm64V4Arch .erased ext cfg ab onExit blk.ops args.reverse
        (fun env' => wpTerm arm64V4Arch .erased ext bid
          (wpBlockTerm arm64V4Arch .erased ext cfg fn ab post tailPost onExit)
          post tailPost blk.term env'))) :
    AtomSep.IPM.ElimUninit
      (wpBlockTerm arm64V4Arch .erased ext cfg fn ab post tailPost onExit bid args) := ⟨fun addr n F h => by
  refine Entails.trans ?_
    (ProofLib.V4.wpBlockTerm_unfold arm64V4Arch .erased
      ext cfg fn ab post tailPost onExit bid args)
  dsimp only [wpBlockStep]; rw [hBlk, arm64V4Arch.emitLeak_erased]
  change (ptsToUninit addr n ∗ F) ⊢ emp ∗ _; rw [emp_sepConj]
  refine hOps.elim_uninit addr n F fun bs hlen => ?_
  have h1 := Entails.trans (h bs hlen)
    (ProofLib.V4.wpBlockTerm_elim arm64V4Arch .erased
      ext cfg fn ab post tailPost onExit bid args)
  dsimp only [wpBlockStep] at h1; rw [hBlk, arm64V4Arch.emitLeak_erased] at h1
  change (ptsTo addr .full bs ∗ F) ⊢ emp ∗ _ at h1; rw [emp_sepConj] at h1
  exact h1⟩

/-- Generic `ElimBupd` for `wpOps` under `progArch arm64V4Arch` starting with `.pure*` then
    `.load`/`.store`/`.call`/`.callInd`. -/
theorem elimBupd_wpOps_prog_of_pureThenBupd {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {k : List Val → SepProp} :
    ∀ (ops : List Op) (env : List Val),
      opsStartsWithPureThenBupd ops = true →
      AtomSep.IPM.ElimBupd
        (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit ops env k)
  | .load w av :: rest, env, _ => instElimBupdArm64ProgWpOpsLoad P ext cfg ab onExit w av rest env k
  | .store w av vv :: rest, env, _ => instElimBupdArm64WpOpsStore P ext cfg ab onExit w av vv rest env k
  | .call sym cc avs :: rest, env, _ => instElimBupdArm64WpOpsProgCall P ext cfg ab onExit sym cc avs rest env k
  | .callInd tgt cc avs :: rest, env, _ => instElimBupdArm64WpOpsProgCallInd P ext cfg ab onExit tgt cc avs rest env k
  | .pure pop argVars :: rest, env, h =>
      @instElimBupdArm64WpOpsPure P ext cfg ab onExit pop argVars rest env k
        (elimBupd_wpOps_prog_of_pureThenBupd rest
          (evalCorePureOp (arm64V4Arch.symAddr ext) ab (arm64V4Arch.tlsBase cfg) pop
            (envGetList env argVars) :: env) h)
  | [], _, h => by simp [opsStartsWithPureThenBupd] at h
  | .syscall _ _ :: _, _, h => by simp [opsStartsWithPureThenBupd] at h
  | .undef _ :: _, _, h => by simp [opsStartsWithPureThenBupd] at h
  | .assert _ :: _, _, h => by simp [opsStartsWithPureThenBupd] at h
  | .isaRaw _ _ :: _, _, h => by simp [opsStartsWithPureThenBupd] at h
  | .loadAtm _ _ _ :: _, _, h => by simp [opsStartsWithPureThenBupd] at h
  | .storeAtm _ _ _ _ :: _, _, h => by simp [opsStartsWithPureThenBupd] at h

/-- Generic `ElimBupd` for `wpOps` under `progArch arm64V4Arch` when all ops are `.pure`. -/
theorem elimBupd_wpOps_prog_of_allPure {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {k : List Val → SepProp} :
    ∀ (ops : List Op) (env : List Val),
      opsAllPure ops = true →
      (∀ env', AtomSep.IPM.ElimBupd (k env')) →
      AtomSep.IPM.ElimBupd
        (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit ops env k)
  | [], env, _, hk => @instElimBupdArm64WpOpsNil P ext cfg ab onExit env k (hk env)
  | .pure pop argVars :: rest, env, h, hk =>
      @instElimBupdArm64WpOpsPure P ext cfg ab onExit pop argVars rest env k
        (elimBupd_wpOps_prog_of_allPure rest
          (evalCorePureOp (arm64V4Arch.symAddr ext) ab (arm64V4Arch.tlsBase cfg) pop
            (envGetList env argVars) :: env) h hk)
  | .load _ _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .store _ _ _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .call _ _ _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .callInd _ _ _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .syscall _ _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .undef _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .assert _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .isaRaw _ _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .loadAtm _ _ _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .storeAtm _ _ _ _ :: _, _, h, _ => by simp [opsAllPure] at h

/-- Generic `ElimUninit` for `wpOps` under `progArch arm64V4Arch` starting with `.pure*` then
    `.load` or `.call`. -/
theorem elimUninit_wpOps_prog_of_pureThenUninit {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {k : List Val → SepProp} :
    ∀ (ops : List Op) (env : List Val),
      opsStartsWithPureThenUninit ops = true →
      AtomSep.IPM.ElimUninit
        (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit ops env k)
  | .load w av :: rest, env, _ =>
      instElimUninitArm64ProgWpOpsLoad P ext cfg ab onExit w av rest env k
  | .call sym cc avs :: rest, env, _ =>
      instElimUninitArm64WpOpsProgCall P ext cfg ab onExit sym cc avs rest env k
  | .pure pop argVars :: rest, env, h =>
      @ProofLib.Core.V5.instElimUninitWpOpsPure SepProp
        (progArch arm64V4Arch .erased P ext cfg onExit) ext cfg ab onExit pop argVars rest env k
        (elimUninit_wpOps_prog_of_pureThenUninit rest
          (evalCorePureOp (arm64V4Arch.symAddr ext) ab (arm64V4Arch.tlsBase cfg) pop
            (envGetList env argVars) :: env) h)
  | [], _, h => by simp [opsStartsWithPureThenUninit] at h
  | .store _ _ _ :: _, _, h => by simp [opsStartsWithPureThenUninit] at h
  | .callInd _ _ _ :: _, _, h => by simp [opsStartsWithPureThenUninit] at h
  | .syscall _ _ :: _, _, h => by simp [opsStartsWithPureThenUninit] at h
  | .undef _ :: _, _, h => by simp [opsStartsWithPureThenUninit] at h
  | .assert _ :: _, _, h => by simp [opsStartsWithPureThenUninit] at h
  | .isaRaw _ _ :: _, _, h => by simp [opsStartsWithPureThenUninit] at h
  | .loadAtm _ _ _ :: _, _, h => by simp [opsStartsWithPureThenUninit] at h
  | .storeAtm _ _ _ _ :: _, _, h => by simp [opsStartsWithPureThenUninit] at h

/-- 1-liner `ElimBupd` for any `progArch` `wpBlockTerm` block starting with `.pure*` then
    `.load`/`.store`/`.call`/`.callInd`. -/
theorem elimBupd_wpBlockTerm_prog_of_pureThenBupd {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {bid : BlockId} {args : List Val} {blk : V4Block}
    (hBlk : fn.blocks[bid]? = some blk)
    (hOps : opsStartsWithPureThenBupd blk.ops = true := by decide) :
    AtomSep.IPM.ElimBupd
      (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg fn ab post
        tailPost onExit bid args) :=
  elimBupd_wpBlockTerm_prog_of_blk hBlk (elimBupd_wpOps_prog_of_pureThenBupd blk.ops args.reverse hOps)

/-- 1-liner `ElimUninit` for any `progArch` `wpBlockTerm` block starting with `.pure*` then
    `.load` or `.call`. -/
theorem elimUninit_wpBlockTerm_prog_of_pureThenUninit {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {bid : BlockId} {args : List Val} {blk : V4Block}
    (hBlk : fn.blocks[bid]? = some blk)
    (hOps : opsStartsWithPureThenUninit blk.ops = true := by decide) :
    AtomSep.IPM.ElimUninit
      (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg fn ab post
        tailPost onExit bid args) :=
  elimUninit_wpBlockTerm_prog_of_blk hBlk
    (elimUninit_wpOps_prog_of_pureThenUninit blk.ops args.reverse hOps)

/-- Step a `|==>` view shift into a `progArch` `wpOps (.pure ...)` goal whose continuation
    absorbs `|==>`. -/
theorem wpOps_progPure_bupd {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {pop : CorePureOp} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {Pre Mid : SepProp}
    [AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit rest
        (evalCorePureOp (arm64V4Arch.symAddr ext) ab (arm64V4Arch.tlsBase cfg) pop
          (envGetList env argVars) :: env) k)]
    (hUpd : Pre ⊢ |==> Mid)
    (hCont : Mid ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.pure pop argVars :: rest) env k) :
    Pre ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.pure pop argVars :: rest) env k :=
  Entails.trans hUpd (Entails.trans (bupd_mono hCont)
    (instElimBupdArm64WpOpsPure P ext cfg ab onExit pop argVars rest env k).elim_bupd)

/-- Absorb a leading `|==>` from the LHS when `[ElimBupd Q]`. -/
theorem bupd_elim_l {A R Q : SepProp} [h : AtomSep.IPM.ElimBupd Q]
    (hk : (A ∗ R) ⊢ Q) : ((|==> A) ∗ R) ⊢ Q :=
  Entails.trans (bupd_frame_r A R) (Entails.trans (bupd_mono hk) h.elim_bupd)

/-- Absorb a middle `|==>` from `(A ∗ (|==> B) ∗ R)` when `[ElimBupd Q]`. -/
theorem bupd_elim_mid {A B R Q : SepProp} [AtomSep.IPM.ElimBupd Q]
    (hk : (A ∗ B ∗ R) ⊢ Q) : (A ∗ (|==> B) ∗ R) ⊢ Q :=
  Entails.trans (by sep_perm : (A ∗ (|==> B) ∗ R) ⊢ (|==> B) ∗ A ∗ R)
    (bupd_elim_l (Entails.trans (by sep_perm : (B ∗ A ∗ R) ⊢ A ∗ B ∗ R) hk))

/-! ## 3. Canonical V5 ABI / `V4CallSpec` / Runtime Specs -/

/-- Populate `x0..x7` in `MachineRegs` from a concrete list of up to 8 GPR values. -/
@[expose] def regsOfGpr : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0, x1, x2, x3 }
  | [x0, x1, x2, x3, x4] => { (default : MachineRegs) with x0, x1, x2, x3, x4 }
  | [x0, x1, x2, x3, x4, x5] => { (default : MachineRegs) with x0, x1, x2, x3, x4, x5 }
  | [x0, x1, x2, x3, x4, x5, x6] => { (default : MachineRegs) with x0, x1, x2, x3, x4, x5, x6 }
  | [x0, x1, x2, x3, x4, x5, x6, x7] =>
    { (default : MachineRegs) with x0, x1, x2, x3, x4, x5, x6, x7 }
  | _ => default

/-- Populate `x0..x7` in `MachineRegs` via `List.getD` (total for arbitrary-length lists). -/
@[expose] def regsOfGprList (xs : List (BitVec 64)) : MachineRegs :=
  { (default : MachineRegs) with
    x0 := xs.getD 0 0#64
    x1 := xs.getD 1 0#64
    x2 := xs.getD 2 0#64
    x3 := xs.getD 3 0#64
    x4 := xs.getD 4 0#64
    x5 := xs.getD 5 0#64
    x6 := xs.getD 6 0#64
    x7 := xs.getD 7 0#64 }

theorem regsOfGpr_eq_regsOfGprList {xs : List (BitVec 64)} (hlen : xs.length ≤ 8) :
    regsOfGpr xs = regsOfGprList xs := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    first | rfl | (simp at hlen)

@[expose] def gprPre (abi : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  abi.pre (regsOfGpr xs)

@[expose] def gprPost0 (abi : AbiSpec) (xs _rs : List (BitVec 64)) : SepProp :=
  abi.post (regsOfGpr xs) default

@[expose] def gprPost1 (abi : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  abi.post (regsOfGpr xs)
    { (default : MachineRegs) with x0 := rs.getD 0 0#64 }

@[expose] def gprPost2 (abi : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  abi.post (regsOfGpr xs)
    { (default : MachineRegs) with
      x0 := rs.getD 0 0#64
      x1 := rs.getD 1 0#64 }

@[expose] def sretPre (abi : AbiSpec) (x8 : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  abi.pre { regsOfGpr xs with x8 := x8 }

@[expose] def sretPost (abi : AbiSpec) (x8 : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  abi.post { regsOfGpr xs with x8 := x8 } default

@[expose] def sretPreAtSp (abi : AbiSpec) (callerSp x8 : BitVec 64)
    (xs : List (BitVec 64)) : SepProp :=
  abi.pre { regsOfGpr xs with x8 := x8, sp := callerSp }

@[expose] def sretPostAtSp (abi : AbiSpec) (callerSp x8 : BitVec 64)
    (xs : List (BitVec 64)) : SepProp :=
  abi.post { regsOfGpr xs with x8 := x8, sp := callerSp } default

/-- Register a family of indirect call specifications `(tgt, cc, spec i)` in `Arm64EnvCtx`. -/
@[expose] def withCallIndFam {ι : Type _} (env : Arm64EnvCtx) (tgt : BitVec 64) (cc : CallConvId)
    (spec : ι → V4CallSpec SepProp) : Arm64EnvCtx :=
  { env with callsInd := fun a c sp => (a = tgt ∧ c = cc ∧ ∃ i, sp = spec i) ∨ env.callsInd a c sp }

/-- Generic symbol address resolver extracted directly from `Arm64AtomHints`
    (checking `callees`, then `syms`, then `dataRefs`). -/
@[expose] def symAddrOfHints (hints : Arm64AtomHints) (pl : LinkPlacement) (sym : SymId) :
    BitVec 64 :=
  match hints.callees.find? (fun d => d.sym == sym) with
  | some d => pl.resolveTarget d.target d.addend
  | none =>
    match hints.syms.find? (fun d => d.sym == sym) with
    | some d => pl.resolveTarget d.target d.addend
    | none =>
      match hints.dataRefs.find? (fun d => d.sym == sym) with
      | some d => pl.resolveTarget d.target d.addend - BitVec.ofInt 64 d.symAddend
      | none => 0#64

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

theorem symAddrOfHints_callee (hints : Arm64AtomHints) (pl : LinkPlacement)
    (hNd : (hints.callees.map Arm64AtomCalleeDesc.sym).Nodup)
    {d : Arm64AtomCalleeDesc} (hd : d ∈ hints.callees) :
    symAddrOfHints hints pl d.sym = pl.resolveTarget d.target d.addend := by
  unfold symAddrOfHints
  rw [find?_eq_some_of_mem_nodup hNd hd]

theorem symAddrOfHints_sym (hints : Arm64AtomHints) (pl : LinkPlacement)
    (hDisj : hints.syms.all (fun s => (hints.callees.find? (fun c => c.sym == s.sym)).isNone) = true)
    (hNd : (hints.syms.map Arm64AtomSymDesc.sym).Nodup)
    {d : Arm64AtomSymDesc} (hd : d ∈ hints.syms) :
    symAddrOfHints hints pl d.sym = pl.resolveTarget d.target d.addend := by
  unfold symAddrOfHints
  have hNone : hints.callees.find? (fun c => c.sym == d.sym) = none := by
    have h1 := List.all_eq_true.mp hDisj d hd
    cases hF : hints.callees.find? (fun c => c.sym == d.sym) with
    | none => rfl | some _ => rw [hF] at h1; cases h1
  rw [hNone, find?_eq_some_of_mem_nodup hNd hd]

theorem symAddrOfHints_dataRef (hints : Arm64AtomHints) (pl : LinkPlacement)
    (hDisjC : hints.dataRefs.all (fun r => (hints.callees.find? (fun c => c.sym == r.sym)).isNone) = true)
    (hDisjS : hints.dataRefs.all (fun r => (hints.syms.find? (fun s => s.sym == r.sym)).isNone) = true)
    (hNd : (hints.dataRefs.map Arm64DataRefDesc.sym).Nodup)
    {d : Arm64DataRefDesc} (hd : d ∈ hints.dataRefs) :
    symAddrOfHints hints pl d.sym + BitVec.ofInt 64 d.symAddend =
      pl.resolveTarget d.target d.addend := by
  unfold symAddrOfHints
  have hNoneC : hints.callees.find? (fun c => c.sym == d.sym) = none := by
    have h1 := List.all_eq_true.mp hDisjC d hd
    cases hF : hints.callees.find? (fun c => c.sym == d.sym) with
    | none => rfl | some _ => rw [hF] at h1; cases h1
  have hNoneS : hints.syms.find? (fun s => s.sym == d.sym) = none := by
    have h1 := List.all_eq_true.mp hDisjS d hd
    cases hF : hints.syms.find? (fun s => s.sym == d.sym) with
    | none => rfl | some _ => rw [hF] at h1; cases h1
  rw [hNoneC, hNoneS, find?_eq_some_of_mem_nodup hNd hd]
  bv_omega

theorem resolveTarget_sym_zero (pl : LinkPlacement) (name : String) :
    pl.resolveTarget (.sym name false) 0 = pl.symAddr name := by
  simp [LinkPlacement.resolveTarget]

theorem resolveTarget_atom_zero (pl : LinkPlacement) (id : AtomId) :
    pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  simp [LinkPlacement.resolveTarget]

/-- Refund-free `AbiSpec` for `__rust_dealloc(ptr, size, align)` preserving `(physAvail, slotsAvail)`. -/
@[expose] def freeBlockNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

#derive_abi_frames freeBlockNoRefundSpec

/-- Derive `freeBlockNoRefundSpec` from `freeBlockBudgetSpec` via `MallocngIface.Heap_mono`. -/
theorem dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req physAvail slotsAvail deallocSN : Nat)
    (hdealloc : ∀ (p : BitVec 64) (r pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p r pa sa deallocSN)) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req physAvail slotsAvail deallocSN) := by
  refine AbiCallOk.conseq
    (spec := freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail deallocSN)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (hdealloc ptr req physAvail slotsAvail)
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

/-- V5 `V4CallSpec` for `__rust_no_alloc_shim_is_unstable_v2` (0 args, 0 rets). -/
@[expose] def noAllocShimV4Spec (ccId : CallConvId) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 0 0 (fun _ => emp) (fun _ _ => emp)

theorem fnSpecAt_noAllocShimV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {ccId : CallConvId} {stackNeed : Nat}
    (hOk : AbiCallOk onExit entry ctx rustNoAllocShimSpec .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c 0 0 stackNeed .sysv)
        (noAllocShimV4Spec ccId)) :=
  fnSpecAt_of_abiCallOk_gpr (ccId := ccId) (nArgs := 0) (nRets := 0) (stackNeed := stackNeed)
    (Nat.zero_le _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk

/-- V5 `V4CallSpec` for `__rust_alloc(req, align) -> ptr` (`rdlAllocSpec`). -/
@[expose] def allocV4Spec (ccId : CallConvId)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 2 1
    (fun xs => match xs with
      | [req, align] =>
        ⌜1 ≤ req.toNat ∧ req.toNat ≤ MAX_MALLOC_REQ ∧ align.toNat ≤ 16 ∧ align.toNat ≤ req.toNat ∧
          mallocPhysCost req.toNat ≤ pa ∧ mallocSlotsCost req.toNat ≤ sa⌝ ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [req, _], [ptr] =>
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req.toNat ≤ USER_VA_LIMIT ∧
          ptr.toNat + req.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr req.toNat ∗ block ptr req.toNat ∗
        heap (pa - mallocPhysCost req.toNat) (sa - mallocSlotsCost req.toNat)
      | _, _ => ⌜False⌝)

theorem fnSpecAt_allocV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {ccId : CallConvId}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {pa sa allocSN stackNeed : Nat}
    (hStack : allocSN ≤ stackNeed)
    (hOk : AbiCallOk onExit entry ctx (rdlAllocSpec heap block pa sa allocSN) .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c 2 1 stackNeed .sysv)
        (allocV4Spec ccId heap block pa sa)) :=
  fnSpecAt_of_abiCallOk_gpr (ccId := ccId) (nArgs := 2) (nRets := 1) (stackNeed := stackNeed)
    hStack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk

/-- V5 `V4CallSpec` for refund-free `__rust_dealloc(ptr, size, align)`. -/
@[expose] def deallocV4Spec (ccId : CallConvId)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 3 0
    (fun xs => match xs with
      | [x0, _, _] => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ => heap pa sa)

theorem fnSpecAt_deallocV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {ccId : CallConvId}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {req pa sa deallocSN stackNeed : Nat}
    (hStack : deallocSN ≤ stackNeed)
    (hOk : AbiCallOk onExit entry ctx
      (freeBlockNoRefundSpec heap block ptr req pa sa deallocSN) .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c 3 0 stackNeed .sysv)
        (deallocV4Spec ccId heap block ptr req pa sa)) :=
  fnSpecAt_of_abiCallOk_gpr (ccId := ccId) (nArgs := 3) (nRets := 0) (stackNeed := stackNeed)
    hStack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk

/-- V5 `V4CallSpec` for `memcpy(dst, src, n)` into `ptsToUninit dst n`. -/
@[expose] def memcpyV4Spec (ccId : CallConvId) (dq : Dfrac) (srcBs : List (BitVec 8))
    (n : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 3 1
    (fun xs => match xs with
      | [dst, src, len] =>
        ⌜len.toNat = n ∧ srcBs.length = n ∧ dst.toNat + n ≤ 2 ^ 64 ∧ src.toNat + n ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst n ∗ ptsTo src dq srcBs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, src, _], [r0] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r0 = dst⌝
      | _, _ => ⌜False⌝)

theorem fnSpecAt_memcpyV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {ccId : CallConvId} {dq : Dfrac}
    {srcBs : List (BitVec 8)} {n stackNeed : Nat}
    (hOk : AbiCallOk onExit entry ctx (memcpyUninitSpec dq srcBs) .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c 3 1 stackNeed .sysv)
        (memcpyV4Spec ccId dq srcBs n)) :=
  fnSpecAt_of_abiCallOk_gpr (ccId := ccId) (nArgs := 3) (nRets := 1) (stackNeed := stackNeed)
    (Nat.zero_le _)
    (fun rb => by
      dsimp only [aapcs64GprVals, memcpyUninitSpec]
      exact pure_sepConj_elim_left fun ⟨hlen, hsrclen, hdst, hsrc⟩ => by
        rw [hlen]
        exact pure_sepConj_intro_left ⟨hsrclen, hdst, hsrc⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) hOk

/-- V5 `V4CallSpec` for `memcpy(dst, src, n)` overwriting initialized `ptsTo dst .full dstBs`. -/
@[expose] def memcpyFullV4Spec (ccId : CallConvId) (dq : Dfrac)
    (dstBs srcBs : List (BitVec 8)) (n : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 3 1
    (fun xs => match xs with
      | [dst, src, len] =>
        ⌜len.toNat = n ∧ dstBs.length = n ∧ srcBs.length = n ∧
          dst.toNat + n ≤ 2 ^ 64 ∧ src.toNat + n ≤ 2 ^ 64⌝ ∗
        ptsTo dst .full dstBs ∗ ptsTo src dq srcBs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, src, _], [r0] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r0 = dst⌝
      | _, _ => ⌜False⌝)

theorem fnSpecAt_memcpyFullV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {ccId : CallConvId} {dq : Dfrac}
    {dstBs srcBs : List (BitVec 8)} {n stackNeed : Nat}
    (hOk : AbiCallOk onExit entry ctx (memcpySpec dq dstBs srcBs) .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c 3 1 stackNeed .sysv)
        (memcpyFullV4Spec ccId dq dstBs srcBs n)) :=
  fnSpecAt_of_abiCallOk_gpr (ccId := ccId) (nArgs := 3) (nRets := 1) (stackNeed := stackNeed)
    (Nat.zero_le _)
    (fun rb => by
      dsimp only [aapcs64GprVals, memcpySpec]
      exact pure_sepConj_elim_left fun ⟨hlen, hdstlen, hsrclen, hdst, hsrc⟩ => by
        rw [hlen]
        exact pure_sepConj_intro_left ⟨hdstlen, hsrclen, hdst, hsrc⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) hOk

/-- V5 `V4CallSpec` for disjoint `memmove(dst, src, n)` into `ptsToUninit dst n`. -/
@[expose] def memmoveV4Spec (ccId : CallConvId) (dq : Dfrac) (srcBs : List (BitVec 8))
    (n : Nat) : V4CallSpec SepProp :=
  memcpyV4Spec ccId dq srcBs n

theorem fnSpecAt_memmoveV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {ccId : CallConvId} {dq : Dfrac}
    {srcBs : List (BitVec 8)} {n stackNeed : Nat}
    (hOk : AbiCallOk onExit entry ctx (memmoveUninitSpec dq srcBs) .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c 3 1 stackNeed .sysv)
        (memmoveV4Spec ccId dq srcBs n)) :=
  fnSpecAt_memcpyV4 hOk

/-- V5 `V4CallSpec` for disjoint `memmove(dst, src, n)` overwriting `ptsTo dst .full dstBs`. -/
@[expose] def memmoveFullV4Spec (ccId : CallConvId) (dq : Dfrac)
    (dstBs srcBs : List (BitVec 8)) (n : Nat) : V4CallSpec SepProp :=
  memcpyFullV4Spec ccId dq dstBs srcBs n

theorem fnSpecAt_memmoveFullV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {ccId : CallConvId} {dq : Dfrac}
    {dstBs srcBs : List (BitVec 8)} {n stackNeed : Nat}
    (hOk : AbiCallOk onExit entry ctx (memmoveSpec dq dstBs srcBs) .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c 3 1 stackNeed .sysv)
        (memmoveFullV4Spec ccId dq dstBs srcBs n)) :=
  fnSpecAt_memcpyFullV4 hOk

/-- Extract the full read-only byte slice of a relocation-free `RODataAtomLoaded`. -/
theorem roData_ptsTo_full {atom : ObjDataAtom} {pl : LinkPlacement}
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using
    roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := 0) (len := atom.size)
      (by omega) hrel hlen

/-- Duplicate a persistent `RODataAtomLoaded` into `Reaches` with its 64-bit non-wrap bound. -/
theorem reaches_with_roData {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {callerAtom : CodeAtom} {atom : ObjDataAtom} {pl : LinkPlacement}
    {ctx state : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hsplit : state ⊢ state ∗ ctx) (hcode : ctx ⊢ CodeAtomLoaded callerAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hk : let ctx' := ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes
      (ctx' ⊢ ctx) → (ctx' ⊢ CodeAtomLoaded callerAtom pl) →
      (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 →
      Reaches onExit pc (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) post)
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    Reaches onExit pc state post := by
  have hout : ctx ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono (Entails.trans hro (roDataAtomLoaded_bounds atom pl))
        (Entails.trans hro (roData_ptsTo_full hrel hlen)))
  have hpre : state ⊢ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes)) :=
    Entails.trans hsplit (Entails.trans (sepConj_mono_right state hout) (by sep_perm))
  refine Reaches.mono_pre hpre (Reaches.pure_left fun ⟨_, h48⟩ => ?_)
  have hsub : (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) ⊢ ctx :=
    sepConj_elim_left _ _
  exact hk hsub (Entails.trans hsub hcode) (by omega)

/-- Extract a pure proposition sitting in the 4th conjunct of a `Reaches` precondition. -/
theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) := by sep_perm
  rw [h]
  exact Reaches.pure_left hk

/-! ## 4. Pointer, Byte, Word, & `ptsToUninit` / `bupd` Helpers -/

/-- Pointer-addition non-wrap propagation: `(ptr + n1).toNat + n2 ≤ 2^64`. -/
theorem ptr_add_bnd {ptr : BitVec 64} {n1 n2 : Nat}
    (hbnd : ptr.toNat + (n1 + n2) ≤ 2 ^ 64) :
    (ptr + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
  by_cases hn2 : n2 = 0
  · subst hn2; have := (ptr + BitVec.ofNat 64 n1).isLt; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ptr.toNat + n1 < 2 ^ 64)]
    omega

/-- Alignment preservation under non-wrapping pointer addition. -/
theorem ptr_add_al {ptr : BitVec 64} {off k : Nat}
    (hal : ptr.toNat % k = 0) (hoff : off % k = 0) (hbnd : ptr.toNat + off < 2 ^ 64) :
    (ptr + BitVec.ofNat 64 off).toNat % k = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : ptr.toNat + off < 2 ^ 64),
    Nat.add_mod, hal, hoff]
  simp

/-- Non-zero preservation for a positive non-wrapping offset. -/
theorem ptr_add_ne_zero {ptr : BitVec 64} {off : Nat}
    (hpos : 0 < off) (hbnd : ptr.toNat + off < 2 ^ 64) :
    ptr + BitVec.ofNat 64 off ≠ 0#64 := by
  intro hEq
  have ht := congrArg BitVec.toNat hEq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : ptr.toNat + off < 2 ^ 64)] at ht
  simp at ht; omega

/-- Three-way slice split of `ptsTo p dq bs` around `[off, off + len)`. -/
theorem ptsTo_split_slice {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off len : Nat}
    (hRange : off + len ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take off) ∗
        ptsTo (p + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
        ptsTo (p + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len))) := by
  have h1 : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hL1 : (bs.take off).length = off := by rw [List.length_take]; omega
  have hL2 : ((bs.drop off).take len).length = len := by
    rw [List.length_take, List.length_drop]; omega
  have hL3 : (bs.drop (off + len)).length = bs.length - (off + len) := List.length_drop
  conv_lhs => rw [h1]
  rw [ptsTo_append (by rw [hL1, List.length_append, hL2, hL3]; omega), hL1,
      ptsTo_append (by rw [hL2, hL3]; omega), hL2, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Five-way split of `ptsTo p dq bs` around two disjoint slices `[off1, off1+len1)` and
    `[off2, off2+len2)`. -/
theorem ptsTo_split_two_disjoint {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off1 len1 off2 len2 : Nat}
    (hDisj : off1 + len1 ≤ off2) (hRange : off2 + len2 ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take off1) ∗
        ptsTo (p + BitVec.ofNat 64 off1) dq ((bs.drop off1).take len1) ∗
        ptsTo (p + BitVec.ofNat 64 (off1 + len1)) dq ((bs.drop (off1 + len1)).take (off2 - (off1 + len1))) ∗
        ptsTo (p + BitVec.ofNat 64 off2) dq ((bs.drop off2).take len2) ∗
        ptsTo (p + BitVec.ofNat 64 (off2 + len2)) dq (bs.drop (off2 + len2))) := by
  rw [ptsTo_split_slice (off := off1) (len := len1) (by omega) hbs]
  have hDropLen : (bs.drop (off1 + len1)).length ≤ 2 ^ 64 := by rw [List.length_drop]; omega
  rw [ptsTo_split_slice (bs := bs.drop (off1 + len1)) (off := off2 - (off1 + len1)) (len := len2)
      (by rw [List.length_drop]; omega) hDropLen]
  simp only [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hAdd1 : off1 + len1 + (off2 - (off1 + len1)) = off2 := by omega
  have hAdd2 : off1 + len1 + (off2 - (off1 + len1) + len2) = off2 + len2 := by omega
  rw [hAdd1, hAdd2]

/-- Split a 16-byte `ptsTo` into an 8-byte `ptsToU64`, 1-byte `ptsToU8`, and 7-byte suffix. -/
theorem ptsTo_split16_8_1_7 (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h16 : bs.length = 16) :
    ptsTo p dq bs =
      (ptsToU64 p dq (word64OfBytesLE bs 0) ∗
        ptsToU8 (p + 8#64) dq (bs.getD 8 0#8) ∗
        ptsTo (p + 9#64) dq (bs.drop 9)) := by
  rw [ptsTo_split_slice (off := 8) (len := 1) (by omega) (by omega)]
  have hTake8 : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by
    simpa [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  have hMid1 : (bs.drop 8).take 1 = [bs.getD 8 0#8] := by
    have hlt : 8 < bs.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    cases hd : bs.drop 8 with
    | nil => have := congrArg List.length hd; simp at this; omega
    | cons x xs =>
      have hx : bs[8] = x := by
        have := List.getElem_drop (xs := bs) (i := 8) (j := 0) (h := by simp [List.length_drop, h16])
        simp [hd] at this; exact this.symm
      simp [hx]
  dsimp only [ptsToU64, ptsToU8]
  rw [hTake8, hMid1]

/-- Combine two adjacent `ptsToU64` words into one 16-byte `ptsTo` slice. -/
theorem ptsToU64_pair_eq (addr : BitVec 64) (dq : Dfrac) (a b : BitVec 64) :
    (ptsToU64 addr dq a ∗ ptsToU64 (addr + 8#64) dq b) =
      ptsTo addr dq (leBytes64 a ++ leBytes64 b) := by
  have hlen1 : (leBytes64 a).length = 8 := AtomSep.Pure.leBytes64_len a
  have hlen2 : (leBytes64 b).length = 8 := AtomSep.Pure.leBytes64_len b
  have happ := ptsTo_append (addr := addr) (dq := dq) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [hlen1, hlen2]; decide)
  rw [hlen1] at happ
  exact happ.symm

/-- Split a 128-bit little-endian encoding `leBytes128 (hi ++ lo)` into two 64-bit LE halves. -/
theorem leBytes128_append64 (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi :=
  AtomSep.Pure.leBytes128_append64 hi lo

/-- Little-endian encoding of a byte-reversed 64-bit word equals its big-endian 8-byte encoding. -/
theorem leBytes64_rev64_eq_toBEBytes8 (x : BitVec 64) :
    leBytes64 (rev64 x) = toBEBytes 8 x := by
  have hbyte : ∀ k : Nat, k < 8 →
      (rev64 x).extractLsb' (8 * k) 8 = x.extractLsb' (8 * (7 - k)) 8 := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp (config := { decide := true }) only [rev64, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb']; rfl)
  dsimp only [leBytes64, toBEBytes]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.sub_zero]
  refine congrArg₂ List.cons (hbyte 0 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 1 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 2 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 3 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 4 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 5 (by omega)) ?_
  refine congrArg₂ List.cons (hbyte 6 (by omega)) ?_
  exact congrArg₂ List.cons (hbyte 7 (by omega)) rfl

/-- Merge a zero-length `ptsToUninit` on the left. -/
theorem uninit_merge_0 (p : BitVec 64) (n : Nat) :
    (ptsToUninit p 0 ∗ ptsToUninit p n) = ptsToUninit p n := by
  rw [ptsToUninit_zero, emp_sepConj]

/-- Merge a zero-length `ptsToUninit` on the right. -/
theorem uninit_merge_0_r (p : BitVec 64) (n : Nat) :
    (ptsToUninit p n ∗ ptsToUninit (p + BitVec.ofNat 64 n) 0) = ptsToUninit p n := by
  rw [ptsToUninit_zero, sepConj_emp]

/-- Forget a full byte slice of known length `n` into `|==> ptsToUninit addr n`. -/
theorem bupd_forget_bytes (addr : BitVec 64) (bs : List (BitVec 8)) {n : Nat}
    (hlen : bs.length = n) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  subst hlen; exact ptsTo_uninit_of_full addr bs

theorem bupd_forget_u8 (addr : BitVec 64) (v : BitVec 8) :
    ptsToU8 addr .full v ⊢ |==> ptsToUninit addr 1 :=
  bupd_forget_bytes addr [v] rfl

theorem bupd_forget_u16 (addr : BitVec 64) (v : BitVec 16) :
    ptsToU16 addr .full v ⊢ |==> ptsToUninit addr 2 :=
  bupd_forget_bytes addr (leBytes16 v) (by simp [leBytes16])

theorem bupd_forget_u32 (addr : BitVec 64) (v : BitVec 32) :
    ptsToU32 addr .full v ⊢ |==> ptsToUninit addr 4 :=
  bupd_forget_bytes addr (leBytes32 v) (AtomSep.Pure.leBytes32_len v)

theorem bupd_forget_u64 (addr : BitVec 64) (v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 :=
  bupd_forget_bytes addr (leBytes64 v) (AtomSep.Pure.leBytes64_len v)

theorem bupd_forget_u128 (addr : BitVec 64) (v : BitVec 128) :
    ptsToU128 addr .full v ⊢ |==> ptsToUninit addr 16 :=
  bupd_forget_bytes addr (leBytes128 v) (AtomSep.Pure.leBytes128_length v)

/-- Combine two `bupd` entailments into a single contiguous `ptsToUninit`. -/
theorem bupd_uninit_merge {P Q : SepProp} {a1 a2 : BitVec 64} {n1 n2 n3 : Nat}
    (h1 : P ⊢ |==> ptsToUninit a1 n1) (h2 : Q ⊢ |==> ptsToUninit a2 n2)
    (ha : a2 = a1 + BitVec.ofNat 64 n1) (hm : n1 + n2 = n3 := by decide)
    (hle : n3 ≤ 2 ^ 64 := by decide) :
    (P ∗ Q) ⊢ |==> ptsToUninit a1 n3 := by
  subst ha; subst hm
  exact Entails.trans (Entails.trans (sepConj_mono h1 h2) (bupd_sepConj _ _))
    (bupd_mono (Entails.of_eq (ptsToUninit_add hle).symm))

/-- Forget a 24-byte `Vec` header (`3 × ptsToU64`) into `|==> ptsToUninit p 24`. -/
theorem uninit_of_vecHdr24 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  have h12 : (ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit (p + 8#64) 16 :=
    bupd_uninit_merge (bupd_forget_u64 (p + 8#64) w1) (bupd_forget_u64 (p + 16#64) w2)
      (by bv_omega)
  exact bupd_uninit_merge (bupd_forget_u64 p w0) h12 rfl

/-- Alias of `uninit_of_vecHdr24`. -/
theorem bupd_forget_vecHdr24 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 :=
  uninit_of_vecHdr24 p w0 w1 w2

/-- Recursive contiguous `ptsToUninit` segments starting at `base`. -/
@[expose] def uninitSegs (base : BitVec 64) : List Nat → SepProp
  | [] => emp
  | [n] => ptsToUninit base n
  | n :: ns => ptsToUninit base n ∗ uninitSegs (base + BitVec.ofNat 64 n) ns

/-- Sum of segment lengths (reduces cleanly without `List.foldr` overhead). -/
@[expose] def segsSum : List Nat → Nat
  | [] => 0
  | n :: ns => n + segsSum ns

/-- Split or coalesce `ptsToUninit base (segsSum ns)` into arbitrary contiguous segment sizes. -/
theorem ptsToUninit_eq_segs :
    ∀ (ns : List Nat) (base : BitVec 64), segsSum ns ≤ 2 ^ 64 →
      ptsToUninit base (segsSum ns) = uninitSegs base ns
  | [], base, _ => by change ptsToUninit base 0 = emp; exact ptsToUninit_zero base
  | [n], base, _ => by change ptsToUninit base (n + 0) = ptsToUninit base n; rw [Nat.add_zero]
  | n :: m :: rest, base, hsum => by
    have hsum' : n + (m + segsSum rest) ≤ 2 ^ 64 := hsum
    change ptsToUninit base (n + (m + segsSum rest)) =
      ptsToUninit base n ∗ uninitSegs (base + BitVec.ofNat 64 n) (m :: rest)
    rw [ptsToUninit_add (addr := base) (m := n) (n := m + segsSum rest) hsum']
    rw [← ptsToUninit_eq_segs (m :: rest) (base + BitVec.ofNat 64 n)
      (by change m + segsSum rest ≤ 2 ^ 64; omega)]
    rfl

/-! ## 5. High-Leverage V5 Tactics (`v5_unpack`, `v5_forget_uninit`, `v5_reclaim_sub`, `v5_split_uninit`) -/

theorem entails_lift_bupd {P Q : SepProp} (h : P ⊢ Q) : P ⊢ |==> Q :=
  Entails.trans h (bupd_intro Q)

theorem entails_uninit_merge {P Q : SepProp} {a1 a2 : BitVec 64} {n1 n2 n3 : Nat}
    (h1 : P ⊢ ptsToUninit a1 n1) (h2 : Q ⊢ ptsToUninit a2 n2)
    (ha : a2 = a1 + BitVec.ofNat 64 n1) (hm : n1 + n2 = n3) (hle : n3 ≤ 2 ^ 64) :
    (P ∗ Q) ⊢ ptsToUninit a1 n3 := by
  subst ha; subst hm
  exact (sepConj_mono h1 h2).trans (Entails.of_eq (ptsToUninit_add hle).symm)

theorem entails_bupd_sep_pair {P1 P2 Q1 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj Q1 Q2)

theorem ipm_pull_acc_step {Δs ΔR rem : AtomSep.IPM.Env SepProp} {pAcc p : SepProp}
    (h1 : Δs.interp ⊢ pAcc ∗ ΔR.interp) (h2 : ΔR.interp ⊢ p ∗ rem.interp) :
    Δs.interp ⊢ (pAcc ∗ p) ∗ rem.interp :=
  h1.trans ((sepConj_mono_right _ h2).trans (Entails.of_eq (sepConj_assoc _ _ _).symm))

theorem ipm_elim_spatial_entails (name : String) (Δp Δs rem : AtomSep.IPM.Env SepProp)
    (p outP Q : SepProp)
    (hpull : Δs.interp ⊢ p ∗ rem.interp) (hEnt : p ⊢ outP)
    (hNext : AtomSep.IPM.EnvsEntails Δp (.node rem (.leaf name outP)) Q) :
    AtomSep.IPM.EnvsEntails Δp Δs Q := by
  dsimp only [AtomSep.IPM.EnvsEntails, AtomSep.IPM.Env.interp] at hNext ⊢
  exact (sepConj_mono_right _ (hpull.trans ((sepConj_mono_left _ hEnt).trans
    (Entails.of_eq (sepConj_comm _ _))))).trans hNext

theorem ipm_elim_spatial_bupd_entails (name : String) (Δp Δs rem : AtomSep.IPM.Env SepProp)
    (p outP Q : SepProp) [inst : AtomSep.IPM.ElimBupd Q]
    (hpull : Δs.interp ⊢ p ∗ rem.interp) (hEnt : p ⊢ |==> outP)
    (hNext : AtomSep.IPM.EnvsEntails Δp (.node rem (.leaf name outP)) Q) :
    AtomSep.IPM.EnvsEntails Δp Δs Q := by
  dsimp only [AtomSep.IPM.EnvsEntails, AtomSep.IPM.Env.interp] at hNext ⊢
  exact (sepConj_mono_right _ (hpull.trans ((sepConj_mono_left _ hEnt).trans
    ((bupd_frame_r _ _).trans (bupd_mono (Entails.of_eq (sepConj_comm _ _))))))).trans
    ((bupd_frame_l _ _).trans ((bupd_mono hNext).trans inst.elim_bupd))

theorem ipm_elim_spatial_empty (name : String) (Δp Δs : AtomSep.IPM.Env SepProp)
    (p outP Q : SepProp)
    (hpull : Δs.interp ⊢ p ∗ (AtomSep.IPM.Env.empty : AtomSep.IPM.Env SepProp).interp)
    (hEnt : p ⊢ outP)
    (hNext : AtomSep.IPM.EnvsEntails Δp (.leaf name outP) Q) :
    AtomSep.IPM.EnvsEntails Δp Δs Q := by
  dsimp only [AtomSep.IPM.EnvsEntails, AtomSep.IPM.Env.interp] at hpull hNext ⊢
  exact (sepConj_mono_right _ (hpull.trans ((sepConj_mono_left _ hEnt).trans
    (Entails.of_eq (sepConj_emp _))))).trans hNext

theorem ipm_elim_spatial_bupd_empty (name : String) (Δp Δs : AtomSep.IPM.Env SepProp)
    (p outP Q : SepProp) [inst : AtomSep.IPM.ElimBupd Q]
    (hpull : Δs.interp ⊢ p ∗ (AtomSep.IPM.Env.empty : AtomSep.IPM.Env SepProp).interp)
    (hEnt : p ⊢ |==> outP)
    (hNext : AtomSep.IPM.EnvsEntails Δp (.leaf name outP) Q) :
    AtomSep.IPM.EnvsEntails Δp Δs Q := by
  dsimp only [AtomSep.IPM.EnvsEntails, AtomSep.IPM.Env.interp] at hpull hNext ⊢
  exact (sepConj_mono_right _ (hpull.trans ((sepConj_mono_left _ hEnt).trans
    ((bupd_frame_r _ _).trans (bupd_mono (Entails.of_eq (sepConj_emp _))))))).trans
    ((bupd_frame_l _ _).trans ((bupd_mono hNext).trans inst.elim_bupd))

theorem sep_exists_bubble_l {α : Sort _} {A : SepProp} {Φ : α → SepProp} (B : SepProp)
    (h : A ⊢ ∃ₛ x, Φ x) : (A ∗ B) ⊢ ∃ₛ x, Φ x ∗ B := by
  rw [← sepExists_sepConj_left]; exact sepConj_mono_left B h

theorem sep_exists_bubble_r {α : Sort _} (A : SepProp) {B : SepProp} {Φ : α → SepProp}
    (h : B ⊢ ∃ₛ x, Φ x) : (A ∗ B) ⊢ ∃ₛ x, A ∗ Φ x := by
  rw [← sepExists_sepConj_right]; exact sepConj_mono_right A h

theorem sep_pure_bubble_l {A A' : SepProp} (B : SepProp) {φ : Prop}
    (h : A ⊢ ⌜φ⌝ ∗ A') : (A ∗ B) ⊢ ⌜φ⌝ ∗ (A' ∗ B) :=
  (sepConj_mono_left B h).trans (Entails.of_eq (sepConj_assoc _ _ _))

theorem sep_pure_bubble_r (A : SepProp) {B B' : SepProp} {φ : Prop}
    (h : B ⊢ ⌜φ⌝ ∗ B') : (A ∗ B) ⊢ ⌜φ⌝ ∗ (A ∗ B') := by
  refine (sepConj_mono_right A h).trans ?_; sep_perm

theorem sep_pure_solo_to_emp (φ : Prop) : (⌜φ⌝ : SepProp) ⊢ ⌜φ⌝ ∗ emp :=
  Entails.of_eq (sepConj_emp _).symm

section V5KitTactics

open Lean Meta Elab Tactic
open AtomSep.IPM.Engine (parseEnvsEntailsCtx? pullEnvNameCtx?)
open ProofLib.Core.V5 (isIpmGoal v5WithProgEntails)

private meta partial def parseNatLit? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e' =>
    match e'.getAppFnArgs with
    | (``OfNat.ofNat, #[_, n, _]) => parseNatLit? n
    | (``Nat.zero, #[]) => some 0
    | (``Nat.succ, #[k]) => (parseNatLit? k).map (· + 1)
    | _ => none

private meta def parseBv64Lit? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => (parseNatLit? n).map (· % (2 ^ 64))
  | (``BitVec.ofNat, #[w, n]) =>
    if parseNatLit? w == some 64 then (parseNatLit? n).map (· % (2 ^ 64)) else none
  | _ => none

private meta partial def splitAddrOff (e : Expr) : Expr × Nat :=
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    if let some kb := parseBv64Lit? b then
      let (base, ka) := splitAddrOff a
      (base, (ka + kb) % (2 ^ 64))
    else if let some ka := parseBv64Lit? a then
      let (base, kb) := splitAddrOff b
      (base, (ka + kb) % (2 ^ 64))
    else (e, 0)
  | _ => (e, 0)

private meta def mkAddrOff (base : Expr) (off : Nat) : Expr :=
  if off == 0 then base
  else
    let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let instAdd := mkApp2 (mkConst ``instHAdd [0]) bv64 (mkApp (mkConst ``BitVec.instAdd) (mkNatLit 64))
    let offE := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit off)
    mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64 bv64 bv64 instAdd base offE

private meta def proveBv64Eq? (a b : Expr) : TacticM (Option Expr) := do
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let eqTy := mkApp3 (mkConst ``Eq [1]) bv64 a b
  if ← isDefEq a b then
    return some (mkApp2 (mkConst ``Eq.refl [1]) bv64 a)
  let mv ← mkFreshExprMVar eqTy
  let st ← saveState
  try
    let gs ← Tactic.run mv.mvarId! (evalTactic (← `(tactic| bv_omega)))
    if gs.isEmpty then return some (← instantiateMVars mv)
    restoreState st; return none
  catch _ =>
    restoreState st; return none

private meta partial def proveBytesLen? (bs : Expr) : TacticM (Option (Nat × Expr)) := do
  let bsC := bs.consumeMData
  let u8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let mkLenEq (l : Expr) (n : Nat) :=
    mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkApp2 (mkConst ``List.length [0]) u8 l) (mkNatLit n)
  match bsC.getAppFnArgs with
  | (``List.nil, _) =>
    return some (0, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 0))
  | (``List.cons, #[_, _, tail]) =>
    if let some (n, ht) ← proveBytesLen? tail then
      let pf ← mkAppM ``congrArg #[mkConst ``Nat.succ, ht]
      return some (n + 1, pf)
  | (``AsmCore.leBytes16, _) =>
    let mv ← mkFreshExprMVar (mkLenEq bsC 2)
    let gs ← Tactic.run mv.mvarId! (evalTactic (← `(tactic| simp [AsmCore.leBytes16])))
    if gs.isEmpty then return some (2, ← instantiateMVars mv)
  | (``AsmCore.leBytes32, #[v]) =>
    return some (4, mkApp (mkConst ``AtomSep.Pure.leBytes32_len) v)
  | (``AsmCore.leBytes64, #[v]) =>
    return some (8, mkApp (mkConst ``AtomSep.Pure.leBytes64_len) v)
  | (``AsmCore.leBytes128, #[v]) =>
    return some (16, mkApp (mkConst ``AtomSep.Pure.leBytes128_length) v)
  | (``List.replicate, #[_, nExpr, _]) =>
    if let some n := parseNatLit? nExpr then
      let mv ← mkFreshExprMVar (mkLenEq bsC n)
      let gs ← Tactic.run mv.mvarId! (evalTactic (← `(tactic| simp)))
      if gs.isEmpty then return some (n, ← instantiateMVars mv)
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) =>
    if let some (na, ha) ← proveBytesLen? a then
      if let some (nb, hb) ← proveBytesLen? b then
        let mv ← mkFreshExprMVar (mkLenEq bsC (na + nb))
        let st ← saveState
        try
          let gs ← Tactic.run mv.mvarId! (evalTactic (← `(tactic| simp [List.length_append])))
          if gs.isEmpty then return some (na + nb, ← instantiateMVars mv)
        catch _ => pure ()
        restoreState st
        let pf ← mkAppM ``Eq.trans #[← mkAppM ``List.length_append #[a, b],
          ← mkAppM ``congrArg₂ #[mkConst ``HAdd.hAdd, ha, hb]]
        if ← isDefEq (← inferType pf) (mkLenEq bsC (na + nb)) then
          return some (na + nb, pf)
  | _ => pure ()
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if let some (_, lhs, rhs) := ty.eq? then
      if let (``List.length, #[_, l]) := lhs.consumeMData.getAppFnArgs then
        if ← isDefEq l bsC then
          if let some n := parseNatLit? rhs then
            return some (n, ldecl.toExpr)
  return none

private meta def recognizeMemAtom? (p : Expr) : TacticM (Option (Bool × Expr × Nat × Expr)) := do
  let pC := p.consumeMData
  match pC.getAppFnArgs with
  | (``AtomSep.ptsToUninit, #[addr, nExpr]) =>
    let n? := parseNatLit? nExpr <|> parseNatLit? (← whnf nExpr)
    if let some n := n? then
      return some (false, addr, n, mkApp (mkConst ``AtomSep.Entails.rfl) pC)
    return none
  | (``AtomSep.ptsToU8, #[addr, dq, v]) =>
    if dq.consumeMData.isConstOf ``AtomSep.Dfrac.full then
      return some (true, addr, 1, mkApp2 (mkConst ``bupd_forget_u8) addr v)
    return none
  | (``AtomSep.ptsToU16, #[addr, dq, v]) =>
    if dq.consumeMData.isConstOf ``AtomSep.Dfrac.full then
      return some (true, addr, 2, mkApp2 (mkConst ``bupd_forget_u16) addr v)
    return none
  | (``AtomSep.ptsToU32, #[addr, dq, v]) =>
    if dq.consumeMData.isConstOf ``AtomSep.Dfrac.full then
      return some (true, addr, 4, mkApp2 (mkConst ``bupd_forget_u32) addr v)
    return none
  | (``AtomSep.ptsToU64, #[addr, dq, v]) =>
    if dq.consumeMData.isConstOf ``AtomSep.Dfrac.full then
      return some (true, addr, 8, mkApp2 (mkConst ``bupd_forget_u64) addr v)
    return none
  | (``AtomSep.ptsToU128, #[addr, dq, v]) =>
    if dq.consumeMData.isConstOf ``AtomSep.Dfrac.full then
      return some (true, addr, 16, mkApp2 (mkConst ``bupd_forget_u128) addr v)
    return none
  | (``AtomSep.ptsTo, #[addr, dq, bs]) =>
    if dq.consumeMData.isConstOf ``AtomSep.Dfrac.full then
      if let some (n, hlen) ← proveBytesLen? bs then
        return some (true, addr, n, mkApp4 (mkConst ``bupd_forget_bytes) addr bs (mkNatLit n) hlen)
    return none
  | _ => return none

private meta partial def findSepExists? (p : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let pC := p.consumeMData
  match pC.getAppFnArgs with
  | (``AtomSep.sepExists, #[α, Φ]) =>
    return some (α, Φ, mkApp (mkConst ``AtomSep.Entails.rfl) pC)
  | (``AtomSep.sepConj, #[a, b]) =>
    if let some (α, Φ, ha) ← findSepExists? a then
      let body ← withLocalDeclD `x α fun x => do
        mkLambdaFVars #[x] (mkApp2 (mkConst ``AtomSep.sepConj) ((mkApp Φ x).headBeta) b)
      let pf ← mkAppM ``sep_exists_bubble_l #[b, ha]
      return some (α, body, pf)
    if let some (α, Φ, hb) ← findSepExists? b then
      let body ← withLocalDeclD `x α fun x => do
        mkLambdaFVars #[x] (mkApp2 (mkConst ``AtomSep.sepConj) a ((mkApp Φ x).headBeta))
      let pf ← mkAppM ``sep_exists_bubble_r #[a, hb]
      return some (α, body, pf)
    return none
  | _ => return none

private meta partial def findSepPure? (p : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let pC := p.consumeMData
  match pC.getAppFnArgs with
  | (``AtomSep.pure, #[φ]) =>
    return some (φ, mkConst ``AtomSep.emp, mkApp (mkConst ``sep_pure_solo_to_emp) φ)
  | (``AtomSep.sepConj, #[a, b]) =>
    if a.consumeMData.isAppOfArity ``AtomSep.pure 1 then
      let φ := a.consumeMData.getArg! 0
      return some (φ, b, mkApp (mkConst ``AtomSep.Entails.rfl) pC)
    if let some (φ, a', ha) ← findSepPure? a then
      let pf ← mkAppM ``sep_pure_bubble_l #[b, ha]
      return some (φ, mkApp2 (mkConst ``AtomSep.sepConj) a' b, pf)
    if let some (φ, b', hb) ← findSepPure? b then
      let pf ← mkAppM ``sep_pure_bubble_r #[a, hb]
      return some (φ, mkApp2 (mkConst ``AtomSep.sepConj) a b', pf)
    return none
  | _ => return none

private meta partial def unpackRawGoal (g : MVarId) (fuel : Nat := 64) : TacticM MVarId := do
  if fuel == 0 then return g
  let next? : Option MVarId ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let (``AtomSep.Entails, #[lhs, rhs]) := ty.consumeMData.getAppFnArgs | return none
    if let some (α, Φ, hEx) ← findSepExists? lhs then
      let contTy ← withLocalDeclD `x α fun x => do
        mkForallFVars #[x] (mkApp2 (mkConst ``AtomSep.Entails) ((mkApp Φ x).headBeta) rhs)
      let mv ← mkFreshExprSyntheticOpaqueMVar contTy
      let pf ← mkAppM ``AtomSep.Entails.trans #[hEx, ← mkAppM ``AtomSep.sepExists_elim #[mv]]
      g.assign pf
      let (_, g1) ← mv.mvarId!.intro1
      return some g1
    if let some (φ, rem, hPure) ← findSepPure? lhs then
      let contTy ← mkArrow φ (mkApp2 (mkConst ``AtomSep.Entails) rem rhs)
      let mv ← mkFreshExprSyntheticOpaqueMVar contTy
      let pf ← mkAppM ``AtomSep.Entails.trans #[hPure, ← mkAppM ``AtomSep.pure_sepConj_elim_left #[mv]]
      g.assign pf
      let (_, g1) ← mv.mvarId!.intro1
      return some g1
    return none
  match next? with
  | none => return g
  | some g' => unpackRawGoal g' (fuel - 1)

/-- Repeatedly pull `∃ₛ` and `⌜φ⌝` out of ANY position in the LHS separating conjunction
    (raw `P ⊢ Q` or IPM `EnvsEntails Δp Δs Q`) into Lean local hypotheses, without requiring
    manual `sep_perm` type ascriptions. -/
elab "v5_unpack" : tactic => do
  let g0 ← getMainGoal
  if ← isIpmGoal g0 then
    v5WithProgEntails do
      let g ← getMainGoal
      let g' ← unpackRawGoal g
      replaceMainGoal [g']
  else
    let g' ← unpackRawGoal g0
    replaceMainGoal [g']

private meta partial def flattenSepConj (e : Expr) : Array Expr :=
  match e.consumeMData.getAppFnArgs with
  | (``AtomSep.sepConj, #[a, b]) => flattenSepConj a ++ flattenSepConj b
  | _ => #[e]

private meta def mergeContiguousAtoms
    (atoms : Array (Expr × Bool × Expr × Nat × Expr)) :
    TacticM (Bool × Expr × Nat × Expr) := do
  let (_, isB0, addr0, len0, pf0) := atoms[0]!
  let mut usedBupd := isB0
  let mut baseAddr := addr0
  let mut totLen := len0
  let mut hAcc := pf0
  let mut pAcc := atoms[0]!.1
  let m64 : Nat := 2 ^ 64
  for i in [1:atoms.size] do
    let (pi, isBi, addri, leni, pfi) := atoms[i]!
    let expected := mkAddrOff baseAddr totLen
    let some ha ← proveBv64Eq? addri expected
      | throwError "v5_forget_uninit: non-contiguous address {addri} (expected {expected})"
    let newLen := totLen + leni
    if newLen > m64 then throwError "v5_forget_uninit: length overflow {newLen}"
    let hm ← mkEqRefl (mkNatLit newLen)
    let hle ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit newLen, mkNatLit m64])
    if !usedBupd && !isBi then
      hAcc := mkAppN (mkConst ``entails_uninit_merge)
        #[pAcc, pi, baseAddr, addri, mkNatLit totLen, mkNatLit leni, mkNatLit newLen,
          hAcc, pfi, ha, hm, hle]
    else
      let h1 := if usedBupd then hAcc
        else mkApp3 (mkConst ``entails_lift_bupd) pAcc
          (mkApp2 (mkConst ``AtomSep.ptsToUninit) baseAddr (mkNatLit totLen)) hAcc
      let h2 := if isBi then pfi
        else mkApp3 (mkConst ``entails_lift_bupd) pi
          (mkApp2 (mkConst ``AtomSep.ptsToUninit) addri (mkNatLit leni)) pfi
      usedBupd := true
      hAcc := mkAppN (mkConst ``bupd_uninit_merge)
        #[pAcc, pi, baseAddr, addri, mkNatLit totLen, mkNatLit leni, mkNatLit newLen,
          h1, h2, ha, hm, hle]
    pAcc := mkApp2 (mkConst ``AtomSep.sepConj) pAcc pi
    totLen := newLen
  return (usedBupd, baseAddr, totLen, hAcc)

private meta def runForgetUninitRaw : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let (``AtomSep.Entails, #[lhs, rhs]) := ty.consumeMData.getAppFnArgs
      | throwError "v5_forget_uninit: expected `P ⊢ Q` entailment goal"
    let (rhsIsBupd, rhsInner) :=
      match rhs.consumeMData.getAppFnArgs with
      | (``AtomSep.bupd, #[inner]) => (true, inner)
      | _ => (false, rhs)
    let leaves := flattenSepConj lhs
    let mut recAtoms : Array (Expr × Bool × Expr × Nat × Expr × Expr × Nat) := #[]
    for leaf in leaves do
      let some (isB, addr, len, pf) ← recognizeMemAtom? leaf
        | throwError "v5_forget_uninit: unrecognized memory atom `{leaf}`"
      let (base, off) := splitAddrOff addr
      recAtoms := recAtoms.push (leaf, isB, addr, len, pf, base, off)
    if recAtoms.isEmpty then throwError "v5_forget_uninit: empty LHS"
    let mut groups : Array (Expr × Array (Expr × Bool × Expr × Nat × Expr × Nat)) := #[]
    for (leaf, isB, addr, len, pf, base, off) in recAtoms do
      let mut placed := false
      for gi in [:groups.size] do
        if ← isDefEq groups[gi]!.1 base then
          groups := groups.set! gi (groups[gi]!.1, groups[gi]!.2.push (leaf, isB, addr, len, pf, off))
          placed := true; break
      if !placed then
        groups := groups.push (base, #[(leaf, isB, addr, len, pf, off)])
    let mut runs : Array (Array (Expr × Bool × Expr × Nat × Expr)) := #[]
    for (_, items) in groups do
      let sorted := items.qsort (fun a b => a.2.2.2.2.2 < b.2.2.2.2.2)
      let mut curRun : Array (Expr × Bool × Expr × Nat × Expr) := #[]
      let mut curEnd : Nat := 0
      for (leaf, isB, addr, len, pf, off) in sorted do
        if curRun.isEmpty then
          curRun := #[(leaf, isB, addr, len, pf)]; curEnd := off + len
        else if off == curEnd then
          curRun := curRun.push (leaf, isB, addr, len, pf); curEnd := off + len
        else
          runs := runs.push curRun
          curRun := #[(leaf, isB, addr, len, pf)]; curEnd := off + len
      if !curRun.isEmpty then runs := runs.push curRun
    let mut runLhs : Array Expr := #[]
    let mut runRhs : Array Expr := #[]
    let mut runPfs : Array (Bool × Expr) := #[]
    for run in runs do
      let (usedB, bAddr, tLen, hRun) ← mergeContiguousAtoms run
      let mut pRun := run[0]!.1
      for j in [1:run.size] do pRun := mkApp2 (mkConst ``AtomSep.sepConj) pRun run[j]!.1
      runLhs := runLhs.push pRun
      runRhs := runRhs.push (mkApp2 (mkConst ``AtomSep.ptsToUninit) bAddr (mkNatLit tLen))
      runPfs := runPfs.push (usedB, hRun)
    let anyBupd := rhsIsBupd || runPfs.any (·.1)
    let mut combLhs := runLhs.back!
    let mut combRhs := runRhs.back!
    let mut combPf :=
      let (ub, pf) := runPfs.back!
      if anyBupd && !ub then mkApp3 (mkConst ``entails_lift_bupd) combLhs combRhs pf else pf
    for i in [:runs.size - 1] do
      let idx := runs.size - 2 - i
      let li := runLhs[idx]!; let ri := runRhs[idx]!
      let (ubi, pfi0) := runPfs[idx]!
      let pfi := if anyBupd && !ubi then mkApp3 (mkConst ``entails_lift_bupd) li ri pfi0 else pfi0
      if anyBupd then
        combPf := mkApp6 (mkConst ``entails_bupd_sep_pair) li combLhs ri combRhs pfi combPf
      else
        combPf := mkApp6 (mkConst ``AtomSep.sepConj_mono) li ri combLhs combRhs pfi combPf
      combLhs := mkApp2 (mkConst ``AtomSep.sepConj) li combLhs
      combRhs := mkApp2 (mkConst ``AtomSep.sepConj) ri combRhs
    let mvPerm ← mkFreshExprMVar (mkApp2 (mkConst ``AtomSep.Entails) lhs combLhs)
    let gsPerm ← Tactic.run mvPerm.mvarId! (evalTactic (← `(tactic| sep_perm)))
    if !gsPerm.isEmpty then
      throwError "v5_forget_uninit: failed to permute LHS into contiguous runs"
    let mvFin ← mkFreshExprMVar (mkApp2 (mkConst ``AtomSep.Entails) combRhs rhsInner)
    let gsFin ← Tactic.run mvFin.mvarId! do
      evalTactic (← `(tactic|
        (try simp only [BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd, Nat.reduceAdd]) <;>
        sep_perm))
    if !gsFin.isEmpty then
      throwError "v5_forget_uninit: coalesced runs `{combRhs}` did not match target `{rhsInner}`"
    let pfPerm ← instantiateMVars mvPerm
    let pfFin ← instantiateMVars mvFin
    let finalPf ←
      if rhsIsBupd then
        let pfMid := if anyBupd then combPf else mkApp3 (mkConst ``entails_lift_bupd) combLhs combRhs combPf
        mkAppM ``AtomSep.Entails.trans #[pfPerm,
          ← mkAppM ``AtomSep.Entails.trans #[pfMid, ← mkAppM ``AtomSep.bupd_mono #[pfFin]]]
      else if anyBupd then
        throwError "v5_forget_uninit: goal requires `|==>` on RHS to forget initialized memory"
      else
        mkAppM ``AtomSep.Entails.trans #[pfPerm,
          ← mkAppM ``AtomSep.Entails.trans #[combPf, pfFin]]
    g.assign finalPf
    replaceMainGoal []

/-- Forget initialized `ptsTo*` atoms on the LHS and coalesce all contiguous `ptsToUninit` runs
    automatically (closing `P ⊢ |==> ptsToUninit ...` or `P ⊢ ptsToUninit ...`). -/
elab "v5_forget_uninit" : tactic => runForgetUninitRaw

/-- Reclaim and coalesce named spatial hypotheses `[h1, h2, ...]` in an IPM `EnvsEntails` goal
    into a single `ptsToUninit base totalLen` bound to `out` (auto-sorting by offset and
    absorbing `|==>` into `Q` via `ElimBupd Q`). -/
elab "v5_reclaim_sub " "[" names:ident,* "]" " => " out:ident : tactic => do
  let idents := names.getElems
  if idents.isEmpty then throwError "v5_reclaim_sub: expected at least one hypothesis"
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? ty
      | throwError "v5_reclaim_sub: expected an IPM `EnvsEntails` goal"
    let mut pulled : Array (String × Expr × Bool × Expr × Nat × Expr × Nat) := #[]
    let mut ΔR := Δs
    let mut hPullMap : Array (String × Expr × Expr × Expr) := #[]
    for nm in idents do
      let target := nm.getId.eraseMacroScopes.toString
      let some (p, rem, hpullEq) ← pullEnvNameCtx? ctx ΔR target
        | throwError "v5_reclaim_sub: spatial hypothesis '{target}' not found"
      let hpull ← mkAppM ``AtomSep.Entails.of_eq #[hpullEq]
      let some (isB, addr, len, hPiece) ← recognizeMemAtom? p
        | throwError "v5_reclaim_sub: '{target}' is not a known-length ptsTo*/ptsToUninit: {p}"
      let (_, off) := splitAddrOff addr
      pulled := pulled.push (target, p, isB, addr, len, hPiece, off)
      hPullMap := hPullMap.push (target, p, rem, hpull)
      ΔR := rem
    let mut hCur := hPullMap[0]!.2.2.2
    let mut pCur := hPullMap[0]!.2.1
    let mut prevRem := hPullMap[0]!.2.2.1
    for i in [1:hPullMap.size] do
      let (_, pi, remi, hpi) := hPullMap[i]!
      hCur := mkAppN (mkConst ``ipm_pull_acc_step) #[Δs, prevRem, remi, pCur, pi, hCur, hpi]
      pCur := mkApp2 (mkConst ``AtomSep.sepConj) pCur pi
      prevRem := remi
    let sorted := pulled.qsort (fun a b => a.2.2.2.2.2.2 < b.2.2.2.2.2.2)
    let sortedAtoms := sorted.map (fun (_, p, isB, addr, len, hPiece, _) => (p, isB, addr, len, hPiece))
    let (usedBupd, baseAddr, totLen, hMerge) ← mergeContiguousAtoms sortedAtoms
    let mut pSorted := sortedAtoms[0]!.1
    for i in [1:sortedAtoms.size] do
      pSorted := mkApp2 (mkConst ``AtomSep.sepConj) pSorted sortedAtoms[i]!.1
    let mvPerm ← mkFreshExprMVar (mkApp2 (mkConst ``AtomSep.Entails) pCur pSorted)
    let gsPerm ← Tactic.run mvPerm.mvarId! (evalTactic (← `(tactic| sep_perm)))
    if !gsPerm.isEmpty then throwError "v5_reclaim_sub: internal permutation error"
    let hEnt ← mkAppM ``AtomSep.Entails.trans #[← instantiateMVars mvPerm, hMerge]
    let outP := mkApp2 (mkConst ``AtomSep.ptsToUninit) baseAddr (mkNatLit totLen)
    let outName := out.getId.eraseMacroScopes.toString
    let remEmpty := (← whnfR ΔR).isAppOfArity ``AtomSep.IPM.Env.empty 1
    let leafExpr := ctx.mkEnvLeaf (mkStrLit outName) outP
    let nextΔs := if remEmpty then leafExpr else ctx.mkEnvNode ΔR leafExpr
    let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp nextΔs Q)
    if !usedBupd then
      if remEmpty then
        g.assign (mkAppN (mkConst ``ipm_elim_spatial_empty)
          #[mkStrLit outName, Δp, Δs, pCur, outP, Q, hCur, hEnt, nextMv])
      else
        g.assign (mkAppN (mkConst ``ipm_elim_spatial_entails)
          #[mkStrLit outName, Δp, Δs, ΔR, pCur, outP, Q, hCur, hEnt, nextMv])
    else
      let elimTy := mkApp3 (mkConst ``AtomSep.IPM.ElimBupd)
        (mkConst ``AtomSep.SepProp) (mkConst ``AtomSep.IPM.instIpmLogicAtomSep) Q
      let some inst ← synthInstance? elimTy
        | throwError "v5_reclaim_sub: failed to synthesize `ElimBupd` for goal {Q}"
      if remEmpty then
        g.assign (mkAppN (mkConst ``ipm_elim_spatial_bupd_empty)
          #[mkStrLit outName, Δp, Δs, pCur, outP, Q, inst, hCur, hEnt, nextMv])
      else
        g.assign (mkAppN (mkConst ``ipm_elim_spatial_bupd_entails)
          #[mkStrLit outName, Δp, Δs, ΔR, pCur, outP, Q, inst, hCur, hEnt, nextMv])
    replaceMainGoal [nextMv.mvarId!]

/-- No-arg `v5_reclaim_sub`: runs `prog_reclaim` if applicable, else `v5_forget_uninit`. -/
elab "v5_reclaim_sub" : tactic => do
  let st ← saveState
  try
    evalTactic (← `(tactic| prog_reclaim))
  catch _ =>
    restoreState st
    runForgetUninitRaw

/-- Split a `ptsToUninit base N` region into contiguous slices `[n1, n2, ...]` in a raw `Entails`
    or IPM goal (normalizing `base + k1 + k2` into `base + (k1 + k2)`). -/
macro "v5_split_uninit " base:term " into " "[" ns:term,* "]" : tactic =>
  `(tactic| (
    have _hv5sp := ptsToUninit_eq_segs [$ns,*] ($base) (by decide)
    dsimp only [segsSum, uninitSegs, Nat.add_zero, Nat.reduceAdd] at _hv5sp
    simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd] at _hv5sp
    first
    | rw [_hv5sp]
    | (v5_ipm_do (rw [_hv5sp]))
    clear _hv5sp))

/-- Split a named `ptsToUninit` spatial hypothesis `h` in an IPM `EnvsEntails` goal into
    contiguous slices `[n1, n2, ...]` bound to `pat` (inferring `base` from `h`). -/
elab "v5_split_uninit " h:ident " into " "[" ns:term,* "]" " => " pat:ipmPat : tactic => do
  let g ← getMainGoal
  let baseExpr ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (ctx, _, Δs, _) ← parseEnvsEntailsCtx? ty
      | throwError "v5_split_uninit: expected an IPM `EnvsEntails` goal"
    let target := h.getId.eraseMacroScopes.toString
    let some (p, _, _) ← pullEnvNameCtx? ctx Δs target
      | throwError "v5_split_uninit: spatial hypothesis '{target}' not found"
    let (``AtomSep.ptsToUninit, #[addr, _]) := p.consumeMData.getAppFnArgs
      | throwError "v5_split_uninit: hypothesis '{target}' is not `ptsToUninit`: {p}"
    return addr
  let baseStx ← Lean.Elab.Term.exprToSyntax baseExpr
  evalTactic (← `(tactic| (
    have _hv5sp := AtomSep.Entails.of_eq (ptsToUninit_eq_segs [$ns,*] $baseStx (by decide))
    dsimp only [segsSum, uninitSegs, Nat.add_zero, Nat.reduceAdd] at _hv5sp
    simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd] at _hv5sp
    ipm have $pat:ipmPat consuming [$h:ident] by _hv5sp
    clear _hv5sp)))

end V5KitTactics

/-! ## 6. Tactic Sanity Checks (`private example`) -/

private example (p : BitVec 64) (P Q : SepProp)
    (hk : ∀ (x y : Nat), x = y → (ptsToUninit p 8 ∗ P) ⊢ Q) :
    (ptsToUninit p 8 ∗ (∃ₛ x : Nat, ⌜x = x⌝ ∗ (∃ₛ y : Nat, ⌜x = y⌝ ∗ P))) ⊢ Q := by
  v5_unpack
  rename_i x y _ hxy
  exact hk x y hxy

private example (p : BitVec 64) (w0 w1 : BitVec 64) (b : BitVec 8) (bs7 : List (BitVec 8))
    (hbs7 : bs7.length = 7) :
    (ptsToU64 (p + 16#64) .full w1 ∗ ptsToU8 (p + 8#64) .full b ∗
      ptsToU64 p .full w0 ∗ ptsTo (p + 9#64) .full bs7) ⊢
      |==> ptsToUninit p 24 := by
  v5_forget_uninit

private example (p : BitVec 64) (w0 : BitVec 64) (w1 : BitVec 32) (h : BitVec 16) (b : BitVec 8) :
    (ptsToU32 (p + 8#64) .full w1 ∗ ptsToU16 (p + 12#64) .full h ∗
      ptsToU64 p .full w0 ∗ ptsToUninit (p + 14#64) 2 ∗
      ptsToU8 (p + 64#64) .full b ∗ ptsToUninit (p + 65#64) 7) ⊢
      |==> (ptsToUninit p 16 ∗ ptsToUninit (p + 64#64) 8) := by
  v5_forget_uninit

private example (p : BitVec 64) (w0 : BitVec 64) (b : BitVec 8) (Q : SepProp)
    [AtomSep.IPM.ElimBupd Q]
    (hk : ptsToUninit p 16 ⊢ Q) :
    (ptsToUninit (p + 9#64) 7 ∗ ptsToU64 p .full w0 ∗ ptsToU8 (p + 8#64) .full b) ⊢ Q := by
  ipm enter as [hTail, hW0, hB]
  v5_reclaim_sub [hTail, hW0, hB] => hAll
  v5_ipm_do (exact hk)

private example (p : BitVec 64) :
    ptsToUninit (p + 480#64) 128 ⊢
      ptsToUninit (p + 480#64) 64 ∗ ptsToUninit (p + 544#64) 9 ∗ ptsToUninit (p + 553#64) 55 := by
  v5_split_uninit (p + 480#64) into [64, 9, 55]
  exact Entails.rfl

private example (p : BitVec 64) (Q : SepProp)
    (hk : (ptsToUninit (p + 480#64) 64 ∗ ptsToUninit (p + 544#64) 9 ∗ ptsToUninit (p + 553#64) 55) ⊢ Q) :
    ptsToUninit (p + 480#64) 128 ⊢ Q := by
  ipm enter as hMem
  v5_split_uninit hMem into [64, 9, 55] => [h0, [h1, h2]]
  ipm exit
  exact Entails.trans (by sep_perm) hk

end LibsignalBinary.Proofs.Common.V5Kit
