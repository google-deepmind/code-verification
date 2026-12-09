/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.SessionClone0
public import LibsignalBinary.Proofs.Protocol.SessionClone1
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import BugInjection.Proofs.Computational.Tier1a.Bug20MkCloneDecomp
public import BugInjection.Proofs.Computational.Tier1a.Bug20ChainCloneDecomp
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import VerifiedLibraries.RustStd

/-!
# `Natural/Bug20` `MessageKey::clone` & `Chain::clone` Proofs (`Bug20Clone`)

Proves `0-sorry` `AbiCallOk` contracts for the two clone functions affected by
`Natural/Bug20` (where Rust outlines `MessageKey::clone` because both
`consume_message_key` and `Chain::clone` call it):
1. `bug20_mk_clone_ok` on `bug20MkCloneAtom` (`Bug20MkCloneDecomp`), producing
   both `ProtoMessageKeyTightOwn` (exact capacities `cap = len`) and
   `ProtoMessageKeyOwn`.
2. `bug20_chain_clone_ok` on `bug20ChainCloneAtom` (`Bug20ChainCloneDecomp`),
   matching `protoChainCloneCostSpec` with stack `352 + allocStackNeed`.

Zero `Protocol*Ctx` or `ProtocolPlacementCore` dependencies.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false

namespace BugInjection.Proofs.Computational.Tier1a.Bug20Clone

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CodeAtomLoaded Dfrac Entails MachineRegs SepPersistent
  SepProp emp ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToUninit ptsToUninit_add
  ptsTo_append ptsTo_uninit_of_full pure_sepConj_elim_left
  pure_sepConj_intro_left sepConj_assoc sepConj_emp sepConj_mono_left
  sepConj_mono_right sepExists sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustNoAllocShimSpec rustNoAllocShimSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  OptProtoChainKeyOwn ProtoChainData ProtoChainKeyData ProtoChainOwn
  ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn RustVecU8Own
  VecProtoMessageKeyOwn vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  ClonedVecParts ProtoChainCloneBounded ProtoMessageKeyCloneBounded RelocAt
  clonedVecParts_empty clonedVecParts_nonempty max_malloc_req_lt_pow63
  mkClonePhysCost mkCloneSlotsCost mkSliceClonePhysCost mkSliceCloneSlotsCost
  ofNat64_add_one_ne_zero ofNat64_eq_zero_iff ofNat64_toNat optChainKeyClonePhysCost
  optChainKeyCloneSlotsCost pack_clonedVecParts pack_rustVecU8Src
  protoChainClonePhysCost protoChainCloneSlotsCost pure_eq_emp reloc_congr
  reloc_exists reloc_pair reloc_ptsTo reloc_pure reloc_vecU8
  vecMkClonePhysCost vecMkCloneSlotsCost vecU8ClonePhysCost vecU8CloneSlotsCost
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.SessionClone1 (
  chainCost mkCost mkSliceCost optCkCost protoChainCloneCostSpec vecMkCost
  vecU8Cost
)
open BugInjection.Proofs.Computational.Tier1a.Bug20MkCloneDecomp (
  bug20MkCloneAtom bug20MkCloneHints bug20MkCloneIR bug20MkCloneMachCFG
  bug20MkClone_all64 bug20MkClone_decompiled bug20MkClone_ir_0
  bug20MkClone_ir_1 bug20MkClone_ir_2 bug20MkClone_ir_3 bug20MkClone_ir_4
  bug20MkClone_ir_5 bug20MkClone_ir_6 bug20MkClone_ir_7 bug20MkClone_ir_8
  bug20MkClone_ir_9 bug20MkClone_ir_10 bug20MkClone_ir_11 bug20MkClone_ir_12
  bug20MkClone_ir_13
)
open BugInjection.Proofs.Computational.Tier1a.Bug20ChainCloneDecomp (
  bug20ChainCloneAtom bug20ChainCloneHints bug20ChainCloneIR
  bug20ChainCloneMachCFG bug20ChainClone_all64 bug20ChainClone_decompiled
  bug20ChainClone_ir_0 bug20ChainClone_ir_1 bug20ChainClone_ir_2
  bug20ChainClone_ir_3 bug20ChainClone_ir_4 bug20ChainClone_ir_5
  bug20ChainClone_ir_6 bug20ChainClone_ir_7 bug20ChainClone_ir_8
  bug20ChainClone_ir_9 bug20ChainClone_ir_10 bug20ChainClone_ir_11
  bug20ChainClone_ir_12 bug20ChainClone_ir_13 bug20ChainClone_ir_14
  bug20ChainClone_ir_15 bug20ChainClone_ir_16 bug20ChainClone_ir_17
  bug20ChainClone_ir_18 bug20ChainClone_ir_19 bug20MkCloneRefId
)
open VDec.IR (CalleeEnv IRFnOk IRFnOkAllocaBounds IRReaches Val allocasUninit)
open VDec.Lift (
  OnlyArgsRets abiCallSpec abiEntryLocs abiRetRegs allBlockIn64_withMaxCalleeStack
  calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom calleeEnvOfList
  checkFnDecompiled_withMaxCalleeStack liftFnAtom_abi_sound_withMaxCalleeStack
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds
)

attribute [local simp] unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

/-! ## 1. Tight `ProtoMessageKey` Ownership & Spec -/

/-- Exact-capacity `RustVecU8Own` (`cap = bs.length`, `bufPtr = 1` if empty). -/
def RustVecU8TightOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ (bs.length = 0 → bufPtr = 1#64)⌝ ∗
    ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗
    ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    ClonedVecParts block bufPtr bs

theorem rustVecU8TightOwn_to_own (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8TightOwn block hdrPtr bs ⊢ RustVecU8Own block hdrPtr .full bs := by
  unfold RustVecU8TightOwn
  refine AtomSep.sepExists_elim fun bufPtr => ?_
  refine pure_sepConj_elim_left fun ⟨hbd, _⟩ => ?_
  exact pack_clonedVecParts hbd

/-- Exact-capacity `ProtoMessageKeyOwn` produced by `MessageKey::clone`. -/
def ProtoMessageKeyTightOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (mk : ProtoMessageKeyData) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 104 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    RustVecU8TightOwn block ptr mk.cipherKey ∗
    RustVecU8TightOwn block (ptr + 24#64) mk.macKey ∗
    RustVecU8TightOwn block (ptr + 48#64) mk.iv ∗
    RustVecU8TightOwn block (ptr + 72#64) mk.seed ∗
    ptsToU32 (ptr + 96#64) .full mk.index ∗
    ptsTo (ptr + 100#64) .full pad

theorem protoMessageKeyTightOwn_to_own (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (mk : ProtoMessageKeyData) :
    ProtoMessageKeyTightOwn block ptr mk ⊢
      ProtoMessageKeyOwn block ptr .full mk := by
  unfold ProtoMessageKeyTightOwn ProtoMessageKeyOwn
  refine AtomSep.sepExists_elim fun pad => ?_
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_elim_left fun hp => pure_sepConj_intro_left hp ?_
  sep_rw [rustVecU8TightOwn_to_own block ptr mk.cipherKey,
    rustVecU8TightOwn_to_own block (ptr + 24#64) mk.macKey,
    rustVecU8TightOwn_to_own block (ptr + 48#64) mk.iv,
    rustVecU8TightOwn_to_own block (ptr + 72#64) mk.seed]
  sep_perm

private theorem addPState_eq_zero_of_lt63 {n : Nat} (h : n < 2 ^ 63) :
    ((AtomSep.addPState (BitVec.ofNat 64 n) 1#64).z) = false := by
  have h1 := AtomSep.AddWithCarry_add_fst (BitVec.ofNat 64 n) 1#64
  have h2 := ofNat64_add_one_ne_zero h
  dsimp only [AtomSep.addPState, AtomSep.AddWithCarry] at h1 ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢; rw [h1]; exact h2

/-- Cost-parametric `AbiSpec` for `Natural/Bug20`'s outlined `MessageKey::clone`
(`112` B frame). Definitionally equal (`rfl`) to `bug20MkCloneSpec` at
`(mallocPhysCost, mallocSlotsCost)`. -/
def bug20MkCloneCostSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (allocPhys allocSlots : Nat → Nat)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧
      sretPtr.toNat + 104 ≤ 2 ^ 64 ∧ ProtoMessageKeyCloneBounded mk ∧
      mkCost allocPhys mk ≤ physAvail ∧
      mkCost allocSlots mk ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 104 ∗
    ProtoMessageKeyOwn srcBlock srcPtr dq mk ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoMessageKeyTightOwn dstBlock sretPtr mk ∗
    ProtoMessageKeyOwn srcBlock srcPtr dq mk ∗
    heap (physAvail - mkCost allocPhys mk)
      (slotsAvail - mkCost allocSlots mk)

#derive_abi_frames bug20MkCloneCostSpec

/-- `AbiSpec` for `Natural/Bug20`'s outlined `MessageKey::clone` (`112` B frame). -/
def bug20MkCloneSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧
      sretPtr.toNat + 104 ≤ 2 ^ 64 ∧ ProtoMessageKeyCloneBounded mk ∧
      mkCost mallocPhysCost mk ≤ physAvail ∧
      mkCost mallocSlotsCost mk ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 104 ∗
    ProtoMessageKeyOwn srcBlock srcPtr dq mk ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoMessageKeyTightOwn dstBlock sretPtr mk ∗
    ProtoMessageKeyOwn srcBlock srcPtr dq mk ∗
    heap (physAvail - mkCost mallocPhysCost mk)
      (slotsAvail - mkCost mallocSlotsCost mk)

#derive_abi_frames bug20MkCloneSpec

/-- Parameterized `Chain::clone` `AbiSpec` with configurable frame/callee stack
(used with `352 + allocStackNeed` for `Natural/Bug20`). -/
def bug20ChainCloneSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 352 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧
      sretPtr.toNat + 104 ≤ 2 ^ 64 ∧ ProtoChainCloneBounded ch ∧
      protoChainClonePhysCost ch ≤ physAvail ∧
      protoChainCloneSlotsCost ch ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 104 ∗
    ProtoChainOwn srcBlock srcPtr dq ch ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ProtoChainOwn dstBlock sretPtr .full ch ∗
    ProtoChainOwn srcBlock srcPtr dq ch ∗
    heap (physAvail - protoChainClonePhysCost ch)
      (slotsAvail - protoChainCloneSlotsCost ch)

#derive_abi_frames bug20ChainCloneSpec

/-! ## 2. Proof of `bug20_mk_clone_ok` (`Bug20MkCloneDecomp`) -/

private theorem b20_irFnOk_abi2_1 {fn : VDec.IR.IRFn} {callees : CalleeEnv}
    {s : AbiSpec} (hallocas : fn.allocas = [])
    (h : ∀ ab a0 a1,
      IRReaches fn callees ab
        (fun rv => VDec.Lift.abiCallPost s [.i64 a0, .i64 a1] 1 rv ∗ emp)
        fn.entry [.i64 a0, .i64 a1]
        (s.pre { x0 := a0, x1 := a1 } ∗ emp)
        (tailPost := fun rv =>
          VDec.Lift.abiCallPost s [.i64 a0, .i64 a1] 1 rv ∗ emp)) :
    IRFnOk fn callees (abiCallSpec 2 1 s) := by
  intro ab args
  rcases hpack : VDec.Lift.packArgsAux {} 0 2 args with _ | rb0
  · change IRReaches _ _ _ _ _ _
      (Option.elim (VDec.Lift.packArgsAux {} 0 2 args) ⌜False⌝ _ ∗ _) _
    rw [hpack]; dsimp only [Option.elim]; ir_pure_left hF; exact hF.elim
  rcases args with _ | ⟨v0, r0⟩; · simp [VDec.Lift.packArgsAux] at hpack
  cases v0 <;> try simp [VDec.Lift.packArgsAux] at hpack
  rcases r0 with _ | ⟨v1, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
  cases v1 <;> try simp [VDec.Lift.packArgsAux] at hpack
  rcases r1 with _ | _ <;> try simp [VDec.Lift.packArgsAux] at hpack
  rw [show allocasUninit ab fn.allocas 0 = emp by rw [hallocas]; rfl]
  rw [hallocas]
  exact h ab _ _

private def mkCloneCallees (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (dstBlock : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat) (allocPhys allocSlots : Nat → Nat) : CalleeEnv :=
  calleeEnvOfList pl bug20MkCloneMachCFG.symSigs [
    fun s => ∃ pa sa,
      s = abiCallSpec 2 1
        (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ allocPhys allocSlots
          pa sa allocStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ dq bs, s = abiCallSpec 3 1 (memcpyUninitSpec dq bs)
  ]

private theorem mk_clone_callees_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (dstBlock : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat) (allocPhys allocSlots : Nat → Nat)
    (hnoVen : ∀ off, pl.veneerAt bug20MkCloneAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ allocPhys allocSlots
        pa sa allocStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hmemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec dq bs)) :
    VDec.Lift.CalleeAbiEnv onExit bug20MkCloneAtom pl ctx allocStackNeed
      bug20MkCloneMachCFG.symSigs
      (mkCloneCallees pl heap dstBlock allocStackNeed allocPhys allocSlots)
      bug20MkCloneMachCFG.sretSyms := by
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨pa, sa, hs⟩ =>
        ⟨unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ allocPhys allocSlots
            pa sa allocStackNeed, hs,
          ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.le_refl _, halloc pa sa⟩
  | 1 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ hs => ⟨rustNoAllocShimSpec, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
        by dsimp [rustNoAllocShimSpec]; omega, hshim⟩
  | 2 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨dq, bs, hs⟩ =>
        ⟨memcpyUninitSpec dq bs, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
          Nat.zero_le _, hmemcpy dq bs⟩

set_option maxHeartbeats 800000 in
theorem bug20_mk_clone_unified_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat) (allocPhys allocSlots : Nat → Nat)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded bug20MkCloneAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug20MkCloneAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ allocPhys allocSlots
        pa sa allocStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hmemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec dq bs)) :
    AbiCallOk onExit (pl.atomAddr bug20MkCloneAtom.id) ctx
      (bug20MkCloneCostSpec heap dstBlock srcBlock allocPhys allocSlots
        sretPtr srcPtr dq mk physAvail slotsAvail allocStackNeed) := by
  have honly : OnlyArgsRets 2 1
      (bug20MkCloneCostSpec heap dstBlock srcBlock allocPhys allocSlots
        sretPtr srcPtr dq mk physAvail slotsAvail allocStackNeed) :=
    ⟨fun _ => rfl, fun _ _ => rfl⟩
  refine liftFnAtom_abi_sound_withMaxCalleeStack bug20MkCloneAtom
    bug20MkCloneMachCFG bug20MkCloneHints bug20MkCloneIR
    (mkCloneCallees pl heap dstBlock allocStackNeed allocPhys allocSlots)
    (bug20MkCloneCostSpec heap dstBlock srcBlock allocPhys allocSlots
      sretPtr srcPtr dq mk physAvail slotsAvail allocStackNeed)
    2 1 allocStackNeed hcode bug20MkClone_decompiled bug20MkClone_all64
    rfl rfl rfl (hstack := rfl) honly
    (mk_clone_callees_ok heap dstBlock allocStackNeed allocPhys allocSlots
      hnoVen halloc hshim hmemcpy) ?_
  refine b20_irFnOk_abi2_1 rfl ?_
  intro ab a0 a1
  dsimp only [bug20MkCloneCostSpec]
  ir_pure_left ⟨ha0, ha1, hsret104, hbdd, hphys, hslots⟩
  subst a0 a1
  obtain ⟨hcMax, hmMax, hiMax, hsMax⟩ := hbdd
  have hmax63 := max_malloc_req_lt_pow63
  -- Unpack source ProtoMessageKeyOwn
  ir_sep_rw [show ProtoMessageKeyOwn srcBlock srcPtr dq mk =
    (∃ₛ srcPad : List (BitVec 8),
      ⌜srcPtr.toNat + 104 ≤ 2 ^ 64 ∧ srcPad.length = 4⌝ ∗
      RustVecU8Own srcBlock srcPtr dq mk.cipherKey ∗
      RustVecU8Own srcBlock (srcPtr + 24#64) dq mk.macKey ∗
      RustVecU8Own srcBlock (srcPtr + 48#64) dq mk.iv ∗
      RustVecU8Own srcBlock (srcPtr + 72#64) dq mk.seed ∗
      ptsToU32 (srcPtr + 96#64) dq mk.index ∗
      ptsTo (srcPtr + 100#64) dq srcPad) from rfl]
  ir_exists srcPad; ir_pure_left ⟨hsrc104, hsrcPad⟩
  ir_sep_rw [show RustVecU8Own srcBlock srcPtr dq mk.cipherKey =
    (∃ₛ cCap cBuf, ⌜srcPtr.toNat + 24 ≤ 2 ^ 64 ∧ mk.cipherKey.length ≤ cCap ∧
      cCap < 2 ^ 63 ∧ cBuf ≠ 0#64 ∧ cBuf.toNat + cCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 srcPtr dq (BitVec.ofNat 64 cCap) ∗
      ptsToU64 (srcPtr + 8#64) dq cBuf ∗
      ptsToU64 (srcPtr + 16#64) dq (BitVec.ofNat 64 mk.cipherKey.length) ∗
      (if cCap = 0 then emp else
        ptsTo cBuf dq mk.cipherKey ∗
        (if dq = .full then
          ptsToUninit (cBuf + BitVec.ofNat 64 mk.cipherKey.length)
            (cCap - mk.cipherKey.length) ∗ srcBlock cBuf cCap
         else emp))) from rfl]
  ir_exists cCap; ir_exists cBuf
  ir_pure_left ⟨hcV, hcLe, hcCap63, hcNe, hcBufBd⟩
  have hcLen63 : mk.cipherKey.length < 2 ^ 63 := by omega
  ir_sep_rw [show RustVecU8Own srcBlock (srcPtr + 24#64) dq mk.macKey =
    (∃ₛ mCap mBuf, ⌜(srcPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧
      mk.macKey.length ≤ mCap ∧ mCap < 2 ^ 63 ∧
      mBuf ≠ 0#64 ∧ mBuf.toNat + mCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 (srcPtr + 24#64) dq (BitVec.ofNat 64 mCap) ∗
      ptsToU64 (srcPtr + 24#64 + 8#64) dq mBuf ∗
      ptsToU64 (srcPtr + 24#64 + 16#64) dq (BitVec.ofNat 64 mk.macKey.length) ∗
      (if mCap = 0 then emp else
        ptsTo mBuf dq mk.macKey ∗
        (if dq = .full then
          ptsToUninit (mBuf + BitVec.ofNat 64 mk.macKey.length)
            (mCap - mk.macKey.length) ∗ srcBlock mBuf mCap
         else emp))) from rfl]
  ir_exists mCap; ir_exists mBuf
  ir_pure_left ⟨hmV, hmLe, hmCap63, hmNe, hmBufBd⟩
  have hmLen63 : mk.macKey.length < 2 ^ 63 := by omega
  ir_sep_rw [show RustVecU8Own srcBlock (srcPtr + 48#64) dq mk.iv =
    (∃ₛ iCap iBuf, ⌜(srcPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧
      mk.iv.length ≤ iCap ∧ iCap < 2 ^ 63 ∧
      iBuf ≠ 0#64 ∧ iBuf.toNat + iCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 iCap) ∗
      ptsToU64 (srcPtr + 48#64 + 8#64) dq iBuf ∗
      ptsToU64 (srcPtr + 48#64 + 16#64) dq (BitVec.ofNat 64 mk.iv.length) ∗
      (if iCap = 0 then emp else
        ptsTo iBuf dq mk.iv ∗
        (if dq = .full then
          ptsToUninit (iBuf + BitVec.ofNat 64 mk.iv.length)
            (iCap - mk.iv.length) ∗ srcBlock iBuf iCap
         else emp))) from rfl]
  ir_exists iCap; ir_exists iBuf
  ir_pure_left ⟨hiV, hiLe, hiCap63, hiNe, hiBufBd⟩
  have hiLen63 : mk.iv.length < 2 ^ 63 := by omega
  ir_sep_rw [show RustVecU8Own srcBlock (srcPtr + 72#64) dq mk.seed =
    (∃ₛ sCap sBuf, ⌜(srcPtr + 72#64).toNat + 24 ≤ 2 ^ 64 ∧
      mk.seed.length ≤ sCap ∧ sCap < 2 ^ 63 ∧
      sBuf ≠ 0#64 ∧ sBuf.toNat + sCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 sCap) ∗
      ptsToU64 (srcPtr + 72#64 + 8#64) dq sBuf ∗
      ptsToU64 (srcPtr + 72#64 + 16#64) dq (BitVec.ofNat 64 mk.seed.length) ∗
      (if sCap = 0 then emp else
        ptsTo sBuf dq mk.seed ∗
        (if dq = .full then
          ptsToUninit (sBuf + BitVec.ofNat 64 mk.seed.length)
            (sCap - mk.seed.length) ∗ srcBlock sBuf sCap
         else emp))) from rfl]
  ir_exists sCap; ir_exists sBuf
  ir_pure_left ⟨hsV, hsLe, hsCap63, hsNe, hsBufBd⟩
  have hsLen63 : mk.seed.length < 2 ^ 63 := by omega
  simp only [BitVec.add_assoc]
  -- Shared post/tail goals
  let postGoal : List Val → SepProp := fun rv =>
    VDec.Lift.abiCallPost
      (bug20MkCloneCostSpec heap dstBlock srcBlock allocPhys allocSlots sretPtr
        srcPtr dq mk physAvail slotsAvail allocStackNeed)
      [.i64 sretPtr, .i64 srcPtr] 1 rv ∗ emp
  let SrcRest : SepProp :=
    ptsToU64 srcPtr dq (BitVec.ofNat 64 cCap) ∗
    ptsToU64 (srcPtr + 8#64) dq cBuf ∗
    ptsToU64 (srcPtr + 16#64) dq (BitVec.ofNat 64 mk.cipherKey.length) ∗
    (if cCap = 0 then emp else ptsTo cBuf dq mk.cipherKey ∗
      (if dq = .full then ptsToUninit (cBuf + BitVec.ofNat 64 mk.cipherKey.length)
        (cCap - mk.cipherKey.length) ∗ srcBlock cBuf cCap else emp)) ∗
    ptsToU64 (srcPtr + 24#64) dq (BitVec.ofNat 64 mCap) ∗
    ptsToU64 (srcPtr + 32#64) dq mBuf ∗
    ptsToU64 (srcPtr + 40#64) dq (BitVec.ofNat 64 mk.macKey.length) ∗
    (if mCap = 0 then emp else ptsTo mBuf dq mk.macKey ∗
      (if dq = .full then ptsToUninit (mBuf + BitVec.ofNat 64 mk.macKey.length)
        (mCap - mk.macKey.length) ∗ srcBlock mBuf mCap else emp)) ∗
    ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 iCap) ∗
    ptsToU64 (srcPtr + 56#64) dq iBuf ∗
    ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗
    (if iCap = 0 then emp else ptsTo iBuf dq mk.iv ∗
      (if dq = .full then ptsToUninit (iBuf + BitVec.ofNat 64 mk.iv.length)
        (iCap - mk.iv.length) ∗ srcBlock iBuf iCap else emp)) ∗
    ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 sCap) ∗
    ptsToU64 (srcPtr + 80#64) dq sBuf ∗
    ptsToU64 (srcPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗
    (if sCap = 0 then emp else ptsTo sBuf dq mk.seed ∗
      (if dq = .full then ptsToUninit (sBuf + BitVec.ofNat 64 mk.seed.length)
        (sCap - mk.seed.length) ∗ srcBlock sBuf sCap else emp)) ∗
    ptsToU32 (srcPtr + 96#64) dq mk.index ∗
    ptsTo (srcPtr + 100#64) dq srcPad
  have hpackSrc : SrcRest ⊢ ProtoMessageKeyOwn srcBlock srcPtr dq mk := by
    dsimp only [SrcRest]; unfold ProtoMessageKeyOwn
    refine Entails.trans ?_ (sepExists_intro _ srcPad)
    refine pure_sepConj_intro_left ⟨hsrc104, hsrcPad⟩ ?_
    have hvc := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr)
      (bufPtr := cBuf) (dq := dq) (cap := cCap) (bs := mk.cipherKey)
      ⟨hcV, hcLe, hcCap63, hcNe, hcBufBd⟩
    have hvm := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 24#64)
      (bufPtr := mBuf) (dq := dq) (cap := mCap) (bs := mk.macKey)
      ⟨hmV, hmLe, hmCap63, hmNe, hmBufBd⟩
    have hvi := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 48#64)
      (bufPtr := iBuf) (dq := dq) (cap := iCap) (bs := mk.iv)
      ⟨hiV, hiLe, hiCap63, hiNe, hiBufBd⟩
    have hvs := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 72#64)
      (bufPtr := sBuf) (dq := dq) (cap := sCap) (bs := mk.seed)
      ⟨hsV, hsLe, hsCap63, hsNe, hsBufBd⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvm hvi hvs
    sep_rw [hvc, hvm, hvi, hvs]; sep_perm
  -- B13 continuation: write all 104 bytes to sretPtr and return sretPtr
  have hb13 : ∀ (oc om oi os dummy0 : BitVec 64),
      (mk.cipherKey.length = 0 → oc = 1#64) →
      (mk.macKey.length = 0 → om = 1#64) →
      (mk.iv.length = 0 → oi = 1#64) →
      (mk.seed.length = 0 → os = 1#64) →
      IRReaches bug20MkCloneIR (mkCloneCallees pl heap dstBlock allocStackNeed allocPhys allocSlots) ab postGoal 13
        [.i64 sretPtr, .i64 (mk.index.zeroExtend 64),
         .i64 (BitVec.ofNat 64 mk.cipherKey.length), .i64 oc,
         .i64 (BitVec.ofNat 64 mk.macKey.length), .i64 om,
         .i64 (BitVec.ofNat 64 mk.iv.length), .i64 oi,
         .i64 (BitVec.ofNat 64 mk.seed.length), .i64 os, .i64 dummy0]
        (ptsToUninit sretPtr 104 ∗
          ClonedVecParts dstBlock oc mk.cipherKey ∗
          ClonedVecParts dstBlock om mk.macKey ∗
          ClonedVecParts dstBlock oi mk.iv ∗
          ClonedVecParts dstBlock os mk.seed ∗
          SrcRest ∗
          heap (physAvail - mkCost allocPhys mk)
            (slotsAvail - mkCost allocSlots mk))
        (tailPost := postGoal) := by
    intro oc om oi os dummy0 hoc0 hom0 hoi0 hos0
    ir_alloca_split sretPtr, [16, 16, 16, 16, 16, 16, 4, 4]
    ir_materialize_uninit (sretPtr + 100#64), outPad, houtPad
    ir_blk bug20MkClone_ir_13
    have htrIdx : BitVec.truncate 32 (mk.index.zeroExtend 64) = mk.index := by
      bv_omega
    rw [htrIdx]
    have hmkTight :
        (ptsToU64 sretPtr .full (BitVec.ofNat 64 mk.cipherKey.length) ∗
          ptsToU64 (sretPtr + 8#64) .full oc ∗
          ptsToU64 (sretPtr + 16#64) .full
            (BitVec.ofNat 64 mk.cipherKey.length) ∗
          ClonedVecParts dstBlock oc mk.cipherKey ∗
          ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 mk.macKey.length) ∗
          ptsToU64 (sretPtr + 32#64) .full om ∗
          ptsToU64 (sretPtr + 40#64) .full (BitVec.ofNat 64 mk.macKey.length) ∗
          ClonedVecParts dstBlock om mk.macKey ∗
          ptsToU64 (sretPtr + 48#64) .full (BitVec.ofNat 64 mk.iv.length) ∗
          ptsToU64 (sretPtr + 56#64) .full oi ∗
          ptsToU64 (sretPtr + 64#64) .full (BitVec.ofNat 64 mk.iv.length) ∗
          ClonedVecParts dstBlock oi mk.iv ∗
          ptsToU64 (sretPtr + 72#64) .full (BitVec.ofNat 64 mk.seed.length) ∗
          ptsToU64 (sretPtr + 80#64) .full os ∗
          ptsToU64 (sretPtr + 88#64) .full (BitVec.ofNat 64 mk.seed.length) ∗
          ClonedVecParts dstBlock os mk.seed ∗
          ptsToU32 (sretPtr + 96#64) .full mk.index ∗
          ptsTo (sretPtr + 100#64) .full outPad) ⊢
        ProtoMessageKeyTightOwn dstBlock sretPtr mk := by
      unfold ProtoMessageKeyTightOwn
      refine Entails.trans ?_ (sepExists_intro _ outPad)
      refine pure_sepConj_intro_left ⟨hsret104, houtPad⟩ ?_
      have hv1 :
          (ptsToU64 sretPtr .full (BitVec.ofNat 64 mk.cipherKey.length) ∗
            ptsToU64 (sretPtr + 8#64) .full oc ∗
            ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 mk.cipherKey.length) ∗
            ClonedVecParts dstBlock oc mk.cipherKey) ⊢
          RustVecU8TightOwn dstBlock sretPtr mk.cipherKey := by
        unfold RustVecU8TightOwn
        refine Entails.trans ?_ (sepExists_intro _ oc)
        exact pure_sepConj_intro_left ⟨by bv_omega, hoc0⟩ Entails.rfl
      have hv2 :
          (ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 mk.macKey.length) ∗
            ptsToU64 (sretPtr + 32#64) .full om ∗
            ptsToU64 (sretPtr + 40#64) .full (BitVec.ofNat 64 mk.macKey.length) ∗
            ClonedVecParts dstBlock om mk.macKey) ⊢
          RustVecU8TightOwn dstBlock (sretPtr + 24#64) mk.macKey := by
        unfold RustVecU8TightOwn
        refine Entails.trans ?_ (sepExists_intro _ om)
        rw [show (sretPtr + 24#64) + 8#64 = sretPtr + 32#64 by bv_omega,
          show (sretPtr + 24#64) + 16#64 = sretPtr + 40#64 by bv_omega]
        exact pure_sepConj_intro_left ⟨by bv_omega, hom0⟩ Entails.rfl
      have hv3 :
          (ptsToU64 (sretPtr + 48#64) .full (BitVec.ofNat 64 mk.iv.length) ∗
            ptsToU64 (sretPtr + 56#64) .full oi ∗
            ptsToU64 (sretPtr + 64#64) .full (BitVec.ofNat 64 mk.iv.length) ∗
            ClonedVecParts dstBlock oi mk.iv) ⊢
          RustVecU8TightOwn dstBlock (sretPtr + 48#64) mk.iv := by
        unfold RustVecU8TightOwn
        refine Entails.trans ?_ (sepExists_intro _ oi)
        rw [show (sretPtr + 48#64) + 8#64 = sretPtr + 56#64 by bv_omega,
          show (sretPtr + 48#64) + 16#64 = sretPtr + 64#64 by bv_omega]
        exact pure_sepConj_intro_left ⟨by bv_omega, hoi0⟩ Entails.rfl
      have hv4 :
          (ptsToU64 (sretPtr + 72#64) .full (BitVec.ofNat 64 mk.seed.length) ∗
            ptsToU64 (sretPtr + 80#64) .full os ∗
            ptsToU64 (sretPtr + 88#64) .full (BitVec.ofNat 64 mk.seed.length) ∗
            ClonedVecParts dstBlock os mk.seed) ⊢
          RustVecU8TightOwn dstBlock (sretPtr + 72#64) mk.seed := by
        unfold RustVecU8TightOwn
        refine Entails.trans ?_ (sepExists_intro _ os)
        rw [show (sretPtr + 72#64) + 8#64 = sretPtr + 80#64 by bv_omega,
          show (sretPtr + 72#64) + 16#64 = sretPtr + 88#64 by bv_omega]
        exact pure_sepConj_intro_left ⟨by bv_omega, hos0⟩ Entails.rfl
      sep_rw [hv1, hv2, hv3, hv4]; sep_perm
    dsimp only [postGoal, VDec.Lift.abiCallPost, VDec.Lift.regsOfArgs,
      bug20MkCloneCostSpec]
    change _ ⊢ ((ProtoMessageKeyTightOwn dstBlock sretPtr mk ∗
      ProtoMessageKeyOwn srcBlock srcPtr dq mk ∗
      heap (physAvail - mkCost allocPhys mk)
        (slotsAvail - mkCost allocSlots mk)) ∗ emp)
    sep_rw [hmkTight, hpackSrc]; sep_cancel
  -- Helper for cloning field 4 (seed): B7 (nonempty) or B12 (empty)
  have hseed : ∀ (oc om oi dummy0 : BitVec 64) (pa sa : Nat),
      (mk.cipherKey.length = 0 → oc = 1#64) →
      (mk.macKey.length = 0 → om = 1#64) →
      (mk.iv.length = 0 → oi = 1#64) →
      pa = physAvail - vecU8Cost allocPhys mk.cipherKey -
        vecU8Cost allocPhys mk.macKey - vecU8Cost allocPhys mk.iv →
      sa = slotsAvail - vecU8Cost allocSlots mk.cipherKey -
        vecU8Cost allocSlots mk.macKey - vecU8Cost allocSlots mk.iv →
      (mk.seed.length ≠ 0 →
        IRReaches bug20MkCloneIR (mkCloneCallees pl heap dstBlock allocStackNeed allocPhys allocSlots) ab postGoal 7
          [.i64 oc, .i64 (mk.index.zeroExtend 64), .i64 srcPtr,
           .i64 (BitVec.ofNat 64 mk.seed.length), .i64 sretPtr,
           .i64 (BitVec.ofNat 64 mk.cipherKey.length),
           .i64 (BitVec.ofNat 64 mk.macKey.length), .i64 om,
           .i64 (BitVec.ofNat 64 mk.iv.length), .i64 oi]
          (ptsToUninit sretPtr 104 ∗ ClonedVecParts dstBlock oc mk.cipherKey ∗
            ClonedVecParts dstBlock om mk.macKey ∗ ClonedVecParts dstBlock oi mk.iv ∗
            SrcRest ∗ heap pa sa) (tailPost := postGoal)) ∧
      (mk.seed.length = 0 →
        IRReaches bug20MkCloneIR (mkCloneCallees pl heap dstBlock allocStackNeed allocPhys allocSlots) ab postGoal 12
          [.i64 sretPtr, .i64 (mk.index.zeroExtend 64),
           .i64 (BitVec.ofNat 64 mk.cipherKey.length), .i64 oc,
           .i64 (BitVec.ofNat 64 mk.macKey.length), .i64 om,
           .i64 (BitVec.ofNat 64 mk.iv.length), .i64 oi,
           .i64 (BitVec.ofNat 64 mk.seed.length), .i64 dummy0]
          (ptsToUninit sretPtr 104 ∗ ClonedVecParts dstBlock oc mk.cipherKey ∗
            ClonedVecParts dstBlock om mk.macKey ∗ ClonedVecParts dstBlock oi mk.iv ∗
            SrcRest ∗ heap pa sa) (tailPost := postGoal)) := by
    intro oc om oi dummy0 pa sa hoc0 hom0 hoi0 hpa hsa
    constructor
    · intro hsNz
      have hsCapNe0 : sCap ≠ 0 := by omega
      have hpCost : allocPhys mk.seed.length ≤ pa := by
        subst hpa; unfold mkCost at hphys; unfold vecU8Cost at hphys ⊢
        simp only [hsNz, ↓reduceIte] at hphys; omega
      have hsCost : allocSlots mk.seed.length ≤ sa := by
        subst hsa; unfold mkCost at hslots; unfold vecU8Cost at hslots ⊢
        simp only [hsNz, ↓reduceIte] at hslots; omega
      have hpaEnd : pa - allocPhys mk.seed.length =
          physAvail - mkCost allocPhys mk := by
        subst hpa; unfold mkCost vecU8Cost; simp only [hsNz, ↓reduceIte]; omega
      have hsaEnd : sa - allocSlots mk.seed.length =
          slotsAvail - mkCost allocSlots mk := by
        subst hsa; unfold mkCost vecU8Cost; simp only [hsNz, ↓reduceIte]; omega
      dsimp only [SrcRest]
      ir_blk bug20MkClone_ir_7
      ir_call rustNoAllocShimSpec
      ir_steps
      ir_call (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ allocPhys allocSlots pa sa allocStackNeed) with os
      swap
      · exact ⟨by rw [ofNat64_toNat (by omega)]; omega,
          by rw [ofNat64_toNat (by omega)]; omega,
          by decide,
          by rw [ofNat64_toNat (by omega), show (BitVec.zeroExtend 64 1#32).toNat = 1 from rfl]; omega,
          by rw [ofNat64_toNat (by omega)]; exact hpCost,
          by rw [ofNat64_toNat (by omega)]; exact hsCost⟩
      ir_pure_left ⟨hosNe, _, _, hosBd⟩
      rw [ofNat64_toNat (by omega)] at hosBd
      ir_steps
      ir_branch hosNull
      · exfalso; exact hosNe (by simpa using hosNull)
      · ir_blk bug20MkClone_ir_8
        simp only [hsCapNe0, ↓reduceIte]
        ir_call (memcpyUninitSpec dq mk.seed) with _mcs
        swap
        · exact ⟨by rw [ofNat64_toNat (by omega)],
            by rw [ofNat64_toNat (by omega)]; exact hosBd,
            by rw [ofNat64_toNat (by omega)]; omega⟩
        ir_pure_left _
        rw [ofNat64_toNat (by omega)]
        ir_steps
        rw [hpaEnd, hsaEnd]
        have htr : BitVec.zeroExtend 64
            (BitVec.truncate 32 (mk.index.zeroExtend 64)) =
            mk.index.zeroExtend 64 := by bv_omega
        simp only [htr]
        have hcv := clonedVecParts_nonempty (block := dstBlock) (outBuf := os)
          (bs := mk.seed) hsNz hsLen63 hosNe hosBd
        exact IRReaches.conseq (by
          conv_rhs => dsimp only [SrcRest]; simp only [hsCapNe0, ↓reduceIte]
          sep_rw [hcv]; sep_cancel)
          (hb13 oc om oi os _ hoc0 hom0 hoi0 (fun h => absurd h hsNz))
    · intro hs0
      have hpaEnd : pa = physAvail - mkCost allocPhys mk := by
        subst hpa; unfold mkCost vecU8Cost; simp only [hs0, ↓reduceIte]; omega
      have hsaEnd : sa = slotsAvail - mkCost allocSlots mk := by
        subst hsa; unfold mkCost vecU8Cost; simp only [hs0, ↓reduceIte]; omega
      ir_blk bug20MkClone_ir_12
      rw [hpaEnd, hsaEnd]
      have hcv := clonedVecParts_empty dstBlock
      have hnil : mk.seed = [] := List.eq_nil_of_length_eq_zero hs0
      exact IRReaches.conseq (by
        rw [hnil]
        refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
        sep_rw [hcv]; sep_cancel)
        (hb13 oc om oi 1#64 _ hoc0 hom0 hoi0 (fun _ => rfl))
  -- Field 3 (iv): B5 (nonempty) or B11 (empty)
  have hiv : ∀ (oc om dummy0 : BitVec 64) (pa sa : Nat),
      (mk.cipherKey.length = 0 → oc = 1#64) →
      (mk.macKey.length = 0 → om = 1#64) →
      pa = physAvail - vecU8Cost allocPhys mk.cipherKey -
        vecU8Cost allocPhys mk.macKey →
      sa = slotsAvail - vecU8Cost allocSlots mk.cipherKey -
        vecU8Cost allocSlots mk.macKey →
      (mk.iv.length ≠ 0 →
        IRReaches bug20MkCloneIR (mkCloneCallees pl heap dstBlock allocStackNeed allocPhys allocSlots) ab postGoal 5
          [.i64 srcPtr, .i64 (BitVec.ofNat 64 mk.iv.length), .i64 oc,
           .i64 (mk.index.zeroExtend 64), .i64 sretPtr,
           .i64 (BitVec.ofNat 64 mk.cipherKey.length),
           .i64 (BitVec.ofNat 64 mk.macKey.length), .i64 om]
          (ptsToUninit sretPtr 104 ∗ ClonedVecParts dstBlock oc mk.cipherKey ∗
            ClonedVecParts dstBlock om mk.macKey ∗ SrcRest ∗ heap pa sa)
          (tailPost := postGoal)) ∧
      (mk.iv.length = 0 →
        IRReaches bug20MkCloneIR (mkCloneCallees pl heap dstBlock allocStackNeed allocPhys allocSlots) ab postGoal 11
          [.i64 srcPtr, .i64 oc, .i64 (mk.index.zeroExtend 64), .i64 sretPtr,
           .i64 (BitVec.ofNat 64 mk.cipherKey.length),
           .i64 (BitVec.ofNat 64 mk.macKey.length), .i64 om,
           .i64 (BitVec.ofNat 64 mk.iv.length), .i64 dummy0]
          (ptsToUninit sretPtr 104 ∗ ClonedVecParts dstBlock oc mk.cipherKey ∗
            ClonedVecParts dstBlock om mk.macKey ∗ SrcRest ∗ heap pa sa)
          (tailPost := postGoal)) := by
    intro oc om dummy0 pa sa hoc0 hom0 hpa hsa
    constructor
    · intro hiNz
      have hiCapNe0 : iCap ≠ 0 := by omega
      have hpCost : allocPhys mk.iv.length ≤ pa := by
        subst hpa; unfold mkCost at hphys; unfold vecU8Cost at hphys ⊢
        simp only [hiNz, ↓reduceIte] at hphys; omega
      have hsCost : allocSlots mk.iv.length ≤ sa := by
        subst hsa; unfold mkCost at hslots; unfold vecU8Cost at hslots ⊢
        simp only [hiNz, ↓reduceIte] at hslots; omega
      dsimp only [SrcRest]
      ir_blk bug20MkClone_ir_5
      ir_call rustNoAllocShimSpec
      ir_steps
      ir_call (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ allocPhys allocSlots pa sa allocStackNeed) with oi
      swap
      · exact ⟨by rw [ofNat64_toNat (by omega)]; omega,
          by rw [ofNat64_toNat (by omega)]; omega,
          by decide,
          by rw [ofNat64_toNat (by omega), show (BitVec.zeroExtend 64 1#32).toNat = 1 from rfl]; omega,
          by rw [ofNat64_toNat (by omega)]; exact hpCost,
          by rw [ofNat64_toNat (by omega)]; exact hsCost⟩
      ir_pure_left ⟨hoiNe, _, _, hoiBd⟩
      rw [ofNat64_toNat (by omega)] at hoiBd
      ir_steps
      ir_branch hoiNull
      · exfalso; exact hoiNe (by simpa using hoiNull)
      · ir_blk bug20MkClone_ir_6
        simp only [hiCapNe0, ↓reduceIte]
        ir_call (memcpyUninitSpec dq mk.iv) with _mci
        swap
        · exact ⟨by rw [ofNat64_toNat (by omega)],
            by rw [ofNat64_toNat (by omega)]; exact hoiBd,
            by rw [ofNat64_toNat (by omega)]; omega⟩
        ir_pure_left _
        rw [ofNat64_toNat (by omega)]
        ir_steps
        have hcv := clonedVecParts_nonempty (block := dstBlock) (outBuf := oi)
          (bs := mk.iv) hiNz hiLen63 hoiNe hoiBd
        have hpa' : pa - allocPhys mk.iv.length =
            physAvail - vecU8Cost allocPhys mk.cipherKey -
              vecU8Cost allocPhys mk.macKey -
              vecU8Cost allocPhys mk.iv := by
          subst hpa; unfold vecU8Cost; simp only [hiNz, ↓reduceIte]
        have hsa' : sa - allocSlots mk.iv.length =
            slotsAvail - vecU8Cost allocSlots mk.cipherKey -
              vecU8Cost allocSlots mk.macKey -
              vecU8Cost allocSlots mk.iv := by
          subst hsa; unfold vecU8Cost; simp only [hiNz, ↓reduceIte]
        by_cases hs0 : mk.seed.length = 0
        · ir_branch hbs
          · exact IRReaches.conseq (by
              dsimp only [SrcRest]; simp only [hiCapNe0, ↓reduceIte]
              sep_rw [hcv]; sep_cancel)
              ((hseed oc om oi _ _ _ hoc0 hom0 (fun h => absurd h hiNz)
                hpa' hsa').2 hs0)
          · exfalso; simp [hs0] at hbs
        · ir_branch hbs
          · exfalso; exact hs0 ((ofNat64_eq_zero_iff (by omega)).mp hbs)
          · exact IRReaches.conseq (by
              dsimp only [SrcRest]; simp only [hiCapNe0, ↓reduceIte]
              sep_rw [hcv]; sep_cancel)
              ((hseed oc om oi 0#64 _ _ hoc0 hom0 (fun h => absurd h hiNz)
                hpa' hsa').1 hs0)
    · intro hi0
      have hpa' : pa = physAvail - vecU8Cost allocPhys mk.cipherKey -
          vecU8Cost allocPhys mk.macKey - vecU8Cost allocPhys mk.iv := by
        subst hpa; unfold vecU8Cost; simp only [hi0, ↓reduceIte]; omega
      have hsa' : sa = slotsAvail - vecU8Cost allocSlots mk.cipherKey -
          vecU8Cost allocSlots mk.macKey -
          vecU8Cost allocSlots mk.iv := by
        subst hsa; unfold vecU8Cost; simp only [hi0, ↓reduceIte]; omega
      dsimp only [SrcRest]
      ir_blk bug20MkClone_ir_11
      have hnil : mk.iv = [] := List.eq_nil_of_length_eq_zero hi0
      have hcv := clonedVecParts_empty dstBlock
      by_cases hs0 : mk.seed.length = 0
      · ir_branch hbs
        · exfalso; simp [hs0] at hbs
        · exact IRReaches.conseq (by
            dsimp only [SrcRest]; rw [hnil]
            refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
            sep_rw [hcv]; sep_cancel)
            ((hseed oc om 1#64 _ _ _ hoc0 hom0 (fun _ => rfl) hpa' hsa').2 hs0)
      · ir_branch hbs
        · exact IRReaches.conseq (by
            dsimp only [SrcRest]; rw [hnil]
            refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
            sep_rw [hcv]; sep_cancel)
            ((hseed oc om 1#64 0#64 _ _ hoc0 hom0 (fun _ => rfl) hpa' hsa').1 hs0)
        · exfalso; simp only [bne_eq_false_iff_eq] at hbs
          exact hs0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbs))
  -- Field 2 (macKey): B3 (nonempty) or B10 (empty)
  have hmac : ∀ (oc dummy0 : BitVec 64) (pa sa : Nat),
      (mk.cipherKey.length = 0 → oc = 1#64) →
      pa = physAvail - vecU8Cost allocPhys mk.cipherKey →
      sa = slotsAvail - vecU8Cost allocSlots mk.cipherKey →
      (mk.macKey.length ≠ 0 →
        IRReaches bug20MkCloneIR (mkCloneCallees pl heap dstBlock allocStackNeed allocPhys allocSlots) ab postGoal 3
          [.i64 srcPtr, .i64 (BitVec.ofNat 64 mk.macKey.length), .i64 oc,
           .i64 (mk.index.zeroExtend 64), .i64 sretPtr,
           .i64 (BitVec.ofNat 64 mk.cipherKey.length)]
          (ptsToUninit sretPtr 104 ∗ ClonedVecParts dstBlock oc mk.cipherKey ∗
            SrcRest ∗ heap pa sa) (tailPost := postGoal)) ∧
      (mk.macKey.length = 0 →
        IRReaches bug20MkCloneIR (mkCloneCallees pl heap dstBlock allocStackNeed allocPhys allocSlots) ab postGoal 10
          [.i64 srcPtr, .i64 oc, .i64 (mk.index.zeroExtend 64), .i64 sretPtr,
           .i64 (BitVec.ofNat 64 mk.cipherKey.length),
           .i64 (BitVec.ofNat 64 mk.macKey.length), .i64 dummy0]
          (ptsToUninit sretPtr 104 ∗ ClonedVecParts dstBlock oc mk.cipherKey ∗
            SrcRest ∗ heap pa sa) (tailPost := postGoal)) := by
    intro oc dummy0 pa sa hoc0 hpa hsa
    constructor
    · intro hmNz
      have hmCapNe0 : mCap ≠ 0 := by omega
      have hpCost : allocPhys mk.macKey.length ≤ pa := by
        subst hpa; unfold mkCost at hphys; unfold vecU8Cost at hphys ⊢
        simp only [hmNz, ↓reduceIte] at hphys; omega
      have hsCost : allocSlots mk.macKey.length ≤ sa := by
        subst hsa; unfold mkCost at hslots; unfold vecU8Cost at hslots ⊢
        simp only [hmNz, ↓reduceIte] at hslots; omega
      dsimp only [SrcRest]
      ir_blk bug20MkClone_ir_3
      ir_call rustNoAllocShimSpec
      ir_steps
      ir_call (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ allocPhys allocSlots pa sa allocStackNeed) with om
      swap
      · exact ⟨by rw [ofNat64_toNat (by omega)]; omega,
          by rw [ofNat64_toNat (by omega)]; omega,
          by decide,
          by rw [ofNat64_toNat (by omega), show (BitVec.zeroExtend 64 1#32).toNat = 1 from rfl]; omega,
          by rw [ofNat64_toNat (by omega)]; exact hpCost,
          by rw [ofNat64_toNat (by omega)]; exact hsCost⟩
      ir_pure_left ⟨homNe, _, _, homBd⟩
      rw [ofNat64_toNat (by omega)] at homBd
      ir_steps
      ir_branch homNull
      · exfalso; exact homNe (by simpa using homNull)
      · ir_blk bug20MkClone_ir_4
        simp only [hmCapNe0, ↓reduceIte]
        ir_call (memcpyUninitSpec dq mk.macKey) with _mcm
        swap
        · exact ⟨by rw [ofNat64_toNat (by omega)],
            by rw [ofNat64_toNat (by omega)]; exact homBd,
            by rw [ofNat64_toNat (by omega)]; omega⟩
        ir_pure_left _
        rw [ofNat64_toNat (by omega)]
        ir_steps
        have hcv := clonedVecParts_nonempty (block := dstBlock) (outBuf := om)
          (bs := mk.macKey) hmNz hmLen63 homNe homBd
        have hpa' : pa - allocPhys mk.macKey.length =
            physAvail - vecU8Cost allocPhys mk.cipherKey -
              vecU8Cost allocPhys mk.macKey := by
          subst hpa; unfold vecU8Cost; simp only [hmNz, ↓reduceIte]
        have hsa' : sa - allocSlots mk.macKey.length =
            slotsAvail - vecU8Cost allocSlots mk.cipherKey -
              vecU8Cost allocSlots mk.macKey := by
          subst hsa; unfold vecU8Cost; simp only [hmNz, ↓reduceIte]
        by_cases hi0 : mk.iv.length = 0
        · ir_branch hbi
          · exact IRReaches.conseq (by
              dsimp only [SrcRest]; simp only [hmCapNe0, ↓reduceIte]
              sep_rw [hcv]; sep_cancel)
              ((hiv oc om _ _ _ hoc0 (fun h => absurd h hmNz) hpa' hsa').2 hi0)
          · exfalso; simp [hi0] at hbi
        · ir_branch hbi
          · exfalso; exact hi0 ((ofNat64_eq_zero_iff (by omega)).mp hbi)
          · exact IRReaches.conseq (by
              dsimp only [SrcRest]; simp only [hmCapNe0, ↓reduceIte]
              sep_rw [hcv]; sep_cancel)
              ((hiv oc om 0#64 _ _ hoc0 (fun h => absurd h hmNz) hpa' hsa').1 hi0)
    · intro hm0
      have hpa' : pa = physAvail - vecU8Cost allocPhys mk.cipherKey -
          vecU8Cost allocPhys mk.macKey := by
        subst hpa; unfold vecU8Cost; simp only [hm0, ↓reduceIte]; omega
      have hsa' : sa = slotsAvail - vecU8Cost allocSlots mk.cipherKey -
          vecU8Cost allocSlots mk.macKey := by
        subst hsa; unfold vecU8Cost; simp only [hm0, ↓reduceIte]; omega
      dsimp only [SrcRest]
      ir_blk bug20MkClone_ir_10
      have hnil : mk.macKey = [] := List.eq_nil_of_length_eq_zero hm0
      have hcv := clonedVecParts_empty dstBlock
      by_cases hi0 : mk.iv.length = 0
      · ir_branch hbi
        · exfalso; simp [hi0] at hbi
        · exact IRReaches.conseq (by
            dsimp only [SrcRest]; rw [hnil]
            refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
            sep_rw [hcv]; sep_cancel)
            ((hiv oc 1#64 _ _ _ hoc0 (fun _ => rfl) hpa' hsa').2 hi0)
      · ir_branch hbi
        · exact IRReaches.conseq (by
            dsimp only [SrcRest]; rw [hnil]
            refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
            sep_rw [hcv]; sep_cancel)
            ((hiv oc 1#64 0#64 _ _ hoc0 (fun _ => rfl) hpa' hsa').1 hi0)
        · exfalso; simp only [bne_eq_false_iff_eq] at hbi
          exact hi0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbi))
  -- B0: entry, branch on cipherKey.length == 0
  ir_blk bug20MkClone_ir_0
  by_cases hc0 : mk.cipherKey.length = 0
  · ir_branch hbc
    swap; · exfalso; simp [hc0] at hbc
    · ir_blk bug20MkClone_ir_9
      have hnil : mk.cipherKey = [] := List.eq_nil_of_length_eq_zero hc0
      have hcv := clonedVecParts_empty dstBlock
      have hpa' : physAvail = physAvail - vecU8Cost allocPhys mk.cipherKey := by
        unfold vecU8Cost; simp only [hc0, ↓reduceIte]; omega
      have hsa' : slotsAvail = slotsAvail - vecU8Cost allocSlots mk.cipherKey := by
        unfold vecU8Cost; simp only [hc0, ↓reduceIte]; omega
      by_cases hm0 : mk.macKey.length = 0
      · ir_branch hbm
        · exfalso; simp [hm0] at hbm
        · exact IRReaches.conseq (by
            dsimp only [SrcRest]; rw [hnil]
            refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
            sep_rw [hcv]; sep_cancel)
            ((hmac 1#64 _ _ _ (fun _ => rfl) hpa' hsa').2 hm0)
      · ir_branch hbm
        · exact IRReaches.conseq (by
            dsimp only [SrcRest]; rw [hnil]
            refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
            sep_rw [hcv]; sep_cancel)
            ((hmac 1#64 0#64 _ _ (fun _ => rfl) hpa' hsa').1 hm0)
        · exfalso; simp only [bne_eq_false_iff_eq] at hbm
          exact hm0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbm))
  · ir_branch hbc
    · exfalso; exact hc0 ((ofNat64_eq_zero_iff (by omega)).mp hbc)
    · have hcCapNe0 : cCap ≠ 0 := by omega
      have hpCost : allocPhys mk.cipherKey.length ≤ physAvail := by
        unfold mkCost vecU8Cost at hphys; simp only [hc0, ↓reduceIte] at hphys
        omega
      have hsCost : allocSlots mk.cipherKey.length ≤ slotsAvail := by
        unfold mkCost vecU8Cost at hslots; simp only [hc0, ↓reduceIte] at hslots
        omega
      ir_blk bug20MkClone_ir_1
      ir_call rustNoAllocShimSpec
      ir_steps
      ir_call (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ allocPhys allocSlots
        physAvail slotsAvail allocStackNeed) with oc
      swap
      · exact ⟨by rw [ofNat64_toNat (by omega)]; omega,
          by rw [ofNat64_toNat (by omega)]; omega,
          by decide,
          by rw [ofNat64_toNat (by omega), show (BitVec.zeroExtend 64 1#32).toNat = 1 from rfl]; omega,
          by rw [ofNat64_toNat (by omega)]; exact hpCost,
          by rw [ofNat64_toNat (by omega)]; exact hsCost⟩
      ir_pure_left ⟨hocNe, _, _, hocBd⟩
      rw [ofNat64_toNat (by omega)] at hocBd
      ir_steps
      ir_branch hocNull
      · exfalso; exact hocNe (by simpa using hocNull)
      · ir_blk bug20MkClone_ir_2
        simp only [hcCapNe0, ↓reduceIte]
        ir_call (memcpyUninitSpec dq mk.cipherKey) with _mcc
        swap
        · exact ⟨by rw [ofNat64_toNat (by omega)],
            by rw [ofNat64_toNat (by omega)]; exact hocBd,
            by rw [ofNat64_toNat (by omega)]; omega⟩
        ir_pure_left _
        rw [ofNat64_toNat (by omega)]
        ir_steps
        have hcv := clonedVecParts_nonempty (block := dstBlock) (outBuf := oc)
          (bs := mk.cipherKey) hc0 hcLen63 hocNe hocBd
        have hpa' : physAvail - allocPhys mk.cipherKey.length =
            physAvail - vecU8Cost allocPhys mk.cipherKey := by
          unfold vecU8Cost; simp only [hc0, ↓reduceIte]
        have hsa' : slotsAvail - allocSlots mk.cipherKey.length =
            slotsAvail - vecU8Cost allocSlots mk.cipherKey := by
          unfold vecU8Cost; simp only [hc0, ↓reduceIte]
        by_cases hm0 : mk.macKey.length = 0
        · ir_branch hbm
          · exact IRReaches.conseq (by
              dsimp only [SrcRest]; simp only [hcCapNe0, ↓reduceIte]
              sep_rw [hcv]; sep_cancel)
              ((hmac oc _ _ _ (fun h => absurd h hc0) hpa' hsa').2 hm0)
          · exfalso; simp [hm0] at hbm
        · ir_branch hbm
          · exfalso; exact hm0 ((ofNat64_eq_zero_iff (by omega)).mp hbm)
          · exact IRReaches.conseq (by
              dsimp only [SrcRest]; simp only [hcCapNe0, ↓reduceIte]
              sep_rw [hcv]; sep_cancel)
              ((hmac oc 0#64 _ _ (fun h => absurd h hc0) hpa' hsa').1 hm0)


theorem bug20_mk_clone_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (mk : ProtoMessageKeyData)
    (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded bug20MkCloneAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug20MkCloneAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hmemcpy : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec dq bs)) :
    AbiCallOk onExit (pl.atomAddr bug20MkCloneAtom.id) ctx
      (bug20MkCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq mk physAvail
        slotsAvail m.mallocStackNeed) :=
  bug20_mk_clone_unified_ok m.Heap m.Block srcBlock m.mallocStackNeed
    mallocPhysCost mallocSlotsCost sretPtr srcPtr dq mk physAvail slotsAvail
    hcode hnoVen halloc hshim hmemcpy

/-! ## 3. Proof of `bug20_chain_clone_ok` (`Bug20ChainCloneDecomp`) -/

private theorem reloc_protoMessageKey (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (mk : ProtoMessageKeyData) :
    RelocAt (fun p => ProtoMessageKeyOwn block p dq mk) dq 104 := by
  have h0 := reloc_vecU8 block dq mk.cipherKey
  have h1 := reloc_vecU8 block dq mk.macKey
  have h2 := reloc_vecU8 block dq mk.iv
  have h3 := reloc_vecU8 block dq mk.seed
  have hidx : RelocAt (fun p => ptsToU32 p dq mk.index) dq 4 := by
    simpa [ptsToU32] using reloc_ptsTo dq (leBytes32 mk.index)
  have hbody : ∀ pad : List (BitVec 8), pad.length = 4 →
      RelocAt (fun p =>
        RustVecU8Own block p dq mk.cipherKey ∗
        RustVecU8Own block (p + 24#64) dq mk.macKey ∗
        RustVecU8Own block (p + 48#64) dq mk.iv ∗
        RustVecU8Own block (p + 72#64) dq mk.seed ∗
        ptsToU32 (p + 96#64) dq mk.index ∗
        ptsTo (p + 100#64) dq pad) dq 104 := by
    intro pad hpad
    have h4 : RelocAt (fun p => ptsTo p dq pad) dq 4 := by
      simpa [hpad] using reloc_ptsTo dq pad
    have h96 := reloc_pair hidx h4
    have h72 := reloc_pair h3 h96
    have h48 := reloc_pair h2 h72
    have h24 := reloc_pair h1 h48
    have h0' := reloc_pair h0 h24
    refine reloc_congr (fun p => ?_) h0'
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  unfold ProtoMessageKeyOwn
  refine reloc_exists fun pad => ?_
  intro src dst hdst; dsimp only
  refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
  have h104 := hbody pad hpad src dst hdst; dsimp only at h104
  refine Entails.trans h104 (AtomSep.sepExists_mono fun raw =>
    AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepImp_intro ?_)))
  rw [pure_eq_emp ⟨hdst, hpad⟩, AtomSep.emp_sepConj]
  exact AtomSep.sepImp_mp _ _

private theorem b20_mkSliceCost_std_phys :
    ∀ mks, mkSliceCost mallocPhysCost mks = mkSliceClonePhysCost mks
  | [] => rfl
  | _ :: mks => congrArg (_ + ·) (b20_mkSliceCost_std_phys mks)

private theorem b20_mkSliceCost_std_slots :
    ∀ mks, mkSliceCost mallocSlotsCost mks = mkSliceCloneSlotsCost mks
  | [] => rfl
  | _ :: mks => congrArg (_ + ·) (b20_mkSliceCost_std_slots mks)

private theorem b20_chainCost_std_phys (ch : ProtoChainData) :
    chainCost mallocPhysCost mallocPhysCost ch = protoChainClonePhysCost ch := by
  dsimp only [chainCost, protoChainClonePhysCost, vecMkCost,
    vecMkClonePhysCost, optCkCost, optChainKeyClonePhysCost]
  cases ch.chainKey <;>
    simp [vecU8Cost, vecU8ClonePhysCost, b20_mkSliceCost_std_phys]

private theorem b20_chainCost_std_slots (ch : ProtoChainData) :
    chainCost mallocSlotsCost mallocSlotsCost ch =
      protoChainCloneSlotsCost ch := by
  dsimp only [chainCost, protoChainCloneSlotsCost, vecMkCost,
    vecMkCloneSlotsCost, optCkCost, optChainKeyCloneSlotsCost]
  cases ch.chainKey <;>
    simp [vecU8Cost, vecU8CloneSlotsCost, b20_mkSliceCost_std_slots]

private theorem split_104_6Q_1X (p : BitVec 64) (bs : List (BitVec 8))
    (h104 : bs.length = 104) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE bs 16) ∗
        ptsToU128 (p + 32#64) .full (word128OfBytesLE bs 32) ∗
        ptsToU128 (p + 48#64) .full (word128OfBytesLE bs 48) ∗
        ptsToU128 (p + 64#64) .full (word128OfBytesLE bs 64) ∗
        ptsToU128 (p + 80#64) .full (word128OfBytesLE bs 80) ∗
        ptsToU64 (p + 96#64) .full (word64OfBytesLE bs 96)) := by
  have htake : ∀ (k : Nat), k + 16 ≤ 104 →
      leBytes128 (word128OfBytesLE bs k) = (bs.drop k).take 16 :=
    fun k hk => AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)
  have hq : leBytes64 (word64OfBytesLE bs 96) = bs.drop 96 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.take_of_length_le (by simp [h104])]
  unfold ptsToU128 ptsToU64
  rw [htake 0 (by decide), htake 16 (by decide), htake 32 (by decide),
    htake 48 (by decide), htake 64 (by decide), htake 80 (by decide), hq]
  have hjoin : ∀ (k : Nat) (a b : List (BitVec 8)),
      a.length = 16 → k + 16 + b.length ≤ 104 →
      (ptsTo (p + BitVec.ofNat 64 k) .full a ∗
        ptsTo (p + BitVec.ofNat 64 (k + 16)) .full b) =
      ptsTo (p + BitVec.ofNat 64 k) .full (a ++ b) := by
    intro k a b ha hle
    rw [show p + BitVec.ofNat 64 (k + 16) =
      (p + BitVec.ofNat 64 k) + BitVec.ofNat 64 a.length by rw [ha]; bv_omega,
      ← ptsTo_append (by omega)]
  have h1 : (bs.drop 80).take 16 ++ bs.drop 96 = bs.drop 80 := by
    rw [show bs.drop 96 = (bs.drop 80).drop 16 by simp [List.drop_drop],
      List.take_append_drop]
  have h2 : (bs.drop 64).take 16 ++ bs.drop 80 = bs.drop 64 := by
    rw [show bs.drop 80 = (bs.drop 64).drop 16 by simp [List.drop_drop],
      List.take_append_drop]
  have h3 : (bs.drop 48).take 16 ++ bs.drop 64 = bs.drop 48 := by
    rw [show bs.drop 64 = (bs.drop 48).drop 16 by simp [List.drop_drop],
      List.take_append_drop]
  have h4 : (bs.drop 32).take 16 ++ bs.drop 48 = bs.drop 32 := by
    rw [show bs.drop 48 = (bs.drop 32).drop 16 by simp [List.drop_drop],
      List.take_append_drop]
  have h5 : (bs.drop 16).take 16 ++ bs.drop 32 = bs.drop 16 := by
    rw [show bs.drop 32 = (bs.drop 16).drop 16 by simp [List.drop_drop],
      List.take_append_drop]
  have h6 : (bs.drop 0).take 16 ++ bs.drop 16 = bs := by
    simp [List.take_append_drop]
  rw [hjoin 80 _ _ (by simp [h104]) (by simp [h104]), h1,
    hjoin 64 _ _ (by simp [h104]) (by simp [h104]), h2,
    hjoin 48 _ _ (by simp [h104]) (by simp [h104]), h3,
    hjoin 32 _ _ (by simp [h104]) (by simp [h104]), h4,
    hjoin 16 _ _ (by simp [h104]) (by simp [h104]), h5]
  rw [show p + 16#64 = p + BitVec.ofNat 64 ((bs.drop 0).take 16).length by
      simp [h104],
    ← ptsTo_append (by simp [h104]), h6]

private theorem b20_irFnOkAllocaBounds_abi2_1 {fn : VDec.IR.IRFn}
    {callees : CalleeEnv} {s : AbiSpec}
    (h : ∀ ab a0 a1,
      VDec.IR.AllocaBaseBoundsOk fn.allocas ab →
      IRReaches fn callees ab
        (fun rv => VDec.Lift.abiCallPost s [.i64 a0, .i64 a1] 1 rv ∗
          allocasUninit ab fn.allocas 0)
        fn.entry [.i64 a0, .i64 a1]
        (s.pre { x0 := a0, x1 := a1 } ∗ allocasUninit ab fn.allocas 0)
        (tailPost := match fn.allocas with
          | [] => fun rv => VDec.Lift.abiCallPost s [.i64 a0, .i64 a1] 1 rv ∗
              allocasUninit ab [] 0
          | _ => fun rv => VDec.Lift.abiCallPost s [.i64 a0, .i64 a1] 1 rv)) :
    IRFnOkAllocaBounds fn callees (abiCallSpec 2 1 s) := by
  intro ab args hab
  rcases hpack : VDec.Lift.packArgsAux {} 0 2 args with _ | rb0
  · change IRReaches _ _ _ _ _ _
      (Option.elim (VDec.Lift.packArgsAux {} 0 2 args) ⌜False⌝ _ ∗ _) _
    rw [hpack]; dsimp only [Option.elim]; ir_pure_left hF; exact hF.elim
  rcases args with _ | ⟨v0, r0⟩; · simp [VDec.Lift.packArgsAux] at hpack
  cases v0 <;> try simp [VDec.Lift.packArgsAux] at hpack
  rcases r0 with _ | ⟨v1, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
  cases v1 <;> try simp [VDec.Lift.packArgsAux] at hpack
  rcases r1 with _ | _ <;> try simp [VDec.Lift.packArgsAux] at hpack
  exact h ab _ _ hab

private def chainCloneCallees (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat) (outerPhys outerSlots innerPhys innerSlots : Nat → Nat)
    (dq : Dfrac) : CalleeEnv :=
  calleeEnvOfList pl bug20ChainCloneMachCFG.symSigs [
    fun s => ∃ pa sa,
      s = abiCallSpec 2 1
        (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ outerPhys outerSlots
          pa sa allocStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ bs, s = abiCallSpec 3 1 (memcpyUninitSpec dq bs),
    fun s => ∃ sretP srcP mk pa sa,
      s = abiCallSpec 2 1
        (bug20MkCloneCostSpec heap dstBlock srcBlock innerPhys innerSlots
          sretP srcP dq mk pa sa allocStackNeed)
  ]

private theorem chain_clone_callees_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat) (outerPhys outerSlots innerPhys innerSlots : Nat → Nat)
    (dq : Dfrac)
    (hnoVen : ∀ off, pl.veneerAt bug20ChainCloneAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ outerPhys outerSlots
        pa sa allocStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hmemcpy : ∀ bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec dq bs))
    (hmkClone : ∀ sretP srcP mk pa sa,
      AbiCallOk onExit (pl.atomAddr bug20MkCloneRefId) ctx
        (bug20MkCloneCostSpec heap dstBlock srcBlock innerPhys innerSlots
          sretP srcP dq mk pa sa allocStackNeed)) :
    VDec.Lift.CalleeAbiEnv onExit bug20ChainCloneAtom pl ctx
      (112 + allocStackNeed) bug20ChainCloneMachCFG.symSigs
      (chainCloneCallees pl heap dstBlock srcBlock allocStackNeed
        outerPhys outerSlots innerPhys innerSlots dq)
      bug20ChainCloneMachCFG.sretSyms := by
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨pa, sa, hs⟩ =>
        ⟨unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ outerPhys outerSlots
            pa sa allocStackNeed, hs,
          ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [unifiedRdlAllocSpec]; omega,
          halloc pa sa⟩
  | 1 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ hs => ⟨rustNoAllocShimSpec, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
        by dsimp [rustNoAllocShimSpec]; omega, hshim⟩
  | 2 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨bs, hs⟩ =>
        ⟨memcpyUninitSpec dq bs, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
          Nat.zero_le _, hmemcpy bs⟩
  | 3 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨sretP, srcP, mk, pa, sa, hs⟩ =>
        ⟨bug20MkCloneCostSpec heap dstBlock srcBlock innerPhys innerSlots
            sretP srcP dq mk pa sa allocStackNeed, hs,
          ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [bug20MkCloneCostSpec]; omega,
          hmkClone sretP srcP mk pa sa⟩

private theorem b20_forget_ab0_28 (p : BitVec 64) (w0 : BitVec 32)
    (w1 w2 w3 : BitVec 64) :
    (ptsToU32 p .full w0 ∗ ptsToU64 (p + 4#64) .full w1 ∗
      ptsToU64 (p + 12#64) .full w2 ∗ ptsToU64 (p + 20#64) .full w3) ⊢
    |==> ptsToUninit p 28 := by
  have h1 : ptsToU32 p .full w0 ⊢ |==> ptsToUninit p 4 := ptsTo_uninit_of_full _ _
  have h2 : ptsToU64 (p + 4#64) .full w1 ⊢ |==> ptsToUninit (p + 4#64) 8 :=
    ptsTo_uninit_of_full _ _
  have h3 : ptsToU64 (p + 12#64) .full w2 ⊢ |==> ptsToUninit (p + 12#64) 8 :=
    ptsTo_uninit_of_full _ _
  have h4 : ptsToU64 (p + 20#64) .full w3 ⊢ |==> ptsToUninit (p + 20#64) 8 :=
    ptsTo_uninit_of_full _ _
  have h12 : (ptsToU32 p .full w0 ∗ ptsToU64 (p + 4#64) .full w1) ⊢
      |==> ptsToUninit p 12 := by
    refine Entails.trans (AtomSep.sepConj_mono h1 h2) ?_
    refine Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_)
    rw [← ptsToUninit_add (by decide)]; exact Entails.rfl
  have h34 : (ptsToU64 (p + 12#64) .full w2 ∗ ptsToU64 (p + 20#64) .full w3) ⊢
      |==> ptsToUninit (p + 12#64) 16 := by
    refine Entails.trans (AtomSep.sepConj_mono h3 h4) ?_
    refine Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_)
    rw [show p + 20#64 = (p + 12#64) + 8#64 by bv_omega,
      ← ptsToUninit_add (by decide)]
    exact Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ (_ ∗ _))
    (Entails.trans (AtomSep.sepConj_mono h12 h34) ?_)
  refine Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_)
  rw [← ptsToUninit_add (by decide)]; exact Entails.rfl

set_option maxHeartbeats 2400000 in
theorem bug20_chain_clone_unified_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat) (outerPhys outerSlots innerPhys innerSlots : Nat → Nat)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded bug20ChainCloneAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug20ChainCloneAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ outerPhys outerSlots
        pa sa allocStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hmemcpy : ∀ bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec dq bs))
    (hmkClone : ∀ sretP srcP mk pa sa,
      AbiCallOk onExit (pl.atomAddr bug20MkCloneRefId) ctx
        (bug20MkCloneCostSpec heap dstBlock srcBlock innerPhys innerSlots
          sretP srcP dq mk pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bug20ChainCloneAtom.id) ctx
      (protoChainCloneCostSpec heap dstBlock srcBlock
        (chainCost outerPhys innerPhys) (chainCost outerSlots innerSlots)
        sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed 352) := by
  have honly : OnlyArgsRets 2 1
      (protoChainCloneCostSpec heap dstBlock srcBlock
        (chainCost outerPhys innerPhys) (chainCost outerSlots innerSlots)
        sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed 352) :=
    ⟨fun _ => rfl, fun _ _ => rfl⟩
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds
    bug20ChainCloneAtom bug20ChainCloneMachCFG bug20ChainCloneHints
    bug20ChainCloneIR
    (chainCloneCallees pl heap dstBlock srcBlock allocStackNeed
      outerPhys outerSlots innerPhys innerSlots dq)
    (protoChainCloneCostSpec heap dstBlock srcBlock
      (chainCost outerPhys innerPhys) (chainCost outerSlots innerSlots)
      sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed 352)
    2 1 (112 + allocStackNeed) hcode bug20ChainClone_decompiled
    bug20ChainClone_all64 rfl rfl rfl
    (hstack := by dsimp [protoChainCloneCostSpec, bug20ChainCloneHints]; omega)
    honly
    (chain_clone_callees_ok heap dstBlock srcBlock allocStackNeed
      outerPhys outerSlots innerPhys innerSlots dq
      hnoVen halloc hshim hmemcpy hmkClone)
    ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero
      _ _ (by decide))
  refine b20_irFnOkAllocaBounds_abi2_1 ?_
  intro ab a0 a1 hab
  have hab0_bd : (ab 0).toNat + 140 ≤ 2 ^ 64 :=
    Nat.le_trans (hab 0 140 (by simp [bug20ChainCloneIR])).2 (by decide)
  rw [show allocasUninit ab bug20ChainCloneIR.allocas 0 =
    ptsToUninit (ab 0) 140 ∗ emp from rfl]
  dsimp only [protoChainCloneCostSpec]
  ir_pure_left ⟨ha0, ha1, hsret104, hbdd, hphys, hslots⟩
  subst a0 a1
  obtain ⟨hsrkMax, hprivMax, hckMax, hmksMax, hmkEachMax⟩ := hbdd
  have hmax63 := max_malloc_req_lt_pow63
  -- Unpack ProtoChainOwn
  ir_sep_rw [show ProtoChainOwn srcBlock srcPtr dq ch =
    (⌜srcPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
      RustVecU8Own srcBlock srcPtr dq ch.senderRatchetKey ∗
      RustVecU8Own srcBlock (srcPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
      VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq ch.messageKeys ∗
      OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey) from rfl]
  ir_pure_left hsrc104
  ir_sep_rw [show RustVecU8Own srcBlock srcPtr dq ch.senderRatchetKey =
    (∃ₛ srkCap srkBuf, ⌜srcPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ch.senderRatchetKey.length ≤ srkCap ∧ srkCap < 2 ^ 63 ∧
      srkBuf ≠ 0#64 ∧ srkBuf.toNat + srkCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 srcPtr dq (BitVec.ofNat 64 srkCap) ∗
      ptsToU64 (srcPtr + 8#64) dq srkBuf ∗
      ptsToU64 (srcPtr + 16#64) dq (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
      (if srkCap = 0 then emp else ptsTo srkBuf dq ch.senderRatchetKey ∗
        (if dq = .full then
          ptsToUninit (srkBuf + BitVec.ofNat 64 ch.senderRatchetKey.length)
            (srkCap - ch.senderRatchetKey.length) ∗ srcBlock srkBuf srkCap
         else emp))) from rfl]
  ir_exists srkCap; ir_exists srkBuf
  ir_pure_left ⟨hsrkV, hsrkLe, hsrkC63, hsrkNe, hsrkBufBd⟩
  have hsrkL63 : ch.senderRatchetKey.length < 2 ^ 63 := by omega
  ir_sep_rw [show RustVecU8Own srcBlock (srcPtr + 24#64) dq
      ch.senderRatchetKeyPrivate =
    (∃ₛ prvCap prvBuf, ⌜(srcPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧
      ch.senderRatchetKeyPrivate.length ≤ prvCap ∧ prvCap < 2 ^ 63 ∧
      prvBuf ≠ 0#64 ∧ prvBuf.toNat + prvCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 (srcPtr + 24#64) dq (BitVec.ofNat 64 prvCap) ∗
      ptsToU64 (srcPtr + 24#64 + 8#64) dq prvBuf ∗
      ptsToU64 (srcPtr + 24#64 + 16#64) dq
        (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
      (if prvCap = 0 then emp else ptsTo prvBuf dq ch.senderRatchetKeyPrivate ∗
        (if dq = .full then
          ptsToUninit
            (prvBuf + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)
            (prvCap - ch.senderRatchetKeyPrivate.length) ∗
          srcBlock prvBuf prvCap
         else emp))) from rfl]
  ir_exists prvCap; ir_exists prvBuf
  ir_pure_left ⟨hprvV, hprvLe, hprvC63, hprvNe, hprvBufBd⟩
  have hprvL63 : ch.senderRatchetKeyPrivate.length < 2 ^ 63 := by omega
  ir_sep_rw [show VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq
      ch.messageKeys =
    (∃ₛ mkCap mkBuf, ⌜(srcPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧
      ch.messageKeys.length ≤ mkCap ∧ mkCap < 2 ^ 63 ∧
      104 * mkCap < 2 ^ 63 ∧ mkBuf ≠ 0#64 ∧ mkBuf.toNat % 8 = 0 ∧
      mkBuf.toNat + 104 * mkCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 mkCap) ∗
      ptsToU64 (srcPtr + 48#64 + 8#64) dq mkBuf ∗
      ptsToU64 (srcPtr + 48#64 + 16#64) dq
        (BitVec.ofNat 64 ch.messageKeys.length) ∗
      (if mkCap = 0 then emp else
        ProtoMessageKeySliceOwn srcBlock mkBuf dq ch.messageKeys ∗
        (if dq = .full then
          ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length))
            (104 * (mkCap - ch.messageKeys.length)) ∗
          srcBlock mkBuf (104 * mkCap)
         else emp))) from rfl]
  ir_exists mkCap; ir_exists mkBuf
  ir_pure_left ⟨hmkV, hmkLe, hmkC63, hmk104_63, hmkBufNe, hmkBufAl, hmkBufBd⟩
  simp only [BitVec.add_assoc]
  -- Shared post/tail goals
  let postGoal : List Val → SepProp := fun rv =>
    VDec.Lift.abiCallPost
      (protoChainCloneCostSpec heap dstBlock srcBlock
        (chainCost outerPhys innerPhys) (chainCost outerSlots innerSlots)
        sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed 352)
      [.i64 sretPtr, .i64 srcPtr] 1 rv ∗
    allocasUninit ab bug20ChainCloneIR.allocas 0
  let tailGoal : List Val → SepProp :=
    VDec.Lift.abiCallPost
      (protoChainCloneCostSpec heap dstBlock srcBlock
        (chainCost outerPhys innerPhys) (chainCost outerSlots innerSlots)
        sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed 352)
      [.i64 sretPtr, .i64 srcPtr] 1
  -- Repack helper for source ProtoChainOwn
  let SrcRest : SepProp :=
    ptsToU64 srcPtr dq (BitVec.ofNat 64 srkCap) ∗
    ptsToU64 (srcPtr + 8#64) dq srkBuf ∗
    ptsToU64 (srcPtr + 16#64) dq (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
    (if srkCap = 0 then emp else ptsTo srkBuf dq ch.senderRatchetKey ∗
      (if dq = .full then
        ptsToUninit (srkBuf + BitVec.ofNat 64 ch.senderRatchetKey.length)
          (srkCap - ch.senderRatchetKey.length) ∗ srcBlock srkBuf srkCap
       else emp)) ∗
    ptsToU64 (srcPtr + 24#64) dq (BitVec.ofNat 64 prvCap) ∗
    ptsToU64 (srcPtr + 32#64) dq prvBuf ∗
    ptsToU64 (srcPtr + 40#64) dq
      (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
    (if prvCap = 0 then emp else ptsTo prvBuf dq ch.senderRatchetKeyPrivate ∗
      (if dq = .full then
        ptsToUninit
          (prvBuf + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)
          (prvCap - ch.senderRatchetKeyPrivate.length) ∗ srcBlock prvBuf prvCap
       else emp)) ∗
    ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 mkCap) ∗
    ptsToU64 (srcPtr + 56#64) dq mkBuf ∗
    ptsToU64 (srcPtr + 64#64) dq
      (BitVec.ofNat 64 ch.messageKeys.length) ∗
    (if mkCap = 0 then emp else
      ProtoMessageKeySliceOwn srcBlock mkBuf dq ch.messageKeys ∗
      (if dq = .full then
        ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length))
          (104 * (mkCap - ch.messageKeys.length)) ∗ srcBlock mkBuf (104 * mkCap)
       else emp)) ∗
    OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey
  have hpackSrc : SrcRest ⊢ ProtoChainOwn srcBlock srcPtr dq ch := by
    dsimp only [SrcRest]; unfold ProtoChainOwn
    refine pure_sepConj_intro_left hsrc104 ?_
    have hv1 := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr)
      (bufPtr := srkBuf) (dq := dq) (cap := srkCap) (bs := ch.senderRatchetKey)
      ⟨hsrkV, hsrkLe, hsrkC63, hsrkNe, hsrkBufBd⟩
    have hv2 := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 24#64)
      (bufPtr := prvBuf) (dq := dq) (cap := prvCap)
      (bs := ch.senderRatchetKeyPrivate)
      ⟨hprvV, hprvLe, hprvC63, hprvNe, hprvBufBd⟩
    have hv3 :
        (ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 mkCap) ∗
          ptsToU64 (srcPtr + 56#64) dq mkBuf ∗
          ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
          (if mkCap = 0 then emp else
            ProtoMessageKeySliceOwn srcBlock mkBuf dq ch.messageKeys ∗
            (if dq = .full then
              ptsToUninit (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length))
                (104 * (mkCap - ch.messageKeys.length)) ∗
              srcBlock mkBuf (104 * mkCap)
             else emp))) ⊢
        VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq ch.messageKeys := by
      unfold VecProtoMessageKeyOwn
      refine Entails.trans ?_ (sepExists_intro _ mkCap)
      refine Entails.trans ?_ (sepExists_intro _ mkBuf)
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left
        ⟨hmkV, hmkLe, hmkC63, hmk104_63, hmkBufNe, hmkBufAl, hmkBufBd⟩
        Entails.rfl
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv2
    sep_rw [hv1, hv2, hv3]; sep_perm
  -- B19 continuation: write all 104 bytes to sretPtr and return
  have hb19 : ∀ (osrk oprv omkBuf ockBuf ockCapWord ockIdxWord dummy0 : BitVec 64),
      (ch.chainKey = none → ockCapWord = vecNoneNicheWord) →
      (∀ ck, ch.chainKey = some ck →
        ockCapWord = BitVec.ofNat 64 ck.key.length ∧
        ockIdxWord.truncate 32 = ck.index) →
      (ch.messageKeys.length = 0 → omkBuf = 8#64) →
      (ch.messageKeys.length ≠ 0 → omkBuf ≠ 0#64 ∧ omkBuf.toNat % 8 = 0 ∧
        omkBuf.toNat + 104 * ch.messageKeys.length ≤ 2 ^ 64) →
      IRReaches bug20ChainCloneIR (chainCloneCallees pl heap dstBlock srcBlock allocStackNeed outerPhys outerSlots innerPhys innerSlots dq) ab postGoal
        19
        [.i64 sretPtr, .i64 (BitVec.ofNat 64 ch.senderRatchetKey.length),
         .i64 osrk, .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length),
         .i64 oprv, .i64 ockCapWord, .i64 ockIdxWord,
         .i64 (BitVec.ofNat 64 ch.messageKeys.length), .i64 omkBuf,
         .i64 dummy0]
        (ptsToUninit (ab 0) 28 ∗ ptsToU64 (ab 0 + 28#64) .full ockBuf ∗
          ptsToUninit (ab 0 + 36#64) 104 ∗
          ptsToUninit sretPtr 104 ∗
          ClonedVecParts dstBlock osrk ch.senderRatchetKey ∗
          ClonedVecParts dstBlock oprv ch.senderRatchetKeyPrivate ∗
          (match ch.chainKey with
           | none => emp
           | some ck => ClonedVecParts dstBlock ockBuf ck.key) ∗
          (if ch.messageKeys.length = 0 then emp else
            ProtoMessageKeySliceOwn dstBlock omkBuf .full ch.messageKeys ∗
            dstBlock omkBuf (104 * ch.messageKeys.length)) ∗
          SrcRest ∗
          heap (physAvail - chainCost outerPhys innerPhys ch)
            (slotsAvail - chainCost outerSlots innerSlots ch))
        (tailPost := tailGoal) := by
    intro osrk oprv omkBuf ockBuf ockCapWord ockIdxWord dummy0 hckNone hckSome
      hmk0 hmkNz
    refine IRReaches.bupd_post ?_
    ir_alloca_split sretPtr, [16, 16, 16, 16, 16, 16, 4, 4]
    ir_materialize_uninit (sretPtr + 100#64), outPad, houtPad
    ir_blk bug20ChainClone_ir_19
    have hdem28 :
        (ptsToUninit (ab 0) 28 ∗ ptsToU64 (ab 0 + 28#64) .full ockBuf ∗
          ptsToUninit (ab 0 + 36#64) 104) ⊢ |==> ptsToUninit (ab 0) 140 := by
      have h1 : ptsToU64 (ab 0 + 28#64) .full ockBuf ⊢
          |==> ptsToUninit (ab 0 + 28#64) 8 :=
        AtomSep.ptsTo_uninit_of_full (ab 0 + 28#64) (leBytes64 ockBuf)
      refine Entails.trans
        (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ h1)) ?_
      refine Entails.trans
        (AtomSep.sepConj_mono_right _ (AtomSep.bupd_frame_r _ _)) ?_
      refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
      rw [show ab 0 + 36#64 = (ab 0 + 28#64) + 8#64 by bv_omega,
          ← ptsToUninit_add (addr := ab 0 + 28#64) (m := 8) (n := 104)
            (by decide),
          ← ptsToUninit_add (addr := ab 0) (m := 28) (n := 112) (by decide)]
      exact Entails.rfl
    have hchOut :
        (ptsToU64 sretPtr .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
          ptsToU64 (sretPtr + 8#64) .full osrk ∗
          ptsToU64 (sretPtr + 16#64) .full
            (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
          ClonedVecParts dstBlock osrk ch.senderRatchetKey ∗
          ptsToU64 (sretPtr + 24#64) .full
            (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
          ptsToU64 (sretPtr + 32#64) .full oprv ∗
          ptsToU64 (sretPtr + 40#64) .full
            (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
          ClonedVecParts dstBlock oprv ch.senderRatchetKeyPrivate ∗
          ptsToU64 (sretPtr + 48#64) .full
            (BitVec.ofNat 64 ch.messageKeys.length) ∗
          ptsToU64 (sretPtr + 56#64) .full omkBuf ∗
          ptsToU64 (sretPtr + 64#64) .full
            (BitVec.ofNat 64 ch.messageKeys.length) ∗
          (if ch.messageKeys.length = 0 then emp else
            ProtoMessageKeySliceOwn dstBlock omkBuf .full ch.messageKeys ∗
            dstBlock omkBuf (104 * ch.messageKeys.length)) ∗
          ptsToU64 (sretPtr + 72#64) .full ockCapWord ∗
          ptsToU64 (sretPtr + 80#64) .full ockBuf ∗
          ptsToU64 (sretPtr + 88#64) .full ockCapWord ∗
          ptsToU32 (sretPtr + 96#64) .full (ockIdxWord.truncate 32) ∗
          ptsTo (sretPtr + 100#64) .full outPad ∗
          (match ch.chainKey with
           | none => emp
           | some ck => ClonedVecParts dstBlock ockBuf ck.key)) ⊢
        ProtoChainOwn dstBlock sretPtr .full ch := by
      unfold ProtoChainOwn
      refine pure_sepConj_intro_left hsret104 ?_
      have hv1 := pack_clonedVecParts (block := dstBlock) (hdrPtr := sretPtr)
        (outBuf := osrk) (bs := ch.senderRatchetKey) (by bv_omega)
      have hv2 := pack_clonedVecParts (block := dstBlock)
        (hdrPtr := sretPtr + 24#64) (outBuf := oprv)
        (bs := ch.senderRatchetKeyPrivate) (by bv_omega)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv2
      have hv3 :
          (ptsToU64 (sretPtr + 48#64) .full
              (BitVec.ofNat 64 ch.messageKeys.length) ∗
            ptsToU64 (sretPtr + 56#64) .full omkBuf ∗
            ptsToU64 (sretPtr + 64#64) .full
              (BitVec.ofNat 64 ch.messageKeys.length) ∗
            (if ch.messageKeys.length = 0 then emp else
              ProtoMessageKeySliceOwn dstBlock omkBuf .full ch.messageKeys ∗
              dstBlock omkBuf (104 * ch.messageKeys.length))) ⊢
          VecProtoMessageKeyOwn dstBlock (sretPtr + 48#64) .full
            ch.messageKeys := by
        unfold VecProtoMessageKeyOwn
        refine Entails.trans ?_ (sepExists_intro _ ch.messageKeys.length)
        refine Entails.trans ?_ (sepExists_intro _ omkBuf)
        refine pure_sepConj_intro_left
          ⟨by bv_omega, Nat.le_refl _, by omega, by omega,
            by by_cases hz : ch.messageKeys.length = 0
               · rw [hmk0 hz]; decide
               · exact (hmkNz hz).1,
            by by_cases hz : ch.messageKeys.length = 0
               · rw [hmk0 hz]; decide
               · exact (hmkNz hz).2.1,
            by by_cases hz : ch.messageKeys.length = 0
               · rw [hmk0 hz, hz]; decide
               · exact (hmkNz hz).2.2⟩ ?_
        simp only [Nat.sub_self, Nat.mul_zero, AtomSep.ptsToUninit_zero,
          BitVec.add_assoc, BitVec.reduceAdd]
        by_cases hz : ch.messageKeys.length = 0
        · simp only [hz, ↓reduceIte]; sep_perm
        · simp only [hz, ↓reduceIte]; sep_perm
      have hv4 :
          (ptsToU64 (sretPtr + 72#64) .full ockCapWord ∗
            ptsToU64 (sretPtr + 80#64) .full ockBuf ∗
            ptsToU64 (sretPtr + 88#64) .full ockCapWord ∗
            ptsToU32 (sretPtr + 96#64) .full (ockIdxWord.truncate 32) ∗
            ptsTo (sretPtr + 100#64) .full outPad ∗
            (match ch.chainKey with
             | none => emp
             | some ck => ClonedVecParts dstBlock ockBuf ck.key)) ⊢
          OptProtoChainKeyOwn dstBlock (sretPtr + 72#64) .full
            ch.chainKey := by
        cases hck : ch.chainKey with
        | none =>
          dsimp only [OptProtoChainKeyOwn]
          rw [hckNone hck]
          refine Entails.trans ?_ (sepExists_intro _
            (leBytes64 ockBuf ++ leBytes64 vecNoneNicheWord ++
              leBytes32 (ockIdxWord.truncate 32) ++ outPad))
          refine pure_sepConj_intro_left
            ⟨by bv_omega, by simp [houtPad]⟩ ?_
          unfold ptsToU64 ptsToU32
          repeat rw [ptsTo_append (by simp [houtPad])]
          simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length,
            List.length_append, BitVec.add_assoc, BitVec.reduceAdd]
          sep_perm
        | some ck =>
          dsimp only [OptProtoChainKeyOwn]
          obtain ⟨hcapEq, hidxEq⟩ := hckSome ck hck
          rw [hcapEq, hidxEq]
          refine Entails.trans ?_ (sepExists_intro _ outPad)
          refine pure_sepConj_intro_left ⟨by bv_omega, houtPad⟩ ?_
          have hvc := pack_clonedVecParts (block := dstBlock)
            (hdrPtr := sretPtr + 72#64) (outBuf := ockBuf) (bs := ck.key)
            (by bv_omega)
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvc ⊢
          sep_rw [hvc]; sep_perm
      sep_rw [hv1, hv2, hv3, hv4]; sep_perm
    have hgoal :
        ((ptsToUninit (ab 0) 28 ∗ ptsToU64 (ab 0 + 28#64) .full ockBuf ∗
            ptsToUninit (ab 0 + 36#64) 104) ∗
          (ProtoChainOwn dstBlock sretPtr .full ch ∗
            ProtoChainOwn srcBlock srcPtr dq ch ∗
            heap (physAvail - chainCost outerPhys innerPhys ch)
              (slotsAvail - chainCost outerSlots innerSlots ch))) ⊢
        |==> postGoal [.i64 dummy0] := by
      refine Entails.trans (AtomSep.sepConj_mono_left _ hdem28) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      dsimp only [postGoal, VDec.Lift.abiCallPost, VDec.Lift.regsOfArgs,
        allocasUninit, bug20ChainCloneIR, protoChainCloneCostSpec]
      change _ ⊢ ((ProtoChainOwn dstBlock sretPtr .full ch ∗
        ProtoChainOwn srcBlock srcPtr dq ch ∗
        heap (physAvail - chainCost outerPhys innerPhys ch)
          (slotsAvail - chainCost outerSlots innerSlots ch)) ∗
        (ptsToUninit (ab 0) 140 ∗ emp))
      sep_perm
    refine Entails.trans ?_ hgoal
    sep_rw [hchOut, hpackSrc]; sep_perm
  -- Stage 4: messageKeys cloning (B12 loop if nonempty, B18 if empty)
  have hmks_stage : ∀ (osrk oprv ockBuf ockCapWord ockIdxWord dummy0 : BitVec 64)
      (pa sa : Nat),
      (ch.chainKey = none → ockCapWord = vecNoneNicheWord) →
      (∀ ck, ch.chainKey = some ck →
        ockCapWord = BitVec.ofNat 64 ck.key.length ∧
        ockIdxWord.truncate 32 = ck.index) →
      pa = physAvail - vecU8Cost outerPhys ch.senderRatchetKey -
        vecU8Cost outerPhys ch.senderRatchetKeyPrivate -
        optCkCost outerPhys ch.chainKey →
      sa = slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey -
        vecU8Cost outerSlots ch.senderRatchetKeyPrivate -
        optCkCost outerSlots ch.chainKey →
      (ch.messageKeys.length ≠ 0 →
        IRReaches bug20ChainCloneIR (chainCloneCallees pl heap dstBlock srcBlock allocStackNeed outerPhys outerSlots innerPhys innerSlots dq) ab
          postGoal 12
          [.i64 oprv, .i64 osrk, .i64 srcPtr, .i64 ockIdxWord,
           .i64 (BitVec.ofNat 64 ch.messageKeys.length),
           .i64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .i64 sretPtr,
           .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length),
           .i64 ockCapWord]
          (ptsToUninit (ab 0) 28 ∗ ptsToU64 (ab 0 + 28#64) .full ockBuf ∗
            ptsToUninit (ab 0 + 36#64) 104 ∗ ptsToUninit sretPtr 104 ∗
            ClonedVecParts dstBlock osrk ch.senderRatchetKey ∗
            ClonedVecParts dstBlock oprv ch.senderRatchetKeyPrivate ∗
            (match ch.chainKey with
             | none => emp | some ck => ClonedVecParts dstBlock ockBuf ck.key) ∗
            SrcRest ∗ heap pa sa) (tailPost := tailGoal)) ∧
      (ch.messageKeys.length = 0 →
        IRReaches bug20ChainCloneIR (chainCloneCallees pl heap dstBlock srcBlock allocStackNeed outerPhys outerSlots innerPhys innerSlots dq) ab
          postGoal 18
          [.i64 sretPtr, .i64 (BitVec.ofNat 64 ch.senderRatchetKey.length),
           .i64 osrk, .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length),
           .i64 oprv, .i64 ockCapWord, .i64 ockIdxWord,
           .i64 (BitVec.ofNat 64 ch.messageKeys.length), .i64 dummy0]
          (ptsToUninit (ab 0) 28 ∗ ptsToU64 (ab 0 + 28#64) .full ockBuf ∗
            ptsToUninit (ab 0 + 36#64) 104 ∗ ptsToUninit sretPtr 104 ∗
            ClonedVecParts dstBlock osrk ch.senderRatchetKey ∗
            ClonedVecParts dstBlock oprv ch.senderRatchetKeyPrivate ∗
            (match ch.chainKey with
             | none => emp | some ck => ClonedVecParts dstBlock ockBuf ck.key) ∗
            SrcRest ∗ heap pa sa) (tailPost := tailGoal)) := by
    intro osrk oprv ockBuf ockCapWord ockIdxWord dummy0 pa sa hckNone hckSome
      hpa hsa
    constructor
    · intro hmkNz
      have hmkCapNe0 : mkCap ≠ 0 := by omega
      have hpOut : outerPhys (104 * ch.messageKeys.length) +
          mkSliceCost innerPhys ch.messageKeys ≤ pa := by
        subst hpa
        unfold chainCost vecMkCost at hphys; simp only [hmkNz, ↓reduceIte] at hphys
        omega
      have hsOut : outerSlots (104 * ch.messageKeys.length) +
          mkSliceCost innerSlots ch.messageKeys ≤ sa := by
        subst hsa
        unfold chainCost vecMkCost at hslots; simp only [hmkNz, ↓reduceIte] at hslots
        omega
      ir_alloca_split (ab 0), [4, 8, 16]
      dsimp only [SrcRest]
      ir_blk bug20ChainClone_ir_12
      ir_call rustNoAllocShimSpec
      ir_steps
      have hmul104 : BitVec.ofNat 64 ch.messageKeys.length *
          BitVec.zeroExtend 64 0x68#32 =
          BitVec.ofNat 64 (104 * ch.messageKeys.length) := by
        rw [show (BitVec.zeroExtend 64 0x68#32 : BitVec 64) = 104#64 from rfl]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, ofNat64_toNat (by omega),
          ofNat64_toNat (by decide), ofNat64_toNat (by omega),
          Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
      rw [hmul104]
      ir_call (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ outerPhys outerSlots pa sa allocStackNeed) with omkBuf
      swap
      · exact ⟨by rw [ofNat64_toNat (by omega)]; omega,
          by rw [ofNat64_toNat (by omega)]; omega,
          by decide,
          by rw [ofNat64_toNat (by omega), show (BitVec.zeroExtend 64 0x8#32).toNat = 8 from rfl]; omega,
          by rw [ofNat64_toNat (by omega)]; omega,
          by rw [ofNat64_toNat (by omega)]; omega⟩
      ir_pure_left ⟨homkNe, homkAl16, _, homkBd⟩
      rw [ofNat64_toNat (by omega)] at homkBd ⊢
      have homkAl : omkBuf.toNat % 8 = 0 := by omega
      ir_steps
      ir_branch homkNull
      · exfalso; exact homkNe (by simpa using homkNull)
      · ir_blk bug20ChainClone_ir_13
        rw [hmul104]
        -- Induction over remaining messageKeys elements (B14 → B15 loop)
        have hloop : ∀ (rem : List ProtoMessageKeyData) (done : Nat)
            (paL saL : Nat) (dummy : BitVec 64),
            done + rem.length = ch.messageKeys.length →
            rem = ch.messageKeys.drop done →
            mkSliceCost innerPhys rem ≤ paL →
            mkSliceCost innerSlots rem ≤ saL →
            paL - mkSliceCost innerPhys rem =
              physAvail - chainCost outerPhys innerPhys ch →
            saL - mkSliceCost innerSlots rem =
              slotsAvail - chainCost outerSlots innerSlots ch →
            IRReaches bug20ChainCloneIR (chainCloneCallees pl heap dstBlock srcBlock allocStackNeed outerPhys outerSlots innerPhys innerSlots dq) ab
              postGoal 14
              [.i64 (BitVec.ofNat 64 (104 * ch.messageKeys.length)),
               .i64 (BitVec.ofNat 64 (104 * done)),
               .i64 (BitVec.ofNat 64 rem.length),
               .i64 (mkBuf + BitVec.ofNat 64 (104 * done)),
               .i64 omkBuf, .i64 sretPtr,
               .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length),
               .i64 ockCapWord, .i64 (BitVec.ofNat 64 ch.messageKeys.length),
               .i64 dummy]
              (ptsToU32 (ab 0) .full (ockIdxWord.truncate 32) ∗
                ptsToU64 (ab 0 + 4#64) .full oprv ∗
                ptsToU64 (ab 0 + 12#64) .full osrk ∗
                ptsToU64 (ab 0 + 20#64) .full
                  (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
                ptsToU64 (ab 0 + 28#64) .full ockBuf ∗
                ptsToUninit (ab 0 + 36#64) 104 ∗
                ptsToUninit sretPtr 104 ∗
                ClonedVecParts dstBlock osrk ch.senderRatchetKey ∗
                ClonedVecParts dstBlock oprv ch.senderRatchetKeyPrivate ∗
                (match ch.chainKey with
                 | none => emp
                 | some ck => ClonedVecParts dstBlock ockBuf ck.key) ∗
                ProtoMessageKeySliceOwn dstBlock omkBuf .full
                  (ch.messageKeys.take done) ∗
                ptsToUninit (omkBuf + BitVec.ofNat 64 (104 * done))
                  (104 * rem.length) ∗
                dstBlock omkBuf (104 * ch.messageKeys.length) ∗
                ProtoMessageKeySliceOwn srcBlock mkBuf dq
                  (ch.messageKeys.take done) ∗
                ProtoMessageKeySliceOwn srcBlock
                  (mkBuf + BitVec.ofNat 64 (104 * done)) dq rem ∗
                ptsToU64 srcPtr dq (BitVec.ofNat 64 srkCap) ∗
                ptsToU64 (srcPtr + 8#64) dq srkBuf ∗
                ptsToU64 (srcPtr + 16#64) dq
                  (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
                (if srkCap = 0 then emp else ptsTo srkBuf dq ch.senderRatchetKey
                  ∗ (if dq = .full then
                    ptsToUninit (srkBuf + BitVec.ofNat 64 ch.senderRatchetKey.length)
                      (srkCap - ch.senderRatchetKey.length) ∗ srcBlock srkBuf srkCap
                   else emp)) ∗
                ptsToU64 (srcPtr + 24#64) dq (BitVec.ofNat 64 prvCap) ∗
                ptsToU64 (srcPtr + 32#64) dq prvBuf ∗
                ptsToU64 (srcPtr + 40#64) dq
                  (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
                (if prvCap = 0 then emp else
                  ptsTo prvBuf dq ch.senderRatchetKeyPrivate ∗
                  (if dq = .full then
                    ptsToUninit
                      (prvBuf + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length)
                      (prvCap - ch.senderRatchetKeyPrivate.length) ∗
                    srcBlock prvBuf prvCap
                   else emp)) ∗
                ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 mkCap) ∗
                ptsToU64 (srcPtr + 56#64) dq mkBuf ∗
                ptsToU64 (srcPtr + 64#64) dq
                  (BitVec.ofNat 64 ch.messageKeys.length) ∗
                (if dq = .full then
                  ptsToUninit
                    (mkBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length))
                    (104 * (mkCap - ch.messageKeys.length)) ∗
                  srcBlock mkBuf (104 * mkCap)
                 else emp) ∗
                OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey ∗
                heap paL saL) (tailPost := tailGoal) := by
          intro rem
          induction rem with
          | nil =>
            intro done paL saL dummy hsum _ _ _ hpaF hsaF
            have hdoneEq : done = ch.messageKeys.length := by simp at hsum; omega
            subst hdoneEq
            ir_blk bug20ChainClone_ir_14
            ir_branch hdone
            swap; · exfalso; simp at hdone
            · ir_blk bug20ChainClone_ir_16
              ir_sep_apply (b20_forget_ab0_28 (ab 0) (ockIdxWord.truncate 32)
                oprv osrk (BitVec.ofNat 64 ch.senderRatchetKey.length))
              dsimp only [mkSliceCost] at hpaF hsaF
              rw [Nat.sub_zero] at hpaF hsaF
              rw [hpaF, hsaF]
              exact IRReaches.conseq (by
                dsimp only [SrcRest, ProtoMessageKeySliceOwn]
                simp only [hmkCapNe0, hmkNz, ↓reduceIte, List.take_length]
                sep_cancel)
                (hb19 osrk oprv omkBuf ockBuf ockCapWord
                  ((ockIdxWord.truncate 32).zeroExtend 64) _ hckNone
                  (fun ck hck => ⟨(hckSome ck hck).1, by
                    rw [show ((ockIdxWord.truncate 32).zeroExtend 64).truncate
                      32 = ockIdxWord.truncate 32 by bv_omega]
                    exact (hckSome ck hck).2⟩)
                  (fun h => absurd h hmkNz)
                  (fun _ => ⟨homkNe, homkAl, homkBd⟩))
          | cons mk0 rest ih =>
            intro done paL saL dummy hsum hrem hpaL hsaL hpaF hsaF
            have h104Len : 104 * ch.messageKeys.length < 2 ^ 64 := by
              clear * - hmkLe hmk104_63; omega
            have h104Done : 104 * done < 2 ^ 64 := by
              simp only [List.length_cons] at hsum
              clear * - hsum h104Len; omega
            have hneDone : (BitVec.ofNat 64 (104 * ch.messageKeys.length) ==
                BitVec.ofNat 64 (104 * done)) = false := by
              rw [beq_eq_false_iff_ne]; intro h
              have ht := congrArg BitVec.toNat h
              rw [ofNat64_toNat h104Len, ofNat64_toNat h104Done] at ht
              simp only [List.length_cons] at hsum
              clear * - hsum ht; omega
            have hmk0Mem : mk0 ∈ ch.messageKeys := by
              have : mk0 ∈ ch.messageKeys.drop done := by rw [← hrem]; simp
              exact List.mem_of_mem_drop this
            have hmk0Bdd := hmkEachMax mk0 hmk0Mem
            ir_blk bug20ChainClone_ir_14
            ir_branch hdone
            · exfalso; rw [hneDone] at hdone; cases hdone
            · -- B15: call bug20MkClone into ab 0 + 36, relocate 104B to omkBuf + 104*done
              ir_blk bug20ChainClone_ir_15
              dsimp only [ProtoMessageKeySliceOwn]
              ir_call (bug20MkCloneCostSpec heap dstBlock srcBlock innerPhys innerSlots
                (ab 0 + 36#64) (mkBuf + BitVec.ofNat 64 (104 * done)) dq mk0
                paL saL allocStackNeed) with _mkRet
              swap
              · exact ⟨rfl, rfl, by bv_omega, hmk0Bdd,
                  by dsimp only [mkSliceCost] at hpaL; omega,
                  by dsimp only [mkSliceCost] at hsaL; omega⟩
              -- Relocate ProtoMessageKeyOwn from ab 0 + 36 to omkBuf + 104*done
              ir_sep_apply (protoMessageKeyTightOwn_to_own dstBlock
                (ab 0 + 36#64) mk0)
              set dstElem := omkBuf + BitVec.ofNat 64 (104 * done)
              have hdst104 : dstElem.toNat + 104 ≤ 2 ^ 64 := by
                dsimp only [dstElem]; simp only [List.length_cons] at hsum
                clear * - homkBd hsum hmk104_63 hmkLe; bv_omega
              ir_sep_apply (reloc_protoMessageKey dstBlock .full mk0
                (ab 0 + 36#64) dstElem hdst104)
              ir_exists mkBytes; ir_pure_left hmkBytesLen
              ir_sep_rw [split_104_6Q_1X (ab 0 + 36#64) mkBytes hmkBytesLen]
              have hdstSplit : ptsToUninit dstElem (104 * (rest.length + 1)) =
                  (ptsToUninit dstElem 104 ∗
                    ptsToUninit (dstElem + 104#64) (104 * rest.length)) := by
                rw [show 104 * (rest.length + 1) = 104 + 104 * rest.length by
                    omega,
                  ptsToUninit_add (by
                    simp only [List.length_cons] at hsum
                    clear * - hsum hmk104_63 hmkLe; omega)]
              ir_sep_rw [hdstSplit]
              ir_alloca_split dstElem, [32, 16, 32, 16, 8]
              ir_steps
              -- Append mk0 to both take slices
              have htakeSucc : ch.messageKeys.take (done + 1) =
                  ch.messageKeys.take done ++ [mk0] := by
                have hget : ch.messageKeys[done]? = some mk0 := by
                  have h : (ch.messageKeys.drop done)[0]? =
                      ch.messageKeys[done + 0]? := List.getElem?_drop
                  rw [← hrem] at h; simpa using h.symm
                rw [List.take_add_one, hget]; rfl
              have hsliceApp : ∀ (b : BitVec 64 → Nat → SepProp) (base : BitVec 64)
                  (d : Dfrac),
                  (ProtoMessageKeySliceOwn b base d (ch.messageKeys.take done) ∗
                    ProtoMessageKeyOwn b (base + BitVec.ofNat 64 (104 * done)) d
                      mk0) =
                  ProtoMessageKeySliceOwn b base d
                    (ch.messageKeys.take (done + 1)) := by
                intro b base d
                rw [htakeSucc]
                have hlen : (ch.messageKeys.take done).length = done := by
                  simp at hsum; simp [List.length_take]; omega
                have hrec : ∀ (xs : List ProtoMessageKeyData) (p : BitVec 64),
                    (ProtoMessageKeySliceOwn b p d xs ∗
                      ProtoMessageKeyOwn b (p + BitVec.ofNat 64 (104 * xs.length))
                        d mk0) =
                    ProtoMessageKeySliceOwn b p d (xs ++ [mk0]) := by
                  intro xs
                  induction xs with
                  | nil =>
                    intro p
                    simp [ProtoMessageKeySliceOwn, AtomSep.emp_sepConj,
                      sepConj_emp]
                  | cons y ys ihy =>
                    intro p
                    simp only [List.cons_append, List.length_cons,
                      ProtoMessageKeySliceOwn, sepConj_assoc]
                    rw [show p + BitVec.ofNat 64 (104 * (ys.length + 1)) =
                      (p + 104#64) + BitVec.ofNat 64 (104 * ys.length) by
                        bv_omega,
                      ihy (p + 104#64)]
                have hrec' := hrec (ch.messageKeys.take done) base
                rwa [hlen] at hrec'
              have hremSub : BitVec.ofNat 64 (rest.length + 1) - 1#64 =
                  BitVec.ofNat 64 rest.length := by
                have hlt : rest.length + 1 < 2 ^ 64 := by
                  simp only [List.length_cons] at hsum
                  clear * - hsum hmkLe hmkC63; omega
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_sub_of_le (by
                  simp only [BitVec.le_def, ofNat64_toNat hlt,
                    show (1#64 : BitVec 64).toNat = 1 from rfl]; omega),
                  ofNat64_toNat hlt,
                  show (1#64 : BitVec 64).toNat = 1 from rfl,
                  ofNat64_toNat (show rest.length < 2 ^ 64 by omega)]
                omega
              have hoffAdd : BitVec.ofNat 64 (104 * done) + 104#64 =
                  BitVec.ofNat 64 (104 * (done + 1)) := by bv_omega
              have hrelocFin :
                  ((ptsToU128 dstElem .full (word128OfBytesLE mkBytes 0) ∗
                      ptsToU128 (dstElem + 16#64) .full (word128OfBytesLE mkBytes 16) ∗
                      ptsToU128 (dstElem + 32#64) .full (word128OfBytesLE mkBytes 32) ∗
                      ptsToU128 (dstElem + 48#64) .full (word128OfBytesLE mkBytes 48) ∗
                      ptsToU128 (dstElem + 64#64) .full (word128OfBytesLE mkBytes 64) ∗
                      ptsToU128 (dstElem + 80#64) .full (word128OfBytesLE mkBytes 80) ∗
                      ptsToU64 (dstElem + 96#64) .full (word64OfBytesLE mkBytes 96)) ∗
                    (ptsToU128 (ab 0 + 36#64) .full (word128OfBytesLE mkBytes 0) ∗
                      ptsToU128 (ab 0 + 36#64 + 16#64) .full (word128OfBytesLE mkBytes 16) ∗
                      ptsToU128 (ab 0 + 36#64 + 32#64) .full (word128OfBytesLE mkBytes 32) ∗
                      ptsToU128 (ab 0 + 36#64 + 48#64) .full (word128OfBytesLE mkBytes 48) ∗
                      ptsToU128 (ab 0 + 36#64 + 64#64) .full (word128OfBytesLE mkBytes 64) ∗
                      ptsToU128 (ab 0 + 36#64 + 80#64) .full (word128OfBytesLE mkBytes 80) ∗
                      ptsToU64 (ab 0 + 36#64 + 96#64) .full (word64OfBytesLE mkBytes 96)) ∗
                    (ptsTo dstElem .full mkBytes -∗
                      ProtoMessageKeyOwn dstBlock dstElem .full mk0)) ⊢
                  |==> (ProtoMessageKeyOwn dstBlock dstElem .full mk0 ∗
                    ptsToUninit (ab 0 + 36#64) 104) := by
                rw [← split_104_6Q_1X dstElem mkBytes hmkBytesLen,
                  ← split_104_6Q_1X (ab 0 + 36#64) mkBytes hmkBytesLen]
                have hmp : (ptsTo dstElem .full mkBytes ∗
                    (ptsTo dstElem .full mkBytes -∗
                      ProtoMessageKeyOwn dstBlock dstElem .full mk0)) ⊢
                    ProtoMessageKeyOwn dstBlock dstElem .full mk0 :=
                  AtomSep.sepImp_mp_symm _ _
                have hdem : ptsTo (ab 0 + 36#64) .full mkBytes ⊢
                    |==> ptsToUninit (ab 0 + 36#64) 104 := by
                  rw [← hmkBytesLen]; exact ptsTo_uninit_of_full _ _
                refine Entails.trans (by sep_perm : _ ⊢ (_ ∗ _))
                  (Entails.trans (AtomSep.sepConj_mono hmp hdem)
                    (AtomSep.bupd_frame_l _ _))
              simp only [List.length_cons]
              rw [hremSub, hoffAdd]
              cases hrest : rest with
              | nil =>
                ir_branch hmore
                · exfalso; revert hmore; decide
                · ir_sep_apply hrelocFin
                  ir_blk bug20ChainClone_ir_16
                  have hdoneFin : done + 1 = ch.messageKeys.length := by
                    simp [hrest] at hsum; omega
                  ir_sep_apply (b20_forget_ab0_28 (ab 0)
                    (ockIdxWord.truncate 32) oprv osrk
                    (BitVec.ofNat 64 ch.senderRatchetKey.length))
                  have hpaFin : paL - mkCost innerPhys mk0 =
                      physAvail - chainCost outerPhys innerPhys ch := by
                    rw [hrest] at hpaF; dsimp only [mkSliceCost] at hpaF
                    omega
                  have hsaFin : saL - mkCost innerSlots mk0 =
                      slotsAvail - chainCost outerSlots innerSlots ch := by
                    rw [hrest] at hsaF; dsimp only [mkSliceCost] at hsaF
                    omega
                  rw [hpaFin, hsaFin]
                  exact IRReaches.conseq (by
                    sep_rw [Entails.of_eq (hsliceApp dstBlock omkBuf .full),
                      Entails.of_eq (hsliceApp srcBlock mkBuf dq)]
                    dsimp only [SrcRest, ProtoMessageKeySliceOwn]
                    rw [hdoneFin]
                    simp only [hmkCapNe0, hmkNz, ↓reduceIte, List.take_length]
                    sep_cancel)
                    (hb19 osrk oprv omkBuf ockBuf ockCapWord
                      ((ockIdxWord.truncate 32).zeroExtend 64) _ hckNone
                      (fun ck hck => ⟨(hckSome ck hck).1, by
                        rw [show ((ockIdxWord.truncate 32).zeroExtend
                          64).truncate 32 = ockIdxWord.truncate 32 by bv_omega]
                        exact (hckSome ck hck).2⟩)
                      (fun h => absurd h hmkNz)
                      (fun _ => ⟨homkNe, homkAl, homkBd⟩))
              | cons mk1 rest1 =>
                ir_branch hmore
                swap
                · exfalso
                  simp only [bne_eq_false_iff_eq] at hmore
                  have h0 := (ofNat64_eq_zero_iff (by
                    rw [hrest] at hsum; simp only [List.length_cons] at hsum ⊢
                    clear * - hsum hmkLe hmkC63; omega)).mp
                    (beq_iff_eq.mpr hmore)
                  simp only [List.length_cons] at h0; omega
                · ir_sep_apply hrelocFin
                  rw [← hrest]
                  have hdropSucc : rest = ch.messageKeys.drop (done + 1) := by
                    rw [show done + 1 = done + 1 from rfl, ← List.drop_drop,
                      ← hrem]
                    rfl
                  rw [show (mkBuf + BitVec.ofNat 64 (104 * done)) + 104#64 =
                    mkBuf + BitVec.ofNat 64 (104 * (done + 1)) by bv_omega]
                  exact IRReaches.conseq (by
                    rw [show dstElem + OfNat.ofNat 104 =
                      omkBuf + BitVec.ofNat 64 (104 * (done + 1)) by
                        dsimp only [dstElem]; bv_omega,
                      show mkBuf + BitVec.ofNat 64 (104 * done) +
                        OfNat.ofNat 104 =
                      mkBuf + BitVec.ofNat 64 (104 * (done + 1)) by bv_omega]
                    sep_rw [Entails.of_eq (hsliceApp dstBlock omkBuf .full),
                      Entails.of_eq (hsliceApp srcBlock mkBuf dq)]
                    sep_cancel)
                    (ih (done + 1) (paL - mkCost innerPhys mk0)
                      (saL - mkCost innerSlots mk0) _
                      (by simp at hsum; omega) hdropSucc
                      (by dsimp only [mkSliceCost] at hpaL; omega)
                      (by dsimp only [mkSliceCost] at hsaL; omega)
                      (by dsimp only [mkSliceCost] at hpaF; omega)
                      (by dsimp only [mkSliceCost] at hsaF; omega))
        have hloop0 := hloop ch.messageKeys 0
          (pa - outerPhys (104 * ch.messageKeys.length))
          (sa - outerSlots (104 * ch.messageKeys.length)) omkBuf
          (by omega) rfl (by omega) (by omega)
          (by
            subst hpa; unfold chainCost vecMkCost
            simp only [hmkNz, ↓reduceIte]; omega)
          (by
            subst hsa; unfold chainCost vecMkCost
            simp only [hmkNz, ↓reduceIte]; omega)
        simp only [Nat.mul_zero, BitVec.add_zero] at hloop0
        exact IRReaches.conseq (by
          simp only [hmkCapNe0, ↓reduceIte, List.take_zero,
            ProtoMessageKeySliceOwn]
          sep_cancel) hloop0
    · intro hmk0
      have hpaF : pa = physAvail - chainCost outerPhys innerPhys ch := by
        subst hpa; unfold chainCost vecMkCost
        simp only [hmk0, ↓reduceIte]; omega
      have hsaF : sa = slotsAvail - chainCost outerSlots innerSlots ch := by
        subst hsa; unfold chainCost vecMkCost
        simp only [hmk0, ↓reduceIte]; omega
      ir_blk bug20ChainClone_ir_18
      rw [hpaF, hsaF]
      exact IRReaches.conseq (by simp only [hmk0, ↓reduceIte]; sep_cancel)
        (hb19 osrk oprv 8#64 ockBuf ockCapWord ockIdxWord _ hckNone hckSome
          (fun _ => rfl) (fun h => absurd hmk0 h))
  -- Stage 3: chainKey cloning (B5 if some, B11 if none)
  have hck_stage : ∀ (osrk oprv dummy0 : BitVec 64) (pa sa : Nat),
      pa = physAvail - vecU8Cost outerPhys ch.senderRatchetKey -
        vecU8Cost outerPhys ch.senderRatchetKeyPrivate →
      sa = slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey -
        vecU8Cost outerSlots ch.senderRatchetKeyPrivate →
      (ch.chainKey = none →
        IRReaches bug20ChainCloneIR (chainCloneCallees pl heap dstBlock srcBlock allocStackNeed outerPhys outerSlots innerPhys innerSlots dq) ab
          postGoal 11
          [.i64 srcPtr, .i64 oprv, .i64 osrk,
           .i64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .i64 sretPtr,
           .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .i64 dummy0]
          (ptsToUninit (ab 0) 140 ∗ ptsToUninit sretPtr 104 ∗
            ClonedVecParts dstBlock osrk ch.senderRatchetKey ∗
            ClonedVecParts dstBlock oprv ch.senderRatchetKeyPrivate ∗
            SrcRest ∗ heap pa sa) (tailPost := tailGoal)) ∧
      (∀ ck, ch.chainKey = some ck →
        IRReaches bug20ChainCloneIR (chainCloneCallees pl heap dstBlock srcBlock allocStackNeed outerPhys outerSlots innerPhys innerSlots dq) ab
          postGoal 5
          [.i64 srcPtr, .i64 oprv, .i64 osrk,
           .i64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .i64 sretPtr,
           .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .i64 dummy0]
          (ptsToUninit (ab 0) 140 ∗ ptsToUninit sretPtr 104 ∗
            ClonedVecParts dstBlock osrk ch.senderRatchetKey ∗
            ClonedVecParts dstBlock oprv ch.senderRatchetKeyPrivate ∗
            SrcRest ∗ heap pa sa) (tailPost := tailGoal)) := by
    intro osrk oprv dummy0 pa sa hpa hsa
    constructor
    · intro hckN
      ir_alloca_split (ab 0), [28, 8, 104]
      ir_materialize_uninit (ab 0 + 28#64), ckPad8, hckPad8
      have hckBuf8 : ptsTo (ab 0 + 28#64) .full ckPad8 =
          ptsToU64 (ab 0 + 28#64) .full (word64OfBytesLE ckPad8 0) := by
        unfold ptsToU64
        rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero,
          List.take_of_length_le (by omega)]
      ir_sep_rw [hckBuf8]
      dsimp only [SrcRest]
      ir_blk bug20ChainClone_ir_11
      ir_undef u1; ir_undef u2
      have hpa' : pa = physAvail - vecU8Cost outerPhys ch.senderRatchetKey -
          vecU8Cost outerPhys ch.senderRatchetKeyPrivate -
          optCkCost outerPhys ch.chainKey := by
        subst hpa; rw [hckN]; simp [optCkCost]
      have hsa' : sa = slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey -
          vecU8Cost outerSlots ch.senderRatchetKeyPrivate -
          optCkCost outerSlots ch.chainKey := by
        subst hsa; rw [hckN]; simp [optCkCost]
      by_cases hmk0 : ch.messageKeys.length = 0
      · ir_branch hbm
        swap; · exfalso; simp [hmk0] at hbm
        · exact IRReaches.conseq (by dsimp only [SrcRest]; rw [hckN]; dsimp only; sep_cancel)
            ((hmks_stage osrk oprv (word64OfBytesLE ckPad8 0) vecNoneNicheWord
              u1 _ pa sa (fun _ => rfl) (fun _ h => by rw [hckN] at h; cases h)
              hpa' hsa').2 hmk0)
      · ir_branch hbm
        · exfalso; exact hmk0 ((ofNat64_eq_zero_iff (by omega)).mp hbm)
        · exact IRReaches.conseq (by dsimp only [SrcRest]; rw [hckN]; dsimp only; sep_cancel)
            ((hmks_stage osrk oprv (word64OfBytesLE ckPad8 0) vecNoneNicheWord
              u2 0#64 pa sa (fun _ => rfl) (fun _ h => by rw [hckN] at h; cases h)
              hpa' hsa').1 hmk0)
    · intro ck hckS
      rw [hckS] at hckMax
      dsimp only [SrcRest]
      ir_sep_rw [show OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq
          ch.chainKey =
        (∃ₛ ckPad : List (BitVec 8),
          ⌜(srcPtr + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ ckPad.length = 4⌝ ∗
          RustVecU8Own srcBlock (srcPtr + 72#64) dq ck.key ∗
          ptsToU32 (srcPtr + 72#64 + 24#64) dq ck.index ∗
          ptsTo (srcPtr + 72#64 + 28#64) dq ckPad) by
        rw [hckS]; rfl]
      ir_exists ckPad; ir_pure_left ⟨hckBd, hckPad⟩
      ir_sep_rw [show RustVecU8Own srcBlock (srcPtr + 72#64) dq ck.key =
        (∃ₛ ckCap ckBuf, ⌜(srcPtr + 72#64).toNat + 24 ≤ 2 ^ 64 ∧
          ck.key.length ≤ ckCap ∧ ckCap < 2 ^ 63 ∧
          ckBuf ≠ 0#64 ∧ ckBuf.toNat + ckCap ≤ 2 ^ 64⌝ ∗
          ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 ckCap) ∗
          ptsToU64 (srcPtr + 72#64 + 8#64) dq ckBuf ∗
          ptsToU64 (srcPtr + 72#64 + 16#64) dq (BitVec.ofNat 64 ck.key.length) ∗
          (if ckCap = 0 then emp else ptsTo ckBuf dq ck.key ∗
            (if dq = .full then
              ptsToUninit (ckBuf + BitVec.ofNat 64 ck.key.length)
                (ckCap - ck.key.length) ∗ srcBlock ckBuf ckCap
             else emp))) from rfl]
      ir_exists ckCap; ir_exists ckBuf
      ir_pure_left ⟨hckV, hckLe, hckC63, hckNe, hckBufBd⟩
      have hckL63 : ck.key.length < 2 ^ 63 := by omega
      have hrepackCk :
          (ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 ckCap) ∗
            ptsToU64 (srcPtr + 72#64 + 8#64) dq ckBuf ∗
            ptsToU64 (srcPtr + 72#64 + 16#64) dq
              (BitVec.ofNat 64 ck.key.length) ∗
            (if ckCap = 0 then emp else ptsTo ckBuf dq ck.key ∗
              (if dq = .full then
                ptsToUninit (ckBuf + BitVec.ofNat 64 ck.key.length)
                  (ckCap - ck.key.length) ∗ srcBlock ckBuf ckCap
               else emp)) ∗
            ptsToU32 (srcPtr + 72#64 + 24#64) dq ck.index ∗
            ptsTo (srcPtr + 72#64 + 28#64) dq ckPad) ⊢
          OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey := by
        rw [hckS]; unfold OptProtoChainKeyOwn
        refine Entails.trans ?_ (sepExists_intro _ ckPad)
        refine pure_sepConj_intro_left ⟨hckBd, hckPad⟩ ?_
        have h := pack_rustVecU8Src (block := srcBlock)
          (ptr := srcPtr + 72#64) (bufPtr := ckBuf) (dq := dq) (cap := ckCap)
          (bs := ck.key) ⟨hckV, hckLe, hckC63, hckNe, hckBufBd⟩
        sep_rw [h]; sep_perm
      ir_alloca_split (ab 0), [28, 8, 104]
      ir_blk bug20ChainClone_ir_5
      by_cases hck0 : ck.key.length = 0
      · ir_branch hbck
        swap; · exfalso; simp [hck0] at hbck
        · ir_blk bug20ChainClone_ir_17
          have hnil : ck.key = [] := List.eq_nil_of_length_eq_zero hck0
          have hcv := clonedVecParts_empty dstBlock
          have hpa' : pa = physAvail - vecU8Cost outerPhys
              ch.senderRatchetKey -
              vecU8Cost outerPhys ch.senderRatchetKeyPrivate -
              optCkCost outerPhys ch.chainKey := by
            subst hpa; rw [hckS]; simp [optCkCost, vecU8Cost, hck0]
          have hsa' : sa = slotsAvail - vecU8Cost outerSlots
              ch.senderRatchetKey -
              vecU8Cost outerSlots ch.senderRatchetKeyPrivate -
              optCkCost outerSlots ch.chainKey := by
            subst hsa; rw [hckS]; simp [optCkCost, vecU8Cost, hck0]
          by_cases hmk0 : ch.messageKeys.length = 0
          · ir_branch hbm
            · exfalso; simp [hmk0] at hbm
            · exact IRReaches.conseq (by
                sep_rw [hrepackCk]
                dsimp only [SrcRest]; rw [hckS]; dsimp only
                conv_rhs => rw [hnil]
                refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
                sep_rw [hcv]; sep_cancel)
                ((hmks_stage osrk oprv 1#64 (BitVec.ofNat 64 ck.key.length)
                  (ck.index.zeroExtend 64) _ pa sa
                  (fun h => by rw [hckS] at h; cases h)
                  (fun ck' h => by rw [hckS] at h; cases h; exact ⟨rfl, by bv_omega⟩)
                  hpa' hsa').2 hmk0)
          · ir_branch hbm
            · exact IRReaches.conseq (by
                sep_rw [hrepackCk]
                dsimp only [SrcRest]; rw [hckS]; dsimp only
                conv_rhs => rw [hnil]
                refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
                sep_rw [hcv]; sep_cancel)
                ((hmks_stage osrk oprv 1#64 (BitVec.ofNat 64 ck.key.length)
                  (ck.index.zeroExtend 64) 0#64 pa sa
                  (fun h => by rw [hckS] at h; cases h)
                  (fun ck' h => by rw [hckS] at h; cases h; exact ⟨rfl, by bv_omega⟩)
                  hpa' hsa').1 hmk0)
            · exfalso; simp only [bne_eq_false_iff_eq] at hbm
              exact hmk0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbm))
      · ir_branch hbck
        · exfalso; exact hck0 ((ofNat64_eq_zero_iff (by omega)).mp hbck)
        · have hckCapNe0 : ckCap ≠ 0 := by omega
          have hpCost : outerPhys ck.key.length ≤ pa := by
            subst hpa; unfold chainCost optCkCost at hphys
            rw [hckS] at hphys; dsimp only at hphys
            have hckc : vecU8Cost outerPhys ck.key =
                outerPhys ck.key.length := by
              unfold vecU8Cost; simp [hck0]
            rw [hckc] at hphys; omega
          have hsCost : outerSlots ck.key.length ≤ sa := by
            subst hsa; unfold chainCost optCkCost at hslots
            rw [hckS] at hslots; dsimp only at hslots
            have hckc : vecU8Cost outerSlots ck.key =
                outerSlots ck.key.length := by
              unfold vecU8Cost; simp [hck0]
            rw [hckc] at hslots; omega
          ir_blk bug20ChainClone_ir_6
          ir_call rustNoAllocShimSpec
          ir_steps
          ir_call (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ outerPhys outerSlots pa sa allocStackNeed)
            with ockBuf
          swap
          · exact ⟨by rw [ofNat64_toNat (by omega)]; omega,
              by rw [ofNat64_toNat (by omega)]; omega,
              by decide,
              by rw [ofNat64_toNat (by omega), show (BitVec.zeroExtend 64 1#32).toNat = 1 from rfl]; omega,
              by rw [ofNat64_toNat (by omega)]; exact hpCost,
              by rw [ofNat64_toNat (by omega)]; exact hsCost⟩
          ir_pure_left ⟨hockNe, _, _, hockBd⟩
          rw [ofNat64_toNat (by omega)] at hockBd
          ir_steps
          ir_branch hockNull
          · exfalso; exact hockNe (by simpa using hockNull)
          · simp only [hckCapNe0, ↓reduceIte]
            ir_blk bug20ChainClone_ir_7
            ir_call (memcpyUninitSpec dq ck.key) with _mcck
            swap
            · exact ⟨by rw [ofNat64_toNat (by omega)],
                by rw [ofNat64_toNat (by omega)]; exact hockBd,
                by rw [ofNat64_toNat (by omega)]; omega⟩
            ir_pure_left _
            rw [ofNat64_toNat (by omega)]
            ir_steps
            have hrepackCk' :
                (ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 ckCap) ∗
                  ptsToU64 (srcPtr + 72#64 + 8#64) dq ckBuf ∗
                  ptsToU64 (srcPtr + 72#64 + 16#64) dq
                    (BitVec.ofNat 64 ck.key.length) ∗
                  ptsTo ckBuf dq ck.key ∗
                  (if dq = .full then
                    ptsToUninit (ckBuf + BitVec.ofNat 64 ck.key.length)
                      (ckCap - ck.key.length) ∗ srcBlock ckBuf ckCap
                   else emp) ∗
                  ptsToU32 (srcPtr + 72#64 + 24#64) dq ck.index ∗
                  ptsTo (srcPtr + 72#64 + 28#64) dq ckPad) ⊢
                OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey := by
              have h := hrepackCk; simp only [hckCapNe0, ↓reduceIte] at h
              exact Entails.trans (by sep_perm) h
            have hcv := clonedVecParts_nonempty (block := dstBlock)
              (outBuf := ockBuf) (bs := ck.key) hck0 hckL63 hockNe hockBd
            have hpa' : pa - outerPhys ck.key.length =
                physAvail - vecU8Cost outerPhys ch.senderRatchetKey -
                  vecU8Cost outerPhys ch.senderRatchetKeyPrivate -
                  optCkCost outerPhys ch.chainKey := by
              subst hpa; rw [hckS]; simp [optCkCost, vecU8Cost, hck0]
            have hsa' : sa - outerSlots ck.key.length =
                slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey -
                  vecU8Cost outerSlots ch.senderRatchetKeyPrivate -
                  optCkCost outerSlots ch.chainKey := by
              subst hsa; rw [hckS]; simp [optCkCost, vecU8Cost, hck0]
            by_cases hmk0 : ch.messageKeys.length = 0
            · ir_branch hbm
              · exfalso; simp [hmk0] at hbm
              · ir_blk bug20ChainClone_ir_8
                exact IRReaches.conseq (by
                  sep_rw [hrepackCk']
                  dsimp only [SrcRest]; rw [hckS]; dsimp only
                  sep_rw [hcv]; sep_cancel)
                  ((hmks_stage osrk oprv ockBuf (BitVec.ofNat 64 ck.key.length)
                    (ck.index.zeroExtend 64) _ _ _
                    (fun h => by rw [hckS] at h; cases h)
                    (fun ck' h => by rw [hckS] at h; cases h; exact ⟨rfl, by bv_omega⟩)
                    hpa' hsa').2 hmk0)
            · ir_branch hbm
              · exact IRReaches.conseq (by
                  sep_rw [hrepackCk']
                  dsimp only [SrcRest]; rw [hckS]; dsimp only
                  sep_rw [hcv]; sep_cancel)
                  ((hmks_stage osrk oprv ockBuf (BitVec.ofNat 64 ck.key.length)
                    (ck.index.zeroExtend 64) 0#64 _ _
                    (fun h => by rw [hckS] at h; cases h)
                    (fun ck' h => by rw [hckS] at h; cases h; exact ⟨rfl, by bv_omega⟩)
                    hpa' hsa').1 hmk0)
              · exfalso; simp only [bne_eq_false_iff_eq] at hbm
                exact hmk0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbm))
  -- Stage 2: senderRatchetKeyPrivate cloning (B3 if nonempty, B10 if empty)
  have hpriv_stage : ∀ (osrk dummy0 : BitVec 64) (pa sa : Nat),
      pa = physAvail - vecU8Cost outerPhys ch.senderRatchetKey →
      sa = slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey →
      (ch.senderRatchetKeyPrivate.length ≠ 0 →
        IRReaches bug20ChainCloneIR (chainCloneCallees pl heap dstBlock srcBlock allocStackNeed outerPhys outerSlots innerPhys innerSlots dq) ab
          postGoal 3
          [.i64 srcPtr, .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length),
           .i64 osrk, .i64 (BitVec.ofNat 64 ch.senderRatchetKey.length),
           .i64 sretPtr]
          (ptsToUninit (ab 0) 140 ∗ ptsToUninit sretPtr 104 ∗
            ClonedVecParts dstBlock osrk ch.senderRatchetKey ∗
            SrcRest ∗ heap pa sa) (tailPost := tailGoal)) ∧
      (ch.senderRatchetKeyPrivate.length = 0 →
        IRReaches bug20ChainCloneIR (chainCloneCallees pl heap dstBlock srcBlock allocStackNeed outerPhys outerSlots innerPhys innerSlots dq) ab
          postGoal 10
          [.i64 srcPtr, .i64 osrk,
           .i64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .i64 sretPtr,
           .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .i64 dummy0]
          (ptsToUninit (ab 0) 140 ∗ ptsToUninit sretPtr 104 ∗
            ClonedVecParts dstBlock osrk ch.senderRatchetKey ∗
            SrcRest ∗ heap pa sa) (tailPost := tailGoal)) := by
    intro osrk dummy0 pa sa hpa hsa
    constructor
    · intro hprvNz
      have hprvCapNe0 : prvCap ≠ 0 := by omega
      have hpCost : outerPhys ch.senderRatchetKeyPrivate.length ≤ pa := by
        subst hpa; unfold chainCost at hphys
        unfold vecU8Cost at hphys ⊢; simp only [hprvNz, ↓reduceIte] at hphys; omega
      have hsCost : outerSlots ch.senderRatchetKeyPrivate.length ≤ sa := by
        subst hsa; unfold chainCost at hslots
        unfold vecU8Cost at hslots ⊢; simp only [hprvNz, ↓reduceIte] at hslots; omega
      dsimp only [SrcRest]
      ir_blk bug20ChainClone_ir_3
      ir_call rustNoAllocShimSpec
      ir_steps
      ir_call (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ outerPhys outerSlots pa sa allocStackNeed) with oprv
      swap
      · exact ⟨by rw [ofNat64_toNat (by omega)]; omega,
          by rw [ofNat64_toNat (by omega)]; omega,
          by decide,
          by rw [ofNat64_toNat (by omega), show (BitVec.zeroExtend 64 1#32).toNat = 1 from rfl]; omega,
          by rw [ofNat64_toNat (by omega)]; exact hpCost,
          by rw [ofNat64_toNat (by omega)]; exact hsCost⟩
      ir_pure_left ⟨hoprvNe, _, _, hoprvBd⟩
      rw [ofNat64_toNat (by omega)] at hoprvBd
      ir_steps
      ir_branch hoprvNull
      · exfalso; exact hoprvNe (by simpa using hoprvNull)
      · ir_blk bug20ChainClone_ir_4
        simp only [hprvCapNe0, ↓reduceIte]
        ir_call (memcpyUninitSpec dq ch.senderRatchetKeyPrivate) with _mcprv
        swap
        · exact ⟨by rw [ofNat64_toNat (by omega)],
            by rw [ofNat64_toNat (by omega)]; exact hoprvBd,
            by rw [ofNat64_toNat (by omega)]; omega⟩
        ir_pure_left _
        rw [ofNat64_toNat (by omega)]
        have hcv := clonedVecParts_nonempty (block := dstBlock) (outBuf := oprv)
          (bs := ch.senderRatchetKeyPrivate) hprvNz hprvL63 hoprvNe hoprvBd
        have hpa' : pa - outerPhys ch.senderRatchetKeyPrivate.length =
            physAvail - vecU8Cost outerPhys ch.senderRatchetKey -
              vecU8Cost outerPhys ch.senderRatchetKeyPrivate := by
          subst hpa; unfold vecU8Cost; simp only [hprvNz, ↓reduceIte]
        have hsa' : sa - outerSlots ch.senderRatchetKeyPrivate.length =
            slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey -
              vecU8Cost outerSlots ch.senderRatchetKeyPrivate := by
          subst hsa; unfold vecU8Cost; simp only [hprvNz, ↓reduceIte]
        cases hck : ch.chainKey with
        | none =>
          ir_sep_rw [show OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq none
            = (∃ₛ tail, ⌜(srcPtr + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ tail.length = 24⌝
              ∗ ptsToU64 (srcPtr + 72#64) dq vecNoneNicheWord ∗
              ptsTo (srcPtr + 72#64 + 8#64) dq tail) from rfl]
          ir_exists ckT; ir_pure_left ⟨hckTBd, hckTLen⟩
          ir_steps
          ir_branch hckB
          swap; · exfalso; revert hckB; decide
          · exact IRReaches.conseq (by
              dsimp only [SrcRest]; rw [hck]; simp only [hprvCapNe0, ↓reduceIte]
              have hre : (ptsToU64 (srcPtr + 72#64) dq vecNoneNicheWord ∗
                  ptsTo (srcPtr + 72#64 + 8#64) dq ckT) ⊢
                  OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq none := by
                unfold OptProtoChainKeyOwn
                refine Entails.trans ?_ (sepExists_intro _ ckT)
                exact pure_sepConj_intro_left ⟨hckTBd, hckTLen⟩ Entails.rfl
              sep_rw [hcv, hre]; sep_cancel)
              ((hck_stage osrk oprv _ _ _ hpa' hsa').1 hck)
        | some ck =>
          ir_sep_rw [show OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq
              (some ck) =
            (∃ₛ ckPad, ⌜(srcPtr + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ ckPad.length = 4⌝
              ∗ RustVecU8Own srcBlock (srcPtr + 72#64) dq ck.key ∗
              ptsToU32 (srcPtr + 72#64 + 24#64) dq ck.index ∗
              ptsTo (srcPtr + 72#64 + 28#64) dq ckPad) from rfl]
          ir_exists ckPad; ir_pure_left ⟨hckPBd, hckPLen⟩
          ir_sep_rw [show RustVecU8Own srcBlock (srcPtr + 72#64) dq ck.key =
            (∃ₛ ckC ckB, ⌜(srcPtr + 72#64).toNat + 24 ≤ 2 ^ 64 ∧
              ck.key.length ≤ ckC ∧ ckC < 2 ^ 63 ∧
              ckB ≠ 0#64 ∧ ckB.toNat + ckC ≤ 2 ^ 64⌝ ∗
              ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 ckC) ∗
              ptsToU64 (srcPtr + 72#64 + 8#64) dq ckB ∗
              ptsToU64 (srcPtr + 72#64 + 16#64) dq
                (BitVec.ofNat 64 ck.key.length) ∗
              (if ckC = 0 then emp else ptsTo ckB dq ck.key ∗
                (if dq = .full then
                  ptsToUninit (ckB + BitVec.ofNat 64 ck.key.length)
                    (ckC - ck.key.length) ∗ srcBlock ckB ckC
                 else emp))) from rfl]
          ir_exists ckC; ir_exists ckB
          ir_pure_left ⟨hckV, hckLe, hckC63, hckNe, hckBufBd⟩
          ir_steps
          ir_branch hckB
          · exfalso; rw [addPState_eq_zero_of_lt63 hckC63] at hckB; cases hckB
          · exact IRReaches.conseq (by
              have hre :
                  (ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 ckC) ∗
                    ptsToU64 (srcPtr + 72#64 + 8#64) dq ckB ∗
                    ptsToU64 (srcPtr + 72#64 + 16#64) dq
                      (BitVec.ofNat 64 ck.key.length) ∗
                    (if ckC = 0 then emp else ptsTo ckB dq ck.key ∗
                      (if dq = .full then
                        ptsToUninit (ckB + BitVec.ofNat 64 ck.key.length)
                          (ckC - ck.key.length) ∗ srcBlock ckB ckC
                       else emp)) ∗
                    ptsToU32 (srcPtr + 72#64 + 24#64) dq ck.index ∗
                    ptsTo (srcPtr + 72#64 + 28#64) dq ckPad) ⊢
                  OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq
                    (some ck) := by
                unfold OptProtoChainKeyOwn
                refine Entails.trans ?_ (sepExists_intro _ ckPad)
                refine pure_sepConj_intro_left ⟨hckPBd, hckPLen⟩ ?_
                have h := pack_rustVecU8Src (block := srcBlock)
                  (ptr := srcPtr + 72#64) (bufPtr := ckB) (dq := dq)
                  (cap := ckC) (bs := ck.key) ⟨hckV, hckLe, hckC63, hckNe, hckBufBd⟩
                sep_rw [h]; sep_perm
              conv_rhs => dsimp only [SrcRest]; rw [hck]; simp only [hprvCapNe0, ↓reduceIte]
              sep_rw [hcv, hre]; sep_cancel)
              ((hck_stage osrk oprv _ _ _ hpa' hsa').2 ck hck)
    · intro hprv0
      have hpa' : pa = physAvail - vecU8Cost outerPhys ch.senderRatchetKey -
          vecU8Cost outerPhys ch.senderRatchetKeyPrivate := by
        subst hpa; unfold vecU8Cost; simp only [hprv0, ↓reduceIte]; omega
      have hsa' : sa = slotsAvail - vecU8Cost outerSlots
          ch.senderRatchetKey -
          vecU8Cost outerSlots ch.senderRatchetKeyPrivate := by
        subst hsa; unfold vecU8Cost; simp only [hprv0, ↓reduceIte]; omega
      have hnil : ch.senderRatchetKeyPrivate = [] :=
        List.eq_nil_of_length_eq_zero hprv0
      have hcv := clonedVecParts_empty dstBlock
      cases hck : ch.chainKey with
      | none =>
        dsimp only [SrcRest]
        ir_sep_rw [show OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq
            ch.chainKey =
          (∃ₛ tail, ⌜(srcPtr + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ tail.length = 24⌝
            ∗ ptsToU64 (srcPtr + 72#64) dq vecNoneNicheWord ∗
            ptsTo (srcPtr + 72#64 + 8#64) dq tail) by rw [hck]; rfl]
        ir_exists ckT; ir_pure_left ⟨hckTBd, hckTLen⟩
        ir_blk bug20ChainClone_ir_10
        ir_branch hckB
        · exfalso; revert hckB; decide
        · exact IRReaches.conseq (by
            dsimp only [SrcRest]; rw [hck, hnil]
            have hre : (ptsToU64 (srcPtr + 72#64) dq vecNoneNicheWord ∗
                ptsTo (srcPtr + 72#64 + 8#64) dq ckT) ⊢
                OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq none := by
              unfold OptProtoChainKeyOwn
              refine Entails.trans ?_ (sepExists_intro _ ckT)
              exact pure_sepConj_intro_left ⟨hckTBd, hckTLen⟩ Entails.rfl
            refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
            sep_rw [hcv, hre]; sep_cancel)
            ((hck_stage osrk 1#64 _ pa sa hpa' hsa').1 hck)
      | some ck =>
        dsimp only [SrcRest]
        ir_sep_rw [show OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq
            ch.chainKey =
          (∃ₛ ckPad, ⌜(srcPtr + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ ckPad.length = 4⌝
            ∗ RustVecU8Own srcBlock (srcPtr + 72#64) dq ck.key ∗
            ptsToU32 (srcPtr + 72#64 + 24#64) dq ck.index ∗
            ptsTo (srcPtr + 72#64 + 28#64) dq ckPad) by rw [hck]; rfl]
        ir_exists ckPad; ir_pure_left ⟨hckPBd, hckPLen⟩
        ir_sep_rw [show RustVecU8Own srcBlock (srcPtr + 72#64) dq ck.key =
          (∃ₛ ckC ckB, ⌜(srcPtr + 72#64).toNat + 24 ≤ 2 ^ 64 ∧
            ck.key.length ≤ ckC ∧ ckC < 2 ^ 63 ∧
            ckB ≠ 0#64 ∧ ckB.toNat + ckC ≤ 2 ^ 64⌝ ∗
            ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 ckC) ∗
            ptsToU64 (srcPtr + 72#64 + 8#64) dq ckB ∗
            ptsToU64 (srcPtr + 72#64 + 16#64) dq
              (BitVec.ofNat 64 ck.key.length) ∗
            (if ckC = 0 then emp else ptsTo ckB dq ck.key ∗
              (if dq = .full then
                ptsToUninit (ckB + BitVec.ofNat 64 ck.key.length)
                  (ckC - ck.key.length) ∗ srcBlock ckB ckC
               else emp))) from rfl]
        ir_exists ckC; ir_exists ckB
        ir_pure_left ⟨hckV, hckLe, hckC63, hckNe, hckBufBd⟩
        ir_blk bug20ChainClone_ir_10
        ir_branch hckB
        swap; · exfalso; rw [addPState_eq_zero_of_lt63 hckC63] at hckB; exact Bool.noConfusion hckB
        · exact IRReaches.conseq (by
            have hre :
                (ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 ckC) ∗
                  ptsToU64 (srcPtr + 72#64 + 8#64) dq ckB ∗
                  ptsToU64 (srcPtr + 72#64 + 16#64) dq
                    (BitVec.ofNat 64 ck.key.length) ∗
                  (if ckC = 0 then emp else ptsTo ckB dq ck.key ∗
                    (if dq = .full then
                      ptsToUninit (ckB + BitVec.ofNat 64 ck.key.length)
                        (ckC - ck.key.length) ∗ srcBlock ckB ckC
                     else emp)) ∗
                  ptsToU32 (srcPtr + 72#64 + 24#64) dq ck.index ∗
                  ptsTo (srcPtr + 72#64 + 28#64) dq ckPad) ⊢
                OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq
                  (some ck) := by
              unfold OptProtoChainKeyOwn
              refine Entails.trans ?_ (sepExists_intro _ ckPad)
              refine pure_sepConj_intro_left ⟨hckPBd, hckPLen⟩ ?_
              have h := pack_rustVecU8Src (block := srcBlock)
                (ptr := srcPtr + 72#64) (bufPtr := ckB) (dq := dq) (cap := ckC)
                (bs := ck.key) ⟨hckV, hckLe, hckC63, hckNe, hckBufBd⟩
              sep_rw [h]; sep_perm
            dsimp only [SrcRest]; rw [hck, hnil]
            refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
            sep_rw [hcv, hre]; sep_cancel)
            ((hck_stage osrk 1#64 _ pa sa hpa' hsa').2 ck hck)
  -- Stage 1: B0 entry (senderRatchetKey)
  ir_blk bug20ChainClone_ir_0
  by_cases hsrk0 : ch.senderRatchetKey.length = 0
  · ir_branch hbsrk
    swap; · exfalso; simp [hsrk0] at hbsrk
    · ir_blk bug20ChainClone_ir_9
      have hnil : ch.senderRatchetKey = [] :=
        List.eq_nil_of_length_eq_zero hsrk0
      have hcv := clonedVecParts_empty dstBlock
      have hpa' : physAvail = physAvail - vecU8Cost outerPhys
          ch.senderRatchetKey := by
        unfold vecU8Cost; simp only [hsrk0, ↓reduceIte]; omega
      have hsa' : slotsAvail = slotsAvail - vecU8Cost outerSlots
          ch.senderRatchetKey := by
        unfold vecU8Cost; simp only [hsrk0, ↓reduceIte]; omega
      by_cases hprv0 : ch.senderRatchetKeyPrivate.length = 0
      · ir_branch hbprv
        · exfalso; simp [hprv0] at hbprv
        · exact IRReaches.conseq (by
            dsimp only [SrcRest]; rw [hnil]
            refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
            sep_rw [hcv]; sep_cancel)
            ((hpriv_stage 1#64 _ physAvail slotsAvail hpa' hsa').2 hprv0)
      · ir_branch hbprv
        · exact IRReaches.conseq (by
            dsimp only [SrcRest]; rw [hnil]
            refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
            sep_rw [hcv]; sep_cancel)
            ((hpriv_stage 1#64 0#64 physAvail slotsAvail hpa' hsa').1 hprv0)
        · exfalso; simp only [bne_eq_false_iff_eq] at hbprv
          exact hprv0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbprv))
  · ir_branch hbsrk
    · exfalso; exact hsrk0 ((ofNat64_eq_zero_iff (by omega)).mp hbsrk)
    · have hsrkCapNe0 : srkCap ≠ 0 := by omega
      have hpCost : outerPhys ch.senderRatchetKey.length ≤ physAvail := by
        unfold chainCost vecU8Cost at hphys
        simp only [hsrk0, ↓reduceIte] at hphys; omega
      have hsCost : outerSlots ch.senderRatchetKey.length ≤ slotsAvail := by
        unfold chainCost vecU8Cost at hslots
        simp only [hsrk0, ↓reduceIte] at hslots; omega
      ir_blk bug20ChainClone_ir_1
      ir_call rustNoAllocShimSpec
      ir_steps
      ir_call (unifiedRdlAllocSpec heap dstBlock MAX_MALLOC_REQ outerPhys outerSlots
        physAvail slotsAvail allocStackNeed) with osrk
      swap
      · exact ⟨by rw [ofNat64_toNat (by omega)]; omega,
          by rw [ofNat64_toNat (by omega)]; omega,
          by decide,
          by rw [ofNat64_toNat (by omega), show (BitVec.zeroExtend 64 1#32).toNat = 1 from rfl]; omega,
          by rw [ofNat64_toNat (by omega)]; exact hpCost,
          by rw [ofNat64_toNat (by omega)]; exact hsCost⟩
      ir_pure_left ⟨hosrkNe, _, _, hosrkBd⟩
      rw [ofNat64_toNat (by omega)] at hosrkBd
      ir_steps
      ir_branch hosrkNull
      · exfalso; exact hosrkNe (by simpa using hosrkNull)
      · ir_blk bug20ChainClone_ir_2
        simp only [hsrkCapNe0, ↓reduceIte]
        ir_call (memcpyUninitSpec dq ch.senderRatchetKey) with _mcsrk
        swap
        · exact ⟨by rw [ofNat64_toNat (by omega)],
            by rw [ofNat64_toNat (by omega)]; exact hosrkBd,
            by rw [ofNat64_toNat (by omega)]; omega⟩
        ir_pure_left _
        rw [ofNat64_toNat (by omega)]
        ir_steps
        have hcv := clonedVecParts_nonempty (block := dstBlock) (outBuf := osrk)
          (bs := ch.senderRatchetKey) hsrk0 hsrkL63 hosrkNe hosrkBd
        have hpa' : physAvail - outerPhys ch.senderRatchetKey.length =
            physAvail - vecU8Cost outerPhys ch.senderRatchetKey := by
          unfold vecU8Cost; simp only [hsrk0, ↓reduceIte]
        have hsa' : slotsAvail - outerSlots ch.senderRatchetKey.length =
            slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey := by
          unfold vecU8Cost; simp only [hsrk0, ↓reduceIte]
        by_cases hprv0 : ch.senderRatchetKeyPrivate.length = 0
        · ir_branch hbprv
          · exact IRReaches.conseq (by
              dsimp only [SrcRest]; simp only [hsrkCapNe0, ↓reduceIte]
              sep_rw [hcv]; sep_cancel)
              ((hpriv_stage osrk _ _ _ hpa' hsa').2 hprv0)
          · exfalso; simp [hprv0] at hbprv
        · ir_branch hbprv
          · exfalso; exact hprv0 ((ofNat64_eq_zero_iff (by omega)).mp hbprv)
          · exact IRReaches.conseq (by
              dsimp only [SrcRest]; simp only [hsrkCapNe0, ↓reduceIte]
              sep_rw [hcv]; sep_cancel)
              ((hpriv_stage osrk 0#64 _ _ hpa' hsa').1 hprv0)


theorem bug20_chain_clone_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded bug20ChainCloneAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug20ChainCloneAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hmemcpy : ∀ bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec dq bs))
    (hmkClone : ∀ sretP srcP mk pa sa,
      AbiCallOk onExit (pl.atomAddr bug20MkCloneRefId) ctx
        (bug20MkCloneSpec m.Heap m.Block srcBlock sretP srcP dq mk pa sa
          m.mallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bug20ChainCloneAtom.id) ctx
      (bug20ChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch
        physAvail slotsAvail m.mallocStackNeed) := by
  have h := bug20_chain_clone_unified_ok m.Heap m.Block srcBlock
    m.mallocStackNeed mallocPhysCost mallocSlotsCost mallocPhysCost
    mallocSlotsCost sretPtr srcPtr dq ch physAvail slotsAvail hcode hnoVen
    halloc hshim hmemcpy hmkClone
  have heq : protoChainCloneCostSpec m.Heap m.Block srcBlock
      (chainCost mallocPhysCost mallocPhysCost)
      (chainCost mallocSlotsCost mallocSlotsCost)
      sretPtr srcPtr dq ch physAvail slotsAvail m.mallocStackNeed 352 =
      bug20ChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch
        physAvail slotsAvail m.mallocStackNeed := by
    dsimp only [protoChainCloneCostSpec, bug20ChainCloneSpec]
    rw [b20_chainCost_std_phys, b20_chainCost_std_slots]
  exact heq ▸ h

end BugInjection.Proofs.Computational.Tier1a.Bug20Clone
