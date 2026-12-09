/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import GeneratedLean.VDec.ProtoChainCloneDecomp
import ProofLib.VDec
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims

/-! # `<session_structure::Chain as Clone>::clone` (`Protocol.SessionClone1`) — VDec `0-sorry` `AbiCallOk` contracts and `.FrameX16` / `.FrameX30` -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionClone1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsToUninit_zero
  sepExists_intro emp_sepConj
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustAllocSym rustNoAllocShimSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (unifiedRdlAllocSpec unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30 AllocIface)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolSessionSerializeCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn
  VecProtoMessageKeyOwn ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero
  vecU8ClonePhysCost vecU8CloneSlotsCost mkClonePhysCost mkCloneSlotsCost
  mkSliceClonePhysCost mkSliceCloneSlotsCost vecMkClonePhysCost vecMkCloneSlotsCost
  optChainKeyClonePhysCost optChainKeyCloneSlotsCost protoChainClonePhysCost protoChainCloneSlotsCost
  ProtoMessageKeyCloneBounded ProtoChainCloneBounded ClonedVecParts max_malloc_req_lt_pow63
  clonedVecParts_empty clonedVecParts_nonempty pack_clonedVecParts pack_rustVecU8Src
  memcpy_u8_pure memcpy_in_rt ClonedOptCkParts pack_clonedOptCkParts
  ClonedVecMkParts pack_clonedVecMkParts ze64_trunc32
)
open LibsignalBinary.Generated.Protocol (
  rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
)
open GeneratedLean.VDec.ProtoChainCloneDecomp (
  protoChainCloneMachCFG protoChainCloneHints protoChainCloneIR
  protoChainClone_decompiled protoChainClone_all64
)
open VDec.Lift (
  abiCallSpec calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi liftFnAtom_abi_sound_withMaxCalleeStack
)

attribute [local simp] unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30

abbrev protoChainCloneAtom :=
  rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
@[expose] def protoChainCloneSym : String :=
  "_RNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5clone"

@[expose] def vecU8Cost (f : Nat → Nat) (bs : List (BitVec 8)) : Nat := if bs.length = 0 then 0 else f bs.length
@[expose] def mkCost (f : Nat → Nat) (mk : ProtoMessageKeyData) : Nat :=
  vecU8Cost f mk.cipherKey + vecU8Cost f mk.macKey + vecU8Cost f mk.iv + vecU8Cost f mk.seed
@[expose] def mkSliceCost (f : Nat → Nat) : List ProtoMessageKeyData → Nat
  | [] => 0 | mk :: mks => mkCost f mk + mkSliceCost f mks
@[expose] def vecMkCost (outerF innerF : Nat → Nat) (mks : List ProtoMessageKeyData) : Nat :=
  if mks.length = 0 then 0 else outerF (104 * mks.length) + mkSliceCost innerF mks
@[expose] def optCkCost (f : Nat → Nat) : Option ProtoChainKeyData → Nat
  | none => 0 | some ck => vecU8Cost f ck.key
@[expose] def chainCost (outerF innerF : Nat → Nat) (ch : ProtoChainData) : Nat :=
  vecU8Cost outerF ch.senderRatchetKey + vecU8Cost outerF ch.senderRatchetKeyPrivate +
    optCkCost outerF ch.chainKey + vecMkCost outerF innerF ch.messageKeys

@[expose] def protoChainCloneCostSpec (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (chPhys chSlots : ProtoChainData → Nat) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail allocStackNeed : Nat) (chainStack : Nat := 208) : AbiSpec :=
  { stackNeed := chainStack + allocStackNeed
    pre := fun rb => ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧ ProtoChainCloneBounded ch ∧ chPhys ch ≤ physAvail ∧ chSlots ch ≤ slotsAvail⌝ ∗ ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail
    post := fun _ _ => ProtoChainOwn dstBlock sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap (physAvail - chPhys ch) (slotsAvail - chSlots ch) }
#derive_abi_frames protoChainCloneCostSpec

@[expose] def protoChainCloneSpec (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec :=
  { stackNeed := 208 + allocStackNeed
    pre := fun rb => ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧ ProtoChainCloneBounded ch ∧ protoChainClonePhysCost ch ≤ physAvail ∧ protoChainCloneSlotsCost ch ≤ slotsAvail⌝ ∗ ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail
    post := fun _ _ => ProtoChainOwn dstBlock sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap (physAvail - protoChainClonePhysCost ch) (slotsAvail - protoChainCloneSlotsCost ch) }
#derive_abi_frames protoChainCloneSpec

private theorem mkSliceCost_std_phys : ∀ mks, mkSliceCost mallocPhysCost mks = mkSliceClonePhysCost mks
  | [] => rfl | _ :: mks => congrArg (_ + ·) (mkSliceCost_std_phys mks)
private theorem mkSliceCost_std_slots : ∀ mks, mkSliceCost mallocSlotsCost mks = mkSliceCloneSlotsCost mks
  | [] => rfl | _ :: mks => congrArg (_ + ·) (mkSliceCost_std_slots mks)
private theorem chainCost_std_phys (ch : ProtoChainData) : chainCost mallocPhysCost mallocPhysCost ch = protoChainClonePhysCost ch := by
  dsimp only [chainCost, protoChainClonePhysCost, vecMkCost, vecMkClonePhysCost, optCkCost, optChainKeyClonePhysCost]
  cases ch.chainKey <;> simp [vecU8Cost, vecU8ClonePhysCost, mkSliceCost_std_phys]
private theorem chainCost_std_slots (ch : ProtoChainData) : chainCost mallocSlotsCost mallocSlotsCost ch = protoChainCloneSlotsCost ch := by
  dsimp only [chainCost, protoChainCloneSlotsCost, vecMkCost, vecMkCloneSlotsCost, optCkCost, optChainKeyCloneSlotsCost]
  cases ch.chainKey <;> simp [vecU8Cost, vecU8CloneSlotsCost, mkSliceCost_std_slots]

private theorem split_uninit_104 (p : BitVec 64) :
    ptsToUninit p 104 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗ ptsToUninit (p + 96#64) 4 ∗ ptsToUninit (p + 100#64) 4) := by
  rw [ptsToUninit_add (addr := p) (m := 16) (n := 88) (by decide), ptsToUninit_add (addr := p + 16#64) (m := 16) (n := 72) (by decide),
    ptsToUninit_add (addr := p + 16#64 + 16#64) (m := 16) (n := 56) (by decide), ptsToUninit_add (addr := p + 16#64 + 16#64 + 16#64) (m := 16) (n := 40) (by decide),
    ptsToUninit_add (addr := p + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 24) (by decide), ptsToUninit_add (addr := p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 8) (by decide),
    ptsToUninit_add (addr := p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 4) (n := 4) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_uninit_ab1 (p : BitVec 64) :
    ptsToUninit p 100 = (ptsToUninit p 52 ∗ ptsToUninit (p + 52#64) 8 ∗ ptsToUninit (p + 60#64) 40) := by
  rw [ptsToUninit_add (addr := p) (m := 52) (n := 48) (by decide), ptsToUninit_add (addr := p + 52#64) (m := 8) (n := 40) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_uninit_ab1_lo (p : BitVec 64) :
    ptsToUninit p 52 = (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 16 ∗ ptsToUninit (p + 20#64) 16 ∗ ptsToUninit (p + 36#64) 16) := by
  rw [ptsToUninit_add (addr := p) (m := 4) (n := 48) (by decide), ptsToUninit_add (addr := p + 4#64) (m := 16) (n := 32) (by decide),
    ptsToUninit_add (addr := p + 4#64 + 16#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split_uninit_ab1_hi (p : BitVec 64) :
    ptsToUninit (p + 60#64) 40 = (ptsToUninit (p + 60#64) 8 ∗ ptsToUninit (p + 68#64) 8 ∗ ptsToUninit (p + 76#64) 8 ∗ ptsToUninit (p + 84#64) 4 ∗ ptsToUninit (p + 88#64) 4 ∗ ptsToUninit (p + 92#64) 8) := by
  rw [ptsToUninit_add (addr := p + 60#64) (m := 8) (n := 32) (by decide), ptsToUninit_add (addr := p + 60#64 + 8#64) (m := 8) (n := 24) (by decide),
    ptsToUninit_add (addr := p + 60#64 + 8#64 + 8#64) (m := 8) (n := 16) (by decide), ptsToUninit_add (addr := p + 60#64 + 8#64 + 8#64 + 8#64) (m := 4) (n := 12) (by decide),
    ptsToUninit_add (addr := p + 60#64 + 8#64 + 8#64 + 8#64 + 4#64) (m := 4) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_pair64_split (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) = (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) :=
  ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
private theorem forget_u64 (p a : BitVec 64) : ptsToU64 p .full a ⊢ |==> ptsToUninit p 8 :=
  (show (leBytes64 a).length = 8 by simp) ▸ AtomSep.ptsTo_uninit_of_full p _
private theorem forget_u32 (p : BitVec 64) (a : BitVec 32) : ptsToU32 p .full a ⊢ |==> ptsToUninit p 4 :=
  (show (leBytes32 a).length = 4 by simp) ▸ AtomSep.ptsTo_uninit_of_full p _

private theorem addPState_eq_zero_of_lt63 {n : Nat} (h : n < 2 ^ 63) :
    ((AtomSep.addPState (BitVec.ofNat 64 n) 1#64).z) = false := by
  have h1 := AtomSep.AddWithCarry_add_fst (BitVec.ofNat 64 n) 1#64
  have h2 := ofNat64_add_one_ne_zero h
  dsimp only [AtomSep.addPState, AtomSep.AddWithCarry] at h1 ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢; rw [h1]; exact h2

private theorem mul_104_bv_ir {n : Nat} (h : 104 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * BitVec.zeroExtend 64 104#32 = BitVec.ofNat 64 (104 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, ofNat64_toNat (by omega), show (BitVec.zeroExtend 64 104#32).toNat = 104 from rfl,
    Nat.mod_eq_of_lt (by omega), ofNat64_toNat h]; omega

private theorem alloc_u8_pure_ir (fP fS : Nat → Nat) {n pa sa : Nat}
    (hpos : 1 ≤ n) (hmax : n ≤ MAX_MALLOC_REQ) (hpa : fP n ≤ pa) (hsa : fS n ≤ sa) :
    1 ≤ (BitVec.ofNat 64 n).toNat ∧ (BitVec.ofNat 64 n).toNat ≤ MAX_MALLOC_REQ ∧
    (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧ (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.ofNat 64 n).toNat ∧
    fP (BitVec.ofNat 64 n).toNat ≤ pa ∧ fS (BitVec.ofNat 64 n).toNat ≤ sa := by
  have hlt := max_malloc_req_lt_pow63; rw [ofNat64_toNat (by omega)]; exact ⟨hpos, hmax, by decide, hpos, hpa, hsa⟩

/-! ## VDec Proof of `<session_structure::Chain as Clone>::clone` -/

set_option maxHeartbeats 800000 in
theorem proto_chain_clone_unified_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block srcBlock : BitVec 64 → Nat → SepProp) (allocStackNeed : Nat)
    (outerPhys outerSlots innerPhys innerSlots : Nat → Nat)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionSerializeCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hallocOuter : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ outerPhys outerSlots pa sa allocStackNeed))
    (hallocInner : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ innerPhys innerSlots pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx
      (protoChainCloneCostSpec heap block srcBlock (chainCost outerPhys innerPhys) (chainCost outerSlots innerSlots) sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded protoChainCloneAtom pl := Entails.trans hctx (by unfold ProtocolSessionSerializeCtx; sep_cancel)
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hlt63 := max_malloc_req_lt_pow63
  let spec0 := protoChainCloneCostSpec heap block srcBlock (chainCost outerPhys innerPhys) (chainCost outerSlots innerSlots) sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed
  let callees := calleeEnvOfList pl protoChainCloneMachCFG.symSigs
    [ fun s => (∃ pa sa, s = abiCallSpec 2 1 (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ outerPhys outerSlots pa sa allocStackNeed)) ∨
        (∃ pa sa, s = abiCallSpec 2 1 (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ innerPhys innerSlots pa sa allocStackNeed)),
      fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
      fun s => ∃ bs, s = abiCallSpec 3 1 (memcpyUninitSpec dq bs) ]
  refine liftFnAtom_abi_sound_withMaxCalleeStack protoChainCloneAtom protoChainCloneMachCFG protoChainCloneHints protoChainCloneIR
    callees spec0 2 1 allocStackNeed hcode protoChainClone_decompiled protoChainClone_all64
    rfl rfl rfl (hstack := rfl) ⟨fun _ => rfl, fun _ _ => rfl⟩
    (calleeAbiEnv_ofList fun i _ h => match i with
      | 0 => by
          cases h; exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers protoChainCloneAtom.id r.offset) fun _ hor => by
            rcases hor with ⟨pa, sa, hs⟩ | ⟨pa, sa, hs⟩
            · exact ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.le_refl _, hallocOuter pa sa⟩
            · exact ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.le_refl _, hallocInner pa sa⟩
      | 1 => by cases h; exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers protoChainCloneAtom.id r.offset) fun _ hs => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.zero_le _, hshim⟩
      | 2 => by cases h; exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers protoChainCloneAtom.id r.offset) fun _ ⟨bs, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.zero_le _, memcpy_in_rt dq bs hpl hrt⟩
      | _ + 3 => by cases h) ?_
  intro ab args
  rcases hpack : VDec.Lift.packArgsAux {} 0 2 args with _ | rb0
  · change VDec.IR.IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsAux {} 0 2 args) ⌜False⌝ _ ∗ _) _
    rw [hpack]; dsimp only [Option.elim]; ir_pure_left h; exact h.elim
  rcases args with _ | ⟨v0, r0⟩; · simp [VDec.Lift.packArgsAux] at hpack
  cases v0 <;> try simp [VDec.Lift.packArgsAux] at hpack
  rcases r0 with _ | ⟨v1, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
  cases v1 <;> try simp [VDec.Lift.packArgsAux] at hpack
  rcases r1 with _ | _ <;> try simp [VDec.Lift.packArgsAux] at hpack
  rename_i x0Val x1Val
  change VDec.IR.IRReaches _ _ _ _ _ _ (spec0.pre { x0 := x0Val, x1 := x1Val } ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 1) 100 ∗ emp) _
  let post := fun rv : List VDec.IR.Val => (abiCallSpec 2 1 spec0).post [.i64 x0Val, .i64 x1Val] rv ∗ VDec.IR.allocasUninit ab protoChainCloneIR.allocas 0
  let tPost := VDec.Lift.abiCallPost spec0 [.i64 x0Val, .i64 x1Val] 1
  change VDec.IR.IRReaches protoChainCloneIR callees ab post 0 [.i64 x0Val, .i64 x1Val] _ tPost
  dsimp only [spec0, protoChainCloneCostSpec]
  ir_pure_left ⟨hx0, hx1, hsret104, ⟨hsrkMax, hsrkPrivMax, hckMax, hmks104Max, hmksAll⟩, hpa0, hsa0⟩
  subst x0Val x1Val
  dsimp only [chainCost] at hpa0 hsa0
  let pa1 := physAvail - vecU8Cost outerPhys ch.senderRatchetKey; let sa1 := slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey
  let pa2 := pa1 - vecU8Cost outerPhys ch.senderRatchetKeyPrivate; let sa2 := sa1 - vecU8Cost outerSlots ch.senderRatchetKeyPrivate
  let pa3 := pa2 - optCkCost outerPhys ch.chainKey; let sa3 := sa2 - optCkCost outerSlots ch.chainKey
  let paFin := physAvail - (vecU8Cost outerPhys ch.senderRatchetKey + vecU8Cost outerPhys ch.senderRatchetKeyPrivate + optCkCost outerPhys ch.chainKey + vecMkCost outerPhys innerPhys ch.messageKeys)
  let saFin := slotsAvail - (vecU8Cost outerSlots ch.senderRatchetKey + vecU8Cost outerSlots ch.senderRatchetKeyPrivate + optCkCost outerSlots ch.chainKey + vecMkCost outerSlots innerSlots ch.messageKeys)
  dsimp only [ProtoChainOwn, RustVecU8Own, VecProtoMessageKeyOwn]
  ir_pure_left hsrc104
  ir_exists c1; ir_exists b1; ir_pure_left ⟨hs1_24, hle1, hc1_63, hne1, hbnd1⟩
  ir_exists c2; ir_exists b2; ir_pure_left ⟨hs2_24, hle2, hc2_63, hne2, hbnd2⟩
  ir_exists c3; ir_exists b3; ir_pure_left ⟨hs3_24, hle3, hc3_63, h104_3, hne3, hal3, hbnd3⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  let Src12 : SepProp :=
    ptsToU64 srcPtr dq (BitVec.ofNat 64 c1) ∗ ptsToU64 (srcPtr + 8#64) dq b1 ∗ ptsToU64 (srcPtr + 16#64) dq (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
    (if c1 = 0 then emp else ptsTo b1 dq ch.senderRatchetKey ∗ if dq = .full then ptsToUninit (b1 + BitVec.ofNat 64 ch.senderRatchetKey.length) (c1 - ch.senderRatchetKey.length) ∗ srcBlock b1 c1 else emp) ∗
    ptsToU64 (srcPtr + 24#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 (srcPtr + 32#64) dq b2 ∗ ptsToU64 (srcPtr + 40#64) dq (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
    (if c2 = 0 then emp else ptsTo b2 dq ch.senderRatchetKeyPrivate ∗ if dq = .full then ptsToUninit (b2 + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (c2 - ch.senderRatchetKeyPrivate.length) ∗ srcBlock b2 c2 else emp)
  let SrcAll : SepProp :=
    Src12 ∗ ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗ ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
    (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗ if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ∗
    OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey
  have hpackSrc : SrcAll ⊢ ProtoChainOwn srcBlock srcPtr dq ch := by
    dsimp only [SrcAll, Src12, ProtoChainOwn]; rw [pure_eq_emp hsrc104, emp_sepConj]
    have p1 := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr) (bufPtr := b1) (dq := dq) (cap := c1) (bs := ch.senderRatchetKey) ⟨hs1_24, hle1, hc1_63, hne1, hbnd1⟩
    have p2 := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 24#64) (bufPtr := b2) (dq := dq) (cap := c2) (bs := ch.senderRatchetKeyPrivate) ⟨hs2_24, hle2, hc2_63, hne2, hbnd2⟩
    have p3 : (ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗ ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗ if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗ if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ⊢ VecProtoMessageKeyOwn srcBlock (srcPtr + 48#64) dq ch.messageKeys := by
      dsimp only [VecProtoMessageKeyOwn]; refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) c3); refine Entails.trans ?_ (sepExists_intro _ b3)
      rw [pure_eq_emp ⟨hs3_24, hle3, hc3_63, h104_3, hne3, hal3, hbnd3⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at p1 p2; sep_rw [p1, p2, p3]; sep_perm
  have hblk33 : ∀ (o1 o2 oCk wCap wIdx oMks x0d : BitVec 64),
      VDec.IR.IRReaches protoChainCloneIR callees ab post 33
        [.i64 sretPtr, .i64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .i64 o1, .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .i64 o2, .i64 oCk, .i64 wCap, .i64 wIdx, .i64 oMks, .i64 x0d]
        (ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 1) 52 ∗ ptsToU64 (ab 1 + 52#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗ ptsToUninit (ab 1 + 60#64) 40 ∗
         ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗ ClonedOptCkParts block wCap oCk (wIdx.truncate 32) ch.chainKey ∗
         ClonedVecMkParts block oMks ch.messageKeys ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap paFin saFin) (tailPost := tPost) := by
    intro o1 o2 oCk wCap wIdx oMks x0d
    ir_sep_apply (Entails.of_eq (split_uninit_104 sretPtr)); ir_materialize_uninit (sretPtr + 100#64) pad4 hpad4
    ir_enter; simp only [BitVec.add_assoc, BitVec.reduceAdd]; repeat ir_step_mem
    ir_sep_rw [forget_u64 (ab 1 + 52#64) (BitVec.ofNat 64 ch.messageKeys.length)]
    ir_sep_apply (Entails.of_eq (split_uninit_ab1 (ab 1)).symm)
    simp only [BitVec.add_assoc]
    have hp1 := pack_clonedVecParts (block := block) (hdrPtr := sretPtr) (outBuf := o1) (bs := ch.senderRatchetKey) (by omega)
    have hp2 := pack_clonedVecParts (block := block) (hdrPtr := sretPtr + 24#64) (outBuf := o2) (bs := ch.senderRatchetKeyPrivate) (by bv_omega)
    have hp3 := pack_clonedVecMkParts (block := block) (hdrPtr := sretPtr + 48#64) (outBuf := oMks) (mks := ch.messageKeys) (by bv_omega)
    have hp4 := pack_clonedOptCkParts (block := block) (hdrPtr := sretPtr + 72#64) (wCap := wCap) (wBuf := oCk) (wIdx := wIdx.truncate 32) (pad := pad4) (opt := ch.chainKey) (by bv_omega) hpad4
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp1 hp2 hp3 hp4; ir_sep_apply hp1; ir_sep_apply hp2; ir_sep_apply hp3; ir_sep_apply hp4
    have hpackOut : (RustVecU8Own block sretPtr .full ch.senderRatchetKey ∗ RustVecU8Own block (sretPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗ VecProtoMessageKeyOwn block (sretPtr + 48#64) .full ch.messageKeys ∗ OptProtoChainKeyOwn block (sretPtr + 72#64) .full ch.chainKey) ⊢ ProtoChainOwn block sretPtr .full ch := by
      dsimp only [ProtoChainOwn]; rw [pure_eq_emp hsret104, emp_sepConj]; sep_perm
    ir_sep_apply hpackOut
    ir_steps
    dsimp only [post, abiCallSpec, VDec.Lift.abiCallPost, spec0, protoChainCloneCostSpec, chainCost, VDec.IR.allocasUninit, protoChainCloneIR]
    change _ ⊢ (ProtoChainOwn block sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap paFin saFin) ∗ (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 1) 100 ∗ emp)
    sep_cancel
  have hblk_mks : ∀ (o1 o2 oCk wCap wIdx x0d : BitVec 64),
      VDec.IR.IRReaches protoChainCloneIR callees ab post (if ch.messageKeys.length = 0 then 32 else 12)
        (if ch.messageKeys.length = 0 then [.i64 sretPtr, .i64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .i64 o1, .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .i64 o2, .i64 oCk, .i64 wCap, .i64 wIdx, .i64 x0d]
         else [.i64 srcPtr, .i64 oCk, .i64 wIdx, .i64 wCap, .i64 o2, .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .i64 o1, .i64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .i64 sretPtr, .i64 (BitVec.ofNat 64 ch.messageKeys.length)])
        (ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 1) 52 ∗ ptsToU64 (ab 1 + 52#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗ ptsToUninit (ab 1 + 60#64) 40 ∗
         ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗ ClonedOptCkParts block wCap oCk (wIdx.truncate 32) ch.chainKey ∗ SrcAll ∗ heap pa3 sa3) (tailPost := tPost) := by
    intro o1 o2 oCk wCap wIdx x0d
    by_cases hm0 : ch.messageKeys.length = 0
    · simp only [hm0, ↓reduceIte]; have hmnil : ch.messageKeys = [] := List.eq_nil_of_length_eq_zero hm0
      ir_enter
      have hpf : paFin = pa3 := by dsimp only [paFin, pa3, pa2, pa1, vecMkCost]; simp only [hm0, ↓reduceIte]; omega
      have hsf : saFin = sa3 := by dsimp only [saFin, sa3, sa2, sa1, vecMkCost]; simp only [hm0, ↓reduceIte]; omega
      have hcm : emp ⊢ ClonedVecMkParts block 8#64 ch.messageKeys := by
        rw [hmnil]; dsimp only [ClonedVecMkParts]; rw [pure_eq_emp ⟨by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]; simp only [List.length_nil, ↓reduceIte]; exact Entails.rfl
      ir_sep_apply hpackSrc
      rw [show (BitVec.zeroExtend 64 8#32 : BitVec 64) = 8#64 from rfl]
      refine (hblk33 o1 o2 oCk wCap wIdx 8#64 x0d).conseq ?_
      rw [hpf, hsf, ← emp_sepConj (heap pa3 sa3)]; sep_rw [hcm]; simp only [hm0]; sep_perm
    · simp only [hm0, ↓reduceIte]; have hc3_ne : c3 ≠ 0 := by omega
      ir_sep_apply (Entails.of_eq (split_uninit_ab1_lo (ab 1))); ir_sep_apply (Entails.of_eq (split_uninit_ab1_hi (ab 1)))
      dsimp only [SrcAll]; simp only [hc3_ne, ↓reduceIte]
      ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
      · ir_steps; ir_call (abiCallSpec 2 1 (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ outerPhys outerSlots pa3 sa3 allocStackNeed))
        · let outMksBuf := r0; rw [mul_104_bv_ir (by omega), ofNat64_toNat (by omega)]
          ir_pure_left ⟨homNe, homAl16, _, homBnd⟩; simp only [BitVec.add_assoc]; ir_steps
          ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact homNe hoom
          ir_enter; simp only [BitVec.add_assoc, BitVec.reduceAdd]; ir_steps; rw [mul_104_bv_ir (by omega)]
          have homAl8 : outMksBuf.toNat % 8 = 0 := by dsimp only [outMksBuf]; omega
          let Spill : SepProp :=
            ptsToUninit sretPtr 104 ∗ ptsToU64 (ab 0) .full oCk ∗ ptsToU32 (ab 1) .full (wIdx.truncate 32) ∗
            ptsToU64 (ab 1 + 4#64) .full wCap ∗ ptsToU64 (ab 1 + 12#64) .full o2 ∗
            ptsToU64 (ab 1 + 20#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗ ptsToU64 (ab 1 + 28#64) .full o1 ∗
            ptsToU64 (ab 1 + 36#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗ ptsToU64 (ab 1 + 44#64) .full sretPtr ∗
            ptsToU64 (ab 1 + 52#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗ ptsToUninit (ab 1 + 84#64) 4 ∗
            ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗
            ClonedOptCkParts block wCap oCk (wIdx.truncate 32) ch.chainKey ∗ block outMksBuf (104 * ch.messageKeys.length) ∗
            Src12 ∗ ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗
            ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗
            (if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ∗
            OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey
          let LoopHdr : SepProp := ptsToU64 (ab 1 + 60#64) .full outMksBuf ∗ ptsToU64 (ab 1 + 68#64) .full (BitVec.ofNat 64 (104 * ch.messageKeys.length))
          have hblk30 : ∀ x0e : BitVec 64, VDec.IR.IRReaches protoChainCloneIR callees ab post 30 [.i64 outMksBuf, .i64 x0e]
              (LoopHdr ∗ ptsToUninit (ab 1 + 76#64) 8 ∗ ptsToUninit (ab 1 + 88#64) 4 ∗ ptsToUninit (ab 1 + 92#64) 8 ∗
               ProtoMessageKeySliceOwn block outMksBuf .full ch.messageKeys ∗ ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗ heap paFin saFin ∗ Spill) (tailPost := tPost) := by
            intro x0e; dsimp only [LoopHdr, Spill]; ir_enter; ir_steps
            ir_sep_rw [forget_u64 (ab 0) oCk, forget_u32 (ab 1) (wIdx.truncate 32), forget_u64 (ab 1 + 4#64) wCap, forget_u64 (ab 1 + 12#64) o2,
              forget_u64 (ab 1 + 20#64) (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), forget_u64 (ab 1 + 28#64) o1,
              forget_u64 (ab 1 + 36#64) (BitVec.ofNat 64 ch.senderRatchetKey.length), forget_u64 (ab 1 + 44#64) sretPtr,
              forget_u64 (ab 1 + 60#64) outMksBuf, forget_u64 (ab 1 + 68#64) (BitVec.ofNat 64 (104 * ch.messageKeys.length))]
            have hm8 : ∀ q, (ptsToUninit q 8 ∗ ptsToUninit (q + 8#64) 8) = ptsToUninit q 16 := fun q => (ptsToUninit_add (addr := q) (m := 8) (n := 8) (by decide)).symm
            ir_sep_apply (Entails.of_eq (hm8 (ab 1 + 4#64))); ir_sep_apply (Entails.of_eq (hm8 (ab 1 + 20#64))); ir_sep_apply (Entails.of_eq (hm8 (ab 1 + 36#64)))
            ir_sep_apply (Entails.of_eq (split_uninit_ab1_lo (ab 1)).symm); ir_sep_apply (Entails.of_eq (split_uninit_ab1_hi (ab 1)).symm)
            have hcm : (ProtoMessageKeySliceOwn block outMksBuf .full ch.messageKeys ∗ block outMksBuf (104 * ch.messageKeys.length)) ⊢ ClonedVecMkParts block outMksBuf ch.messageKeys := by
              dsimp only [ClonedVecMkParts]; rw [pure_eq_emp ⟨by omega, by omega, homNe, homAl8, homBnd⟩, emp_sepConj]; simp only [hm0, ↓reduceIte]; exact Entails.rfl
            have hsrc_re : (Src12 ∗ ptsToU64 (srcPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcPtr + 56#64) dq b3 ∗ ptsToU64 (srcPtr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗ ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗ (if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ∗ OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq ch.chainKey) ⊢ ProtoChainOwn srcBlock srcPtr dq ch := by
              refine Entails.trans ?_ hpackSrc; dsimp only [SrcAll]; simp only [hc3_ne, ↓reduceIte]; sep_perm
            ir_sep_apply hcm; ir_sep_apply hsrc_re
            refine (hblk33 o1 o2 oCk wCap (BitVec.zeroExtend 64 (wIdx.truncate 32)) outMksBuf x0e).conseq ?_; rw [ze64_trunc32]; sep_perm
          have hloop : ∀ (rem : List ProtoMessageKeyData) (done paL saL : Nat) (x0L : BitVec 64) (Frame : SepProp),
              done + rem.length = ch.messageKeys.length → (∀ mk ∈ rem, ProtoMessageKeyCloneBounded mk) →
              mkSliceCost innerPhys rem ≤ paL → mkSliceCost innerSlots rem ≤ saL →
              paL - mkSliceCost innerPhys rem = paFin → saL - mkSliceCost innerSlots rem = saFin →
              (∀ x0e, VDec.IR.IRReaches protoChainCloneIR callees ab post 30 [.i64 outMksBuf, .i64 x0e]
                (LoopHdr ∗ ptsToUninit (ab 1 + 76#64) 8 ∗ ptsToUninit (ab 1 + 88#64) 4 ∗ ptsToUninit (ab 1 + 92#64) 8 ∗
                 ProtoMessageKeySliceOwn block (outMksBuf + BitVec.ofNat 64 (104 * done)) .full rem ∗ ProtoMessageKeySliceOwn srcBlock (b3 + BitVec.ofNat 64 (104 * done)) dq rem ∗ heap paFin saFin ∗ Frame) (tailPost := tPost)) →
              VDec.IR.IRReaches protoChainCloneIR callees ab post 16
                [.i64 (BitVec.ofNat 64 (104 * done)), .i64 outMksBuf, .i64 (b3 + BitVec.ofNat 64 (104 * done)), .i64 x0L, .i64 (BitVec.ofNat 64 rem.length)]
                (LoopHdr ∗ ptsToUninit (ab 1 + 76#64) 8 ∗ ptsToUninit (ab 1 + 88#64) 4 ∗ ptsToUninit (ab 1 + 92#64) 8 ∗
                 ptsToUninit (outMksBuf + BitVec.ofNat 64 (104 * done)) (104 * rem.length) ∗ ProtoMessageKeySliceOwn srcBlock (b3 + BitVec.ofNat 64 (104 * done)) dq rem ∗ heap paL saL ∗ Frame) (tailPost := tPost) := by
            intro rem; induction rem with
            | nil =>
              intro done paL saL x0L Frame hsum _ _ _ hpF hsF hcont
              simp only [List.length_nil, Nat.add_zero, Nat.mul_zero, mkSliceCost, Nat.sub_zero, ProtoMessageKeySliceOwn, ptsToUninit_zero] at hsum hpF hsF hcont ⊢
              subst hpF hsF; dsimp only [LoopHdr]; ir_enter; simp only [BitVec.add_assoc, BitVec.reduceAdd]; ir_steps
              ir_branch heq; · exact (hcont x0L).conseq (by dsimp only [LoopHdr]; sep_perm)
              · exfalso; rw [hsum] at heq; simp at heq
            | cons mk tl ih =>
              intro done paL saL x0L Frame hsum hmkBnd hpaL hsaL hpF hsF hcont
              have ⟨hmcMax, hmmMax, hmiMax, hmsMax⟩ := hmkBnd mk List.mem_cons_self
              have htlBnd : ∀ m ∈ tl, ProtoMessageKeyCloneBounded m := fun m hm => hmkBnd m (List.mem_cons_of_mem _ hm)
              dsimp only [mkSliceCost, mkCost] at hpaL hsaL hpF hsF
              let paM1 := paL - vecU8Cost innerPhys mk.cipherKey; let saM1 := saL - vecU8Cost innerSlots mk.cipherKey
              let paM2 := paM1 - vecU8Cost innerPhys mk.macKey; let saM2 := saM1 - vecU8Cost innerSlots mk.macKey
              let paM3 := paM2 - vecU8Cost innerPhys mk.iv; let saM3 := saM2 - vecU8Cost innerSlots mk.iv
              let paM4 := paM3 - vecU8Cost innerPhys mk.seed; let saM4 := saM3 - vecU8Cost innerSlots mk.seed
              have hstep_off : ∀ p : BitVec 64, (p + BitVec.ofNat 64 (104 * done)) + 104#64 = p + BitVec.ofNat 64 (104 * (done + 1)) := by
                intro p; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add, Nat.add_comm]
              let srcElem := b3 + BitVec.ofNat 64 (104 * done); let outElem := outMksBuf + BitVec.ofNat 64 (104 * done)
              have houtElem104 : outElem.toNat + 104 ≤ 2 ^ 64 := by
                dsimp only [outElem, outMksBuf]; rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by simp at hsum; omega)]; simp at hsum; omega
              have hsplit_out : ptsToUninit outElem (104 * (mk :: tl).length) = (ptsToUninit outElem 104 ∗ ptsToUninit (outMksBuf + BitVec.ofNat 64 (104 * (done + 1))) (104 * tl.length)) := by
                rw [show 104 * (mk :: tl).length = 104 + 104 * tl.length by simp [Nat.mul_add, Nat.add_comm], ptsToUninit_add (by simp at hsum; omega), hstep_off]
              dsimp only [LoopHdr]; ir_enter; simp only [BitVec.add_assoc, BitVec.reduceAdd]; ir_steps
              ir_branch heq
              · exfalso; simp only [beq_iff_eq] at heq; have := congrArg BitVec.toNat heq; rw [ofNat64_toNat (by omega), ofNat64_toNat (by simp at hsum; omega)] at this; simp at hsum; omega
              dsimp only [ProtoMessageKeySliceOwn, ProtoMessageKeyOwn, RustVecU8Own]
              ir_exists mkPad4; ir_pure_left ⟨hmk104, hmkPad4⟩
              ir_exists cc; ir_exists bc; ir_pure_left ⟨hsc24, hlec, hcc63, hnec, hbndc⟩
              ir_exists cm; ir_exists bm; ir_pure_left ⟨hsm24, hlem, hcm63, hnem, hbndm⟩
              ir_exists ci; ir_exists bi; ir_pure_left ⟨hsi24, hlei, hci63, hnei, hbndi⟩
              ir_exists cs; ir_exists bs; ir_pure_left ⟨hss24, hles, hcs63, hnes, hbnds⟩
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              let SrcMk : SepProp :=
                ptsToU64 srcElem dq (BitVec.ofNat 64 cc) ∗ ptsToU64 (srcElem + 8#64) dq bc ∗ ptsToU64 (srcElem + 16#64) dq (BitVec.ofNat 64 mk.cipherKey.length) ∗ (if cc = 0 then emp else ptsTo bc dq mk.cipherKey ∗ if dq = .full then ptsToUninit (bc + BitVec.ofNat 64 mk.cipherKey.length) (cc - mk.cipherKey.length) ∗ srcBlock bc cc else emp) ∗
                ptsToU64 (srcElem + 24#64) dq (BitVec.ofNat 64 cm) ∗ ptsToU64 (srcElem + 32#64) dq bm ∗ ptsToU64 (srcElem + 40#64) dq (BitVec.ofNat 64 mk.macKey.length) ∗ (if cm = 0 then emp else ptsTo bm dq mk.macKey ∗ if dq = .full then ptsToUninit (bm + BitVec.ofNat 64 mk.macKey.length) (cm - mk.macKey.length) ∗ srcBlock bm cm else emp) ∗
                ptsToU64 (srcElem + 48#64) dq (BitVec.ofNat 64 ci) ∗ ptsToU64 (srcElem + 56#64) dq bi ∗ ptsToU64 (srcElem + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗ (if ci = 0 then emp else ptsTo bi dq mk.iv ∗ if dq = .full then ptsToUninit (bi + BitVec.ofNat 64 mk.iv.length) (ci - mk.iv.length) ∗ srcBlock bi ci else emp) ∗
                ptsToU64 (srcElem + 72#64) dq (BitVec.ofNat 64 cs) ∗ ptsToU64 (srcElem + 80#64) dq bs ∗ ptsToU64 (srcElem + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗ (if cs = 0 then emp else ptsTo bs dq mk.seed ∗ if dq = .full then ptsToUninit (bs + BitVec.ofNat 64 mk.seed.length) (cs - mk.seed.length) ∗ srcBlock bs cs else emp) ∗
                ptsToU32 (srcElem + 96#64) dq mk.index ∗ ptsTo (srcElem + 100#64) dq mkPad4
              have hpackMk : SrcMk ⊢ ProtoMessageKeyOwn srcBlock srcElem dq mk := by
                dsimp only [SrcMk, ProtoMessageKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ mkPad4)
                rw [pure_eq_emp ⟨hmk104, hmkPad4⟩, emp_sepConj]
                have p1 := pack_rustVecU8Src (block := srcBlock) (ptr := srcElem) (bufPtr := bc) (dq := dq) (cap := cc) (bs := mk.cipherKey) ⟨hsc24, hlec, hcc63, hnec, hbndc⟩
                have p2 := pack_rustVecU8Src (block := srcBlock) (ptr := srcElem + 24#64) (bufPtr := bm) (dq := dq) (cap := cm) (bs := mk.macKey) ⟨hsm24, hlem, hcm63, hnem, hbndm⟩
                have p3 := pack_rustVecU8Src (block := srcBlock) (ptr := srcElem + 48#64) (bufPtr := bi) (dq := dq) (cap := ci) (bs := mk.iv) ⟨hsi24, hlei, hci63, hnei, hbndi⟩
                have p4 := pack_rustVecU8Src (block := srcBlock) (ptr := srcElem + 72#64) (bufPtr := bs) (dq := dq) (cap := cs) (bs := mk.seed) ⟨hss24, hles, hcs63, hnes, hbnds⟩
                simp only [BitVec.add_assoc, BitVec.reduceAdd] at p1 p2 p3 p4
                sep_rw [p1, p2, p3, p4]; sep_perm
              let MkCtx (oC : BitVec 64) : SepProp :=
                LoopHdr ∗ ptsToU64 (ab 1 + 76#64) .full (BitVec.ofNat 64 mk.cipherKey.length) ∗ ptsToU32 (ab 1 + 88#64) .full mk.index ∗ ptsToU64 (ab 1 + 92#64) .full oC ∗
                ptsToUninit outElem (104 * (mk :: tl).length) ∗ ClonedVecParts block oC mk.cipherKey ∗ SrcMk ∗ ProtoMessageKeySliceOwn srcBlock (srcElem + 104#64) dq tl ∗ Frame
              have hblk15 : ∀ oC oM oI oS x0_15, VDec.IR.IRReaches protoChainCloneIR callees ab post 15
                  [.i64 outMksBuf, .i64 (BitVec.ofNat 64 (104 * done)), .i64 (BitVec.ofNat 64 (mk :: tl).length), .i64 srcElem, .i64 (BitVec.ofNat 64 mk.macKey.length), .i64 oM, .i64 (BitVec.ofNat 64 mk.iv.length), .i64 oI, .i64 (BitVec.ofNat 64 mk.seed.length), .i64 oS, .i64 x0_15]
                  (MkCtx oC ∗ ClonedVecParts block oM mk.macKey ∗ ClonedVecParts block oI mk.iv ∗ ClonedVecParts block oS mk.seed ∗ heap paM4 saM4) (tailPost := tPost) := by
                intro oC oM oI oS x0_15; dsimp only [MkCtx]
                ir_sep_apply (Entails.of_eq hsplit_out); ir_sep_apply (Entails.of_eq (split_uninit_104 outElem)); ir_materialize_uninit (outElem + 100#64) outPad4 houtPad4
                ir_enter; simp only [BitVec.add_assoc, BitVec.reduceAdd]; repeat ir_step_mem
                ir_sep_rw [forget_u64 (ab 1 + 76#64) (BitVec.ofNat 64 mk.cipherKey.length), forget_u32 (ab 1 + 88#64) mk.index, forget_u64 (ab 1 + 92#64) oC]
                simp only [BitVec.add_assoc]
                have hc1 := pack_clonedVecParts (block := block) (hdrPtr := outElem) (outBuf := oC) (bs := mk.cipherKey) (by omega)
                have hc2 := pack_clonedVecParts (block := block) (hdrPtr := outElem + 24#64) (outBuf := oM) (bs := mk.macKey) (by bv_omega)
                have hc3 := pack_clonedVecParts (block := block) (hdrPtr := outElem + 48#64) (outBuf := oI) (bs := mk.iv) (by bv_omega)
                have hc4 := pack_clonedVecParts (block := block) (hdrPtr := outElem + 72#64) (outBuf := oS) (bs := mk.seed) (by bv_omega)
                simp only [BitVec.add_assoc, BitVec.reduceAdd] at hc1 hc2 hc3 hc4; ir_sep_apply hc1; ir_sep_apply hc2; ir_sep_apply hc3; ir_sep_apply hc4
                have hmk_out : (RustVecU8Own block outElem .full mk.cipherKey ∗ RustVecU8Own block (outElem + 24#64) .full mk.macKey ∗ RustVecU8Own block (outElem + 48#64) .full mk.iv ∗ RustVecU8Own block (outElem + 72#64) .full mk.seed ∗ ptsToU32 (outElem + 96#64) .full mk.index ∗ ptsTo (outElem + 100#64) .full outPad4) ⊢ ProtoMessageKeyOwn block outElem .full mk := by
                  dsimp only [ProtoMessageKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ outPad4)
                  rw [pure_eq_emp ⟨houtElem104, houtPad4⟩, emp_sepConj]; sep_perm
                ir_sep_apply hmk_out; ir_sep_apply hpackMk; ir_steps
                have hlen_lt : (mk :: tl).length < 2 ^ 64 := by simp only [List.length_cons] at hsum ⊢; omega
                have htl_lt : tl.length < 2 ^ 64 := by simp only [List.length_cons] at hsum ⊢; omega
                have hsub1 : BitVec.ofNat 64 (mk :: tl).length - 1#64 = BitVec.ofNat 64 tl.length := by
                  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ofNat64_toNat hlen_lt]; simp), ofNat64_toNat hlen_lt, ofNat64_toNat htl_lt]; simp
                rw [hsub1]; cases htl : tl with
                | nil =>
                  subst htl; ir_branch hdone; swap; · exfalso; revert hdone; decide
                  have hpM4 : paM4 = paFin := by simp [paM4, paM3, paM2, paM1, mkSliceCost] at hpF ⊢; omega
                  have hsM4 : saM4 = saFin := by simp [saM4, saM3, saM2, saM1, mkSliceCost] at hsF ⊢; omega
                  refine (hcont x0_15).conseq ?_; dsimp only [ProtoMessageKeySliceOwn, outElem, srcElem]; rw [hpM4, hsM4]; simp only [List.length_nil, Nat.mul_zero, ptsToUninit_zero]; sep_perm
                | cons mk2 tl2 =>
                  ir_branch hdone; · exfalso; rw [ofNat64_eq_zero_iff (by rw [← htl]; exact htl_lt)] at hdone; simp at hdone
                  rw [← htl]; have hdone_add : BitVec.ofNat 64 (104 * done) + 104#64 = BitVec.ofNat 64 (104 * (done + 1)) := by apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add, Nat.add_comm]
                  rw [hdone_add, hstep_off b3]
                  refine (ih (done + 1) paM4 saM4 x0_15 (ProtoMessageKeyOwn block outElem .full mk ∗ ProtoMessageKeyOwn srcBlock srcElem dq mk ∗ Frame) (by simp at hsum; omega) htlBnd (by dsimp only [paM4, paM3, paM2, paM1]; omega) (by dsimp only [saM4, saM3, saM2, saM1]; omega) (by dsimp only [paM4, paM3, paM2, paM1]; omega) (by dsimp only [saM4, saM3, saM2, saM1]; omega) (fun x0e => (hcont x0e).conseq (by dsimp only [ProtoMessageKeySliceOwn, outElem, srcElem]; rw [hstep_off outMksBuf, hstep_off b3]; sep_perm))).conseq ?_
                  dsimp only [srcElem]; rw [show (OfNat.ofNat 104 : BitVec 64) = 104#64 from rfl, hstep_off b3]; sep_perm
              have hblk_seed : ∀ oC oM oI x0s, VDec.IR.IRReaches protoChainCloneIR callees ab post (if mk.seed.length = 0 then 14 else 28)
                  (if mk.seed.length = 0 then [.i64 outMksBuf, .i64 (BitVec.ofNat 64 (104 * done)), .i64 (BitVec.ofNat 64 (mk :: tl).length), .i64 srcElem, .i64 (BitVec.ofNat 64 mk.macKey.length), .i64 oM, .i64 (BitVec.ofNat 64 mk.iv.length), .i64 oI, .i64 (BitVec.ofNat 64 mk.seed.length), .i64 x0s]
                   else [.i64 srcElem, .i64 (BitVec.ofNat 64 mk.seed.length), .i64 (BitVec.ofNat 64 (104 * done)), .i64 (BitVec.ofNat 64 (mk :: tl).length), .i64 (BitVec.ofNat 64 mk.macKey.length), .i64 oM, .i64 (BitVec.ofNat 64 mk.iv.length), .i64 oI])
                  (MkCtx oC ∗ ClonedVecParts block oM mk.macKey ∗ ClonedVecParts block oI mk.iv ∗ heap paM3 saM3) (tailPost := tPost) := by
                intro oC oM oI x0s; by_cases hs0 : mk.seed.length = 0
                · simp only [hs0, ↓reduceIte]; have hsnil : mk.seed = [] := List.eq_nil_of_length_eq_zero hs0; ir_enter
                  have hp4 : paM4 = paM3 := by simp [paM4, vecU8Cost, hs0]
                  have hs4 : saM4 = saM3 := by simp [saM4, vecU8Cost, hs0]
                  have hce : emp ⊢ ClonedVecParts block 1#64 mk.seed := hsnil ▸ clonedVecParts_empty block
                  rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
                  have hk := hblk15 oC oM oI 1#64 x0s; simp only [hs0] at hk
                  refine hk.conseq ?_; rw [hp4, hs4, ← emp_sepConj (heap paM3 saM3)]; sep_rw [hce]; sep_perm
                · simp only [hs0, ↓reduceIte]
                  have hcs_ne : cs ≠ 0 := by omega
                  dsimp only [MkCtx, SrcMk]; simp only [hcs_ne, ↓reduceIte]
                  ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
                  · ir_steps; ir_call (abiCallSpec 2 1 (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ innerPhys innerSlots paM3 saM3 allocStackNeed))
                    · let oS := r0; ir_pure_left ⟨hosNe, _, _, hosBnd⟩; ir_steps; ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact hosNe hoom
                      ir_enter; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq mk.seed))
                      · ir_pure_left _; rw [ofNat64_toNat (by omega)] at hosBnd ⊢; dsimp only [LoopHdr]; ir_steps
                        have hp4 : paM4 = paM3 - innerPhys mk.seed.length := by simp [paM4, vecU8Cost, hs0]
                        have hs4 : saM4 = saM3 - innerSlots mk.seed.length := by simp [saM4, vecU8Cost, hs0]
                        have hcp := clonedVecParts_nonempty (block := block) (outBuf := oS) hs0 (by omega) hosNe hosBnd
                        refine (hblk15 oC oM oI oS r0).conseq ?_; dsimp only [MkCtx, LoopHdr, SrcMk]; simp only [hcs_ne, ↓reduceIte, hp4, hs4]; sep_rw [hcp]; sep_perm
                      · exact ⟨mk.seed, rfl⟩
                      · rw [ofNat64_toNat (by omega)] at hosBnd; exact memcpy_u8_pure hmsMax hosBnd (by omega)
                    · exact Or.inr ⟨paM3, saM3, rfl⟩
                    · exact alloc_u8_pure_ir innerPhys innerSlots (by omega) hmsMax (by dsimp only [paM3, paM2, paM1, vecU8Cost] at hpaL ⊢; simp only [hs0, ↓reduceIte] at hpaL ⊢; omega) (by dsimp only [saM3, saM2, saM1, vecU8Cost] at hsaL ⊢; simp only [hs0, ↓reduceIte] at hsaL ⊢; omega)
                  · exact rfl
              have hblk_iv : ∀ oC oM x0i, VDec.IR.IRReaches protoChainCloneIR callees ab post (if mk.iv.length = 0 then 27 else 22)
                  (if mk.iv.length = 0 then [.i64 srcElem, .i64 outMksBuf, .i64 (BitVec.ofNat 64 (104 * done)), .i64 (BitVec.ofNat 64 (mk :: tl).length), .i64 (BitVec.ofNat 64 mk.macKey.length), .i64 oM, .i64 (BitVec.ofNat 64 mk.iv.length), .i64 x0i]
                   else [.i64 srcElem, .i64 (BitVec.ofNat 64 mk.iv.length), .i64 outMksBuf, .i64 (BitVec.ofNat 64 (104 * done)), .i64 (BitVec.ofNat 64 (mk :: tl).length), .i64 (BitVec.ofNat 64 mk.macKey.length), .i64 oM])
                  (MkCtx oC ∗ ClonedVecParts block oM mk.macKey ∗ heap paM2 saM2) (tailPost := tPost) := by
                intro oC oM x0i; by_cases hi0 : mk.iv.length = 0
                · simp only [hi0, ↓reduceIte]; have hinil : mk.iv = [] := List.eq_nil_of_length_eq_zero hi0
                  have hp3 : paM3 = paM2 := by simp [paM3, vecU8Cost, hi0]
                  have hs3 : saM3 = saM2 := by simp [saM3, vecU8Cost, hi0]
                  have hce : emp ⊢ ClonedVecParts block 1#64 mk.iv := hinil ▸ clonedVecParts_empty block
                  dsimp only [MkCtx, SrcMk]; ir_enter; ir_steps
                  rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
                  by_cases hs0 : mk.seed.length = 0
                  · ir_branch hbr; swap; · exfalso; simp [hs0] at hbr
                    have hk := hblk_seed oC oM 1#64 x0i; simp only [hs0, hi0, ↓reduceIte] at hk ⊢
                    refine hk.conseq ?_; dsimp only [MkCtx, SrcMk]; rw [hp3, hs3, ← emp_sepConj (heap paM2 saM2)]; simp only [hi0, hs0]; sep_rw [hce]; sep_perm
                  · ir_branch hbr; · exfalso; exact hs0 ((ofNat64_eq_zero_iff (by omega)).mp hbr)
                    have hk := hblk_seed oC oM 1#64 x0i; simp only [hs0, hi0, ↓reduceIte] at hk ⊢
                    refine hk.conseq ?_; dsimp only [MkCtx, SrcMk]; rw [hp3, hs3, ← emp_sepConj (heap paM2 saM2)]; simp only [hi0]; sep_rw [hce]; sep_perm
                · simp only [hi0, ↓reduceIte]
                  have hci_ne : ci ≠ 0 := by omega
                  dsimp only [MkCtx, SrcMk]; simp only [hci_ne, ↓reduceIte]
                  ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
                  · ir_steps; ir_call (abiCallSpec 2 1 (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ innerPhys innerSlots paM2 saM2 allocStackNeed))
                    · let oI := r0; ir_pure_left ⟨hoiNe, _, _, hoiBnd⟩; ir_steps; ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact hoiNe hoom
                      ir_enter; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq mk.iv))
                      · ir_pure_left _; rw [ofNat64_toNat (by omega)] at hoiBnd ⊢; ir_steps
                        have hp3 : paM3 = paM2 - innerPhys mk.iv.length := by simp [paM3, vecU8Cost, hi0]
                        have hs3 : saM3 = saM2 - innerSlots mk.iv.length := by simp [saM3, vecU8Cost, hi0]
                        have hcp := clonedVecParts_nonempty (block := block) (outBuf := oI) hi0 (by omega) hoiNe hoiBnd
                        by_cases hs0 : mk.seed.length = 0
                        · ir_branch hbr; · exfalso; simp [hs0] at hbr
                          ir_enter; have hk := hblk_seed oC oM oI r0; simp only [hs0, ↓reduceIte] at hk ⊢
                          refine hk.conseq ?_; dsimp only [MkCtx, SrcMk]; simp only [hci_ne, hs0, ↓reduceIte, hp3, hs3]; sep_rw [hcp]; sep_perm
                        · ir_branch hbr; swap; · exfalso; simp only [bne_eq_false_iff_eq] at hbr; exact hs0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr))
                          have hk := hblk_seed oC oM oI r0; simp only [hs0, ↓reduceIte] at hk
                          refine hk.conseq ?_; dsimp only [MkCtx, SrcMk]; simp only [hci_ne, ↓reduceIte, hp3, hs3]; sep_rw [hcp]; sep_perm
                      · exact ⟨mk.iv, rfl⟩
                      · rw [ofNat64_toNat (by omega)] at hoiBnd; exact memcpy_u8_pure hmiMax hoiBnd (by omega)
                    · exact Or.inr ⟨paM2, saM2, rfl⟩
                    · exact alloc_u8_pure_ir innerPhys innerSlots (by omega) hmiMax (by dsimp only [paM2, paM1, vecU8Cost] at hpaL ⊢; simp only [hi0, ↓reduceIte] at hpaL ⊢; omega) (by dsimp only [saM2, saM1, vecU8Cost] at hsaL ⊢; simp only [hi0, ↓reduceIte] at hsaL ⊢; omega)
                  · exact rfl
              have hblk_mac : ∀ oC x0m, VDec.IR.IRReaches protoChainCloneIR callees ab post (if mk.macKey.length = 0 then 26 else 20)
                  (if mk.macKey.length = 0 then [.i64 srcElem, .i64 (BitVec.ofNat 64 mk.cipherKey.length), .i64 (BitVec.zeroExtend 64 mk.index), .i64 outMksBuf, .i64 (BitVec.ofNat 64 (104 * done)), .i64 (BitVec.ofNat 64 (mk :: tl).length), .i64 (BitVec.ofNat 64 mk.macKey.length), .i64 x0m]
                   else [.i64 srcElem, .i64 (BitVec.ofNat 64 mk.macKey.length), .i64 (BitVec.ofNat 64 mk.cipherKey.length), .i64 (BitVec.zeroExtend 64 mk.index), .i64 outMksBuf, .i64 (BitVec.ofNat 64 (104 * done)), .i64 (BitVec.ofNat 64 (mk :: tl).length)])
                  (LoopHdr ∗ ptsToUninit (ab 1 + 76#64) 8 ∗ ptsToUninit (ab 1 + 88#64) 4 ∗ ptsToU64 (ab 1 + 92#64) .full oC ∗ ptsToUninit outElem (104 * (mk :: tl).length) ∗ ClonedVecParts block oC mk.cipherKey ∗ SrcMk ∗ ProtoMessageKeySliceOwn srcBlock (srcElem + 104#64) dq tl ∗ heap paM1 saM1 ∗ Frame) (tailPost := tPost) := by
                intro oC x0m; by_cases hm0' : mk.macKey.length = 0
                · simp only [hm0', ↓reduceIte]; have hmnil : mk.macKey = [] := List.eq_nil_of_length_eq_zero hm0'
                  have hp2 : paM2 = paM1 := by simp [paM2, vecU8Cost, hm0']
                  have hs2 : saM2 = saM1 := by simp [saM2, vecU8Cost, hm0']
                  have hce : emp ⊢ ClonedVecParts block 1#64 mk.macKey := hmnil ▸ clonedVecParts_empty block
                  dsimp only [SrcMk]; ir_enter; ir_steps
                  rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl, ze64_trunc32]
                  by_cases hi0 : mk.iv.length = 0
                  · ir_branch hbr; · exfalso; simp [hi0] at hbr
                    have hk := hblk_iv oC 1#64 x0m; simp only [hi0, hm0', ↓reduceIte] at hk ⊢
                    refine hk.conseq ?_; dsimp only [MkCtx, SrcMk]; rw [hp2, hs2, ← emp_sepConj (heap paM1 saM1)]; simp only [hm0', hi0]; sep_rw [hce]; sep_perm
                  · ir_branch hbr; swap; · exfalso; simp only [bne_eq_false_iff_eq] at hbr; exact hi0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr))
                    have hk := hblk_iv oC 1#64 x0m; simp only [hi0, hm0', ↓reduceIte] at hk ⊢
                    refine hk.conseq ?_; dsimp only [MkCtx, SrcMk]; rw [hp2, hs2, ← emp_sepConj (heap paM1 saM1)]; simp only [hm0']; sep_rw [hce]; sep_perm
                · simp only [hm0', ↓reduceIte]
                  have hcm_ne : cm ≠ 0 := by omega
                  dsimp only [SrcMk]; simp only [hcm_ne, ↓reduceIte]
                  ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
                  · ir_steps; ir_call (abiCallSpec 2 1 (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ innerPhys innerSlots paM1 saM1 allocStackNeed))
                    · let oM := r0; ir_pure_left ⟨homNe', _, _, homBnd'⟩; ir_steps; ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact homNe' hoom
                      ir_enter; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq mk.macKey))
                      · ir_pure_left _; rw [ofNat64_toNat (by omega)] at homBnd' ⊢; ir_steps
                        have hp2 : paM2 = paM1 - innerPhys mk.macKey.length := by simp [paM2, vecU8Cost, hm0']
                        have hs2 : saM2 = saM1 - innerSlots mk.macKey.length := by simp [saM2, vecU8Cost, hm0']
                        have hcp := clonedVecParts_nonempty (block := block) (outBuf := oM) hm0' (by omega) homNe' homBnd'
                        by_cases hi0 : mk.iv.length = 0
                        · ir_branch hbr; swap; · exfalso; simp [hi0] at hbr
                          have hk := hblk_iv oC oM r0; simp only [hi0, ↓reduceIte] at hk ⊢
                          refine hk.conseq ?_; dsimp only [MkCtx, SrcMk]; simp only [hcm_ne, hi0, ↓reduceIte, hp2, hs2, ze64_trunc32]; sep_rw [hcp]; sep_perm
                        · ir_branch hbr; · exfalso; exact hi0 ((ofNat64_eq_zero_iff (by omega)).mp hbr)
                          have hk := hblk_iv oC oM r0; simp only [hi0, ↓reduceIte] at hk
                          refine hk.conseq ?_; dsimp only [MkCtx, SrcMk]; simp only [hcm_ne, ↓reduceIte, hp2, hs2, ze64_trunc32]; sep_rw [hcp]; sep_perm
                      · exact ⟨mk.macKey, rfl⟩
                      · rw [ofNat64_toNat (by omega)] at homBnd'; exact memcpy_u8_pure hmmMax homBnd' (by omega)
                    · exact Or.inr ⟨paM1, saM1, rfl⟩
                    · exact alloc_u8_pure_ir innerPhys innerSlots (by omega) hmmMax (by dsimp only [paM1, vecU8Cost] at hpaL ⊢; simp only [hm0', ↓reduceIte] at hpaL ⊢; omega) (by dsimp only [saM1, vecU8Cost] at hsaL ⊢; simp only [hm0', ↓reduceIte] at hsaL ⊢; omega)
                  · exact rfl
              ir_enter; ir_steps
              by_cases hc0 : mk.cipherKey.length = 0
              · ir_branch hbr; swap; · exfalso; simp [hc0] at hbr
                have hcnil : mk.cipherKey = [] := List.eq_nil_of_length_eq_zero hc0
                have hp1 : paM1 = paL := by simp [paM1, vecU8Cost, hc0]
                have hs1 : saM1 = saL := by simp [saM1, vecU8Cost, hc0]
                have hce : emp ⊢ ClonedVecParts block 1#64 mk.cipherKey := hcnil ▸ clonedVecParts_empty block
                ir_enter; simp only [BitVec.add_assoc]; ir_steps
                rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
                by_cases hm0' : mk.macKey.length = 0
                · ir_branch hbr2; · exfalso; simp [hm0'] at hbr2
                  have hk := hblk_mac 1#64 x0L; simp only [hm0', hc0, ↓reduceIte] at hk ⊢
                  refine hk.conseq ?_; dsimp only [LoopHdr, SrcMk, srcElem]; rw [hp1, hs1, ← emp_sepConj (heap paL saL)]; simp only [hc0, hm0', BitVec.add_assoc]; sep_rw [hce]; sep_perm
                · ir_branch hbr2; swap; · exfalso; simp only [bne_eq_false_iff_eq] at hbr2; exact hm0' ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr2))
                  have hk := hblk_mac 1#64 x0L; simp only [hm0', hc0, ↓reduceIte] at hk ⊢
                  refine hk.conseq ?_; dsimp only [LoopHdr, SrcMk, srcElem]; rw [hp1, hs1, ← emp_sepConj (heap paL saL)]; simp only [hc0, BitVec.add_assoc]; sep_rw [hce]; sep_perm
              · ir_branch hbr; · exfalso; exact hc0 ((ofNat64_eq_zero_iff (by omega)).mp hbr)
                have hcc_ne : cc ≠ 0 := by omega
                simp only [hcc_ne, ↓reduceIte]
                ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
                · ir_steps; ir_call (abiCallSpec 2 1 (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ innerPhys innerSlots paL saL allocStackNeed))
                  · let oC := r0; ir_pure_left ⟨hocNe, _, _, hocBnd⟩; ir_steps; ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact hocNe hoom
                    ir_enter; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq mk.cipherKey))
                    · ir_pure_left _; rw [ofNat64_toNat (by omega)] at hocBnd ⊢; ir_steps
                      have hp1 : paM1 = paL - innerPhys mk.cipherKey.length := by simp [paM1, vecU8Cost, hc0]
                      have hs1 : saM1 = saL - innerSlots mk.cipherKey.length := by simp [saM1, vecU8Cost, hc0]
                      have hcp := clonedVecParts_nonempty (block := block) (outBuf := oC) hc0 (by omega) hocNe hocBnd
                      by_cases hm0' : mk.macKey.length = 0
                      · ir_branch hbr2; swap; · exfalso; simp [hm0'] at hbr2
                        have hk := hblk_mac oC r0; simp only [hm0', ↓reduceIte] at hk ⊢
                        refine hk.conseq ?_; dsimp only [LoopHdr, SrcMk, srcElem]; simp only [hcc_ne, hm0', ↓reduceIte, hp1, hs1, BitVec.add_assoc]; sep_rw [hcp]; sep_perm
                      · ir_branch hbr2; · exfalso; exact hm0' ((ofNat64_eq_zero_iff (by omega)).mp hbr2)
                        have hk := hblk_mac oC r0; simp only [hm0', ↓reduceIte] at hk
                        refine hk.conseq ?_; dsimp only [LoopHdr, SrcMk, srcElem]; simp only [hcc_ne, ↓reduceIte, hp1, hs1, BitVec.add_assoc]; sep_rw [hcp]; sep_perm
                    · exact ⟨mk.cipherKey, rfl⟩
                    · rw [ofNat64_toNat (by omega)] at hocBnd; exact memcpy_u8_pure hmcMax hocBnd (by omega)
                  · exact Or.inr ⟨paL, saL, rfl⟩
                  · exact alloc_u8_pure_ir innerPhys innerSlots (by omega) hmcMax (by dsimp only [vecU8Cost] at hpaL; simp only [hc0, ↓reduceIte] at hpaL; omega) (by dsimp only [vecU8Cost] at hsaL; simp only [hc0, ↓reduceIte] at hsaL; omega)
                · exact rfl
          rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (104 * 0) from rfl, show b3 = b3 + BitVec.ofNat 64 (104 * 0) by simp]
          refine (hloop ch.messageKeys 0 (pa3 - outerPhys (104 * ch.messageKeys.length)) (sa3 - outerSlots (104 * ch.messageKeys.length)) outMksBuf Spill
            (Nat.zero_add _) hmksAll
            (by dsimp only [pa3, pa2, pa1, vecMkCost] at hpa0 ⊢; simp only [hm0, ↓reduceIte] at hpa0 ⊢; omega)
            (by dsimp only [sa3, sa2, sa1, vecMkCost] at hsa0 ⊢; simp only [hm0, ↓reduceIte] at hsa0 ⊢; omega)
            (by dsimp only [paFin, pa3, pa2, pa1, vecMkCost]; simp only [hm0, ↓reduceIte]; omega)
            (by dsimp only [saFin, sa3, sa2, sa1, vecMkCost]; simp only [hm0, ↓reduceIte]; omega)
            (fun x0e => (hblk30 x0e).conseq (by simp only [Nat.mul_zero, BitVec.add_zero]; sep_perm))).conseq ?_
          dsimp only [LoopHdr, Spill]; simp only [Nat.mul_zero, BitVec.add_zero]; sep_perm
        · exact Or.inl ⟨pa3, sa3, rfl⟩
        · rw [mul_104_bv_ir (by omega), ofNat64_toNat (by omega)]
          exact ⟨by omega, hmks104Max, by decide, by change 8 ≤ _; omega,
            by dsimp only [pa3, pa2, pa1, vecMkCost] at hpa0 ⊢; simp only [hm0, ↓reduceIte] at hpa0 ⊢; omega,
            by dsimp only [sa3, sa2, sa1, vecMkCost] at hsa0 ⊢; simp only [hm0, ↓reduceIte] at hsa0 ⊢; omega⟩
      · exact rfl
  have hblk_ck : ∀ o1 o2 x0c, VDec.IR.IRReaches protoChainCloneIR callees ab post (match ch.chainKey with | none => 11 | some _ => 5)
      [.i64 srcPtr, .i64 o2, .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .i64 o1, .i64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .i64 sretPtr, .i64 x0c]
      (ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 1) 100 ∗ ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗ SrcAll ∗ heap pa2 sa2) (tailPost := tPost) := by
    intro o1 o2 x0c; ir_sep_apply (Entails.of_eq (split_uninit_ab1 (ab 1))); dsimp only [SrcAll]
    cases hck : ch.chainKey with
    | none =>
      have hp3 : pa3 = pa2 := by simp [pa3, optCkCost, hck]
      have hs3 : sa3 = sa2 := by simp [sa3, optCkCost, hck]
      have hck_e : ∀ oCk wIdx, emp ⊢ ClonedOptCkParts block vecNoneNicheWord oCk wIdx ch.chainKey := fun _ _ => by rw [hck]; dsimp only [ClonedOptCkParts]; rw [pure_eq_emp rfl]; exact Entails.rfl
      ir_enter; ir_steps
      ir_undef u1; ir_undef u2; ir_undef u3; ir_undef u4
      by_cases hm0 : ch.messageKeys.length = 0
      · ir_branch hbr; swap; · exfalso; simp [hm0] at hbr
        have hk := hblk_mks o1 o2 u1 vecNoneNicheWord u2 x0c; simp only [hm0, ↓reduceIte] at hk ⊢
        refine hk.conseq ?_; dsimp only [SrcAll]; rw [hck, hp3, hs3, ← emp_sepConj (heap pa2 sa2)]; sep_rw [hck_e u1 (u2.truncate 32)]; simp only [hck, hm0]; sep_perm
      · ir_branch hbr; · exfalso; exact hm0 ((ofNat64_eq_zero_iff (by omega)).mp hbr)
        have hk := hblk_mks o1 o2 u3 vecNoneNicheWord u4 x0c; simp only [hm0, ↓reduceIte] at hk
        refine hk.conseq ?_; dsimp only [SrcAll]; rw [hck, hp3, hs3, ← emp_sepConj (heap pa2 sa2)]; sep_rw [hck_e u3 (u4.truncate 32)]; simp only [hck]; sep_perm
    | some ck =>
      dsimp only [OptProtoChainKeyOwn, RustVecU8Own]; ir_exists ckPad4; ir_pure_left ⟨hsCk32, hckPad4⟩
      ir_exists cCk; ir_exists bCk; ir_pure_left ⟨hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hpackCk : (ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 cCk) ∗ ptsToU64 (srcPtr + 80#64) dq bCk ∗ ptsToU64 (srcPtr + 88#64) dq (BitVec.ofNat 64 ck.key.length) ∗ (if cCk = 0 then emp else ptsTo bCk dq ck.key ∗ if dq = .full then ptsToUninit (bCk + BitVec.ofNat 64 ck.key.length) (cCk - ck.key.length) ∗ srcBlock bCk cCk else emp) ∗ ptsToU32 (srcPtr + 96#64) dq ck.index ∗ ptsTo (srcPtr + 100#64) dq ckPad4) ⊢ OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq (some ck) := by
        dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ckPad4); rw [pure_eq_emp ⟨hsCk32, hckPad4⟩, emp_sepConj]
        have pk := pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 72#64) (bufPtr := bCk) (dq := dq) (cap := cCk) (bs := ck.key) ⟨hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at pk; sep_rw [pk]; sep_perm
      rw [hck] at hckMax; ir_enter; ir_steps
      by_cases hck0 : ck.key.length = 0
      · ir_branch hbr; swap; · exfalso; simp [hck0] at hbr
        have hknil : ck.key = [] := List.eq_nil_of_length_eq_zero hck0
        have hp3 : pa3 = pa2 := by simp [pa3, optCkCost, vecU8Cost, hck, hck0]
        have hs3 : sa3 = sa2 := by simp [sa3, optCkCost, vecU8Cost, hck, hck0]
        have hck_e : emp ⊢ ClonedOptCkParts block (BitVec.ofNat 64 ck.key.length) 1#64 ck.index ch.chainKey := by
          rw [hck]; dsimp only [ClonedOptCkParts]; rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj, hknil]; exact clonedVecParts_empty block
        ir_enter; ir_steps
        rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
        by_cases hm0 : ch.messageKeys.length = 0
        · ir_branch hbr2; · exfalso; simp [hm0] at hbr2
          have hk := hblk_mks o1 o2 1#64 (BitVec.ofNat 64 ck.key.length) (BitVec.zeroExtend 64 ck.index) x0c; simp only [hm0, ↓reduceIte, ze64_trunc32] at hk ⊢
          refine hk.conseq ?_; dsimp only [SrcAll]; rw [hck, hp3, hs3, ← emp_sepConj (heap pa2 sa2)]; sep_rw [hpackCk, hck_e]; simp only [hck, hm0]; sep_perm
        · ir_branch hbr2; swap; · exfalso; simp only [bne_eq_false_iff_eq] at hbr2; exact hm0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr2))
          have hk := hblk_mks o1 o2 1#64 (BitVec.ofNat 64 ck.key.length) (BitVec.zeroExtend 64 ck.index) x0c; simp only [hm0, ↓reduceIte, ze64_trunc32] at hk
          refine hk.conseq ?_; dsimp only [SrcAll]; rw [hck, hp3, hs3, ← emp_sepConj (heap pa2 sa2)]; sep_rw [hpackCk, hck_e]; simp only [hck]; sep_perm
      · ir_branch hbr; · exfalso; exact hck0 ((ofNat64_eq_zero_iff (by omega)).mp hbr)
        have hcCk_ne : cCk ≠ 0 := by omega
        simp only [hcCk_ne, ↓reduceIte] at hpackCk ⊢
        ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
        · ir_steps; ir_call (abiCallSpec 2 1 (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ outerPhys outerSlots pa2 sa2 allocStackNeed))
          · let oCk := r0; ir_pure_left ⟨hockNe, _, _, hockBnd⟩; ir_steps; ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact hockNe hoom
            ir_enter; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq ck.key))
            · ir_pure_left _; rw [ofNat64_toNat (by omega)] at hockBnd ⊢; ir_steps
              have hp3 : pa3 = pa2 - outerPhys ck.key.length := by simp [pa3, optCkCost, vecU8Cost, hck, hck0]
              have hs3 : sa3 = sa2 - outerSlots ck.key.length := by simp [sa3, optCkCost, vecU8Cost, hck, hck0]
              have hck_p : (ptsTo oCk .full ck.key ∗ block oCk ck.key.length) ⊢ ClonedOptCkParts block (BitVec.ofNat 64 ck.key.length) oCk ck.index ch.chainKey := by
                rw [hck]; dsimp only [ClonedOptCkParts]; rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]; exact clonedVecParts_nonempty hck0 (by omega) hockNe hockBnd
              by_cases hm0 : ch.messageKeys.length = 0
              · ir_branch hbr2; · exfalso; simp [hm0] at hbr2
                ir_enter; have hk := hblk_mks o1 o2 oCk (BitVec.ofNat 64 ck.key.length) (BitVec.zeroExtend 64 ck.index) r0; simp only [hm0, ↓reduceIte, ze64_trunc32] at hk ⊢
                refine hk.conseq ?_; dsimp only [SrcAll]; simp only [hck, hp3, hs3]; sep_rw [hpackCk, hck_p]; simp only [hck, hm0]; sep_perm
              · ir_branch hbr2; swap; · exfalso; simp only [bne_eq_false_iff_eq] at hbr2; exact hm0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr2))
                have hk := hblk_mks o1 o2 oCk (BitVec.ofNat 64 ck.key.length) (BitVec.zeroExtend 64 ck.index) r0; simp only [hm0, ↓reduceIte, ze64_trunc32] at hk
                refine hk.conseq ?_; dsimp only [SrcAll]; simp only [hck, hp3, hs3]; sep_rw [hpackCk, hck_p]; simp only [hck]; sep_perm
            · exact ⟨ck.key, rfl⟩
            · rw [ofNat64_toNat (by omega)] at hockBnd; exact memcpy_u8_pure hckMax hockBnd (by omega)
          · exact Or.inl ⟨pa2, sa2, rfl⟩
          · exact alloc_u8_pure_ir outerPhys outerSlots (by omega) hckMax (by dsimp only [pa2, pa1, optCkCost, vecU8Cost] at hpa0 ⊢; simp only [hck, hck0, ↓reduceIte] at hpa0 ⊢; omega) (by dsimp only [sa2, sa1, optCkCost, vecU8Cost] at hsa0 ⊢; simp only [hck, hck0, ↓reduceIte] at hsa0 ⊢; omega)
        · exact rfl
  have hblk_srkPriv : ∀ o1 x0p, VDec.IR.IRReaches protoChainCloneIR callees ab post (if ch.senderRatchetKeyPrivate.length = 0 then 10 else 3)
      (if ch.senderRatchetKeyPrivate.length = 0 then [.i64 srcPtr, .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .i64 o1, .i64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .i64 sretPtr, .i64 x0p]
       else [.i64 srcPtr, .i64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length), .i64 o1, .i64 (BitVec.ofNat 64 ch.senderRatchetKey.length), .i64 sretPtr])
      (ptsToUninit sretPtr 104 ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 1) 100 ∗ ClonedVecParts block o1 ch.senderRatchetKey ∗ SrcAll ∗ heap pa1 sa1) (tailPost := tPost) := by
    intro o1 x0p; by_cases hp0 : ch.senderRatchetKeyPrivate.length = 0
    · simp only [hp0, ↓reduceIte]; have hpnil : ch.senderRatchetKeyPrivate = [] := List.eq_nil_of_length_eq_zero hp0
      have hp2 : pa2 = pa1 := by simp [pa2, vecU8Cost, hp0]
      have hs2 : sa2 = sa1 := by simp [sa2, vecU8Cost, hp0]
      have hce : emp ⊢ ClonedVecParts block 1#64 ch.senderRatchetKeyPrivate := hpnil ▸ clonedVecParts_empty block
      dsimp only [SrcAll]; cases hck : ch.chainKey with
      | none =>
        dsimp only [OptProtoChainKeyOwn]; ir_exists ckTail; ir_pure_left ⟨hsCk32, hckTail⟩; ir_enter; ir_steps; ir_branch hbr; · exfalso; revert hbr; decide
        have hpk : (ptsToU64 (srcPtr + 72#64) dq vecNoneNicheWord ∗ ptsTo (srcPtr + 72#64 + 8#64) dq ckTail) ⊢ OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq none := by
          dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ckTail); rw [pure_eq_emp ⟨hsCk32, hckTail⟩, emp_sepConj]; sep_perm
        rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
        have hk := hblk_ck o1 1#64 x0p; simp only [hck, hp0] at hk
        refine hk.conseq ?_; dsimp only [SrcAll]; rw [hck, hp2, hs2, ← emp_sepConj (heap pa1 sa1)]; sep_rw [hpk, hce]; sep_perm
      | some ck =>
        dsimp only [OptProtoChainKeyOwn, RustVecU8Own]; ir_exists ckPad4; ir_pure_left ⟨hsCk32, hckPad4⟩; ir_exists cCk; ir_exists bCk; ir_pure_left ⟨hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩
        ir_enter; ir_steps; ir_branch hbr; swap; · exfalso; rw [addPState_eq_zero_of_lt63 hcCk63] at hbr; exact Bool.noConfusion hbr
        have hpk : (ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 cCk) ∗ ptsToU64 ((srcPtr + 72#64) + 8#64) dq bCk ∗ ptsToU64 ((srcPtr + 72#64) + 16#64) dq (BitVec.ofNat 64 ck.key.length) ∗ (if cCk = 0 then emp else ptsTo bCk dq ck.key ∗ if dq = .full then ptsToUninit (bCk + BitVec.ofNat 64 ck.key.length) (cCk - ck.key.length) ∗ srcBlock bCk cCk else emp) ∗ ptsToU32 ((srcPtr + 72#64) + 24#64) dq ck.index ∗ ptsTo ((srcPtr + 72#64) + 28#64) dq ckPad4) ⊢ OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq (some ck) := by
          dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ckPad4); rw [pure_eq_emp ⟨hsCk32, hckPad4⟩, emp_sepConj]
          sep_rw [pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 72#64) (bufPtr := bCk) (dq := dq) (cap := cCk) (bs := ck.key) ⟨hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩]; sep_perm
        rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
        have hk := hblk_ck o1 1#64 x0p; simp only [hck, hp0] at hk
        refine hk.conseq ?_; dsimp only [SrcAll]; rw [hck, hp2, hs2, ← emp_sepConj (heap pa1 sa1)]; sep_rw [hpk, hce]; sep_perm
    · simp only [hp0, ↓reduceIte]
      have hc2_ne : c2 ≠ 0 := by omega
      dsimp only [SrcAll, Src12]; simp only [hc2_ne, ↓reduceIte]
      ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
      · ir_steps; ir_call (abiCallSpec 2 1 (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ outerPhys outerSlots pa1 sa1 allocStackNeed))
        · let o2 := r0; ir_pure_left ⟨ho2Ne, _, _, ho2Bnd⟩; ir_steps; ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact ho2Ne hoom
          ir_enter; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq ch.senderRatchetKeyPrivate))
          · ir_pure_left _; rw [ofNat64_toNat (by omega)] at ho2Bnd ⊢
            have hp2 : pa2 = pa1 - outerPhys ch.senderRatchetKeyPrivate.length := by simp [pa2, vecU8Cost, hp0]
            have hs2 : sa2 = sa1 - outerSlots ch.senderRatchetKeyPrivate.length := by simp [sa2, vecU8Cost, hp0]
            have hcp := clonedVecParts_nonempty (block := block) (outBuf := o2) hp0 (by omega) ho2Ne ho2Bnd
            cases hck : ch.chainKey with
            | none =>
              dsimp only [OptProtoChainKeyOwn]; ir_exists ckTail; ir_pure_left ⟨hsCk32, hckTail⟩; ir_steps; ir_branch hbr; swap; · exfalso; revert hbr; decide
              have hpk : (ptsToU64 (srcPtr + 72#64) dq vecNoneNicheWord ∗ ptsTo (srcPtr + 72#64 + 8#64) dq ckTail) ⊢ OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq none := by
                dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ckTail); rw [pure_eq_emp ⟨hsCk32, hckTail⟩, emp_sepConj]; sep_perm
              have hk := hblk_ck o1 o2 r0; rw [hck] at hk; refine hk.conseq ?_; dsimp only [SrcAll, Src12]; simp only [hck, hc2_ne, ↓reduceIte, hp2, hs2]; sep_rw [hpk, hcp]; sep_perm
            | some ck =>
              dsimp only [OptProtoChainKeyOwn, RustVecU8Own]; ir_exists ckPad4; ir_pure_left ⟨hsCk32, hckPad4⟩; ir_exists cCk; ir_exists bCk; ir_pure_left ⟨hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩
              ir_steps; ir_branch hbr; · exfalso; rw [addPState_eq_zero_of_lt63 hcCk63] at hbr; exact Bool.noConfusion hbr
              have hpk : (ptsToU64 (srcPtr + 72#64) dq (BitVec.ofNat 64 cCk) ∗ ptsToU64 ((srcPtr + 72#64) + 8#64) dq bCk ∗ ptsToU64 ((srcPtr + 72#64) + 16#64) dq (BitVec.ofNat 64 ck.key.length) ∗ (if cCk = 0 then emp else ptsTo bCk dq ck.key ∗ if dq = .full then ptsToUninit (bCk + BitVec.ofNat 64 ck.key.length) (cCk - ck.key.length) ∗ srcBlock bCk cCk else emp) ∗ ptsToU32 ((srcPtr + 72#64) + 24#64) dq ck.index ∗ ptsTo ((srcPtr + 72#64) + 28#64) dq ckPad4) ⊢ OptProtoChainKeyOwn srcBlock (srcPtr + 72#64) dq (some ck) := by
                dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ckPad4); rw [pure_eq_emp ⟨hsCk32, hckPad4⟩, emp_sepConj]
                sep_rw [pack_rustVecU8Src (block := srcBlock) (ptr := srcPtr + 72#64) (bufPtr := bCk) (dq := dq) (cap := cCk) (bs := ck.key) ⟨hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩]; sep_perm
              have hk := hblk_ck o1 o2 r0; rw [hck] at hk; refine hk.conseq ?_; dsimp only [SrcAll, Src12]; simp only [hck, hc2_ne, ↓reduceIte, hp2, hs2]; sep_rw [hpk, hcp]; sep_perm
          · exact ⟨ch.senderRatchetKeyPrivate, rfl⟩
          · rw [ofNat64_toNat (by omega)] at ho2Bnd; exact memcpy_u8_pure hsrkPrivMax ho2Bnd (by omega)
        · exact Or.inl ⟨pa1, sa1, rfl⟩
        · exact alloc_u8_pure_ir outerPhys outerSlots (by omega) hsrkPrivMax (by dsimp only [pa1, vecU8Cost] at hpa0 ⊢; simp only [hp0, ↓reduceIte] at hpa0 ⊢; omega) (by dsimp only [sa1, vecU8Cost] at hsa0 ⊢; simp only [hp0, ↓reduceIte] at hsa0 ⊢; omega)
      · exact rfl
  ir_enter; ir_steps
  by_cases hs0 : ch.senderRatchetKey.length = 0
  · ir_branch hbr; swap; · exfalso; simp [hs0] at hbr
    have hsnil : ch.senderRatchetKey = [] := List.eq_nil_of_length_eq_zero hs0
    have hp1 : pa1 = physAvail := by simp [pa1, vecU8Cost, hs0]
    have hs1 : sa1 = slotsAvail := by simp [sa1, vecU8Cost, hs0]
    have hce : emp ⊢ ClonedVecParts block 1#64 ch.senderRatchetKey := hsnil ▸ clonedVecParts_empty block
    ir_enter; ir_steps
    rw [show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
    by_cases hp0 : ch.senderRatchetKeyPrivate.length = 0
    · ir_branch hbr2; · exfalso; simp [hp0] at hbr2
      have hk := hblk_srkPriv 1#64 sretPtr; simp only [hp0, hs0, ↓reduceIte] at hk ⊢
      refine hk.conseq ?_; dsimp only [SrcAll, Src12]; rw [hp1, hs1, ← emp_sepConj (heap physAvail slotsAvail)]; simp only [hs0, hp0]; sep_rw [hce]; sep_perm
    · ir_branch hbr2; swap; · exfalso; simp only [bne_eq_false_iff_eq] at hbr2; exact hp0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr2))
      have hk := hblk_srkPriv 1#64 sretPtr; simp only [hp0, hs0, ↓reduceIte] at hk ⊢
      refine hk.conseq ?_; dsimp only [SrcAll, Src12]; rw [hp1, hs1, ← emp_sepConj (heap physAvail slotsAvail)]; simp only [hs0]; sep_rw [hce]; sep_perm
  · ir_branch hbr; · exfalso; exact hs0 ((ofNat64_eq_zero_iff (by omega)).mp hbr)
    have hc1_ne : c1 ≠ 0 := by omega
    simp only [hc1_ne, ↓reduceIte]
    ir_enter; ir_steps; ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
    · ir_steps; ir_call (abiCallSpec 2 1 (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ outerPhys outerSlots physAvail slotsAvail allocStackNeed))
      · let o1 := r0; ir_pure_left ⟨ho1Ne, _, _, ho1Bnd⟩; ir_steps; ir_branch hoom; · exfalso; simp only [beq_iff_eq] at hoom; exact ho1Ne hoom
        ir_enter; ir_call (abiCallSpec 3 1 (memcpyUninitSpec dq ch.senderRatchetKey))
        · ir_pure_left _; rw [ofNat64_toNat (by omega)] at ho1Bnd ⊢; ir_steps
          have hp1 : pa1 = physAvail - outerPhys ch.senderRatchetKey.length := by simp [pa1, vecU8Cost, hs0]
          have hs1 : sa1 = slotsAvail - outerSlots ch.senderRatchetKey.length := by simp [sa1, vecU8Cost, hs0]
          have hcp := clonedVecParts_nonempty (block := block) (outBuf := o1) hs0 (by omega) ho1Ne ho1Bnd
          by_cases hp0 : ch.senderRatchetKeyPrivate.length = 0
          · ir_branch hbr2; swap; · exfalso; simp [hp0] at hbr2
            have hk := hblk_srkPriv o1 r0; simp only [hp0, ↓reduceIte] at hk ⊢; refine hk.conseq ?_; dsimp only [SrcAll, Src12]; simp only [hc1_ne, hp0, ↓reduceIte, hp1, hs1]; sep_rw [hcp]; sep_perm
          · ir_branch hbr2; · exfalso; exact hp0 ((ofNat64_eq_zero_iff (by omega)).mp hbr2)
            have hk := hblk_srkPriv o1 r0; simp only [hp0, ↓reduceIte] at hk; refine hk.conseq ?_; dsimp only [SrcAll, Src12]; simp only [hc1_ne, ↓reduceIte, hp1, hs1]; sep_rw [hcp]; sep_perm
        · exact ⟨ch.senderRatchetKey, rfl⟩
        · rw [ofNat64_toNat (by omega)] at ho1Bnd; exact memcpy_u8_pure hsrkMax ho1Bnd (by omega)
      · exact Or.inl ⟨physAvail, slotsAvail, rfl⟩
      · exact alloc_u8_pure_ir outerPhys outerSlots (by omega) hsrkMax (by dsimp only [vecU8Cost] at hpa0; simp only [hs0, ↓reduceIte] at hpa0; omega) (by dsimp only [vecU8Cost] at hsa0; simp only [hs0, ↓reduceIte] at hsa0; omega)
    · exact rfl

theorem proto_chain_clone_allocIface_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (A : AllocIface onExit pl ctx) (hmax : A.maxReq = MAX_MALLOC_REQ) (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionSerializeCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx (protoChainCloneCostSpec A.Heap A.Block srcBlock (chainCost A.allocPhys A.allocPhys) (chainCost A.allocSlots A.allocSlots) sretPtr srcPtr dq ch physAvail slotsAvail A.allocStackNeed) :=
  proto_chain_clone_unified_ok A.Heap A.Block srcBlock A.allocStackNeed A.allocPhys A.allocSlots A.allocPhys A.allocSlots sretPtr srcPtr dq ch physAvail slotsAvail hpl hctx hrt (fun pa sa => hmax ▸ A.alloc_ok pa sa) (fun pa sa => hmax ▸ A.alloc_ok pa sa)

theorem proto_chain_clone_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionSerializeCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx (protoChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch physAvail slotsAvail m.mallocStackNeed) := by
  have h := proto_chain_clone_unified_ok m.Heap m.Block srcBlock m.mallocStackNeed mallocPhysCost mallocSlotsCost mallocPhysCost mallocSlotsCost sretPtr srcPtr dq ch physAvail slotsAvail hpl hctx hrt (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm) (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm)
  have heq : protoChainCloneCostSpec m.Heap m.Block srcBlock (chainCost mallocPhysCost mallocPhysCost) (chainCost mallocSlotsCost mallocSlotsCost) sretPtr srcPtr dq ch physAvail slotsAvail m.mallocStackNeed = protoChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch physAvail slotsAvail m.mallocStackNeed := by
    dsimp only [protoChainCloneCostSpec, protoChainCloneSpec]; rw [chainCost_std_phys, chainCost_std_slots]
  exact heq ▸ h

theorem proto_chain_clone_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String}
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hsym : pl.symAddr sym = pl.atomAddr protoChainCloneAtom.id) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionSerializeCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr sym) ctx (protoChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch physAvail slotsAvail m.mallocStackNeed) := by
  rw [hsym]; exact proto_chain_clone_atom_ok m srcBlock sretPtr srcPtr dq ch physAvail slotsAvail hpl hctx hrt hm

end LibsignalBinary.Proofs.Protocol.SessionClone1
