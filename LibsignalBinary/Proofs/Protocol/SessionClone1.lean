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
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims

/-! # `<session_structure::Chain as Clone>::clone` (`Protocol.SessionClone1`) — `0-sorry` `AbiCallOk` contracts and `.FrameX16` / `.FrameX30` -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionClone1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsToUninit_add ptsToUninit_zero sepExists_intro emp_sepConj sepConj_emp)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (unifiedRdlAllocSpec unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30 AllocIface)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolSessionCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn VecProtoMessageKeyOwn ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_contradict_false reaches_pure_4th reaches_mat_uninit reaches_forget_ptsTo reaches_merge_uninit ptsToU64_pair_eq ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero reaches_strip_alloc_pure SimdCsEq simdCsEq_refl simdCsEq_upd simdCsEq_step vecU8ClonePhysCost vecU8CloneSlotsCost mkClonePhysCost mkCloneSlotsCost mkSliceClonePhysCost mkSliceCloneSlotsCost vecMkClonePhysCost vecMkCloneSlotsCost optChainKeyClonePhysCost optChainKeyCloneSlotsCost protoChainClonePhysCost protoChainCloneSlotsCost ProtoMessageKeyCloneBounded ProtoChainCloneBounded ClonedVecParts max_malloc_req_lt_pow63 clonedVecParts_empty clonedVecParts_nonempty pack_clonedVecParts pack_rustVecU8Src memcpy_u8_pure memcpy_in_rt ClonedOptCkParts pack_clonedOptCkParts ClonedVecMkParts pack_clonedVecMkParts ze64_trunc32 ite_true_of ite_false_of mul_104_bv)
open LibsignalBinary.Generated.Protocol (rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom)

attribute [local simp] unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30

abbrev protoChainCloneAtom := rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
@[expose] def protoChainCloneSym : String := "_RNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5clone"

@[expose] def vecU8Cost (f : Nat → Nat) (bs : List (BitVec 8)) : Nat :=
  if bs.length = 0 then 0 else f bs.length
@[expose] def mkCost (f : Nat → Nat) (mk : ProtoMessageKeyData) : Nat :=
  vecU8Cost f mk.cipherKey + vecU8Cost f mk.macKey + vecU8Cost f mk.iv + vecU8Cost f mk.seed
@[expose] def mkSliceCost (f : Nat → Nat) : List ProtoMessageKeyData → Nat
  | [] => 0
  | mk :: mks => mkCost f mk + mkSliceCost f mks
@[expose] def vecMkCost (outerF innerF : Nat → Nat) (mks : List ProtoMessageKeyData) : Nat :=
  if mks.length = 0 then 0 else outerF (104 * mks.length) + mkSliceCost innerF mks
@[expose] def optCkCost (f : Nat → Nat) : Option ProtoChainKeyData → Nat
  | none => 0
  | some ck => vecU8Cost f ck.key
@[expose] def chainCost (outerF innerF : Nat → Nat) (ch : ProtoChainData) : Nat :=
  vecU8Cost outerF ch.senderRatchetKey + vecU8Cost outerF ch.senderRatchetKeyPrivate +
    optCkCost outerF ch.chainKey + vecMkCost outerF innerF ch.messageKeys

@[expose] def protoChainCloneCostSpec (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (chPhys chSlots : ProtoChainData → Nat)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec :=
  { stackNeed := 208 + allocStackNeed
    pre := fun rb => ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧ ProtoChainCloneBounded ch ∧ chPhys ch ≤ physAvail ∧ chSlots ch ≤ slotsAvail⌝ ∗ ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail
    post := fun _ _ => ProtoChainOwn dstBlock sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap (physAvail - chPhys ch) (slotsAvail - chSlots ch) }
@[simp] theorem protoChainCloneCostSpec_frameX16 (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (chPhys chSlots : ProtoChainData → Nat) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (pa sa sn : Nat) : (protoChainCloneCostSpec heap dstBlock srcBlock chPhys chSlots sretPtr srcPtr dq ch pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem protoChainCloneCostSpec_frameX30 (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (chPhys chSlots : ProtoChainData → Nat) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (pa sa sn : Nat) : (protoChainCloneCostSpec heap dstBlock srcBlock chPhys chSlots sretPtr srcPtr dq ch pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def protoChainCloneSpec (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec :=
  { stackNeed := 208 + allocStackNeed
    pre := fun rb => ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧ ProtoChainCloneBounded ch ∧ protoChainClonePhysCost ch ≤ physAvail ∧ protoChainCloneSlotsCost ch ≤ slotsAvail⌝ ∗ ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap physAvail slotsAvail
    post := fun _ _ => ProtoChainOwn dstBlock sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap (physAvail - protoChainClonePhysCost ch) (slotsAvail - protoChainCloneSlotsCost ch) }
theorem protoChainCloneSpec_frameX16 (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (pa sa sn : Nat) : (protoChainCloneSpec heap dstBlock srcBlock sretPtr srcPtr dq ch pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem protoChainCloneSpec_frameX30 (heap : Nat → Nat → SepProp) (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (pa sa sn : Nat) : (protoChainCloneSpec heap dstBlock srcBlock sretPtr srcPtr dq ch pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem mkSliceCost_std_phys : ∀ mks, mkSliceCost mallocPhysCost mks = mkSliceClonePhysCost mks
  | [] => rfl
  | _ :: mks => congrArg (_ + ·) (mkSliceCost_std_phys mks)
private theorem mkSliceCost_std_slots : ∀ mks, mkSliceCost mallocSlotsCost mks = mkSliceCloneSlotsCost mks
  | [] => rfl
  | _ :: mks => congrArg (_ + ·) (mkSliceCost_std_slots mks)
private theorem chainCost_std_phys (ch : ProtoChainData) :
    chainCost mallocPhysCost mallocPhysCost ch = protoChainClonePhysCost ch := by
  dsimp only [chainCost, protoChainClonePhysCost, vecMkCost, vecMkClonePhysCost, optCkCost, optChainKeyClonePhysCost]
  cases ch.chainKey <;> simp [vecU8Cost, vecU8ClonePhysCost, mkSliceCost_std_phys]
private theorem chainCost_std_slots (ch : ProtoChainData) :
    chainCost mallocSlotsCost mallocSlotsCost ch = protoChainCloneSlotsCost ch := by
  dsimp only [chainCost, protoChainCloneSlotsCost, vecMkCost, vecMkCloneSlotsCost, optCkCost, optChainKeyCloneSlotsCost]
  cases ch.chainKey <;> simp [vecU8Cost, vecU8CloneSlotsCost, mkSliceCost_std_slots]

private theorem alloc_u8_pure_gen (fP fS : Nat → Nat) {n pa sa : Nat}
    (hpos : 1 ≤ n) (hmax : n ≤ MAX_MALLOC_REQ) (hpa : fP n ≤ pa) (hsa : fS n ≤ sa) :
    1 ≤ (BitVec.ofNat 64 n).toNat ∧ (BitVec.ofNat 64 n).toNat ≤ MAX_MALLOC_REQ ∧
    (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
    (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 n).toNat ∧
    fP (BitVec.ofNat 64 n).toNat ≤ pa ∧ fS (BitVec.ofNat 64 n).toNat ≤ sa := by
  have hlt := max_malloc_req_lt_pow63; rw [ofNat64_toNat (by omega)]; exact ⟨hpos, hmax, by decide, hpos, hpa, hsa⟩

private theorem reaches_strip_eq {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {a b : BitVec 64} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ⌜a = b⌝ ∗ R) (hk : Reaches onExit pc R post) : Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.pure_left fun _ => hk)

/-! ## 1. `ProtoMessageKey` Slice-Clone Loop (`clone_mk_tail` & `clone_mk_loop`) -/
set_option maxHeartbeats 400000 in
private theorem clone_mk_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block srcBlock : BitVec 64 → Nat → SepProp) (allocStackNeed : Nat)
    (innerPhys innerSlots : Nat → Nat) (dq : Dfrac)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded protoChainCloneAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hallocInner : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ innerPhys innerSlots pa sa allocStackNeed))
    (spFrame outMksBuf outElemPtr srcElemPtr : BitVec 64) (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0)
    (doneBytes totBytes : Nat) (mk : ProtoMessageKeyData) (remLen : BitVec 64) (pa2 sa2 : Nat)
    (houtE : outMksBuf + BitVec.ofNat 64 doneBytes = outElemPtr) (houtElem104 : outElemPtr.toNat + 104 ≤ 2 ^ 64)
    (hiMax : mk.iv.length ≤ MAX_MALLOC_REQ) (hsMax : mk.seed.length ≤ MAX_MALLOC_REQ)
    (hpa2 : vecU8Cost innerPhys mk.iv + vecU8Cost innerPhys mk.seed ≤ pa2) (hsa2 : vecU8Cost innerSlots mk.iv + vecU8Cost innerSlots mk.seed ≤ sa2)
    (c3 c4 : Nat) (b3 b4 : BitVec 64) (hle3 : mk.iv.length ≤ c3) (hc3_63 : c3 < 2 ^ 63) (hbnd3 : b3.toNat + c3 ≤ 2 ^ 64)
    (hle4 : mk.seed.length ≤ c4) (hc4_63 : c4 < 2 ^ 63) (hbnd4 : b4.toNat + c4 ≤ 2 ^ 64)
    (o1 o2 : BitVec 64) (rb2 : MachineRegs) (SrcTail : SepProp) (finalPost : BitVec 64 → SepProp)
    (e_sp : rb2.sp = spFrame) (e_29 : rb2.x29 = spFrame + 112#64) (e_19 : rb2.x19 = outMksBuf) (e_26 : rb2.x26 = srcElemPtr)
    (e_27 : rb2.x27 = remLen) (e_28 : rb2.x28 = BitVec.ofNat 64 doneBytes) (e_25 : rb2.x25 = BitVec.ofNat 64 mk.macKey.length)
    (e_21 : rb2.x21 = o2) (e_23 : rb2.x23 = BitVec.ofNat 64 mk.iv.length) (hsimd_2 : SimdCsEq rb0 rb2)
    (hk_next : ∀ rbN : MachineRegs, rbN.sp = spFrame → rbN.x29 = spFrame + 112#64 → rbN.x19 = outMksBuf → rbN.x26 = srcElemPtr + 104#64 → rbN.x27 = remLen - 1#64 → rbN.x28 = BitVec.ofNat 64 doneBytes + 104#64 → SimdCsEq rb0 rbN →
      Reaches onExit (pl.atomAddr protoChainCloneAtom.id + 0x194#64) (ctx ∗ regsOwn rbN ∗ StackBelow spFrame allocStackNeed ∗ ProtoMessageKeyOwn block outElemPtr .full mk ∗ ptsTo (spFrame + 72#64) .full (leBytes64 outMksBuf) ∗ ptsTo (spFrame + 80#64) .full (leBytes64 (BitVec.ofNat 64 totBytes)) ∗ ptsToUninit (spFrame + 88#64) 24 ∗ heap (pa2 - vecU8Cost innerPhys mk.iv - vecU8Cost innerPhys mk.seed) (sa2 - vecU8Cost innerSlots mk.iv - vecU8Cost innerSlots mk.seed) ∗
          (ptsToU64 (srcElemPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcElemPtr + 56#64) dq b3 ∗ ptsToU64 (srcElemPtr + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗ (if c3 = 0 then emp else ptsTo b3 dq mk.iv ∗ if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 mk.iv.length) (c3 - mk.iv.length) ∗ srcBlock b3 c3 else emp) ∗
            ptsToU64 (srcElemPtr + 72#64) dq (BitVec.ofNat 64 c4) ∗ ptsToU64 (srcElemPtr + 80#64) dq b4 ∗ ptsToU64 (srcElemPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗ (if c4 = 0 then emp else ptsTo b4 dq mk.seed ∗ if dq = .full then ptsToUninit (b4 + BitVec.ofNat 64 mk.seed.length) (c4 - mk.seed.length) ∗ srcBlock b4 c4 else emp) ∗ SrcTail)) finalPost) :
    Reaches onExit (pl.atomAddr protoChainCloneAtom.id + if mk.iv.length = 0 then 0x274#64 else 0x21c#64) (ctx ∗ regsOwn rb2 ∗ StackBelow spFrame allocStackNeed ∗ ptsToUninit outElemPtr 104 ∗ ClonedVecParts block o1 mk.cipherKey ∗ ClonedVecParts block o2 mk.macKey ∗ ptsTo (spFrame + 72#64) .full (leBytes64 outMksBuf) ∗ ptsTo (spFrame + 80#64) .full (leBytes64 (BitVec.ofNat 64 totBytes)) ∗ ptsTo (spFrame + 88#64) .full (leBytes64 (BitVec.ofNat 64 mk.cipherKey.length)) ∗ ptsToUninit (spFrame + 96#64) 4 ∗ ptsTo (spFrame + 100#64) .full (leBytes32 mk.index) ∗ ptsTo (spFrame + 104#64) .full (leBytes64 o1) ∗ heap pa2 sa2 ∗
        (ptsToU64 (srcElemPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcElemPtr + 56#64) dq b3 ∗ ptsToU64 (srcElemPtr + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗ (if c3 = 0 then emp else ptsTo b3 dq mk.iv ∗ if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 mk.iv.length) (c3 - mk.iv.length) ∗ srcBlock b3 c3 else emp) ∗
          ptsToU64 (srcElemPtr + 72#64) dq (BitVec.ofNat 64 c4) ∗ ptsToU64 (srcElemPtr + 80#64) dq b4 ∗ ptsToU64 (srcElemPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗ (if c4 = 0 then emp else ptsTo b4 dq mk.seed ∗ if dq = .full then ptsToUninit (b4 + BitVec.ofNat 64 mk.seed.length) (c4 - mk.seed.length) ∗ srcBlock b4 c4 else emp) ∗ SrcTail)) finalPost := by
  have hven_s3 := hpl.no_veneers protoChainCloneAtom.id 0x220; have hven_a3 := hpl.no_veneers protoChainCloneAtom.id 0x22c; have hven_m3 := hpl.no_veneers protoChainCloneAtom.id 0x240
  have hven_s4 := hpl.no_veneers protoChainCloneAtom.id 0x284; have hven_a4 := hpl.no_veneers protoChainCloneAtom.id 0x290; have hven_m4 := hpl.no_veneers protoChainCloneAtom.id 0x2a4
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hlt63 := max_malloc_req_lt_pow63
  let pa3 := pa2 - vecU8Cost innerPhys mk.iv; let sa3 := sa2 - vecU8Cost innerSlots mk.iv
  let pa4 := pa3 - vecU8Cost innerPhys mk.seed; let sa4 := sa3 - vecU8Cost innerSlots mk.seed
  let IvSeedSrc :=
    ptsToU64 (srcElemPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcElemPtr + 56#64) dq b3 ∗ ptsToU64 (srcElemPtr + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗ (if c3 = 0 then emp else ptsTo b3 dq mk.iv ∗ if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 mk.iv.length) (c3 - mk.iv.length) ∗ srcBlock b3 c3 else emp) ∗
    ptsToU64 (srcElemPtr + 72#64) dq (BitVec.ofNat 64 c4) ∗ ptsToU64 (srcElemPtr + 80#64) dq b4 ∗ ptsToU64 (srcElemPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗ (if c4 = 0 then emp else ptsTo b4 dq mk.seed ∗ if dq = .full then ptsToUninit (b4 + BitVec.ofNat 64 mk.seed.length) (c4 - mk.seed.length) ∗ srcBlock b4 c4 else emp) ∗ SrcTail
  have hstore : ∀ (rb4 : MachineRegs) (o3 o4 : BitVec 64),
      rb4.sp = spFrame → rb4.x29 = spFrame + 112#64 → rb4.x19 = outMksBuf → rb4.x26 = srcElemPtr → rb4.x27 = remLen → rb4.x28 = BitVec.ofNat 64 doneBytes →
      rb4.x25 = BitVec.ofNat 64 mk.macKey.length → rb4.x21 = o2 → rb4.x23 = BitVec.ofNat 64 mk.iv.length → rb4.x20 = o3 → rb4.x24 = BitVec.ofNat 64 mk.seed.length → rb4.x22 = o4 → SimdCsEq rb0 rb4 →
      Reaches onExit (pl.atomAddr protoChainCloneAtom.id + 0x15c#64)
        (ctx ∗ regsOwn rb4 ∗ StackBelow spFrame allocStackNeed ∗ ptsToUninit outElemPtr 104 ∗ ClonedVecParts block o1 mk.cipherKey ∗ ClonedVecParts block o2 mk.macKey ∗ ClonedVecParts block o3 mk.iv ∗ ClonedVecParts block o4 mk.seed ∗
          ptsTo (spFrame + 72#64) .full (leBytes64 outMksBuf) ∗ ptsTo (spFrame + 80#64) .full (leBytes64 (BitVec.ofNat 64 totBytes)) ∗ ptsTo (spFrame + 88#64) .full (leBytes64 (BitVec.ofNat 64 mk.cipherKey.length)) ∗ ptsToUninit (spFrame + 96#64) 4 ∗ ptsTo (spFrame + 100#64) .full (leBytes32 mk.index) ∗ ptsTo (spFrame + 104#64) .full (leBytes64 o1) ∗ heap pa4 sa4 ∗ IvSeedSrc) finalPost := by
    intro rb4 o3 o4 hsp4 hx29_4 hx19_4 hx26_4 hx27_4 hx28_4 hx25_4 hx21_4 hx23_4 hx20_4 hx24_4 hx22_4 hsimd4
    have hr4 : rb4 = { rb4 with sp := spFrame, x29 := spFrame + 112#64, x19 := outMksBuf, x26 := srcElemPtr, x27 := remLen, x28 := BitVec.ofNat 64 doneBytes, x25 := BitVec.ofNat 64 mk.macKey.length, x21 := o2, x23 := BitVec.ofNat 64 mk.iv.length, x20 := o3, x24 := BitVec.ofNat 64 mk.seed.length, x22 := o4 } := by
      cases rb4; dsimp only at hsp4 hx29_4 hx19_4 hx26_4 hx27_4 hx28_4 hx25_4 hx21_4 hx23_4 hx20_4 hx24_4 hx22_4 ⊢; rw [hsp4, hx29_4, hx19_4, hx26_4, hx27_4, hx28_4, hx25_4, hx21_4, hx23_4, hx20_4, hx24_4, hx22_4]
    rw [hr4]; sym_steps to 0x168; rw [houtE]; sym_steps to 0x194
    repeat rw [← ptsToU64_pair_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_forget_ptsTo (spFrame + 88#64) 8 (by sep_frame; exact Entails.rfl) (by simp) (reaches_forget_ptsTo (spFrame + 100#64) 4 (by sep_frame; exact Entails.rfl) (by simp) (reaches_forget_ptsTo (spFrame + 104#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_))
    refine reaches_merge_uninit (spFrame + 88#64) 8 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) (reaches_merge_uninit (spFrame + 88#64) 12 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) (reaches_merge_uninit (spFrame + 88#64) 16 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_))
    refine reaches_mat_uninit (outElemPtr + 100#64) 4 (by sep_frame; exact Entails.rfl) fun mkPad hmkPad => ?_
    have hpackOutMk : (ptsToU64 outElemPtr .full (BitVec.ofNat 64 mk.cipherKey.length) ∗ ptsToU64 (outElemPtr + 8#64) .full o1 ∗ ptsToU64 (outElemPtr + 16#64) .full (BitVec.ofNat 64 mk.cipherKey.length) ∗ ClonedVecParts block o1 mk.cipherKey ∗ ptsToU64 (outElemPtr + 24#64) .full (BitVec.ofNat 64 mk.macKey.length) ∗ ptsToU64 (outElemPtr + 32#64) .full o2 ∗ ptsToU64 (outElemPtr + 40#64) .full (BitVec.ofNat 64 mk.macKey.length) ∗ ClonedVecParts block o2 mk.macKey ∗ ptsToU64 (outElemPtr + 48#64) .full (BitVec.ofNat 64 mk.iv.length) ∗ ptsToU64 (outElemPtr + 56#64) .full o3 ∗ ptsToU64 (outElemPtr + 64#64) .full (BitVec.ofNat 64 mk.iv.length) ∗ ClonedVecParts block o3 mk.iv ∗ ptsToU64 (outElemPtr + 72#64) .full (BitVec.ofNat 64 mk.seed.length) ∗ ptsToU64 (outElemPtr + 80#64) .full o4 ∗ ptsToU64 (outElemPtr + 88#64) .full (BitVec.ofNat 64 mk.seed.length) ∗ ClonedVecParts block o4 mk.seed ∗ ptsTo (outElemPtr + 96#64) .full (leBytes32 mk.index) ∗ ptsTo (outElemPtr + 100#64) .full mkPad) ⊢ ProtoMessageKeyOwn block outElemPtr .full mk := by
      dsimp only [ProtoMessageKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ mkPad); rw [pure_eq_emp ⟨houtElem104, hmkPad⟩, emp_sepConj]
      have q1 := pack_clonedVecParts (block := block) (hdrPtr := outElemPtr) (outBuf := o1) (bs := mk.cipherKey) (by omega); have q2 := pack_clonedVecParts (block := block) (hdrPtr := outElemPtr + 24#64) (outBuf := o2) (bs := mk.macKey) (by rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega)
      have q3 := pack_clonedVecParts (block := block) (hdrPtr := outElemPtr + 48#64) (outBuf := o3) (bs := mk.iv) (by rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]; omega); have q4 := pack_clonedVecParts (block := block) (hdrPtr := outElemPtr + 72#64) (outBuf := o4) (bs := mk.seed) (by rw [BitVec.toNat_add, show (72#64 : BitVec 64).toNat = 72 from rfl, Nat.mod_eq_of_lt (by omega)]; omega)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at q2 q3 q4; sep_rw [q1]; sep_rw [q2]; sep_rw [q3]; sep_rw [q4]; sep_frame
    sep_rw [hpackOutMk]; sym_bind_regs rbN
    exact Reaches.mono_pre (by dsimp only [IvSeedSrc, pa4, sa4, pa3, sa3]; simp only [Nat.reduceAdd]; sep_frame) (hk_next rbN rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd4 rfl))
  have hstep4 : ∀ (rb3 : MachineRegs) (o3 : BitVec 64),
      rb3.sp = spFrame → rb3.x29 = spFrame + 112#64 → rb3.x19 = outMksBuf → rb3.x26 = srcElemPtr → rb3.x27 = remLen → rb3.x28 = BitVec.ofNat 64 doneBytes →
      rb3.x25 = BitVec.ofNat 64 mk.macKey.length → rb3.x21 = o2 → rb3.x23 = BitVec.ofNat 64 mk.iv.length → rb3.x20 = o3 → rb3.x24 = BitVec.ofNat 64 mk.seed.length → SimdCsEq rb0 rb3 →
      Reaches onExit (pl.atomAddr protoChainCloneAtom.id + if mk.seed.length = 0 then 0x158#64 else 0x280#64)
        (ctx ∗ regsOwn rb3 ∗ StackBelow spFrame allocStackNeed ∗ ptsToUninit outElemPtr 104 ∗ ClonedVecParts block o1 mk.cipherKey ∗ ClonedVecParts block o2 mk.macKey ∗ ClonedVecParts block o3 mk.iv ∗
          ptsTo (spFrame + 72#64) .full (leBytes64 outMksBuf) ∗ ptsTo (spFrame + 80#64) .full (leBytes64 (BitVec.ofNat 64 totBytes)) ∗ ptsTo (spFrame + 88#64) .full (leBytes64 (BitVec.ofNat 64 mk.cipherKey.length)) ∗ ptsToUninit (spFrame + 96#64) 4 ∗ ptsTo (spFrame + 100#64) .full (leBytes32 mk.index) ∗ ptsTo (spFrame + 104#64) .full (leBytes64 o1) ∗ heap pa3 sa3 ∗ IvSeedSrc) finalPost := by
    intro rb3 o3 s_sp s_29 s_19 s_26 s_27 s_28 s_25 s_21 s_23 s_20 s_24 hsimd_3
    have hr3 : rb3 = { rb3 with sp := spFrame, x29 := spFrame + 112#64, x19 := outMksBuf, x26 := srcElemPtr, x27 := remLen, x28 := BitVec.ofNat 64 doneBytes, x25 := BitVec.ofNat 64 mk.macKey.length, x21 := o2, x23 := BitVec.ofNat 64 mk.iv.length, x20 := o3, x24 := BitVec.ofNat 64 mk.seed.length } := by
      cases rb3; dsimp only at s_sp s_29 s_19 s_26 s_27 s_28 s_25 s_21 s_23 s_20 s_24 ⊢; rw [s_sp, s_29, s_19, s_26, s_27, s_28, s_25, s_21, s_23, s_20, s_24]
    by_cases hs0 : mk.seed.length = 0
    · have hs_nil : mk.seed = [] := List.eq_nil_of_length_eq_zero hs0
      rw [ite_true_of hs0, hr3]; sym_step; sym_bind_regs rb4
      have hp4 : pa4 = pa3 := by simp [pa4, vecU8Cost, hs0]
      have hs4 : sa4 = sa3 := by simp [sa4, vecU8Cost, hs0]
      have hc4_e : emp ⊢ ClonedVecParts block 1#64 mk.seed := hs_nil ▸ clonedVecParts_empty block
      exact Reaches.mono_pre (by dsimp only [IvSeedSrc]; rw [← hp4, ← hs4, ← emp_sepConj (heap pa4 sa4)]; sep_rw [hc4_e]; sep_frame)
        (hstore rb4 o3 1#64 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd_3 rfl))
    · have hc4_ne : c4 ≠ 0 := by omega
      rw [ite_false_of hs0, hr3]; dsimp only [IvSeedSrc]; simp only [hc4_ne, ↓reduceIte]
      sym_steps; sym_call hshim; have hs_a := simdCsEq_step hsimd_3 ‹CalleeSavedPreserved _ _›; sym_steps
      obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure_gen innerPhys innerSlots (pa := pa3) (sa := sa3) (by omega : 1 ≤ mk.seed.length) hsMax (by dsimp only [pa3, vecU8Cost] at hpa2 ⊢; simp only [hs0, ↓reduceIte] at hpa2 ⊢; omega) (by dsimp only [sa3, vecU8Cost] at hsa2 ⊢; simp only [hs0, ↓reduceIte] at hsa2 ⊢; omega)
      sym_call (hallocInner pa3 sa3); have hs_b := simdCsEq_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
      · let o4 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
        refine reaches_strip_alloc_pure (o := o4) (n := mk.seed.length) (by sep_frame; exact Entails.rfl) fun ho4Ne _ ho4Bnd => ?_; sym_steps
        obtain ⟨_, _, _⟩ := memcpy_u8_pure hsMax ho4Bnd (by omega)
        sym_call (memcpy_in_rt dq mk.seed hpl hrt); have hs_c := simdCsEq_step hs_b ‹CalleeSavedPreserved _ _›
        sym_steps to 0x15c; sym_bind_regs rb4
        have hp4 : pa4 = pa3 - innerPhys mk.seed.length := by simp [pa4, vecU8Cost, hs0]
        have hs4 : sa4 = sa3 - innerSlots mk.seed.length := by simp [sa4, vecU8Cost, hs0]
        have hc4_p := clonedVecParts_nonempty (block := block) (outBuf := o4) hs0 (by omega) ho4Ne ho4Bnd
        exact Reaches.mono_pre (by dsimp only [IvSeedSrc]; simp only [hc4_ne, ↓reduceIte, hp4, hs4]; sep_rw [hc4_p]; sep_frame)
          (hstore rb4 o3 o4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_c rfl))
  have hr2 : rb2 = { rb2 with sp := spFrame, x29 := spFrame + 112#64, x19 := outMksBuf, x26 := srcElemPtr, x27 := remLen, x28 := BitVec.ofNat 64 doneBytes, x25 := BitVec.ofNat 64 mk.macKey.length, x21 := o2, x23 := BitVec.ofNat 64 mk.iv.length } := by
    cases rb2; dsimp only at e_sp e_29 e_19 e_26 e_27 e_28 e_25 e_21 e_23 ⊢; rw [e_sp, e_29, e_19, e_26, e_27, e_28, e_25, e_21, e_23]
  by_cases hi0 : mk.iv.length = 0
  · have hi_nil : mk.iv = [] := List.eq_nil_of_length_eq_zero hi0
    rw [ite_true_of hi0, hr2]
    have hp3 : pa3 = pa2 := by simp [pa3, vecU8Cost, hi0]
    have hs3 : sa3 = sa2 := by simp [sa3, vecU8Cost, hi0]
    have hc3_e : emp ⊢ ClonedVecParts block 1#64 mk.iv := hi_nil ▸ clonedVecParts_empty block
    sym_steps to 0x27c; sym_branch hbr_s
    · have hs0 : mk.seed.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbr_s
      sym_bind_regs rb3; have hs4_step := hstep4 rb3 1#64 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd_2 rfl)
      rw [ite_true_of hs0] at hs4_step
      exact Reaches.mono_pre (by dsimp only [IvSeedSrc]; rw [← hp3, ← hs3, ← emp_sepConj (heap pa3 sa3)]; sep_rw [hc3_e]; sep_frame) hs4_step
    · have hs0 : mk.seed.length ≠ 0 := fun h0 => by simp [h0] at hbr_s
      sym_bind_regs rb3; have hs4_step := hstep4 rb3 1#64 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd_2 rfl)
      rw [ite_false_of hs0] at hs4_step
      exact Reaches.mono_pre (by dsimp only [IvSeedSrc]; rw [← hp3, ← hs3, ← emp_sepConj (heap pa3 sa3)]; sep_rw [hc3_e]; sep_frame) hs4_step
  · have hc3_ne : c3 ≠ 0 := by omega
    rw [ite_false_of hi0, hr2]; simp only [hc3_ne, ↓reduceIte]
    sym_steps; sym_call hshim; have hs_a := simdCsEq_step hsimd_2 ‹CalleeSavedPreserved _ _›; sym_steps
    obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure_gen innerPhys innerSlots (pa := pa2) (sa := sa2) (by omega : 1 ≤ mk.iv.length) hiMax (by dsimp only [vecU8Cost] at hpa2; simp only [hi0, ↓reduceIte] at hpa2; omega) (by dsimp only [vecU8Cost] at hsa2; simp only [hi0, ↓reduceIte] at hsa2; omega)
    sym_call (hallocInner pa2 sa2); have hs_b := simdCsEq_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
    · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
    · let o3 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
      refine reaches_strip_alloc_pure (o := o3) (n := mk.iv.length) (by sep_frame; exact Entails.rfl) fun ho3Ne _ ho3Bnd => ?_; sym_steps
      obtain ⟨_, _, _⟩ := memcpy_u8_pure hiMax ho3Bnd (by omega)
      sym_call (memcpy_in_rt dq mk.iv hpl hrt); have hs_c := simdCsEq_step hs_b ‹CalleeSavedPreserved _ _›
      have hp3 : pa3 = pa2 - innerPhys mk.iv.length := by simp [pa3, vecU8Cost, hi0]
      have hs3 : sa3 = sa2 - innerSlots mk.iv.length := by simp [sa3, vecU8Cost, hi0]
      have hc3_p := clonedVecParts_nonempty (block := block) (outBuf := o3) hi0 (by omega) ho3Ne ho3Bnd
      sym_steps to 0x248; sym_branch hbr_s
      · have hs0 : mk.seed.length ≠ 0 := fun h0 => by simp [h0] at hbr_s
        sym_bind_regs rb3; have hs4_step := hstep4 rb3 o3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_c rfl)
        rw [ite_false_of hs0] at hs4_step
        exact Reaches.mono_pre (by dsimp only [IvSeedSrc]; simp only [hc3_ne, ↓reduceIte, hp3, hs3]; sep_rw [hc3_p]; sep_frame) hs4_step
      · have hs0 : mk.seed.length = 0 := by simp only [bne_eq_false_iff_eq] at hbr_s; exact (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr_s)
        sym_step; sym_bind_regs rb3; have hs4_step := hstep4 rb3 o3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_c rfl)
        rw [ite_true_of hs0] at hs4_step
        exact Reaches.mono_pre (by dsimp only [IvSeedSrc]; simp only [hc3_ne, ↓reduceIte, hp3, hs3]; sep_rw [hc3_p]; sep_frame) hs4_step
set_option maxHeartbeats 400000 in
private theorem clone_mk_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block srcBlock : BitVec 64 → Nat → SepProp) (allocStackNeed : Nat)
    (innerPhys innerSlots : Nat → Nat) (dq : Dfrac)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded protoChainCloneAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hallocInner : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ innerPhys innerSlots pa sa allocStackNeed))
    (spFrame outMksBuf : BitVec 64) (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0) :
    ∀ (doneBytes : Nat) (rem : List ProtoMessageKeyData) (srcElemPtr : BitVec 64) (pa sa : Nat) (rb : MachineRegs) (Frame : SepProp) (finalPost : BitVec 64 → SepProp),
      rem ≠ [] → doneBytes + 104 * rem.length < 2 ^ 63 → outMksBuf.toNat + doneBytes + 104 * rem.length ≤ 2 ^ 64 →
      (∀ mk ∈ rem, ProtoMessageKeyCloneBounded mk) → mkSliceCost innerPhys rem ≤ pa → mkSliceCost innerSlots rem ≤ sa →
      rb.sp = spFrame → rb.x29 = spFrame + 112#64 → rb.x19 = outMksBuf → rb.x26 = srcElemPtr → rb.x27 = BitVec.ofNat 64 rem.length → rb.x28 = BitVec.ofNat 64 doneBytes → SimdCsEq rb0 rb →
      (∀ rb' : MachineRegs, rb'.sp = spFrame → rb'.x29 = spFrame + 112#64 → rb'.x19 = outMksBuf → SimdCsEq rb0 rb' →
        Reaches onExit (pl.atomAddr protoChainCloneAtom.id + 0x2b0#64)
          (ctx ∗ regsOwn rb' ∗ StackBelow spFrame allocStackNeed ∗ ProtoMessageKeySliceOwn block (outMksBuf + BitVec.ofNat 64 doneBytes) .full rem ∗ ProtoMessageKeySliceOwn srcBlock srcElemPtr dq rem ∗
            ptsTo (spFrame + 72#64) .full (leBytes64 outMksBuf) ∗ ptsTo (spFrame + 80#64) .full (leBytes64 (BitVec.ofNat 64 (doneBytes + 104 * rem.length))) ∗ ptsToUninit (spFrame + 88#64) 24 ∗ heap (pa - mkSliceCost innerPhys rem) (sa - mkSliceCost innerSlots rem) ∗ Frame) finalPost) →
      Reaches onExit (pl.atomAddr protoChainCloneAtom.id + 0x198#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame allocStackNeed ∗ ptsToUninit (outMksBuf + BitVec.ofNat 64 doneBytes) (104 * rem.length) ∗ ProtoMessageKeySliceOwn srcBlock srcElemPtr dq rem ∗
          ptsTo (spFrame + 72#64) .full (leBytes64 outMksBuf) ∗ ptsTo (spFrame + 80#64) .full (leBytes64 (BitVec.ofNat 64 (doneBytes + 104 * rem.length))) ∗ ptsToUninit (spFrame + 88#64) 24 ∗ heap pa sa ∗ Frame) finalPost
  | _, [], _, _, _, _, _, _, hne, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | doneBytes, mk :: mks, srcElemPtr, pa, sa, rb, Frame, finalPost, _, htot63, houtBnd, hallBnd, hpa, hsa, hsp, hx29, hx19, hx26, hx27, hx28, hsimd0, hcont => by
    have hven_s1 := hpl.no_veneers protoChainCloneAtom.id 0x1b4; have hven_a1 := hpl.no_veneers protoChainCloneAtom.id 0x1c0; have hven_m1 := hpl.no_veneers protoChainCloneAtom.id 0x1d4
    have hven_s2 := hpl.no_veneers protoChainCloneAtom.id 0x1e8; have hven_a2 := hpl.no_veneers protoChainCloneAtom.id 0x1f4; have hven_m2 := hpl.no_veneers protoChainCloneAtom.id 0x208
    have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
    have hlt63 := max_malloc_req_lt_pow63
    obtain ⟨hcMax, hmMax, hiMax, hsMax⟩ := hallBnd mk (List.mem_cons_self ..)
    have hrem63 : (mk :: mks).length < 2 ^ 63 := by simp only [List.length_cons] at htot63 ⊢; omega
    have htot_ne : BitVec.ofNat 64 (doneBytes + 104 * (mk :: mks).length) ≠ BitVec.ofNat 64 doneBytes := by
      intro heq; have ht := congrArg BitVec.toNat heq; rw [ofNat64_toNat (by omega), ofNat64_toNat (by simp only [List.length_cons] at htot63; omega)] at ht; simp only [List.length_cons] at ht; omega
    generalize houtE : outMksBuf + BitVec.ofNat 64 doneBytes = outElemPtr at hcont ⊢
    have houtElem104 : outElemPtr.toNat + 104 ≤ 2 ^ 64 := by
      rw [← houtE, BitVec.toNat_add, ofNat64_toNat (by simp only [List.length_cons] at htot63; omega), Nat.mod_eq_of_lt (by simp only [List.length_cons] at houtBnd; omega)]; simp only [List.length_cons] at houtBnd; omega
    have hcarve104 : ptsToUninit outElemPtr (104 * (mk :: mks).length) = (ptsToUninit outElemPtr 104 ∗ ptsToUninit (outElemPtr + 104#64) (104 * mks.length)) := by
      have htot_out : outElemPtr.toNat + 104 * (mk :: mks).length ≤ 2 ^ 64 := by
        rw [← houtE, BitVec.toNat_add, ofNat64_toNat (by simp only [List.length_cons] at htot63; omega), Nat.mod_eq_of_lt (by simp only [List.length_cons] at houtBnd; omega)]; exact houtBnd
      have := ptsToUninit_add (addr := outElemPtr) (m := 104) (n := 104 * mks.length) (by simp only [List.length_cons] at htot_out; omega)
      simpa [List.length_cons, Nat.mul_add, Nat.add_comm] using this
    dsimp only [ProtoMessageKeySliceOwn]; sep_rw [Entails.of_eq hcarve104]
    dsimp only [ProtoMessageKeyOwn, RustVecU8Own]
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ StackBelow spFrame allocStackNeed ∗
      (∃ₛ pad : List (BitVec 8), ⌜srcElemPtr.toNat + 104 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        (∃ₛ c : Nat, ∃ₛ b : BitVec 64, ⌜srcElemPtr.toNat + 24 ≤ 2 ^ 64 ∧ mk.cipherKey.length ≤ c ∧ c < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + c ≤ 2 ^ 64⌝ ∗ ptsToU64 srcElemPtr dq (BitVec.ofNat 64 c) ∗ ptsToU64 (srcElemPtr + 8#64) dq b ∗ ptsToU64 (srcElemPtr + 16#64) dq (BitVec.ofNat 64 mk.cipherKey.length) ∗ if c = 0 then emp else ptsTo b dq mk.cipherKey ∗ if dq = .full then ptsToUninit (b + BitVec.ofNat 64 mk.cipherKey.length) (c - mk.cipherKey.length) ∗ srcBlock b c else emp) ∗
        (∃ₛ c : Nat, ∃ₛ b : BitVec 64, ⌜(srcElemPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ mk.macKey.length ≤ c ∧ c < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + c ≤ 2 ^ 64⌝ ∗ ptsToU64 (srcElemPtr + 24#64) dq (BitVec.ofNat 64 c) ∗ ptsToU64 ((srcElemPtr + 24#64) + 8#64) dq b ∗ ptsToU64 ((srcElemPtr + 24#64) + 16#64) dq (BitVec.ofNat 64 mk.macKey.length) ∗ if c = 0 then emp else ptsTo b dq mk.macKey ∗ if dq = .full then ptsToUninit (b + BitVec.ofNat 64 mk.macKey.length) (c - mk.macKey.length) ∗ srcBlock b c else emp) ∗
        (∃ₛ c : Nat, ∃ₛ b : BitVec 64, ⌜(srcElemPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧ mk.iv.length ≤ c ∧ c < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + c ≤ 2 ^ 64⌝ ∗ ptsToU64 (srcElemPtr + 48#64) dq (BitVec.ofNat 64 c) ∗ ptsToU64 ((srcElemPtr + 48#64) + 8#64) dq b ∗ ptsToU64 ((srcElemPtr + 48#64) + 16#64) dq (BitVec.ofNat 64 mk.iv.length) ∗ if c = 0 then emp else ptsTo b dq mk.iv ∗ if dq = .full then ptsToUninit (b + BitVec.ofNat 64 mk.iv.length) (c - mk.iv.length) ∗ srcBlock b c else emp) ∗
        (∃ₛ c : Nat, ∃ₛ b : BitVec 64, ⌜(srcElemPtr + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ mk.seed.length ≤ c ∧ c < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + c ≤ 2 ^ 64⌝ ∗ ptsToU64 (srcElemPtr + 72#64) dq (BitVec.ofNat 64 c) ∗ ptsToU64 ((srcElemPtr + 72#64) + 8#64) dq b ∗ ptsToU64 ((srcElemPtr + 72#64) + 16#64) dq (BitVec.ofNat 64 mk.seed.length) ∗ if c = 0 then emp else ptsTo b dq mk.seed ∗ if dq = .full then ptsToUninit (b + BitVec.ofNat 64 mk.seed.length) (c - mk.seed.length) ∗ srcBlock b c else emp) ∗
        ptsToU32 (srcElemPtr + 96#64) dq mk.index ∗ ptsTo (srcElemPtr + 100#64) dq pad) ∗
      ptsToUninit outElemPtr 104 ∗ ptsToUninit (outElemPtr + 104#64) (104 * mks.length) ∗ ProtoMessageKeySliceOwn srcBlock (srcElemPtr + 104#64) dq mks ∗
      ptsTo (spFrame + 72#64) .full (leBytes64 outMksBuf) ∗ ptsTo (spFrame + 80#64) .full (leBytes64 (BitVec.ofNat 64 (doneBytes + 104 * (mk :: mks).length))) ∗ ptsToUninit (spFrame + 88#64) 24 ∗ heap pa sa ∗ Frame) (by sep_frame) ?_
    sym_open_inv as ⟨srcPad, c1, b1, c2, b2, c3, b3, c4, b4, hsrc104, hsrcPad, hs1_24, hle1, hc1_63, hne1, hbnd1, hs2_24, hle2, hc2_63, hne2, hbnd2, hs3_24, hle3, hc3_63, hne3, hbnd3, hs4_24, hle4, hc4_63, hne4, hbnd4⟩
    have hpackSrcMk : (ptsToU64 srcElemPtr dq (BitVec.ofNat 64 c1) ∗ ptsToU64 (srcElemPtr + 8#64) dq b1 ∗ ptsToU64 (srcElemPtr + 16#64) dq (BitVec.ofNat 64 mk.cipherKey.length) ∗ (if c1 = 0 then emp else ptsTo b1 dq mk.cipherKey ∗ if dq = .full then ptsToUninit (b1 + BitVec.ofNat 64 mk.cipherKey.length) (c1 - mk.cipherKey.length) ∗ srcBlock b1 c1 else emp) ∗ ptsToU64 (srcElemPtr + 24#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 ((srcElemPtr + 24#64) + 8#64) dq b2 ∗ ptsToU64 ((srcElemPtr + 24#64) + 16#64) dq (BitVec.ofNat 64 mk.macKey.length) ∗ (if c2 = 0 then emp else ptsTo b2 dq mk.macKey ∗ if dq = .full then ptsToUninit (b2 + BitVec.ofNat 64 mk.macKey.length) (c2 - mk.macKey.length) ∗ srcBlock b2 c2 else emp) ∗ ptsToU64 (srcElemPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 ((srcElemPtr + 48#64) + 8#64) dq b3 ∗ ptsToU64 ((srcElemPtr + 48#64) + 16#64) dq (BitVec.ofNat 64 mk.iv.length) ∗ (if c3 = 0 then emp else ptsTo b3 dq mk.iv ∗ if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 mk.iv.length) (c3 - mk.iv.length) ∗ srcBlock b3 c3 else emp) ∗ ptsToU64 (srcElemPtr + 72#64) dq (BitVec.ofNat 64 c4) ∗ ptsToU64 ((srcElemPtr + 72#64) + 8#64) dq b4 ∗ ptsToU64 ((srcElemPtr + 72#64) + 16#64) dq (BitVec.ofNat 64 mk.seed.length) ∗ (if c4 = 0 then emp else ptsTo b4 dq mk.seed ∗ if dq = .full then ptsToUninit (b4 + BitVec.ofNat 64 mk.seed.length) (c4 - mk.seed.length) ∗ srcBlock b4 c4 else emp) ∗ ptsToU32 (srcElemPtr + 96#64) dq mk.index ∗ ptsTo (srcElemPtr + 100#64) dq srcPad) ⊢ ProtoMessageKeyOwn srcBlock srcElemPtr dq mk := by
      dsimp only [ProtoMessageKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ srcPad); rw [pure_eq_emp ⟨hsrc104, hsrcPad⟩, emp_sepConj]
      have p1 := pack_rustVecU8Src (block := srcBlock) (ptr := srcElemPtr) (bufPtr := b1) (dq := dq) (cap := c1) (bs := mk.cipherKey) ⟨hs1_24, hle1, hc1_63, hne1, hbnd1⟩; have p2 := pack_rustVecU8Src (block := srcBlock) (ptr := srcElemPtr + 24#64) (bufPtr := b2) (dq := dq) (cap := c2) (bs := mk.macKey) ⟨hs2_24, hle2, hc2_63, hne2, hbnd2⟩
      have p3 := pack_rustVecU8Src (block := srcBlock) (ptr := srcElemPtr + 48#64) (bufPtr := b3) (dq := dq) (cap := c3) (bs := mk.iv) ⟨hs3_24, hle3, hc3_63, hne3, hbnd3⟩; have p4 := pack_rustVecU8Src (block := srcBlock) (ptr := srcElemPtr + 72#64) (bufPtr := b4) (dq := dq) (cap := c4) (bs := mk.seed) ⟨hs4_24, hle4, hc4_63, hne4, hbnd4⟩
      sep_rw [p1]; sep_rw [p2]; sep_rw [p3]; sep_rw [p4]; sep_frame
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpackSrcMk ⊢
    have hrb_in : rb = { rb with sp := spFrame, x29 := spFrame + 112#64, x19 := outMksBuf, x26 := srcElemPtr, x27 := BitVec.ofNat 64 (mk :: mks).length, x28 := BitVec.ofNat 64 doneBytes } := by
      cases rb; dsimp only at hsp hx29 hx19 hx26 hx27 hx28 ⊢; rw [hsp, hx29, hx19, hx26, hx27, hx28]
    rw [hrb_in]
    simp only [mkSliceCost, mkCost] at hpa hsa
    let pa1 := pa - vecU8Cost innerPhys mk.cipherKey; let sa1 := sa - vecU8Cost innerSlots mk.cipherKey
    let pa2 := pa1 - vecU8Cost innerPhys mk.macKey; let sa2 := sa1 - vecU8Cost innerSlots mk.macKey
    let pa4 := pa2 - vecU8Cost innerPhys mk.iv - vecU8Cost innerPhys mk.seed; let sa4 := sa2 - vecU8Cost innerSlots mk.iv - vecU8Cost innerSlots mk.seed
    let SrcRest :=
      ptsToU64 (srcElemPtr + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (srcElemPtr + 56#64) dq b3 ∗ ptsToU64 (srcElemPtr + 64#64) dq (BitVec.ofNat 64 mk.iv.length) ∗ (if c3 = 0 then emp else ptsTo b3 dq mk.iv ∗ if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 mk.iv.length) (c3 - mk.iv.length) ∗ srcBlock b3 c3 else emp) ∗
      ptsToU64 (srcElemPtr + 72#64) dq (BitVec.ofNat 64 c4) ∗ ptsToU64 (srcElemPtr + 80#64) dq b4 ∗ ptsToU64 (srcElemPtr + 88#64) dq (BitVec.ofNat 64 mk.seed.length) ∗ (if c4 = 0 then emp else ptsTo b4 dq mk.seed ∗ if dq = .full then ptsToUninit (b4 + BitVec.ofNat 64 mk.seed.length) (c4 - mk.seed.length) ∗ srcBlock b4 c4 else emp) ∗
      (ptsToU64 srcElemPtr dq (BitVec.ofNat 64 c1) ∗ ptsToU64 (srcElemPtr + 8#64) dq b1 ∗ ptsToU64 (srcElemPtr + 16#64) dq (BitVec.ofNat 64 mk.cipherKey.length) ∗ (if c1 = 0 then emp else ptsTo b1 dq mk.cipherKey ∗ if dq = .full then ptsToUninit (b1 + BitVec.ofNat 64 mk.cipherKey.length) (c1 - mk.cipherKey.length) ∗ srcBlock b1 c1 else emp) ∗
        ptsToU64 (srcElemPtr + 24#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 (srcElemPtr + 32#64) dq b2 ∗ ptsToU64 (srcElemPtr + 40#64) dq (BitVec.ofNat 64 mk.macKey.length) ∗ (if c2 = 0 then emp else ptsTo b2 dq mk.macKey ∗ if dq = .full then ptsToUninit (b2 + BitVec.ofNat 64 mk.macKey.length) (c2 - mk.macKey.length) ∗ srcBlock b2 c2 else emp) ∗
        ptsToU32 (srcElemPtr + 96#64) dq mk.index ∗ ptsTo (srcElemPtr + 100#64) dq srcPad ∗ ptsToUninit (outElemPtr + 104#64) (104 * mks.length) ∗ ProtoMessageKeySliceOwn srcBlock (srcElemPtr + 104#64) dq mks ∗ Frame)
    have hk_iter : ∀ rbN : MachineRegs, rbN.sp = spFrame → rbN.x29 = spFrame + 112#64 → rbN.x19 = outMksBuf → rbN.x26 = srcElemPtr + 104#64 → rbN.x27 = BitVec.ofNat 64 (mk :: mks).length - 1#64 → rbN.x28 = BitVec.ofNat 64 doneBytes + 104#64 → SimdCsEq rb0 rbN →
        Reaches onExit (pl.atomAddr protoChainCloneAtom.id + 0x194#64) (ctx ∗ regsOwn rbN ∗ StackBelow spFrame allocStackNeed ∗ ProtoMessageKeyOwn block outElemPtr .full mk ∗ ptsTo (spFrame + 72#64) .full (leBytes64 outMksBuf) ∗ ptsTo (spFrame + 80#64) .full (leBytes64 (BitVec.ofNat 64 (doneBytes + 104 * (mk :: mks).length))) ∗ ptsToUninit (spFrame + 88#64) 24 ∗ heap pa4 sa4 ∗ SrcRest) finalPost := by
      intro rbN n_sp n_29 n_19 n_26 n_27 n_28 hsimdN
      have hlen1 : (mk :: mks).length < 2 ^ 64 := by omega
      have hsub1 : BitVec.ofNat 64 (mk :: mks).length - 1#64 = BitVec.ofNat 64 mks.length := by
        apply BitVec.eq_of_toNat_eq
        have hle : 1#64 ≤ BitVec.ofNat 64 (mk :: mks).length := by rw [BitVec.le_def, ofNat64_toNat hlen1, show (1#64 : BitVec 64).toNat = 1 from rfl]; simp only [List.length_cons]; omega
        rw [BitVec.toNat_sub_of_le hle, ofNat64_toNat hlen1, show (1#64 : BitVec 64).toNat = 1 from rfl, ofNat64_toNat (by simp only [List.length_cons] at hlen1; omega)]; simp only [List.length_cons]; omega
      have hadd104 : BitVec.ofNat 64 doneBytes + 104#64 = BitVec.ofNat 64 (doneBytes + 104) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, ofNat64_toNat (by simp only [List.length_cons] at htot63; omega), show (104#64 : BitVec 64).toNat = 104 from rfl, Nat.mod_eq_of_lt (by simp only [List.length_cons] at htot63; omega), ofNat64_toNat (by simp only [List.length_cons] at htot63; omega)]
      rw [hsub1] at n_27; rw [hadd104] at n_28
      have hrN : rbN = { rbN with sp := spFrame, x29 := spFrame + 112#64, x19 := outMksBuf, x26 := srcElemPtr + 104#64, x27 := BitVec.ofNat 64 mks.length, x28 := BitVec.ofNat 64 (doneBytes + 104) } := by
        cases rbN; dsimp only at n_sp n_29 n_19 n_26 n_27 n_28 ⊢; rw [n_sp, n_29, n_19, n_26, n_27, n_28]
      rw [hrN]; dsimp only [SrcRest]; sep_rw [hpackSrcMk]
      cases mks with
      | nil =>
        simp only [List.length_nil] at *; sym_branch hbr_done
        sym_bind_regs rbEnd
        refine Reaches.mono_pre ?_ (hcont rbEnd rfl rfl rfl (simdCsEq_upd hsimdN rfl))
        dsimp only [ProtoMessageKeySliceOwn, mkSliceCost, mkCost, pa4, sa4, pa2, sa2, pa1, sa1]
        simp only [Nat.mul_zero, Nat.add_zero, ptsToUninit_zero, Nat.sub_sub]; sep_frame
      | cons mk2 mks2 =>
        have hlen_ne : (BitVec.ofNat 64 (mks2.length + 1) == 0#64) = false := by
          rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_zero_iff (by simp only [List.length_cons] at hrem63; omega)).mp hz; omega
        sym_branch hbr_done
        have htot_eq : doneBytes + 104 * (mk :: mk2 :: mks2).length = (doneBytes + 104) + 104 * (mk2 :: mks2).length := by simp only [List.length_cons]; omega
        have hout_next : outElemPtr + 104#64 = outMksBuf + BitVec.ofNat 64 (doneBytes + 104) := by rw [← houtE, BitVec.add_assoc, hadd104]
        rw [htot_eq, hout_next]
        refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ StackBelow spFrame allocStackNeed ∗ ptsToUninit (outMksBuf + BitVec.ofNat 64 (doneBytes + 104)) (104 * (mk2 :: mks2).length) ∗ ProtoMessageKeySliceOwn srcBlock (srcElemPtr + 104#64) dq (mk2 :: mks2) ∗ ptsTo (spFrame + 72#64) .full (leBytes64 outMksBuf) ∗ ptsTo (spFrame + 80#64) .full (leBytes64 (BitVec.ofNat 64 ((doneBytes + 104) + 104 * (mk2 :: mks2).length))) ∗ ptsToUninit (spFrame + 88#64) 24 ∗ heap pa4 sa4 ∗ (ProtoMessageKeyOwn block outElemPtr .full mk ∗ ProtoMessageKeyOwn srcBlock srcElemPtr dq mk ∗ Frame)) (by sep_frame) ?_
        exact clone_mk_loop heap block srcBlock allocStackNeed innerPhys innerSlots dq hpl hcode hrt hallocInner spFrame outMksBuf rb0 hsp_al (doneBytes + 104) (mk2 :: mks2) (srcElemPtr + 104#64) pa4 sa4 _ _ finalPost
          (List.cons_ne_nil _ _) (by omega) (by omega) (fun u hu => hallBnd u (List.mem_cons_of_mem _ hu))
          (by dsimp only [pa4, pa2, pa1]; omega) (by dsimp only [sa4, sa2, sa1]; omega) rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimdN rfl)
          (fun rb' e1 e2 e3 es => Reaches.mono_pre (by rw [← hout_next, ← htot_eq]; dsimp only [ProtoMessageKeySliceOwn, mkSliceCost, mkCost, pa4, sa4, pa2, sa2, pa1, sa1]; simp only [Nat.sub_sub]; sep_frame) (hcont rb' e1 e2 e3 es))
    have hstep2 : ∀ (rb1 : MachineRegs) (o1 : BitVec 64),
        rb1.sp = spFrame → rb1.x29 = spFrame + 112#64 → rb1.x19 = outMksBuf → rb1.x26 = srcElemPtr → rb1.x27 = BitVec.ofNat 64 (mk :: mks).length → rb1.x28 = BitVec.ofNat 64 doneBytes →
        rb1.x22 = BitVec.ofNat 64 mk.cipherKey.length → rb1.x24.truncate 32 = mk.index → rb1.x25 = BitVec.ofNat 64 mk.macKey.length → SimdCsEq rb0 rb1 →
        Reaches onExit (pl.atomAddr protoChainCloneAtom.id + if mk.macKey.length = 0 then 0x260#64 else 0x1e4#64)
          (ctx ∗ regsOwn rb1 ∗ StackBelow spFrame allocStackNeed ∗ ptsToUninit outElemPtr 104 ∗ ClonedVecParts block o1 mk.cipherKey ∗ ptsTo (spFrame + 72#64) .full (leBytes64 outMksBuf) ∗ ptsTo (spFrame + 80#64) .full (leBytes64 (BitVec.ofNat 64 (doneBytes + 104 * (mk :: mks).length))) ∗ ptsToUninit (spFrame + 88#64) 16 ∗ ptsTo (spFrame + 104#64) .full (leBytes64 o1) ∗ heap pa1 sa1 ∗ SrcRest) finalPost := by
      intro rb1 o1 e_sp e_29 e_19 e_26 e_27 e_28 e_22 e_24 e_25 hsimd_1
      have hr1 : rb1 = { rb1 with sp := spFrame, x29 := spFrame + 112#64, x19 := outMksBuf, x26 := srcElemPtr, x27 := BitVec.ofNat 64 (mk :: mks).length, x28 := BitVec.ofNat 64 doneBytes, x22 := BitVec.ofNat 64 mk.cipherKey.length, x25 := BitVec.ofNat 64 mk.macKey.length } := by
        cases rb1; dsimp only at e_sp e_29 e_19 e_26 e_27 e_28 e_22 e_25 ⊢; rw [e_sp, e_29, e_19, e_26, e_27, e_28, e_22, e_25]
      by_cases hm0 : mk.macKey.length = 0
      · have hm_nil : mk.macKey = [] := List.eq_nil_of_length_eq_zero hm0
        rw [ite_true_of hm0, hr1]; dsimp only [SrcRest]
        have hp2 : pa2 = pa1 := by simp [pa2, vecU8Cost, hm0]
        have hs2 : sa2 = sa1 := by simp [sa2, vecU8Cost, hm0]
        have hc2_e : emp ⊢ ClonedVecParts block 1#64 mk.macKey := hm_nil ▸ clonedVecParts_empty block
        sym_steps to 0x270; rw [e_24]; sym_branch hbr_i
        · have hi0 : mk.iv.length ≠ 0 := fun h0 => by simp [h0] at hbr_i
          sym_bind_regs rb2
          have hs3_step := clone_mk_tail heap block srcBlock allocStackNeed innerPhys innerSlots dq hpl hcode hrt hallocInner spFrame outMksBuf outElemPtr srcElemPtr rb0 hsp_al doneBytes (doneBytes + 104 * (mk :: mks).length) mk (BitVec.ofNat 64 (mk :: mks).length) pa2 sa2 houtE houtElem104 hiMax hsMax (by dsimp only [pa2, pa1]; omega) (by dsimp only [sa2, sa1]; omega) c3 c4 b3 b4 hle3 hc3_63 hbnd3 hle4 hc4_63 hbnd4 o1 1#64 rb2 _ finalPost rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd_1 rfl) hk_iter
          rw [ite_false_of hi0] at hs3_step
          exact Reaches.mono_pre (by rw [← hp2, ← hs2, ← emp_sepConj (heap pa2 sa2)]; sep_rw [hc2_e]; sep_frame) hs3_step
        · have hi0 : mk.iv.length = 0 := by simp only [bne_eq_false_iff_eq] at hbr_i; exact (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr_i)
          sym_bind_regs rb2
          have hs3_step := clone_mk_tail heap block srcBlock allocStackNeed innerPhys innerSlots dq hpl hcode hrt hallocInner spFrame outMksBuf outElemPtr srcElemPtr rb0 hsp_al doneBytes (doneBytes + 104 * (mk :: mks).length) mk (BitVec.ofNat 64 (mk :: mks).length) pa2 sa2 houtE houtElem104 hiMax hsMax (by dsimp only [pa2, pa1]; omega) (by dsimp only [sa2, sa1]; omega) c3 c4 b3 b4 hle3 hc3_63 hbnd3 hle4 hc4_63 hbnd4 o1 1#64 rb2 _ finalPost rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd_1 rfl) hk_iter
          rw [ite_true_of hi0] at hs3_step
          exact Reaches.mono_pre (by rw [← hp2, ← hs2, ← emp_sepConj (heap pa2 sa2)]; sep_rw [hc2_e]; sep_frame) hs3_step
      · have hc2_ne : c2 ≠ 0 := by omega
        rw [ite_false_of hm0, hr1]; dsimp only [SrcRest]; simp only [hc2_ne, ↓reduceIte]
        sym_steps; sym_call hshim; have hs_a := simdCsEq_step hsimd_1 ‹CalleeSavedPreserved _ _›; sym_steps
        obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure_gen innerPhys innerSlots (pa := pa1) (sa := sa1) (by omega : 1 ≤ mk.macKey.length) hmMax (by dsimp only [pa1, vecU8Cost] at hpa ⊢; simp only [hm0, ↓reduceIte] at hpa ⊢; omega) (by dsimp only [sa1, vecU8Cost] at hsa ⊢; simp only [hm0, ↓reduceIte] at hsa ⊢; omega)
        sym_call (hallocInner pa1 sa1); have hs_b := simdCsEq_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
        · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
        · let o2 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
          refine reaches_strip_alloc_pure (o := o2) (n := mk.macKey.length) (by sep_frame; exact Entails.rfl) fun ho2Ne _ ho2Bnd => ?_; sym_steps
          obtain ⟨_, _, _⟩ := memcpy_u8_pure hmMax ho2Bnd (by omega)
          sym_call (memcpy_in_rt dq mk.macKey hpl hrt); have hs_c := simdCsEq_step hs_b ‹CalleeSavedPreserved _ _›
          have hp2 : pa2 = pa1 - innerPhys mk.macKey.length := by simp [pa2, vecU8Cost, hm0]
          have hs2 : sa2 = sa1 - innerSlots mk.macKey.length := by simp [sa2, vecU8Cost, hm0]
          have hc2_p := clonedVecParts_nonempty (block := block) (outBuf := o2) hm0 (by omega) ho2Ne ho2Bnd
          sym_steps to 0x218; rw [e_24]; sym_branch hbr_i
          · have hi0 : mk.iv.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbr_i
            sym_bind_regs rb2
            have hs3_step := clone_mk_tail heap block srcBlock allocStackNeed innerPhys innerSlots dq hpl hcode hrt hallocInner spFrame outMksBuf outElemPtr srcElemPtr rb0 hsp_al doneBytes (doneBytes + 104 * (mk :: mks).length) mk (BitVec.ofNat 64 (mk :: mks).length) pa2 sa2 houtE houtElem104 hiMax hsMax (by dsimp only [pa2, pa1]; omega) (by dsimp only [sa2, sa1]; omega) c3 c4 b3 b4 hle3 hc3_63 hbnd3 hle4 hc4_63 hbnd4 o1 o2 rb2 _ finalPost rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_c rfl) hk_iter
            rw [ite_true_of hi0] at hs3_step
            exact Reaches.mono_pre (by simp only [hc2_ne, ↓reduceIte, hp2, hs2]; sep_rw [hc2_p]; sep_frame) hs3_step
          · have hi0 : mk.iv.length ≠ 0 := fun h0 => by simp [h0] at hbr_i
            sym_bind_regs rb2
            have hs3_step := clone_mk_tail heap block srcBlock allocStackNeed innerPhys innerSlots dq hpl hcode hrt hallocInner spFrame outMksBuf outElemPtr srcElemPtr rb0 hsp_al doneBytes (doneBytes + 104 * (mk :: mks).length) mk (BitVec.ofNat 64 (mk :: mks).length) pa2 sa2 houtE houtElem104 hiMax hsMax (by dsimp only [pa2, pa1]; omega) (by dsimp only [sa2, sa1]; omega) c3 c4 b3 b4 hle3 hc3_63 hbnd3 hle4 hc4_63 hbnd4 o1 o2 rb2 _ finalPost rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_c rfl) hk_iter
            rw [ite_false_of hi0] at hs3_step
            exact Reaches.mono_pre (by simp only [hc2_ne, ↓reduceIte, hp2, hs2]; sep_rw [hc2_p]; sep_frame) hs3_step
    sym_steps to 0x1a0; sym_branch hbr_eq
    · exfalso; simp only [beq_iff_eq] at hbr_eq; exact htot_ne hbr_eq
    · by_cases hc0 : mk.cipherKey.length = 0
      · have hc_nil : mk.cipherKey = [] := List.eq_nil_of_length_eq_zero hc0
        have hp1 : pa1 = pa := by simp [pa1, vecU8Cost, hc0]
        have hs1 : sa1 = sa := by simp [sa1, vecU8Cost, hc0]
        have hc1_e : emp ⊢ ClonedVecParts block 1#64 mk.cipherKey := hc_nil ▸ clonedVecParts_empty block
        sym_steps to 0x1ac; sym_branch hbr_c
        · sym_steps to 0x25c; sym_branch hbr_m
          · have hm0 : mk.macKey.length ≠ 0 := fun h0 => by simp [h0] at hbr_m
            sym_bind_regs rb1; have hs2_step := hstep2 rb1 1#64 rfl rfl rfl rfl rfl rfl rfl (ze64_trunc32 _) rfl (simdCsEq_upd hsimd0 rfl)
            rw [ite_false_of hm0] at hs2_step
            exact Reaches.mono_pre (by dsimp only [SrcRest]; rw [← hp1, ← hs1, ← emp_sepConj (heap pa1 sa1)]; sep_rw [hc1_e]; sep_frame) hs2_step
          · have hm0 : mk.macKey.length = 0 := by simp only [bne_eq_false_iff_eq] at hbr_m; exact (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr_m)
            sym_bind_regs rb1; have hs2_step := hstep2 rb1 1#64 rfl rfl rfl rfl rfl rfl rfl (ze64_trunc32 _) rfl (simdCsEq_upd hsimd0 rfl)
            rw [ite_true_of hm0] at hs2_step
            exact Reaches.mono_pre (by dsimp only [SrcRest]; rw [← hp1, ← hs1, ← emp_sepConj (heap pa1 sa1)]; sep_rw [hc1_e]; sep_frame) hs2_step
        · exfalso; simp [hc0] at hbr_c
      · have hc1_ne : c1 ≠ 0 := by omega
        simp only [hc1_ne, ↓reduceIte]
        sym_steps to 0x1ac; sym_branch hbr_c
        · exfalso; exact hc0 ((ofNat64_eq_zero_iff (by omega)).mp hbr_c)
        · sym_steps; sym_call hshim; have hs_a := simdCsEq_step hsimd0 ‹CalleeSavedPreserved _ _›; sym_steps
          obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure_gen innerPhys innerSlots (pa := pa) (sa := sa) (by omega : 1 ≤ mk.cipherKey.length) hcMax (by dsimp only [vecU8Cost] at hpa; simp only [hc0, ↓reduceIte] at hpa; omega) (by dsimp only [vecU8Cost] at hsa; simp only [hc0, ↓reduceIte] at hsa; omega)
          sym_call (hallocInner pa sa); have hs_b := simdCsEq_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
          · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
          · let o1 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
            refine reaches_strip_alloc_pure (o := o1) (n := mk.cipherKey.length) (by sep_frame; exact Entails.rfl) fun ho1Ne _ ho1Bnd => ?_; sym_steps
            obtain ⟨_, _, _⟩ := memcpy_u8_pure hcMax ho1Bnd (by omega)
            sym_call (memcpy_in_rt dq mk.cipherKey hpl hrt); have hs_c := simdCsEq_step hs_b ‹CalleeSavedPreserved _ _›
            have hp1 : pa1 = pa - innerPhys mk.cipherKey.length := by simp [pa1, vecU8Cost, hc0]
            have hs1 : sa1 = sa - innerSlots mk.cipherKey.length := by simp [sa1, vecU8Cost, hc0]
            have hc1_p := clonedVecParts_nonempty (block := block) (outBuf := o1) hc0 (by omega) ho1Ne ho1Bnd
            sym_steps to 0x1e0; sym_branch hbr_m
            · have hm0 : mk.macKey.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbr_m
              sym_bind_regs rb1; have hs2_step := hstep2 rb1 o1 rfl rfl rfl rfl rfl rfl rfl (ze64_trunc32 _) rfl (simdCsEq_upd hs_c rfl)
              rw [ite_true_of hm0] at hs2_step
              exact Reaches.mono_pre (by dsimp only [SrcRest]; simp only [hc1_ne, ↓reduceIte, hp1, hs1]; sep_rw [hc1_p]; sep_frame) hs2_step
            · have hm0 : mk.macKey.length ≠ 0 := fun h0 => by simp [h0] at hbr_m
              sym_bind_regs rb1; have hs2_step := hstep2 rb1 o1 rfl rfl rfl rfl rfl rfl rfl (ze64_trunc32 _) rfl (simdCsEq_upd hs_c rfl)
              rw [ite_false_of hm0] at hs2_step
              exact Reaches.mono_pre (by dsimp only [SrcRest]; simp only [hc1_ne, ↓reduceIte, hp1, hs1]; sep_rw [hc1_p]; sep_frame) hs2_step

/-! ## 2. `<session_structure::Chain as Clone>::clone` (`proto_chain_clone_stage4` & `proto_chain_clone_atom_ok`) -/
set_option maxHeartbeats 400000 in
private theorem proto_chain_clone_stage4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block srcBlock : BitVec 64 → Nat → SepProp) (allocStackNeed : Nat)
    (outerPhys outerSlots innerPhys innerSlots : Nat → Nat) (dq : Dfrac) (ch : ProtoChainData)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded protoChainCloneAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hallocOuter : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ outerPhys outerSlots pa sa allocStackNeed))
    (hallocInner : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ innerPhys innerSlots pa sa allocStackNeed))
    (rb0 : MachineRegs) (hsp_bound : 208 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 208#64).toNat % 16 = 0)
    (hsret104 : rb0.x0.toNat + 104 ≤ 2 ^ 64) (hmks104Max : 104 * ch.messageKeys.length ≤ MAX_MALLOC_REQ) (hmksAll : ∀ mk ∈ ch.messageKeys, ProtoMessageKeyCloneBounded mk)
    (physAvail slotsAvail pa3 sa3 : Nat) (hpa3_cost : pa3 - vecMkCost outerPhys innerPhys ch.messageKeys = physAvail - chainCost outerPhys innerPhys ch) (hsa3_cost : sa3 - vecMkCost outerSlots innerSlots ch.messageKeys = slotsAvail - chainCost outerSlots innerSlots ch)
    (hpa3_le : vecMkCost outerPhys innerPhys ch.messageKeys ≤ pa3) (hsa3_le : vecMkCost outerSlots innerSlots ch.messageKeys ≤ sa3)
    (c3 : Nat) (b3 : BitVec 64) (hle3 : ch.messageKeys.length ≤ c3) (SrcKeep : SepProp)
    (hpackSrcChain : (ptsToU64 (rb0.x1 + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (rb0.x1 + 56#64) dq b3 ∗ ptsToU64 (rb0.x1 + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗ (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗ if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ∗ SrcKeep) ⊢ ProtoChainOwn srcBlock rb0.x1 dq ch)
    (rb3 : MachineRegs) (o1 o2 wCkCap wCkBuf : BitVec 64) (wCkIdx : BitVec 32)
    (e_sp : rb3.sp = rb0.sp - 208#64) (e_29 : rb3.x29 = (rb0.sp - 208#64) + 112#64) (e_19 : rb3.x19 = rb0.x0) (e_26 : rb3.x26 = rb0.x1)
    (e_21 : rb3.x21 = BitVec.ofNat 64 ch.senderRatchetKey.length) (e_22 : rb3.x22 = o1) (e_23 : rb3.x23 = BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (e_24 : rb3.x24 = o2)
    (e_25 : rb3.x25 = wCkCap) (e_28 : rb3.x28 = wCkBuf) (e_27 : rb3.x27.truncate 32 = wCkIdx) (e_20 : rb3.x20 = BitVec.ofNat 64 ch.messageKeys.length) (hsimd3 : SimdCsEq rb0 rb3) :
    let spF := rb0.sp - 208#64
    Reaches onExit (pl.atomAddr protoChainCloneAtom.id + if ch.messageKeys.length = 0 then 0x2dc#64 else 0x104#64)
      (ctx ∗ regsOwn rb3 ∗ StackBelow spF allocStackNeed ∗ ptsToUninit rb0.x0 104 ∗ ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗ ClonedOptCkParts block wCkCap wCkBuf wCkIdx ch.chainKey ∗
        ptsToUninit spF 64 ∗ ptsTo (spF + 64#64) .full (leBytes64 (BitVec.ofNat 64 ch.messageKeys.length)) ∗ ptsToUninit (spF + 72#64) 40 ∗
        (ptsTo (spF + 112#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ ptsTo (spF + 128#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗ ptsTo (spF + 144#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗ ptsTo (spF + 160#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗ ptsTo (spF + 176#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗ ptsTo (spF + 192#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ∗
        (ptsToU64 (rb0.x1 + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (rb0.x1 + 56#64) dq b3 ∗ ptsToU64 (rb0.x1 + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗ (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗ if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ∗ SrcKeep) ∗ heap pa3 sa3)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (208 + allocStackNeed) ∗ (ProtoChainOwn block rb0.x0 .full ch ∗ ProtoChainOwn srcBlock rb0.x1 dq ch ∗ heap (physAvail - chainCost outerPhys innerPhys ch) (slotsAvail - chainCost outerSlots innerSlots ch))) := by
  intro spF
  have hven_s4 := hpl.no_veneers protoChainCloneAtom.id 0x124; have hven_a4 := hpl.no_veneers protoChainCloneAtom.id 0x130
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hlt63 := max_malloc_req_lt_pow63
  let pa4 := pa3 - vecMkCost outerPhys innerPhys ch.messageKeys; let sa4 := sa3 - vecMkCost outerSlots innerSlots ch.messageKeys
  let SavedRegs : SepProp := ptsTo (spF + 112#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ ptsTo (spF + 128#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗ ptsTo (spF + 144#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗ ptsTo (spF + 160#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗ ptsTo (spF + 176#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗ ptsTo (spF + 192#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)
  let MkSrc : SepProp := ptsToU64 (rb0.x1 + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (rb0.x1 + 56#64) dq b3 ∗ ptsToU64 (rb0.x1 + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗ (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗ if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ∗ SrcKeep
  let FinalPost : BitVec 64 → SepProp := fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (208 + allocStackNeed) ∗ (ProtoChainOwn block rb0.x0 .full ch ∗ ProtoChainOwn srcBlock rb0.x1 dq ch ∗ heap (physAvail - chainCost outerPhys innerPhys ch) (slotsAvail - chainCost outerSlots innerSlots ch))
  have hepilogue : ∀ (rbE : MachineRegs) (oMks : BitVec 64),
      rbE.sp = spF → rbE.x29 = spF + 112#64 → rbE.x19 = rb0.x0 → rbE.x21 = BitVec.ofNat 64 ch.senderRatchetKey.length → rbE.x22 = o1 →
      rbE.x23 = BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length → rbE.x24 = o2 → rbE.x25 = wCkCap → rbE.x28 = wCkBuf → rbE.x27.truncate 32 = wCkIdx → rbE.x9 = oMks → SimdCsEq rb0 rbE →
      Reaches onExit (pl.atomAddr protoChainCloneAtom.id + 0x2e0#64)
        (ctx ∗ regsOwn rbE ∗ StackBelow spF allocStackNeed ∗ ptsToUninit rb0.x0 104 ∗ ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗ ClonedOptCkParts block wCkCap wCkBuf wCkIdx ch.chainKey ∗ ClonedVecMkParts block oMks ch.messageKeys ∗ ptsToUninit spF 64 ∗ ptsTo (spF + 64#64) .full (leBytes64 (BitVec.ofNat 64 ch.messageKeys.length)) ∗ ptsToUninit (spF + 72#64) 40 ∗ SavedRegs ∗ MkSrc ∗ heap pa4 sa4) FinalPost := by
    intro rbE oMks s_sp s_29 s_19 s_21 s_22 s_23 s_24 s_25 s_28 s_27 s_9 hsimdE
    have hrE : rbE = { rbE with sp := spF, x29 := spF + 112#64, x19 := rb0.x0, x21 := BitVec.ofNat 64 ch.senderRatchetKey.length, x22 := o1, x23 := BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length, x24 := o2, x25 := wCkCap, x28 := wCkBuf, x9 := oMks } := by
      cases rbE; dsimp only at s_sp s_29 s_19 s_21 s_22 s_23 s_24 s_25 s_28 s_9 ⊢; rw [s_sp, s_29, s_19, s_21, s_22, s_23, s_24, s_25, s_28, s_9]
    rw [hrE]; dsimp only [SavedRegs, spF, FinalPost]; sym_steps; sym_stack_free
    repeat rw [← ptsToU64_pair_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [s_27]
    refine reaches_mat_uninit (rb0.x0 + 100#64) 4 (by sep_frame; exact Entails.rfl) fun outCkPad houtCkPad => ?_
    obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hsimdE; sym_ret
    have q1 := pack_clonedVecParts (block := block) (hdrPtr := rb0.x0) (outBuf := o1) (bs := ch.senderRatchetKey) (by omega); have q2 := pack_clonedVecParts (block := block) (hdrPtr := rb0.x0 + 24#64) (outBuf := o2) (bs := ch.senderRatchetKeyPrivate) (by rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega)
    have q3 := pack_clonedVecMkParts (block := block) (hdrPtr := rb0.x0 + 48#64) (outBuf := oMks) (mks := ch.messageKeys) (by rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]; omega); have q4 := pack_clonedOptCkParts (block := block) (hdrPtr := rb0.x0 + 72#64) (wCap := wCkCap) (wBuf := wCkBuf) (wIdx := wCkIdx) (pad := outCkPad) (opt := ch.chainKey) (by rw [BitVec.toNat_add, show (72#64 : BitVec 64).toNat = 72 from rfl, Nat.mod_eq_of_lt (by omega)]; omega) houtCkPad
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at q2 q3 q4
    rw [show pa4 = physAvail - chainCost outerPhys innerPhys ch from hpa3_cost, show sa4 = slotsAvail - chainCost outerSlots innerSlots ch from hsa3_cost]
    have hpackDst : (ptsToU64 rb0.x0 .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗ ptsToU64 (rb0.x0 + 8#64) .full o1 ∗ ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗ ClonedVecParts block o1 ch.senderRatchetKey ∗ ptsToU64 (rb0.x0 + 24#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗ ptsToU64 (rb0.x0 + 32#64) .full o2 ∗ ptsToU64 (rb0.x0 + 40#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗ ptsToU64 (rb0.x0 + 48#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗ ptsToU64 (rb0.x0 + 56#64) .full oMks ∗ ptsToU64 (rb0.x0 + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗ ClonedVecMkParts block oMks ch.messageKeys ∗ ptsToU64 (rb0.x0 + 72#64) .full wCkCap ∗ ptsToU64 (rb0.x0 + 80#64) .full wCkBuf ∗ ptsToU64 (rb0.x0 + 88#64) .full wCkCap ∗ ptsTo (rb0.x0 + 96#64) .full (leBytes32 wCkIdx) ∗ ptsTo (rb0.x0 + 100#64) .full outCkPad ∗ ClonedOptCkParts block wCkCap wCkBuf wCkIdx ch.chainKey) ⊢ ProtoChainOwn block rb0.x0 .full ch := by
      dsimp only [ProtoChainOwn]; rw [pure_eq_emp hsret104, emp_sepConj]; sep_rw [q1]; sep_rw [q2]; sep_rw [q3]; sep_rw [q4]; sep_frame
    dsimp only [MkSrc]; sep_rw [hpackDst]; sep_rw [hpackSrcChain]; sep_frame
  have hr3 : rb3 = { rb3 with sp := spF, x29 := spF + 112#64, x19 := rb0.x0, x26 := rb0.x1, x21 := BitVec.ofNat 64 ch.senderRatchetKey.length, x22 := o1, x23 := BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length, x24 := o2, x25 := wCkCap, x28 := wCkBuf, x20 := BitVec.ofNat 64 ch.messageKeys.length } := by
    cases rb3; dsimp only at e_sp e_29 e_19 e_26 e_21 e_22 e_23 e_24 e_25 e_28 e_20 ⊢; rw [e_sp, e_29, e_19, e_26, e_21, e_22, e_23, e_24, e_25, e_28, e_20]
  by_cases hm0 : ch.messageKeys.length = 0
  · have hm_nil : ch.messageKeys = [] := List.eq_nil_of_length_eq_zero hm0
    rw [ite_true_of hm0, hr3]; sym_step; sym_bind_regs rbE
    have hp4 : pa4 = pa3 := by simp [pa4, vecMkCost, hm0]
    have hs4 : sa4 = sa3 := by simp [sa4, vecMkCost, hm0]
    have hmk_e : emp ⊢ ClonedVecMkParts block 8#64 ch.messageKeys := by
      rw [hm_nil]; dsimp only [ClonedVecMkParts]; rw [pure_eq_emp ⟨by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]; simp only [List.length_nil, ↓reduceIte]; exact Entails.rfl
    exact Reaches.mono_pre (by dsimp only [SavedRegs, MkSrc]; rw [← hp4, ← hs4, ← emp_sepConj (heap pa4 sa4)]; sep_rw [hmk_e]; sep_frame)
      (hepilogue rbE 8#64 rfl rfl rfl rfl rfl rfl rfl rfl rfl e_27 rfl (simdCsEq_upd hsimd3 rfl))
  · have hc3_ne : c3 ≠ 0 := by omega
    have h104_lt63 : 104 * ch.messageKeys.length < 2 ^ 63 := by omega
    have h104_tn : (BitVec.ofNat 64 (104 * ch.messageKeys.length)).toNat = 104 * ch.messageKeys.length := ofNat64_toNat (by omega)
    rw [ite_false_of hm0, hr3]; simp only [hc3_ne, ↓reduceIte]
    sym_steps; rw [e_27]; sym_call hshim; have hs_a := simdCsEq_step hsimd3 ‹CalleeSavedPreserved _ _›; sym_steps
    rw [mul_104_bv (by omega)]
    have hpure_alloc : 1 ≤ (BitVec.ofNat 64 (104 * ch.messageKeys.length)).toNat ∧ (BitVec.ofNat 64 (104 * ch.messageKeys.length)).toNat ≤ MAX_MALLOC_REQ ∧ (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 16 ∧ (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ (BitVec.ofNat 64 (104 * ch.messageKeys.length)).toNat ∧ outerPhys (BitVec.ofNat 64 (104 * ch.messageKeys.length)).toNat ≤ pa3 ∧ outerSlots (BitVec.ofNat 64 (104 * ch.messageKeys.length)).toNat ≤ sa3 := by
      rw [h104_tn, show (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat = 8 from rfl]
      dsimp only [vecMkCost] at hpa3_le hsa3_le; simp only [hm0, ↓reduceIte] at hpa3_le hsa3_le
      exact ⟨by omega, hmks104Max, by decide, by omega, by omega, by omega⟩
    obtain ⟨_, _, _, _, _, _⟩ := hpure_alloc
    sym_call (hallocOuter pa3 sa3); have hs_b := simdCsEq_step hs_a ‹CalleeSavedPreserved _ _›
    sym_steps to 0x138; sym_branch hbr_oom
    · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
    · let outMksBuf := rb_ret.x0; rw [h104_tn]
      refine reaches_strip_alloc_pure (o := outMksBuf) (n := 104 * ch.messageKeys.length) (by sep_frame; exact Entails.rfl) fun hmksNe hmksAl16 hmksBnd => ?_
      sym_steps to 0x198; rw [mul_104_bv (by omega)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_bind_regs rbLoop
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn rbLoop ∗ StackBelow spF allocStackNeed ∗ ptsToUninit (outMksBuf + BitVec.ofNat 64 0) (104 * ch.messageKeys.length) ∗ ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗ ptsTo (spF + 72#64) .full (leBytes64 outMksBuf) ∗ ptsTo (spF + 80#64) .full (leBytes64 (BitVec.ofNat 64 (0 + 104 * ch.messageKeys.length))) ∗ ptsToUninit (spF + 88#64) 24 ∗ heap (pa3 - outerPhys (104 * ch.messageKeys.length)) (sa3 - outerSlots (104 * ch.messageKeys.length)) ∗ (ptsToUninit rb0.x0 104 ∗ ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗ ClonedOptCkParts block wCkCap wCkBuf wCkIdx ch.chainKey ∗ block outMksBuf (104 * ch.messageKeys.length) ∗ ptsTo spF .full (leBytes64 wCkBuf) ∗ ptsToUninit (spF + 8#64) 4 ∗ ptsTo (spF + 12#64) .full (leBytes32 wCkIdx) ∗ ptsTo (spF + 16#64) .full (leBytes64 wCkCap ++ leBytes64 o2) ∗ ptsTo (spF + 32#64) .full (leBytes64 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ++ leBytes64 o1) ∗ ptsTo (spF + 48#64) .full (leBytes64 (BitVec.ofNat 64 ch.senderRatchetKey.length) ++ leBytes64 rb0.x0) ∗ ptsTo (spF + 64#64) .full (leBytes64 (BitVec.ofNat 64 ch.messageKeys.length)) ∗ SavedRegs ∗ ptsToU64 (rb0.x1 + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (rb0.x1 + 56#64) dq b3 ∗ ptsToU64 (rb0.x1 + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗ (if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ∗ SrcKeep))
        (by dsimp only [SavedRegs]; simp only [Nat.zero_add, BitVec.add_zero]; sep_frame) ?_
      exact clone_mk_loop heap block srcBlock allocStackNeed innerPhys innerSlots dq hpl hcode hrt hallocInner spF outMksBuf rb0 hsp_al 0 ch.messageKeys b3
        (pa3 - outerPhys (104 * ch.messageKeys.length)) (sa3 - outerSlots (104 * ch.messageKeys.length)) rbLoop _ _
        (fun hnil => hm0 (by simp [hnil])) (by omega) (by omega) hmksAll
        (by dsimp only [vecMkCost] at hpa3_le; simp only [hm0, ↓reduceIte] at hpa3_le; omega)
        (by dsimp only [vecMkCost] at hsa3_le; simp only [hm0, ↓reduceIte] at hsa3_le; omega)
        rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_b rfl)
        (fun rbDone e_spD e_29D e_19D hsimdD => by
          have hrD : rbDone = { rbDone with sp := spF, x29 := spF + 112#64, x19 := outMksBuf } := by cases rbDone; dsimp only at e_spD e_29D e_19D ⊢; rw [e_spD, e_29D, e_19D]
          rw [hrD]; simp only [Nat.zero_add, BitVec.add_zero]; sym_steps to 0x2e0
          refine reaches_forget_ptsTo spF 8 (by sep_frame; exact Entails.rfl) (by simp) (reaches_forget_ptsTo (spF + 12#64) 4 (by sep_frame; exact Entails.rfl) (by simp) (reaches_forget_ptsTo (spF + 16#64) 16 (by sep_frame; exact Entails.rfl) (by simp) (reaches_forget_ptsTo (spF + 32#64) 16 (by sep_frame; exact Entails.rfl) (by simp) (reaches_forget_ptsTo (spF + 48#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_))))
          refine reaches_merge_uninit spF 8 4 (by decide) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit spF 12 4 (by decide) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit spF 16 16 (by decide) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit spF 32 16 (by decide) (by sep_frame; exact Entails.rfl) (reaches_merge_uninit spF 48 16 (by decide) (by sep_frame; exact Entails.rfl) ?_))))
          refine reaches_forget_ptsTo (spF + 72#64) 8 (by sep_frame; exact Entails.rfl) (by simp) (reaches_forget_ptsTo (spF + 80#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_)
          refine reaches_merge_uninit (spF + 72#64) 8 8 (by decide) (by rw [show (spF + 72#64) + BitVec.ofNat 64 8 = spF + 80#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (spF + 72#64) 16 24 (by decide) (by rw [show (spF + 72#64) + BitVec.ofNat 64 16 = spF + 88#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
          have hpackMks : (ProtoMessageKeySliceOwn block outMksBuf .full ch.messageKeys ∗ block outMksBuf (104 * ch.messageKeys.length)) ⊢ ClonedVecMkParts block outMksBuf ch.messageKeys := by
            dsimp only [ClonedVecMkParts]; rw [pure_eq_emp ⟨by omega, h104_lt63, hmksNe, by omega, hmksBnd⟩, emp_sepConj]; simp only [hm0, ↓reduceIte]; exact Entails.rfl
          have hp4_eq : pa3 - outerPhys (104 * ch.messageKeys.length) - mkSliceCost innerPhys ch.messageKeys = pa4 := by simp [pa4, vecMkCost, hm0, Nat.sub_sub]
          have hs4_eq : sa3 - outerSlots (104 * ch.messageKeys.length) - mkSliceCost innerSlots ch.messageKeys = sa4 := by simp [sa4, vecMkCost, hm0, Nat.sub_sub]
          rw [hp4_eq, hs4_eq]; sym_bind_regs rbE
          refine Reaches.mono_pre ?_ (hepilogue rbE outMksBuf rfl rfl rfl rfl rfl rfl rfl rfl rfl (ze64_trunc32 _) rfl (simdCsEq_upd hsimdD rfl))
          dsimp only [MkSrc]; simp only [hc3_ne, ↓reduceIte]; sep_rw [hpackMks]; sep_frame)
set_option maxHeartbeats 400000 in
private theorem proto_chain_clone_stage3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block srcBlock : BitVec 64 → Nat → SepProp) (allocStackNeed : Nat)
    (outerPhys outerSlots innerPhys innerSlots : Nat → Nat) (dq : Dfrac) (ch : ProtoChainData)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded protoChainCloneAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hallocOuter : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ outerPhys outerSlots pa sa allocStackNeed))
    (hallocInner : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ innerPhys innerSlots pa sa allocStackNeed))
    (rb0 : MachineRegs) (hsp_bound : 208 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 208#64).toNat % 16 = 0)
    (hsret104 : rb0.x0.toNat + 104 ≤ 2 ^ 64) (hckMax : match ch.chainKey with | none => True | some ck => ck.key.length ≤ MAX_MALLOC_REQ)
    (hmks104Max : 104 * ch.messageKeys.length ≤ MAX_MALLOC_REQ) (hmksAll : ∀ mk ∈ ch.messageKeys, ProtoMessageKeyCloneBounded mk)
    (physAvail slotsAvail pa2 sa2 : Nat)
    (hpa2_cost : pa2 - optCkCost outerPhys ch.chainKey - vecMkCost outerPhys innerPhys ch.messageKeys = physAvail - chainCost outerPhys innerPhys ch)
    (hsa2_cost : sa2 - optCkCost outerSlots ch.chainKey - vecMkCost outerSlots innerSlots ch.messageKeys = slotsAvail - chainCost outerSlots innerSlots ch)
    (hpa2_le : optCkCost outerPhys ch.chainKey + vecMkCost outerPhys innerPhys ch.messageKeys ≤ pa2)
    (hsa2_le : optCkCost outerSlots ch.chainKey + vecMkCost outerSlots innerSlots ch.messageKeys ≤ sa2)
    (c3 : Nat) (b3 : BitVec 64) (hle3 : ch.messageKeys.length ≤ c3) (Src12 : SepProp)
    (hpackSrcChain : (ptsToU64 (rb0.x1 + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (rb0.x1 + 56#64) dq b3 ∗ ptsToU64 (rb0.x1 + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗ (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗ if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ∗ (Src12 ∗ OptProtoChainKeyOwn srcBlock (rb0.x1 + 72#64) dq ch.chainKey)) ⊢ ProtoChainOwn srcBlock rb0.x1 dq ch)
    (rb2 : MachineRegs) (o1 o2 : BitVec 64)
    (e_sp : rb2.sp = rb0.sp - 208#64) (e_29 : rb2.x29 = (rb0.sp - 208#64) + 112#64) (e_19 : rb2.x19 = rb0.x0) (e_26 : rb2.x26 = rb0.x1)
    (e_21 : rb2.x21 = BitVec.ofNat 64 ch.senderRatchetKey.length) (e_22 : rb2.x22 = o1) (e_23 : rb2.x23 = BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (e_24 : rb2.x24 = o2) (hsimd2 : SimdCsEq rb0 rb2) :
    let spF := rb0.sp - 208#64
    Reaches onExit (pl.atomAddr protoChainCloneAtom.id + match ch.chainKey with | none => 0xf4#64 | some _ => 0x94#64)
      (ctx ∗ regsOwn rb2 ∗ StackBelow spF allocStackNeed ∗ ptsToUninit rb0.x0 104 ∗ ClonedVecParts block o1 ch.senderRatchetKey ∗ ClonedVecParts block o2 ch.senderRatchetKeyPrivate ∗ ptsToUninit spF 112 ∗
        (ptsTo (spF + 112#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ ptsTo (spF + 128#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗ ptsTo (spF + 144#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗ ptsTo (spF + 160#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗ ptsTo (spF + 176#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗ ptsTo (spF + 192#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ∗
        (ptsToU64 (rb0.x1 + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (rb0.x1 + 56#64) dq b3 ∗ ptsToU64 (rb0.x1 + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗ (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗ if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ∗ (Src12 ∗ OptProtoChainKeyOwn srcBlock (rb0.x1 + 72#64) dq ch.chainKey)) ∗ heap pa2 sa2)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (208 + allocStackNeed) ∗ (ProtoChainOwn block rb0.x0 .full ch ∗ ProtoChainOwn srcBlock rb0.x1 dq ch ∗ heap (physAvail - chainCost outerPhys innerPhys ch) (slotsAvail - chainCost outerSlots innerSlots ch))) := by
  intro spF
  have hven_s3 := hpl.no_veneers protoChainCloneAtom.id 0xa4; have hven_a3 := hpl.no_veneers protoChainCloneAtom.id 0xb0; have hven_m3 := hpl.no_veneers protoChainCloneAtom.id 0xc4
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hlt63 := max_malloc_req_lt_pow63
  let pa3 := pa2 - optCkCost outerPhys ch.chainKey; let sa3 := sa2 - optCkCost outerSlots ch.chainKey
  let SrcKeep := Src12 ∗ OptProtoChainKeyOwn srcBlock (rb0.x1 + 72#64) dq ch.chainKey
  have hpa3_le : vecMkCost outerPhys innerPhys ch.messageKeys ≤ pa3 := by dsimp only [pa3]; omega
  have hsa3_le : vecMkCost outerSlots innerSlots ch.messageKeys ≤ sa3 := by dsimp only [sa3]; omega
  have hr2 : rb2 = { rb2 with sp := spF, x29 := spF + 112#64, x19 := rb0.x0, x26 := rb0.x1, x21 := BitVec.ofNat 64 ch.senderRatchetKey.length, x22 := o1, x23 := BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length, x24 := o2 } := by
    cases rb2; dsimp only at e_sp e_29 e_19 e_26 e_21 e_22 e_23 e_24 ⊢; rw [e_sp, e_29, e_19, e_26, e_21, e_22, e_23, e_24]
  cases hck : ch.chainKey with
  | none =>
    rw [hr2]
    have hp3 : pa3 = pa2 := by simp [pa3, optCkCost, hck]
    have hs3 : sa3 = sa2 := by simp [sa3, optCkCost, hck]
    have hck_n : emp ⊢ ClonedOptCkParts block vecNoneNicheWord rb2.x28 (rb2.x27.truncate 32) none := by
      dsimp only [ClonedOptCkParts]; rw [pure_eq_emp rfl]; exact Entails.rfl
    sym_steps to 0x100
    sym_branch hbr_m
    · have hm0 : ch.messageKeys.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbr_m
      sym_bind_regs rb3
      have hs4_step := proto_chain_clone_stage4 heap block srcBlock allocStackNeed outerPhys outerSlots innerPhys innerSlots dq ch hpl hcode hrt hallocOuter hallocInner rb0 hsp_bound hsp_al hsret104 hmks104Max hmksAll physAvail slotsAvail pa3 sa3 hpa2_cost hsa2_cost hpa3_le hsa3_le c3 b3 hle3 SrcKeep hpackSrcChain rb3 o1 o2 vecNoneNicheWord rb2.x28 (rb2.x27.truncate 32) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd2 rfl)
      dsimp only at hs4_step; rw [ite_true_of hm0] at hs4_step
      exact Reaches.mono_pre (by dsimp only [SrcKeep, spF]; simp only [hck]; rw [← hp3, ← hs3, ← emp_sepConj (heap pa3 sa3)]; sep_rw [hck_n]; sep_frame) hs4_step
    · have hm0 : ch.messageKeys.length ≠ 0 := fun h0 => by simp [h0] at hbr_m
      sym_bind_regs rb3
      have hs4_step := proto_chain_clone_stage4 heap block srcBlock allocStackNeed outerPhys outerSlots innerPhys innerSlots dq ch hpl hcode hrt hallocOuter hallocInner rb0 hsp_bound hsp_al hsret104 hmks104Max hmksAll physAvail slotsAvail pa3 sa3 hpa2_cost hsa2_cost hpa3_le hsa3_le c3 b3 hle3 SrcKeep hpackSrcChain rb3 o1 o2 vecNoneNicheWord rb2.x28 (rb2.x27.truncate 32) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd2 rfl)
      dsimp only at hs4_step; rw [ite_false_of hm0] at hs4_step
      exact Reaches.mono_pre (by dsimp only [SrcKeep, spF]; simp only [hck]; rw [← hp3, ← hs3, ← emp_sepConj (heap pa3 sa3)]; sep_rw [hck_n]; sep_frame) hs4_step
  | some ck =>
    have hck_lenMax : ck.key.length ≤ MAX_MALLOC_REQ := by simpa [hck] using hckMax
    rw [hr2]; dsimp only [OptProtoChainKeyOwn, RustVecU8Own]
    sym_open_inv as ⟨srcCkPad, cCk, bCk, hsCk32, hsrcCkPad, hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hpackSrcCk : (ptsToU64 (rb0.x1 + 72#64) dq (BitVec.ofNat 64 cCk) ∗ ptsToU64 (rb0.x1 + 80#64) dq bCk ∗ ptsToU64 (rb0.x1 + 88#64) dq (BitVec.ofNat 64 ck.key.length) ∗ (if cCk = 0 then emp else ptsTo bCk dq ck.key ∗ if dq = .full then ptsToUninit (bCk + BitVec.ofNat 64 ck.key.length) (cCk - ck.key.length) ∗ srcBlock bCk cCk else emp) ∗ ptsToU32 (rb0.x1 + 96#64) dq ck.index ∗ ptsTo (rb0.x1 + 100#64) dq srcCkPad) ⊢ OptProtoChainKeyOwn srcBlock (rb0.x1 + 72#64) dq (some ck) := by
      dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ srcCkPad); rw [pure_eq_emp ⟨hsCk32, hsrcCkPad⟩, emp_sepConj]
      have pk := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1 + 72#64) (bufPtr := bCk) (dq := dq) (cap := cCk) (bs := ck.key) ⟨hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at pk; sep_rw [pk]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
    by_cases hck0 : ck.key.length = 0
    · have hck_nil : ck.key = [] := List.eq_nil_of_length_eq_zero hck0
      have hp3 : pa3 = pa2 := by simp [pa3, optCkCost, hck, vecU8Cost, hck0]
      have hs3 : sa3 = sa2 := by simp [sa3, optCkCost, hck, vecU8Cost, hck0]
      have hck_p : emp ⊢ ClonedOptCkParts block (BitVec.ofNat 64 ck.key.length) 1#64 ck.index (some ck) := by
        dsimp only [ClonedOptCkParts]; rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]; exact hck_nil ▸ clonedVecParts_empty block
      sym_steps to 0x9c; sym_branch hbr_ck
      · sym_steps to 0x2d8
        sym_branch hbr_m
        · have hm0 : ch.messageKeys.length ≠ 0 := fun h0 => by simp [h0] at hbr_m
          sym_bind_regs rb3
          have hs4_step := proto_chain_clone_stage4 heap block srcBlock allocStackNeed outerPhys outerSlots innerPhys innerSlots dq ch hpl hcode hrt hallocOuter hallocInner rb0 hsp_bound hsp_al hsret104 hmks104Max hmksAll physAvail slotsAvail pa3 sa3 hpa2_cost hsa2_cost hpa3_le hsa3_le c3 b3 hle3 SrcKeep hpackSrcChain rb3 o1 o2 (BitVec.ofNat 64 ck.key.length) 1#64 ck.index rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (ze64_trunc32 _) rfl (simdCsEq_upd hsimd2 rfl)
          dsimp only at hs4_step; rw [ite_false_of hm0] at hs4_step
          exact Reaches.mono_pre (by dsimp only [SrcKeep, spF]; simp only [hck]; rw [← hp3, ← hs3, ← emp_sepConj (heap pa3 sa3)]; sep_rw [hpackSrcCk]; sep_rw [hck_p]; sep_frame) hs4_step
        · have hm0 : ch.messageKeys.length = 0 := by simp only [bne_eq_false_iff_eq] at hbr_m; exact (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr_m)
          sym_bind_regs rb3
          have hs4_step := proto_chain_clone_stage4 heap block srcBlock allocStackNeed outerPhys outerSlots innerPhys innerSlots dq ch hpl hcode hrt hallocOuter hallocInner rb0 hsp_bound hsp_al hsret104 hmks104Max hmksAll physAvail slotsAvail pa3 sa3 hpa2_cost hsa2_cost hpa3_le hsa3_le c3 b3 hle3 SrcKeep hpackSrcChain rb3 o1 o2 (BitVec.ofNat 64 ck.key.length) 1#64 ck.index rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (ze64_trunc32 _) rfl (simdCsEq_upd hsimd2 rfl)
          dsimp only at hs4_step; rw [ite_true_of hm0] at hs4_step
          exact Reaches.mono_pre (by dsimp only [SrcKeep, spF]; simp only [hck]; rw [← hp3, ← hs3, ← emp_sepConj (heap pa3 sa3)]; sep_rw [hpackSrcCk]; sep_rw [hck_p]; sep_frame) hs4_step
      · exfalso; simp [hck0] at hbr_ck
    · have hcCk_ne : cCk ≠ 0 := by omega
      simp only [hcCk_ne, ↓reduceIte] at hpackSrcCk ⊢
      sym_steps to 0x9c; sym_branch hbr_ck
      · exfalso; exact hck0 ((ofNat64_eq_zero_iff (by omega)).mp hbr_ck)
      · sym_steps; sym_call hshim; have hs_a := simdCsEq_step hsimd2 ‹CalleeSavedPreserved _ _›; sym_steps
        obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure_gen outerPhys outerSlots (pa := pa2) (sa := sa2) (by omega : 1 ≤ ck.key.length) hck_lenMax (by dsimp only [optCkCost, vecU8Cost] at hpa2_le; simp only [hck, hck0, ↓reduceIte] at hpa2_le; omega) (by dsimp only [optCkCost, vecU8Cost] at hsa2_le; simp only [hck, hck0, ↓reduceIte] at hsa2_le; omega)
        sym_call (hallocOuter pa2 sa2); have hs_b := simdCsEq_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
        · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
        · let oCk := rb_ret.x0; rw [ofNat64_toNat (by omega)]
          refine reaches_strip_alloc_pure (o := oCk) (n := ck.key.length) (by sep_frame; exact Entails.rfl) fun hoCkNe _ hoCkBnd => ?_; sym_steps
          obtain ⟨_, _, _⟩ := memcpy_u8_pure hck_lenMax hoCkBnd (by omega)
          sym_call (memcpy_in_rt dq ck.key hpl hrt); have hs_c := simdCsEq_step hs_b ‹CalleeSavedPreserved _ _›
          refine reaches_strip_eq (a := rb_ret.x0) (b := oCk) (by sep_frame; exact Entails.rfl) ?_
          have hp3 : pa3 = pa2 - outerPhys ck.key.length := by simp [pa3, optCkCost, hck, vecU8Cost, hck0]
          have hs3 : sa3 = sa2 - outerSlots ck.key.length := by simp [sa3, optCkCost, hck, vecU8Cost, hck0]
          have hck_p : (ptsTo oCk .full ck.key ∗ block oCk ck.key.length) ⊢ ClonedOptCkParts block (BitVec.ofNat 64 ck.key.length) oCk ck.index (some ck) := by
            dsimp only [ClonedOptCkParts]; rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]; exact clonedVecParts_nonempty hck0 (by omega) hoCkNe hoCkBnd
          sym_steps to 0xd0
          sym_branch hbr_m
          · have hm0 : ch.messageKeys.length ≠ 0 := fun h0 => by simp [h0] at hbr_m
            sym_bind_regs rb3
            have hs4_step := proto_chain_clone_stage4 heap block srcBlock allocStackNeed outerPhys outerSlots innerPhys innerSlots dq ch hpl hcode hrt hallocOuter hallocInner rb0 hsp_bound hsp_al hsret104 hmks104Max hmksAll physAvail slotsAvail pa3 sa3 hpa2_cost hsa2_cost hpa3_le hsa3_le c3 b3 hle3 SrcKeep hpackSrcChain rb3 o1 o2 (BitVec.ofNat 64 ck.key.length) oCk ck.index rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (ze64_trunc32 _) rfl (simdCsEq_upd hs_c rfl)
            dsimp only at hs4_step; rw [ite_false_of hm0] at hs4_step
            exact Reaches.mono_pre (by dsimp only [SrcKeep, spF]; simp only [hck, hp3, hs3]; sep_rw [hpackSrcCk]; sep_rw [hck_p]; sep_frame) hs4_step
          · have hm0 : ch.messageKeys.length = 0 := by simp only [bne_eq_false_iff_eq] at hbr_m; exact (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr_m)
            sym_step; sym_bind_regs rb3
            have hs4_step := proto_chain_clone_stage4 heap block srcBlock allocStackNeed outerPhys outerSlots innerPhys innerSlots dq ch hpl hcode hrt hallocOuter hallocInner rb0 hsp_bound hsp_al hsret104 hmks104Max hmksAll physAvail slotsAvail pa3 sa3 hpa2_cost hsa2_cost hpa3_le hsa3_le c3 b3 hle3 SrcKeep hpackSrcChain rb3 o1 o2 (BitVec.ofNat 64 ck.key.length) oCk ck.index rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (ze64_trunc32 _) rfl (simdCsEq_upd hs_c rfl)
            dsimp only at hs4_step; rw [ite_true_of hm0] at hs4_step
            exact Reaches.mono_pre (by dsimp only [SrcKeep, spF]; simp only [hck, hp3, hs3]; sep_rw [hpackSrcCk]; sep_rw [hck_p]; sep_frame) hs4_step
set_option maxHeartbeats 400000 in
theorem proto_chain_clone_unified_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block srcBlock : BitVec 64 → Nat → SepProp) (allocStackNeed : Nat)
    (outerPhys outerSlots innerPhys innerSlots : Nat → Nat)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hallocOuter : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ outerPhys outerSlots pa sa allocStackNeed))
    (hallocInner : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (unifiedRdlAllocSpec heap block MAX_MALLOC_REQ innerPhys innerSlots pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx (protoChainCloneCostSpec heap block srcBlock (chainCost outerPhys innerPhys) (chainCost outerSlots innerSlots) sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded protoChainCloneAtom pl := Entails.trans hctx (by unfold ProtocolSessionCtx; sep_cancel)
  have hven_s1 := hpl.no_veneers protoChainCloneAtom.id 0x34; have hven_a1 := hpl.no_veneers protoChainCloneAtom.id 0x40; have hven_m1 := hpl.no_veneers protoChainCloneAtom.id 0x54
  have hven_s2 := hpl.no_veneers protoChainCloneAtom.id 0x64; have hven_a2 := hpl.no_veneers protoChainCloneAtom.id 0x70; have hven_m2 := hpl.no_veneers protoChainCloneAtom.id 0x84
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hlt63 := max_malloc_req_lt_pow63
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [protoChainCloneCostSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hsret104, ⟨hsrkMax, hsrkPrivMax, hckMax, hmks104Max, hmksAll⟩, hpa0, hsa0⟩ => ?_
  subst hx0 hx1
  let FinalPost : BitVec 64 → SepProp := fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (208 + allocStackNeed) ∗ (ProtoChainOwn block rb0.x0 .full ch ∗ ProtoChainOwn srcBlock rb0.x1 dq ch ∗ heap (physAvail - chainCost outerPhys innerPhys ch) (slotsAvail - chainCost outerSlots innerSlots ch))
  change Reaches _ _ _ FinalPost
  dsimp only [ProtoChainOwn, RustVecU8Own, VecProtoMessageKeyOwn]
  sym_open_inv as ⟨c1, b1, c2, b2, c3, b3, hsrc104, hs1_24, hle1, hc1_63, hne1, hbnd1, hs2_24, hle2, hc2_63, hne2, hbnd2, hs3_24, hle3, hc3_63, h104_3, hne3, hal3, hbnd3⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_stack_alloc 208
  let spF := rb0.sp - 208#64
  have hsp_al : spF.toNat % 16 = 0 := by dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]; change (rb0.sp.toNat - 208) % 16 = 0; omega
  dsimp only [chainCost] at hpa0 hsa0
  let pa1 := physAvail - vecU8Cost outerPhys ch.senderRatchetKey; let sa1 := slotsAvail - vecU8Cost outerSlots ch.senderRatchetKey
  let pa2 := pa1 - vecU8Cost outerPhys ch.senderRatchetKeyPrivate; let sa2 := sa1 - vecU8Cost outerSlots ch.senderRatchetKeyPrivate
  let SavedRegs : SepProp := ptsTo (spF + 112#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ ptsTo (spF + 128#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗ ptsTo (spF + 144#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗ ptsTo (spF + 160#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗ ptsTo (spF + 176#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗ ptsTo (spF + 192#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)
  let Src12 : SepProp :=
    ptsToU64 rb0.x1 dq (BitVec.ofNat 64 c1) ∗ ptsToU64 (rb0.x1 + 8#64) dq b1 ∗ ptsToU64 (rb0.x1 + 16#64) dq (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗ (if c1 = 0 then emp else ptsTo b1 dq ch.senderRatchetKey ∗ if dq = .full then ptsToUninit (b1 + BitVec.ofNat 64 ch.senderRatchetKey.length) (c1 - ch.senderRatchetKey.length) ∗ srcBlock b1 c1 else emp) ∗
    ptsToU64 (rb0.x1 + 24#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 (rb0.x1 + 32#64) dq b2 ∗ ptsToU64 (rb0.x1 + 40#64) dq (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗ (if c2 = 0 then emp else ptsTo b2 dq ch.senderRatchetKeyPrivate ∗ if dq = .full then ptsToUninit (b2 + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (c2 - ch.senderRatchetKeyPrivate.length) ∗ srcBlock b2 c2 else emp)
  let SrcVecs : SepProp :=
    ptsToU64 (rb0.x1 + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (rb0.x1 + 56#64) dq b3 ∗ ptsToU64 (rb0.x1 + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗ (if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗ if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ∗ (Src12 ∗ OptProtoChainKeyOwn srcBlock (rb0.x1 + 72#64) dq ch.chainKey)
  have hpackSrcChain : SrcVecs ⊢ ProtoChainOwn srcBlock rb0.x1 dq ch := by
    dsimp only [SrcVecs, Src12, ProtoChainOwn]; rw [pure_eq_emp hsrc104, emp_sepConj]
    have p1 := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1) (bufPtr := b1) (dq := dq) (cap := c1) (bs := ch.senderRatchetKey) ⟨hs1_24, hle1, hc1_63, hne1, hbnd1⟩
    have p2 := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1 + 24#64) (bufPtr := b2) (dq := dq) (cap := c2) (bs := ch.senderRatchetKeyPrivate) ⟨hs2_24, hle2, hc2_63, hne2, hbnd2⟩
    have p3 : (ptsToU64 (rb0.x1 + 48#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (rb0.x1 + 56#64) dq b3 ∗ ptsToU64 (rb0.x1 + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗ if c3 = 0 then emp else ProtoMessageKeySliceOwn srcBlock b3 dq ch.messageKeys ∗ if dq = .full then ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ srcBlock b3 (104 * c3) else emp) ⊢ VecProtoMessageKeyOwn srcBlock (rb0.x1 + 48#64) dq ch.messageKeys := by
      dsimp only [VecProtoMessageKeyOwn]; refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) c3); refine Entails.trans ?_ (sepExists_intro _ b3)
      rw [pure_eq_emp ⟨hs3_24, hle3, hc3_63, h104_3, hne3, hal3, hbnd3⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at p2; sep_rw [p1]; sep_rw [p2]; sep_rw [p3]; sep_frame
  have hpa2_cost : pa2 - optCkCost outerPhys ch.chainKey - vecMkCost outerPhys innerPhys ch.messageKeys = physAvail - chainCost outerPhys innerPhys ch := by dsimp only [pa2, pa1, chainCost]; omega
  have hsa2_cost : sa2 - optCkCost outerSlots ch.chainKey - vecMkCost outerSlots innerSlots ch.messageKeys = slotsAvail - chainCost outerSlots innerSlots ch := by dsimp only [sa2, sa1, chainCost]; omega
  have hpa2_le : optCkCost outerPhys ch.chainKey + vecMkCost outerPhys innerPhys ch.messageKeys ≤ pa2 := by dsimp only [pa2, pa1]; omega
  have hsa2_le : optCkCost outerSlots ch.chainKey + vecMkCost outerSlots innerSlots ch.messageKeys ≤ sa2 := by dsimp only [sa2, sa1]; omega
  have hstage2 : ∀ (rb1 : MachineRegs) (o1 : BitVec 64),
      rb1.sp = spF → rb1.x29 = spF + 112#64 → rb1.x19 = rb0.x0 → rb1.x26 = rb0.x1 → rb1.x21 = BitVec.ofNat 64 ch.senderRatchetKey.length → rb1.x22 = o1 → rb1.x23 = BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length → SimdCsEq rb0 rb1 →
      Reaches onExit (pl.atomAddr protoChainCloneAtom.id + if ch.senderRatchetKeyPrivate.length = 0 then 0xe4#64 else 0x60#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow spF allocStackNeed ∗ ptsToUninit rb0.x0 104 ∗ ClonedVecParts block o1 ch.senderRatchetKey ∗ ptsToUninit spF 112 ∗ SavedRegs ∗ SrcVecs ∗ heap pa1 sa1) FinalPost := by
    intro rb1 o1 e_sp e_29 e_19 e_26 e_21 e_22 e_23 hsimd1
    have hr1 : rb1 = { rb1 with sp := spF, x29 := spF + 112#64, x19 := rb0.x0, x26 := rb0.x1, x21 := BitVec.ofNat 64 ch.senderRatchetKey.length, x22 := o1, x23 := BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length } := by
      cases rb1; dsimp only at e_sp e_29 e_19 e_26 e_21 e_22 e_23 ⊢; rw [e_sp, e_29, e_19, e_26, e_21, e_22, e_23]
    by_cases hp0 : ch.senderRatchetKeyPrivate.length = 0
    · have hp_nil : ch.senderRatchetKeyPrivate = [] := List.eq_nil_of_length_eq_zero hp0
      rw [ite_true_of hp0, hr1]; dsimp only [SrcVecs, Src12]
      have hp2 : pa2 = pa1 := by simp [pa2, vecU8Cost, hp0]
      have hs2 : sa2 = sa1 := by simp [sa2, vecU8Cost, hp0]
      have hc2_e : emp ⊢ ClonedVecParts block 1#64 ch.senderRatchetKeyPrivate := hp_nil ▸ clonedVecParts_empty block
      cases hck : ch.chainKey with
      | none =>
        dsimp only [OptProtoChainKeyOwn]; sym_open_inv as ⟨ckTail, hsCk32, hckTail⟩
        have hpackCkN : (ptsToU64 (rb0.x1 + 72#64) dq vecNoneNicheWord ∗ ptsTo ((rb0.x1 + 72#64) + 8#64) dq ckTail) ⊢ OptProtoChainKeyOwn srcBlock (rb0.x1 + 72#64) dq none := by
          dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ckTail); rw [pure_eq_emp ⟨hsCk32, hckTail⟩, emp_sepConj]; sep_frame
        sym_steps to 0xf0; sym_branch hbr_ck
        sym_bind_regs rb2
        have hs3_step := proto_chain_clone_stage3 heap block srcBlock allocStackNeed outerPhys outerSlots innerPhys innerSlots dq ch hpl hcode hrt hallocOuter hallocInner rb0 hsp_bound hsp_al hsret104 hckMax hmks104Max hmksAll physAvail slotsAvail pa2 sa2 hpa2_cost hsa2_cost hpa2_le hsa2_le c3 b3 hle3 Src12 hpackSrcChain rb2 o1 1#64 rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd1 rfl)
        dsimp only at hs3_step; rw [hck] at hs3_step
        exact Reaches.mono_pre (by dsimp only [Src12, spF, SavedRegs, FinalPost]; rw [← hp2, ← hs2, ← emp_sepConj (heap pa2 sa2)]; sep_rw [hpackCkN]; sep_rw [hc2_e]; sep_frame) hs3_step
      | some ck =>
        dsimp only [OptProtoChainKeyOwn, RustVecU8Own]; sym_open_inv as ⟨ckPad, cCk, bCk, hsCk32, hckPad, hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩
        have hpackCkS : (ptsToU64 (rb0.x1 + 72#64) dq (BitVec.ofNat 64 cCk) ∗ ptsToU64 ((rb0.x1 + 72#64) + 8#64) dq bCk ∗ ptsToU64 ((rb0.x1 + 72#64) + 16#64) dq (BitVec.ofNat 64 ck.key.length) ∗ (if cCk = 0 then emp else ptsTo bCk dq ck.key ∗ if dq = .full then ptsToUninit (bCk + BitVec.ofNat 64 ck.key.length) (cCk - ck.key.length) ∗ srcBlock bCk cCk else emp) ∗ ptsToU32 ((rb0.x1 + 72#64) + 24#64) dq ck.index ∗ ptsTo ((rb0.x1 + 72#64) + 28#64) dq ckPad) ⊢ OptProtoChainKeyOwn srcBlock (rb0.x1 + 72#64) dq (some ck) := by
          dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ckPad); rw [pure_eq_emp ⟨hsCk32, hckPad⟩, emp_sepConj]
          have pk := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1 + 72#64) (bufPtr := bCk) (dq := dq) (cap := cCk) (bs := ck.key) ⟨hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩
          sep_rw [pk]; sep_frame
        sym_steps to 0xf0; sym_branch hbr_ck
        · sym_bind_regs rb2
          have hs3_step := proto_chain_clone_stage3 heap block srcBlock allocStackNeed outerPhys outerSlots innerPhys innerSlots dq ch hpl hcode hrt hallocOuter hallocInner rb0 hsp_bound hsp_al hsret104 hckMax hmks104Max hmksAll physAvail slotsAvail pa2 sa2 hpa2_cost hsa2_cost hpa2_le hsa2_le c3 b3 hle3 Src12 hpackSrcChain rb2 o1 1#64 rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd1 rfl)
          dsimp only at hs3_step; rw [hck] at hs3_step
          exact Reaches.mono_pre (by dsimp only [Src12, spF, SavedRegs, FinalPost]; rw [← hp2, ← hs2, ← emp_sepConj (heap pa2 sa2)]; sep_rw [hpackCkS]; sep_rw [hc2_e]; sep_frame) hs3_step
        · exfalso; simp only [bne_eq_false_iff_eq] at hbr_ck; have := ofNat64_add_one_ne_zero hcCk63; rw [beq_iff_eq.mpr hbr_ck] at this; cases this
    · have hc2_ne : c2 ≠ 0 := by omega
      rw [ite_false_of hp0, hr1]; dsimp only [SrcVecs, Src12]; simp only [hc2_ne, ↓reduceIte]
      sym_steps; sym_call hshim; have hs_a := simdCsEq_step hsimd1 ‹CalleeSavedPreserved _ _›; sym_steps
      obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure_gen outerPhys outerSlots (pa := pa1) (sa := sa1) (by omega : 1 ≤ ch.senderRatchetKeyPrivate.length) hsrkPrivMax (by dsimp only [pa1, vecU8Cost] at hpa0 ⊢; simp only [hp0, ↓reduceIte] at hpa0 ⊢; omega) (by dsimp only [sa1, vecU8Cost] at hsa0 ⊢; simp only [hp0, ↓reduceIte] at hsa0 ⊢; omega)
      sym_call (hallocOuter pa1 sa1); have hs_b := simdCsEq_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
      · let o2 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
        refine reaches_strip_alloc_pure (o := o2) (n := ch.senderRatchetKeyPrivate.length) (by sep_frame; exact Entails.rfl) fun ho2Ne _ ho2Bnd => ?_; sym_steps
        obtain ⟨_, _, _⟩ := memcpy_u8_pure hsrkPrivMax ho2Bnd (by omega)
        sym_call (memcpy_in_rt dq ch.senderRatchetKeyPrivate hpl hrt); have hs_c := simdCsEq_step hs_b ‹CalleeSavedPreserved _ _›
        refine reaches_strip_eq (a := rb_ret.x0) (b := o2) (by sep_frame; exact Entails.rfl) ?_
        have hp2 : pa2 = pa1 - outerPhys ch.senderRatchetKeyPrivate.length := by simp [pa2, vecU8Cost, hp0]
        have hs2 : sa2 = sa1 - outerSlots ch.senderRatchetKeyPrivate.length := by simp [sa2, vecU8Cost, hp0]
        have hc2_p := clonedVecParts_nonempty (block := block) (outBuf := o2) hp0 (by omega) ho2Ne ho2Bnd
        cases hck : ch.chainKey with
        | none =>
          dsimp only [OptProtoChainKeyOwn]; sym_open_inv as ⟨ckTail, hsCk32, hckTail⟩
          have hpackCkN : (ptsToU64 (rb0.x1 + 72#64) dq vecNoneNicheWord ∗ ptsTo ((rb0.x1 + 72#64) + 8#64) dq ckTail) ⊢ OptProtoChainKeyOwn srcBlock (rb0.x1 + 72#64) dq none := by
            dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ckTail); rw [pure_eq_emp ⟨hsCk32, hckTail⟩, emp_sepConj]; sep_frame
          sym_steps to 0x90; sym_branch hbr_ck
          sym_bind_regs rb2
          have hs3_step := proto_chain_clone_stage3 heap block srcBlock allocStackNeed outerPhys outerSlots innerPhys innerSlots dq ch hpl hcode hrt hallocOuter hallocInner rb0 hsp_bound hsp_al hsret104 hckMax hmks104Max hmksAll physAvail slotsAvail pa2 sa2 hpa2_cost hsa2_cost hpa2_le hsa2_le c3 b3 hle3 Src12 hpackSrcChain rb2 o1 o2 rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_c rfl)
          dsimp only at hs3_step; rw [hck] at hs3_step
          exact Reaches.mono_pre (by dsimp only [Src12, spF, SavedRegs, FinalPost]; simp only [hc2_ne, ↓reduceIte, hp2, hs2]; sep_rw [hpackCkN]; sep_rw [hc2_p]; sep_frame) hs3_step
        | some ck =>
          dsimp only [OptProtoChainKeyOwn, RustVecU8Own]; sym_open_inv as ⟨ckPad, cCk, bCk, hsCk32, hckPad, hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩
          have hpackCkS : (ptsToU64 (rb0.x1 + 72#64) dq (BitVec.ofNat 64 cCk) ∗ ptsToU64 ((rb0.x1 + 72#64) + 8#64) dq bCk ∗ ptsToU64 ((rb0.x1 + 72#64) + 16#64) dq (BitVec.ofNat 64 ck.key.length) ∗ (if cCk = 0 then emp else ptsTo bCk dq ck.key ∗ if dq = .full then ptsToUninit (bCk + BitVec.ofNat 64 ck.key.length) (cCk - ck.key.length) ∗ srcBlock bCk cCk else emp) ∗ ptsToU32 ((rb0.x1 + 72#64) + 24#64) dq ck.index ∗ ptsTo ((rb0.x1 + 72#64) + 28#64) dq ckPad) ⊢ OptProtoChainKeyOwn srcBlock (rb0.x1 + 72#64) dq (some ck) := by
            dsimp only [OptProtoChainKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ ckPad); rw [pure_eq_emp ⟨hsCk32, hckPad⟩, emp_sepConj]
            have pk := pack_rustVecU8Src (block := srcBlock) (ptr := rb0.x1 + 72#64) (bufPtr := bCk) (dq := dq) (cap := cCk) (bs := ck.key) ⟨hsCk24, hleCk, hcCk63, hneCk, hbndCk⟩
            sep_rw [pk]; sep_frame
          sym_steps to 0x90; sym_branch hbr_ck
          · exfalso; rw [ofNat64_add_one_ne_zero hcCk63] at hbr_ck; cases hbr_ck
          · sym_bind_regs rb2
            have hs3_step := proto_chain_clone_stage3 heap block srcBlock allocStackNeed outerPhys outerSlots innerPhys innerSlots dq ch hpl hcode hrt hallocOuter hallocInner rb0 hsp_bound hsp_al hsret104 hckMax hmks104Max hmksAll physAvail slotsAvail pa2 sa2 hpa2_cost hsa2_cost hpa2_le hsa2_le c3 b3 hle3 Src12 hpackSrcChain rb2 o1 o2 rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_c rfl)
            dsimp only at hs3_step; rw [hck] at hs3_step
            exact Reaches.mono_pre (by dsimp only [Src12, spF, SavedRegs, FinalPost]; simp only [hc2_ne, ↓reduceIte, hp2, hs2]; sep_rw [hpackCkS]; sep_rw [hc2_p]; sep_frame) hs3_step
  by_cases hs0 : ch.senderRatchetKey.length = 0
  · have hs_nil : ch.senderRatchetKey = [] := List.eq_nil_of_length_eq_zero hs0
    have hp1 : pa1 = physAvail := by simp [pa1, vecU8Cost, hs0]
    have hs1 : sa1 = slotsAvail := by simp [sa1, vecU8Cost, hs0]
    have hc1_e : emp ⊢ ClonedVecParts block 1#64 ch.senderRatchetKey := hs_nil ▸ clonedVecParts_empty block
    sym_steps to 0x2c; sym_branch hbr_s
    · sym_steps to 0xe0; sym_branch hbr_p
      · have hp0 : ch.senderRatchetKeyPrivate.length ≠ 0 := fun h0 => by simp [h0] at hbr_p
        sym_bind_regs rb1; have hs2_step := hstage2 rb1 1#64 rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd (simdCsEq_refl rb0) rfl)
        rw [ite_false_of hp0] at hs2_step
        exact Reaches.mono_pre (by dsimp only [SavedRegs, SrcVecs, Src12, spF]; simp only [Nat.add_sub_cancel_left]; rw [← hp1, ← hs1, ← emp_sepConj (heap pa1 sa1)]; sep_rw [hc1_e]; sep_frame) hs2_step
      · have hp0 : ch.senderRatchetKeyPrivate.length = 0 := by simp only [bne_eq_false_iff_eq] at hbr_p; exact (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr_p)
        sym_bind_regs rb1; have hs2_step := hstage2 rb1 1#64 rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd (simdCsEq_refl rb0) rfl)
        rw [ite_true_of hp0] at hs2_step
        exact Reaches.mono_pre (by dsimp only [SavedRegs, SrcVecs, Src12, spF]; simp only [Nat.add_sub_cancel_left]; rw [← hp1, ← hs1, ← emp_sepConj (heap pa1 sa1)]; sep_rw [hc1_e]; sep_frame) hs2_step
    · exfalso; simp [hs0] at hbr_s
  · have hc1_ne : c1 ≠ 0 := by omega
    simp only [hc1_ne, ↓reduceIte]
    sym_steps to 0x2c; sym_branch hbr_s
    · exfalso; exact hs0 ((ofNat64_eq_zero_iff (by omega)).mp hbr_s)
    · sym_steps; sym_call hshim; have hs_a := simdCsEq_step (simdCsEq_refl rb0) ‹CalleeSavedPreserved _ _›; sym_steps
      obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure_gen outerPhys outerSlots (pa := physAvail) (sa := slotsAvail) (by omega : 1 ≤ ch.senderRatchetKey.length) hsrkMax (by dsimp only [vecU8Cost] at hpa0; simp only [hs0, ↓reduceIte] at hpa0; omega) (by dsimp only [vecU8Cost] at hsa0; simp only [hs0, ↓reduceIte] at hsa0; omega)
      sym_call (hallocOuter physAvail slotsAvail); have hs_b := simdCsEq_step hs_a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
      · let o1 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
        refine reaches_strip_alloc_pure (o := o1) (n := ch.senderRatchetKey.length) (by sep_frame; exact Entails.rfl) fun ho1Ne _ ho1Bnd => ?_; sym_steps
        obtain ⟨_, _, _⟩ := memcpy_u8_pure hsrkMax ho1Bnd (by omega)
        sym_call (memcpy_in_rt dq ch.senderRatchetKey hpl hrt); have hs_c := simdCsEq_step hs_b ‹CalleeSavedPreserved _ _›
        have hp1 : pa1 = physAvail - outerPhys ch.senderRatchetKey.length := by simp [pa1, vecU8Cost, hs0]
        have hs1 : sa1 = slotsAvail - outerSlots ch.senderRatchetKey.length := by simp [sa1, vecU8Cost, hs0]
        have hc1_p := clonedVecParts_nonempty (block := block) (outBuf := o1) hs0 (by omega) ho1Ne ho1Bnd
        sym_steps to 0x5c; sym_branch hbr_p
        · have hp0 : ch.senderRatchetKeyPrivate.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hbr_p
          sym_bind_regs rb1; have hs2_step := hstage2 rb1 o1 rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_c rfl)
          rw [ite_true_of hp0] at hs2_step
          exact Reaches.mono_pre (by dsimp only [SavedRegs, SrcVecs, Src12, spF]; simp only [hc1_ne, ↓reduceIte, hp1, hs1, Nat.add_sub_cancel_left]; sep_rw [hc1_p]; sep_frame) hs2_step
        · have hp0 : ch.senderRatchetKeyPrivate.length ≠ 0 := fun h0 => by simp [h0] at hbr_p
          sym_bind_regs rb1; have hs2_step := hstage2 rb1 o1 rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hs_c rfl)
          rw [ite_false_of hp0] at hs2_step
          exact Reaches.mono_pre (by dsimp only [SavedRegs, SrcVecs, Src12, spF]; simp only [hc1_ne, ↓reduceIte, hp1, hs1, Nat.add_sub_cancel_left]; sep_rw [hc1_p]; sep_frame) hs2_step
theorem proto_chain_clone_allocIface_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (A : AllocIface onExit pl ctx) (hmax : A.maxReq = MAX_MALLOC_REQ)
    (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx
      (protoChainCloneCostSpec A.Heap A.Block srcBlock (chainCost A.allocPhys A.allocPhys) (chainCost A.allocSlots A.allocSlots)
        sretPtr srcPtr dq ch physAvail slotsAvail A.allocStackNeed) :=
  proto_chain_clone_unified_ok A.Heap A.Block srcBlock A.allocStackNeed A.allocPhys A.allocSlots A.allocPhys A.allocSlots
    sretPtr srcPtr dq ch physAvail slotsAvail hpl hctx hrt
    (fun pa sa => hmax ▸ A.alloc_ok pa sa) (fun pa sa => hmax ▸ A.alloc_ok pa sa)

theorem proto_chain_clone_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx (protoChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch physAvail slotsAvail m.mallocStackNeed) := by
  have h := proto_chain_clone_unified_ok m.Heap m.Block srcBlock m.mallocStackNeed
    mallocPhysCost mallocSlotsCost mallocPhysCost mallocSlotsCost
    sretPtr srcPtr dq ch physAvail slotsAvail hpl hctx hrt
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm)
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm)
  have heq : protoChainCloneCostSpec m.Heap m.Block srcBlock
      (chainCost mallocPhysCost mallocPhysCost) (chainCost mallocSlotsCost mallocSlotsCost)
      sretPtr srcPtr dq ch physAvail slotsAvail m.mallocStackNeed =
      protoChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch physAvail slotsAvail m.mallocStackNeed := by
    dsimp only [protoChainCloneCostSpec, protoChainCloneSpec]
    rw [chainCost_std_phys, chainCost_std_slots]
  exact heq ▸ h

theorem proto_chain_clone_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String}
    (m : MallocngIface onExit pl) (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hsym : pl.symAddr sym = pl.atomAddr protoChainCloneAtom.id)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr sym) ctx (protoChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch physAvail slotsAvail m.mallocStackNeed) := by
  rw [hsym]; exact proto_chain_clone_atom_ok m srcBlock sretPtr srcPtr dq ch physAvail slotsAvail hpl hctx hrt hm

end LibsignalBinary.Proofs.Protocol.SessionClone1
