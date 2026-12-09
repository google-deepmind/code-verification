/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.IPM -- proof-setup: allow-public-import
public import ProofLib.VDec.V2 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge4a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import GeneratedLean.VDec.SessionStructMergeFieldDecomp -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge3
import LibsignalBinary.Proofs.Protocol.SessionMerge3e

/-!
# VDec V2 Shared Context, Callees, Helpers & Exits for `SessionStructure::merge_field` (`SessionMerge4VDecBase`)

Defines the O(1) V2 `CallCfg`, `SSCtx`, shared separation-logic and pure helpers, and all shared
IR exit / error / tail-call blocks (`B105`, `B142`, `B104`, `B103`, `B72`, `B69..B71`, `B100..B102`,
`B23`) over `GeneratedLean.VDec.SessionStructMergeFieldDecomp` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge4VDecBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt RegLoc AbiVal fnSpecAt_of_abiCallOk_ofAbiSpec)
open AtomSep (AbiSpec AbiCallOk StackBelow SepProp SepPersistent Dfrac Entails Reaches emp regsOwn
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  length_leBytes64 length_leBytes32 bupd_mono bupd_frame_r
  pure_sepConj_intro_left pure_sepConj_elim_left emp_sepConj
  sepExists_intro sepExists_mono sepConj_mono_left sepConj_mono_right
  sepConj_assoc pers_dup roDataAtomLoaded_extract_slice)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx
  ProtocolMergedRoCtx decodeVarintSlowSym decodeErrorFromKindSym decodeErrorPushSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own ProtoMessageKeyData
  VecProtoMessageKeyOwn ProtoSessionData SessionStructureOwn ProstStackEntry ProstKindNonOwning
  ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn prostDecodeErrorFromCallSpec
  prostDecodeErrorPushCallSpec ProstPushBudgetOk prostPushCapAfter prostPushPhysAfter
  prostPushSlotsAfter prostGrowPhysAfter prostGrowSlotsAfter prostRawVecGrowOneCap)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueVecMkAtom dropGlueVecMkSpec
  freeBlockNoRefundSpec drop_glue_vec_message_key_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP skipUnknownAt)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ProstDecodeErrLeOwn prostDecodeErrLe_of_err0)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (chainMergeAtom prostDecodeErrLe_after_push)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (signExtend64_lsb63_eq)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (uSubSkipFieldSpec uSubDecodeVarintSliceSpec
  uSubDecodeVarintSlowSpec uSubBytesMergeSpec uSubInt32MergeSpec uSubUint64MergeSpec ProtoMergeEnv)
open LibsignalBinary.Generated.Protocol (cst16_off0Atom cst8_off0Atom)
open GeneratedLean.VDec.SessionStructMergeFieldDecomp (sessionStructMergeFieldMachCFG
  sessionStructMergeFieldHints sessionStructMergeFieldIR)
open VDec.IR (AllocaId Val)
open VDec.V2 (wpBlock)

attribute [local irreducible] ProtoMergeEnv.chainSubStack ProtoMergeEnv.ssSubStack

/-! ## 1. O(1) V2 `CallCfg`, Stack-Bound Helpers & `SSCtx` -/

abbrev g0 : List RegLoc := []
abbrev g1 : List RegLoc := [.x 0]
abbrev g2 : List RegLoc := [.x 0, .x 1]
abbrev g3 : List RegLoc := [.x 0, .x 1, .x 2]
abbrev g4 : List RegLoc := [.x 0, .x 1, .x 2, .x 3]
abbrev g5 : List RegLoc := [.x 0, .x 1, .x 2, .x 3, .x 4]

abbrev ssCfg (pl : LinkPlacement) (mcs : Nat) : VDec.V2.CallCfg :=
  VDec.V2.CallCfg.ofFn pl sessionStructMergeFieldMachCFG sessionStructMergeFieldHints mcs .sysv

abbrev ssStaticCfg : VDec.V2.CallCfg :=
  { symAddr := fun _ => 0#64
    symSig? := VDec.V2.symSigOfSigs sessionStructMergeFieldMachCFG.symSigs
    maxCalleeStack := 0, maxTailStack := 0
    sretSyms := sessionStructMergeFieldMachCFG.sretSyms
    retCount := sessionStructMergeFieldHints.retRegs.length
    symSimdSig := VDec.Lift.symSimdSigOf sessionStructMergeFieldMachCFG.symSimdSigs
    vretCount := sessionStructMergeFieldHints.retVRegs.length }

abbrev ssTarget (pl : LinkPlacement) (sym : Nat) : BitVec 64 :=
  match sessionStructMergeFieldMachCFG.symSigs[sym]? with
  | some (.sym s _, _, _) => pl.symAddr s
  | some (.atom id _, _, _) => pl.atomAddr id
  | none => 0#64

theorem checkCall_ss (pl : LinkPlacement) {mcs sym st : Nat} {aLocs rLocs : List RegLoc}
    (h0 : ssStaticCfg.checkCall (some sym) aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := 0 } false 0 0 = true)
    (hle : st ≤ mcs) :
    VDec.V2.arm64V2Arch.checkCall (ssCfg pl mcs) (some sym) aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := st } false 0 0 = true := by
  dsimp only [VDec.V2.arm64V2Arch, ssCfg, ssStaticCfg, VDec.V2.CallCfg.ofFn,
    VDec.V2.CallCfg.checkCall, CallSig.fitsCall] at h0 ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0 ⊢
  exact ⟨h0.1, ⟨⟨h0.2.1.1, hle⟩, h0.2.2⟩⟩

theorem checkTailCall_ss (pl : LinkPlacement) {mcs sym st : Nat} {aLocs rLocs : List RegLoc}
    (h0 : ssStaticCfg.checkCall (some sym) aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := 0 } false 0 0 = true)
    (hle : st ≤ mcs) :
    VDec.V2.arm64V2Arch.checkTailCall (ssCfg pl mcs) sym aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := st } 0 0 = true :=
  VDec.V2.CallCfg.checkTailCall_of_checkCall (checkCall_ss pl h0 hle)

theorem ssCfg_symAddr_12 (pl : LinkPlacement) (mcs : Nat) :
    (ssCfg pl mcs).symAddr 12 = pl.atomAddr LibsignalBinary.Proofs.Protocol.SessionMerge4a.sessionStructureMergeFieldJtAtom.id := by
  dsimp only [ssCfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, sessionStructMergeFieldMachCFG]
  exact BitVec.add_zero _

theorem ssCfg_symAddr_18 (pl : LinkPlacement) (mcs : Nat) :
    (ssCfg pl mcs).symAddr 18 = pl.atomAddr cst16_off0Atom.id := by
  dsimp only [ssCfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, sessionStructMergeFieldMachCFG]
  exact BitVec.add_zero _

theorem ssCfg_symAddr_28 (pl : LinkPlacement) (mcs : Nat) :
    (ssCfg pl mcs).symAddr 28 = pl.atomAddr cst8_off0Atom.id := by
  dsimp only [ssCfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, sessionStructMergeFieldMachCFG]
  exact BitVec.add_zero _

/-- Shared context for `SessionStructure::merge_field` VDec V2 proofs. -/
structure SSCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] where
  E : ProtoMergeEnv onExit pl ctx
  depth : Nat
  ab : AllocaId → BitVec 64
  selfPtr : BitVec 64
  bufPtrPtr : BitVec 64
  slicePtr : BitVec 64
  dataPtr : BitVec 64
  dq : Dfrac
  bs : List (BitVec 8)
  res : Option (ProtoSessionData × List (BitVec 8))
  physOut : Nat
  slotsOut : Nat
  hab0 : (ab 0).toNat + 152 ≤ Arm64.USER_VA_LIMIT
  hd2 : 2 ≤ depth
  hpl : ProtocolPlacementCore pl
  halloc : ctx ⊢ ProtocolAllocDropCtx pl
  hcm : ctx ⊢ CodeAtomLoaded chainMergeAtom pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl

@[expose] def ssTailPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : SSCtx onExit pl ctx) : List Val → SepProp := fun rv =>
  let ret0 : BitVec 64 := CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0
  match c.res with
  | some (sd', bs') =>
    ⌜ret0 = 0#64⌝ ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd' ∗
    ProstBufCursorOwn c.bufPtrPtr c.slicePtr
      (c.dataPtr + BitVec.ofNat 64 (c.bs.length - bs'.length)) bs' ∗
    ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap c.physOut c.slotsOut
  | none =>
    ∃ₛ sdErr : ProtoSessionData, SessionStructureOwn c.E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
      ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrLeOwn c.E.Block 3 ret0 ∗ c.E.ErrHeap 2 c.physOut c.slotsOut

@[expose] def ssPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : SSCtx onExit pl ctx) : List Val → SepProp := fun rv =>
  ssTailPost c rv ∗ ptsToUninit (c.ab 0) 152

abbrev SSCtx.cfg {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : SSCtx onExit pl ctx) : VDec.V2.CallCfg :=
  ssCfg pl (c.E.ssSubStack c.depth)

abbrev SSCtx.wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : SSCtx onExit pl ctx)
    (blk : Nat) (args : List Val) : SepProp :=
  wpBlock onExit c.cfg sessionStructMergeFieldIR c.ab (ssPost c) blk args (ssTailPost c)

abbrev SSCtx.cur {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : SSCtx onExit pl ctx) (cur : List (BitVec 8)) : SepProp :=
  ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length)) cur

abbrev SSCtx.varintSliceSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : SSCtx onExit pl ctx)
    (cur : List (BitVec 8)) (pa sa : Nat) : AbiSpec :=
  uSubDecodeVarintSliceSpec c.E.Heap c.E.Block c.E.ErrHeap c.E.mallocStackNeed c.E.errP c.E.errS
    c.E.err72P c.E.err72S (c.ab 0) c.dataPtr c.dq c.bs cur pa sa

abbrev SSCtx.bytesMergeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : SSCtx onExit pl ctx)
    (wt : WireType) (dstPtr : BitVec 64) (oldBs cur : List (BitVec 8)) (pa sa : Nat) : AbiSpec :=
  uSubBytesMergeSpec c.E.Heap c.E.Block c.E.ErrHeap c.E.mallocStackNeed c.E.reallocStackNeed
    c.E.freeStackNeed c.E.errPushP c.E.errPushS c.E.bytesP c.E.bytesS
    wt dstPtr c.bufPtrPtr c.slicePtr c.dataPtr c.dq oldBs c.bs cur pa sa

abbrev SSCtx.skipFieldSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : SSCtx onExit pl ctx)
    (d : Nat) (wt : WireType) (tag : Nat) (cur : List (BitVec 8)) (pa sa : Nat) : AbiSpec :=
  uSubSkipFieldSpec c.E.Heap c.E.Block c.E.ErrHeap c.E.mallocStackNeed c.E.errP c.E.errS
    c.E.err72P c.E.err72S wt tag d c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs cur pa sa

abbrev SSCtx.int32MergeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : SSCtx onExit pl ctx)
    (wt : WireType) (dstPtr : BitVec 64) (oldVal : BitVec 32) (cur : List (BitVec 8)) (pa sa : Nat) : AbiSpec :=
  uSubInt32MergeSpec c.E.Heap c.E.Block c.E.ErrHeap c.E.mallocStackNeed c.E.errP c.E.errS
    c.E.err72P c.E.err72S wt dstPtr c.bufPtrPtr c.slicePtr c.dataPtr c.dq oldVal c.bs cur pa sa

abbrev SSCtx.uint64MergeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : SSCtx onExit pl ctx)
    (wt : WireType) (dstPtr : BitVec 64) (oldVal : BitVec 64) (cur : List (BitVec 8)) (pa sa : Nat) : AbiSpec :=
  uSubUint64MergeSpec c.E.Heap c.E.Block c.E.ErrHeap c.E.mallocStackNeed c.E.errP c.E.errS
    c.E.err72P c.E.err72S wt dstPtr c.bufPtrPtr c.slicePtr c.dataPtr c.dq oldVal c.bs cur pa sa

theorem SSCtx.stack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : SSCtx onExit pl ctx) :
    c.E.chainSubStack c.depth ≤ c.E.ssSubStack c.depth ∧
    256 + c.E.chainSubStack c.depth ≤ c.E.ssSubStack c.depth ∧
    96 * (c.depth + 1) + 192 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth ∧
    48 + c.E.freeStackNeed ≤ c.E.ssSubStack c.depth := by
  have hm : c.E.mallocStackNeed ≤ c.E.allocStack :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hf : c.E.freeStackNeed ≤ c.E.allocStack :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  unfold ProtoMergeEnv.ssSubStack ProtoMergeEnv.chainSubStack; omega

theorem SSCtx.ab0_off_bound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : SSCtx onExit pl ctx)
    (off sz : Nat) (h : off + sz ≤ 152) :
    (c.ab 0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hb := c.hab0
  have hva : Arm64.USER_VA_LIMIT = 0x0001000000000000 := rfl
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hoff : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)]; omega

/-! ## 2. Deduplicated Pure & Separation-Logic Helpers -/

theorem ptsTo_forget_u64 (p v : BitVec 64) : ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  have h := ptsTo_uninit_of_full p (leBytes64 v); rw [length_leBytes64] at h; exact h

theorem ptsTo_forget_bytes (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hl : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  have h := ptsTo_uninit_of_full p bs; rwa [hl] at h

theorem ptsTo_forget_cursor (bufPtrPtr slicePtr dataPtr : BitVec 64) (bs : List (BitVec 8)) :
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ⊢
      |==> (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16) := by
  dsimp only [ProstBufCursorOwn]; refine pure_sepConj_elim_left fun _ => ?_
  have h1 : (ptsToU64 slicePtr .full dataPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length)) ⊢ |==> ptsToUninit slicePtr 16 := by
    have heq : (ptsToU64 slicePtr .full dataPtr ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length)) =
        ptsTo slicePtr .full (leBytes64 dataPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) := by
      rw [ptsTo_append (by simp), length_leBytes64]; rfl
    rw [heq]; have hu := ptsTo_uninit_of_full slicePtr (leBytes64 dataPtr ++ leBytes64 (BitVec.ofNat 64 bs.length))
    rw [List.length_append, length_leBytes64, length_leBytes64] at hu; exact hu
  exact Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ h1) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))

theorem ptsTo_forget_sliceRef (slicePtr p : BitVec 64) (len : Nat) :
    SliceRefOwn slicePtr p len ⊢ |==> ptsToUninit slicePtr 16 := by
  dsimp only [SliceRefOwn, ptsToU64]
  have ha := (ptsTo_append (addr := slicePtr) (dq := .full)
    (bs1 := leBytes64 p) (bs2 := leBytes64 (BitVec.ofNat 64 len)) (by simp)).symm
  rw [length_leBytes64] at ha; rw [ha]
  simpa using ptsTo_uninit_of_full slicePtr (leBytes64 p ++ leBytes64 (BitVec.ofNat 64 len))

theorem uninit16_split_8_8 (p : BitVec 64) :
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8) = ptsToUninit p 16 :=
  (ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide)).symm

theorem uninit152_split_8_144 (p : BitVec 64) :
    ptsToUninit p 152 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 144) :=
  ptsToUninit_add (addr := p) (m := 8) (n := 144) (by decide)

theorem uninit152_split_48_104 (p : BitVec 64) :
    ptsToUninit p 152 = (ptsToUninit p 48 ∗ ptsToUninit (p + 48#64) 104) :=
  ptsToUninit_add (addr := p) (m := 48) (n := 104) (by decide)

theorem uninit152_split_104_48 (p : BitVec 64) :
    ptsToUninit p 152 = (ptsToUninit p 104 ∗ ptsToUninit (p + 104#64) 48) :=
  ptsToUninit_add (addr := p) (m := 104) (n := 48) (by decide)

theorem uninit152_split_24_128 (p : BitVec 64) :
    ptsToUninit p 152 = (ptsToUninit p 24 ∗ ptsToUninit (p + 24#64) 128) :=
  ptsToUninit_add (addr := p) (m := 24) (n := 128) (by decide)

theorem uninit152_split_8_8_8_128 (p : BitVec 64) :
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 128) =
      ptsToUninit p 152 := by
  rw [ptsToUninit_add (addr := p) (m := 24) (n := 128) (by decide),
      ptsToUninit_add (addr := p) (m := 16) (n := 8) (by decide),
      ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide)]; simp only [sepConj_assoc]

theorem uninit48_split_8_8_32 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 32) := by
  rw [ptsToUninit_add (addr := p) (m := 16) (n := 32) (by decide),
      ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide)]; simp only [sepConj_assoc]

theorem uninit48_split_8_1_1_38 (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 1 ∗ ptsToUninit (p + 10#64) 38) := by
  rw [ptsToUninit_add (addr := p) (m := 10) (n := 38) (by decide),
      ptsToUninit_add (addr := p) (m := 9) (n := 1) (by decide),
      ptsToUninit_add (addr := p) (m := 8) (n := 1) (by decide)]; simp only [sepConj_assoc]

theorem forget_slice16_pair (p d len : BitVec 64) :
    (ptsTo p .full (leBytes64 d) ∗ ptsTo (p + 8#64) .full (leBytes64 len)) ⊢ |==> ptsToUninit p 16 := by
  iStart as [h0 h1]
  iMod (ptsTo_forget_u64 p d) with [h0] as u0
  iMod (ptsTo_forget_u64 (p + 8#64) len) with [h1] as u1
  iModIntro; iDestruct (Entails.of_eq (uninit16_split_8_8 p)) with [u0 u1] as hu; iExact hu

theorem prostDecodeErrLe_of_inner0 (block : BitVec 64 → Nat → SepProp) (k : Nat) (p : BitVec 64)
    (kb : List (BitVec 8)) (hno : ProstKindNonOwning kb) :
    ProstDecodeErrorInnerOwn block p kb 0 [] ⊢ ProstDecodeErrLeOwn block k p := by
  refine Entails.trans ?_ (sepExists_intro _ kb)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ [])
  exact pure_sepConj_intro_left ⟨hno, Nat.zero_le k, fun _ => rfl, fun h => False.elim (h rfl)⟩ Entails.rfl

theorem ptsTo_join_word_pad40 (p w : BitVec 64) (pad : List (BitVec 8)) (hp : pad.length = 40) :
    (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full pad) = ptsTo p .full (leBytes64 w ++ pad) := by
  rw [ptsTo_append (by rw [length_leBytes64, hp]; decide), length_leBytes64]; rfl

theorem ptsTo_join_pair_pad32 (p w0 w1 : BitVec 64) (pad : List (BitVec 8)) (hp : pad.length = 32) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsTo (p + 16#64) .full pad) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ pad) := by
  have h1 : (ptsToU64 (p + 8#64) .full w1 ∗ ptsTo (p + 16#64) .full pad) =
      ptsTo (p + 8#64) .full (leBytes64 w1 ++ pad) := by
    rw [ptsTo_append (by rw [length_leBytes64, hp]; decide), length_leBytes64,
        show (p + 8#64) + 8#64 = p + 16#64 by bv_omega]; rfl
  have h2 := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0)
    (bs2 := leBytes64 w1 ++ pad) (by simp [hp])).symm
  rw [length_leBytes64] at h2
  rw [h1]; change (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1 ++ pad)) = _
  rw [h2, List.append_assoc]

theorem ptsTo_join_wt_pad38 (p w : BitVec 64) (b0 b1 : BitVec 8) (pad : List (BitVec 8))
    (hp : pad.length = 38) :
    (ptsToU64 p .full w ∗ ptsToU8 (p + 8#64) .full b0 ∗ ptsToU8 (p + 9#64) .full b1 ∗
      ptsTo (p + 10#64) .full pad) =
      ptsTo p .full (leBytes64 w ++ [b0, b1] ++ pad) := by
  have h1 : (ptsToU8 (p + 9#64) .full b1 ∗ ptsTo (p + 10#64) .full pad) =
      ptsTo (p + 9#64) .full ([b1] ++ pad) := by
    rw [ptsTo_append (by simp [hp]), List.length_singleton,
        show (p + 9#64) + 1#64 = p + 10#64 by bv_omega]; rfl
  have h2 : (ptsToU8 (p + 8#64) .full b0 ∗ ptsTo (p + 9#64) .full ([b1] ++ pad)) =
      ptsTo (p + 8#64) .full ([b0, b1] ++ pad) := by
    have ha := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := [b0])
      (bs2 := [b1] ++ pad) (by simp [hp])).symm
    rw [List.length_singleton, show (p + 8#64) + 1#64 = p + 9#64 by bv_omega] at ha; exact ha
  have h3 : (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full ([b0, b1] ++ pad)) =
      ptsTo p .full (leBytes64 w ++ ([b0, b1] ++ pad)) := by
    have ha := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w)
      (bs2 := [b0, b1] ++ pad) (by simp [hp])).symm
    rw [length_leBytes64] at ha; exact ha
  rw [h1, h2, h3, List.append_assoc]

theorem ptsToU64_zero_split (p : BitVec 64) :
    ptsToU64 p .full 0#64 = (ptsToU32 p .full 0#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  dsimp only [ptsToU64, ptsToU32]
  rw [show leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 by decide, ptsTo_append (by decide)]; rfl

theorem ptsToU64_one_split (p : BitVec 64) :
    ptsToU64 p .full 1#64 = (ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  dsimp only [ptsToU64, ptsToU32]
  rw [show leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 by decide, ptsTo_append (by decide)]; rfl

theorem forget_res24_ok_152 (p val adv : BitVec 64) :
    (ptsTo p .full (leBytes32 0#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32) ∗
      ptsTo (p + 8#64) .full (leBytes64 val) ∗ ptsTo (p + 16#64) .full (leBytes64 adv) ∗
      ptsToUninit (p + 24#64) 128) ⊢ |==> ptsToUninit p 152 := by
  iStart as [t0 [t1 [hv [ha h128]]]]
  iDestruct (Entails.of_eq (ptsToU64_zero_split p).symm) with [t0 t1] as ht
  iMod (ptsTo_forget_u64 p 0#64) with [ht] as u0
  iMod (ptsTo_forget_u64 (p + 8#64) val) with [hv] as u8
  iMod (ptsTo_forget_u64 (p + 16#64) adv) with [ha] as u16
  iModIntro; iDestruct (Entails.of_eq (uninit152_split_8_8_8_128 p)) with [u0 u8 u16 h128] as hu; iExact hu

theorem forget_res24_err_152 (p boxPtr : BitVec 64) {pad8 : List (BitVec 8)} (hp8 : pad8.length = 8) :
    (ptsTo p .full (leBytes32 1#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32) ∗
      ptsTo (p + 8#64) .full (leBytes64 boxPtr) ∗ ptsTo (p + 16#64) .full pad8 ∗
      ptsToUninit (p + 24#64) 128) ⊢ |==> ptsToUninit p 152 := by
  iStart as [t0 [t1 [hb [hp h128]]]]
  iDestruct (Entails.of_eq (ptsToU64_one_split p).symm) with [t0 t1] as ht
  iMod (ptsTo_forget_u64 p 1#64) with [ht] as u0
  iMod (ptsTo_forget_u64 (p + 8#64) boxPtr) with [hb] as u8
  iMod (ptsTo_forget_bytes (p + 16#64) pad8 8 hp8) with [hp] as u16
  iModIntro; iDestruct (Entails.of_eq (uninit152_split_8_8_8_128 p)) with [u0 u8 u16 h128] as hu; iExact hu

theorem ro_cst16_off0_extract {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl) :
    ctx ⊢ ctx ∗ ptsTo (pl.atomAddr cst16_off0Atom.id) .discarded
      (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) := by
  have hro : ctx ⊢ RODataAtomLoaded cst16_off0Atom pl :=
    Entails.trans hmro (by unfold ProtocolMergedRoCtx; sep_cancel)
  have hsub : 0 + 16 ≤ cst16_off0Atom.size := by decide
  have htk : (cst16_off0Atom.bytes.drop 0).take 16 = leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by
    decide
  have hslice : RODataAtomLoaded cst16_off0Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off0Atom.id) .discarded (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) := by
    have h := roDataAtomLoaded_extract_slice (atom := cst16_off0Atom) (pl := pl) hsub
    rwa [BitVec.add_zero, htk] at h
  exact Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro hslice))

theorem ro_cst8_off0_extract {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl) :
    ctx ⊢ ctx ∗ ptsTo (pl.atomAddr cst8_off0Atom.id) .discarded (leBytes64 1#64) := by
  have hro : ctx ⊢ RODataAtomLoaded cst8_off0Atom pl :=
    Entails.trans hmro (by unfold ProtocolMergedRoCtx; sep_cancel)
  have hsub : 0 + 8 ≤ cst8_off0Atom.size := by decide
  have htake : (cst8_off0Atom.bytes.drop 0).take 8 = leBytes64 1#64 := by decide
  have hslice : RODataAtomLoaded cst8_off0Atom pl ⊢
      ptsTo (pl.atomAddr cst8_off0Atom.id) .discarded (leBytes64 1#64) := by
    have h := roDataAtomLoaded_extract_slice (atom := cst8_off0Atom) (pl := pl) hsub
    rwa [BitVec.add_zero, htake] at h
  exact Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro hslice))

theorem err0_peek_nz (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) :
    ProstDecodeErr0Own block p ⊢ ⌜p ≠ 0#64⌝ ∗ ProstDecodeErr0Own block p := by
  dsimp only [ProstDecodeErr0Own, ProstDecodeErrorInnerOwn,
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProstDecodeErrorBoxOwn]
  exact AtomSep.sepExists_elim fun kb => pure_sepConj_elim_left fun hno =>
    AtomSep.sepExists_elim fun sp => pure_sepConj_elim_left fun h =>
      pure_sepConj_intro_left h.1 (Entails.trans
        (pure_sepConj_intro_left hno (Entails.trans (pure_sepConj_intro_left h Entails.rfl)
          (sepExists_intro (fun sp => ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + 72 ≤ Arm64.USER_VA_LIMIT ∧
            p.toNat + 72 ≤ 2 ^ 64 ∧ kb.length = 48⌝ ∗ ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full sp ∗
            ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 ([] : List ProstStackEntry).length) ∗
            ptsTo (p + 24#64) .full kb ∗ block p 72 ∗
            LibsignalBinary.Proofs.Protocol.DefsLayout.ProstStackBufOwn block 0 sp []) sp)))
        (sepExists_intro (fun kb => ⌜ProstKindNonOwning kb⌝ ∗
          ∃ₛ sp, ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + 72 ≤ Arm64.USER_VA_LIMIT ∧
            p.toNat + 72 ≤ 2 ^ 64 ∧ kb.length = 48⌝ ∗ ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full sp ∗
            ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 ([] : List ProstStackEntry).length) ∗
            ptsTo (p + 24#64) .full kb ∗ block p 72 ∗
            LibsignalBinary.Proofs.Protocol.DefsLayout.ProstStackBufOwn block 0 sp []) kb))

private theorem inner_peek_nz (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (kb : List (BitVec 8)) :
    ProstDecodeErrorInnerOwn block p kb 0 [] ⊢
      ⌜p ≠ 0#64⌝ ∗ ProstDecodeErrorInnerOwn block p kb 0 [] := by
  dsimp only [ProstDecodeErrorInnerOwn,
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProstDecodeErrorBoxOwn]
  exact AtomSep.sepExists_elim fun sp => pure_sepConj_elim_left fun h =>
    pure_sepConj_intro_left h.1 (Entails.trans (pure_sepConj_intro_left h Entails.rfl)
      (sepExists_intro (fun sp => ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + 72 ≤ Arm64.USER_VA_LIMIT ∧
        p.toNat + 72 ≤ 2 ^ 64 ∧ kb.length = 48⌝ ∗ ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full sp ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 ([] : List ProstStackEntry).length) ∗
        ptsTo (p + 24#64) .full kb ∗ block p 72 ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.ProstStackBufOwn block 0 sp []) sp))

theorem bv_zext32_trunc8 (v : BitVec 64) {wt : WireType}
    (h : v.truncate 8 = BitVec.ofNat 8 wt.toNat) :
    (BitVec.zeroExtend 64 (v.truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat := by
  rw [← h]; bv_solve

theorem bv_zext32_trunc32 (v : BitVec 64) {d : Nat}
    (h : v.truncate 32 = BitVec.ofNat 32 d) :
    (BitVec.zeroExtend 64 (v.truncate 32)).truncate 32 = BitVec.ofNat 32 d := by
  rw [← h]; bv_solve

theorem sub_w32_one (x4 : BitVec 64) {d : Nat} (hd2 : 2 ≤ d) (hd32 : d < 2 ^ 32)
    (hx4 : x4.truncate 32 = BitVec.ofNat 32 d) :
    (BitVec.zeroExtend 64 (x4.truncate 32 - 1#32)).truncate 32 = BitVec.ofNat 32 (d - 1) := by
  have htr : (BitVec.zeroExtend 64 (x4.truncate 32 - 1#32)).truncate 32 = x4.truncate 32 - 1#32 := by bv_solve
  rw [htr, hx4]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := rfl
  omega

theorem cap_add1_ne_zero (cap : Nat) (hc63 : cap < 2 ^ 63) :
    ((AtomSep.addPState (BitVec.ofNat 64 cap) 1#64).z) = false := by
  simp only [AtomSep.addPState, AtomSep.AddWithCarry]
  have hne : BitVec.setWidth 64 (1#65 + BitVec.setWidth 65 (BitVec.ofNat 64 cap)) ≠ 0#64 := by
    intro h; have h1 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    have h65 : (2 : Nat) ^ 65 = 36893488147419103232 := rfl
    have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
    omega
  simp [hne]

theorem niche_add1_zero : ((AtomSep.addPState vecNoneNicheWord 1#64).z) = true := by decide

theorem slt_one_eq_true_iff {cap : Nat} (h63 : cap < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 cap) 1#64 = true ↔ cap = 0 := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.slt, BitVec.toInt, htn, show (1#64 : BitVec 64).toNat = 1 from rfl,
    decide_eq_true_eq]; omega

theorem rustVecU8Own_unfold (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block p dq bs =
      (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p dq (BitVec.ofNat 64 cap) ∗
        ptsToU64 (p + 8#64) dq bufPtr ∗
        ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr dq bs ∗
           (if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
            else emp))) := rfl

theorem lsb7_false_of_sext32_zext64_lsb31_false (b : BitVec 8)
    (h : ((b.signExtend 32).zeroExtend 64).getLsbD 31 = false) : b.getLsbD 7 = false := by
  revert b h; decide

theorem lsb7_of_sext64_getElem {b : BitVec 8} {v : Bool}
    (h : (BitVec.signExtend 64 b)[63] = v) : b.getLsbD 7 = v := by
  have h1 : b[7] = v := (signExtend64_lsb63_eq b).symm.trans h
  simpa [BitVec.getLsbD_eq_getElem] using h1

theorem decodeVarint_fast1 (b0 : BitVec 8) (rest : List (BitVec 8))
    (h : b0.getLsbD 7 = false) :
    decodeVarint (b0 :: rest) = some (b0.zeroExtend 64, rest) := by
  have hle : b0.toNat ≤ 127 := by
    have hb := b0.isLt
    have hbit : b0.toNat / 128 % 2 = 0 := by
      simpa [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow] using h
    omega
  have hand : b0.zeroExtend 64 &&& 127#64 = b0.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    have hlt : b0.toNat < 128 := by omega
    have h64 : (b0.zeroExtend 64).toNat = b0.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hmod : (b0.zeroExtend 64 &&& 127#64).toNat = b0.toNat % 128 := by
      rw [BitVec.toNat_and, h64, show (127#64 : BitVec 64).toNat = 2 ^ 7 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [hmod, h64, Nat.mod_eq_of_lt hlt]
  unfold CryptoVerification.LibsignalProtoCodec.decodeVarint
    CryptoVerification.LibsignalProtoCodec.decodeVarintAux
  simp [hle, hand]

theorem signExtend64_eq_zeroExtend64 (b0 : BitVec 8) (h : b0.getLsbD 7 = false) :
    b0.signExtend 64 = b0.zeroExtend 64 := by
  revert b0 h; decide

theorem wt_eq_lengthDelimited_of_ne {wt : WireType} {x2 : BitVec 64}
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hne : (x2.truncate 32 &&& 0xff#32 == 2#32) = true) :
    wt = .lengthDelimited := by
  cases wt <;> simp [WireType.toNat] at hx2
  · exfalso; have h32 : (x2.truncate 32 &&& 0xff#32) = 0#32 := by bv_solve
    simp [h32] at hne
  · exfalso; have h32 : (x2.truncate 32 &&& 0xff#32) = 1#32 := by bv_solve
    simp [h32] at hne
  · rfl
  · exfalso; have h32 : (x2.truncate 32 &&& 0xff#32) = 3#32 := by bv_solve
    simp [h32] at hne
  · exfalso; have h32 : (x2.truncate 32 &&& 0xff#32) = 4#32 := by bv_solve
    simp [h32] at hne
  · exfalso; have h32 : (x2.truncate 32 &&& 0xff#32) = 5#32 := by bv_solve
    simp [h32] at hne

/-! ## 3. `ProtoMergeEnv` Callee Wrappers -/

theorem u_dealloc_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (t : Nat) (ht : t ≤ 2)
    (ptr : BitVec 64) (req errP errS : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec (E.ErrHeap t) E.Block ptr req errP errS E.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre (by dsimp only [freeBlockNoRefundSpec]; sep_perm :
      _ ⊢ ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp E.freeStackNeed ∗
          ptsToUninit ptr req ∗ E.Block ptr req ∗ E.ErrHeap t errP errS))
    (Reaches.pure_left fun ⟨hx0, hne⟩ => ?_)
  refine E.enter_err_no_alloc (srcTier := t) (targetTier := t) (errPIn := errP) (errSIn := errS)
    (errPOut := errP) (errSOut := errS) (Nat.le_refl _) ht (Nat.le_refl _) (Nat.le_refl _)
    (by sep_perm) fun mErr paE saE paFloorE saFloorE hBlk _ _ hf _ hmErr hpaE hsaE hHeap => ?_
  have hcall := rust_dealloc_block_in_runtime_ctx mErr ptr req paE saE hpl.runtime hrt hmErr
  refine Reaches.mono_pre (by
      dsimp only [freeBlockBudgetSpec]; rw [hBlk, hf]
      rw [pure_eq_emp ⟨hx0, hne⟩, emp_sepConj]; sep_perm)
    (Reaches.mono_post (fun _ => by
      dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]; rw [hf]
      exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (Entails.trans (mErr.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _))
          (hHeap paE saE hpaE hsaE))))))
      (hcall rb mErr.freeStackNeed hsp (Nat.le_refl _)))

theorem u_drop_vec_mk_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (t : Nat) (ht : t ≤ 2)
    (hdrPtr : BitVec 64) (mks : List ProtoMessageKeyData) (errP errS : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr dropGlueVecMkAtom.id) ctx
      (dropGlueVecMkSpec (E.ErrHeap t) E.Block hdrPtr mks errP errS E.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre (by dsimp only [dropGlueVecMkSpec]; sep_perm :
      _ ⊢ ⌜rb.x0 = hdrPtr⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (48 + E.freeStackNeed) ∗
          VecProtoMessageKeyOwn E.Block hdrPtr .full mks ∗ E.ErrHeap t errP errS))
    (Reaches.pure_left fun hx0 => ?_)
  refine E.enter_err_no_alloc (srcTier := t) (targetTier := t) (errPIn := errP) (errSIn := errS)
    (errPOut := errP) (errSOut := errS) (Nat.le_refl _) ht (Nat.le_refl _) (Nat.le_refl _)
    (by sep_perm) fun mErr paE saE paFloorE saFloorE hBlk _ _ hf _ hmErr hpaE hsaE hHeap => ?_
  have hcall := drop_glue_vec_message_key_atom_ok mErr hdrPtr mks paE saE hpl halloc hrt hmErr
  refine Reaches.mono_pre (by
      dsimp only [dropGlueVecMkSpec]; rw [hBlk, hf]
      rw [pure_eq_emp hx0, emp_sepConj]; sep_perm)
    (Reaches.mono_post (fun _ => by
      dsimp only [dropGlueVecMkSpec]; rw [hf]
      exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (hHeap paE saE hpaE hsaE))))))
      (hcall rb (48 + mErr.freeStackNeed) hsp (Nat.le_refl _)))

@[expose] def uErrFromSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (t : Nat)
    (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat) : AbiSpec where
  stackNeed := 32 + E.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ kindBytes.length = 48 ∧ ProstKindNonOwning kindBytes ∧
      t ≤ 2 ∧ E.err72P ≤ pa ∧ E.err72S ≤ sa⌝ ∗
    ptsTo kindPtr .full kindBytes ∗ E.Heap pa sa
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64⌝ ∗ ptsTo kindPtr .full kindBytes ∗
    ProstDecodeErrorInnerOwn E.Block rb'.x0 kindBytes 0 [] ∗
    E.ErrHeap t (pa - E.err72P) (sa - E.err72S)

theorem u_err_from_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (t : Nat)
    (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr decodeErrorFromKindSym) ctx (uErrFromSpec E t kindPtr kindBytes pa sa) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre (by dsimp only [uErrFromSpec]; sep_perm :
      _ ⊢ ⌜rb.x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ kindBytes.length = 48 ∧ ProstKindNonOwning kindBytes ∧
        t ≤ 2 ∧ E.err72P ≤ pa ∧ E.err72S ≤ sa⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + E.mallocStackNeed) ∗
          ptsTo kindPtr .full kindBytes ∗ E.Heap pa sa))
    (Reaches.pure_left fun ⟨hx0, h48b, h48, _hkb, ht2, hpa, hsa⟩ => ?_)
  refine E.enter_err72_from_heap (paCur := pa) (saCur := sa) (targetTier := t)
    (errPOut := pa - E.err72P) (errSOut := sa - E.err72S)
    ht2 (by omega) (by omega) (by sep_perm)
    fun mErr paE saE paFloorE saFloorE hBlk hm _ _ hext _ hpaE hsaE hHeap => ?_
  have hcall := hext.prost_err_from_ok kindPtr .full kindBytes paE saE
  refine Reaches.mono_pre (by
      dsimp only [prostDecodeErrorFromCallSpec]; rw [hm]
      rw [pure_eq_emp ⟨hx0, h48b, h48, by omega, by omega⟩, emp_sepConj]; sep_perm)
    (Reaches.mono_post (fun _ => by
      dsimp only [uErrFromSpec, prostDecodeErrorFromCallSpec]; rw [hBlk, hm]
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ ?_)))
      sep_rw [inner_peek_nz E.Block rb'.x0 kindBytes,
        hHeap (paE - mallocPhysCost 72) (saE - mallocSlotsCost 72) (by omega) (by omega)]
      sep_perm)
      (hcall rb (32 + mErr.mallocStackNeed) hsp (Nat.le_refl _)))

@[expose] def uErrPushSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (tSrc tDst : Nat)
    (selfPtr boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry) (errPIn errSIn : Nat) : AbiSpec where
  stackNeed := 176 + Nat.max E.mallocStackNeed E.reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
      rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧ tDst ≤ 2 ∧
      ((cap = 0 ∧ es = [] ∧ tSrc < tDst ∧ E.errPushP ≤ errPIn ∧ E.errPushS ≤ errSIn) ∨
       (cap = 4 ∧ es.length < 4 ∧ tSrc ≤ tDst))⌝ ∗
    ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrorInnerOwn E.Block boxPtr kindBytes cap es ∗
    E.ErrHeap tSrc errPIn errSIn
  post := fun _ _ =>
    ptsToU64 selfPtr .full boxPtr ∗
    ProstDecodeErrorInnerOwn E.Block boxPtr kindBytes 4 (es ++ [entry]) ∗
    E.ErrHeap tDst (if cap = 0 then errPIn - E.errPushP else errPIn)
      (if cap = 0 then errSIn - E.errPushS else errSIn)

theorem u_err_push_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (tSrc tDst : Nat)
    (selfPtr boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry) (errPIn errSIn : Nat) :
    AbiCallOk onExit (pl.symAddr decodeErrorPushSym) ctx
      (uErrPushSpec E tSrc tDst selfPtr boxPtr kindBytes cap es entry errPIn errSIn) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre (by dsimp only [uErrPushSpec]; sep_perm :
      _ ⊢ ⌜rb.x0 = selfPtr ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
        rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧ tDst ≤ 2 ∧
        ((cap = 0 ∧ es = [] ∧ tSrc < tDst ∧ E.errPushP ≤ errPIn ∧ E.errPushS ≤ errSIn) ∨
         (cap = 4 ∧ es.length < 4 ∧ tSrc ≤ tDst))⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (176 + Nat.max E.mallocStackNeed E.reallocStackNeed) ∗
          ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrorInnerOwn E.Block boxPtr kindBytes cap es ∗
          E.ErrHeap tSrc errPIn errSIn))
    (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hx4, htDst, hcase⟩ => ?_)
  rcases hcase with ⟨rfl, rfl, hltT, hpa, hsa⟩ | ⟨rfl, hlt, hleT⟩
  · refine E.enter_err_from_tier (srcTier := tSrc) (targetTier := tDst) (errPIn := errPIn) (errSIn := errSIn)
      (errPOut := errPIn - E.errPushP) (errSOut := errSIn - E.errPushS) hltT htDst (by omega) (by omega)
      (by sep_perm) fun mErr paE saE paFloorE saFloorE hBlk hm hr _ hext _ hpaE hsaE hHeap => ?_
    have hcall := hext.prost_err_push_ok selfPtr .full boxPtr kindBytes 0 [] entry paE saE
    have hbud : ProstPushBudgetOk 0 0 paE saE := by
      dsimp only [ProstPushBudgetOk, DefsSpecsWire.ProstGrowBudgetOk, prostRawVecGrowOneCap]
      have h128 : 32 * Nat.max 4 (2 * 0) = 128 := by decide
      rw [h128]; exact ⟨by decide, by omega, by omega⟩
    refine Reaches.mono_pre (by
        dsimp only [prostDecodeErrorPushCallSpec]; rw [hBlk, hm, hr]
        rw [pure_eq_emp ⟨hx0, hx1, hx2, hx3, hx4, hbud⟩, emp_sepConj]; sep_perm)
      (Reaches.mono_post (fun _ => by
        dsimp only [uErrPushSpec, prostDecodeErrorPushCallSpec, prostPushCapAfter, prostPushPhysAfter,
          prostPushSlotsAfter, prostGrowPhysAfter, prostGrowSlotsAfter, prostRawVecGrowOneCap]
        have h128 : 32 * Nat.max 4 (2 * 0) = 128 := by decide
        rw [hBlk, hm, hr]; simp only [↓reduceIte, List.length_nil, h128, Nat.lt_irrefl]
        exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hHeap _ _ (by omega) (by omega))))))))
        (hcall rb (176 + Nat.max mErr.mallocStackNeed mErr.reallocStackNeed) hsp (Nat.le_refl _)))
  · refine E.enter_err_no_alloc (srcTier := tSrc) (targetTier := tDst) (errPIn := errPIn) (errSIn := errSIn)
      (errPOut := errPIn) (errSOut := errSIn) hleT htDst (Nat.le_refl _) (Nat.le_refl _)
      (by sep_perm) fun mErr paE saE paFloorE saFloorE hBlk hm hr _ hext _ hpaE hsaE hHeap => ?_
    have hcall := hext.prost_err_push_ok selfPtr .full boxPtr kindBytes 4 es entry paE saE
    have hbud : ProstPushBudgetOk 4 es.length paE saE := by
      dsimp only [ProstPushBudgetOk]; simp [hlt]
    refine Reaches.mono_pre (by
        dsimp only [prostDecodeErrorPushCallSpec]; rw [hBlk, hm, hr]
        rw [pure_eq_emp ⟨hx0, hx1, hx2, hx3, hx4, hbud⟩, emp_sepConj]; sep_perm)
      (Reaches.mono_post (fun _ => by
        dsimp only [uErrPushSpec, prostDecodeErrorPushCallSpec, prostPushCapAfter, prostPushPhysAfter, prostPushSlotsAfter]
        rw [hBlk, hm, hr]; simp only [hlt, ↓reduceIte, show ¬((4 : Nat) = 0) by decide]
        exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hHeap paE saE hpaE hsaE)))))))
        (hcall rb (176 + Nat.max mErr.mallocStackNeed mErr.reallocStackNeed) hsp (Nat.le_refl _)))

/-! ## 4. Shared V2 Exit, Error Cascade & Tail-Call Blocks -/

section Exits
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (c : SSCtx onExit pl ctx)

set_option hygiene false in
local macro "v2_call_ss" sym:num aLocs:ident rLocs:ident abi:term:max hok:term:max " stack " hst:tactic : tactic => `(tactic| (
  have hle_tmp : ($abi).stackNeed ≤ c.E.ssSubStack c.depth := ?_
  swap
  $hst
  have hchk_tmp := checkCall_ss pl (mcs := c.E.ssSubStack c.depth) (sym := $sym) (aLocs := $aLocs) (rLocs := $rLocs) (st := ($abi).stackNeed) (by decide) hle_tmp
  have hcal_spec_tmp : _ ⊢ FnSpecAt onExit (ssTarget pl $sym)
      (CallSpec.ofAbiSpec { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $abi) :=
    fnSpecAt_of_abiCallOk_ofAbiSpec (onExit := onExit) { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $hok
  dsimp only [ssTarget, sessionStructMergeFieldMachCFG] at hcal_spec_tmp
  iDestruct (hcal_spec_tmp) with [#hctx] as #hcal_tmp
  wp_call (CallSpec.ofAbiSpec { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $abi)
  clear hle_tmp hchk_tmp hcal_spec_tmp
  dsimp only [CallSpec.ofAbiSpec, g0, g1, g2, g3, g4, g5, CallSig.regsOfVals, RegLoc.write, AbiVal.as64, AtomSep.ABI.V2.writeGpr8]))

theorem ss_b105_ok (sd' : ProtoSessionData) (bs' : List (BitVec 8)) (paCur saCur : Nat)
    (hres : c.res = some (sd', bs')) (hpa : c.physOut ≤ paCur) (hsa : c.slotsOut ≤ saCur) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd' ∗
      c.cur bs' ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 105 [.i64 0#64] := by
  iStart as [#hctx [hab [hsd [hcur [hdata hheap]]]]]
  wp_ret_raw
  dsimp only [ssPost, ssTailPost, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    CallSpec.a64, CallSpec.listGetD, AbiVal.as64]; rw [hres]; dsimp only
  iSplitR [hab]
  · iSplitL []; · iPureIntro; exact rfl
    iSplitL [hsd]; · iExact hsd
    iSplitL [hcur]; · iExact hcur
    iSplitL [hdata]; · iExact hdata
    iApply (c.E.Heap_mono hpa hsa); iExact hheap
  · iExact hab

theorem ss_b142_ok (sd' : ProtoSessionData) (bs' : List (BitVec 8)) (paCur saCur : Nat)
    (hres : c.res = some (sd', bs')) (hpa : c.physOut ≤ paCur) (hsa : c.slotsOut ≤ saCur) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd' ∗
      c.cur bs' ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 142 [] := by
  iStart as [#hctx [hab [hsd [hcur [hdata hheap]]]]]
  wp_steps; wp_jump
  iApply (ss_b105_ok c sd' bs' paCur saCur hres hpa hsa)
  iFrame!

theorem ss_b105_err (t : Nat) (errPtr : BitVec 64) (sdErr : ProtoSessionData) (errP errS : Nat)
    (hres : c.res = none) (ht : t ≤ 2) (hpa : c.physOut ≤ errP) (hsa : c.slotsOut ≤ errS) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
      ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrLeOwn c.E.Block 3 errPtr ∗ c.E.ErrHeap t errP errS) ⊢
      c.wp 105 [.i64 errPtr] := by
  iStart as [#hctx [hab [hsd [hbuf [hsl [hdata [herr hheap]]]]]]]
  wp_ret_raw
  dsimp only [ssPost, ssTailPost, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    CallSpec.a64, CallSpec.listGetD, AbiVal.as64]; rw [hres]; dsimp only
  iSplitR [hab]
  · iExists sdErr
    iSplitL [hsd]; · iExact hsd
    iSplitL [hbuf]; · iExact hbuf
    iSplitL [hsl]; · iExact hsl
    iSplitL [hdata]; · iExact hdata
    iSplitL [herr]; · iExact herr
    iApply (c.E.ErrHeap_mono ht hpa hsa); iExact hheap
  · iExact hab

theorem ss_b104_err_inner (t cap : Nat) (errPtr mPtr mLen fPtr fLen : BitVec 64)
    (sd : ProtoSessionData) (kindBytes : List (BitVec 8)) (es : List ProstStackEntry) (errP errS : Nat)
    (hres : c.res = none) (hno : ProstKindNonOwning kindBytes)
    (hcase : (cap = 0 ∧ es = [] ∧ t < 2 ∧ c.physOut + c.E.errPushP ≤ errP ∧ c.slotsOut + c.E.errPushS ≤ errS) ∨
             (cap = 4 ∧ es.length ≤ 2 ∧ t ≤ 2 ∧ c.physOut ≤ errP ∧ c.slotsOut ≤ errS)) :
    (□ ctx ∗ ptsToU64 (c.ab 0) .full errPtr ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗
      SessionStructureOwn c.E.Block c.selfPtr .full sd ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrorInnerOwn c.E.Block errPtr kindBytes cap es ∗ c.E.ErrHeap t errP errS) ⊢
      c.wp 104 [.i64 mPtr, .i64 mLen, .i64 fPtr, .i64 fLen] := by
  let ent : ProstStackEntry := ⟨mPtr, mLen, fPtr, fLen⟩
  have hpre : (cap = 0 ∧ es = [] ∧ t < 2 ∧ c.E.errPushP ≤ errP ∧ c.E.errPushS ≤ errS) ∨
      (cap = 4 ∧ es.length < 4 ∧ t ≤ 2) := by
    rcases hcase with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, _, _⟩
    · exact Or.inl ⟨h1, h2, h3, by omega, by omega⟩
    · exact Or.inr ⟨h1, by omega, h3⟩
  have hstk : 176 + Nat.max c.E.mallocStackNeed c.E.reallocStackNeed ≤ c.E.ssSubStack c.depth :=
    Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.2.1 c.stack_bounds.1
  iStart as [#hctx [hab0 [hab8 [hsd [hbuf [hsl [hdata [hinn hheap]]]]]]]]
  wp_steps
  v2_call_ss 2 g5 g0 (uErrPushSpec c.E t 2 (c.ab 0) errPtr kindBytes cap es ent errP errS)
    (u_err_push_ok c.E t 2 (c.ab 0) errPtr kindBytes cap es ent errP errS) stack (dsimp [uErrPushSpec]; exact hstk)
  iSplitR [hab8 hsd hbuf hsl hdata]
  · dsimp only [uErrPushSpec]; iSplitL []; · iPureIntro; exact ⟨rfl, rfl, rfl, rfl, rfl, by decide, hpre⟩
    iSplitL [hab0]; · iExact hab0
    iSplitL [hinn]; · iExact hinn
    iExact hheap
  iIntros hpost
  dsimp only [uErrPushSpec, ptsToU64]
  iDestruct hpost as [hab0 [hinn hheap]]
  wp_steps; wp_jump
  iMod (ptsTo_forget_u64 (c.ab 0) errPtr) with [hab0] as hab0
  iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0)).symm) with [hab0 hab8] as hab
  have hcap4 : prostPushCapAfter cap es.length = 4 := by
    rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, hle, _⟩
    · decide
    · dsimp only [prostPushCapAfter]; simp [show es.length < 4 by omega]
  have hle2 : es.length ≤ 2 := by rcases hcase with ⟨_, rfl, _⟩ | ⟨_, hle, _⟩ <;> simp_all
  have hle_after := prostDecodeErrLe_after_push c.E.Block 3 errPtr kindBytes cap es ent hno (by omega) hcap4
  rw [hcap4] at hle_after
  iDestruct (hle_after) with [hinn] as herr
  have hpa' : c.physOut ≤ (if cap = 0 then errP - c.E.errPushP else errP) := by
    rcases hcase with ⟨rfl, _, _, h4, _⟩ | ⟨rfl, _, _, h4, _⟩ <;> simp <;> omega
  have hsa' : c.slotsOut ≤ (if cap = 0 then errS - c.E.errPushS else errS) := by
    rcases hcase with ⟨rfl, _, _, _, h5⟩ | ⟨rfl, _, _, _, h5⟩ <;> simp <;> omega
  iApply (ss_b105_err c 2 errPtr sd _ _ hres (Nat.le_refl _) hpa' hsa')
  iFrame!

theorem ss_b104_err_le2 (t : Nat) (errPtr mPtr mLen fPtr fLen : BitVec 64)
    (sd : ProtoSessionData) (errP errS : Nat) (hres : c.res = none) (ht : t < 2)
    (hpa : c.physOut + c.E.errPushP ≤ errP) (hsa : c.slotsOut + c.E.errPushS ≤ errS) :
    (□ ctx ∗ ptsToU64 (c.ab 0) .full errPtr ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗
      SessionStructureOwn c.E.Block c.selfPtr .full sd ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrLeOwn c.E.Block 2 errPtr ∗ c.E.ErrHeap t errP errS) ⊢
      c.wp 104 [.i64 mPtr, .i64 mLen, .i64 fPtr, .i64 fLen] := by
  iStart as [#hctx [hab0 [hab8 [hsd [hbuf [hsl [hdata [herr hheap]]]]]]]]
  dsimp only [ProstDecodeErrLeOwn]
  iDestruct herr as ⟨%kindBytes, %cap, %es, %hpure, hinn⟩
  obtain ⟨hno, hle2, hc0, hc4⟩ := hpure
  cases es with
  | nil =>
    have hc := hc0 rfl; subst hc
    iApply (ss_b104_err_inner c t 0 errPtr mPtr mLen fPtr fLen sd kindBytes [] errP errS hres hno
      (Or.inl ⟨rfl, rfl, ht, hpa, hsa⟩))
    iFrame!
  | cons e es' =>
    have hc := hc4 (by simp); subst hc
    iApply (ss_b104_err_inner c t 4 errPtr mPtr mLen fPtr fLen sd kindBytes (e :: es') errP errS hres hno
      (Or.inr ⟨rfl, hle2, by omega, by omega, by omega⟩))
    iFrame!

theorem ss_b104_err_err0 (t : Nat) (errPtr mPtr mLen fPtr fLen : BitVec 64)
    (sd : ProtoSessionData) (errP errS : Nat) (hres : c.res = none) (ht : t < 2)
    (hpa : c.physOut + c.E.errPushP ≤ errP) (hsa : c.slotsOut + c.E.errPushS ≤ errS) :
    (□ ctx ∗ ptsToU64 (c.ab 0) .full errPtr ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗
      SessionStructureOwn c.E.Block c.selfPtr .full sd ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErr0Own c.E.Block errPtr ∗ c.E.ErrHeap t errP errS) ⊢
      c.wp 104 [.i64 mPtr, .i64 mLen, .i64 fPtr, .i64 fLen] := by
  iStart as [#hctx [hab0 [hab8 [hsd [hbuf [hsl [hdata [herr0 hheap]]]]]]]]
  iDestruct (prostDecodeErrLe_of_err0 c.E.Block 2 errPtr) with [herr0] as herr
  iApply (ss_b104_err_le2 c t errPtr mPtr mLen fPtr fLen sd errP errS hres ht hpa hsa)
  iFrame!

theorem ss_b103_err_le2 (t : Nat) (errPtr mPtr fPtr : BitVec 64)
    (sd : ProtoSessionData) (errP errS : Nat) (hres : c.res = none) (ht : t < 2)
    (hpa : c.physOut + c.E.errPushP ≤ errP) (hsa : c.slotsOut + c.E.errPushS ≤ errS) :
    (□ ctx ∗ ptsToU64 (c.ab 0) .full errPtr ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗
      SessionStructureOwn c.E.Block c.selfPtr .full sd ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrLeOwn c.E.Block 2 errPtr ∗ c.E.ErrHeap t errP errS) ⊢
      c.wp 103 [.i64 mPtr, .i64 fPtr] := by
  iStart as [#hctx [hab0 [hab8 [hsd [hbuf [hsl [hdata [herr hheap]]]]]]]]
  wp_steps; wp_jump
  iApply (ss_b104_err_le2 c t errPtr mPtr _ fPtr _ sd errP errS hres ht hpa hsa)
  iFrame!

theorem ss_b103_err_cap4 (t : Nat) (errPtr mPtr fPtr : BitVec 64)
    (sd : ProtoSessionData) (kindBytes : List (BitVec 8)) (es : List ProstStackEntry) (errP errS : Nat)
    (hres : c.res = none) (hno : ProstKindNonOwning kindBytes) (hle2 : es.length ≤ 2) (ht : t ≤ 2)
    (hpa : c.physOut ≤ errP) (hsa : c.slotsOut ≤ errS) :
    (□ ctx ∗ ptsToU64 (c.ab 0) .full errPtr ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗
      SessionStructureOwn c.E.Block c.selfPtr .full sd ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrorInnerOwn c.E.Block errPtr kindBytes 4 es ∗ c.E.ErrHeap t errP errS) ⊢
      c.wp 103 [.i64 mPtr, .i64 fPtr] := by
  iStart as [#hctx [hab0 [hab8 [hsd [hbuf [hsl [hdata [hinn hheap]]]]]]]]
  wp_steps; wp_jump
  iApply (ss_b104_err_inner c t 4 errPtr mPtr _ fPtr _ sd kindBytes es errP errS hres hno
    (Or.inr ⟨rfl, hle2, ht, hpa, hsa⟩))
  iFrame!

theorem ss_b72_err_le2 (t : Nat) (errPtr mPtr fPtr : BitVec 64)
    (sd : ProtoSessionData) (errP errS : Nat) (hres : c.res = none) (ht : t < 2)
    (hpa : c.physOut + c.E.errPushP ≤ errP) (hsa : c.slotsOut + c.E.errPushS ≤ errS) :
    (□ ctx ∗ ptsToU64 (c.ab 0) .full errPtr ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗
      SessionStructureOwn c.E.Block c.selfPtr .full sd ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrLeOwn c.E.Block 2 errPtr ∗ c.E.ErrHeap t errP errS) ⊢
      c.wp 72 [.i64 mPtr, .i64 fPtr] := by
  iStart as [#hctx [hab0 [hab8 [hsd [hbuf [hsl [hdata [herr hheap]]]]]]]]
  wp_steps; wp_jump
  iApply (ss_b104_err_le2 c t errPtr mPtr _ fPtr _ sd errP errS hres ht hpa hsa)
  iFrame!

theorem ss_b72_err_cap4 (t : Nat) (errPtr mPtr fPtr : BitVec 64)
    (sd : ProtoSessionData) (kindBytes : List (BitVec 8)) (es : List ProstStackEntry) (errP errS : Nat)
    (hres : c.res = none) (hno : ProstKindNonOwning kindBytes) (hle2 : es.length ≤ 2) (ht : t ≤ 2)
    (hpa : c.physOut ≤ errP) (hsa : c.slotsOut ≤ errS) :
    (□ ctx ∗ ptsToU64 (c.ab 0) .full errPtr ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗
      SessionStructureOwn c.E.Block c.selfPtr .full sd ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrorInnerOwn c.E.Block errPtr kindBytes 4 es ∗ c.E.ErrHeap t errP errS) ⊢
      c.wp 72 [.i64 mPtr, .i64 fPtr] := by
  iStart as [#hctx [hab0 [hab8 [hsd [hbuf [hsl [hdata [hinn hheap]]]]]]]]
  wp_steps; wp_jump
  iApply (ss_b104_err_inner c t 4 errPtr mPtr _ fPtr _ sd kindBytes es errP errS hres hno
    (Or.inr ⟨rfl, hle2, ht, hpa, hsa⟩))
  iFrame!

theorem ss_b71_err_le2 (t : Nat) (errPtr : BitVec 64) (sd : ProtoSessionData) (errP errS : Nat)
    (hres : c.res = none) (ht : t < 2) (hpa : c.physOut + c.E.errPushP ≤ errP) (hsa : c.slotsOut + c.E.errPushS ≤ errS) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrLeOwn c.E.Block 2 errPtr ∗ c.E.ErrHeap t errP errS) ⊢
      c.wp 71 [.i64 errPtr] := by
  iStart as [#hctx [hab [hsd [hbuf [hsl [hdata [herr hheap]]]]]]]
  iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]
  wp_steps; wp_jump
  iApply (ss_b72_err_le2 c t errPtr _ _ sd errP errS hres ht hpa hsa)
  iFrame!

theorem ss_b71_err_cap4 (t : Nat) (errPtr : BitVec 64) (sd : ProtoSessionData)
    (kindBytes : List (BitVec 8)) (es : List ProstStackEntry) (errP errS : Nat)
    (hres : c.res = none) (hno : ProstKindNonOwning kindBytes) (hle2 : es.length ≤ 2) (ht : t ≤ 2)
    (hpa : c.physOut ≤ errP) (hsa : c.slotsOut ≤ errS) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrorInnerOwn c.E.Block errPtr kindBytes 4 es ∗ c.E.ErrHeap t errP errS) ⊢
      c.wp 71 [.i64 errPtr] := by
  iStart as [#hctx [hab [hsd [hbuf [hsl [hdata [hinn hheap]]]]]]]
  iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]
  wp_steps; wp_jump
  iApply (ss_b72_err_cap4 c t errPtr _ _ sd kindBytes es errP errS hres hno hle2 ht hpa hsa)
  iFrame!

theorem ss_b70_err (sd : ProtoSessionData) (kindBytes : List (BitVec 8)) (paCur saCur : Nat)
    (hres : c.res = none) (h48 : kindBytes.length = 48) (hno : ProstKindNonOwning kindBytes)
    (hpa : c.physOut + c.E.errP ≤ paCur) (hsa : c.slotsOut + c.E.errS ≤ saCur) :
    (□ ctx ∗ ptsTo (c.ab 0) .full kindBytes ∗ ptsToUninit (c.ab 0 + 48#64) 104 ∗
      SessionStructureOwn c.E.Block c.selfPtr .full sd ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 70 [] := by
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  have h48b := c.ab0_off_bound 0 48 (by decide)
  rw [BitVec.add_zero] at h48b
  have hstk : 32 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth :=
    Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.1 c.stack_bounds.1
  iStart as [#hctx [hkb [hab48 [hsd [hbuf [hsl [hdata hheap]]]]]]]
  wp_steps
  v2_call_ss 4 g1 g1 (uErrFromSpec c.E 0 (c.ab 0) kindBytes paCur saCur)
    (u_err_from_ok c.E 0 (c.ab 0) kindBytes paCur saCur) stack (dsimp [uErrFromSpec]; exact hstk)
  iSplitR [hab48 hsd hbuf hsl hdata]
  · dsimp only [uErrFromSpec]
    iSplitL []; · iPureIntro; exact ⟨rfl, h48b, h48, hno, by decide, by omega, by omega⟩
    iSplitL [hkb]; · iExact hkb
    iExact hheap
  iIntros %errPtr hpost
  dsimp only [uErrFromSpec]
  iDestruct hpost as [%_hnz [hkb [hinn hheap]]]
  wp_steps; wp_jump
  iMod (ptsTo_forget_bytes (c.ab 0) kindBytes 48 h48) with [hkb] as hab48'
  iDestruct (Entails.of_eq (uninit152_split_48_104 (c.ab 0)).symm) with [hab48' hab48] as hab
  iDestruct (prostDecodeErrLe_of_inner0 c.E.Block 2 errPtr kindBytes hno) with [hinn] as herr
  iApply (ss_b71_err_le2 c 0 errPtr sd (paCur - c.E.err72P) (saCur - c.E.err72S)
    hres (by decide) (by omega) (by omega))
  iFrame!

theorem ss_b69_err (kw : BitVec 64) (sd : ProtoSessionData) (paCur saCur : Nat)
    (hres : c.res = none)
    (hno : ∀ pad : List (BitVec 8), pad.length = 40 → ProstKindNonOwning (leBytes64 kw ++ pad))
    (hpa : c.physOut + c.E.errP ≤ paCur) (hsa : c.slotsOut + c.E.errS ≤ saCur) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      c.E.Heap paCur saCur) ⊢
      c.wp 69 [.i64 kw] := by
  iStart as [#hctx [hab [hsd [hbuf [hsl [hdata hheap]]]]]]
  iDestruct (Entails.of_eq (uninit152_split_48_104 (c.ab 0))) with [hab] as [hab48 hab104]
  iDestruct (Entails.of_eq (ptsToUninit_add (addr := c.ab 0) (m := 8) (n := 40) (by decide)))
    with [hab48] as [hab8 hab40]
  iMaterialize hab40 as ⟨%pad, %hpad, hpadM⟩
  wp_steps; wp_jump
  iDestruct (Entails.of_eq (ptsTo_join_word_pad40 (c.ab 0) kw pad hpad)) with [hab8 hpadM] as hkb
  iApply (ss_b70_err c sd (leBytes64 kw ++ pad) paCur saCur hres (by simp [hpad]) (hno pad hpad) hpa hsa)
  iFrame!

theorem ss_b102_err_le2 (t : Nat) (errPtr : BitVec 64) (sd : ProtoSessionData) (errP errS : Nat)
    (hres : c.res = none) (ht : t < 2) (hpa : c.physOut + c.E.errPushP ≤ errP) (hsa : c.slotsOut + c.E.errPushS ≤ errS) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrLeOwn c.E.Block 2 errPtr ∗ c.E.ErrHeap t errP errS) ⊢
      c.wp 102 [.i64 errPtr] := by
  iStart as [#hctx [hab [hsd [hbuf [hsl [hdata [herr hheap]]]]]]]
  iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]
  wp_steps; wp_jump
  iApply (ss_b103_err_le2 c t errPtr _ _ sd errP errS hres ht hpa hsa)
  iFrame!

theorem ss_b102_err_cap4 (t : Nat) (errPtr : BitVec 64) (sd : ProtoSessionData)
    (kindBytes : List (BitVec 8)) (es : List ProstStackEntry) (errP errS : Nat)
    (hres : c.res = none) (hno : ProstKindNonOwning kindBytes) (hle2 : es.length ≤ 2) (ht : t ≤ 2)
    (hpa : c.physOut ≤ errP) (hsa : c.slotsOut ≤ errS) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrorInnerOwn c.E.Block errPtr kindBytes 4 es ∗ c.E.ErrHeap t errP errS) ⊢
      c.wp 102 [.i64 errPtr] := by
  iStart as [#hctx [hab [hsd [hbuf [hsl [hdata [hinn hheap]]]]]]]
  iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]
  wp_steps; wp_jump
  iApply (ss_b103_err_cap4 c t errPtr _ _ sd kindBytes es errP errS hres hno hle2 ht hpa hsa)
  iFrame!

theorem ss_b101_err (sd : ProtoSessionData) (kindBytes : List (BitVec 8)) (paCur saCur : Nat)
    (hres : c.res = none) (h48 : kindBytes.length = 48) (hno : ProstKindNonOwning kindBytes)
    (hpa : c.physOut + c.E.errP ≤ paCur) (hsa : c.slotsOut + c.E.errS ≤ saCur) :
    (□ ctx ∗ ptsTo (c.ab 0) .full kindBytes ∗ ptsToUninit (c.ab 0 + 48#64) 104 ∗
      SessionStructureOwn c.E.Block c.selfPtr .full sd ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 101 [] := by
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  have h48b := c.ab0_off_bound 0 48 (by decide)
  rw [BitVec.add_zero] at h48b
  have hstk : 32 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth :=
    Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.1 c.stack_bounds.1
  iStart as [#hctx [hkb [hab48 [hsd [hbuf [hsl [hdata hheap]]]]]]]
  wp_steps
  v2_call_ss 4 g1 g1 (uErrFromSpec c.E 0 (c.ab 0) kindBytes paCur saCur)
    (u_err_from_ok c.E 0 (c.ab 0) kindBytes paCur saCur) stack (dsimp [uErrFromSpec]; exact hstk)
  iSplitR [hab48 hsd hbuf hsl hdata]
  · dsimp only [uErrFromSpec]
    iSplitL []; · iPureIntro; exact ⟨rfl, h48b, h48, hno, by decide, by omega, by omega⟩
    iSplitL [hkb]; · iExact hkb
    iExact hheap
  iIntros %errPtr hpost
  dsimp only [uErrFromSpec]
  iDestruct hpost as [%_hnz [hkb [hinn hheap]]]
  wp_steps; wp_jump
  iMod (ptsTo_forget_bytes (c.ab 0) kindBytes 48 h48) with [hkb] as hab48'
  iDestruct (Entails.of_eq (uninit152_split_48_104 (c.ab 0)).symm) with [hab48' hab48] as hab
  iDestruct (prostDecodeErrLe_of_inner0 c.E.Block 2 errPtr kindBytes hno) with [hinn] as herr
  iApply (ss_b102_err_le2 c 0 errPtr sd (paCur - c.E.err72P) (saCur - c.E.err72S)
    hres (by decide) (by omega) (by omega))
  iFrame!

theorem ss_b100_err (kw : BitVec 64) (sd : ProtoSessionData) (paCur saCur : Nat)
    (hres : c.res = none)
    (hno : ∀ pad : List (BitVec 8), pad.length = 40 → ProstKindNonOwning (leBytes64 kw ++ pad))
    (hpa : c.physOut + c.E.errP ≤ paCur) (hsa : c.slotsOut + c.E.errS ≤ saCur) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      c.E.Heap paCur saCur) ⊢
      c.wp 100 [.i64 kw] := by
  iStart as [#hctx [hab [hsd [hbuf [hsl [hdata hheap]]]]]]
  iDestruct (Entails.of_eq (uninit152_split_48_104 (c.ab 0))) with [hab] as [hab48 hab104]
  iDestruct (Entails.of_eq (ptsToUninit_add (addr := c.ab 0) (m := 8) (n := 40) (by decide)))
    with [hab48] as [hab8 hab40]
  iMaterialize hab40 as ⟨%pad, %hpad, hpadM⟩
  wp_steps; wp_jump
  iDestruct (Entails.of_eq (ptsTo_join_word_pad40 (c.ab 0) kw pad hpad)) with [hab8 hpadM] as hkb
  iApply (ss_b101_err c sd (leBytes64 kw ++ pad) paCur saCur hres (by simp [hpad]) (hno pad hpad) hpa hsa)
  iFrame!

theorem ss_b23_tail_skip (tag : Nat) (wt : WireType) (x1 x2 x4 : BitVec 64)
    (sd : ProtoSessionData) (paCur saCur : Nat)
    (hx1 : x1.truncate 32 = BitVec.ofNat 32 tag) (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hx4 : x4.truncate 32 = BitVec.ofNat 32 c.depth)
    (htag29 : tag < 2 ^ 29) (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hpa_e : c.E.errP ≤ paCur) (hsa_e : c.E.errS ≤ saCur)
    (hres : c.res = (skipUnknownAt c.depth tag wt c.bs).map fun r' => (sd, r'))
    (hpa_out : c.physOut ≤ paCur - c.E.errP) (hsa_out : c.slotsOut ≤ saCur - c.E.errS) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 23 [.i64 x2, .i64 c.bufPtrPtr, .i64 x4, .i64 x1] := by
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  let skAbi := uSubSkipFieldSpec c.E.Heap c.E.Block c.E.ErrHeap c.E.mallocStackNeed c.E.errP c.E.errS
    c.E.err72P c.E.err72S wt tag c.depth c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs c.bs paCur saCur
  let skSpec := CallSpec.ofAbiSpec { argLocs := g4, retLocs := g1, stackNeed := skAbi.stackNeed } skAbi
  have hfn : ctx ⊢ FnSpecAt onExit (ssTarget pl 6) skSpec :=
    fnSpecAt_of_abiCallOk_ofAbiSpec (onExit := onExit)
      { argLocs := g4, retLocs := g1, stackNeed := skAbi.stackNeed }
      (c.E.sub_skip_field_ok wt tag c.depth c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs c.bs paCur saCur)
  dsimp only [ssTarget, sessionStructMergeFieldMachCFG] at hfn
  have hchk := checkTailCall_ss pl (mcs := c.E.ssSubStack c.depth) (sym := 6) (st := skAbi.stackNeed)
    (aLocs := g4) (rLocs := g1) (by decide) (by dsimp [skAbi, uSubSkipFieldSpec]; exact c.stack_bounds.2.2.1)
  iStart as [#hctx [hab [hsd [hcur [hdata hheap]]]]]
  iDestruct (hfn) with [#hctx] as #hsk
  wp_steps
  refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (VDec.V2.wpTermG_tailCall (A := VDec.V2.arm64V2Arch) skSpec hchk) ?_
  dsimp only [VDec.V2.arm64V2Arch, sessionStructMergeFieldIR, VDec.IR.IRFn.allocas,
    VDec.IR.allocasUninit, skSpec, CallSpec.ofAbiSpec, g4, g1, CallSig.regsOfVals, RegLoc.write,
    AbiVal.as64, AtomSep.ABI.V2.writeGpr8, VDec.V2.abiValsOfVals, VDec.IR.envGetList,
    VDec.IR.envGet, List.getD]
  rw [show c.cfg.symAddr 6 = pl.atomAddr
      LibsignalBinary.Generated.Protocol.rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsaH01afIOROt_18libsignal_protocolAtomId from by
    dsimp only [SSCtx.cfg, ssCfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, sessionStructMergeFieldMachCFG]
    exact BitVec.add_zero _]
  iSplitL []; · iExact #hsk
  iSplitR [hab hsd]
  · dsimp only [skAbi, uSubSkipFieldSpec]
    have hcur0 : c.dataPtr + BitVec.ofNat 64 (c.bs.length - c.bs.length) = c.dataPtr := by simp
    rw [hcur0]
    iSplitL []
    · iPureIntro
      exact ⟨bv_zext32_trunc8 x2 hx2, hx1, rfl, bv_zext32_trunc32 x4 hx4, htag29, hd32,
        Nat.le_refl _, by simp, hbs_cap, hbnd, hpa_e, hsa_e⟩
    iSplitL [hcur]; · iExact hcur
    iSplitL [hdata]; · iExact hdata
    iExact hheap
  iSplitL [hab]
  · iSplitL [hab]; · iExact hab
    iPureIntro
  iIntros %rv hpost
  dsimp only [ssTailPost, skAbi, uSubSkipFieldSpec]
  have hx0 : (CallSig.regsOfVals g1 (VDec.V2.abiValsOfVals rv)).x0 =
      CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0 := by
    cases VDec.V2.abiValsOfVals rv <;> rfl
  rw [hx0, hres]
  cases hsk : skipUnknownAt c.depth tag wt c.bs with
  | some bs' =>
    simp only [Option.map]
    iDestruct hpost as [%hp [hcur [hdata hheap]]]
    obtain ⟨hr0, _, _⟩ := hp
    iModIntro
    iSplitL []; · iPureIntro; exact hr0
    iSplitL [hsd]; · iExact hsd
    iSplitL [hcur]; · iExact hcur
    iSplitL [hdata]; · iExact hdata
    iApply (c.E.Heap_mono (pa := paCur) (sa := saCur) (by omega) (by omega)); iExact hheap
  | none =>
    simp only [Option.map]
    iDestruct hpost as [%_hnz [hbuf [hsl [hdata [herr0 hheap]]]]]
    iModIntro
    iExists sd
    iSplitL [hsd]; · iExact hsd
    iSplitL [hbuf]; · iExact hbuf
    iSplitL [hsl]; · iExact hsl
    iSplitL [hdata]; · iExact hdata
    iSplitL [herr0]; · iApply (prostDecodeErrLe_of_err0 c.E.Block 3 _); iExact herr0
    iApply (c.E.ErrHeap_mono (t1 := 0) (p1 := paCur - c.E.err72P) (s1 := saCur - c.E.err72S)
      (by decide) (by omega) (by omega)); iExact hheap

end Exits

end LibsignalBinary.Proofs.Protocol.SessionMerge4VDecBase
