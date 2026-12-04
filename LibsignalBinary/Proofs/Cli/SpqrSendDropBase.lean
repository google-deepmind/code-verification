/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoDropBase
import LibsignalBinary.Proofs.Spqr.ProtoDropPb
import LibsignalBinary.Proofs.Spqr.ProtoDropStates
import LibsignalBinary.Proofs.Spqr.ProtoDropInner

/-!
# `libsignal_cli_ratchet` SPQR Drop-Glue Specs & Reclamation Combinators (`Cli.SpqrSendDropBase`)

Defines the `AbiSpec` contracts (`dropGlueFixedSpec`, `dropSliceChainEpochFixedSpec`,
`dropSliceChainEpochEmptySpec`), `@[simp]` `FrameX16`/`FrameX30` instances,
`RuntimeSatisfiesModule` no-refund deallocation bridge, and spatial/register/arithmetic
combinators (delegated to `Spqr.ProtoDrop*`) shared across `Cli.SpqrSendDrop*` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendDropBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt
  sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right bupd_intro bupd_sepConj
)
open Carbon.ObjLink (LinkPlacement CodeAtom ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (Poly Point ChainEpoch)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8SliceOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  gf16ListLeBytes SpqrByteVecOwn SpqrByteVecSliceOwn SpqrFlatVecOwn
  PolyOwn PointOwn PolySliceOwn PointSliceOwn ChainEpochSliceOwn
)

/-! ## 1. `AbiSpec` Contracts, `@[simp]` Frame Lemmas, & Runtime Dealloc Bridge -/

/-- Shorthand for block-level `__rust_dealloc` availability at stack budget `deallocSN`. -/
abbrev DeallocOk {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (m : MallocngIface onExit pl) (deallocSN : Nat) : Prop :=
  ∀ (p : BitVec 64) (req pa sa : Nat),
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block p req pa sa deallocSN)

/-- Derive `DeallocOk pl ctx m m.freeStackNeed` from `RuntimeSatisfiesModule`. -/
theorem deallocOk_of_runtime {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hrt : RuntimeSatisfiesModule pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hm_ctx : ctx ⊢ m.Ctx) : DeallocOk pl ctx m m.freeStackNeed :=
  fun ptr req pa sa => hrt.rust_dealloc_block_ok m ptr req pa sa hrt_ctx hm_ctx

/-- No-refund `__rust_dealloc` contract preserving `heap physAvail slotsAvail` in-place. -/
@[expose] def freeBlockNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

@[simp] theorem freeBlockNoRefundSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeBlockNoRefundSpec heap block ptr req pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem freeBlockNoRefundSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeBlockNoRefundSpec heap block ptr req pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req physAvail slotsAvail deallocSN : Nat)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req physAvail slotsAvail deallocSN) :=
  LibsignalBinary.Proofs.Spqr.ProtoDropBase.dealloc_no_refund_ok m ptr req physAvail slotsAvail deallocSN hdealloc

/-- Fixed-budget `core::ptr::drop_glue<T>(ptr @ x0)` ABI contract (`heap pa sa` preserved in-place). -/
@[expose] def dropGlueFixedSpec (heap : Nat → Nat → SepProp)
    (ptr : BitVec 64) (size : Nat) (ownPred : SepProp)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = ptr⌝ ∗ ownPred ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit ptr size ∗ heap physAvail slotsAvail

@[simp] theorem dropGlueFixedSpec_frameX16 (heap : Nat → Nat → SepProp)
    (ptr : BitVec 64) (size : Nat) (ownPred : SepProp) (pa sa sn : Nat) :
    (dropGlueFixedSpec heap ptr size ownPred pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem dropGlueFixedSpec_frameX30 (heap : Nat → Nat → SepProp)
    (ptr : BitVec 64) (size : Nat) (ownPred : SepProp) (pa sa sn : Nat) :
    (dropGlueFixedSpec heap ptr size ownPred pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Fixed-budget `AbiSpec` for `drop_glue<[spqr::chain::ChainEpoch]>(basePtr @ x0, len @ x1)`. -/
@[expose] def dropSliceChainEpochFixedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) (es : List ChainEpoch)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = basePtr ∧ rb.x1 = BitVec.ofNat 64 es.length ∧
      es.length < 2 ^ 63 ∧ basePtr.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
    ChainEpochSliceOwn block basePtr .full es ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit basePtr (es.length * 112) ∗ heap physAvail slotsAvail

@[simp] theorem dropSliceChainEpochFixedSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) (es : List ChainEpoch)
    (pa sa sn : Nat) :
    (dropSliceChainEpochFixedSpec heap block basePtr es pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem dropSliceChainEpochFixedSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) (es : List ChainEpoch)
    (pa sa sn : Nat) :
    (dropSliceChainEpochFixedSpec heap block basePtr es pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Zero-length `drop_glue<[spqr::chain::ChainEpoch]>(basePtr @ x0, 0 @ x1)` fast-path spec. -/
@[expose] def dropSliceChainEpochEmptySpec (heap : Nat → Nat → SepProp)
    (basePtr : BitVec 64) (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = basePtr ∧ rb.x1 = 0#64⌝ ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

@[simp] theorem dropSliceChainEpochEmptySpec_frameX16 (heap : Nat → Nat → SepProp)
    (basePtr : BitVec 64) (pa sa sn : Nat) :
    (dropSliceChainEpochEmptySpec heap basePtr pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem dropSliceChainEpochEmptySpec_frameX30 (heap : Nat → Nat → SepProp)
    (basePtr : BitVec 64) (pa sa sn : Nat) :
    (dropSliceChainEpochEmptySpec heap basePtr pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Deallocation-Ready Slot/Slice & Uninit Reclamation Helpers -/

theorem reclaim_byteVec_buf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {bufPtr : BitVec 64} {bs : List (BitVec 8)}
    {cap : Nat} (hle : bs.length ≤ cap) (hbnd : cap < 2 ^ 63) :
    (ptsTo bufPtr .full bs ∗
      (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        m.Block bufPtr cap)) ⊢
      |==> (ptsToUninit bufPtr cap ∗ m.Block bufPtr cap) :=
  LibsignalBinary.Proofs.Spqr.ProtoDropBase.reclaim_byteVec_buf m hle hbnd

@[expose] def FlatVecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (elemSize elemAlign : Nat) (basePtr : BitVec 64) : List (List (BitVec 8)) → SepProp
  | [] => emp
  | bs :: rest =>
    SpqrFlatVecOwn block elemSize elemAlign basePtr .full bs ∗
    FlatVecSliceOwn block elemSize elemAlign (basePtr + 24#64) rest

theorem polySliceOwn_eq_flatVecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (polys : List Poly) :
    PolySliceOwn block basePtr .full polys =
      FlatVecSliceOwn block 2 2 basePtr (polys.map fun p => gf16ListLeBytes p.coefficients) := by
  induction polys generalizing basePtr with
  | nil => rfl
  | cons _ _ ih => simp only [PolySliceOwn, List.map_cons, FlatVecSliceOwn, PolyOwn, ih]

theorem pointSliceOwn_eq_flatVecSliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (pts : List Point) :
    PointSliceOwn block basePtr .full pts =
      FlatVecSliceOwn block 2 2 basePtr (pts.map fun p => gf16ListLeBytes p.value) := by
  induction pts generalizing basePtr with
  | nil => rfl
  | cons _ _ ih => simp only [PointSliceOwn, List.map_cons, FlatVecSliceOwn, PointOwn, ih]

@[expose] def DropSlotReady (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (slotPtr : BitVec 64) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ∃ₛ lenWord : BitVec 64,
    ⌜slotPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ cap * elemSize < 2 ^ 63 ∧ bufPtr ≠ 0#64⌝ ∗
    ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
    ptsToU64 (slotPtr + 16#64) .full lenWord ∗
    (if cap = 0 then emp else ptsToUninit bufPtr (cap * elemSize) ∗ block bufPtr (cap * elemSize))

@[expose] def DropSliceReady (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (basePtr : BitVec 64) : Nat → SepProp
  | 0 => emp
  | n + 1 => DropSlotReady block elemSize basePtr ∗ DropSliceReady block elemSize (basePtr + 24#64) n

private theorem dropSliceReady_eq_spqr (block : BitVec 64 → Nat → SepProp) (elemSize : Nat) :
    ∀ (basePtr : BitVec 64) (n : Nat),
      DropSliceReady block elemSize basePtr n =
        LibsignalBinary.Proofs.Spqr.ProtoDropBase.DropSliceReady block elemSize basePtr n
  | _, 0 => rfl
  | p, n + 1 => congrArg (DropSlotReady block elemSize p ∗ ·) (dropSliceReady_eq_spqr block elemSize (p + 24#64) n)

theorem flatVecSliceOwn_to_dropSliceReady {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {elemSize elemAlign : Nat} :
    ∀ (basePtr : BitVec 64) (bss : List (List (BitVec 8))),
      FlatVecSliceOwn m.Block elemSize elemAlign basePtr bss ⊢
        |==> DropSliceReady m.Block elemSize basePtr bss.length
  | _, [] => by dsimp only [FlatVecSliceOwn, List.length_nil, DropSliceReady]; exact bupd_intro _
  | basePtr, _ :: rest => by
    dsimp only [FlatVecSliceOwn, List.length_cons, DropSliceReady]
    exact Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Spqr.ProtoDropBase.flatVecOwn_to_dropSlotReady m))
      (Entails.trans (sepConj_mono_right _ (flatVecSliceOwn_to_dropSliceReady m (basePtr + 24#64) rest))
        (bupd_sepConj _ _))

theorem byteVecSliceOwn_to_dropSliceReady {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    ∀ (basePtr : BitVec 64) (vecs : List (List (BitVec 8))),
      SpqrByteVecSliceOwn m.Block basePtr .full vecs ⊢
        |==> DropSliceReady m.Block 1 basePtr vecs.length
  | _, [] => by
    dsimp only [SpqrByteVecSliceOwn, RustVecU8SliceOwn, List.length_nil, DropSliceReady]
    exact bupd_intro _
  | basePtr, _ :: rest => by
    dsimp only [SpqrByteVecSliceOwn, RustVecU8SliceOwn, List.length_cons, DropSliceReady]
    exact Entails.trans (sepConj_mono_left _ (LibsignalBinary.Proofs.Spqr.ProtoDropBase.byteVecOwn_to_dropSlotReady m))
      (Entails.trans (sepConj_mono_right _ (byteVecSliceOwn_to_dropSliceReady m (basePtr + 24#64) rest))
        (bupd_sepConj _ _))

theorem bvec5_to_slice {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (p : BitVec 64) (v0 v1 v2 v3 v4 : List (BitVec 8)) :
    (SpqrByteVecOwn m.Block p .full v0 ∗ SpqrByteVecOwn m.Block (p + 24#64) .full v1 ∗
      SpqrByteVecOwn m.Block (p + 48#64) .full v2 ∗ SpqrByteVecOwn m.Block (p + 72#64) .full v3 ∗
      SpqrByteVecOwn m.Block (p + 96#64) .full v4) ⊢ |==> DropSliceReady m.Block 1 p 5 := by
  rw [dropSliceReady_eq_spqr]; exact LibsignalBinary.Proofs.Spqr.ProtoDropStates.bvec5_to_slice m p v0 v1 v2 v3 v4

theorem merge_slot_uninit (basePtr slotPtr w0 w1 w2 : BitVec 64) (off nextOff : Nat)
    (hslot : slotPtr = basePtr + BitVec.ofNat 64 off)
    (hnext : off + 24 = nextOff) (hbnd : basePtr.toNat + nextOff ≤ 2 ^ 64) :
    (ptsToUninit basePtr off ∗ ptsToU64 slotPtr .full w0 ∗
      ptsToU64 (slotPtr + 8#64) .full w1 ∗ ptsToU64 (slotPtr + 16#64) .full w2) ⊢
      |==> ptsToUninit basePtr nextOff :=
  LibsignalBinary.Proofs.Spqr.ProtoDropBase.merge_slot_uninit basePtr slotPtr w0 w1 w2 off nextOff hslot hnext hbnd

theorem pair_u32_pad4_to_uninit8 (ptr : BitVec 64) (w : BitVec 32)
    (pad : List (BitVec 8)) (hpad : pad.length = 4) :
    (ptsToU32 ptr .full w ∗ ptsTo (ptr + 4#64) .full pad) ⊢ |==> ptsToUninit ptr 8 :=
  LibsignalBinary.Proofs.Spqr.ProtoDropBase.pair_u32_pad4_to_uninit8 ptr w pad hpad

theorem unpack_dropSlotReady5 {onExit : ProcessOutcome → Prop} {pc slotPtr : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {elemSize rem : Nat}
    {A1 A2 A3 A4 R : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ (cap : Nat) (bufPtr lenWord : BitVec 64),
      slotPtr.toNat + 24 ≤ 2 ^ 64 → cap < 2 ^ 63 → cap * elemSize < 2 ^ 63 → bufPtr ≠ 0#64 →
      Reaches onExit pc
        (A1 ∗ A2 ∗ A3 ∗ A4 ∗
          ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
          ptsToU64 (slotPtr + 16#64) .full lenWord ∗
          (if cap = 0 then emp else ptsToUninit bufPtr (cap * elemSize) ∗ block bufPtr (cap * elemSize)) ∗
          DropSliceReady block elemSize (slotPtr + 24#64) rem ∗ R) post) :
    Reaches onExit pc
      (A1 ∗ A2 ∗ A3 ∗ A4 ∗ DropSliceReady block elemSize slotPtr (rem + 1) ∗ R) post := by
  rw [dropSliceReady_eq_spqr]
  exact LibsignalBinary.Proofs.Spqr.ProtoDropBase.unpack_dropSlotReady5 fun cap bufPtr lenWord h24 hc hr hne => by
    rw [← dropSliceReady_eq_spqr]; exact hk cap bufPtr lenWord h24 hc hr hne

theorem fold_stackSlots4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R0 S1 S2 S3 S4 U D H : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (C ∗ R0 ∗ (S3 ∗ S1 ∗ S2 ∗ S4) ∗ U ∗ D ∗ H) post) :
    Reaches onExit pc (C ∗ R0 ∗ S1 ∗ S2 ∗ S3 ∗ S4 ∗ U ∗ D ∗ H) post :=
  LibsignalBinary.Proofs.Spqr.ProtoDropStates.fold_stackSlots4 h

theorem join_slot_bupd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb_frame rb_cur : MachineRegs} {P_rest Q_rest : SepProp}
    {post : BitVec 64 → SepProp} (hcs : CalleeSavedPreserved rb_frame rb_cur)
    (hnext : ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
      Reaches onExit pc (ctx ∗ regsOwn rb_next ∗ Q_rest) post)
    (hbupd : P_rest ⊢ |==> Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ P_rest) post :=
  LibsignalBinary.Proofs.Spqr.ProtoDropStates.join_slot_bupd hcs hnext hbupd

theorem bupd_rest {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb_cur : MachineRegs} {P_rest : SepProp} (Q_rest : SepProp)
    {post : BitVec 64 → SepProp} (hbupd : P_rest ⊢ |==> Q_rest)
    (hreach : Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ Q_rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ P_rest) post :=
  LibsignalBinary.Proofs.Spqr.ProtoDropStates.bupd_rest Q_rest hbupd hreach

theorem roData_ptsTo_full {atom : ObjDataAtom} {pl : LinkPlacement}
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
  LibsignalBinary.Proofs.Spqr.ProtoDropBase.roData_ptsTo_full hrel hlen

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
    Reaches onExit pc state post :=
  LibsignalBinary.Proofs.Spqr.ProtoDropBase.reaches_with_roData hsplit hcode hro hk hrel hlen

/-! ## 3. Register, Callee-Saved, Targeted Unpack/Forget, & BitVec Shift Helpers -/

theorem addr_add_nat_add (p : BitVec 64) (a b : Nat) :
    (p + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.addr_add_nat_add p a b

theorem add_ofNat_bound {p : BitVec 64} {a b : Nat}
    (h : p.toNat + (a + b) ≤ 2 ^ 64) (ha : a < 2 ^ 64 := by decide) :
    (p + BitVec.ofNat 64 a).toNat + b ≤ 2 ^ 64 :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.add_ofNat_bound h ha

theorem cap_ofNat64_eq_zero_iff {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap == 0#64) = true ↔ cap = 0 :=
  LibsignalBinary.Proofs.Spqr.ProtoDropBase.cap_ofNat64_eq_zero_iff hcap

theorem ofNat64_add_k_ne_zero {n k : Nat} (hn : n < 2 ^ 63) (hk : 1 ≤ k) (hk3 : k ≤ 3) :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 k == 0#64) = false :=
  LibsignalBinary.Proofs.Spqr.ProtoDropBase.ofNat64_add_k_ne_zero hn hk hk3

theorem ofNat64_eq_one_iff {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 1#64) = true ↔ n = 1 :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.ofNat64_eq_one_iff hn

theorem ofNat64_sub_one {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.ofNat64_sub_one h1 hn

theorem callee_saved_regs_eq {rb rb' : MachineRegs} (h : CalleeSavedPreserved rb rb') :
    { rb' with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
               x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
               x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } = rb' :=
  LibsignalBinary.Proofs.Spqr.ProtoDropBase.callee_saved_regs_eq h

theorem regs_with_sp {rb : MachineRegs} {sp : BitVec 64} (hsp : rb.sp = sp) :
    rb = { rb with sp := sp } := LibsignalBinary.Proofs.Spqr.ProtoDropPb.regs_with_sp hsp

theorem regs_with_sp_x19 {rb : MachineRegs} {sp x19 : BitVec 64} (hsp : rb.sp = sp)
    (hx19 : rb.x19 = x19) : rb = { rb with sp := sp, x19 := x19 } :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.regs_with_sp_x19 hsp hx19

theorem regs_with_sp_x19_x20 {rb : MachineRegs} {sp x19 x20 : BitVec 64} (hsp : rb.sp = sp)
    (hx19 : rb.x19 = x19) (hx20 : rb.x20 = x20) :
    rb = { rb with sp := sp, x19 := x19, x20 := x20 } :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.regs_with_sp_x19_x20 hsp hx19 hx20

@[expose] def CsAboveX20 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x29 := rb.x29, sp := rb.sp } rb

theorem cs20_step {rb0 rb1 rb2 : MachineRegs} (h1 : CsAboveX20 rb0 rb1) (h2 : CsAboveX20 rb1 rb2) :
    CsAboveX20 rb0 rb2 := LibsignalBinary.Proofs.Spqr.ProtoDropPb.cs20_step h1 h2

theorem cs20_call {rb0 rb1 rb2 : MachineRegs} (h1 : CsAboveX20 rb0 rb1)
    (h2 : CalleeSavedPreserved rb1 rb2) : CsAboveX20 rb0 rb2 :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.cs20_call h1 h2

theorem reaches_bind_framed {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {P A Q Frame : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ A ∗ Frame) (hstep : ReachesAt onExit pc nextPc A Q)
    (hcont : Reaches onExit nextPc (Q ∗ Frame) post) : Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.bind_at (ReachesAt.frame Frame hstep) hcont)

abbrev patchCsRegs (rbFrame rbJ : MachineRegs) : MachineRegs :=
  { rbJ with x19 := rbFrame.x19, x20 := rbFrame.x20, x21 := rbFrame.x21, x22 := rbFrame.x22,
             x23 := rbFrame.x23, x24 := rbFrame.x24, x25 := rbFrame.x25, x26 := rbFrame.x26,
             x27 := rbFrame.x27, x28 := rbFrame.x28, x29 := rbFrame.x29, sp := rbFrame.sp }

theorem cs_patched {rbFrame rbJ : MachineRegs} (h : CalleeSavedPreserved rbFrame rbJ) :
    CalleeSavedPreserved rbFrame (patchCsRegs rbFrame rbJ) :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.cs_patched h

theorem cs_step1 {a b c : MachineRegs} (h1 : CalleeSavedPreserved a b)
    (h2 : CalleeSavedPreserved b c := by exact {}) : CalleeSavedPreserved a c :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.cs_step1 h1 h2

theorem cs_call0 {a c d e : MachineRegs} (hcall : CalleeSavedPreserved c d)
    (h1 : CalleeSavedPreserved a c := by exact {}) (h2 : CalleeSavedPreserved d e := by exact {}) :
    CalleeSavedPreserved a e := LibsignalBinary.Proofs.Spqr.ProtoDropPb.cs_call0 hcall h1 h2

theorem cs_call1 {a b c d e : MachineRegs} (h1 : CalleeSavedPreserved a b)
    (hcall : CalleeSavedPreserved c d) (h12 : CalleeSavedPreserved b c := by exact {})
    (h34 : CalleeSavedPreserved d e := by exact {}) : CalleeSavedPreserved a e :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.cs_call1 h1 hcall h12 h34

theorem join_cs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rbFrame rbCur : MachineRegs} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ regsOwn rbCur ∗ Q) (hcs : CalleeSavedPreserved rbFrame rbCur)
    (hnext : ∀ rbNext : MachineRegs, CalleeSavedPreserved rbFrame rbNext →
      Reaches onExit pc (regsOwn rbNext ∗ Q) post) : Reaches onExit pc P post :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.join_cs hperm hcs hnext

theorem reaches_join_pc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (joinPc : BitVec 64) (rbFrame : MachineRegs) {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hstep : (∀ rbNext : MachineRegs, CalleeSavedPreserved rbFrame rbNext →
        Reaches onExit joinPc (regsOwn rbNext ∗ Q) post) → Reaches onExit pc P post)
    (hcont : ∀ rbNext : MachineRegs, CalleeSavedPreserved rbFrame rbNext →
      Reaches onExit joinPc (regsOwn rbNext ∗ Q) post) : Reaches onExit pc P post := hstep hcont

theorem reaches_congr_pc {onExit : ProcessOutcome → Prop} {pc pc' : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} (h : pc = pc') (hr : Reaches onExit pc' P post) :
    Reaches onExit pc P post := h ▸ hr

theorem reaches_open_byteVec {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (bs : List (BitVec 8)) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ SpqrByteVecOwn block p .full bs ∗ Frame)
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64), bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else ptsTo bufPtr .full bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          block bufPtr cap)) ∗ Frame) post) : Reaches onExit pc P post :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.reaches_open_byteVec p bs hperm hk

theorem reaches_forget_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) {bs : List (BitVec 8)} (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = len)
    (hk : Reaches onExit pc (ptsToUninit addr len ∗ R) post) : Reaches onExit pc P post :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.reaches_forget_ptsTo addr len hperm hlen hk

theorem reaches_merge_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr (m + n) ∗ R) post) : Reaches onExit pc P post :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.reaches_merge_uninit addr m n h hperm hk

theorem reaches_forget_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p w : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToU64 p .full w ∗ R) (hk : Reaches onExit pc (ptsToUninit p 8 ∗ R) post) :
    Reaches onExit pc P post := LibsignalBinary.Proofs.Spqr.ProtoDropPb.reaches_forget_u64 p w hperm hk

theorem reaches_forget_vecHdr24 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p w0 w1 w2 : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 16#64) .full w2) ∗ R) (hk : Reaches onExit pc (ptsToUninit p 24 ∗ R) post) :
    Reaches onExit pc P post :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.reaches_forget_vecHdr24 p w0 w1 w2 hperm hk

theorem reaches_forget_dir_shell {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (ctr : BitVec 32) {pad : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit p 24 ∗ ptsToUninit (p + 0x18#64) 24 ∗
      ptsToU32 (p + 0x30#64) .full ctr ∗ ptsTo (p + 0x34#64) .full pad) ∗ R) (hpad : pad.length = 4)
    (hk : Reaches onExit pc (ptsToUninit p 56 ∗ R) post) : Reaches onExit pc P post :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.reaches_forget_dir_shell p ctr hperm hpad hk

theorem lsl1_cap_toNat {cap : Nat} (hreq : cap * 2 < 2 ^ 63) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide False) = true then BitVec.ofNat 64 cap >>> 63
     else if (BitfieldOp.UBFM == BitfieldOp.SBFM && decide False) = true then
       (BitVec.ofNat 64 cap).sshiftRight 63
     else (BitVec.ofNat 64 cap <<< 1) &&& 0xfffffffffffffffe#64).toNat = cap * 2 :=
  LibsignalBinary.Proofs.Spqr.ProtoDropBase.lsl1_cap_toNat hreq

end LibsignalBinary.Proofs.Cli.SpqrSendDropBase
