/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Arm64
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import ProofLib.Arm64.IPM -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoDropBase
import LibsignalBinary.Proofs.Spqr.ProtoDropPb
import LibsignalBinary.Proofs.Spqr.ProtoDropStates

/-!
# `libsignal_cli_ratchet` SPQR Drop-Glue Specs & Reclamation Helpers (`Cli.SpqrSendDropBase`)

Defines the `AbiSpec` and `CallSpec` contracts (`freeBlockNoRefundSpec`, `dropGlueFixedSpec`,
`dropSliceChainEpochFixedSpec`, `dropSliceChainEpochEmptySpec`), `RuntimeSatisfiesModule` no-refund
deallocation bridges, and IPM-friendly ownership/reclamation lemmas shared across
`Cli.SpqrSendDrop*` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendDropBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepConj_mono_left sepConj_mono_right bupd_intro bupd_sepConj affine_elim
)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open AtomSep.ABI.V2 (
  CallSpec CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noVeneers
  fnSpecAt_of_abiCallOk_conseq
)
open AtomSep.IPM (ptsToU64_to_uninit ptsTo_reclaim_len ptsToUninit_merge ptsToUninit_merge_at)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (Poly Point ChainEpoch)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8SliceOwn vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendPlacement)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  gf16ListLeBytes SpqrByteVecOwn SpqrByteVecSliceOwn SpqrFlatVecOwn
  PolyOwn PointOwn PolySliceOwn PointSliceOwn ChainEpochSliceOwn
)

/-! ## 1. `AbiSpec` & V2 `CallSpec` Contracts, Frame Lemmas, & Runtime Dealloc Bridge -/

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

#derive_abi_frames freeBlockNoRefundSpec

theorem dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req physAvail slotsAvail deallocSN : Nat)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req physAvail slotsAvail deallocSN) :=
  LibsignalBinary.Proofs.Spqr.ProtoDropBase.dealloc_no_refund_ok m ptr req physAvail slotsAvail deallocSN hdealloc

/-- V2 `CallSpec` for no-refund `__rust_dealloc(ptr @ x0, size @ x1, align @ x2)`. -/
@[expose] def freeBlockNoRefundCallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (req physAvail slotsAvail deallocSN : Nat) : CallSpec :=
  .fn3_void (stackNeed := deallocSN)
    (pre := fun x0 _ _ =>
      ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail)
    (post := fun _ _ _ => heap physAvail slotsAvail)

/-- Lift `DeallocOk` directly into persistent V2 `FnSpecAt` for `__rust_dealloc`. -/
theorem dealloc_no_refund_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req physAvail slotsAvail deallocSN : Nat)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr rustDeallocSym)
      (freeBlockNoRefundCallSpec m.Heap m.Block ptr req physAvail slotsAvail deallocSN) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (dealloc_no_refund_ok m ptr req physAvail slotsAvail deallocSN hdealloc)

/-- Fixed-budget `core::ptr::drop_glue<T>(ptr @ x0)` ABI contract (`heap pa sa` preserved in-place). -/
@[expose] def dropGlueFixedSpec (heap : Nat → Nat → SepProp)
    (ptr : BitVec 64) (size : Nat) (ownPred : SepProp)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = ptr⌝ ∗ ownPred ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit ptr size ∗ heap physAvail slotsAvail

#derive_abi_frames dropGlueFixedSpec

/-- V2 `CallSpec` whose `.toAbiSpec` is definitionally equal to `dropGlueFixedSpec`. -/
@[expose] def dropGlueCallSpec (heap : Nat → Nat → SepProp)
    (ptr : BitVec 64) (size : Nat) (ownPred : SepProp)
    (physAvail slotsAvail stackNeed : Nat) : CallSpec :=
  .fn1_void (stackNeed := stackNeed)
    (pre := fun x0 => ⌜x0 = ptr⌝ ∗ ownPred ∗ heap physAvail slotsAvail)
    (post := fun _ => ptsToUninit ptr size ∗ heap physAvail slotsAvail)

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

#derive_abi_frames dropSliceChainEpochFixedSpec

/-- V2 `CallSpec` whose `.toAbiSpec` is definitionally equal to `dropSliceChainEpochFixedSpec`. -/
@[expose] def dropSliceChainEpochCallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) (es : List ChainEpoch)
    (physAvail slotsAvail stackNeed : Nat) : CallSpec :=
  .fn2_void (stackNeed := stackNeed)
    (pre := fun x0 x1 =>
      ⌜x0 = basePtr ∧ x1 = BitVec.ofNat 64 es.length ∧
        es.length < 2 ^ 63 ∧ basePtr.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
      ChainEpochSliceOwn block basePtr .full es ∗ heap physAvail slotsAvail)
    (post := fun _ _ => ptsToUninit basePtr (es.length * 112) ∗ heap physAvail slotsAvail)

/-- Zero-length `drop_glue<[spqr::chain::ChainEpoch]>(basePtr @ x0, 0 @ x1)` fast-path spec. -/
@[expose] def dropSliceChainEpochEmptySpec (heap : Nat → Nat → SepProp)
    (basePtr : BitVec 64) (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = basePtr ∧ rb.x1 = 0#64⌝ ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

#derive_abi_frames dropSliceChainEpochEmptySpec

/-- Discharge `AtomVeneersLoaded` from `CliSpqrSendPlacement`. -/
theorem atomVeneers_of_placement {pl : LinkPlacement} {ctx : SepProp}
    (atom : CodeAtom) (hpl : CliSpqrSendPlacement pl) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers atom.id))

/-! ## 2. Deallocation-Ready Slot/Slice, Reclamation, & Pure Arithmetic Helpers -/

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

theorem byteVecOwn_to_dropSlotReady {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (p : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn m.Block p .full bs ⊢ |==> DropSlotReady m.Block 1 p :=
  LibsignalBinary.Proofs.Spqr.ProtoDropBase.byteVecOwn_to_dropSlotReady m (hdrPtr := p) (bs := bs)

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

/-- Unpack `DropSlotReady` into its explicit existential form for IPM destructuring. -/
theorem dropSlotReady_open (block : BitVec 64 → Nat → SepProp) (elemSize : Nat) (slotPtr : BitVec 64) :
    DropSlotReady block elemSize slotPtr ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ∃ₛ lenWord : BitVec 64,
        ⌜slotPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ cap * elemSize < 2 ^ 63 ∧ bufPtr ≠ 0#64⌝ ∗
        ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (slotPtr + 8#64) .full bufPtr ∗
        ptsToU64 (slotPtr + 16#64) .full lenWord ∗
        (if cap = 0 then emp else ptsToUninit bufPtr (cap * elemSize) ∗ block bufPtr (cap * elemSize)) :=
  Entails.rfl

/-- Modus ponens cut helper for structuring linear IPM slot-drop steps. -/
theorem ipm_cut_step (K G : SepProp) : ((K -∗ G) ∗ K) ⊢ G := by
  ipm enter as [hfg, hk]; ipm goal apply hyp hfg; ipm goal exact hk

/-- Unpack a non-empty `DropSliceReady` head slot and tail for IPM destructuring. -/
theorem dropSliceReady_cons (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (slotPtr : BitVec 64) (rem : Nat) :
    DropSliceReady block elemSize slotPtr (rem + 1) ⊢
      DropSlotReady block elemSize slotPtr ∗ DropSliceReady block elemSize (slotPtr + 24#64) rem :=
  Entails.rfl

/-- Offset-rewritten variant of `dropSliceReady_cons` for normalized `base + k` slot pointers. -/
theorem dropSliceReady_cons_at {block : BitVec 64 → Nat → SepProp} {elemSize : Nat}
    (p p' : BitVec 64) (n : Nat) (hp' : p' = p + 24#64 := by bv_omega) :
    DropSliceReady block elemSize p (n + 1) ⊢
      (DropSlotReady block elemSize p ∗ DropSliceReady block elemSize p' n) := by
  subst hp'; exact dropSliceReady_cons block elemSize p n

/-- Reclaim a 24-byte Rust `Vec` header (`[cap, ptr, len]`) to `ptsToUninit p 24`. -/
theorem vecHdr24_to_uninit (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  ipm enter as [h0, h1, h2]
  ipm update hu0 consuming h0 by ptsToU64_to_uninit p w0
  ipm update hu1 consuming h1 by ptsToU64_to_uninit (p + 8#64) w1
  ipm update hu2 consuming h2 by ptsToU64_to_uninit (p + 16#64) w2
  ipm have hu16 consuming [hu0, hu1] by ptsToUninit_merge (addr := p) (m := 8) (n := 8)
  ipm have hu24 consuming [hu16, hu2] by ptsToUninit_merge (addr := p) (m := 16) (n := 8)
  ipm update intro; ipm goal exact hu24

/-- Offset-normalized variant of `vecHdr24_to_uninit` for `base + off`, `base + (off + 8)`, `base + (off + 16)`. -/
theorem vecHdr24_to_uninit_off (base : BitVec 64) (off : Nat) (w0 w1 w2 : BitVec 64) :
    (ptsToU64 (base + BitVec.ofNat 64 off) .full w0 ∗
      ptsToU64 (base + BitVec.ofNat 64 (off + 8)) .full w1 ∗
      ptsToU64 (base + BitVec.ofNat 64 (off + 16)) .full w2) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) 24 := by
  have h8 : base + BitVec.ofNat 64 (off + 8) = (base + BitVec.ofNat 64 off) + 8#64 := by bv_omega
  have h16 : base + BitVec.ofNat 64 (off + 16) = (base + BitVec.ofNat 64 off) + 16#64 := by bv_omega
  rw [h8, h16]; exact vecHdr24_to_uninit (base + BitVec.ofNat 64 off) w0 w1 w2

theorem pair_u32_pad4_to_uninit8 (ptr : BitVec 64) (w : BitVec 32)
    (pad : List (BitVec 8)) (hpad : pad.length = 4) :
    (ptsToU32 ptr .full w ∗ ptsTo (ptr + 4#64) .full pad) ⊢ |==> ptsToUninit ptr 8 :=
  LibsignalBinary.Proofs.Spqr.ProtoDropBase.pair_u32_pad4_to_uninit8 ptr w pad hpad

/-- Reclaim a niche-encoded `None` slot (`vecNoneNicheWord` + `tail`) into `ptsToUninit p sz`. -/
theorem niche_to_uninit (p : BitVec 64) (sz tlen : Nat) (ht : 8 + tlen = sz)
    (tail : List (BitVec 8)) (hl : tail.length = tlen) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) ⊢ |==> ptsToUninit p sz := by
  ipm enter as [h0, h1]
  ipm update hu0 consuming h0 by ptsToU64_to_uninit p vecNoneNicheWord
  ipm update hu1 consuming h1 by ptsTo_reclaim_len tlen hl
  ipm have huAll consuming [hu0, hu1] by ptsToUninit_merge (addr := p) (m := 8) (n := tlen)
  rw [ht]; ipm update intro; ipm goal exact huAll

theorem cap_ofNat64_eq_zero_iff {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap == 0#64) = true ↔ cap = 0 :=
  LibsignalBinary.Proofs.Spqr.ProtoDropBase.cap_ofNat64_eq_zero_iff hcap

theorem cap_add1_ne_zero {cap : Nat} (hcap : cap < 2 ^ 63) : BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by
  intro h; have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at h1
  change (cap + 1) % 2 ^ 64 = 0 at h1; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega

theorem ofNat64_sub_one {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.ofNat64_sub_one h1 hn

theorem bv_cap_mul2 {cap : Nat} (h : cap * 2 < 2 ^ 63) :
    BitVec.ofNat 64 cap <<< 1 = BitVec.ofNat 64 (cap * 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64), Nat.mod_eq_of_lt (by omega : cap * 2 < 2 ^ 64),
    show (2 : Nat) ^ 1 = 2 by decide]

theorem bv_cap_mul24 {cap : Nat} (h : cap * 24 < 2 ^ 63) :
    (BitVec.ofNat 64 cap + (BitVec.ofNat 64 cap <<< 1)) <<< 3 = BitVec.ofNat 64 (cap * 24) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : cap < 2 ^ 64 := by omega
  have h2 : cap * 2 < 2 ^ 64 := by omega
  have h3 : cap + cap * 2 < 2 ^ 64 := by omega
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt h1, show (2 : Nat) ^ 1 = 2 by decide, show (2 : Nat) ^ 3 = 8 by decide,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt (by omega : cap * 24 < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem bv_cap_mul112 {cap : Nat} (h : cap * 112 < 2 ^ 63) :
    (BitVec.ofNat 64 cap <<< 7) - (BitVec.ofNat 64 cap <<< 4) = BitVec.ofNat 64 (cap * 112) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : cap < 2 ^ 64 := by omega
  have h2 : cap * 128 < 2 ^ 64 := by omega
  have h3 : cap * 16 < 2 ^ 64 := by omega
  simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt h1, show (2 : Nat) ^ 7 = 128 by decide, show (2 : Nat) ^ 4 = 16 by decide,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt (by omega : cap * 112 < 2 ^ 64)]
  omega

end LibsignalBinary.Proofs.Cli.SpqrSendDropBase
