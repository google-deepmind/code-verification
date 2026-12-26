/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Libcxx.Proofs.Pure.RbTreeSlice
public import VerifiedLibraries.Libcxx.Proofs.Containers.RbTreeSliceAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.RbTreeOps
public import VerifiedLibraries.Libcxx.Proofs.Runtime.RbTree.Atoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.SymExec.InvFrame
import ProofLib.Arm64.Object.PlacementTransport
import VerifiedLibraries.Libcxx.Generated.RbTryKeyExtract72ZeroDecomp

/-!
# LLVM 22 `libc++` 72-Byte `std::map<ByteSlice, Zero24>` Piecewise Insertion Proof

Placement-generic, allocator-parametric, and value-representation-parametric **ProofLib V5 Tier 0
(`MidProg`)** verification of LLVM 22 `libc++` `std::__1::__try_key_extraction_impl` for 72-byte
piecewise-constructed `std::map<ByteSlice, V24>` nodes (`rbTryKeyExtract72ZeroCanonAtom`, `388` B,
`97` insns, `2` non-GOT `.call26` relocs: `+0x11c` `_Znwm`, `+0x158` `__tree_balance_after_insert`),
where the 24-byte value at `[node + 48..+71]` is zero-initialized on insertion:
- Works for **any** allocator model via `(nodeBlock, allocPre, allocPost)` and a `_Znwm(72)` hook
  (`rbTreeNew72CallSpec`, needed only when the key is absent).
- Works for **any** 24-byte value representation `valRep24 : BitVec 64 → V → SepProp` with a
  zero-initialized value `zeroVal : V` (covering empty `std::vector` headers via `cxxVecAt_empty`,
  24 raw zero bytes via `ptsToU64_zero3_to_replicate24`, or any 24-byte zero-initialized struct).
- Covers **both** lookup hit (existing key: returns `(existingNodePtr, 0)` and preserves the tree,
  key buffer, and `allocPre` untouched) **and** lookup miss (absent key: allocates a 72-byte node
  via `_Znwm(72)`, copies the 16-byte `{dataPtr, len}` key slice to `+32..+47`, zero-initializes
  `+48..+71`, links the node, updates `__begin_node_` and `__size_`, rebalances via
  `__tree_balance_after_insert`, returns `(newNodePtr, 1)`, and restores `CxxRbPtrTreeAt`,
  `RbPtrTreeSorted`, exact lookup semantics, and `allocPost`).
- Supports both live-only veneers (`RbTryKeyExtract72ZeroLiveVeneersLoaded`, covering `[0x11c, 0x158]`)
  and full `AtomVeneersLoaded`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.RbTree

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.Libcxx.Generated.RbTryKeyExtract72ZeroDecomp

/-! ## 1. Live Veneers, 24-Byte Zero Helper, & Public Specifications -/

public section

/-- Persistent bundle asserting that any linker range-extension veneers at the two live call sites
    (`0x11c` `_Znwm`, `0x158` `__tree_balance_after_insert`) of a `rbTryKeyExtract72Zero` atom
    `real` are 4-byte aligned and loaded in executable memory. -/
@[expose] def RbTryKeyExtract72ZeroLiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) :
    SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
     (r.offset = 0x11c ∨ r.offset = 0x158) ∧
     pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentRbTryKeyExtract72ZeroLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (RbTryKeyExtract72ZeroLiveVeneersLoaded real pl) := by
  unfold RbTryKeyExtract72ZeroLiveVeneersLoaded
  infer_instance

theorem RbTryKeyExtract72ZeroLiveVeneersLoaded.get {real : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hmem : r ∈ real.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hoff : r.offset = 0x11c ∨ r.offset = 0x158) (hven : pl.veneerAt real.id r.offset = some v) :
    RbTryKeyExtract72ZeroLiveVeneersLoaded real pl ⊢
      ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend) := by
  unfold RbTryKeyExtract72ZeroLiveVeneersLoaded
  refine Entails.trans (pers_elim _) ?_
  refine Entails.trans (sepForall_elim _ r) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  exact Entails.trans
    (pure_sepConj_intro_left ⟨hmem, hkind, hoff, hven⟩ Entails.rfl)
    (AtomSep.IPM.IpmLogic.sepImp_mp_symm _ _)

/-- Discharge `RbTryKeyExtract72ZeroLiveVeneersLoaded` from `veneerAt = none` at `0x11c` and
    `0x158`. -/
theorem rbTryKeyExtract72ZeroLiveVeneersLoaded_of_none {real : CodeAtom} {pl : LinkPlacement}
    (h11c : pl.veneerAt real.id 0x11c = none)
    (h158 : pl.veneerAt real.id 0x158 = none) :
    emp ⊢ RbTryKeyExtract72ZeroLiveVeneersLoaded real pl := by
  unfold RbTryKeyExtract72ZeroLiveVeneersLoaded
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨_, _, hOff, hVen⟩
  rcases hOff with hOff | hOff <;> rw [hOff] at hVen
  · rw [h11c] at hVen; cases hVen
  · rw [h158] at hVen; cases hVen

/-- Weaken full `AtomVeneersLoaded real pl` to `RbTryKeyExtract72ZeroLiveVeneersLoaded real pl`. -/
theorem rbTryKeyExtract72ZeroLiveVeneersLoaded_of_atomVeneersLoaded {real : CodeAtom}
    {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ RbTryKeyExtract72ZeroLiveVeneersLoaded real pl := by
  have hget := @AtomVeneersLoaded.get real pl
  unfold RbTryKeyExtract72ZeroLiveVeneersLoaded
  ipm intro pers hV
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨hmem, hkind, _, hven⟩
  ipm goal apply by (hget hmem hkind hven)
  ipm goal exact hV

/-- Pack three consecutive zero 64-bit words at `[p..p+23]` into 24 zero bytes
    `List.replicate 24 0#8` (for instantiating `rbSlice72BytesValPay`). -/
theorem ptsToU64_zero3_to_replicate24 (p : BitVec 64) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64 ∗
      ptsToU64 (p + 16#64) .full 0#64) ⊢
      ⌜(List.replicate 24 0#8).length = 24⌝ ∗ ptsTo p .full (List.replicate 24 0#8) := by
  have h0 : leBytes64 0#64 = List.replicate 8 0#8 := by decide
  have hrep : List.replicate 24 0#8 =
      List.replicate 8 0#8 ++ (List.replicate 8 0#8 ++ List.replicate 8 0#8) := by decide
  have ha1 : ptsTo (p + 8#64) .full (List.replicate 8 0#8 ++ List.replicate 8 0#8) =
      (ptsTo (p + 8#64) .full (List.replicate 8 0#8) ∗
        ptsTo (p + 16#64) .full (List.replicate 8 0#8)) := by
    have h := ptsTo_append (addr := p + 8#64) (dq := .full)
      (bs1 := List.replicate 8 0#8) (bs2 := List.replicate 8 0#8) (by decide)
    have hadd : (p + 8#64) + BitVec.ofNat 64 (List.replicate 8 0#8).length = p + 16#64 := by
      simp only [List.length_replicate]; bv_omega
    simpa [hadd] using h
  have ha0 : ptsTo p .full (List.replicate 8 0#8 ++ (List.replicate 8 0#8 ++ List.replicate 8 0#8)) =
      (ptsTo p .full (List.replicate 8 0#8) ∗
        ptsTo (p + 8#64) .full (List.replicate 8 0#8 ++ List.replicate 8 0#8)) := by
    have h := ptsTo_append (addr := p) (dq := .full)
      (bs1 := List.replicate 8 0#8)
      (bs2 := List.replicate 8 0#8 ++ List.replicate 8 0#8) (by decide)
    have hadd : p + BitVec.ofNat 64 (List.replicate 8 0#8).length = p + 8#64 := by
      simp only [List.length_replicate]
    simpa [hadd] using h
  refine pure_sepConj_intro_left (by decide) ?_
  dsimp only [ptsToU64]
  rw [h0, hrep, ha0, ha1]
  exact Entails.rfl

/-- Allocator-parametric `CallSpec` for `operator new(72)` (`_Znwm`), allocating an 8-byte-aligned
    72-byte uninitialized node buffer and advancing `allocPre` to `allocPost`. -/
@[expose] def rbTreeNew72CallSpec (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp) (newStack : Nat) : CallSpec :=
  .fn1 (stackNeed := newStack)
    (pre := fun reqArg =>
      ⌜reqArg = 72#64⌝ ∗ allocPre)
    (post := fun _ pNew =>
      ⌜pNew ≠ 0#64 ∧ pNew.toNat % 8 = 0 ∧ pNew.toNat + 72 ≤ 2 ^ 64⌝ ∗
      ptsToUninit pNew 72 ∗
      nodeBlock pNew 72 ∗
      allocPost)

/-- `AbiSpec` form of `rbTreeNew72CallSpec`. -/
@[expose] def rbTreeNew72Spec (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp) (newStack : Nat) : AbiSpec :=
  (rbTreeNew72CallSpec nodeBlock allocPre allocPost newStack).toAbiSpec

/-- Calling-convention-abstract `CallSpec` (`5` GPR args, `2` GPR rets, `stackNeed := 64 + newStack`)
    for LLVM 22 `libc++` 72-byte piecewise `std::__1::__try_key_extraction_impl`
    (`rbTryKeyExtract72ZeroCanonAtom`).

    - `x1 = treePtr`: `CxxRbPtrTreeAt (rbNodePay72 nodeBlock dqBuf valRep24) treePtr t`.
    - `x4 = keyPtrPtr`: 1-element tuple holding `keyPtr`, which points to `{keyDataPtr, key.length}`
      backing `key`.
    - Returns `(nodePtr, 0)` on hit (leaving `t`, `ptsTo keyDataPtr dqKeyBuf key`, and `allocPre`
      untouched) or `(newNodePtr, 1)` on miss (allocating a 72-byte node, storing the key slice and
      zero-initialized `zeroVal`, rebalancing, and producing `allocPost`). -/
@[expose] def rbTryKeyExtract72ZeroCallSpec {V : Type}
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (valRep24 : BitVec 64 → V → SepProp) (zeroVal : V)
    (allocPre allocPost : SepProp)
    (dqPtr dqKey dqBuf dqKeyBuf : Dfrac)
    (treePtr keyPtrPtr keyPtr keyDataPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × V)) (key : List (BitVec 8))
    (newStack : Nat) : CallSpec where
  sig := CallSig.c 5 2 (64 + newStack) .sysv
  pre := fun args =>
    let a1 := CallSpec.a64 args 1
    let a4 := CallSpec.a64 args 4
    ⌜a1 = treePtr ∧ a4 = keyPtrPtr ∧
      RbPtrTreeSorted t ∧
      (rbLookupKey key t.toEntries = none → t.size + 1 < 2 ^ 64 ∧ dqKeyBuf = dqBuf) ∧
      keyDataPtr.toNat + key.length ≤ 2 ^ 64⌝ ∗
    CxxRbPtrTreeAt (rbNodePay72 nodeBlock dqBuf valRep24) treePtr t ∗
    ptsToU64 keyPtrPtr dqPtr keyPtr ∗
    CxxSliceHdrAt keyPtr dqKey keyDataPtr key.length ∗
    ptsTo keyDataPtr dqKeyBuf key ∗
    allocPre
  post := fun _ rets =>
    let r0 := CallSpec.a64 rets 0
    let r1 := CallSpec.a64 rets 1
    ptsToU64 keyPtrPtr dqPtr keyPtr ∗
    CxxSliceHdrAt keyPtr dqKey keyDataPtr key.length ∗
    match rbLookupKey key t.toEntries with
    | some (existingPtr, _) =>
        ⌜r0 = existingPtr ∧ r1 = 0#64⌝ ∗
        CxxRbPtrTreeAt (rbNodePay72 nodeBlock dqBuf valRep24) treePtr t ∗
        ptsTo keyDataPtr dqKeyBuf key ∗
        allocPre
    | none =>
        ∃ₛ newTree : RbPtrTree (List (BitVec 8) × V),
          ⌜r1 = 1#64 ∧ r0 ≠ 0#64 ∧ r0.toNat % 8 = 0 ∧ r0.toNat + 72 ≤ 2 ^ 64 ∧
            RbPtrTreeSorted newTree ∧
            newTree.size = t.size + 1 ∧
            rbLookupKey key newTree.toEntries = some (r0, zeroVal) ∧
            (∀ q, q ≠ key → rbLookupKey q newTree.toEntries = rbLookupKey q t.toEntries)⌝ ∗
          CxxRbPtrTreeAt (rbNodePay72 nodeBlock dqBuf valRep24) treePtr newTree ∗
          allocPost

/-- `AbiSpec` form of `rbTryKeyExtract72ZeroCallSpec`. -/
@[expose] def rbTryKeyExtract72ZeroSpec {V : Type}
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (valRep24 : BitVec 64 → V → SepProp) (zeroVal : V)
    (allocPre allocPost : SepProp)
    (dqPtr dqKey dqBuf dqKeyBuf : Dfrac)
    (treePtr keyPtrPtr keyPtr keyDataPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × V)) (key : List (BitVec 8))
    (newStack : Nat) : AbiSpec :=
  (rbTryKeyExtract72ZeroCallSpec nodeBlock valRep24 zeroVal allocPre allocPost
    dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key newStack).toAbiSpec

end -- public section

/-! ## 2. Private Pure Zipper, Bitvector, & Separation-Logic Tree Helpers -/

private def RbZipperFocusInv {α : Type} (zctx : List (RbPtrStep α)) (sub : RbPtrTree α)
    (bhSub : Nat) : Prop :=
  RbZipperColorWf zctx ∧
  RbZipperBh zctx bhSub ∧
  RbZipperCompat zctx sub.isBlackRoot ∧
  sub.ColorWf ∧
  sub.blackHeight? = some bhSub

private theorem rbZipperFocusInv_root {α : Type} {t : RbPtrTree α} (hinv : t.RbInv) :
    ∃ bh : Nat, RbZipperFocusInv ([] : List (RbPtrStep α)) t bh := by
  rcases hinv with ⟨hRootB, hCwf, hBhSome⟩
  rcases Option.isSome_iff_exists.mp hBhSome with ⟨bh, hbh⟩
  exact ⟨bh, trivial, trivial, hRootB, hCwf, hbh⟩

private theorem rbZipperFocusInv_step_left {α : Type} {zctx : List (RbPtrStep α)}
    {n : BitVec 64} {b : Bool} {a : α} {l r : RbPtrTree α} {bhSub : Nat}
    (h : RbZipperFocusInv zctx (.node n b a l r) bhSub) :
    ∃ bhChild : Nat, RbZipperFocusInv (.left n b a r :: zctx) l bhChild := by
  rcases h with ⟨hzCwf, hzBh, hzCompat, hNodeCwf, hNodeBh⟩
  rcases hNodeCwf with ⟨hRed, hLCwf, hRCwf⟩
  dsimp only [RbPtrTree.blackHeight?] at hNodeBh
  cases hlbh : l.blackHeight? with
  | none => simp [hlbh] at hNodeBh
  | some bl =>
    cases hrbh : r.blackHeight? with
    | none => simp [hlbh, hrbh] at hNodeBh
    | some br =>
      simp only [hlbh, hrbh] at hNodeBh
      split at hNodeBh
      · rename_i heq
        have hblEq : bl = br := beq_iff_eq.mp heq
        subst hblEq
        simp only [Option.some.injEq] at hNodeBh
        subst hNodeBh
        refine ⟨bl, ?_, ?_, ?_, hLCwf, hlbh⟩
        · cases zctx with
          | nil =>
            dsimp only [RbZipperCompat, RbPtrTree.isBlackRoot] at hzCompat
            exact ⟨hzCompat, hRCwf⟩
          | cons s2 rest =>
            dsimp only [RbZipperCompat, RbPtrTree.isBlackRoot] at hzCompat
            refine ⟨hRCwf, fun hb => ?_, hzCwf⟩
            dsimp only [RbPtrStep.isBlack] at hb
            refine ⟨(hRed hb).2, ?_⟩
            cases hs2 : s2.isBlack
            · exact absurd (hzCompat hs2) (by rw [hb]; decide)
            · rfl
        · exact ⟨hrbh, hzBh⟩
        · intro hb
          exact (hRed hb).1
      · cases hNodeBh

private theorem rbZipperFocusInv_step_right {α : Type} {zctx : List (RbPtrStep α)}
    {n : BitVec 64} {b : Bool} {a : α} {l r : RbPtrTree α} {bhSub : Nat}
    (h : RbZipperFocusInv zctx (.node n b a l r) bhSub) :
    ∃ bhChild : Nat, RbZipperFocusInv (.right n b a l :: zctx) r bhChild := by
  rcases h with ⟨hzCwf, hzBh, hzCompat, hNodeCwf, hNodeBh⟩
  rcases hNodeCwf with ⟨hRed, hLCwf, hRCwf⟩
  dsimp only [RbPtrTree.blackHeight?] at hNodeBh
  cases hlbh : l.blackHeight? with
  | none => simp [hlbh] at hNodeBh
  | some bl =>
    cases hrbh : r.blackHeight? with
    | none => simp [hlbh, hrbh] at hNodeBh
    | some br =>
      simp only [hlbh, hrbh] at hNodeBh
      split at hNodeBh
      · rename_i heq
        have hblEq : bl = br := beq_iff_eq.mp heq
        subst hblEq
        simp only [Option.some.injEq] at hNodeBh
        subst hNodeBh
        refine ⟨bl, ?_, ?_, ?_, hRCwf, hrbh⟩
        · cases zctx with
          | nil =>
            dsimp only [RbZipperCompat, RbPtrTree.isBlackRoot] at hzCompat
            exact ⟨hzCompat, hLCwf⟩
          | cons s2 rest =>
            dsimp only [RbZipperCompat, RbPtrTree.isBlackRoot] at hzCompat
            refine ⟨hLCwf, fun hb => ?_, hzCwf⟩
            dsimp only [RbPtrStep.isBlack] at hb
            refine ⟨(hRed hb).1, ?_⟩
            cases hs2 : s2.isBlack
            · exact absurd (hzCompat hs2) (by rw [hb]; decide)
            · rfl
        · exact ⟨hlbh, hzBh⟩
        · intro hb
          exact (hRed hb).2
      · cases hNodeBh

private theorem rbZipperFocusInv_empty {α : Type} {zctx : List (RbPtrStep α)} {bhSub : Nat}
    (h : RbZipperFocusInv zctx .empty bhSub) :
    RbZipperColorWf zctx ∧ RbZipperBh zctx 0 := by
  rcases h with ⟨hzCwf, hzBh, _, _, hEmptyBh⟩
  dsimp only [RbPtrTree.blackHeight?] at hEmptyBh
  simp only [Option.some.injEq] at hEmptyBh
  subst hEmptyBh
  exact ⟨hzCwf, hzBh⟩

private theorem rbPlugZipper_allPtrsNe_replace {α : Type} :
    ∀ (zctx : List (RbPtrStep α)) (addr : BitVec 64) (sub1 sub2 : RbPtrTree α),
      (rbPlugZipper zctx sub1).AllPtrsNe addr →
      sub2.AllPtrsNe addr →
      (rbPlugZipper zctx sub2).AllPtrsNe addr
  | [], _, _, _, _, h2 => h2
  | .left p b a r :: rest, addr, sub1, sub2, h1, h2 => by
    have h1' : (rbPlugZipper rest (.node p b a sub1 r)).AllPtrsNe addr := h1
    have hstep : ∀ (z : List (RbPtrStep α)) (t : RbPtrTree α),
        (rbPlugZipper z t).AllPtrsNe addr → t.AllPtrsNe addr := by
      intro z
      induction z with
      | nil => intro _ ht; exact ht
      | cons s rs ih =>
        intro t ht
        have hs := ih (s.plug t) ht
        cases s with
        | left _ _ _ _ => exact hs.2.1
        | right _ _ _ _ => exact hs.2.2
    have hnode1 := hstep rest (.node p b a sub1 r) h1'
    exact rbPlugZipper_allPtrsNe_replace rest addr (.node p b a sub1 r) (.node p b a sub2 r)
      h1' ⟨hnode1.1, h2, hnode1.2.2⟩
  | .right p b a l :: rest, addr, sub1, sub2, h1, h2 => by
    have h1' : (rbPlugZipper rest (.node p b a l sub1)).AllPtrsNe addr := h1
    have hstep : ∀ (z : List (RbPtrStep α)) (t : RbPtrTree α),
        (rbPlugZipper z t).AllPtrsNe addr → t.AllPtrsNe addr := by
      intro z
      induction z with
      | nil => intro _ ht; exact ht
      | cons s rs ih =>
        intro t ht
        have hs := ih (s.plug t) ht
        cases s with
        | left _ _ _ _ => exact hs.2.1
        | right _ _ _ _ => exact hs.2.2
    have hnode1 := hstep rest (.node p b a l sub1) h1'
    exact rbPlugZipper_allPtrsNe_replace rest addr (.node p b a l sub1) (.node p b a l sub2)
      h1' ⟨hnode1.1, hnode1.2.1, h2⟩

private theorem rbInsertAtZipper_allPtrsNe {α : Type} {zctx : List (RbPtrStep α)}
    {endNode pNew : BitVec 64} {b : Bool} {a : α}
    (hall : (rbPlugZipper zctx .empty).AllPtrsNe endNode) (hne : pNew ≠ endNode) :
    (rbInsertAtZipper zctx pNew b a).AllPtrsNe endNode :=
  rbPlugZipper_allPtrsNe_replace zctx endNode .empty (.node pNew b a .empty .empty) hall
    ⟨hne, trivial, trivial⟩

private theorem rbPlugZipper_leftmostPtr_allLeft_nonempty {α : Type} :
    ∀ (zctx : List (RbPtrStep α)) (endNode : BitVec 64) (sub : RbPtrTree α),
      RbZipperAllLeft zctx →
      sub ≠ .empty →
      (rbPlugZipper zctx sub).leftmostPtr endNode = sub.leftmostPtr endNode
  | [], _, _, _, _ => rfl
  | .left p b a r :: rest, endNode, sub, hall, hne => by
    have ih := rbPlugZipper_leftmostPtr_allLeft_nonempty rest endNode (.node p b a sub r) hall
      (by simp)
    rw [rbPlugZipper, RbPtrStep.plug, ih]
    cases sub with
    | empty => exact absurd rfl hne
    | node _ _ _ _ _ => rfl
  | .right _ _ _ _ :: _, _, _, hall, _ => absurd hall (by simp [RbZipperAllLeft])

private theorem rbPlugZipper_leftmostPtr_empty_allLeft {α : Type} :
    ∀ (zctx : List (RbPtrStep α)) (endNode : BitVec 64),
      RbZipperAllLeft zctx →
      (rbPlugZipper zctx .empty).leftmostPtr endNode = rbZipperPar endNode zctx
  | [], _, _ => rfl
  | .left p b a r :: rest, endNode, hall => by
    rw [rbPlugZipper, RbPtrStep.plug,
      rbPlugZipper_leftmostPtr_allLeft_nonempty rest endNode (.node p b a .empty r) hall (by simp)]
    rfl
  | .right _ _ _ _ :: _, _, hall => absurd hall (by simp [RbZipperAllLeft])

private theorem rbPtrTreeOwn_leftmost_zero {α : Type} (pay : BitVec 64 → α → SepProp)
    (endNode : BitVec 64) :
    ∀ (par : BitVec 64) (t : RbPtrTree α), t ≠ .empty →
      RbPtrTreeOwn pay par t ⊢
        ptsTo (t.leftmostPtr endNode) .full (leBytes64 0#64) ∗
        (ptsTo (t.leftmostPtr endNode) .full (leBytes64 0#64) -∗ RbPtrTreeOwn pay par t)
  | _, .empty, hne => absurd rfl hne
  | par, .node n b a .empty r, _ => by
    dsimp only [RbPtrTree.leftmostPtr, RbPtrTreeOwn, RbNodeFieldsOwn, RbPtrTree.rootPtr]
    ipm enter as [[hL, hRest], hEmpty, hR]
    ipm goal split left [hL]
    · ipm goal exact hL
    · ipm intro hL'
      ipm frame!
  | par, .node n b a (.node nl bl al ll rl) r, _ => by
    have ih := rbPtrTreeOwn_leftmost_zero pay endNode n (.node nl bl al ll rl) (by simp)
    change RbPtrTreeOwn pay par (.node n b a (.node nl bl al ll rl) r) ⊢
      ptsTo ((RbPtrTree.node nl bl al ll rl).leftmostPtr endNode) .full (leBytes64 0#64) ∗
      (ptsTo ((RbPtrTree.node nl bl al ll rl).leftmostPtr endNode) .full (leBytes64 0#64) -∗
        RbPtrTreeOwn pay par (.node n b a (.node nl bl al ll rl) r))
    rw [rbPtrTreeOwn_node_eq]
    ipm enter as [hF, hL, hR]
    ipm have [hZero, hWand] consuming hL by ih
    ipm goal split left [hZero]
    · ipm goal exact hZero
    · ipm intro hZero'
      ipm have hL' consuming [hWand, hZero'] by (sepImp_mp _ _)
      ipm frame!

private theorem rbPtrZipperOwn_leftmost_zero {α : Type} (pay : BitVec 64 → α → SepProp)
    (endNode : BitVec 64) :
    ∀ (zctx : List (RbPtrStep α)) (holePtr : BitVec 64),
      ¬ RbZipperAllLeft zctx →
      RbPtrZipperOwn pay endNode holePtr zctx ⊢
        ptsTo ((rbPlugZipper zctx .empty).leftmostPtr endNode) .full (leBytes64 0#64) ∗
        (ptsTo ((rbPlugZipper zctx .empty).leftmostPtr endNode) .full (leBytes64 0#64) -∗
          RbPtrZipperOwn pay endNode holePtr zctx)
  | [], _, hnot => absurd trivial hnot
  | .left p b a r :: rest, holePtr, hnot => by
    have hnot' : ¬ RbZipperAllLeft rest := fun h => hnot h
    have hlm : (rbPlugZipper (.left p b a r :: rest) .empty).leftmostPtr endNode =
        (rbPlugZipper rest .empty).leftmostPtr endNode :=
      rbPlugZipper_leftmostPtr_not_allLeft rest endNode (.node p b a .empty r) .empty hnot'
    rw [hlm]
    have ih := rbPtrZipperOwn_leftmost_zero pay endNode rest p hnot'
    dsimp only [RbPtrZipperOwn, RbPtrStep.nodePtr]
    ipm enter as [hStep, hRest]
    ipm have [hZero, hWand] consuming hRest by ih
    ipm goal split left [hZero]
    · ipm goal exact hZero
    · ipm intro hZero'
      ipm have hRest' consuming [hWand, hZero'] by (sepImp_mp _ _)
      ipm frame!
  | .right p b a l :: rest, holePtr, _ => by
    by_cases hAllRest : RbZipperAllLeft rest
    · have hlm : (rbPlugZipper (.right p b a l :: rest) .empty).leftmostPtr endNode =
          (RbPtrTree.node p b a l .empty).leftmostPtr endNode :=
        rbPlugZipper_leftmostPtr_allLeft_nonempty rest endNode (.node p b a l .empty)
          hAllRest (by simp)
      rw [hlm]
      cases l with
      | empty =>
        dsimp only [RbPtrTree.leftmostPtr, RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn,
          RbPtrTree.rootPtr]
        ipm enter as [[[hL, hFrest], hLempty], hRest]
        ipm goal split left [hL]
        · ipm goal exact hL
        · ipm intro hL'
          ipm frame!
      | node nl bl al ll rl =>
        have ih := rbPtrTreeOwn_leftmost_zero pay endNode p (.node nl bl al ll rl) (by simp)
        change RbPtrZipperOwn pay endNode holePtr (.right p b a (.node nl bl al ll rl) :: rest) ⊢
          ptsTo ((RbPtrTree.node nl bl al ll rl).leftmostPtr endNode) .full (leBytes64 0#64) ∗
          (ptsTo ((RbPtrTree.node nl bl al ll rl).leftmostPtr endNode) .full (leBytes64 0#64) -∗
            RbPtrZipperOwn pay endNode holePtr (.right p b a (.node nl bl al ll rl) :: rest))
        dsimp only [RbPtrZipperOwn, RbPtrStepOwn]
        ipm enter as [[hF, hL], hRest]
        ipm have [hZero, hWand] consuming hL by ih
        ipm goal split left [hZero]
        · ipm goal exact hZero
        · ipm intro hZero'
          ipm have hL' consuming [hWand, hZero'] by (sepImp_mp _ _)
          ipm frame!
    · have hlm : (rbPlugZipper (.right p b a l :: rest) .empty).leftmostPtr endNode =
          (rbPlugZipper rest .empty).leftmostPtr endNode :=
        rbPlugZipper_leftmostPtr_not_allLeft rest endNode (.node p b a l .empty) .empty hAllRest
      rw [hlm]
      have ih := rbPtrZipperOwn_leftmost_zero pay endNode rest p hAllRest
      dsimp only [RbPtrZipperOwn, RbPtrStep.nodePtr]
      ipm enter as [hStep, hRest]
      ipm have [hZero, hWand] consuming hRest by ih
      ipm goal split left [hZero]
      · ipm goal exact hZero
      · ipm intro hZero'
        ipm have hRest' consuming [hWand, hZero'] by (sepImp_mp _ _)
        ipm frame!

private def u128OfPair64 (lo hi : BitVec 64) : BitVec 128 :=
  hi ++ lo

private theorem leBytes128_u128OfPair64 (lo hi : BitVec 64) :
    leBytes128 (u128OfPair64 lo hi) = leBytes64 lo ++ leBytes64 hi :=
  leBytes128_append64 hi lo

private theorem ptsTo_pair64_eq_u128 (p : BitVec 64) (dq : Dfrac) (lo hi : BitVec 64) :
    (ptsTo p dq (leBytes64 lo) ∗ ptsTo (p + 8#64) dq (leBytes64 hi)) =
      ptsToU128 p dq (u128OfPair64 lo hi) := by
  unfold ptsToU128
  rw [leBytes128_u128OfPair64]
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := leBytes64 lo) (bs2 := leBytes64 hi)
    (by rw [leBytes64_len, leBytes64_len]; omega)
  have hlen : (leBytes64 lo).length = 8 := rfl
  simpa [hlen] using h.symm

private theorem ptsTo_encodeLE_w128_eq_pair64 (p : BitVec 64) (dq : Dfrac) (lo hi : BitVec 64) :
    ptsTo p dq (Val.encodeLE .w128 (.v128 (u128OfPair64 lo hi))) =
      (ptsTo p dq (leBytes64 lo) ∗ ptsTo (p + 8#64) dq (leBytes64 hi)) := by
  change ptsToU128 p dq (u128OfPair64 lo hi) = _
  exact (ptsTo_pair64_eq_u128 p dq lo hi).symm

private theorem ptsTo_encodeLE_w128_zero_eq_pair64 (p : BitVec 64) (dq : Dfrac) :
    ptsTo p dq (Val.encodeLE .w128 (.v128 0#128)) =
      (ptsTo p dq (leBytes64 0#64) ∗ ptsTo (p + 8#64) dq (leBytes64 0#64)) := by
  have hz : (0#128 : BitVec 128) = u128OfPair64 0#64 0#64 := by decide
  rw [hz]
  exact ptsTo_encodeLE_w128_eq_pair64 p dq 0#64 0#64

private theorem ptsToUninit_split_node72 (p : BitVec 64) :
    ptsToUninit p 72 =
      (ptsToUninit p 16 ∗
       ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 1 ∗
       ptsToUninit (p + 25#64) 7 ∗
       ptsToUninit (p + 32#64) 16 ∗
       ptsToUninit (p + 48#64) 8 ∗
       ptsToUninit (p + 56#64) 16) := by
  have h1 := ptsToUninit_add (addr := p) (m := 16) (n := 56) (by omega)
  have h2 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 48) (by omega)
  have h3 := ptsToUninit_add (addr := p + 24#64) (m := 1) (n := 47) (by omega)
  have h4 := ptsToUninit_add (addr := p + 25#64) (m := 7) (n := 40) (by omega)
  have h5 := ptsToUninit_add (addr := p + 32#64) (m := 16) (n := 24) (by omega)
  have h6 := ptsToUninit_add (addr := p + 48#64) (m := 8) (n := 16) (by omega)
  have ha1 : p + 16#64 + BitVec.ofNat 64 8 = p + 24#64 := by bv_omega
  have ha2 : p + 24#64 + BitVec.ofNat 64 1 = p + 25#64 := by bv_omega
  have ha3 : p + 25#64 + BitVec.ofNat 64 7 = p + 32#64 := by bv_omega
  have ha4 : p + 32#64 + BitVec.ofNat 64 16 = p + 48#64 := by bv_omega
  have ha5 : p + 48#64 + BitVec.ofNat 64 8 = p + 56#64 := by bv_omega
  rw [ha1] at h2; rw [ha2] at h3; rw [ha3] at h4; rw [ha4] at h5; rw [ha5] at h6
  change ptsToUninit p (16 + 56) = _
  rw [h1]
  change ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) (8 + 48) = _
  rw [h2]
  change ptsToUninit p 16 ∗ (ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) (1 + 47)) = _
  rw [h3]
  change ptsToUninit p 16 ∗ (ptsToUninit (p + 16#64) 8 ∗
    (ptsToUninit (p + 24#64) 1 ∗ ptsToUninit (p + 25#64) (7 + 40))) = _
  rw [h4]
  change ptsToUninit p 16 ∗ (ptsToUninit (p + 16#64) 8 ∗
    (ptsToUninit (p + 24#64) 1 ∗ (ptsToUninit (p + 25#64) 7 ∗ ptsToUninit (p + 32#64) (16 + 24)))) = _
  rw [h5]
  change ptsToUninit p 16 ∗ (ptsToUninit (p + 16#64) 8 ∗
    (ptsToUninit (p + 24#64) 1 ∗ (ptsToUninit (p + 25#64) 7 ∗
      (ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) (8 + 16))))) = _
  rw [h6]

/-! ## 3. Private V5 Environment, Live-Veneer Transport, & Lowering -/

private def ins72Prog : MidProg :=
  MidProg.add MidProg.empty 2 { fn := rbTryKeyExtract72Zero_l2, cc := 0 }

private def ins72SymAddr (pl : LinkPlacement) (balSym : String) (entry : BitVec 64) :
    SymId → BitVec 64 := fun s =>
  if s == 0 then pl.symAddr "_Znwm"
  else if s == 1 then pl.symAddr balSym
  else entry

private def ins72StackOf (newStack : Nat) : SymId → Nat := fun s =>
  if s == 0 then newStack
  else if s == 1 then 0
  else 64 + newStack

private theorem ins72_cc0 :
    rbTryKeyExtract72Zero_ccTable.lookup 0 = some (aapcs64CallConv 5 2 0 0 false) := by decide

private theorem ins72_cc1 :
    rbTryKeyExtract72Zero_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem ins72_cc2 :
    rbTryKeyExtract72Zero_ccTable.lookup 2 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem ins72_cc_eq :
    rbTryKeyExtract72Zero_cc = aapcs64CallConv 5 2 0 0 false := by decide

private theorem ins72_frame_eq :
    rbTryKeyExtract72Zero_hints.frameSize = 64 := by decide

private theorem ins72_pull_liveVeneers {real : CodeAtom} {pl : LinkPlacement} {balSym : String}
    (hMatch : isRbTryKeyExtract72ZeroAtom real balSym = true) :
    RbTryKeyExtract72ZeroLiveVeneersLoaded real pl ⊢
      AtomVeneersLoaded rbTryKeyExtract72ZeroCanonAtom
        (pullPlacement0 pl (rbTreeIdMap1 canonRbTryKeyExtract72ZeroId real.id)
          (rbTreeBalanceSymMap balSym)) := by
  unfold isRbTryKeyExtract72ZeroAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  let idMap := rbTreeIdMap1 canonRbTryKeyExtract72ZeroId real.id
  let symMap := rbTreeBalanceSymMap balSym
  have hid : real.id = idMap rbTryKeyExtract72ZeroCanonAtom.id := by
    change real.id = idMap canonRbTryKeyExtract72ZeroId
    simp only [idMap, rbTreeIdMap1, beq_self_eq_true, ↓reduceIte]
  have hget := @RbTryKeyExtract72ZeroLiveVeneersLoaded.get real pl
  unfold AtomVeneersLoaded
  ipm intro pers hV
  ipm update intro
  ipm intro pure r, pure v, pure h
  rcases h with ⟨hmem, hkind, hven⟩
  have hOff : r.offset = 0x11c ∨ r.offset = 0x158 := by
    dsimp only [rbTryKeyExtract72ZeroCanonAtom] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hmem' : remapReloc0 idMap symMap r ∈ real.relocs := by
    rw [hRels]; exact List.mem_map_of_mem hmem
  have hkind' : (remapReloc0 idMap symMap r).kind = .call26 ∨
      (remapReloc0 idMap symMap r).kind = .jump26 := by
    simpa [remapReloc0, remapReloc0For] using hkind
  have hOff' : (remapReloc0 idMap symMap r).offset = 0x11c ∨
      (remapReloc0 idMap symMap r).offset = 0x158 := by
    simpa [remapReloc0, remapReloc0For] using hOff
  have hven' : pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v := by
    have h0 : (remapReloc0 idMap symMap r).offset = r.offset := by
      simp [remapReloc0, remapReloc0For]
    rw [h0]
    dsimp only [pullPlacement0] at hven
    rwa [hid]
  have hres : (pullPlacement0 pl idMap symMap).resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc0 idMap symMap r).target (remapReloc0 idMap symMap r).addend := by
    simp [pullPlacement0_resolveTarget, remapReloc0, remapReloc0For]
  rw [hres]
  ipm goal apply by (hget hmem' hkind' hOff' hven')
  ipm goal exact hV

private def new72V4Spec {V : Type} (nodeBlock : BitVec 64 → Nat → SepProp)
    (allocPre allocPost : SepProp)
    (t : RbPtrTree (List (BitVec 8) × V)) (key : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 1
    (fun
      | [reqBv] => ⌜rbLookupKey key t.toEntries = none ∧ reqBv = 72#64⌝ ∗ allocPre
      | _ => ⌜False⌝)
    (fun _ rets =>
      match rets with
      | [pNew] =>
        ⌜pNew ≠ 0#64 ∧ pNew.toNat % 8 = 0 ∧ pNew.toNat + 72 ≤ 2 ^ 64⌝ ∗
        ptsToUninit pNew 72 ∗
        nodeBlock pNew 72 ∗
        allocPost
      | _ => ⌜False⌝)

private def bal72V4SpecFam {V : Type} (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf : Dfrac)
    (valRep24 : BitVec 64 → V → SepProp) (zeroVal : V)
    (treePtr : BitVec 64) (t : RbPtrTree (List (BitVec 8) × V)) (key : List (BitVec 8)) :
    (BitVec 64 × List (RbPtrStep (List (BitVec 8) × V))) → V4CallSpec SepProp :=
  fun ⟨xPtr, zctx⟩ =>
    let pay := rbNodePay72 nodeBlock dqBuf valRep24
    let endNode := treePtr + 8#64
    let curSub := RbPtrTree.node xPtr false (key, zeroVal) .empty .empty
    let refTree := rbPlugZipper zctx curSub
    mkV4GprSpec 2 2 0
      (fun
        | [rootArg, xArg] =>
          ⌜rbLookupKey key t.toEntries = none ∧
            rootArg = refTree.rootPtr ∧
            xArg = xPtr ∧
            RbEndNodeWf endNode ∧
            RbZipperColorWf zctx ∧
            RbZipperBh zctx 0 ∧
            refTree.AllPtrsNe endNode⌝ ∗
          ptsTo endNode .full (leBytes64 refTree.rootPtr) ∗
          RbPtrZipperOwn pay endNode xPtr zctx ∗
          ptsTo xPtr .full (leBytes64 0#64) ∗
          ptsTo (xPtr + 8#64) .full (leBytes64 0#64) ∗
          ptsTo (xPtr + 16#64) .full (leBytes64 (rbZipperPar endNode zctx)) ∗
          ptsToUninit (xPtr + 24#64) 1 ∗
          RbNodePay pay xPtr (key, zeroVal)
        | _ => ⌜False⌝)
      (fun _ rets =>
        match rets with
        | [] => RbBalPost pay endNode refTree
        | _ => ⌜False⌝)

private def ins72Ext {V : Type} (pl : LinkPlacement) (balSym : String) (entry : BitVec 64)
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf : Dfrac)
    (valRep24 : BitVec 64 → V → SepProp) (zeroVal : V)
    (allocPre allocPost : SepProp)
    (treePtr : BitVec 64) (t : RbPtrTree (List (BitVec 8) × V)) (key : List (BitVec 8)) :
    Arm64EnvCtx :=
  let e0 := Arm64EnvCtx.empty (ins72SymAddr pl balSym entry) rbTryKeyExtract72Zero_ccTable
  let e1 := ProofLib.Arm64.V5.Arm64EnvCtx.withCall e0 0 1
    (new72V4Spec nodeBlock allocPre allocPost t key)
  e1.withCallFam 1 2 (bal72V4SpecFam nodeBlock dqBuf valRep24 zeroVal treePtr t key)

private theorem ins72Ext_sound {V : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {balSym : String} {entry : BitVec 64}
    (nodeBlock : BitVec 64 → Nat → SepProp) (dqBuf : Dfrac)
    (valRep24 : BitVec 64 → V → SepProp) (zeroVal : V)
    (allocPre allocPost : SepProp)
    (treePtr : BitVec 64) (t : RbPtrTree (List (BitVec 8) × V)) (key : List (BitVec 8))
    (newStack : Nat)
    (hNew : rbLookupKey key t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNew72CallSpec nodeBlock allocPre allocPost newStack))
    (hBal : rbLookupKey key t.toEntries = none →
      ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × V))),
        ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
          (rbTreeBalanceCallSpec (rbNodePay72 nodeBlock dqBuf valRep24)
            (treePtr + 8#64) xPtr (key, zeroVal) .empty .empty zctx 0)) :
    Arm64ExtSound onExit ctx
      (ins72Ext pl balSym entry nodeBlock dqBuf valRep24 zeroVal allocPre allocPost treePtr t key)
      (ins72StackOf newStack) .sysv := by
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (ins72SymAddr pl balSym entry) rbTryKeyExtract72Zero_ccTable)
      (ins72StackOf newStack) .sysv :=
    arm64ExtSound_empty (ins72SymAddr pl balSym entry) rbTryKeyExtract72Zero_ccTable
      (ins72StackOf newStack)
  have hNewFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 newStack .sysv)
        (new72V4Spec nodeBlock allocPre allocPost t key)) := by
    by_cases hMiss : rbLookupKey key t.toEntries = none
    · have hNewOk := abiCallOk_of_fnSpecAt (hNew hMiss)
      refine fnSpecAt_of_abiCallOk_conseq
        (abi := (rbTreeNew72CallSpec nodeBlock allocPre allocPost newStack).toAbiSpec)
        (Nat.le_refl _) ?_ ?_ hNewOk
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, new72V4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          RegLoc.read, List.map, matchGprList, rbTreeNew72CallSpec, CallSpec.toAbiSpec,
          CallSpec.fn1, CallSpec.a64]
        exact pure_sepConj_elim_left fun ⟨_, hreq⟩ => pure_sepConj_intro_left hreq Entails.rfl
      · intro _ rb' _
        dsimp only [V4CallSpec.toCallSpec, new72V4Spec, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          CallSig.readRets, RegLoc.read, List.map, matchGprList, rbTreeNew72CallSpec,
          CallSpec.toAbiSpec, CallSpec.fn1, CallSpec.a64]
        exact Entails.rfl
    · refine fnSpecAt_of_abiCallOk ?_
      apply AbiCallOk.of_exact_stack; intro rb0 _
      dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, new72V4Spec, mkV4GprSpec,
        CallSig.c, CallSig.readArgs]
      rw [show RegLoc.gprs 1 = [RegLoc.x 0] from rfl]
      dsimp only [RegLoc.read, List.map, abiValToValExact, matchGprList]
      sym_open_inv as ⟨hEq, _⟩
      exact (hMiss hEq).elim
  have h1 := arm64ExtSound_withCall h0 (sym := 0) (ccId := 1)
    (spec := new72V4Spec nodeBlock allocPre allocPost t key)
    ins72_cc1
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 1 1 newStack .sysv (by omega) (by omega))
    hNewFn
  have hBalFn : ∀ x : BitVec 64 × List (RbPtrStep (List (BitVec 8) × V)),
      ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
        (V4CallSpec.toCallSpec (CallSig.c 2 0 0 .sysv)
          (bal72V4SpecFam nodeBlock dqBuf valRep24 zeroVal treePtr t key x)) := by
    intro ⟨xPtr, zctx⟩
    by_cases hMiss : rbLookupKey key t.toEntries = none
    · have hBalOk := abiCallOk_of_fnSpecAt (hBal hMiss xPtr zctx)
      refine fnSpecAt_of_abiCallOk_conseq
        (abi := (rbTreeBalanceCallSpec (rbNodePay72 nodeBlock dqBuf valRep24)
          (treePtr + 8#64) xPtr (key, zeroVal) .empty .empty zctx 0).toAbiSpec)
        (Nat.le_refl _) ?_ ?_ hBalOk
      · intro rb
        dsimp only [V4CallSpec.toCallSpec, bal72V4SpecFam, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          RegLoc.read, List.map, matchGprList, rbTreeBalanceCallSpec, CallSpec.toAbiSpec,
          CallSpec.fn2_void, CallSpec.a64, RbPtrTree.rootPtr, RbPtrTreeOwn]
        refine pure_sepConj_elim_left fun ⟨_, hRoot, hx, hend, hcwf, hbh, hall⟩ => ?_
        refine pure_sepConj_intro_left ⟨hRoot, hx, hend, rfl, rfl, trivial, trivial, rfl, rfl,
          hcwf, hbh, hall⟩ ?_
        sep_perm
      · intro _ _ _
        dsimp only [V4CallSpec.toCallSpec, bal72V4SpecFam, mkV4GprSpec, CallSig.c, CallSig.readArgs,
          CallSig.readRets, RegLoc.read, List.map, matchGprList, rbTreeBalanceCallSpec,
          CallSpec.toAbiSpec, CallSpec.fn2_void, CallSpec.a64]
        exact Entails.rfl
    · refine fnSpecAt_of_abiCallOk ?_
      apply AbiCallOk.of_exact_stack; intro rb0 _
      dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, bal72V4SpecFam, mkV4GprSpec,
        CallSig.c, CallSig.readArgs]
      rw [show RegLoc.gprs 2 = [RegLoc.x 0, RegLoc.x 1] from rfl]
      dsimp only [RegLoc.read, List.map, abiValToValExact, matchGprList]
      sym_open_inv as ⟨hEq, _⟩
      exact (hMiss hEq).elim
  exact arm64ExtSound_withCallFam h1 (sym := 1) (ccId := 2)
    (specFam := bal72V4SpecFam nodeBlock dqBuf valRep24 zeroVal treePtr t key)
    ins72_cc2
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 2 0 0 .sysv (by omega) (by omega))
    hBalFn

private theorem ins72_lower_liveVeneers {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (envCtx : Arm64EnvCtx) (newStack : Nat)
    (hMatch : isRbTryKeyExtract72ZeroAtom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ RbTryKeyExtract72ZeroLiveVeneersLoaded real pl)
    (hDefBal : pl.undefWeak balSym = false)
    (hEnvCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig)
        (sp : V4CallSpec SepProp),
      rbTryKeyExtract72Zero_ccTable.lookup cId = some c →
      callConvToCallSig? c (ins72StackOf newStack s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit (ins72SymAddr pl balSym (pl.atomAddr real.id) s)
        (V4CallSpec.toCallSpec sig sp)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr real.id) ctx envCtx
      (aapcs64CallConv 5 2 0 0 false) (64 + newStack) .sysv rbTryKeyExtract72Zero_l2 := by
  let idMap := rbTreeIdMap1 canonRbTryKeyExtract72ZeroId real.id
  let symMap := rbTreeBalanceSymMap balSym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded rbTryKeyExtract72ZeroCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_rbTryKeyExtract72Zero_match hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded rbTryKeyExtract72ZeroCanonAtom pl' :=
    Entails.trans hVenLive (ins72_pull_liveVeneers hMatch)
  let stackOf := ins72StackOf newStack
  have hStackLe : ∀ d ∈ rbTryKeyExtract72Zero_hints.callees, stackOf d.sym ≤ newStack := by
    intro d hd
    simp only [rbTryKeyExtract72Zero_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  have hLo := (rbTryKeyExtract72Zero_lowerSoundWith onExit pl' ctx envCtx
    newStack (fun d => stackOf d.sym) hCode' hVen' hStackLe
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      simp only [rbTryKeyExtract72Zero_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · refine ⟨rfl, ?_⟩
        have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym "_Znwm" false) 0 = pl.symAddr "_Znwm" := by
          change pl'.symAddr "_Znwm" + 0#64 = pl.symAddr "_Znwm"
          rw [BitVec.add_zero]
          simp [pl', pullPlacement0, symMap, rbTreeBalanceSymMap, rbTreeBalanceAfterInsertSym]
        simpa [ins72SymAddr, hSym] using hSpec
      · have hWeak : pl'.isUndefWeakTarget (.sym rbTreeBalanceAfterInsertSym true) = false := by
          simp [pl', pullPlacement0, symMap, rbTreeBalanceSymMap,
            LinkPlacement.isUndefWeakTarget, hDefBal]
        refine ⟨hWeak, ?_⟩
        have hSpec := hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
        have hSym : pl'.resolveTarget (.sym rbTreeBalanceAfterInsertSym true) 0 =
            pl.symAddr balSym := by
          change pl'.symAddr rbTreeBalanceAfterInsertSym + 0#64 = pl.symAddr balSym
          rw [BitVec.add_zero]
          simp [pl', pullPlacement0, symMap, rbTreeBalanceSymMap]
        change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym rbTreeBalanceAfterInsertSym true) 0)
          (V4CallSpec.toCallSpec sig spec)
        rw [hSym]
        simpa [ins72SymAddr] using hSpec)).forget
  have hEntryEq : pl'.atomAddr rbTryKeyExtract72ZeroCanonAtom.id = pl.atomAddr real.id := by
    change (pullPlacement0 pl idMap symMap).atomAddr canonRbTryKeyExtract72ZeroId = pl.atomAddr real.id
    simp only [pullPlacement0, idMap, rbTreeIdMap1, beq_self_eq_true, ↓reduceIte]
  simpa only [hEntryEq, ins72_cc_eq, ins72_frame_eq] using hLo

/-! ## 4. Inlined Unsigned Byte-Comparison Loops (`B6..B10` & `B14..B18`) -/

private theorem bv8_zext32_ult_iff (x y : BitVec 8) :
    BitVec.ult (x.zeroExtend 32) (y.zeroExtend 32) = decide (x < y) := by
  by_cases h : x < y
  · have hult : BitVec.ult (x.zeroExtend 32) (y.zeroExtend 32) = true := by
      simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (show x.toNat < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show y.toNat < 2 ^ 32 by omega)]
      exact decide_eq_true h
    simp [h, hult]
  · have hult : BitVec.ult (x.zeroExtend 32) (y.zeroExtend 32) = false := by
      simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (show x.toNat < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show y.toNat < 2 ^ 32 by omega)]
      exact decide_eq_false h
    simp [h, hult]

private theorem bv8_lt_of_zext32_ult {x y : BitVec 8}
    (h : BitVec.ult (x.zeroExtend 32) (y.zeroExtend 32) = true) : x < y := by
  rw [bv8_zext32_ult_iff] at h
  exact of_decide_eq_true h

private theorem bv8_not_lt_of_zext32_ult {x y : BitVec 8}
    (h : ¬ BitVec.ult (x.zeroExtend 32) (y.zeroExtend 32) = true) : ¬ x < y := by
  rw [bv8_zext32_ult_iff] at h
  exact of_decide_eq_false (Bool.eq_false_iff.mpr h)

private theorem bv8_trunc32_zext64 (x : BitVec 8) :
    BitVec.truncate 32 (x.zeroExtend 64) = x.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
    Nat.mod_eq_of_lt (show x.toNat < 2 ^ 32 by omega)]

private theorem bv8_lt_of_trunc32_zext64_ult {x y : BitVec 8}
    (h : BitVec.ult (BitVec.truncate 32 (x.zeroExtend 64))
      (BitVec.truncate 32 (y.zeroExtend 64)) = true) : x < y := by
  rw [bv8_trunc32_zext64, bv8_trunc32_zext64] at h
  exact bv8_lt_of_zext32_ult h

private theorem bv8_not_lt_of_trunc32_zext64_ult {x y : BitVec 8}
    (h : ¬ BitVec.ult (BitVec.truncate 32 (x.zeroExtend 64))
      (BitVec.truncate 32 (y.zeroExtend 64)) = true) : ¬ x < y := by
  rw [bv8_trunc32_zext64, bv8_trunc32_zext64] at h
  exact bv8_not_lt_of_zext32_ult h

private theorem bv8_eq_of_not_lt {x y : BitVec 8} (h1 : ¬ x < y) (h2 : ¬ y < x) : x = y := by
  apply BitVec.eq_of_toNat_eq
  have h1' : ¬ x.toNat < y.toNat := h1
  have h2' : ¬ y.toNat < x.toNat := h2
  omega

private theorem bv64_ofNat_sub_one {k : Nat} (hk : 0 < k) (hlt : k < 2 ^ 64) :
    BitVec.ofNat 64 k - 1#64 = BitVec.ofNat 64 (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  bv_omega

private theorem bv64_ofNat_eq_zero_iff {k : Nat} (hlt : k < 2 ^ 64) :
    BitVec.ofNat 64 k = 0#64 ↔ k = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
    exact this
  · intro h; subst h; rfl

private theorem bv64_add_ofNat_zero (p : BitVec 64) : p + BitVec.ofNat 64 0 = p := by
  bv_omega

private theorem bv64_add_ofNat_succ (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 i + 1#64 = p + BitVec.ofNat 64 (i + 1) := by
  bv_omega

private theorem bv64_rem_sub_one {len i : Nat} (hlen : len < 2 ^ 64) (hi : i + 1 < len) :
    BitVec.ofNat 64 (len - 1 - i) - 1#64 = BitVec.ofNat 64 (len - 1 - (i + 1)) := by
  have h1 : len - 1 - (i + 1) = len - 1 - i - 1 := by omega
  rw [h1]
  exact bv64_ofNat_sub_one (by omega) (by omega)

private theorem bv64_rem_beq_zero_iff {len i : Nat} (hlen : len < 2 ^ 64) (hi : i < len) :
    (BitVec.ofNat 64 (len - 1 - i) == 0#64) = true ↔ len ≤ i + 1 := by
  rw [beq_iff_eq, bv64_ofNat_eq_zero_iff (by omega)]
  omega

private theorem bv64_rem_bne_zero_iff {len i : Nat} (hlen : len < 2 ^ 64) (hi : i < len) :
    (BitVec.ofNat 64 (len - 1 - i) != 0#64) = true ↔ i + 1 < len := by
  rw [bne_iff_ne, Ne, bv64_ofNat_eq_zero_iff (by omega)]
  omega

private theorem wpBlockTerm_eq_args {A : V4Arch SepProp}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {P : SepProp} {blkId : BlockId} {args₁ args₂ : List Val}
    (hArgs : args₁ = args₂)
    (h : P ⊢ wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit blkId args₂) :
    P ⊢ wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit blkId args₁ := by
  subst hArgs; exact h

/-- Shared block `B10`: tests the 32-bit comparison flag `w18` (`0` → `B11`, `1` → `B2`). -/
private theorem ins72_b10
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {P : SepProp}
    {treePtr keyPtr curDataPtr curNode keyLen keyDataPtr keyLenM1 keyNonEmpty curLen : BitVec 64}
    (flag : Bool)
    (hLeft : flag = true →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
        ext cfg rbTryKeyExtract72Zero_l2 ab post tailPost onExit 2
        [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 curNode,
         .int .w64 keyLen, .int .w64 keyDataPtr,
         .int .w64 keyLenM1, .int .w64 keyNonEmpty])
    (hNotLeft : flag = false →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
        ext cfg rbTryKeyExtract72Zero_l2 ab post tailPost onExit 11
        [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 curDataPtr, .int .w64 curNode,
         .int .w64 keyLen, .int .w64 keyDataPtr,
         .int .w64 keyLenM1, .int .w64 keyNonEmpty, .int .w64 curLen]) :
    P ⊢ wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
      ext cfg rbTryKeyExtract72Zero_l2 ab post tailPost onExit 10
      [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 curDataPtr, .int .w64 curNode,
       .int .w64 keyLen, .int .w64 keyDataPtr,
       .int .w64 keyLenM1, .int .w64 keyNonEmpty, .int .w64 curLen,
       .int .w64 (BitVec.zeroExtend 64 (if flag then (1#32 : BitVec 32) else 0#32))] := by
  cases flag with
  | true =>
    prog_steps_block
    exact hLeft rfl
  | false =>
    prog_steps_block
    exact hNotLeft rfl

/-- Shared block `B18`: tests the 32-bit comparison flag `w16` (`0` → `B21`, `1` → `B19`). -/
private theorem ins72_b18
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {P : SepProp}
    {treePtr keyPtr curNode keyLen keyDataPtr keyLenM1 keyNonEmpty : BitVec 64}
    (flag : Bool)
    (hRight : flag = true →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
        ext cfg rbTryKeyExtract72Zero_l2 ab post tailPost onExit 19
        [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 curNode,
         .int .w64 keyLen, .int .w64 keyDataPtr,
         .int .w64 keyLenM1, .int .w64 keyNonEmpty])
    (hFound : flag = false →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
        ext cfg rbTryKeyExtract72Zero_l2 ab post tailPost onExit 21
        [.int .w64 curNode]) :
    P ⊢ wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
      ext cfg rbTryKeyExtract72Zero_l2 ab post tailPost onExit 18
      [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 curNode,
       .int .w64 keyLen, .int .w64 keyDataPtr,
       .int .w64 keyLenM1, .int .w64 keyNonEmpty,
       .int .w64 (BitVec.zeroExtend 64 (if flag then (1#32 : BitVec 32) else 0#32))] := by
  cases flag with
  | true =>
    prog_steps_block
    exact hRight rfl
  | false =>
    prog_steps_block
    exact hFound rfl

/-- First byte-comparison loop (`B6..B10`): compares `key` vs `curKey` (`lexLtBytes key curKey`),
    branching to `B2` when `lexLtBytes key curKey = true` and to `B11` when `false`. -/
private theorem ins72_cmp1_loop
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {dqKeyBuf dqBuf : Dfrac} {P Fk Fc : SepProp}
    {treePtr keyPtr curDataPtr curNode keyDataPtr keyLenM1 keyNonEmpty : BitVec 64}
    {key curKey : List (BitVec 8)}
    (hKeyLen : key.length < 2 ^ 64) (hCurLen : curKey.length < 2 ^ 64)
    (hPullK : P = ptsTo keyDataPtr dqKeyBuf key ∗ Fk)
    (hPullC : P = ptsTo curDataPtr dqBuf curKey ∗ Fc)
    (hLeft : lexLtBytes key curKey = true →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
        ext cfg rbTryKeyExtract72Zero_l2 ab post tailPost onExit 2
        [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 curNode,
         .int .w64 (BitVec.ofNat 64 key.length), .int .w64 keyDataPtr,
         .int .w64 keyLenM1, .int .w64 keyNonEmpty])
    (hNotLeft : lexLtBytes key curKey = false →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
        ext cfg rbTryKeyExtract72Zero_l2 ab post tailPost onExit 11
        [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 curDataPtr, .int .w64 curNode,
         .int .w64 (BitVec.ofNat 64 key.length), .int .w64 keyDataPtr,
         .int .w64 keyLenM1, .int .w64 keyNonEmpty,
         .int .w64 (BitVec.ofNat 64 curKey.length)]) :
    ∀ (rem i : Nat),
      i < key.length → i < curKey.length →
      rem = key.length - 1 - i →
      lexLtBytes (key.drop i) (curKey.drop i) = lexLtBytes key curKey →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
        ext cfg rbTryKeyExtract72Zero_l2 ab post tailPost onExit 6
        [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 curDataPtr, .int .w64 curNode,
         .int .w64 (BitVec.ofNat 64 key.length), .int .w64 keyDataPtr,
         .int .w64 keyLenM1, .int .w64 keyNonEmpty,
         .int .w64 (BitVec.ofNat 64 curKey.length),
         .int .w64 (keyDataPtr + BitVec.ofNat 64 i),
         .int .w64 (BitVec.ofNat 64 (curKey.length - 1 - i)),
         .int .w64 (BitVec.ofNat 64 (key.length - 1 - i)),
         .int .w64 (curDataPtr + BitVec.ofNat 64 i)] := by
  intro rem
  refine Nat.strongRecOn (motive := fun rem =>
    ∀ (i : Nat), i < key.length → i < curKey.length → rem = key.length - 1 - i →
      lexLtBytes (key.drop i) (curKey.drop i) = lexLtBytes key curKey →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
        ext cfg rbTryKeyExtract72Zero_l2 ab post tailPost onExit 6
        [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 curDataPtr, .int .w64 curNode,
         .int .w64 (BitVec.ofNat 64 key.length), .int .w64 keyDataPtr,
         .int .w64 keyLenM1, .int .w64 keyNonEmpty,
         .int .w64 (BitVec.ofNat 64 curKey.length),
         .int .w64 (keyDataPtr + BitVec.ofNat 64 i),
         .int .w64 (BitVec.ofNat 64 (curKey.length - 1 - i)),
         .int .w64 (BitVec.ofNat 64 (key.length - 1 - i)),
         .int .w64 (curDataPtr + BitVec.ofNat 64 i)]) rem fun rem ih i hiK hiC hRem hInv => ?_
  prog_enter
  prog_pure_n 2
  refine wpOps_load_slice_u8_pulled_erased (A := progArch arm64V4Arch .erased ins72Prog ext cfg onExit)
    hPullK rfl hiK ?_
  prog_pure_n 3
  refine wpOps_load_slice_u8_pulled_erased (A := progArch arm64V4Arch .erased ins72Prog ext cfg onExit)
    hPullC rfl hiC ?_
  prog_steps_block
  split
  · rename_i hLt
    exact hLeft (by rw [← hInv]; exact lexLtBytes_drop_lt hiK hiC (bv8_lt_of_zext32_ult hLt))
  · rename_i hNotLt
    prog_steps_block
    split
    · rename_i hGt
      exact hNotLeft (by rw [← hInv]; exact lexLtBytes_drop_gt hiK hiC (bv8_lt_of_trunc32_zext64_ult hGt))
    · rename_i hNotGt
      have hEqByte : key[i] = curKey[i] :=
        bv8_eq_of_not_lt (bv8_not_lt_of_zext32_ult hNotLt) (bv8_not_lt_of_trunc32_zext64_ult hNotGt)
      have hInv' : lexLtBytes (key.drop (i + 1)) (curKey.drop (i + 1)) = lexLtBytes key curKey := by
        rw [← hInv, lexLtBytes_drop_eq hiK hiC hEqByte]
      prog_steps_block
      by_cases hMoreK : i + 1 < key.length
      · have hKz : (BitVec.ofNat 64 (key.length - 1 - i) == 0#64) = false :=
          Bool.eq_false_iff.mpr fun h => absurd ((bv64_rem_beq_zero_iff hKeyLen hiK).mp h) (by omega)
        prog_branch_false by exact hKz
        prog_steps_block
        by_cases hMoreC : i + 1 < curKey.length
        · have hCnz : (BitVec.ofNat 64 (curKey.length - 1 - i) != 0#64) = true :=
            (bv64_rem_bne_zero_iff hCurLen hiC).mpr hMoreC
          prog_branch_true by exact hCnz
          refine wpBlockTerm_eq_args (by
            simp only [bv64_add_ofNat_succ, bv64_rem_sub_one hCurLen hMoreC,
              bv64_rem_sub_one hKeyLen hMoreK]; rfl) ?_
          exact ih (key.length - 1 - (i + 1)) (by omega) (i + 1) hMoreK hMoreC rfl hInv'
        · have hCz : (BitVec.ofNat 64 (curKey.length - 1 - i) == 0#64) = true :=
            (bv64_rem_beq_zero_iff hCurLen hiC).mpr (by omega)
          have hCnzF : (BitVec.ofNat 64 (curKey.length - 1 - i) != 0#64) = false :=
            Bool.eq_false_iff.mpr fun h => hMoreC ((bv64_rem_bne_zero_iff hCurLen hiC).mp h)
          prog_branch_false by exact hCnzF
          refine wpBlockTerm_eq_args (by simp only [hCz, ↓reduceIte]; rfl) ?_
          exact ins72_b10 false (fun h => absurd h (by decide))
            (fun _ => hNotLeft (by rw [← hInv', lexLtBytes_drop_right_done (by omega)]))
      · have hKz : (BitVec.ofNat 64 (key.length - 1 - i) == 0#64) = true :=
          (bv64_rem_beq_zero_iff hKeyLen hiK).mpr (by omega)
        prog_branch_true by exact hKz
        have hDone : lexLtBytes key curKey = decide (i + 1 < curKey.length) := by
          rw [← hInv', lexLtBytes_drop_left_done (by omega)]
        by_cases hMoreC : i + 1 < curKey.length
        · have hCz : (BitVec.ofNat 64 (curKey.length - 1 - i) == 0#64) = false :=
            Bool.eq_false_iff.mpr fun h => absurd ((bv64_rem_beq_zero_iff hCurLen hiC).mp h) (by omega)
          refine wpBlockTerm_eq_args (by simp only [hCz, Bool.false_eq_true, ↓reduceIte]; rfl) ?_
          exact ins72_b10 true (fun _ => hLeft (by rw [hDone]; exact decide_eq_true hMoreC))
            (fun h => absurd h (by decide))
        · have hCz : (BitVec.ofNat 64 (curKey.length - 1 - i) == 0#64) = true :=
            (bv64_rem_beq_zero_iff hCurLen hiC).mpr (by omega)
          refine wpBlockTerm_eq_args (by simp only [hCz, ↓reduceIte]; rfl) ?_
          exact ins72_b10 false (fun h => absurd h (by decide))
            (fun _ => hNotLeft (by rw [hDone]; exact decide_eq_false hMoreC))

/-- Second byte-comparison loop (`B14..B18`): compares `curKey` vs `key` (`lexLtBytes curKey key`),
    branching to `B19` when `lexLtBytes curKey key = true` and to `B21` when `false`. -/
private theorem ins72_cmp2_loop
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {dqKeyBuf dqBuf : Dfrac} {P Fk Fc : SepProp}
    {treePtr keyPtr curDataPtr curNode keyDataPtr keyLenM1 keyNonEmpty : BitVec 64}
    {key curKey : List (BitVec 8)}
    (hKeyLen : key.length < 2 ^ 64) (hCurLen : curKey.length < 2 ^ 64)
    (hPullK : P = ptsTo keyDataPtr dqKeyBuf key ∗ Fk)
    (hPullC : P = ptsTo curDataPtr dqBuf curKey ∗ Fc)
    (hRight : lexLtBytes curKey key = true →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
        ext cfg rbTryKeyExtract72Zero_l2 ab post tailPost onExit 19
        [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 curNode,
         .int .w64 (BitVec.ofNat 64 key.length), .int .w64 keyDataPtr,
         .int .w64 keyLenM1, .int .w64 keyNonEmpty])
    (hFound : lexLtBytes curKey key = false →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
        ext cfg rbTryKeyExtract72Zero_l2 ab post tailPost onExit 21
        [.int .w64 curNode]) :
    ∀ (rem i : Nat),
      i < curKey.length → i < key.length →
      rem = curKey.length - 1 - i →
      lexLtBytes (curKey.drop i) (key.drop i) = lexLtBytes curKey key →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
        ext cfg rbTryKeyExtract72Zero_l2 ab post tailPost onExit 14
        [.int .w64 treePtr, .int .w64 keyPtr,
         .int .w64 (curDataPtr + BitVec.ofNat 64 i), .int .w64 curNode,
         .int .w64 (BitVec.ofNat 64 key.length), .int .w64 keyDataPtr,
         .int .w64 keyLenM1, .int .w64 keyNonEmpty,
         .int .w64 (BitVec.ofNat 64 (curKey.length - 1 - i)),
         .int .w64 (BitVec.ofNat 64 (key.length - 1 - i)),
         .int .w64 (keyDataPtr + BitVec.ofNat 64 i)] := by
  intro rem
  refine Nat.strongRecOn (motive := fun rem =>
    ∀ (i : Nat), i < curKey.length → i < key.length → rem = curKey.length - 1 - i →
      lexLtBytes (curKey.drop i) (key.drop i) = lexLtBytes curKey key →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
        ext cfg rbTryKeyExtract72Zero_l2 ab post tailPost onExit 14
        [.int .w64 treePtr, .int .w64 keyPtr,
         .int .w64 (curDataPtr + BitVec.ofNat 64 i), .int .w64 curNode,
         .int .w64 (BitVec.ofNat 64 key.length), .int .w64 keyDataPtr,
         .int .w64 keyLenM1, .int .w64 keyNonEmpty,
         .int .w64 (BitVec.ofNat 64 (curKey.length - 1 - i)),
         .int .w64 (BitVec.ofNat 64 (key.length - 1 - i)),
         .int .w64 (keyDataPtr + BitVec.ofNat 64 i)]) rem fun rem ih i hiC hiK hRem hInv => ?_
  prog_enter
  prog_pure_n 2
  refine wpOps_load_slice_u8_pulled_erased (A := progArch arm64V4Arch .erased ins72Prog ext cfg onExit)
    hPullC rfl hiC ?_
  prog_pure_n 3
  refine wpOps_load_slice_u8_pulled_erased (A := progArch arm64V4Arch .erased ins72Prog ext cfg onExit)
    hPullK rfl hiK ?_
  prog_steps_block
  split
  · rename_i hLt
    exact hRight (by rw [← hInv]; exact lexLtBytes_drop_lt hiC hiK (bv8_lt_of_zext32_ult hLt))
  · rename_i hNotLt
    prog_steps_block
    split
    · rename_i hGt
      exact hFound (by rw [← hInv]; exact lexLtBytes_drop_gt hiC hiK (bv8_lt_of_trunc32_zext64_ult hGt))
    · rename_i hNotGt
      have hEqByte : curKey[i] = key[i] :=
        bv8_eq_of_not_lt (bv8_not_lt_of_zext32_ult hNotLt) (bv8_not_lt_of_trunc32_zext64_ult hNotGt)
      have hInv' : lexLtBytes (curKey.drop (i + 1)) (key.drop (i + 1)) = lexLtBytes curKey key := by
        rw [← hInv, lexLtBytes_drop_eq hiC hiK hEqByte]
      prog_steps_block
      by_cases hMoreC : i + 1 < curKey.length
      · have hCz : (BitVec.ofNat 64 (curKey.length - 1 - i) == 0#64) = false :=
          Bool.eq_false_iff.mpr fun h => absurd ((bv64_rem_beq_zero_iff hCurLen hiC).mp h) (by omega)
        prog_branch_false by exact hCz
        prog_steps_block
        by_cases hMoreK : i + 1 < key.length
        · have hKnz : (BitVec.ofNat 64 (key.length - 1 - i) != 0#64) = true :=
            (bv64_rem_bne_zero_iff hKeyLen hiK).mpr hMoreK
          prog_branch_true by exact hKnz
          refine wpBlockTerm_eq_args (by
            simp only [bv64_add_ofNat_succ, bv64_rem_sub_one hCurLen hMoreC,
              bv64_rem_sub_one hKeyLen hMoreK]; rfl) ?_
          exact ih (curKey.length - 1 - (i + 1)) (by omega) (i + 1) hMoreC hMoreK rfl hInv'
        · have hKz : (BitVec.ofNat 64 (key.length - 1 - i) == 0#64) = true :=
            (bv64_rem_beq_zero_iff hKeyLen hiK).mpr (by omega)
          have hKnzF : (BitVec.ofNat 64 (key.length - 1 - i) != 0#64) = false :=
            Bool.eq_false_iff.mpr fun h => hMoreK ((bv64_rem_bne_zero_iff hKeyLen hiK).mp h)
          prog_branch_false by exact hKnzF
          refine wpBlockTerm_eq_args (by simp only [hKz, ↓reduceIte]; rfl) ?_
          exact ins72_b18 false (fun h => absurd h (by decide))
            (fun _ => hFound (by rw [← hInv', lexLtBytes_drop_right_done (by omega)]))
      · have hCz : (BitVec.ofNat 64 (curKey.length - 1 - i) == 0#64) = true :=
          (bv64_rem_beq_zero_iff hCurLen hiC).mpr (by omega)
        prog_branch_true by exact hCz
        have hDone : lexLtBytes curKey key = decide (i + 1 < key.length) := by
          rw [← hInv', lexLtBytes_drop_left_done (by omega)]
        by_cases hMoreK : i + 1 < key.length
        · have hKz : (BitVec.ofNat 64 (key.length - 1 - i) == 0#64) = false :=
            Bool.eq_false_iff.mpr fun h => absurd ((bv64_rem_beq_zero_iff hKeyLen hiK).mp h) (by omega)
          refine wpBlockTerm_eq_args (by simp only [hKz, Bool.false_eq_true, ↓reduceIte]; rfl) ?_
          exact ins72_b18 true (fun _ => hRight (by rw [hDone]; exact decide_eq_true hMoreK))
            (fun h => absurd h (by decide))
        · have hKz : (BitVec.ofNat 64 (key.length - 1 - i) == 0#64) = true :=
            (bv64_rem_beq_zero_iff hKeyLen hiK).mpr (by omega)
          refine wpBlockTerm_eq_args (by simp only [hKz, ↓reduceIte]; rfl) ?_
          exact ins72_b18 false (fun h => absurd h (by decide))
            (fun _ => hFound (by rw [hDone]; exact decide_eq_false hMoreK))

/-! ## 5. Insertion Tail (`B21`, `B23..B26`), Tree Search (`B3`), & Top-Level `MidProg` Proof -/

private def rbZipperSlot {α : Type} (endNode : BitVec 64) : List (RbPtrStep α) → BitVec 64
  | [] => endNode
  | .left p _ _ _ :: _ => p
  | .right p _ _ _ :: _ => p + 8#64

private theorem rbZipperSlot_eq_par_of_allLeft {α : Type} (endNode : BitVec 64) :
    ∀ (zctx : List (RbPtrStep α)),
      RbZipperAllLeft zctx →
      rbZipperSlot endNode zctx = rbZipperPar endNode zctx
  | [], _ => rfl
  | .left _ _ _ _ :: _, _ => rfl
  | .right _ _ _ _ :: _, h => absurd h (by simp [RbZipperAllLeft])

private theorem rbZipper_focus_slot {α : Type} (pay : BitVec 64 → α → SepProp)
    (endNode : BitVec 64) (kv : α) :
    ∀ (zctx : List (RbPtrStep α)),
      (ptsTo endNode .full (leBytes64 (rbPlugZipper zctx .empty).rootPtr) ∗
       RbPtrZipperOwn pay endNode 0#64 zctx) ⊢
        ptsTo (rbZipperSlot endNode zctx) .full (leBytes64 0#64) ∗
        (∀ₛ pNew : BitVec 64,
          ptsTo (rbZipperSlot endNode zctx) .full (leBytes64 pNew) -∗
            ptsTo endNode .full
              (leBytes64 (rbPlugZipper zctx (.node pNew false kv .empty .empty)).rootPtr) ∗
            RbPtrZipperOwn pay endNode pNew zctx)
  | [] => by
    dsimp only [rbZipperSlot, rbPlugZipper, RbPtrTree.rootPtr, RbPtrZipperOwn]
    ipm enter as [hEnd, hEmp]
    ipm goal split left [hEnd]
    · ipm goal exact hEnd
    · ipm intro pure pNew, hEnd'
      ipm frame!
  | .left p b d r :: rest => by
    have hroot : ∀ h : BitVec 64,
        (rbPlugZipper (.left p b d r :: rest) (.node h false kv .empty .empty)).rootPtr =
        (rbPlugZipper (.left p b d r :: rest) .empty).rootPtr := fun h => by
      rw [rbPlugZipper_rootPtr, rbPlugZipper_rootPtr]
      exact rbZipperRootPtr_cons_eq h 0#64 (.left p b d r) rest
    dsimp only [rbZipperSlot, RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrStep.nodePtr]
    ipm enter as [hEnd, [[[hL, hFrest], hR], hRest]]
    ipm goal split left [hL]
    · ipm goal exact hL
    · ipm intro pure pNew, hL'
      rw [hroot pNew]
      ipm frame!
  | .right p b d l :: rest => by
    have hroot : ∀ h : BitVec 64,
        (rbPlugZipper (.right p b d l :: rest) (.node h false kv .empty .empty)).rootPtr =
        (rbPlugZipper (.right p b d l :: rest) .empty).rootPtr := fun h => by
      rw [rbPlugZipper_rootPtr, rbPlugZipper_rootPtr]
      exact rbZipperRootPtr_cons_eq h 0#64 (.right p b d l) rest
    dsimp only [rbZipperSlot, RbPtrZipperOwn, RbPtrStepOwn, RbNodeFieldsOwn, RbPtrStep.nodePtr]
    ipm enter as [hEnd, [[[hL, [hR, hFrest]], hLeft], hRest]]
    ipm goal split left [hR]
    · ipm goal exact hR
    · ipm intro pure pNew, hR'
      rw [hroot pNew]
      ipm frame!

private def ins72Post {V : Type}
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (valRep24 : BitVec 64 → V → SepProp) (zeroVal : V)
    (allocPre allocPost : SepProp)
    (dqPtr dqKey dqBuf dqKeyBuf : Dfrac)
    (treePtr keyPtrPtr keyPtr keyDataPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × V)) (key : List (BitVec 8)) : List Val → SepProp
  | [.int .w64 r0, .int .w64 r1] =>
    ptsToU64 keyPtrPtr dqPtr keyPtr ∗
    CxxSliceHdrAt keyPtr dqKey keyDataPtr key.length ∗
    match rbLookupKey key t.toEntries with
    | some (existingPtr, _) =>
        ⌜r0 = existingPtr ∧ r1 = 0#64⌝ ∗
        CxxRbPtrTreeAt (rbNodePay72 nodeBlock dqBuf valRep24) treePtr t ∗
        ptsTo keyDataPtr dqKeyBuf key ∗
        allocPre
    | none =>
        ∃ₛ newTree : RbPtrTree (List (BitVec 8) × V),
          ⌜r1 = 1#64 ∧ r0 ≠ 0#64 ∧ r0.toNat % 8 = 0 ∧ r0.toNat + 72 ≤ 2 ^ 64 ∧
            RbPtrTreeSorted newTree ∧
            newTree.size = t.size + 1 ∧
            rbLookupKey key newTree.toEntries = some (r0, zeroVal) ∧
            (∀ q, q ≠ key → rbLookupKey q newTree.toEntries = rbLookupKey q t.toEntries)⌝ ∗
          CxxRbPtrTreeAt (rbNodePay72 nodeBlock dqBuf valRep24) treePtr newTree ∗
          allocPost
  | _ => ⌜False⌝

/-- Existing-key exit (`B21 → B26 → ret [existingPtr, 0]`). -/
private theorem ins72_hit_b21 {V : Type}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {nodeBlock : BitVec 64 → Nat → SepProp}
    {valRep24 : BitVec 64 → V → SepProp} {zeroVal : V}
    {allocPre allocPost : SepProp}
    {dqPtr dqKey dqBuf dqKeyBuf : Dfrac}
    {treePtr keyPtrPtr keyPtr keyDataPtr existingPtr : BitVec 64}
    {existingVal : V}
    {t : RbPtrTree (List (BitVec 8) × V)} {key : List (BitVec 8)}
    (hFind : rbLookupKey key t.toEntries = some (existingPtr, existingVal)) :
    (CxxRbPtrTreeAt (rbNodePay72 nodeBlock dqBuf valRep24) treePtr t ∗
      ptsToU64 keyPtrPtr dqPtr keyPtr ∗
      CxxSliceHdrAt keyPtr dqKey keyDataPtr key.length ∗
      ptsTo keyDataPtr dqKeyBuf key ∗
      allocPre) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
        ext cfg rbTryKeyExtract72Zero_l2 ab
        (ins72Post nodeBlock valRep24 zeroVal allocPre allocPost
          dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key)
        (ins72Post nodeBlock valRep24 zeroVal allocPre allocPost
          dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key)
        onExit 21 [.int .w64 existingPtr] := by
  prog_steps_block
  prog_steps_block
  dsimp only [ins72Post]
  rw [hFind]
  ipm enter as [hTree, hPtr, hHdr, hBuf, hAlloc]
  ipm goal split left [hPtr]; · ipm goal exact hPtr
  ipm goal split left [hHdr]; · ipm goal exact hHdr
  ipm goal split; · ipm goal pure; exact ⟨rfl, rfl⟩
  ipm frame!

/-- Post-link rebalance and size-increment tail (`B25 → B26 → ret [pNew, 1]`). -/
private theorem ins72_finish_b25 {V : Type}
    {pl : LinkPlacement} {balSym : String} {entry : BitVec 64}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {nodeBlock : BitVec 64 → Nat → SepProp}
    {valRep24 : BitVec 64 → V → SepProp} {zeroVal : V}
    {allocPre allocPost : SepProp}
    {dqPtr dqKey dqBuf dqKeyBuf : Dfrac}
    {treePtr keyPtrPtr keyPtr keyDataPtr pNew : BitVec 64}
    {t : RbPtrTree (List (BitVec 8) × V)} {key : List (BitVec 8)}
    {zctx : List (RbPtrStep (List (BitVec 8) × V))}
    (hTreeEq : t = rbPlugZipper zctx .empty)
    (hSort : RbPtrTreeSorted t)
    (hBnd : RbZipperBounds zctx key)
    (hMiss : rbLookupKey key t.toEntries = none)
    (hTreePtr : treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧
      treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64)
    (hSzLt : t.size + 1 < 2 ^ 64)
    (hEndWf : RbEndNodeWf (treePtr + 8#64))
    (hZCwf : RbZipperColorWf zctx)
    (hZBh : RbZipperBh zctx 0)
    (hAllNe : (rbInsertAtZipper zctx pNew false (key, zeroVal)).AllPtrsNe (treePtr + 8#64))
    (hNewMeta : pNew ≠ 0#64 ∧ pNew.toNat % 8 = 0 ∧ pNew.toNat + 72 ≤ 2 ^ 64) :
    let pay := rbNodePay72 nodeBlock dqBuf valRep24
    let refTree := rbInsertAtZipper zctx pNew false (key, zeroVal)
    let ext := ins72Ext pl balSym entry nodeBlock dqBuf valRep24 zeroVal allocPre allocPost
      treePtr t key
    (ptsTo treePtr .full (leBytes64 (refTree.leftmostPtr (treePtr + 8#64))) ∗
      ptsTo (treePtr + 8#64) .full (leBytes64 refTree.rootPtr) ∗
      ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
      RbPtrZipperOwn pay (treePtr + 8#64) pNew zctx ∗
      ptsTo pNew .full (leBytes64 0#64) ∗
      ptsTo (pNew + 8#64) .full (leBytes64 0#64) ∗
      ptsTo (pNew + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
      ptsToUninit (pNew + 24#64) 1 ∗
      RbNodePay pay pNew (key, zeroVal) ∗
      ptsToU64 keyPtrPtr dqPtr keyPtr ∗
      CxxSliceHdrAt keyPtr dqKey keyDataPtr key.length ∗
      allocPost) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
        ext cfg rbTryKeyExtract72Zero_l2 ab
        (ins72Post nodeBlock valRep24 zeroVal allocPre allocPost
          dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key)
        (ins72Post nodeBlock valRep24 zeroVal allocPre allocPost
          dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key)
        onExit 25 [.int .w64 treePtr, .int .w64 pNew] := by
  intro pay refTree ext
  have hRefSz : refTree.size = t.size + 1 := by
    rw [hTreeEq]; exact rbInsertAtZipper_size zctx pNew false (key, zeroVal)
  prog_steps_block
  change (ptsTo treePtr .full (leBytes64 (refTree.leftmostPtr (treePtr + 8#64))) ∗
      ptsTo (treePtr + 8#64) .full (leBytes64 (rbPlugZipper zctx (.node pNew false (key, zeroVal) .empty .empty)).rootPtr) ∗
      ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
      RbPtrZipperOwn (rbNodePay72 nodeBlock dqBuf valRep24) (treePtr + 8#64) pNew zctx ∗
      ptsTo pNew .full (leBytes64 0#64) ∗
      ptsTo (pNew + 8#64) .full (leBytes64 0#64) ∗
      ptsTo (pNew + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
      ptsToUninit (pNew + 24#64) 1 ∗
      RbNodePay (rbNodePay72 nodeBlock dqBuf valRep24) pNew (key, zeroVal) ∗
      ptsToU64 keyPtrPtr dqPtr keyPtr ∗
      CxxSliceHdrAt keyPtr dqKey keyDataPtr key.length ∗
      allocPost) ⊢ _
  prog_ext_call! (Arm64EnvCtx.withCallFam_self _ 1 2 _ (pNew, zctx)) => _
  prog_steps_block
  prog_steps_block
  dsimp only [ins72Post]
  rw [hMiss]
  have hSzBv : BitVec.ofNat 64 t.size + 1#64 = BitVec.ofNat 64 refTree.size := by
    rw [hRefSz, ← BitVec.ofNat_add]
  rw [hSzBv]
  dsimp only [Val.encodeLE, Val.as64]
  ipm enter as [hSz, hBal, hBeg, hPtr, hHdr, hAllocPost]
  have hJoin := cxxRbPtrTreeAt_of_rbBalPost pay treePtr refTree hTreePtr (hRefSz ▸ hSzLt)
  ipm have ⟨pure newTree, [pure hEntEq, hNewTree]⟩ consuming [hBeg, hSz, hBal] by hJoin
  ipm goal split left [hPtr]; · ipm goal exact hPtr
  ipm goal split left [hHdr]; · ipm goal exact hHdr
  ipm goal exists newTree
  ipm goal split
  · ipm goal pure
    have hSortEmpty : RbEntriesSorted (rbPlugZipper zctx .empty).toEntries := hTreeEq ▸ hSort
    have hRefSort : RbEntriesSorted refTree.toEntries := rbInsertAtZipper_sorted hSortEmpty hBnd
    refine ⟨rfl, hNewMeta.1, hNewMeta.2.1, hNewMeta.2.2,
      rbPtrTreeSorted_of_toEntries_eq hEntEq hRefSort,
      (size_of_toEntries_eq hEntEq).trans hRefSz,
      (rbLookupKey_of_toEntries_eq key hEntEq).trans (rbInsertAtZipper_lookup_self hSortEmpty hBnd),
      fun q hq => ?_⟩
    rw [rbLookupKey_of_toEntries_eq q hEntEq,
      rbInsertAtZipper_lookup_ne zctx pNew false key q zeroVal (Ne.symm hq), ← hTreeEq]
  · ipm frame!

/-- Node allocation, 72-byte initialization, linking, and `__begin_node_` update (`B23 → B24/B25`). -/
private theorem ins72_insert_b23 {V : Type}
    {pl : LinkPlacement} {balSym : String} {entry : BitVec 64}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {nodeBlock : BitVec 64 → Nat → SepProp}
    {valRep24 : BitVec 64 → V → SepProp} {zeroVal : V}
    (hzero : ∀ p : BitVec 64, p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64 ∗
        ptsToU64 (p + 16#64) .full 0#64) ⊢ valRep24 p zeroVal)
    {allocPre allocPost : SepProp}
    {dqPtr dqKey dqBuf dqKeyBuf : Dfrac}
    {treePtr keyPtrPtr keyPtr keyDataPtr : BitVec 64}
    {t : RbPtrTree (List (BitVec 8) × V)} {key : List (BitVec 8)}
    {zctx : List (RbPtrStep (List (BitVec 8) × V))} {bhSub : Nat}
    (hTreeEq : t = rbPlugZipper zctx .empty)
    (hSort : RbPtrTreeSorted t)
    (hBnd : RbZipperBounds zctx key)
    (hFocus : RbZipperFocusInv zctx .empty bhSub)
    (hTreePtr : treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧
      treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64)
    (hSzLt : t.size + 1 < 2 ^ 64)
    (hEndWf : RbEndNodeWf (treePtr + 8#64))
    (hAllNeT : t.AllPtrsNe (treePtr + 8#64))
    (hKeyDataWrap : keyDataPtr.toNat + key.length ≤ 2 ^ 64)
    (hFracEq : dqKeyBuf = dqBuf) :
    let pay := rbNodePay72 nodeBlock dqBuf valRep24
    let ext := ins72Ext pl balSym entry nodeBlock dqBuf valRep24 zeroVal allocPre allocPost
      treePtr t key
    (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
      ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
      ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
      RbPtrZipperOwn pay (treePtr + 8#64) 0#64 zctx ∗
      ptsToU64 keyPtrPtr dqPtr keyPtr ∗
      CxxSliceHdrAt keyPtr dqKey keyDataPtr key.length ∗
      ptsTo keyDataPtr dqKeyBuf key ∗
      allocPre) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
        ext cfg rbTryKeyExtract72Zero_l2 ab
        (ins72Post nodeBlock valRep24 zeroVal allocPre allocPost
          dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key)
        (ins72Post nodeBlock valRep24 zeroVal allocPre allocPost
          dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key)
        onExit 23
        [.int .w64 treePtr, .int .w64 keyPtr,
         .int .w64 (rbZipperSlot (treePtr + 8#64) zctx),
         .int .w64 (rbZipperPar (treePtr + 8#64) zctx)] := by
  intro pay ext
  have hMiss : rbLookupKey key t.toEntries = none := by
    rw [hTreeEq]
    exact rbPlugZipper_empty_lookup (hTreeEq ▸ hSort) hBnd
  obtain ⟨hZCwf, hZBh⟩ := rbZipperFocusInv_empty hFocus
  prog_steps_block
  prog_ext_call! (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_self _ 0 1 _)) => pNew
  ipm enter as [[pure hNewMeta, hUninit, hBlk, hAllocPost], hBeg, hRoot, hSz, hZip, hPtr, hHdr, hBuf]
  rcases hNewMeta with ⟨hpNe, hpMod8, hpWrap⟩
  ipm have [hU0, hU16, hU24, hU25, hU32, hU48, hU56] consuming hUninit by
    (Entails.of_eq (ptsToUninit_split_node72 pNew))
  unfold CxxSliceHdrAt
  ipm have [pure hKeyHdrPure, hKeyD, hKeyL] from hyp hHdr
  rcases hKeyHdrPure with ⟨hKeyPtrWrap, hKeyLenLt⟩
  ipm have hKeyQ consuming [hKeyD, hKeyL] by
    (Entails.of_eq (ptsTo_pair64_eq_u128 keyPtr dqKey keyDataPtr (BitVec.ofNat 64 key.length)))
  have hSlotFocus : (ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
      RbPtrZipperOwn pay (treePtr + 8#64) 0#64 zctx) ⊢
      ptsTo (rbZipperSlot (treePtr + 8#64) zctx) .full (leBytes64 0#64) ∗
      (∀ₛ pNew : BitVec 64,
        ptsTo (rbZipperSlot (treePtr + 8#64) zctx) .full (leBytes64 pNew) -∗
          ptsTo (treePtr + 8#64) .full
            (leBytes64 (rbPlugZipper zctx (.node pNew false (key, zeroVal) .empty .empty)).rootPtr) ∗
          RbPtrZipperOwn pay (treePtr + 8#64) pNew zctx) := by
    rw [hTreeEq]
    exact rbZipper_focus_slot pay (treePtr + 8#64) (key, zeroVal) zctx
  ipm have [hSlot, hSlotWand] consuming [hRoot, hZip] by hSlotFocus
  ipm exit
  prog_steps_block
  -- Split written 16-byte regions back into 8-byte words and restore `CxxSliceHdrAt keyPtr`.
  have hZero56 : ptsTo (pNew + 56#64) .full (leBytes128 0#128) =
      (ptsToU64 (pNew + 56#64) .full 0#64 ∗ ptsToU64 (pNew + 64#64) .full 0#64) := by
    have h := ptsTo_encodeLE_w128_zero_eq_pair64 (pNew + 56#64) .full
    have ha : (pNew + 56#64) + 8#64 = pNew + 64#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha] at h
    exact h
  have hKey32 : ptsTo (pNew + 32#64) .full
      (leBytes128 (u128OfPair64 keyDataPtr (BitVec.ofNat 64 key.length))) =
      (ptsTo (pNew + 32#64) .full (leBytes64 keyDataPtr) ∗
       ptsTo (pNew + 40#64) .full (leBytes64 (BitVec.ofNat 64 key.length))) := by
    have h := ptsTo_encodeLE_w128_eq_pair64 (pNew + 32#64) .full keyDataPtr
      (BitVec.ofNat 64 key.length)
    have ha : (pNew + 32#64) + 8#64 = pNew + 40#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha] at h
    exact h
  have hZero0 : ptsTo pNew .full (leBytes128 0#128) =
      (ptsTo pNew .full (leBytes64 0#64) ∗ ptsTo (pNew + 8#64) .full (leBytes64 0#64)) :=
    ptsTo_encodeLE_w128_zero_eq_pair64 pNew .full
  have hKeyRestore : ptsToU128 keyPtr dqKey (u128OfPair64 keyDataPtr (BitVec.ofNat 64 key.length)) ⊢
      CxxSliceHdrAt keyPtr dqKey keyDataPtr key.length := by
    rw [← ptsTo_pair64_eq_u128]
    unfold CxxSliceHdrAt
    exact pure_sepConj_intro_left ⟨hKeyPtrWrap, hKeyLenLt⟩ Entails.rfl
  have hPackPay :
      (ptsToUninit (pNew + 25#64) 7 ∗
       ptsTo (pNew + 32#64) .full (leBytes64 keyDataPtr) ∗
       ptsTo (pNew + 40#64) .full (leBytes64 (BitVec.ofNat 64 key.length)) ∗
       ptsTo keyDataPtr dqKeyBuf key ∗
       ptsTo (pNew + 48#64) .full (leBytes64 0#64) ∗
       ptsToU64 (pNew + 56#64) .full 0#64 ∗
       ptsToU64 (pNew + 64#64) .full 0#64 ∗
       nodeBlock pNew 72) ⊢
      RbNodePay pay pNew (key, zeroVal) := by
    have hpNodeWf : RbNodeAddrWf pNew := ⟨hpNe, hpMod8, by dsimp only [NODE_HEADER_SIZE]; omega⟩
    have hp32Nat : (pNew + 32#64).toNat = pNew.toNat + 32 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      dsimp only [W.bits]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hp48Nat : (pNew + 48#64).toNat = pNew.toNat + 48 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      dsimp only [W.bits]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hp32Wrap : (pNew + 32#64).toNat + 16 ≤ 2 ^ 64 := by omega
    have hp48Ne : pNew + 48#64 ≠ 0#64 := by
      intro h
      have hnat := congrArg BitVec.toNat h
      rw [hp48Nat] at hnat
      simp only [BitVec.toNat_ofNat] at hnat
      dsimp only [W.bits] at hnat
      omega
    have hp48Mod8 : (pNew + 48#64).toNat % 8 = 0 := by omega
    have hp48Wrap : (pNew + 48#64).toNat + 24 ≤ 2 ^ 64 := by omega
    have ha40 : (pNew + 32#64) + 8#64 = pNew + 40#64 := by rw [BitVec.add_assoc]; rfl
    have ha48 : (pNew + 32#64) + 16#64 = pNew + 48#64 := by rw [BitVec.add_assoc]; rfl
    have ha56 : (pNew + 48#64) + 8#64 = pNew + 56#64 := by rw [BitVec.add_assoc]; rfl
    have ha64 : (pNew + 48#64) + 16#64 = pNew + 64#64 := by rw [BitVec.add_assoc]; rfl
    have hVal : (ptsTo (pNew + 48#64) .full (leBytes64 0#64) ∗
        ptsToU64 (pNew + 56#64) .full 0#64 ∗ ptsToU64 (pNew + 64#64) .full 0#64) ⊢
        valRep24 ((pNew + 32#64) + 16#64) zeroVal := by
      rw [ha48]
      have hz := hzero (pNew + 48#64) hp48Ne hp48Mod8 hp48Wrap
      rwa [ha56, ha64] at hz
    subst hFracEq
    dsimp only [RbNodePay, pay, rbNodePay72, rbNodePayWithPad, rbSlice72ValPay, CxxByteSliceRefAt,
      CxxSliceHdrAt]
    ipm enter as [h25, h32, h40, hKb, h48, h56, h64, hBk]
    ipm goal split; · ipm goal pure; exact hpNodeWf
    ipm goal split; · ipm goal pure; exact hpWrap
    ipm goal split left [h25]; · ipm goal exact h25
    ipm goal split right [hBk]
    · ipm goal split right [h48, h56, h64]
      · ipm goal exists keyDataPtr
        rw [ha40]
        ipm goal split left [h32, h40]
        · ipm goal split; · ipm goal pure; exact ⟨hp32Wrap, hKeyLenLt⟩
          ipm frame!
        · ipm goal split left [hKb]; · ipm goal exact hKb
          ipm goal pure; exact hKeyDataWrap
      · ipm goal apply by hVal
        ipm frame!
    · ipm goal exact hBk
  have hCloseSlot :
      ((∀ₛ q : BitVec 64,
          ptsTo (rbZipperSlot (treePtr + 8#64) zctx) .full (leBytes64 q) -∗
            ptsTo (treePtr + 8#64) .full
              (leBytes64 (rbPlugZipper zctx (.node q false (key, zeroVal) .empty .empty)).rootPtr) ∗
            RbPtrZipperOwn pay (treePtr + 8#64) q zctx) ∗
        ptsTo (rbZipperSlot (treePtr + 8#64) zctx) .full (leBytes64 pNew)) ⊢
        ptsTo (treePtr + 8#64) .full
          (leBytes64 (rbPlugZipper zctx (.node pNew false (key, zeroVal) .empty .empty)).rootPtr) ∗
        RbPtrZipperOwn pay (treePtr + 8#64) pNew zctx :=
    Entails.trans (sepConj_mono_left _ (sepForall_elim _ pNew)) (sepImp_mp _ _)
  by_cases hAllLeft : RbZipperAllLeft zctx
  · -- All-left insertion: `oldBegin = rbZipperSlot (treePtr + 8#64) zctx`, so `[oldBegin] = pNew ≠ 0`.
    have hOldEqSlot : t.leftmostPtr (treePtr + 8#64) = rbZipperSlot (treePtr + 8#64) zctx := by
      rw [hTreeEq, rbPlugZipper_leftmostPtr_empty_allLeft zctx (treePtr + 8#64) hAllLeft,
        rbZipperSlot_eq_par_of_allLeft (treePtr + 8#64) zctx hAllLeft]
    rw [hOldEqSlot]
    prog_steps_block
    have hpNeBv : (pNew == 0#64) = false := beq_false_of_ne hpNe
    prog_branch_false by exact hpNeBv
    prog_steps_block
    dsimp only [Val.encodeLE, Val.as64]
    ipm enter as [hBegNew, hPar16, hSlotNew, hZero0', hZero48, hKey32', hZero56', pers hEmp0,
      [[[[[[[[hBlk', hAllocPost'], hSz'], hPtr'], hBuf'], hU24'], hU25'], hKeyQ'], hSlotWand']]
    ipm have [hL0, hR8] consuming hZero0' by (Entails.of_eq hZero0)
    ipm have [hK32, hK40] consuming hKey32' by (Entails.of_eq hKey32)
    ipm have [hZ56, hZ64] consuming hZero56' by (Entails.of_eq hZero56)
    ipm have hHdrRestored consuming hKeyQ' by hKeyRestore
    ipm have [hRootNew, hZipNew] consuming [hSlotWand', hSlotNew] by hCloseSlot
    ipm have hPayNew consuming [hU25', hK32, hK40, hBuf', hZero48, hZ56, hZ64, hBlk'] by hPackPay
    ipm exit
    refine entails_ptsTo_full_ne (p1 := pNew) (p2 := treePtr + 8#64)
      (bs1 := leBytes64 0#64) (bs2 := leBytes64 (rbInsertAtZipper zctx pNew false (key, zeroVal)).rootPtr)
      (by rw [leBytes64_len]; omega) (by rw [leBytes64_len]; omega) (by ipm enter; ipm frame!) fun hpNeEnd => ?_
    have hAllNe : (rbInsertAtZipper zctx pNew false (key, zeroVal)).AllPtrsNe (treePtr + 8#64) :=
      rbInsertAtZipper_allPtrsNe (hTreeEq ▸ hAllNeT) hpNeEnd
    have hNewLm : (rbInsertAtZipper zctx pNew false (key, zeroVal)).leftmostPtr (treePtr + 8#64) =
        pNew := rbInsertAtZipper_leftmostPtr_allLeft (treePtr + 8#64) pNew false (key, zeroVal) hAllLeft
    refine Entails.trans ?_
      (ins72_finish_b25 (pl := pl) (balSym := balSym) (entry := entry) (cfg := cfg) (ab := ab)
        (onExit := onExit) (nodeBlock := nodeBlock) (valRep24 := valRep24) (zeroVal := zeroVal)
        (allocPre := allocPre) (allocPost := allocPost)
        (dqPtr := dqPtr) (dqKey := dqKey) (dqBuf := dqBuf) (dqKeyBuf := dqKeyBuf)
        (treePtr := treePtr) (keyPtrPtr := keyPtrPtr) (keyPtr := keyPtr) (keyDataPtr := keyDataPtr)
        (pNew := pNew) (t := t) (key := key) (zctx := zctx)
        hTreeEq hSort hBnd hMiss hTreePtr hSzLt hEndWf hZCwf hZBh hAllNe ⟨hpNe, hpMod8, hpWrap⟩)
    rw [hNewLm]
    ipm enter
    ipm frame!
  · -- Not all-left: close `hSlotWand` first, then read `[oldBegin] = 0#64` from `RbPtrZipperOwn`.
    dsimp only [Val.encodeLE, Val.as64]
    ipm enter as [hSlotNew, hZero0', hZero48, hKey32', hZero56', pers hEmp0,
      [[[[[[[[[hBlk', hAllocPost'], hBeg'], hSz'], hPtr'], hBuf'], hU16'], hU24'], hU25'], hKeyQ'], hSlotWand']
    ipm have [hRootNew, hZipNew] consuming [hSlotWand', hSlotNew] by hCloseSlot
    have hLmZero := rbPtrZipperOwn_leftmost_zero pay (treePtr + 8#64) zctx pNew hAllLeft
    rw [← hTreeEq] at hLmZero
    ipm have [hOldZero, hLmWand] consuming hZipNew by hLmZero
    ipm exit
    prog_steps_block
    prog_branch_true by rfl
    ipm enter as [hPar16, pers hEmp1,
      [[[[[[[[[[[[[[[hZero0', hZero48], hKey32'], hZero56'], hBlk'], hAllocPost'], hBeg'], hSz'], hPtr'], hBuf'], hU24'], hU25'], hKeyQ'], hRootNew'], hOldZero'], hLmWand']]
    ipm have hZipRestored consuming [hLmWand', hOldZero'] by (sepImp_mp _ _)
    ipm have [hL0, hR8] consuming hZero0' by (Entails.of_eq hZero0)
    ipm have [hK32, hK40] consuming hKey32' by (Entails.of_eq hKey32)
    ipm have [hZ56, hZ64] consuming hZero56' by (Entails.of_eq hZero56)
    ipm have hHdrRestored consuming hKeyQ' by hKeyRestore
    ipm have hPayNew consuming [hU25', hK32, hK40, hBuf', hZero48, hZ56, hZ64, hBlk'] by hPackPay
    ipm exit
    refine entails_ptsTo_full_ne (p1 := pNew) (p2 := treePtr + 8#64)
      (bs1 := leBytes64 0#64) (bs2 := leBytes64 (rbInsertAtZipper zctx pNew false (key, zeroVal)).rootPtr)
      (by rw [leBytes64_len]; omega) (by rw [leBytes64_len]; omega) (by ipm enter; ipm frame!) fun hpNeEnd => ?_
    have hAllNe : (rbInsertAtZipper zctx pNew false (key, zeroVal)).AllPtrsNe (treePtr + 8#64) :=
      rbInsertAtZipper_allPtrsNe (hTreeEq ▸ hAllNeT) hpNeEnd
    have hNewLm : (rbInsertAtZipper zctx pNew false (key, zeroVal)).leftmostPtr (treePtr + 8#64) =
        t.leftmostPtr (treePtr + 8#64) := by
      rw [hTreeEq]
      exact rbInsertAtZipper_leftmostPtr_not_allLeft (treePtr + 8#64) pNew false (key, zeroVal) hAllLeft
    refine Entails.trans ?_
      (ins72_finish_b25 (pl := pl) (balSym := balSym) (entry := entry) (cfg := cfg) (ab := ab)
        (onExit := onExit) (nodeBlock := nodeBlock) (valRep24 := valRep24) (zeroVal := zeroVal)
        (allocPre := allocPre) (allocPost := allocPost)
        (dqPtr := dqPtr) (dqKey := dqKey) (dqBuf := dqBuf) (dqKeyBuf := dqKeyBuf)
        (treePtr := treePtr) (keyPtrPtr := keyPtrPtr) (keyPtr := keyPtr) (keyDataPtr := keyDataPtr)
        (pNew := pNew) (t := t) (key := key) (zctx := zctx)
        hTreeEq hSort hBnd hMiss hTreePtr hSzLt hEndWf hZCwf hZBh hAllNe ⟨hpNe, hpMod8, hpWrap⟩)
    rw [hNewLm]
    ipm enter
    ipm frame!

private theorem bv64_ult_one_eq_beq_zero (x : BitVec 64) :
    BitVec.ult x 1#64 = (x == 0#64) := by
  by_cases hx : x = 0#64
  · subst hx; decide
  · have hpos : 0 < x.toNat := by
      have : x.toNat ≠ 0 := fun h0 => hx (BitVec.eq_of_toNat_eq (by simpa using h0))
      omega
    have h1 : BitVec.ult x 1#64 = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat]
      exact decide_eq_false (by omega)
    have h2 : (x == 0#64) = false := beq_false_of_ne hx
    rw [h1, h2]

private theorem lexLtBytes_eq_of_len_zero_left {a b : List (BitVec 8)} (ha : a.length = 0) :
    lexLtBytes a b = decide (0 < b.length) := by
  rw [List.eq_nil_of_length_eq_zero ha]
  exact lexLtBytes_nil_left b

private theorem lexLtBytes_eq_of_len_zero_right {a b : List (BitVec 8)} (hb : b.length = 0) :
    lexLtBytes a b = false := by
  rw [List.eq_nil_of_length_eq_zero hb]
  exact lexLtBytes_nil_right a

/-- Main tree-descent search loop at `B3` by structural induction on the focused non-empty
    subtree `sub`, dispatching to `ins72_hit_b21` on key match and `ins72_insert_b23` on miss. -/
private theorem ins72_search_b3 {V : Type}
    {pl : LinkPlacement} {balSym : String} {entry : BitVec 64}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {nodeBlock : BitVec 64 → Nat → SepProp}
    {valRep24 : BitVec 64 → V → SepProp} {zeroVal : V}
    (hzero : ∀ p : BitVec 64, p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64 ∗
        ptsToU64 (p + 16#64) .full 0#64) ⊢ valRep24 p zeroVal)
    {allocPre allocPost : SepProp}
    {dqPtr dqKey dqBuf dqKeyBuf : Dfrac}
    {treePtr keyPtrPtr keyPtr keyDataPtr : BitVec 64}
    {t : RbPtrTree (List (BitVec 8) × V)} {key : List (BitVec 8)}
    (hSort : RbPtrTreeSorted t)
    (hTreePtr : treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧
      treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64)
    (hTsz : t.size < 2 ^ 64)
    (hMissGuard : rbLookupKey key t.toEntries = none → t.size + 1 < 2 ^ 64 ∧ dqKeyBuf = dqBuf)
    (hEndWf : RbEndNodeWf (treePtr + 8#64))
    (hAllNeT : t.AllPtrsNe (treePtr + 8#64))
    (hKeyLenLt : key.length < 2 ^ 64)
    (hKeyDataWrap : keyDataPtr.toNat + key.length ≤ 2 ^ 64) :
    let pay := rbNodePay72 nodeBlock dqBuf valRep24
    let ext := ins72Ext pl balSym entry nodeBlock dqBuf valRep24 zeroVal allocPre allocPost
      treePtr t key
    let keyNonEmpty : BitVec 64 :=
      BitVec.zeroExtend 64 (if decide (0 < key.length) then (1#32 : BitVec 32) else 0#32)
    ∀ (sub : RbPtrTree (List (BitVec 8) × V))
      (zctx : List (RbPtrStep (List (BitVec 8) × V))) (bhSub : Nat),
      sub ≠ .empty →
      t = rbPlugZipper zctx sub →
      RbZipperBounds zctx key →
      RbZipperFocusInv zctx sub bhSub →
      (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
        ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
        ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
        RbPtrZipperOwn pay (treePtr + 8#64) sub.rootPtr zctx ∗
        RbPtrTreeOwn pay (rbZipperPar (treePtr + 8#64) zctx) sub ∗
        ptsToU64 keyPtrPtr dqPtr keyPtr ∗
        CxxSliceHdrAt keyPtr dqKey keyDataPtr key.length ∗
        ptsTo keyDataPtr dqKeyBuf key ∗
        allocPre) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
          ext cfg rbTryKeyExtract72Zero_l2 ab
          (ins72Post nodeBlock valRep24 zeroVal allocPre allocPost
            dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key)
          (ins72Post nodeBlock valRep24 zeroVal allocPre allocPost
            dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key)
          onExit 3
          [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 sub.rootPtr,
           .int .w64 (BitVec.ofNat 64 key.length), .int .w64 keyDataPtr,
           .int .w64 (BitVec.ofNat 64 key.length - 1#64),
           .int .w64 keyNonEmpty] := by
  intro pay ext keyNonEmpty sub
  induction sub with
  | empty =>
    intro _ _ hne; exact absurd rfl hne
  | node curNode curBlack kv l r ihL ihR =>
    rcases kv with ⟨curKey, curVal⟩
    intro zctx bhSub _ hTreeEq hBnd hFocus
    dsimp only [RbPtrTree.rootPtr]
    rw [rbPtrTreeOwn_node_eq]
    have ha40 : (curNode + 32#64) + 8#64 = curNode + 40#64 := by rw [BitVec.add_assoc]; rfl
    have ha48 : (curNode + 32#64) + 16#64 = curNode + 48#64 := by rw [BitVec.add_assoc]; rfl
    -- Unpack `curNode`'s slice header and backing buffer from `RbNodeFieldsOwn`.
    have hUnpackCur :
        RbNodeFieldsOwn pay curNode l.rootPtr r.rootPtr (rbZipperPar (treePtr + 8#64) zctx)
          curBlack (curKey, curVal) ⊢
          ∃ₛ curDataPtr : BitVec 64,
            ⌜curKey.length < 2 ^ 64 ∧ curDataPtr.toNat + curKey.length ≤ 2 ^ 64 ∧
              RbNodeAddrWf curNode ∧ curNode.toNat + 72 ≤ 2 ^ 64 ∧
              (curNode + 32#64).toNat + 16 ≤ 2 ^ 64⌝ ∗
            ptsTo curNode .full (leBytes64 l.rootPtr) ∗
            ptsTo (curNode + 8#64) .full (leBytes64 r.rootPtr) ∗
            ptsTo (curNode + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
            ptsTo (curNode + 24#64) .full [if curBlack then 1#8 else 0#8] ∗
            ptsToUninit (curNode + 25#64) 7 ∗
            ptsTo (curNode + 32#64) .full (leBytes64 curDataPtr) ∗
            ptsTo (curNode + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
            ptsTo curDataPtr dqBuf curKey ∗
            valRep24 (curNode + 48#64) curVal ∗
            nodeBlock curNode 72 := by
      dsimp only [RbNodeFieldsOwn, RbNodePay, pay, rbNodePay72, rbNodePayWithPad,
        rbSlice72ValPay, CxxByteSliceRefAt, CxxSliceHdrAt]
      ipm enter as [hL0, hR8, hP16, hB24, [pure hWf, [pure hWrap72, hPad, [[⟨pure curDataPtr, [[pure hHdrP, hCd, hCl], hCb, pure hCw]⟩, hVal], hBk]]]]
      ipm goal exists curDataPtr
      rw [← ha40, ← ha48]
      ipm goal split
      · ipm goal pure; exact ⟨hHdrP.2, hCw, hWf, hWrap72, hHdrP.1⟩
      · ipm frame!
    have hPackCur : ∀ (curDataPtr : BitVec 64),
        (curKey.length < 2 ^ 64 ∧ curDataPtr.toNat + curKey.length ≤ 2 ^ 64 ∧
          RbNodeAddrWf curNode ∧ curNode.toNat + 72 ≤ 2 ^ 64 ∧
          (curNode + 32#64).toNat + 16 ≤ 2 ^ 64) →
        (ptsTo curNode .full (leBytes64 l.rootPtr) ∗
          ptsTo (curNode + 8#64) .full (leBytes64 r.rootPtr) ∗
          ptsTo (curNode + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
          ptsTo (curNode + 24#64) .full [if curBlack then 1#8 else 0#8] ∗
          ptsToUninit (curNode + 25#64) 7 ∗
          ptsTo (curNode + 32#64) .full (leBytes64 curDataPtr) ∗
          ptsTo (curNode + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
          ptsTo curDataPtr dqBuf curKey ∗
          valRep24 (curNode + 48#64) curVal ∗
          nodeBlock curNode 72) ⊢
          RbNodeFieldsOwn pay curNode l.rootPtr r.rootPtr (rbZipperPar (treePtr + 8#64) zctx)
            curBlack (curKey, curVal) := by
      intro curDataPtr ⟨hClen, hCw, hWf, hWrap72, hC32w⟩
      dsimp only [RbNodeFieldsOwn, RbNodePay, pay, rbNodePay72, rbNodePayWithPad,
        rbSlice72ValPay, CxxByteSliceRefAt, CxxSliceHdrAt]
      ipm enter as [hL0, hR8, hP16, hB24, hPad, hCd, hCl, hCb, hVal, hBk]
      ipm goal split left [hL0]; · ipm goal exact hL0
      ipm goal split left [hR8]; · ipm goal exact hR8
      ipm goal split left [hP16]; · ipm goal exact hP16
      ipm goal split left [hB24]; · ipm goal exact hB24
      ipm goal split; · ipm goal pure; exact hWf
      ipm goal split; · ipm goal pure; exact hWrap72
      ipm goal split left [hPad]; · ipm goal exact hPad
      ipm goal split right [hBk]
      · ipm goal split right [hVal]
        · ipm goal exists curDataPtr
          rw [ha40]
          ipm goal split left [hCd, hCl]
          · ipm goal split; · ipm goal pure; exact ⟨hC32w, hClen⟩
            ipm frame!
          · ipm goal split left [hCb]; · ipm goal exact hCb
            ipm goal pure; exact hCw
        · rw [ha48]; ipm goal exact hVal
      · ipm goal exact hBk
    ipm enter as [hBeg, hRoot, hSz, hZip, [hCurF, hLown, hRown], hPtr, hHdr, hKeyBuf, hAlloc]
    ipm have ⟨pure curDataPtr, [pure hCurMeta, hCurL, hCurR, hCurP, hCurB, hCurPad, hCurD, hCurLen, hCurBuf, hCurVal, hCurBlk]⟩
      consuming hCurF by hUnpackCur
    have hCurLenLt : curKey.length < 2 ^ 64 := hCurMeta.1
    ipm exit
    let Pcur : SepProp :=
      ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
      ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
      ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
      RbPtrZipperOwn pay (treePtr + 8#64) curNode zctx ∗
      RbPtrTreeOwn pay curNode l ∗
      RbPtrTreeOwn pay curNode r ∗
      ptsToU64 keyPtrPtr dqPtr keyPtr ∗
      CxxSliceHdrAt keyPtr dqKey keyDataPtr key.length ∗
      ptsTo keyDataPtr dqKeyBuf key ∗
      allocPre ∗
      ptsTo curNode .full (leBytes64 l.rootPtr) ∗
      ptsTo (curNode + 8#64) .full (leBytes64 r.rootPtr) ∗
      ptsTo (curNode + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
      ptsTo (curNode + 24#64) .full [if curBlack then 1#8 else 0#8] ∗
      ptsToUninit (curNode + 25#64) 7 ∗
      ptsTo (curNode + 32#64) .full (leBytes64 curDataPtr) ∗
      ptsTo (curNode + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
      ptsTo curDataPtr dqBuf curKey ∗
      valRep24 (curNode + 48#64) curVal ∗
      nodeBlock curNode 72
    let Fk : SepProp :=
      ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
      ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
      ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
      RbPtrZipperOwn pay (treePtr + 8#64) curNode zctx ∗
      RbPtrTreeOwn pay curNode l ∗
      RbPtrTreeOwn pay curNode r ∗
      ptsToU64 keyPtrPtr dqPtr keyPtr ∗
      CxxSliceHdrAt keyPtr dqKey keyDataPtr key.length ∗
      allocPre ∗
      ptsTo curNode .full (leBytes64 l.rootPtr) ∗
      ptsTo (curNode + 8#64) .full (leBytes64 r.rootPtr) ∗
      ptsTo (curNode + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
      ptsTo (curNode + 24#64) .full [if curBlack then 1#8 else 0#8] ∗
      ptsToUninit (curNode + 25#64) 7 ∗
      ptsTo (curNode + 32#64) .full (leBytes64 curDataPtr) ∗
      ptsTo (curNode + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
      ptsTo curDataPtr dqBuf curKey ∗
      valRep24 (curNode + 48#64) curVal ∗
      nodeBlock curNode 72
    let Fc : SepProp :=
      ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
      ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
      ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
      RbPtrZipperOwn pay (treePtr + 8#64) curNode zctx ∗
      RbPtrTreeOwn pay curNode l ∗
      RbPtrTreeOwn pay curNode r ∗
      ptsToU64 keyPtrPtr dqPtr keyPtr ∗
      CxxSliceHdrAt keyPtr dqKey keyDataPtr key.length ∗
      ptsTo keyDataPtr dqKeyBuf key ∗
      allocPre ∗
      ptsTo curNode .full (leBytes64 l.rootPtr) ∗
      ptsTo (curNode + 8#64) .full (leBytes64 r.rootPtr) ∗
      ptsTo (curNode + 16#64) .full (leBytes64 (rbZipperPar (treePtr + 8#64) zctx)) ∗
      ptsTo (curNode + 24#64) .full [if curBlack then 1#8 else 0#8] ∗
      ptsToUninit (curNode + 25#64) 7 ∗
      ptsTo (curNode + 32#64) .full (leBytes64 curDataPtr) ∗
      ptsTo (curNode + 40#64) .full (leBytes64 (BitVec.ofNat 64 curKey.length)) ∗
      valRep24 (curNode + 48#64) curVal ∗
      nodeBlock curNode 72
    have hPcurK : Pcur = (ptsTo keyDataPtr dqKeyBuf key ∗ Fk) := by
      dsimp only [Pcur, Fk]; sep_perm
    have hPcurC : Pcur = (ptsTo curDataPtr dqBuf curKey ∗ Fc) := by
      dsimp only [Pcur, Fc]; sep_perm
    refine Entails.trans (by dsimp only [Pcur]; ipm enter; ipm frame! : _ ⊢ Pcur) ?_
    -- Define the three branch continuations: left (`B2`), right (`B19`), and hit (`B21`).
    have hGoLeft : lexLtBytes key curKey = true →
        Pcur ⊢ wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
          ext cfg rbTryKeyExtract72Zero_l2 ab
          (ins72Post nodeBlock valRep24 zeroVal allocPre allocPost
            dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key)
          (ins72Post nodeBlock valRep24 zeroVal allocPre allocPost
            dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key)
          onExit 2
          [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 curNode,
           .int .w64 (BitVec.ofNat 64 key.length), .int .w64 keyDataPtr,
           .int .w64 (BitVec.ofNat 64 key.length - 1#64), .int .w64 keyNonEmpty] := by
      intro hLtKey
      dsimp only [Pcur]
      prog_steps_block
      obtain ⟨bhChild, hFocusL⟩ := rbZipperFocusInv_step_left hFocus
      have hTreeEqL : t = rbPlugZipper (.left curNode curBlack (curKey, curVal) r :: zctx) l := hTreeEq
      have hBndL : RbZipperBounds (.left curNode curBlack (curKey, curVal) r :: zctx) key :=
        ⟨hLtKey, hBnd⟩
      cases l with
      | empty =>
        conv => arg 2; simp only [RbPtrTree.rootPtr_empty, beq_self_eq_true, ↓reduceIte]
        have hMiss : rbLookupKey key t.toEntries = none := by
          rw [hTreeEqL]
          exact rbPlugZipper_empty_lookup (hTreeEqL ▸ hSort) hBndL
        obtain ⟨hSzLt, hFracEq⟩ := hMissGuard hMiss
        refine Entails.trans ?_
          (ins72_insert_b23 (pl := pl) (balSym := balSym) (entry := entry) (cfg := cfg) (ab := ab)
            (onExit := onExit) (nodeBlock := nodeBlock) (valRep24 := valRep24) (zeroVal := zeroVal)
            hzero (allocPre := allocPre) (allocPost := allocPost)
            (dqPtr := dqPtr) (dqKey := dqKey) (dqBuf := dqBuf) (dqKeyBuf := dqKeyBuf)
            (treePtr := treePtr) (keyPtrPtr := keyPtrPtr) (keyPtr := keyPtr)
            (keyDataPtr := keyDataPtr) (t := t) (key := key)
            (zctx := .left curNode curBlack (curKey, curVal) r :: zctx) (bhSub := bhChild)
            hTreeEqL hSort hBndL hFocusL hTreePtr hSzLt hEndWf hAllNeT hKeyDataWrap hFracEq)
        ipm enter as [hBeg', hRoot', hSz', hZip', hLown', hRown', hPtr', hHdr', hKeyBuf', hAlloc',
          hCurL', hCurR', hCurP', hCurB', hCurPad', hCurD', hCurLen', hCurBuf', hCurVal', hCurBlk']
        ipm have hCurPacked consuming [hCurL', hCurR', hCurP', hCurB', hCurPad', hCurD', hCurLen', hCurBuf', hCurVal', hCurBlk'] by
          (hPackCur curDataPtr hCurMeta)
        dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrStep.nodePtr]
        ipm frame!
      | node nl bl al ll rl =>
        have hnlWf : RbPtrTreeOwn pay curNode (.node nl bl al ll rl) ⊢
            ⌜nl ≠ 0#64⌝ ∗ RbPtrTreeOwn pay curNode (.node nl bl al ll rl) := by
          rw [rbPtrTreeOwn_node_eq]
          refine rbNodeFieldsOwn_addrWf fun hwf => ?_
          exact pure_sepConj_intro_left hwf.1 Entails.rfl
        ipm enter as [hBeg', hRoot', hSz', hZip', hLown', hRown', hPtr', hHdr', hKeyBuf', hAlloc',
          hCurL', hCurR', hCurP', hCurB', hCurPad', hCurD', hCurLen', hCurBuf', hCurVal', hCurBlk']
        ipm have [pure hnlNe, hLown''] consuming hLown' by hnlWf
        ipm have hCurPacked consuming [hCurL', hCurR', hCurP', hCurB', hCurPad', hCurD', hCurLen', hCurBuf', hCurVal', hCurBlk'] by
          (hPackCur curDataPtr hCurMeta)
        ipm exit
        conv => arg 2; simp only [RbPtrTree.rootPtr_node, beq_false_of_ne hnlNe, Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans ?_
          (ihL (.left curNode curBlack (curKey, curVal) r :: zctx) bhChild
            (by simp) hTreeEqL hBndL hFocusL)
        dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrStep.nodePtr, rbZipperPar, RbPtrTree.rootPtr]
        ipm enter
        ipm frame!
    have hGoRight : lexLtBytes curKey key = true →
        Pcur ⊢ wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
          ext cfg rbTryKeyExtract72Zero_l2 ab
          (ins72Post nodeBlock valRep24 zeroVal allocPre allocPost
            dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key)
          (ins72Post nodeBlock valRep24 zeroVal allocPre allocPost
            dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key)
          onExit 19
          [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 curNode,
           .int .w64 (BitVec.ofNat 64 key.length), .int .w64 keyDataPtr,
           .int .w64 (BitVec.ofNat 64 key.length - 1#64), .int .w64 keyNonEmpty] := by
      intro hGtKey
      dsimp only [Pcur]
      prog_steps_block
      obtain ⟨bhChild, hFocusR⟩ := rbZipperFocusInv_step_right hFocus
      have hTreeEqR : t = rbPlugZipper (.right curNode curBlack (curKey, curVal) l :: zctx) r := hTreeEq
      have hBndR : RbZipperBounds (.right curNode curBlack (curKey, curVal) l :: zctx) key :=
        ⟨hGtKey, hBnd⟩
      cases r with
      | empty =>
        conv => arg 2; simp only [RbPtrTree.rootPtr_empty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hMiss : rbLookupKey key t.toEntries = none := by
          rw [hTreeEqR]
          exact rbPlugZipper_empty_lookup (hTreeEqR ▸ hSort) hBndR
        obtain ⟨hSzLt, hFracEq⟩ := hMissGuard hMiss
        refine Entails.trans ?_
          (ins72_insert_b23 (pl := pl) (balSym := balSym) (entry := entry) (cfg := cfg) (ab := ab)
            (onExit := onExit) (nodeBlock := nodeBlock) (valRep24 := valRep24) (zeroVal := zeroVal)
            hzero (allocPre := allocPre) (allocPost := allocPost)
            (dqPtr := dqPtr) (dqKey := dqKey) (dqBuf := dqBuf) (dqKeyBuf := dqKeyBuf)
            (treePtr := treePtr) (keyPtrPtr := keyPtrPtr) (keyPtr := keyPtr)
            (keyDataPtr := keyDataPtr) (t := t) (key := key)
            (zctx := .right curNode curBlack (curKey, curVal) l :: zctx) (bhSub := bhChild)
            hTreeEqR hSort hBndR hFocusR hTreePtr hSzLt hEndWf hAllNeT hKeyDataWrap hFracEq)
        ipm enter as [hBeg', hRoot', hSz', hZip', hLown', hRown', hPtr', hHdr', hKeyBuf', hAlloc',
          hCurL', hCurR', hCurP', hCurB', hCurPad', hCurD', hCurLen', hCurBuf', hCurVal', hCurBlk']
        ipm have hCurPacked consuming [hCurL', hCurR', hCurP', hCurB', hCurPad', hCurD', hCurLen', hCurBuf', hCurVal', hCurBlk'] by
          (hPackCur curDataPtr hCurMeta)
        dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrStep.nodePtr]
        ipm frame!
      | node nr br ar lr rr =>
        have hnrWf : RbPtrTreeOwn pay curNode (.node nr br ar lr rr) ⊢
            ⌜nr ≠ 0#64⌝ ∗ RbPtrTreeOwn pay curNode (.node nr br ar lr rr) := by
          rw [rbPtrTreeOwn_node_eq]
          refine rbNodeFieldsOwn_addrWf fun hwf => ?_
          exact pure_sepConj_intro_left hwf.1 Entails.rfl
        ipm enter as [hBeg', hRoot', hSz', hZip', hLown', hRown', hPtr', hHdr', hKeyBuf', hAlloc',
          hCurL', hCurR', hCurP', hCurB', hCurPad', hCurD', hCurLen', hCurBuf', hCurVal', hCurBlk']
        ipm have [pure hnrNe, hRown''] consuming hRown' by hnrWf
        ipm have hCurPacked consuming [hCurL', hCurR', hCurP', hCurB', hCurPad', hCurD', hCurLen', hCurBuf', hCurVal', hCurBlk'] by
          (hPackCur curDataPtr hCurMeta)
        ipm exit
        conv => arg 2; simp only [RbPtrTree.rootPtr_node, bne_iff_ne.mpr hnrNe, ↓reduceIte]
        refine Entails.trans ?_
          (ihR (.right curNode curBlack (curKey, curVal) l :: zctx) bhChild
            (by simp) hTreeEqR hBndR hFocusR)
        dsimp only [RbPtrZipperOwn, RbPtrStepOwn, RbPtrStep.nodePtr, rbZipperPar, RbPtrTree.rootPtr]
        ipm enter
        ipm frame!
    have hGoNotLeft : lexLtBytes key curKey = false →
        Pcur ⊢ wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
          ext cfg rbTryKeyExtract72Zero_l2 ab
          (ins72Post nodeBlock valRep24 zeroVal allocPre allocPost
            dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key)
          (ins72Post nodeBlock valRep24 zeroVal allocPre allocPost
            dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key)
          onExit 11
          [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 curDataPtr, .int .w64 curNode,
           .int .w64 (BitVec.ofNat 64 key.length), .int .w64 keyDataPtr,
           .int .w64 (BitVec.ofNat 64 key.length - 1#64), .int .w64 keyNonEmpty,
           .int .w64 (BitVec.ofNat 64 curKey.length)] := by
      intro hNotLt
      have hGoFound : lexLtBytes curKey key = false →
          Pcur ⊢ wpBlockTerm (progArch arm64V4Arch .erased ins72Prog ext cfg onExit) .erased
            ext cfg rbTryKeyExtract72Zero_l2 ab
            (ins72Post nodeBlock valRep24 zeroVal allocPre allocPost
              dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key)
            (ins72Post nodeBlock valRep24 zeroVal allocPre allocPost
              dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key)
            onExit 21 [.int .w64 curNode] := by
        intro hNotGt
        have hKeyEq : key = curKey := lexLtBytes_trichotomy hNotLt hNotGt
        have hFind : rbLookupKey key t.toEntries = some (curNode, curVal) := by
          have hSortZ : RbEntriesSorted (rbPlugZipper zctx (.node curNode curBlack (curKey, curVal) l r)).toEntries :=
            hTreeEq ▸ hSort
          have hNodeSort : RbEntriesSorted (RbPtrTree.node curNode curBlack (curKey, curVal) l r).toEntries :=
            (rbPlugZipper_sorted_split zctx _ hSortZ).1
          rw [hTreeEq, rbPlugZipper_lookup_focus zctx _ key hSortZ hBnd, hKeyEq]
          exact rbLookupKey_node_eq hNodeSort
        refine Entails.trans ?_ (ins72_hit_b21 (ext := ext) (cfg := cfg) (ab := ab)
          (onExit := onExit) (nodeBlock := nodeBlock) (valRep24 := valRep24) (zeroVal := zeroVal)
          (allocPre := allocPre) (allocPost := allocPost)
          (dqPtr := dqPtr) (dqKey := dqKey) (dqBuf := dqBuf) (dqKeyBuf := dqKeyBuf)
          (treePtr := treePtr) (keyPtrPtr := keyPtrPtr) (keyPtr := keyPtr)
          (keyDataPtr := keyDataPtr) hFind)
        have hTinv : t.RbInv := by
          rw [hTreeEq]
          exact rbPlugZipper_rbInv hFocus.2.2.2.1 hFocus.2.2.2.2 hFocus.1 hFocus.2.1 hFocus.2.2.1
        ipm enter as [hBeg', hRoot', hSz', hZip', hLown', hRown', hPtr', hHdr', hKeyBuf', hAlloc',
          hCurL', hCurR', hCurP', hCurB', hCurPad', hCurD', hCurLen', hCurBuf', hCurVal', hCurBlk']
        ipm have hCurPacked consuming [hCurL', hCurR', hCurP', hCurB', hCurPad', hCurD', hCurLen', hCurBuf', hCurVal', hCurBlk'] by
          (hPackCur curDataPtr hCurMeta)
        have hTreePack :
            (ptsTo treePtr .full (leBytes64 (t.leftmostPtr (treePtr + 8#64))) ∗
             ptsTo (treePtr + 8#64) .full (leBytes64 t.rootPtr) ∗
             ptsTo (treePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 t.size)) ∗
             RbPtrZipperOwn pay (treePtr + 8#64) curNode zctx ∗
             RbNodeFieldsOwn pay curNode l.rootPtr r.rootPtr (rbZipperPar (treePtr + 8#64) zctx)
               curBlack (curKey, curVal) ∗
             RbPtrTreeOwn pay curNode l ∗
             RbPtrTreeOwn pay curNode r) ⊢
            CxxRbPtrTreeAt pay treePtr t := by
          unfold CxxRbPtrTreeAt CxxRbHeaderAt
          rw [hTreeEq, rbPtrZipperOwn_plug_eq, rbPtrTreeOwn_node_eq]
          dsimp only [RbPtrTree.rootPtr]
          ipm enter as [hB0, hR0, hS0, hZ0, hCF0, hL0, hR1]
          ipm goal split left [hB0, hR0, hS0]
          · ipm goal split; · ipm goal pure; exact ⟨hTreePtr.1, hTreePtr.2.1, hTreePtr.2.2, hTreeEq ▸ hTsz⟩
            ipm frame!
          · ipm goal split right []
            · ipm frame!
            · ipm goal pure; exact ⟨hTreeEq ▸ hTinv, hEndWf⟩
        ipm have hTreePacked consuming [hBeg', hRoot', hSz', hZip', hCurPacked, hLown', hRown'] by hTreePack
        ipm frame!
      prog_steps_block
      by_cases hKeyZ : key.length = 0
      · have hKzBv : (BitVec.ofNat 64 key.length == 0#64) = true := by rw [hKeyZ]; rfl
        prog_branch_true by exact hKzBv
        have hKne0 : BitVec.zeroExtend 64 (BitVec.truncate 32 keyNonEmpty) =
            BitVec.zeroExtend 64 (if false = true then (1#32 : BitVec 32) else 0#32) := by
          simp only [keyNonEmpty, hKeyZ, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
          decide
        refine wpBlockTerm_eq_args (by rw [hKne0]) ?_
        exact ins72_b18 false (fun h => absurd h (by decide))
          (fun _ => hGoFound (lexLtBytes_eq_of_len_zero_right hKeyZ))
      · have hKpos : 0 < key.length := Nat.pos_of_ne_zero hKeyZ
        have hKzBv : (BitVec.ofNat 64 key.length == 0#64) = false :=
          Bool.eq_false_iff.mpr fun h => hKeyZ ((bv64_ofNat_eq_zero_iff hKeyLenLt).mp (beq_iff_eq.mp h))
        prog_branch_false by exact hKzBv
        prog_steps_block
        by_cases hCurZ : curKey.length = 0
        · have hCzBv : (BitVec.ofNat 64 curKey.length == 0#64) = true := by rw [hCurZ]; rfl
          prog_branch_true by exact hCzBv
          have hKne1 : BitVec.zeroExtend 64 (BitVec.truncate 32 keyNonEmpty) =
              BitVec.zeroExtend 64 (if true = true then (1#32 : BitVec 32) else 0#32) := by
            simp only [keyNonEmpty, hKpos, decide_true, ↓reduceIte]
            decide
          refine wpBlockTerm_eq_args (by rw [hKne1]) ?_
          exact ins72_b18 true
            (fun _ => hGoRight (by rw [lexLtBytes_eq_of_len_zero_left hCurZ]; exact decide_eq_true hKpos))
            (fun h => absurd h (by decide))
        · have hCpos : 0 < curKey.length := Nat.pos_of_ne_zero hCurZ
          have hCzBv : (BitVec.ofNat 64 curKey.length == 0#64) = false :=
            Bool.eq_false_iff.mpr fun h => hCurZ ((bv64_ofNat_eq_zero_iff hCurLenLt).mp (beq_iff_eq.mp h))
          prog_branch_false by exact hCzBv
          prog_steps_block
          refine wpBlockTerm_eq_args (args₂ :=
            [.int .w64 treePtr, .int .w64 keyPtr,
             .int .w64 (curDataPtr + BitVec.ofNat 64 0), .int .w64 curNode,
             .int .w64 (BitVec.ofNat 64 key.length), .int .w64 keyDataPtr,
             .int .w64 (BitVec.ofNat 64 key.length - 1#64), .int .w64 keyNonEmpty,
             .int .w64 (BitVec.ofNat 64 (curKey.length - 1 - 0)),
             .int .w64 (BitVec.ofNat 64 (key.length - 1 - 0)),
             .int .w64 (keyDataPtr + BitVec.ofNat 64 0)]) (by
            simp only [bv64_ofNat_sub_one hCpos hCurLenLt, bv64_ofNat_sub_one hKpos hKeyLenLt,
              bv64_add_ofNat_zero, Nat.sub_zero]) ?_
          exact ins72_cmp2_loop hKeyLenLt hCurLenLt hPcurK hPcurC
            hGoRight hGoFound (curKey.length - 1) 0 hCpos hKpos
            (by omega) (by simp)
    -- Step `B3` → `B10` / `B4` → `B5` → `ins72_cmp1_loop`.
    dsimp only [Pcur]
    prog_steps_block
    by_cases hKeyZ : key.length = 0
    · have hKzBv : (BitVec.ofNat 64 key.length == 0#64) = true := by rw [hKeyZ]; rfl
      conv => arg 2; simp only [hKzBv, ↓reduceIte]
      by_cases hCurZ : curKey.length = 0
      · have hCzBv : (BitVec.ofNat 64 curKey.length == 0#64) = true := by rw [hCurZ]; rfl
        refine wpBlockTerm_eq_args (by simp only [hCzBv, ↓reduceIte]; rfl) ?_
        exact ins72_b10 false (fun h => absurd h (by decide))
          (fun _ => hGoNotLeft (by rw [lexLtBytes_eq_of_len_zero_left hKeyZ, hCurZ]; rfl))
      · have hCpos : 0 < curKey.length := Nat.pos_of_ne_zero hCurZ
        have hCzBv : (BitVec.ofNat 64 curKey.length == 0#64) = false :=
          Bool.eq_false_iff.mpr fun h => hCurZ ((bv64_ofNat_eq_zero_iff hCurLenLt).mp (beq_iff_eq.mp h))
        refine wpBlockTerm_eq_args (by simp only [hCzBv, Bool.false_eq_true, ↓reduceIte]; rfl) ?_
        exact ins72_b10 true
          (fun _ => hGoLeft (by rw [lexLtBytes_eq_of_len_zero_left hKeyZ]; exact decide_eq_true hCpos))
          (fun h => absurd h (by decide))
    · have hKpos : 0 < key.length := Nat.pos_of_ne_zero hKeyZ
      have hKzBv : (BitVec.ofNat 64 key.length == 0#64) = false :=
        Bool.eq_false_iff.mpr fun h => hKeyZ ((bv64_ofNat_eq_zero_iff hKeyLenLt).mp (beq_iff_eq.mp h))
      conv => arg 2; simp only [hKzBv, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      by_cases hCurZ : curKey.length = 0
      · have hCzBv : (BitVec.ofNat 64 curKey.length == 0#64) = true := by rw [hCurZ]; rfl
        conv => arg 2; simp only [hCzBv, ↓reduceIte]
        exact ins72_b10 false (fun h => absurd h (by decide))
          (fun _ => hGoNotLeft (lexLtBytes_eq_of_len_zero_right hCurZ))
      · have hCpos : 0 < curKey.length := Nat.pos_of_ne_zero hCurZ
        have hCzBv : (BitVec.ofNat 64 curKey.length == 0#64) = false :=
          Bool.eq_false_iff.mpr fun h => hCurZ ((bv64_ofNat_eq_zero_iff hCurLenLt).mp (beq_iff_eq.mp h))
        conv => arg 2; simp only [hCzBv, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        refine wpBlockTerm_eq_args (args₂ :=
          [.int .w64 treePtr, .int .w64 keyPtr, .int .w64 curDataPtr, .int .w64 curNode,
           .int .w64 (BitVec.ofNat 64 key.length), .int .w64 keyDataPtr,
           .int .w64 (BitVec.ofNat 64 key.length - 1#64), .int .w64 keyNonEmpty,
           .int .w64 (BitVec.ofNat 64 curKey.length),
           .int .w64 (keyDataPtr + BitVec.ofNat 64 0),
           .int .w64 (BitVec.ofNat 64 (curKey.length - 1 - 0)),
           .int .w64 (BitVec.ofNat 64 (key.length - 1 - 0)),
           .int .w64 (curDataPtr + BitVec.ofNat 64 0)]) (by
          simp only [bv64_ofNat_sub_one hCpos hCurLenLt, bv64_ofNat_sub_one hKpos hKeyLenLt,
            bv64_add_ofNat_zero, Nat.sub_zero]) ?_
        exact ins72_cmp1_loop hKeyLenLt hCurLenLt hPcurK hPcurC
          hGoLeft hGoNotLeft (key.length - 1) 0 hKpos hCpos
          (by omega) (by simp)

/-- Top-level `MidProg` `wpProgCall` proof for `rbTryKeyExtract72Zero_l2`. -/
private theorem ins72_wp {V : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {balSym : String} {entry : BitVec 64}
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (valRep24 : BitVec 64 → V → SepProp) (zeroVal : V)
    (hzero : ∀ p : BitVec 64, p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64 ∗
        ptsToU64 (p + 16#64) .full 0#64) ⊢ valRep24 p zeroVal)
    (allocPre allocPost : SepProp)
    (dqPtr dqKey dqBuf dqKeyBuf : Dfrac)
    (a0 treePtr a2 a3 keyPtrPtr keyPtr keyDataPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × V)) (key : List (BitVec 8))
    (hSort : RbPtrTreeSorted t)
    (hMissGuard : rbLookupKey key t.toEntries = none → t.size + 1 < 2 ^ 64 ∧ dqKeyBuf = dqBuf)
    (hKeyDataWrap : keyDataPtr.toNat + key.length ≤ 2 ^ 64) :
    (CxxRbPtrTreeAt (rbNodePay72 nodeBlock dqBuf valRep24) treePtr t ∗
      ptsToU64 keyPtrPtr dqPtr keyPtr ∗
      CxxSliceHdrAt keyPtr dqKey keyDataPtr key.length ∗
      ptsTo keyDataPtr dqKeyBuf key ∗
      allocPre) ⊢
      wpProgCall arm64V4Arch .erased ins72Prog
        (ins72Ext pl balSym entry nodeBlock dqBuf valRep24 zeroVal allocPre allocPost treePtr t key)
        { tlsBase := 0#64 } (fun o _ => onExit o) 2 0
        [.int .w64 a0, .int .w64 treePtr, .int .w64 a2, .int .w64 a3, .int .w64 keyPtrPtr]
        (ins72Post nodeBlock valRep24 zeroVal allocPre allocPost
          dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key) := by
  prog_inline
  intro ab _
  ipm enter as [hTree, hPtr, hHdr, hKeyBuf, hAlloc]
  ipm have [pure hTreeMeta, hBeg, hRoot, hSz, hOwn] consuming hTree by
    (cxxRbPtrTreeAt_split (rbNodePay72 nodeBlock dqBuf valRep24) treePtr t)
  rcases hTreeMeta with ⟨hTreeNe, hTreeMod8, hTreeWrap, hTszLt, hTinv, hEndWf, hAllNeT⟩
  have hTreePtr : treePtr ≠ 0#64 ∧ treePtr.toNat % 8 = 0 ∧
      treePtr.toNat + TREE_HEADER_SIZE ≤ 2 ^ 64 := ⟨hTreeNe, hTreeMod8, hTreeWrap⟩
  obtain ⟨bhRoot, hFocusRoot⟩ := rbZipperFocusInv_root hTinv
  ipm exit
  prog_steps_block
  cases t with
  | empty =>
    prog_branch_true by rfl
    prog_steps_block
    have hMiss : rbLookupKey key (RbPtrTree.empty : RbPtrTree (List (BitVec 8) × V)).toEntries = none := rfl
    obtain ⟨hSzLt, hFracEq⟩ := hMissGuard hMiss
    refine Entails.trans ?_
      (ins72_insert_b23 (pl := pl) (balSym := balSym) (entry := entry)
        (cfg := { tlsBase := 0#64 }) (ab := ab) (onExit := fun o _ => onExit o)
        (nodeBlock := nodeBlock) (valRep24 := valRep24) (zeroVal := zeroVal) hzero
        (allocPre := allocPre) (allocPost := allocPost)
        (dqPtr := dqPtr) (dqKey := dqKey) (dqBuf := dqBuf) (dqKeyBuf := dqKeyBuf)
        (treePtr := treePtr) (keyPtrPtr := keyPtrPtr) (keyPtr := keyPtr)
        (keyDataPtr := keyDataPtr) (t := .empty) (key := key)
        (zctx := []) (bhSub := bhRoot)
        rfl hSort trivial hFocusRoot hTreePtr hSzLt hEndWf hAllNeT hKeyDataWrap hFracEq)
    dsimp only [RbPtrZipperOwn, RbPtrTreeOwn]
    ipm enter
    ipm frame!
  | node rNode rBlack rKv rL rR =>
    have hrWf : RbPtrTreeOwn (rbNodePay72 nodeBlock dqBuf valRep24) (treePtr + 8#64)
        (.node rNode rBlack rKv rL rR) ⊢
        ⌜rNode ≠ 0#64⌝ ∗
        RbPtrTreeOwn (rbNodePay72 nodeBlock dqBuf valRep24) (treePtr + 8#64)
          (.node rNode rBlack rKv rL rR) := by
      rw [rbPtrTreeOwn_node_eq]
      refine rbNodeFieldsOwn_addrWf fun hwf => ?_
      exact pure_sepConj_intro_left hwf.1 Entails.rfl
    ipm enter as [pers hEmp0, [[[[[[[hPtr', hHdr'], hKeyBuf'], hAlloc'], hBeg'], hRoot'], hSz'], hOwn']]
    ipm have [pure hrNe, hOwn''] consuming hOwn' by hrWf
    unfold CxxSliceHdrAt
    ipm have [pure hKeyHdrP, hKd, hKl] from hyp hHdr'
    rcases hKeyHdrP with ⟨hKeyPtrWrap, hKeyLenLt⟩
    ipm exit
    conv => arg 2; simp only [RbPtrTree.rootPtr_node, beq_false_of_ne hrNe, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hNonEmptyEq :
        BitVec.zeroExtend 64 (if BitVec.ult (BitVec.ofNat 64 key.length) 1#64 = true then 0#32 else 1#32) =
        BitVec.zeroExtend 64 (if decide (0 < key.length) = true then (1#32 : BitVec 32) else 0#32) := by
      rw [bv64_ult_one_eq_beq_zero]
      by_cases hZ : key.length = 0
      · simp [hZ]
      · have hpos : 0 < key.length := Nat.pos_of_ne_zero hZ
        have hF : (BitVec.ofNat 64 key.length == 0#64) = false :=
          Bool.eq_false_iff.mpr fun h => hZ ((bv64_ofNat_eq_zero_iff hKeyLenLt).mp (beq_iff_eq.mp h))
        simp [hF, hpos]
    refine wpBlockTerm_eq_args (by rw [hNonEmptyEq]) ?_
    refine Entails.trans ?_
      (ins72_search_b3 (pl := pl) (balSym := balSym) (entry := entry)
        (cfg := { tlsBase := 0#64 }) (ab := ab) (onExit := fun o _ => onExit o)
        (nodeBlock := nodeBlock) (valRep24 := valRep24) (zeroVal := zeroVal) hzero
        (allocPre := allocPre) (allocPost := allocPost)
        (dqPtr := dqPtr) (dqKey := dqKey) (dqBuf := dqBuf) (dqKeyBuf := dqKeyBuf)
        (treePtr := treePtr) (keyPtrPtr := keyPtrPtr) (keyPtr := keyPtr)
        (keyDataPtr := keyDataPtr) (t := .node rNode rBlack rKv rL rR) (key := key)
        hSort hTreePtr hTszLt hMissGuard hEndWf hAllNeT hKeyLenLt hKeyDataWrap
        (.node rNode rBlack rKv rL rR) [] bhRoot (by simp) rfl trivial hFocusRoot)
    dsimp only [RbPtrZipperOwn, rbZipperPar, RbPtrTree.rootPtr]
    have hHdrPack :
        (ptsTo keyPtr dqKey (leBytes64 keyDataPtr) ∗
          ptsTo (keyPtr + 8#64) dqKey (leBytes64 (BitVec.ofNat 64 key.length))) ⊢
        CxxSliceHdrAt keyPtr dqKey keyDataPtr key.length := by
      unfold CxxSliceHdrAt
      exact pure_sepConj_intro_left ⟨hKeyPtrWrap, hKeyLenLt⟩ Entails.rfl
    ipm enter as [pers hE0, [[[[[[[[hP0, hKB0], hAl0], hBg0], hRt0], hSz0], hOw0], hKd0], hKl0]]
    ipm have hHdr0 consuming [hKd0, hKl0] by hHdrPack
    ipm frame!

/-! ## 6. Public `FnSpecAt` & `AbiCallOk` Theorems -/

public section

/-- Placement-generic **ProofLib V5 Tier 0** `FnSpecAt` for any LLVM 22 `libc++` 72-byte
    piecewise `std::__1::__try_key_extraction_impl` matching `rbTryKeyExtract72ZeroCanonAtom`,
    requiring only live-site veneers (`0x11c` `_Znwm`, `0x158` `__tree_balance_after_insert`). -/
theorem libcxx_rbTree_tryKeyExtract72Zero_liveVeneers_fnSpecAt {V : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (valRep24 : BitVec 64 → V → SepProp) (zeroVal : V)
    (hzero : ∀ p : BitVec 64, p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64 ∗
        ptsToU64 (p + 16#64) .full 0#64) ⊢ valRep24 p zeroVal)
    (allocPre allocPost : SepProp)
    (dqPtr dqKey dqBuf dqKeyBuf : Dfrac)
    (treePtr keyPtrPtr keyPtr keyDataPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × V)) (key : List (BitVec 8))
    (newStack : Nat)
    (hMatch : isRbTryKeyExtract72ZeroAtom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ RbTryKeyExtract72ZeroLiveVeneersLoaded real pl)
    (hDefBal : pl.undefWeak balSym = false)
    (hNew : rbLookupKey key t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNew72CallSpec nodeBlock allocPre allocPost newStack))
    (hBal : rbLookupKey key t.toEntries = none →
      ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × V))),
        ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
          (rbTreeBalanceCallSpec (rbNodePay72 nodeBlock dqBuf valRep24)
            (treePtr + 8#64) xPtr (key, zeroVal) .empty .empty zctx 0)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (rbTryKeyExtract72ZeroCallSpec nodeBlock valRep24 zeroVal allocPre allocPost
        dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key newStack) := by
  let entry := pl.atomAddr real.id
  let ext := ins72Ext pl balSym entry nodeBlock dqBuf valRep24 zeroVal allocPre allocPost
    treePtr t key
  let stackOf := ins72StackOf newStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    ins72Ext_sound nodeBlock dqBuf valRep24 zeroVal allocPre allocPost treePtr t key newStack
      hNew hBal
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 2) ctx envCtx
        (aapcs64CallConv 5 2 0 0 false) (stackOf 2) .sysv rbTryKeyExtract72Zero_l2 := by
    intro envCtx _ _ _ hEnvCalls
    exact ins72_lower_liveVeneers envCtx newStack hMatch hCode hVenLive hDefBal hEnvCalls
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 2) (ccId := 0) (nArgs := 5) (nRets := 2) (sn := 64 + newStack)
    (fn := rbTryKeyExtract72Zero_l2)
    (spec := rbTryKeyExtract72ZeroCallSpec nodeBlock valRep24 zeroVal allocPre allocPost
      dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key newStack)
    hExt ins72_cc0 rfl (by simp [stackOf, ins72StackOf]) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, rbTryKeyExtract72ZeroCallSpec]
  refine matchGprList_elim 5 args _
    (fun a => wpProgCall arm64V4Arch .erased ins72Prog ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 2 0 a
      (fun rets => matchGprList 5 a fun _ => matchGprList 2 rets fun rs =>
        let r0 := CallSpec.a64 (rs.map AbiVal.gpr) 0
        let r1 := CallSpec.a64 (rs.map AbiVal.gpr) 1
        ptsToU64 keyPtrPtr dqPtr keyPtr ∗
        CxxSliceHdrAt keyPtr dqKey keyDataPtr key.length ∗
        match rbLookupKey key t.toEntries with
        | some (existingPtr, _) =>
            ⌜r0 = existingPtr ∧ r1 = 0#64⌝ ∗
            CxxRbPtrTreeAt (rbNodePay72 nodeBlock dqBuf valRep24) treePtr t ∗
            ptsTo keyDataPtr dqKeyBuf key ∗
            allocPre
        | none =>
            ∃ₛ newTree : RbPtrTree (List (BitVec 8) × V),
              ⌜r1 = 1#64 ∧ r0 ≠ 0#64 ∧ r0.toNat % 8 = 0 ∧ r0.toNat + 72 ≤ 2 ^ 64 ∧
                RbPtrTreeSorted newTree ∧
                newTree.size = t.size + 1 ∧
                rbLookupKey key newTree.toEntries = some (r0, zeroVal) ∧
                (∀ q, q ≠ key → rbLookupKey q newTree.toEntries = rbLookupKey q t.toEntries)⌝ ∗
              CxxRbPtrTreeAt (rbNodePay72 nodeBlock dqBuf valRep24) treePtr newTree ∗
              allocPost))
    fun vals hVals => ?_
  rcases vals with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> try simp at hVals
  dsimp only [matchGprList, CallSpec.a64, List.map, AbiVal.as64]
  refine pure_sepConj_elim_left fun ⟨hx1, hx4, hSort, hMissGuard, hKeyDataWrap⟩ => ?_
  subst x1; subst x4
  have hPostEq :
      (fun rets => matchGprList 2 rets fun rs =>
        let r0 := CallSpec.a64 (rs.map AbiVal.gpr) 0
        let r1 := CallSpec.a64 (rs.map AbiVal.gpr) 1
        ptsToU64 keyPtrPtr dqPtr keyPtr ∗
        CxxSliceHdrAt keyPtr dqKey keyDataPtr key.length ∗
        match rbLookupKey key t.toEntries with
        | some (existingPtr, _) =>
            ⌜r0 = existingPtr ∧ r1 = 0#64⌝ ∗
            CxxRbPtrTreeAt (rbNodePay72 nodeBlock dqBuf valRep24) treePtr t ∗
            ptsTo keyDataPtr dqKeyBuf key ∗
            allocPre
        | none =>
            ∃ₛ newTree : RbPtrTree (List (BitVec 8) × V),
              ⌜r1 = 1#64 ∧ r0 ≠ 0#64 ∧ r0.toNat % 8 = 0 ∧ r0.toNat + 72 ≤ 2 ^ 64 ∧
                RbPtrTreeSorted newTree ∧
                newTree.size = t.size + 1 ∧
                rbLookupKey key newTree.toEntries = some (r0, zeroVal) ∧
                (∀ q, q ≠ key → rbLookupKey q newTree.toEntries = rbLookupKey q t.toEntries)⌝ ∗
              CxxRbPtrTreeAt (rbNodePay72 nodeBlock dqBuf valRep24) treePtr newTree ∗
              allocPost) =
      ins72Post nodeBlock valRep24 zeroVal allocPre allocPost
        dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key := by
    funext rets
    cases rets with
    | nil => rfl
    | cons v0 rest =>
      cases v0 <;> try rfl
      rename_i w0 b0; cases w0 <;> try rfl
      cases rest with
      | nil => rfl
      | cons v1 rest2 =>
        cases v1 <;> try rfl
        rename_i w1 b1; cases w1 <;> try rfl
        cases rest2 <;> rfl
  rw [hPostEq]
  exact ins72_wp nodeBlock valRep24 zeroVal hzero allocPre allocPost
    dqPtr dqKey dqBuf dqKeyBuf x0 treePtr x2 x3 keyPtrPtr keyPtr keyDataPtr t key
    hSort hMissGuard hKeyDataWrap

/-- Placement-generic **ProofLib V5 Tier 0** `AbiCallOk` for any LLVM 22 `libc++` 72-byte
    piecewise `std::__1::__try_key_extraction_impl` matching `rbTryKeyExtract72ZeroCanonAtom`,
    requiring only live-site veneers (`0x11c`, `0x158`). -/
theorem libcxx_rbTree_tryKeyExtract72Zero_liveVeneers_abi_ok {V : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (valRep24 : BitVec 64 → V → SepProp) (zeroVal : V)
    (hzero : ∀ p : BitVec 64, p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64 ∗
        ptsToU64 (p + 16#64) .full 0#64) ⊢ valRep24 p zeroVal)
    (allocPre allocPost : SepProp)
    (dqPtr dqKey dqBuf dqKeyBuf : Dfrac)
    (treePtr keyPtrPtr keyPtr keyDataPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × V)) (key : List (BitVec 8))
    (newStack : Nat)
    (hMatch : isRbTryKeyExtract72ZeroAtom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ RbTryKeyExtract72ZeroLiveVeneersLoaded real pl)
    (hDefBal : pl.undefWeak balSym = false)
    (hNew : rbLookupKey key t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNew72CallSpec nodeBlock allocPre allocPost newStack))
    (hBal : rbLookupKey key t.toEntries = none →
      ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × V))),
        ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
          (rbTreeBalanceCallSpec (rbNodePay72 nodeBlock dqBuf valRep24)
            (treePtr + 8#64) xPtr (key, zeroVal) .empty .empty zctx 0)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (rbTryKeyExtract72ZeroSpec nodeBlock valRep24 zeroVal allocPre allocPost
        dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key newStack) .sysv :=
  abiCallOk_of_fnSpecAt
    (libcxx_rbTree_tryKeyExtract72Zero_liveVeneers_fnSpecAt nodeBlock valRep24 zeroVal hzero
      allocPre allocPost dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key
      newStack hMatch hCode hVenLive hDefBal hNew hBal)

/-- Placement-generic **ProofLib V5 Tier 0** `FnSpecAt` for any LLVM 22 `libc++` 72-byte
    piecewise `std::__1::__try_key_extraction_impl` (`AtomVeneersLoaded` convenience wrapper). -/
theorem libcxx_rbTree_tryKeyExtract72Zero_fnSpecAt {V : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (valRep24 : BitVec 64 → V → SepProp) (zeroVal : V)
    (hzero : ∀ p : BitVec 64, p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64 ∗
        ptsToU64 (p + 16#64) .full 0#64) ⊢ valRep24 p zeroVal)
    (allocPre allocPost : SepProp)
    (dqPtr dqKey dqBuf dqKeyBuf : Dfrac)
    (treePtr keyPtrPtr keyPtr keyDataPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × V)) (key : List (BitVec 8))
    (newStack : Nat)
    (hMatch : isRbTryKeyExtract72ZeroAtom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hDefBal : pl.undefWeak balSym = false)
    (hNew : rbLookupKey key t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNew72CallSpec nodeBlock allocPre allocPost newStack))
    (hBal : rbLookupKey key t.toEntries = none →
      ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × V))),
        ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
          (rbTreeBalanceCallSpec (rbNodePay72 nodeBlock dqBuf valRep24)
            (treePtr + 8#64) xPtr (key, zeroVal) .empty .empty zctx 0)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (rbTryKeyExtract72ZeroCallSpec nodeBlock valRep24 zeroVal allocPre allocPost
        dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key newStack) :=
  libcxx_rbTree_tryKeyExtract72Zero_liveVeneers_fnSpecAt nodeBlock valRep24 zeroVal hzero
    allocPre allocPost dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key
    newStack hMatch hCode
    (Entails.trans hVen rbTryKeyExtract72ZeroLiveVeneersLoaded_of_atomVeneersLoaded)
    hDefBal hNew hBal

/-- Placement-generic **ProofLib V5 Tier 0** `AbiCallOk` for any LLVM 22 `libc++` 72-byte
    piecewise `std::__1::__try_key_extraction_impl` (`AtomVeneersLoaded` convenience wrapper). -/
theorem libcxx_rbTree_tryKeyExtract72Zero_abi_ok {V : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {balSym : String}
    (nodeBlock : BitVec 64 → Nat → SepProp)
    (valRep24 : BitVec 64 → V → SepProp) (zeroVal : V)
    (hzero : ∀ p : BitVec 64, p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64 ∗
        ptsToU64 (p + 16#64) .full 0#64) ⊢ valRep24 p zeroVal)
    (allocPre allocPost : SepProp)
    (dqPtr dqKey dqBuf dqKeyBuf : Dfrac)
    (treePtr keyPtrPtr keyPtr keyDataPtr : BitVec 64)
    (t : RbPtrTree (List (BitVec 8) × V)) (key : List (BitVec 8))
    (newStack : Nat)
    (hMatch : isRbTryKeyExtract72ZeroAtom real balSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hDefBal : pl.undefWeak balSym = false)
    (hNew : rbLookupKey key t.toEntries = none →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Znwm")
        (rbTreeNew72CallSpec nodeBlock allocPre allocPost newStack))
    (hBal : rbLookupKey key t.toEntries = none →
      ∀ (xPtr : BitVec 64) (zctx : List (RbPtrStep (List (BitVec 8) × V))),
        ctx ⊢ FnSpecAt onExit (pl.symAddr balSym)
          (rbTreeBalanceCallSpec (rbNodePay72 nodeBlock dqBuf valRep24)
            (treePtr + 8#64) xPtr (key, zeroVal) .empty .empty zctx 0)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (rbTryKeyExtract72ZeroSpec nodeBlock valRep24 zeroVal allocPre allocPost
        dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key newStack) .sysv :=
  abiCallOk_of_fnSpecAt
    (libcxx_rbTree_tryKeyExtract72Zero_fnSpecAt nodeBlock valRep24 zeroVal hzero
      allocPre allocPost dqPtr dqKey dqBuf dqKeyBuf treePtr keyPtrPtr keyPtr keyDataPtr t key
      newStack hMatch hCode hVen hDefBal hNew hBal)

end -- public section

end VerifiedLibraries.Libcxx.RbTree
