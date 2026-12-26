/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetAtoms
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeInsertU16Leaf

import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import VerifiedLibraries.RustStd.Generated.Collections.BTreeInsertU16Decomp

/-!
# Verified `BTreeMap<u16, SetValZST>::insert` (`343` insns, ProofLib V5)

ProofLib V5 Tier 0 (`MidProg`) verification, placement transport, and public `AbiCallOk` / V2
`FnSpecAt` exports for the canonical 343-instruction (`1372` B) Rust 1.98.1
`alloc::collections::btree::map::BTreeMap<u16, SetValZST>::insert` template
(`btreeInsertU16CanonAtom`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink AtomSep.Pure AtomSep.IPM
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Generated.Collections.BTreeInsertU16Decomp

/-! ## 1. Public Specification (`btreeInsertU16Spec`, `btreeInsertU16CallSpec`) -/

public section

/-- Postcondition for `BTreeMap<u16, SetValZST>::insert`:
    - Returns `1#64` (`Some(())`) if `key` was already present, leaving `root` and pool `b0`
      unchanged;
    - Returns `0#64` (`None`) if `key` was absent, producing a valid `root'` with
      `root'.toList = insertListSorted StrictOrder.bv16 root.toList key ()`,
      `root'.size = root.size + 1`, and pool state `b'` reachable via
      `BTreeAllocReach allocOps.allocStep b0 b'`. -/
@[expose] def btreeInsertU16Post {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (mapPtr : BitVec 64)
    (root : BTreeRoot (BitVec 16) Unit) (key : BitVec 16) (b0 : B) (retVal : BitVec 64) :
    SepProp :=
  ∃ₛ (root' : BTreeRoot (BitVec 16) Unit) (b' : B),
    ⌜retVal = (if (lookupList StrictOrder.bv16 root.toList key).isSome then 1#64 else 0#64) ∧
      BTreeRootInv StrictOrder.bv16 root' ∧
      root'.toList = insertListSorted StrictOrder.bv16 root.toList key () ∧
      root'.size = (if (lookupList StrictOrder.bv16 root.toList key).isSome
                    then root.size else root.size + 1) ∧
      BTreeAllocReach allocOps.allocStep b0 b'⌝ ∗
    RustBTreeSetU16At allocOps.block mapPtr root' ∗
    allocOps.pool b'

/-- AAPCS64 `AbiSpec` for `BTreeMap<u16, SetValZST>::insert(&mut self, key: u16, val: SetValZST)
    -> Option<SetValZST>` (`x0 = mapPtr`, `w1 = key`, returns `x0 = 1` if present, `0` if new). -/
@[expose] def btreeInsertU16Spec {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (mapPtr : BitVec 64)
    (root : BTreeRoot (BitVec 16) Unit) (key : BitVec 16) (b0 : B) : AbiSpec where
  stackNeed := 144 + allocOps.allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = mapPtr ∧ rb.x1.truncate 16 = key ∧
      root.size < 2 ^ 64 - 1 ∧
      BTreeInsertU16Budget allocOps.canAlloc allocOps.allocStep b0 root⌝ ∗
    RustBTreeSetU16At allocOps.block mapPtr root ∗
    allocOps.pool b0
  post := fun _ rb' => btreeInsertU16Post allocOps mapPtr root key b0 rb'.x0

/-- V2 `CallSpec` counterpart of `btreeInsertU16Spec`. -/
@[expose] def btreeInsertU16CallSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (mapPtr : BitVec 64)
    (root : BTreeRoot (BitVec 16) Unit) (key : BitVec 16) (b0 : B) : CallSpec :=
  CallSpec.fn2 (144 + allocOps.allocStackNeed)
    (pre := fun x0 x1 =>
      ⌜x0 = mapPtr ∧ x1.truncate 16 = key ∧
        root.size < 2 ^ 64 - 1 ∧
        BTreeInsertU16Budget allocOps.canAlloc allocOps.allocStep b0 root⌝ ∗
      RustBTreeSetU16At allocOps.block mapPtr root ∗
      allocOps.pool b0)
    (post := fun _ _ r0 => btreeInsertU16Post allocOps mapPtr root key b0 r0)

end

/-! ## 2. Private V5 `MidProg` & `Arm64EnvCtx` Setup -/

/-- `CallSpec.fn3_void 0` adapter for `btreeMemmoveShiftRightSpec` (discarding return `x0`). -/
private def btreeMemmoveShiftRightCallSpec (base : BitVec 64) (srcBs : List (BitVec 8))
    (shift : Nat) : CallSpec :=
  CallSpec.fn3_void 0
    (pre := fun dst src n =>
      ⌜dst = base + BitVec.ofNat 64 shift ∧
        src = base ∧
        n.toNat = srcBs.length ∧
        srcBs.length < 2 ^ 63 ∧
        base.toNat + (srcBs.length + shift) ≤ 2 ^ 64⌝ ∗
      ptsTo base .full srcBs ∗
      ptsToUninit (base + BitVec.ofNat 64 srcBs.length) shift)
    (post := fun _ _ _ =>
      ∃ₛ stale : List (BitVec 8),
        ⌜stale.length = shift⌝ ∗
        ptsTo base .full stale ∗
        ptsTo (base + BitVec.ofNat 64 shift) .full srcBs)

private theorem btreeMemmoveShiftRight_fnSpecAt {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {base : BitVec 64} {srcBs : List (BitVec 8)} {shift : Nat}
    (hok : AbiCallOk onExit addr ctx (btreeMemmoveShiftRightSpec base srcBs shift)) :
    ctx ⊢ FnSpecAt onExit addr (btreeMemmoveShiftRightCallSpec base srcBs shift) := by
  refine fnSpecAt_of_abiCallOk (AbiCallOk.conseq
    (spec := btreeMemmoveShiftRightSpec base srcBs shift) (Nat.le_refl _)
    (fun _ => Entails.rfl) ?_ hok)
  intro rb rb'
  simp only [btreeMemmoveShiftRightSpec, btreeMemmoveShiftRightCallSpec, CallSpec.toAbiSpec,
    CallSpec.fn3_void, CallSpec.a64, AbiVal.as64]
  exact pure_sepConj_elim_left fun _ => Entails.rfl

/-- `CallSpec.fn3_void 0` adapter for `memcpyUninitSpec .full srcBs` (discarding return `x0`). -/
private def btreeMemcpyUninitCallSpec (dst src : BitVec 64) (srcBs : List (BitVec 8)) : CallSpec :=
  CallSpec.fn3_void 0
    (pre := fun dst' src' n =>
      ⌜dst' = dst ∧ src' = src ∧ srcBs.length = n.toNat ∧
        dst.toNat + srcBs.length ≤ 2 ^ 64 ∧ src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst srcBs.length ∗ ptsTo src .full srcBs)
    (post := fun dst' src' _ => ptsTo dst' .full srcBs ∗ ptsTo src' .full srcBs)

private theorem btreeMemcpyUninit_fnSpecAt {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {dst src : BitVec 64} {srcBs : List (BitVec 8)}
    (hok : AbiCallOk onExit addr ctx (memcpyUninitSpec .full srcBs)) :
    ctx ⊢ FnSpecAt onExit addr (btreeMemcpyUninitCallSpec dst src srcBs) := by
  refine fnSpecAt_of_abiCallOk (AbiCallOk.conseq
    (spec := memcpyUninitSpec .full srcBs) (Nat.le_refl _) ?_ ?_ hok)
  · intro rb
    simp only [memcpyUninitSpec, btreeMemcpyUninitCallSpec, CallSpec.toAbiSpec, CallSpec.fn3_void,
      CallSpec.a64, CallSig.c, AbiVal.as64]
    refine pure_sepConj_elim_left fun ⟨hd, hs, hn, hd64, hs64⟩ => ?_
    change rb.x0 = dst at hd
    change rb.x1 = src at hs
    change srcBs.length = rb.x2.toNat at hn
    rw [hd, hs, ← hn]
    exact pure_sepConj_intro_left ⟨rfl, hd64, hs64⟩ Entails.rfl
  · intro rb rb'
    simp only [memcpyUninitSpec, btreeMemcpyUninitCallSpec, CallSpec.toAbiSpec, CallSpec.fn3_void,
      CallSpec.a64, CallSig.c, AbiVal.as64]
    exact Entails.trans (by sep_perm : _ ⊢
        ⌜rb'.x0 = rb.x0⌝ ∗ (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 .full srcBs))
      (pure_sepConj_elim_left fun _ => Entails.rfl)

private def ins16SelfSym : SymId := 4

private def ins16SymAddr (plCanon : LinkPlacement) : SymId → BitVec 64
  | 0 => plCanon.symAddr btreeSymNoAllocShim
  | 1 => plCanon.symAddr btreeSymAlloc
  | 2 => plCanon.symAddr btreeSymMemmove
  | 3 => plCanon.symAddr btreeSymMemcpy
  | _ => plCanon.atomAddr btreeInsertU16CanonId

private def ins16StackOf (allocStackNeed : Nat) : SymId → Nat
  | 0 => 0
  | 1 => allocStackNeed
  | 2 => 0
  | 3 => 0
  | _ => 144 + allocStackNeed

private def ins16Prog : MidProg :=
  MidProg.empty.add ins16SelfSym
    { cc := 0
      fn := btreeInsertU16_l2
      abPred := FrameChunksAbLayout btreeInsertU16_hints.frameSize btreeInsertU16_hints.chunks }

private def ins16Ext {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement) : Arm64EnvCtx :=
  ((((Arm64EnvCtx.empty (ins16SymAddr plCanon) btreeInsertU16_ccTable)
    |>.withCall 0 1 (V4CallSpec.ofCallSpecExact 1 0 0 btreeNoAllocShimCallSpec))
    |>.withCallFam 1 2 (fun p : { p : B × Nat // allocOps.canAlloc p.1 p.2 } =>
        V4CallSpec.ofCallSpecExact 2 2 1
          (btreeAllocCallSpec allocOps.pool allocOps.block allocOps.validAlloc
            allocOps.allocStep p.1.1 p.1.2 allocOps.allocStackNeed)))
    |>.withCallFam 2 3 (fun p : BitVec 64 × List (BitVec 8) × Nat =>
        V4CallSpec.ofCallSpecExact 3 3 0 (btreeMemmoveShiftRightCallSpec p.1 p.2.1 p.2.2)))
    |>.withCallFam 3 3 (fun p : BitVec 64 × BitVec 64 × List (BitVec 8) =>
        V4CallSpec.ofCallSpecExact 3 3 0 (btreeMemcpyUninitCallSpec p.1 p.2.1 p.2.2))

private theorem ins16Ext_noAllocShim {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) :
    (ins16Ext allocOps plCanon).calls 0 1
      (V4CallSpec.ofCallSpecExact 1 0 0 btreeNoAllocShimCallSpec) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_self _ 0 1 _)))

private theorem ins16Ext_alloc {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (b : B) (req : Nat) (hcan : allocOps.canAlloc b req) :
    (ins16Ext allocOps plCanon).calls 1 2
      (V4CallSpec.ofCallSpecExact 2 2 1
        (btreeAllocCallSpec allocOps.pool allocOps.block allocOps.validAlloc
          allocOps.allocStep b req allocOps.allocStackNeed)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 1 2 _
      (⟨(b, req), hcan⟩ : { p : B × Nat // allocOps.canAlloc p.1 p.2 })))

private theorem ins16Ext_memmove {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (base : BitVec 64) (srcBs : List (BitVec 8)) (shift : Nat) :
    (ins16Ext allocOps plCanon).calls 2 3
      (V4CallSpec.ofCallSpecExact 3 3 0 (btreeMemmoveShiftRightCallSpec base srcBs shift)) :=
  Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 2 3 _ (base, srcBs, shift))

private theorem ins16Ext_memcpy {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (dst src : BitVec 64) (srcBs : List (BitVec 8)) :
    (ins16Ext allocOps plCanon).calls 3 3
      (V4CallSpec.ofCallSpecExact 3 3 0 (btreeMemcpyUninitCallSpec dst src srcBs)) :=
  Arm64EnvCtx.withCallFam_self _ 3 3 _ (dst, src, srcBs)

private abbrev ins16Ctx {B : Type} (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp) :
    MidBlockCtx arm64V4Arch .erased where
  prog := ins16Prog
  ext := ins16Ext allocOps plCanon
  cfg := cfg
  onExit := fun o _ => onExit o
  fn := btreeInsertU16_l2
  ab := ab
  post := fun rets => |==> (midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗ post rets)
  tailPost := fun rets => |==> (midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗ post rets)

private theorem ins16_elim_bupd {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) (blkId : BlockId) (args : List Val)
    (hOk : blockAbsorbsBupd btreeInsertU16_l2 10 blkId true = true := by decide) :
    (|==> (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk blkId args) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk blkId args :=
  wpBlockTerm_bupd_of_absorbs (A := arm64V4Arch) (fuel := 10) (postBupd := true)
    (fun _ _ => Entails.of_eq (bupd_trans _)) hOk

private theorem ins16ExtSound {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (hallocCtx : ctx ⊢ allocOps.Ctx) (hmemCtx : ctx ⊢ memOps.Ctx)
    (hNoAllocAddr : plCanon.symAddr btreeSymNoAllocShim = pl.symAddr allocOps.noAllocSym)
    (hAllocAddr : plCanon.symAddr btreeSymAlloc = pl.symAddr allocOps.allocSym)
    (hMemmoveAddr : plCanon.symAddr btreeSymMemmove = pl.symAddr memOps.memmoveSym)
    (hMemcpyAddr : plCanon.symAddr btreeSymMemcpy = pl.symAddr memOps.memcpySym) :
    Arm64ExtSound onExit ctx (ins16Ext allocOps plCanon) (ins16StackOf allocOps.allocStackNeed) .sysv := by
  have h0 := arm64ExtSound_withCall_callSpec (sym := 0) (ccId := 1) (nArgs := 0) (nRets := 0)
    (arm64ExtSound_empty (ins16SymAddr plCanon) btreeInsertU16_ccTable
      (ins16StackOf allocOps.allocStackNeed))
    rfl rfl (Nat.le_refl _)
    (by simp only [Arm64EnvCtx.empty, ins16SymAddr, hNoAllocAddr]
        exact Entails.trans hallocCtx allocOps.no_alloc_shim_fnSpecAt)
  have h1 := arm64ExtSound_withCallFam_callSpec (sym := 1) (ccId := 2) (nArgs := 2) (nRets := 1)
    h0 rfl (fun _ => rfl) (fun _ => Nat.le_refl _)
    (fun (p : { p : B × Nat // allocOps.canAlloc p.1 p.2 }) => by
      simp only [Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, ins16SymAddr, hAllocAddr]
      exact Entails.trans hallocCtx (allocOps.rust_alloc_fnSpecAt p.1.1 p.1.2 p.2))
  have h2 := arm64ExtSound_withCallFam_callSpec (sym := 2) (ccId := 3) (nArgs := 3) (nRets := 0)
    h1 rfl (fun _ => rfl) (fun _ => Nat.le_refl _)
    (fun (p : BitVec 64 × List (BitVec 8) × Nat) => by
      simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.withCall_symAddr,
        Arm64EnvCtx.empty, ins16SymAddr, hMemmoveAddr]
      exact Entails.trans hmemCtx (btreeMemmoveShiftRight_fnSpecAt
        (memOps.memmove_shift_right_ok p.1 p.2.1 p.2.2)))
  exact arm64ExtSound_withCallFam_callSpec (sym := 3) (ccId := 3) (nArgs := 3) (nRets := 0)
    h2 rfl (fun _ => rfl) (fun _ => Nat.le_refl _)
    (fun (p : BitVec 64 × BitVec 64 × List (BitVec 8)) => by
      simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.withCall_symAddr,
        Arm64EnvCtx.empty, ins16SymAddr, hMemcpyAddr]
      exact Entails.trans hmemCtx (btreeMemcpyUninit_fnSpecAt (memOps.memcpy_uninit_ok .full p.2.2)))

private theorem ins16ProgLinked {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl)
    (hExt : Arm64ExtSound onExit ctx (ins16Ext allocOps plCanon)
      (ins16StackOf allocOps.allocStackNeed) .sysv)
    (hCode : ctx ⊢ CodeAtomLoaded btreeInsertU16CanonAtom plCanon)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded btreeInsertU16CanonAtom btreeInsertU16_hints plCanon)
    (hNoAllocNw : plCanon.isUndefWeakTarget (.sym btreeSymNoAllocShim false) = false)
    (hAllocNw : plCanon.isUndefWeakTarget (.sym btreeSymAlloc false) = false)
    (hMemmoveNw : plCanon.isUndefWeakTarget (.sym btreeSymMemmove false) = false)
    (hMemcpyNw : plCanon.isUndefWeakTarget (.sym btreeSymMemcpy false) = false) :
    Arm64ProgLinked onExit ctx ins16Prog (ins16Ext allocOps plCanon)
      (ins16StackOf allocOps.allocStackNeed) .sysv := by
  refine (arm64ProgLinked_empty hExt).add (sym := ins16SelfSym)
    (mf := { cc := 0
             fn := btreeInsertU16_l2
             abPred := FrameChunksAbLayout btreeInsertU16_hints.frameSize
               btreeInsertU16_hints.chunks })
    (cc := btreeInsertU16_cc) rfl ?_
  intro envCtx hSym _ _ hEnvCalls
  refine btreeInsertU16_lowerSoundWith_liveVeneers onExit plCanon ctx envCtx
    allocOps.allocStackNeed
    (fun d => ins16StackOf allocOps.allocStackNeed d.sym)
    hCode hVen
    (by
      intro d hd
      simp only [btreeInsertU16_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> simp [ins16StackOf])
    (by
      intro d calleeCc sig spec hd hCc hSig hCall
      simp only [btreeInsertU16_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact ⟨hNoAllocNw, by
          simpa [hSym, ins16Ext, Arm64EnvCtx.empty, ins16SymAddr, btreeSymNoAllocShim] using
            hEnvCalls 0 1 calleeCc sig spec hCc hSig hCall⟩
      · exact ⟨hAllocNw, by
          simpa [hSym, ins16Ext, Arm64EnvCtx.empty, ins16SymAddr, btreeSymAlloc] using
            hEnvCalls 1 2 calleeCc sig spec hCc hSig hCall⟩
      · exact ⟨hMemmoveNw, by
          simpa [hSym, ins16Ext, Arm64EnvCtx.empty, ins16SymAddr, btreeSymMemmove] using
            hEnvCalls 2 3 calleeCc sig spec hCc hSig hCall⟩
      · exact ⟨hMemcpyNw, by
          simpa [hSym, ins16Ext, Arm64EnvCtx.empty, ins16SymAddr, btreeSymMemcpy] using
            hEnvCalls 3 3 calleeCc sig spec hCc hSig hCall⟩)

/-! ## 3. Shared BitVec & Stack-Slot Helpers -/

/-- Exact 48-byte local stack frame `[ab 0 .. ab 0 + 48)` split into the slots used by
    `btreeInsertU16_l2` (`+8`: height `h`, `+16`: ascend depth, `+28/+32/+36/+40`: `x29 - 0x14..-0x8`). -/
private abbrev ins16StackSlots (ab0 : BitVec 64) : SepProp :=
  ptsToUninit ab0 8 ∗
  ptsToUninit (ab0 + 8#64) 8 ∗
  ptsToUninit (ab0 + 16#64) 8 ∗
  ptsToUninit (ab0 + 24#64) 4 ∗
  ptsToUninit (ab0 + 28#64) 4 ∗
  ptsToUninit (ab0 + 32#64) 4 ∗
  ptsToUninit (ab0 + 36#64) 4 ∗
  ptsToUninit (ab0 + 40#64) 8

private theorem ins16StackSlots_of_uninit (ab0 : BitVec 64) :
    ptsToUninit ab0 48 = ins16StackSlots ab0 := by
  have h1 := ptsToUninit_split ab0 40 8 (by decide)
  have h2 := ptsToUninit_split ab0 36 4 (by decide)
  have h3 := ptsToUninit_split ab0 32 4 (by decide)
  have h4 := ptsToUninit_split ab0 28 4 (by decide)
  have h5 := ptsToUninit_split ab0 24 4 (by decide)
  have h6 := ptsToUninit_split ab0 16 8 (by decide)
  have h7 := ptsToUninit_split ab0 8 8 (by decide)
  unfold ins16StackSlots
  rw [h1, h2, h3, h4, h5, h6, h7]
  apply Entails.antisymm <;> sep_perm

private theorem bv16_zext64_ofNat (n : Nat) (hn : n < 2 ^ 16) :
    (BitVec.ofNat 16 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

private theorem bv16_zext32_ofNat (n : Nat) (hn : n < 2 ^ 16) :
    (BitVec.ofNat 16 n).zeroExtend 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]

private theorem bv64_trunc16_ofNat (n : Nat) :
    (BitVec.ofNat 64 n).truncate 16 = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

private theorem bv32_trunc16_zext32 (k : BitVec 16) :
    (k.zeroExtend 32).truncate 16 = k := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem ptsToU32_bvInsertBits16_split (p : BitVec 64) (lo hi : BitVec 16) :
    ptsToU32 p .full (bvInsertBits 16 16 (lo.zeroExtend 32) (hi.zeroExtend 32)) =
      (ptsToU16 p .full lo ∗ ptsToU16 (p + 2#64) .full hi) := by
  have heq : bvInsertBits 16 16 (lo.zeroExtend 32) (hi.zeroExtend 32) =
      BitVec.ofNat 32 (lo.toNat + 65536 * hi.toNat) := by
    have hlo : lo.zeroExtend 32 = BitVec.ofNat 32 lo.toNat := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (show lo.toNat < 2 ^ 32 by omega)]
    have hhi : hi.zeroExtend 32 = BitVec.ofNat 32 hi.toNat := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (show hi.toNat < 2 ^ 32 by omega)]
    rw [hlo, hhi]
    refine bvInsertBits_ofNat_eq 16 16 lo.toNat hi.toNat (lo.toNat + 65536 * hi.toNat) ?_
    have h1 : lo.toNat < 65536 := lo.isLt
    have h2 : hi.toNat < 65536 := hi.isLt
    have hlo_and : lo.toNat &&& 65535 = lo.toNat := by
      have := Nat.and_two_pow_sub_one_eq_mod lo.toNat 16
      simpa [Nat.mod_eq_of_lt h1] using this
    have hhi_and : hi.toNat &&& 65535 = hi.toNat := by
      have := Nat.and_two_pow_sub_one_eq_mod hi.toNat 16
      simpa [Nat.mod_eq_of_lt h2] using this
    have hmod1 : lo.toNat % 4294967296 = lo.toNat := Nat.mod_eq_of_lt (by omega)
    have hmod2 : hi.toNat % 4294967296 = hi.toNat := Nat.mod_eq_of_lt (by omega)
    have hshl : (hi.toNat <<< 16) % 4294967296 = 65536 * hi.toNat := by
      rw [Nat.shiftLeft_eq]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hsum : (lo.toNat + 65536 * hi.toNat) % 4294967296 = lo.toNat + 65536 * hi.toNat :=
      Nat.mod_eq_of_lt (by omega)
    have hor : lo.toNat ||| (65536 * hi.toNat) = lo.toNat + 65536 * hi.toNat := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or]
      have hmul : 65536 * hi.toNat = hi.toNat <<< 16 := by rw [Nat.shiftLeft_eq]; omega
      rw [hmul, Nat.testBit_shiftLeft]
      by_cases hk : k < 16
      · have h16 : ¬(k ≥ 16) := by omega
        simp only [h16, decide_false, Bool.false_and, Bool.or_false, Nat.testBit,
          Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        have hdvd : 2 ^ 16 = 2 ^ k * (2 * 2 ^ (15 - k)) := by
          rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
        rw [hdvd, ← Nat.mul_assoc, Nat.mul_comm hi.toNat (2 ^ k), Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.one_and_eq_mod_two,
          Nat.one_and_eq_mod_two]
        have hm2 : (lo.toNat / 2 ^ k + hi.toNat * (2 * 2 ^ (15 - k))) % 2 =
            (lo.toNat / 2 ^ k) % 2 := by
          rw [Nat.mul_left_comm hi.toNat 2 (2 ^ (15 - k))]
          omega
        rw [hm2]
      · have h16 : k ≥ 16 := by omega
        simp only [h16, decide_true, Bool.true_and, Nat.testBit,
          Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        have hpow : 2 ^ k = 2 ^ 16 * 2 ^ (k - 16) := by rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.div_eq_of_lt h1, Nat.zero_div,
          Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 16),
          Nat.div_eq_of_lt h1, Nat.zero_add]
        simp
    simp only [hmod1, hmod2, hsum]
    change (lo.toNat &&& 65535) ||| ((hi.toNat &&& 65535) <<< 16) % 4294967296 = _
    rw [hlo_and, hhi_and, hshl, hor]
  rw [heq]
  unfold ptsToU32 ptsToU16
  have hbytes : Arm64.leBytes32 (BitVec.ofNat 32 (lo.toNat + 65536 * hi.toNat)) =
      Arm64.leBytes16 lo ++ Arm64.leBytes16 hi := by
    have h1 : lo.toNat < 65536 := lo.isLt
    have h2 : hi.toNat < 65536 := hi.isLt
    simp only [Arm64.leBytes32, Arm64.leBytes16, List.cons_append, List.nil_append,
      List.cons.injEq, and_true]
    refine ⟨BitVec.eq_of_toNat_eq (by simp; omega),
      BitVec.eq_of_toNat_eq (by simp [Nat.shiftRight_eq_div_pow]; omega),
      BitVec.eq_of_toNat_eq (by simp [Nat.shiftRight_eq_div_pow]; omega),
      BitVec.eq_of_toNat_eq (by simp [Nat.shiftRight_eq_div_pow]; omega)⟩
  rw [hbytes, ptsTo_append (by simp)]
  rfl

/-! ## 4. Return Helpers (`blk 10`, `blk 13`, `blk 14`) & Phase 1 Empty Root (`blk 11..12`) -/

/-- Block 10 (`0x9c`): return `1#64` (key already present), reclaiming local stack allocas. -/
private theorem ret_found_wp {B : Type} {onExit : ProcessOutcome → Prop} {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) (R : SepProp)
    (hpost : R ⊢ post [.int .w64 1#64]) :
    (midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗ R) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 10 [] := by
  prog_steps_block
  prog_steps_block
  dsimp only [ins16Ctx]
  exact Entails.trans (sepConj_mono_right _ hpost) (bupd_intro _)

/-- Block 13 (`0xcc`): increment `mapPtr.length` (`[x19 + 16] += 1`), reclaim stack allocas, and
    return `0#64` (new key inserted). -/
private theorem ret_inc_len_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr : BitVec 64) (oldLen : Nat) (R : SepProp)
    (hpost : (ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (oldLen + 1)) ∗ R) ⊢
      post [.int .w64 0#64]) :
    (midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 oldLen) ∗ R) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 13 [.int .w64 mapPtr] := by
  prog_steps_block
  prog_steps_block
  have hadd : BitVec.ofNat 64 oldLen + 1#64 = BitVec.ofNat 64 (oldLen + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  rw [hadd]
  dsimp only [ins16Ctx]
  refine Entails.trans (Q := midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
      (ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (oldLen + 1)) ∗ R))
    (by sep_perm) ?_
  exact Entails.trans (sepConj_mono_right _ hpost) (bupd_intro _)

/-- Variant of `ret_inc_len_wp` accepting `|==> midAllocaRes ...` directly (absorbed into the
    return postcondition's `|==>`). -/
private theorem ret_inc_len_bupd_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr : BitVec 64) (oldLen : Nat) (R : SepProp)
    (hpost : (ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (oldLen + 1)) ∗ R) ⊢
      post [.int .w64 0#64]) :
    ((|==> midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 oldLen) ∗ R) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 13 [.int .w64 mapPtr] := by
  prog_steps_block
  prog_steps_block
  have hadd : BitVec.ofNat 64 oldLen + 1#64 = BitVec.ofNat 64 (oldLen + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  rw [hadd]
  dsimp only [ins16Ctx]
  refine Entails.trans (Q := (|==> midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab) ∗
      (ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (oldLen + 1)) ∗ R))
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_right _ hpost) ?_
  exact Entails.trans (bupd_frame_r _ _) Entails.rfl

/-- Phase 1 (Block 11..12): empty tree (`root = .empty`), allocates a single `40`-byte root leaf,
    initializes `parent = 0`, `len = 1`, `keys[0] = key`, updates `mapPtr` header, and returns
    `0#64`. -/
private theorem empty_root_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr x1Val : BitVec 64) (key : BitVec 16) (b0 : B)
    (hkey : x1Val.truncate 16 = key)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hcan : allocOps.canAlloc b0 40)
    (hpost : btreeInsertU16Post allocOps mapPtr .empty key b0 0#64 ⊢ post [.int .w64 0#64]) :
    (midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
     ptsToU64 mapPtr .full 0#64 ∗
     ptsToUninit (mapPtr + 8#64) 8 ∗
     ptsToU64 (mapPtr + 16#64) .full 0#64 ∗
     allocOps.pool b0) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 11
        [.int .w64 mapPtr, .int .w64 ((x1Val.truncate 32).zeroExtend 64)] := by
  prog_steps_block
  prog_ext_call! (ins16Ext_noAllocShim allocOps) => _
  prog_steps_block
  prog_ext_call! (ins16Ext_alloc allocOps b0 40 hcan) => leafPtr
  ipm enter as [⟨b1, [pure hval, [hblk, [hu40, hpool1]]]⟩,
    [halloca, [hm0, [hm8, hm16]]]]
  rcases hval with ⟨hvalid, hstep⟩
  have ⟨hlNe, hlAl, _, hl64⟩ := allocOps.validAlloc_basic leafPtr 40 hvalid
  have hsplit40 : ptsToUninit leafPtr 40 =
      (ptsToUninit leafPtr 8 ∗ ptsToUninit (leafPtr + 8#64) 2 ∗
       ptsToUninit (leafPtr + 10#64) 4 ∗ ptsToUninit (leafPtr + 14#64) 20 ∗
       ptsToUninit (leafPtr + 34#64) 6) := by
    have h1 := ptsToUninit_split leafPtr 34 6 (by decide)
    have h2 := ptsToUninit_split leafPtr 14 20 (by decide)
    have h3 := ptsToUninit_split leafPtr 10 4 (by decide)
    have h4 := ptsToUninit_split leafPtr 8 2 (by decide)
    rw [h1, h2, h3, h4]; apply Entails.antisymm <;> sep_perm
  ipm have [hlu0, [hlu8, [hlu10_4, [hlu14_20, hlu34]]]] consuming hu40 by Entails.of_eq hsplit40
  ipm exit
  have hnz : (leafPtr == 0#64) = false := beq_eq_false_iff_ne.mpr hlNe
  prog_steps_block
  rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  have htrKey : ((x1Val.truncate 32).zeroExtend 64).truncate 16 = key := by
    rw [← hkey]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
  rw [htrKey]
  have h1z : (1#32 : BitVec 32) = (1#16 : BitVec 16).zeroExtend 32 := rfl
  have hLeaf :
      (allocOps.block leafPtr 40 ∗
       ptsToU64 leafPtr .full 0#64 ∗
       ptsToUninit (leafPtr + 8#64) 2 ∗
       ptsToU32 (leafPtr + 10#64) .full (bvInsertBits 16 16 1#32 (key.zeroExtend 32)) ∗
       ptsToUninit (leafPtr + 34#64) 6 ∗
       ptsToUninit (leafPtr + 14#64) 20) ⊢
      RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        leafPtr 0#64 none (.leaf [(key, ())]) := by
    rw [h1z, ptsToU32_bvInsertBits16_split]
    have hadd12 : leafPtr + 10#64 + 2#64 = leafPtr + 12#64 := by rw [BitVec.add_assoc]; rfl
    rw [hadd12, rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_u16_eq, btreeNodeDataAt_u16_eq]
    have hmeta : leafPtr ≠ 0#64 ∧ leafPtr.toNat % 8 = 0 ∧ leafPtr.toNat + 40 ≤ 2 ^ 64 ∧
        ([(key, ())] : List (BitVec 16 × Unit)).length ≤ BTREE_CAPACITY :=
      ⟨hlNe, hlAl, hl64, by simp [BTREE_CAPACITY, BTREE_B]⟩
    refine Entails.trans (pure_sepConj_intro_left hmeta Entails.rfl) ?_
    have hkEq : ptsTo (leafPtr + 12#64) .full (u16ListBytes (([(key, ())] : List (BitVec 16 × Unit)).map Prod.fst)) =
        ptsToU16 (leafPtr + 12#64) .full key := by
      simp [u16ListBytes, ptsToU16]
    simp only [List.length_cons, List.length_nil, Nat.zero_add, BTREE_CAPACITY, BTREE_B]
    rw [hkEq]
    sep_perm
  refine Entails.trans ?_
    (ret_inc_len_wp allocOps cfg ab post mapPtr 0
      (ptsToU64 mapPtr .full leafPtr ∗
       ptsToU64 (mapPtr + 8#64) .full 0#64 ∗
       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         leafPtr 0#64 none (.leaf [(key, ())]) ∗
       allocOps.pool b1) ?_)
  · ipm enter as [h32, [hm8, [hm0, [hl0, [_, [[[[[[[hblk, hpool1], _], halloca], hm16], hlu8], hlu14], hlu34]]]]]]
    ipm have hm0' consuming hm0 by (Entails.rfl : _ ⊢ ptsToU64 mapPtr .full leafPtr)
    ipm have hm8' consuming hm8 by (Entails.rfl : _ ⊢ ptsToU64 (mapPtr + 8#64) .full 0#64)
    ipm have hleaf consuming [hblk, hl0, hlu8, h32, hlu34, hlu14] by hLeaf
    ipm frame [halloca, hm16, hm0', hm8', hleaf, hpool1]
  · refine Entails.trans ?_ hpost
    unfold btreeInsertU16Post
    refine Entails.trans ?_ (sepExists_intro _ (.root 0 (.leaf [(key, ())])))
    refine Entails.trans ?_ (sepExists_intro _ b1)
    have hp : (0#64 : BitVec 64) =
        (if (lookupList StrictOrder.bv16 (BTreeRoot.empty : BTreeRoot (BitVec 16) Unit).toList key).isSome
         then 1#64 else 0#64) ∧
      BTreeRootInv StrictOrder.bv16 (.root 0 (.leaf [(key, ())])) ∧
      (BTreeRoot.root 0 (.leaf [(key, ())])).toList =
        insertListSorted StrictOrder.bv16 (BTreeRoot.empty : BTreeRoot (BitVec 16) Unit).toList key () ∧
      (BTreeRoot.root 0 (.leaf [(key, ())])).size =
        (if (lookupList StrictOrder.bv16 (BTreeRoot.empty : BTreeRoot (BitVec 16) Unit).toList key).isSome
         then (BTreeRoot.empty : BTreeRoot (BitVec 16) Unit).size
         else (BTreeRoot.empty : BTreeRoot (BitVec 16) Unit).size + 1) ∧
      BTreeAllocReach allocOps.allocStep b0 b1 :=
      ⟨rfl, BTreeRootInv_singleton StrictOrder.bv16 key (),
       by simp [BTreeRoot.toList, insertListSorted],
       by simp [BTreeRoot.size, BTreeRoot.toList, lookupList],
       BTreeAllocReach.single hstep⟩
    refine pure_sepConj_intro_left hp ?_
    refine Entails.trans (Q := RustBTreeSetU16At allocOps.block mapPtr (.root 0 (.leaf [(key, ())])) ∗
        allocOps.pool b1) ?_ Entails.rfl
    unfold RustBTreeSetU16At RustBTreeSetAt RustBTreeAt
    refine Entails.trans (Q :=
        (ptsToU64 mapPtr .full leafPtr ∗
         ptsToU64 (mapPtr + 8#64) .full 0#64 ∗
         ptsToU64 (mapPtr + 16#64) .full 1#64 ∗
         RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
           leafPtr 0#64 none (.leaf [(key, ())])) ∗ allocOps.pool b1) (by sep_perm) ?_
    refine sepConj_mono_left _ ?_
    refine pure_sepConj_intro_left ⟨hmap.1, hmap.2.1, hmap.2.2,
      BTreeRootInv_singleton StrictOrder.bv16 key ()⟩ ?_
    dsimp only
    rw [show (BTreeNode.leaf [(key, ())] : BTreeNode (BitVec 16) Unit).size = 1 by simp [BTreeNode.size]]
    exact sepExists_intro (fun rootPtr =>
      ptsToU64 mapPtr .full rootPtr ∗
      ptsToU64 (mapPtr + 8#64) .full 0#64 ∗
      ptsToU64 (mapPtr + 16#64) .full 1#64 ∗
      RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        rootPtr 0#64 none (.leaf [(key, ())])) leafPtr

/-! ## 5. Phase 2: Linear Key Scan (`blk 3..7`) & Tree Descent (`blk 2..9`) -/

/-- Exact comparison-code helper for `blk 4` (`cmp w12, w11; cset w11, hi; csinv w11, w11, wzr, hs; and w11, w11, #0xff`). -/
private theorem scan_cmp_code_eq (key cur : BitVec 16) :
    (StrictOrder.bv16.cmp key cur = .gt →
      ((if BitVec.ule (cur.zeroExtend 32) (key.zeroExtend 32) then
          (if BitVec.ule (key.zeroExtend 32) (cur.zeroExtend 32) then 0#32 else 1#32)
        else 4294967295#32) &&& 255#32) = 1#32) ∧
    (StrictOrder.bv16.cmp key cur = .eq →
      ((if BitVec.ule (cur.zeroExtend 32) (key.zeroExtend 32) then
          (if BitVec.ule (key.zeroExtend 32) (cur.zeroExtend 32) then 0#32 else 1#32)
        else 4294967295#32) &&& 255#32) = 0#32) ∧
    (StrictOrder.bv16.cmp key cur = .lt →
      ((if BitVec.ule (cur.zeroExtend 32) (key.zeroExtend 32) then
          (if BitVec.ule (key.zeroExtend 32) (cur.zeroExtend 32) then 0#32 else 1#32)
        else 4294967295#32) &&& 255#32) = 255#32) := by
  have h1 : (key.zeroExtend 32).toNat = key.toNat := by
    have := key.isLt; simp; omega
  have h2 : (cur.zeroExtend 32).toNat = cur.toNat := by
    have := cur.isLt; simp; omega
  refine ⟨fun hgt => ?_, fun heq => ?_, fun hlt => ?_⟩
  · have hltNat : cur.toNat < key.toNat := by
      have := (StrictOrder.bv16.gt_iff_lt key cur).mp hgt
      exact (StrictOrder.bv16_lt_iff cur key).mp this
    have hule1 : BitVec.ule (cur.zeroExtend 32) (key.zeroExtend 32) = true := by
      simp [BitVec.ule, h1, h2]; omega
    have hule2 : BitVec.ule (key.zeroExtend 32) (cur.zeroExtend 32) = false := by
      simp [BitVec.ule, h1, h2]; omega
    rw [hule1, hule2]; decide
  · have heqK : key = cur := (StrictOrder.bv16.cmp_eq_iff key cur).mp heq
    subst heqK
    have hule : BitVec.ule (key.zeroExtend 32) (key.zeroExtend 32) = true := by
      simp [BitVec.ule]
    rw [hule]; decide
  · have hltNat : key.toNat < cur.toNat := (StrictOrder.bv16_lt_iff key cur).mp hlt
    have hule : BitVec.ule (cur.zeroExtend 32) (key.zeroExtend 32) = false := by
      simp [BitVec.ule, h1, h2]; omega
    rw [hule]; simp only [Bool.false_eq_true, ↓reduceIte]; decide

/-- Inner key-scan loop (`blk 3..7`): scans `ks.drop j` from index `j`, matching
    `searchLinearGo StrictOrder.bv16 key j (ks.drop j)`. -/
private theorem search_linear_loop_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr w21Val rootPtr x29Val remHBv origHBv nodePtr : BitVec 64)
    (key : BitVec 16) (ks : List (BitVec 16)) (F : SepProp)
    (hkey : w21Val.truncate 16 = key)
    (hlen : ks.length ≤ BTREE_CAPACITY) :
    ∀ (rem : List (BitVec 16)) (j : Nat),
      ks.drop j = rem → j + rem.length = ks.length →
      ((searchLinearGo StrictOrder.bv16 key j rem).2 = true →
        (ptsTo (nodePtr + 12#64) .full (u16ListBytes ks) ∗ F) ⊢
        (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 10 []) →
      ((searchLinearGo StrictOrder.bv16 key j rem).2 = false →
        (ptsTo (nodePtr + 12#64) .full (u16ListBytes ks) ∗ F) ⊢
        (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 8
          [.int .w64 mapPtr, .int .w64 w21Val, .int .w64 rootPtr, .int .w64 x29Val,
           .int .w64 remHBv, .int .w64 origHBv, .int .w64 nodePtr,
           .int .w64 (BitVec.ofNat 64 ks.length), .int .w64 (nodePtr + 12#64),
           .int .w64 (BitVec.ofNat 64 (searchLinearGo StrictOrder.bv16 key j rem).1)]) →
      (ptsTo (nodePtr + 12#64) .full (u16ListBytes ks) ∗ F) ⊢
        (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 3
          [.int .w64 mapPtr, .int .w64 w21Val, .int .w64 rootPtr, .int .w64 x29Val,
           .int .w64 remHBv, .int .w64 origHBv, .int .w64 nodePtr,
           .int .w64 (BitVec.ofNat 64 (6 + j)), .int .w64 (BitVec.ofNat 64 (2 * rem.length)),
           .int .w64 (BitVec.ofNat 64 ks.length), .int .w64 (nodePtr + 12#64)] := by
  intro rem
  induction rem with
  | nil =>
      intro j _ hsum _ hNotFound
      have hjEq : j = ks.length := by simp at hsum; omega
      simp only [List.length_nil, Nat.mul_zero] at hNotFound ⊢
      prog_steps_block
      prog_steps_block
      rw [hjEq] at hNotFound
      exact hNotFound rfl
  | cons cur rest ih =>
      intro j hdrop hsum hFound hNotFound
      have hlen11 : ks.length ≤ 11 := hlen
      have hrestLe : rest.length ≤ 10 := by simp at hsum; omega
      have hjLt : j < ks.length := by simp at hsum; omega
      have hget : ks[j]'hjLt = cur := by
        have h := List.drop_eq_getElem_cons hjLt
        rw [hdrop] at h
        exact (List.cons.inj h).1.symm
      have hdropNext : ks.drop (j + 1) = rest := by
        have h := List.drop_eq_getElem_cons hjLt
        rw [hdrop] at h
        exact (List.cons.inj h).2.symm
      have hne0 : (BitVec.ofNat 64 (2 * (cur :: rest).length) == 0#64) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, List.length_cons] at ht
        rw [Nat.mod_eq_of_lt (by omega)] at ht
        omega
      prog_steps_block
      rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hsplit := ptsTo_u16ListBytes_split (nodePtr + 12#64) ks j hjLt (by omega)
      rw [hget] at hsplit
      have haddr : nodePtr + (BitVec.ofNat 64 (6 + j) <<< 1) =
          (nodePtr + 12#64) + BitVec.ofNat 64 (2 * j) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hrepack :
          (ptsTo (nodePtr + 12#64) .full (u16ListBytes (ks.take j)) ∗
           ptsToU16 (nodePtr + (BitVec.ofNat 64 (6 + j) <<< 1)) .full cur ∗
           ptsTo (nodePtr + 12#64 + BitVec.ofNat 64 (2 * (j + 1))) .full
             (u16ListBytes (ks.drop (j + 1)))) =
          ptsTo (nodePtr + 12#64) .full (u16ListBytes ks) := by
        rw [haddr]; exact hsplit.symm
      rw [← haddr] at hsplit
      ipm enter as [hks, hF]
      ipm have [hpre, [hcur, hsuf]] consuming hks by Entails.of_eq hsplit
      ipm exit
      prog_steps_block
      ipm enter as [_, [[[hF, hpre], hcur], hsuf]]
      ipm have hks consuming [hpre, hcur, hsuf] by Entails.of_eq hrepack
      ipm exit
      apply Entails.trans (sepConj_elim_right _ _)
      have hwKey : (w21Val.truncate 32) &&& 65535#32 = key.zeroExtend 32 := by
        rw [← hkey]
        apply BitVec.eq_of_toNat_eq
        change ((w21Val.toNat % 2 ^ 32) &&& (2 ^ 16 - 1)) = w21Val.toNat % 2 ^ 16
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 32)]
      have hcmp := scan_cmp_code_eq key cur
      have hx9Add : BitVec.ofNat 64 (6 + j) + 1#64 = BitVec.ofNat 64 (6 + (j + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      have hx10Sub : BitVec.ofNat 64 (2 * (cur :: rest).length) - 2#64 =
          BitVec.ofNat 64 (2 * rest.length) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
      have hjSub7 : BitVec.ofNat 64 (6 + j) + 1#64 - 7#64 = BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega
      rw [hwKey]
      cases hord : StrictOrder.bv16.cmp key cur with
      | gt =>
          have hcode := hcmp.1 hord
          rw [hcode]
          simp only [beq_self_eq_true, ↓reduceIte, hx9Add, hx10Sub]
          have hstep : searchLinearGo StrictOrder.bv16 key j (cur :: rest) =
              searchLinearGo StrictOrder.bv16 key (j + 1) rest := by
            simp only [searchLinearGo, hord]
          rw [hstep] at hFound hNotFound
          exact Entails.trans (by sep_perm) (ih (j + 1) hdropNext (by simp at hsum; omega) hFound hNotFound)
      | eq =>
          have hcode := hcmp.2.1 hord
          rw [hcode]
          simp only [show (0#32 == 1#32) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          have hstep : searchLinearGo StrictOrder.bv16 key j (cur :: rest) = (j, true) := by
            simp only [searchLinearGo, hord]
          rw [hstep] at hFound
          exact Entails.trans (by sep_perm) (hFound rfl)
      | lt =>
          have hcode := hcmp.2.2 hord
          rw [hcode]
          simp only [show (255#32 == 1#32) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          prog_steps_block
          rw [hjSub7]
          have hstep : searchLinearGo StrictOrder.bv16 key j (cur :: rest) = (j, false) := by
            simp only [searchLinearGo, hord]
          rw [hstep] at hNotFound
          exact Entails.trans (by sep_perm) (hNotFound rfl)

/-- Helper to pack `btreeInsertU16Post` on the "key already present" (`retVal = 1#64`) path. -/
private theorem btreeInsertU16Post_found {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (mapPtr rootPtr : BitVec 64)
    (h : Nat) (t : BTreeNode (BitVec 16) Unit) (key : BitVec 16) (b0 : B)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hinv : BTreeInv StrictOrder.bv16 true h t)
    (hfound : lookupList StrictOrder.bv16 t.toList key = some ()) :
    (ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none t ∗
     allocOps.pool b0) ⊢
      btreeInsertU16Post allocOps mapPtr (.root h t) key b0 1#64 := by
  unfold btreeInsertU16Post
  refine Entails.trans (Q := _) ?_ (sepExists_intro _ (.root h t))
  refine Entails.trans (Q := _) ?_ (sepExists_intro _ b0)
  have hrootInv : BTreeRootInv StrictOrder.bv16 (.root h t) := hinv
  have htoList : (BTreeRoot.root h t).toList =
      insertListSorted StrictOrder.bv16 (BTreeRoot.root h t).toList key () := by
    simp only [BTreeRoot.toList]
    exact (insertListSorted_unit_of_some hinv.2.2 hfound).symm
  have hp : (1#64 : BitVec 64) =
      (if (lookupList StrictOrder.bv16 (BTreeRoot.root h t).toList key).isSome then 1#64 else 0#64) ∧
    BTreeRootInv StrictOrder.bv16 (.root h t) ∧
    (BTreeRoot.root h t).toList =
      insertListSorted StrictOrder.bv16 (BTreeRoot.root h t).toList key () ∧
    (BTreeRoot.root h t).size =
      (if (lookupList StrictOrder.bv16 (BTreeRoot.root h t).toList key).isSome
       then (BTreeRoot.root h t).size else (BTreeRoot.root h t).size + 1) ∧
    BTreeAllocReach allocOps.allocStep b0 b0 := by
    refine ⟨by simp [BTreeRoot.toList, hfound], hrootInv, htoList,
      by simp [BTreeRoot.toList, hfound], BTreeAllocReach.refl b0⟩
  refine pure_sepConj_intro_left hp ?_
  refine Entails.trans (Q := RustBTreeSetU16At allocOps.block mapPtr (.root h t) ∗ allocOps.pool b0)
    ?_ Entails.rfl
  refine Entails.trans (Q :=
      (ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none t) ∗
      allocOps.pool b0) (by sep_perm) ?_
  refine sepConj_mono_left _ ?_
  unfold RustBTreeSetU16At RustBTreeSetAt RustBTreeAt
  refine pure_sepConj_intro_left ⟨hmap.1, hmap.2.1, hmap.2.2, hrootInv⟩ ?_
  dsimp only
  exact sepExists_intro (fun rp =>
    ptsToU64 mapPtr .full rp ∗
    ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
    ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
    RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rp 0#64 none t) rootPtr

/-- Helper to pack `btreeInsertU16Post` on any successful new-key insertion (`retVal = 0#64`). -/
private theorem btreeInsertU16Post_inserted {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (mapPtr rootPtr' : BitVec 64)
    (h h' : Nat) (t t' : BTreeNode (BitVec 16) Unit) (key : BitVec 16) (b0 b' : B)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hinv : BTreeInv StrictOrder.bv16 true h t)
    (habsent : lookupList StrictOrder.bv16 t.toList key = none)
    (hlen' : BTreeLenWf true t') (hh' : BTreeHeightWf h' t')
    (htoList' : t'.toList = insertListSorted StrictOrder.bv16 t.toList key ())
    (hreach : BTreeAllocReach allocOps.allocStep b0 b') :
    (ptsToU64 mapPtr .full rootPtr' ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h') ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (t.size + 1)) ∗
     RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr' 0#64 none t' ∗
     allocOps.pool b') ⊢
      btreeInsertU16Post allocOps mapPtr (.root h t) key b0 0#64 := by
  have hsort' : BTreeSorted StrictOrder.bv16 t' := by
    rw [BTreeSorted, htoList']
    exact insertListSorted_sorted StrictOrder.bv16 hinv.2.2 key ()
  have hinv' : BTreeRootInv StrictOrder.bv16 (.root h' t') := ⟨hlen', hh', hsort'⟩
  have hlenList : t'.toList.length = t.toList.length + 1 := by
    have h3 := insertListSorted_length StrictOrder.bv16 hinv.2.2 key ()
    rw [habsent] at h3
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h3
    rw [htoList', h3]
  have hsize' : t'.size = t.size + 1 := by
    rw [← btreeNode_toList_length_eq_size hlen', hlenList, btreeNode_toList_length_eq_size hinv.1]
  unfold btreeInsertU16Post
  refine Entails.trans (Q := _) ?_ (sepExists_intro _ (.root h' t'))
  refine Entails.trans (Q := _) ?_ (sepExists_intro _ b')
  have hp : (0#64 : BitVec 64) =
      (if (lookupList StrictOrder.bv16 (BTreeRoot.root h t).toList key).isSome then 1#64 else 0#64) ∧
    BTreeRootInv StrictOrder.bv16 (.root h' t') ∧
    (BTreeRoot.root h' t').toList =
      insertListSorted StrictOrder.bv16 (BTreeRoot.root h t).toList key () ∧
    (BTreeRoot.root h' t').size =
      (if (lookupList StrictOrder.bv16 (BTreeRoot.root h t).toList key).isSome
       then (BTreeRoot.root h t).size else (BTreeRoot.root h t).size + 1) ∧
    BTreeAllocReach allocOps.allocStep b0 b' := by
    refine ⟨by simp [BTreeRoot.toList, habsent], hinv', htoList',
      by simp [BTreeRoot.size, BTreeRoot.toList, habsent, hlenList], hreach⟩
  refine pure_sepConj_intro_left hp ?_
  refine Entails.trans (Q := RustBTreeSetU16At allocOps.block mapPtr (.root h' t') ∗ allocOps.pool b')
    ?_ Entails.rfl
  refine Entails.trans (Q :=
      (ptsToU64 mapPtr .full rootPtr' ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h') ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t'.size) ∗
       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr' 0#64 none t') ∗
      allocOps.pool b') (by rw [hsize']; sep_perm) ?_
  refine sepConj_mono_left _ ?_
  unfold RustBTreeSetU16At RustBTreeSetAt RustBTreeAt
  refine pure_sepConj_intro_left ⟨hmap.1, hmap.2.1, hmap.2.2, hinv'⟩ ?_
  dsimp only
  exact sepExists_intro (fun rp =>
    ptsToU64 mapPtr .full rp ∗
    ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h') ∗
    ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t'.size) ∗
    RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rp 0#64 none t') rootPtr'

/-- Phase 2 outer descent loop (`blk 2..9`): descends `remH` levels from `cur` to a leaf, building
    a `RustBTreeZipperAt` along the path. Returns `1#64` immediately if `key` is found in any node;
    otherwise hands off to `blk 15` at the target leaf. -/
private theorem descent_loop_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr w21Val rootPtr x29Val : BitVec 64) (h : Nat) (t : BTreeNode (BitVec 16) Unit)
    (key : BitVec 16) (b0 : B)
    (hkey : w21Val.truncate 16 = key)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hinv : BTreeInv StrictOrder.bv16 true h t)
    (hsizeLt : t.size < 2 ^ 64 - 1)
    (hpostFound : btreeInsertU16Post allocOps mapPtr (.root h t) key b0 1#64 ⊢ post [.int .w64 1#64])
    (hLeaf : ∀ (z : List (BTreeZipPtrFrame (BitVec 16) Unit)) (leafPtr : BitVec 64)
        (es : List (BitVec 16 × Unit)) (idx : Nat),
      z.length = h →
      BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf es) = t →
      BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure) →
      BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure) →
      (if (z.map BTreeZipPtrFrame.toPure).isEmpty then BTreeLenWf true (.leaf es) else BTreeLenWf false (.leaf es)) →
      idx ≤ es.length →
      lookupList StrictOrder.bv16 t.toList key = none →
      insertListSorted StrictOrder.bv16 t.toList key () =
        BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure) ++
          (es.take idx ++ (key, ()) :: es.drop idx) ++
          BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure) →
      (midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       allocOps.pool b0 ∗
       RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none leafPtr z ∗
       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf es)) ⊢
        (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 15
          [.int .w64 mapPtr, .int .w64 w21Val, .int .w64 rootPtr, .int .w64 x29Val,
           .int .w64 (BitVec.ofNat 64 h), .int .w64 leafPtr,
           .int .w64 (BitVec.ofNat 64 es.length), .int .w64 (leafPtr + 12#64),
           .int .w64 (BitVec.ofNat 64 idx)]) :
    ∀ (remH : Nat) (z : List (BTreeZipPtrFrame (BitVec 16) Unit)) (nodePtr : BitVec 64)
      (cur : BTreeNode (BitVec 16) Unit),
      remH + z.length = h →
      BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) cur = t →
      BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure) →
      BTreeZipper.HeightWf remH (z.map BTreeZipPtrFrame.toPure) →
      (if (z.map BTreeZipPtrFrame.toPure).isEmpty then BTreeLenWf true cur else BTreeLenWf false cur) →
      BTreeHeightWf remH cur →
      (∀ p ∈ BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure), StrictOrder.bv16.lt p.1 key) →
      (∀ p ∈ BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure), StrictOrder.bv16.lt key p.1) →
      (midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       allocOps.pool b0 ∗
       RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none nodePtr z ∗
       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         nodePtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) cur) ⊢
        (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 2
          [.int .w64 mapPtr, .int .w64 w21Val, .int .w64 rootPtr, .int .w64 x29Val,
           .int .w64 (BitVec.ofNat 64 remH), .int .w64 (BitVec.ofNat 64 h), .int .w64 nodePtr] := by
  intro remH
  induction remH with
  | zero =>
      intro z nodePtr cur hSum hPlug hLenZ hHeightZ hCurLen hCurH hLeftLt hRightGt
      cases cur with
      | internal es cs => exact False.elim (btreeHeightWf_zero_internal hCurH)
      | leaf es =>
          have hEsLen : es.length ≤ BTREE_CAPACITY := by
            have h1 : BTreeLenWf (if (z.map BTreeZipPtrFrame.toPure).isEmpty then true else false) (.leaf es) := by
              split at hCurLen <;> simp_all
            rw [btreeLenWf_leaf_iff] at h1; exact h1.2
          have hKsLen : (es.map Prod.fst).length ≤ BTREE_CAPACITY := by simp [hEsLen]
          have hOpen := (rustBTreeNodeAt_leaf_eq allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
              nodePtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es).trans
            (rustBTreeLeafAt_u16_eq allocOps.block nodePtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es)
          have hData := btreeNodeDataAt_u16_eq nodePtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es
          have hLen16 : (BitVec.ofNat 16 es.length).zeroExtend 64 = BitVec.ofNat 64 es.length :=
            bv16_zext64_ofNat es.length (by simp [BTREE_CAPACITY, BTREE_B] at hEsLen; omega)
          have hShl1 : (BitVec.ofNat 64 es.length &&& 4294967295#64) <<< 1 =
              BitVec.ofNat 64 (2 * (es.map Prod.fst).length) := by
            have h11 : es.length ≤ 11 := by simpa [BTREE_CAPACITY, BTREE_B] using hEsLen
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, List.length_map]
            rw [Nat.mod_eq_of_lt (by omega : es.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 4294967295 < 2 ^ 64),
              Nat.and_two_pow_sub_one_eq_mod es.length 32,
              Nat.mod_eq_of_lt (by omega : es.length < 2 ^ 32),
              Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : es.length * 2 ^ 1 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 * es.length < 2 ^ 64)]
            omega
          ipm enter as [halloca, [hm0, [hm8, [hm16, [hpool, [hzip, hnode]]]]]]
          ipm have [hblk, hdata] consuming hnode by Entails.of_eq hOpen
          ipm have [pure hwf, [[hpar, [hpidx, [hlenPtr, hpad]]], [hkeys, htail]]] consuming hdata by
            Entails.of_eq hData
          ipm exit
          prog_steps_block
          rw [hLen16, hShl1]
          let restF : SepProp :=
            (midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
             ptsToU64 mapPtr .full rootPtr ∗
             ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
             ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
             allocOps.pool b0 ∗
             RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none nodePtr z ∗
             allocOps.block nodePtr 40 ∗
             ptsToU64 nodePtr .full (zipHoleParent 0#64 z) ∗
             (match zipHoleParentIdx none z with
              | none => ptsToUninit (nodePtr + 8#64) 2
              | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx)) ∗
             ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 es.length) ∗
             ptsToUninit (nodePtr + 34#64) 6 ∗
             ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * es.length)) (2 * (BTREE_CAPACITY - es.length)))
          have hRepackNode :
              (ptsTo (nodePtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) ∗ restF) ⊢
              (midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
               ptsToU64 mapPtr .full rootPtr ∗
               ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
               ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
               allocOps.pool b0 ∗
               RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none nodePtr z ∗
               RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                 nodePtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf es)) := by
            rw [hOpen, hData]
            dsimp only [restF]
            exact Entails.trans (by cases zipHoleParentIdx none z <;> dsimp only <;> sep_perm)
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_right _ (pure_sepConj_intro_left hwf Entails.rfl))))))))
          have hDrop0 : (es.map Prod.fst).drop 0 = es.map Prod.fst := rfl
          apply Entails.trans (sepConj_elim_right _ _)
          refine Entails.trans (Q := ptsTo (nodePtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) ∗ restF)
            (by dsimp only [restF]; cases zipHoleParentIdx none z <;> dsimp only <;> sep_perm) ?_
          have hScan := search_linear_loop_wp (plCanon := plCanon) allocOps cfg ab post mapPtr w21Val
            rootPtr x29Val 0#64 (BitVec.ofNat 64 h) nodePtr key (es.map Prod.fst) restF hkey hKsLen
            (es.map Prod.fst) 0 hDrop0 (by simp) ?_ ?_
          · simpa only [List.length_map] using hScan
          · intro hFound
            refine Entails.trans hRepackNode ?_
            have hLookup := descent_found_lookup_some hLenZ hCurLen
              (by rw [hPlug]; exact hinv.2.2) (by simpa [searchLinear, BTreeNode.entries] using hFound)
            rw [hPlug] at hLookup
            have hPlugTree :
                (RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                   rootPtr 0#64 none nodePtr z ∗
                 RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                   nodePtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf es)) ⊢
                RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                  rootPtr 0#64 none t := by
              rw [← hPlug]
              exact rustBTreeZipperAt_plug allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                rootPtr 0#64 none z nodePtr (.leaf es)
            refine Entails.trans (Q :=
                midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
                (ptsToU64 mapPtr .full rootPtr ∗
                 ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
                 ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
                 RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                   rootPtr 0#64 none t ∗
                 allocOps.pool b0)) ?_ ?_
            · ipm enter as [halloca, [hm0, [hm8, [hm16, [hpool, [hzip, hnode]]]]]]
              ipm have hroot consuming [hzip, hnode] by hPlugTree
              ipm exit; sep_perm
            · exact ret_found_wp allocOps cfg ab post _
                (Entails.trans (btreeInsertU16Post_found allocOps mapPtr rootPtr h t key b0 hmap hinv hLookup)
                  hpostFound)
          · intro hNotFound
            refine Entails.trans hRepackNode ?_
            have hNF := descent_leaf_not_found_insert hLenZ (by rw [hPlug]; exact hinv.2.2)
              hLeftLt hRightGt (by simpa [searchLinear] using hNotFound)
            rw [hPlug] at hNF
            rcases hNF with ⟨hIdxLe, hLookupNone, hInsEq⟩
            prog_steps_block
            simp only [List.length_map]
            exact hLeaf z nodePtr es (searchLinear StrictOrder.bv16 (es.map Prod.fst) key).1
              (by omega) hPlug hLenZ hHeightZ hCurLen hIdxLe hLookupNone hInsEq
  | succ remH' ih =>
      intro z nodePtr cur hSum hPlug hLenZ hHeightZ hCurLen hCurH hLeftLt hRightGt
      cases cur with
      | leaf es => exact False.elim (btreeHeightWf_succ_leaf hCurH)
      | internal es cs =>
          have hLenC : BTreeLenWf (if (z.map BTreeZipPtrFrame.toPure).isEmpty then true else false)
              (.internal es cs) := by
            split at hCurLen <;> simp_all
          rw [btreeLenWf_internal_iff] at hLenC
          have hEsLen : es.length ≤ BTREE_CAPACITY := hLenC.2.1
          have hCsLen : cs.length = es.length + 1 := hLenC.2.2.1
          have hKsLen : (es.map Prod.fst).length ≤ BTREE_CAPACITY := by simp [hEsLen]
          have hOpen1 := rustBTreeNodeAt_internal_eq allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
            nodePtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es cs
          have hData := btreeNodeDataAt_u16_eq nodePtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es
          have hLen16 : (BitVec.ofNat 16 es.length).zeroExtend 64 = BitVec.ofNat 64 es.length :=
            bv16_zext64_ofNat es.length (by simp [BTREE_CAPACITY, BTREE_B] at hEsLen; omega)
          have hShl1 : (BitVec.ofNat 64 es.length &&& 4294967295#64) <<< 1 =
              BitVec.ofNat 64 (2 * (es.map Prod.fst).length) := by
            have h11 : es.length ≤ 11 := by simpa [BTREE_CAPACITY, BTREE_B] using hEsLen
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, List.length_map]
            rw [Nat.mod_eq_of_lt (by omega : es.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 4294967295 < 2 ^ 64),
              Nat.and_two_pow_sub_one_eq_mod es.length 32,
              Nat.mod_eq_of_lt (by omega : es.length < 2 ^ 32),
              Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : es.length * 2 ^ 1 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 * es.length < 2 ^ 64)]
            omega
          ipm enter as [halloca, [hm0, [hm8, [hm16, [hpool, [hzip, hnode]]]]]]
          ipm have ⟨cPtrs, hint⟩ consuming hnode by Entails.of_eq hOpen1
          ipm have [pure hwfInt, [hblk, [hdata, [hedges, [hetail, hch]]]]]
            consuming hint by Entails.of_eq (rustBTreeInternalAt_u16_eq allocOps.block nodePtr
              (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es cPtrs cs)
          ipm have [pure hwfData, [[hpar, [hpidx, [hlenPtr, hpad]]], [hkeys, htail]]]
            consuming hdata by Entails.of_eq hData
          ipm exit
          rcases hwfInt with ⟨hcPtrsLen, hcsLen', hptr64⟩
          rcases hwfData with ⟨hptrNe, hptrAl, _, heLen'⟩
          prog_steps_block
          rw [hLen16, hShl1]
          let restF : SepProp :=
            (midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
             ptsToU64 mapPtr .full rootPtr ∗
             ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
             ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
             allocOps.pool b0 ∗
             RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none nodePtr z ∗
             allocOps.block nodePtr 136 ∗
             ptsToU64 nodePtr .full (zipHoleParent 0#64 z) ∗
             (match zipHoleParentIdx none z with
              | none => ptsToUninit (nodePtr + 8#64) 2
              | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx)) ∗
             ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 es.length) ∗
             ptsToUninit (nodePtr + 34#64) 6 ∗
             ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * es.length)) (2 * (BTREE_CAPACITY - es.length)) ∗
             ptsTo (nodePtr + 40#64) .full (usizeListBytes cPtrs) ∗
             ptsToUninit (nodePtr + BitVec.ofNat 64 (40 + 8 * cPtrs.length)) (8 * (BTREE_MAX_EDGES - cPtrs.length)) ∗
             RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) nodePtr 0 cPtrs cs)
          have hRepackNode :
              (ptsTo (nodePtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) ∗ restF) ⊢
              (midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
               ptsToU64 mapPtr .full rootPtr ∗
               ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
               ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
               allocOps.pool b0 ∗
               RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none nodePtr z ∗
               RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                 nodePtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.internal es cs)) := by
            rw [hOpen1]
            have hIntPack :
                (allocOps.block nodePtr 136 ∗
                 ptsToU64 nodePtr .full (zipHoleParent 0#64 z) ∗
                 (match zipHoleParentIdx none z with
                  | none => ptsToUninit (nodePtr + 8#64) 2
                  | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx)) ∗
                 ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 es.length) ∗
                 ptsToUninit (nodePtr + 34#64) 6 ∗
                 ptsTo (nodePtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) ∗
                 ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * es.length)) (2 * (BTREE_CAPACITY - es.length)) ∗
                 ptsTo (nodePtr + 40#64) .full (usizeListBytes cPtrs) ∗
                 ptsToUninit (nodePtr + BitVec.ofNat 64 (40 + 8 * cPtrs.length)) (8 * (BTREE_MAX_EDGES - cPtrs.length)) ∗
                 RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) nodePtr 0 cPtrs cs) ⊢
                (∃ₛ cPtrs0, RustBTreeInternalAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                  nodePtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es cPtrs0 cs) := by
              refine Entails.trans (Q := RustBTreeInternalAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                  nodePtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es cPtrs cs)
                ?_ (sepExists_intro (fun cPtrs0 => RustBTreeInternalAt allocOps.block btreeLayoutU16Set
                  u16KeyRep (fun _ _ => emp) nodePtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es cPtrs0 cs) cPtrs)
              rw [rustBTreeInternalAt_u16_eq, hData]
              refine pure_sepConj_intro_left ⟨hcPtrsLen, hcsLen', hptr64⟩ ?_
              refine Entails.trans (Q := allocOps.block nodePtr 136 ∗
                  (((ptsToU64 nodePtr .full (zipHoleParent 0#64 z) ∗
                     (match zipHoleParentIdx none z with
                      | none => ptsToUninit (nodePtr + 8#64) 2
                      | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx)) ∗
                     ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 es.length) ∗
                     ptsToUninit (nodePtr + 34#64) 6) ∗
                    ptsTo (nodePtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) ∗
                    ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * es.length)) (2 * (BTREE_CAPACITY - es.length))) ∗
                   ptsTo (nodePtr + 40#64) .full (usizeListBytes cPtrs) ∗
                   ptsToUninit (nodePtr + BitVec.ofNat 64 (40 + 8 * cPtrs.length)) (8 * (BTREE_MAX_EDGES - cPtrs.length)) ∗
                   RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) nodePtr 0 cPtrs cs))
                (by cases zipHoleParentIdx none z <;> dsimp only <;> sep_perm) ?_
              refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
              refine Entails.trans (by cases zipHoleParentIdx none z <;> dsimp only <;> sep_perm)
                (pure_sepConj_intro_left ⟨hptrNe, hptrAl, by omega, heLen'⟩ Entails.rfl)
            dsimp only [restF]
            exact Entails.trans (by cases zipHoleParentIdx none z <;> dsimp only <;> sep_perm)
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_right _ hIntPack))))))
          have hDrop0 : (es.map Prod.fst).drop 0 = es.map Prod.fst := rfl
          apply Entails.trans (sepConj_elim_right _ _)
          refine Entails.trans (Q := ptsTo (nodePtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) ∗ restF)
            (by dsimp only [restF]; cases zipHoleParentIdx none z <;> dsimp only <;> sep_perm) ?_
          have hScan := search_linear_loop_wp (plCanon := plCanon) allocOps cfg ab post mapPtr w21Val
            rootPtr x29Val (BitVec.ofNat 64 (remH' + 1)) (BitVec.ofNat 64 h) nodePtr key (es.map Prod.fst)
            restF hkey hKsLen (es.map Prod.fst) 0 hDrop0 (by simp) ?_ ?_
          · simpa only [List.length_map] using hScan
          · intro hFound
            refine Entails.trans hRepackNode ?_
            have hLookup := descent_found_lookup_some hLenZ hCurLen
              (by rw [hPlug]; exact hinv.2.2) (by simpa [searchLinear, BTreeNode.entries] using hFound)
            rw [hPlug] at hLookup
            have hPlugTree :
                (RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                   rootPtr 0#64 none nodePtr z ∗
                 RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                   nodePtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.internal es cs)) ⊢
                RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                  rootPtr 0#64 none t := by
              rw [← hPlug]
              exact rustBTreeZipperAt_plug allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                rootPtr 0#64 none z nodePtr (.internal es cs)
            refine Entails.trans (Q :=
                midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
                (ptsToU64 mapPtr .full rootPtr ∗
                 ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
                 ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
                 RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                   rootPtr 0#64 none t ∗
                 allocOps.pool b0)) ?_ ?_
            · ipm enter as [halloca, [hm0, [hm8, [hm16, [hpool, [hzip, hnode]]]]]]
              ipm have hroot consuming [hzip, hnode] by hPlugTree
              ipm exit; sep_perm
            · exact ret_found_wp allocOps cfg ab post _
                (Entails.trans (btreeInsertU16Post_found allocOps mapPtr rootPtr h t key b0 hmap hinv hLookup)
                  hpostFound)
          · intro hNotFound
            have hhLe : h ≤ t.size := btreeHeightWf_le_size hinv.2.1 hinv.1
            have hRemLt : remH' + 1 < 2 ^ 64 := by omega
            have hRemNe0 : (BitVec.ofNat 64 (remH' + 1) == 0#64) = false := by
              rw [beq_eq_false_iff_ne]
              intro heq
              have ht := congrArg BitVec.toNat heq
              simp only [BitVec.toNat_ofNat] at ht
              rw [Nat.mod_eq_of_lt hRemLt] at ht; omega
            have hRemSub : BitVec.ofNat 64 (remH' + 1) - 1#64 = BitVec.ofNat 64 remH' := by
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_sub]; omega
            have hUnplug := descent_internal_unplug_wf hLenZ hHeightZ hCurLen hCurH
              (by rw [hPlug]; exact hinv.2.2) hLeftLt hRightGt
              (by simpa [searchLinear] using hNotFound)
            rcases hUnplug with ⟨hIdxLe, hIdxLtCs, hUnplugChild⟩
            let idx := (searchLinear StrictOrder.bv16 (es.map Prod.fst) key).1
            have hIdxLtPtrs : idx < cPtrs.length := by omega
            let childPtr := cPtrs[idx]'hIdxLtPtrs
            let child := cs[idx]'hIdxLtCs
            rcases hUnplugChild child rfl with
              ⟨hPlug', hLenZ', hHeightZ', hChildLen, hChildH, hLeftLt', hRightGt'⟩
            have hEdgeSplit := ptsTo_usizeListBytes_split (nodePtr + 40#64) cPtrs idx hIdxLtPtrs
              (by simp [BTREE_CAPACITY, BTREE_B] at hEsLen; omega)
            have hEdgeAddr : nodePtr + (BitVec.ofNat 64 idx <<< 3) + 40#64 =
                (nodePtr + 40#64) + BitVec.ofNat 64 (8 * idx) := by
              have h11 : es.length ≤ 11 := by simpa [BTREE_CAPACITY, BTREE_B] using hEsLen
              rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 idx <<< 3) 40#64, ← BitVec.add_assoc]
              congr 1
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
              rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.shiftLeft_eq,
                Nat.mod_eq_of_lt (by omega : idx * 2 ^ 3 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 8 * idx < 2 ^ 64)]
              omega
            have hEdgeRepack :
                (ptsTo (nodePtr + 40#64) .full (usizeListBytes (cPtrs.take idx)) ∗
                 ptsToU64 (nodePtr + (BitVec.ofNat 64 idx <<< 3) + 40#64) .full childPtr ∗
                 ptsTo (nodePtr + 40#64 + BitVec.ofNat 64 (8 * (idx + 1))) .full
                   (usizeListBytes (cPtrs.drop (idx + 1)))) =
                ptsTo (nodePtr + 40#64) .full (usizeListBytes cPtrs) := by
              rw [hEdgeAddr]; exact hEdgeSplit.symm
            rw [← hEdgeAddr] at hEdgeSplit
            prog_steps_block
            rw [hRemNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
            ipm enter as [hkeys, [halloca, [hm0, [hm8, [hm16, [hpool, [hzip, [hblk, [hpar, [hpidx, [hlenPtr, [htail, [hpad, [hedges, [hetail, hch]]]]]]]]]]]]]]]
            ipm have [hep, [hec, hes]] consuming hedges by Entails.of_eq hEdgeSplit
            ipm exit
            prog_steps_block
            rw [hRemSub]
            let f : BTreeZipPtrFrame (BitVec 16) Unit :=
              { nodePtr := nodePtr
                leftEntries := es.take idx
                rightEntries := es.drop idx
                leftChildPtrs := cPtrs.take idx
                rightChildPtrs := cPtrs.drop (idx + 1)
                leftChildren := cs.take idx
                rightChildren := cs.drop (idx + 1) }
            have hfEq := rustBTreeZipFrameAt_u16_eq allocOps.block (zipHoleParent 0#64 z)
              (zipHoleParentIdx none z) childPtr f
            have hEsSplit : f.leftEntries ++ f.rightEntries = es := List.take_append_drop idx es
            have hPtrsSplit : f.leftChildPtrs ++ childPtr :: f.rightChildPtrs = cPtrs := by
              have h1 := List.take_append_drop idx cPtrs
              rw [List.drop_eq_getElem_cons hIdxLtPtrs] at h1
              exact h1
            have hCsSplit : f.leftChildren ++ child :: f.rightChildren = cs := by
              have h1 := List.take_append_drop idx cs
              rw [List.drop_eq_getElem_cons hIdxLtCs] at h1
              exact h1
            have hHoleIdx : f.holeIdx = idx := by
              simp [BTreeZipPtrFrame.holeIdx, f, List.length_take]; omega
            have hChSplit :
                RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                  nodePtr 0 cPtrs cs =
                (RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                   nodePtr 0 f.leftChildPtrs f.leftChildren ∗
                 RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                   childPtr nodePtr (some idx) child ∗
                 RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                   nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren) := by
              conv => lhs; rw [← hPtrsSplit, ← hCsSplit]
              rw [rustBTreeChildrenAt_append _ _ _ _ _ _ _ _ _ _ (by simp [f, List.length_take]; omega)]
              rw [rustBTreeChildrenAt_cons]
              have h0 : 0 + f.leftChildPtrs.length = idx := by simp [f, List.length_take]; omega
              rw [h0, hHoleIdx]
            have hfPure :
                nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧ nodePtr.toNat + 136 ≤ 2 ^ 64 ∧
                f.leftChildPtrs.length = f.leftEntries.length ∧
                f.leftChildren.length = f.leftEntries.length ∧
                f.rightChildPtrs.length = f.rightEntries.length ∧
                f.rightChildren.length = f.rightEntries.length ∧
                (f.leftEntries ++ f.rightEntries).length ≤ 11 := by
              rw [hEsSplit]
              refine ⟨hptrNe, hptrAl, hptr64, ?_, ?_, ?_, ?_, hEsLen⟩ <;>
                simp [f, List.length_take, List.length_drop] <;> omega
            have hStepZip :
                (RustBTreeZipFrameAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                   (zipHoleParent 0#64 z) (zipHoleParentIdx none z) childPtr f ∗
                 RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                   rootPtr 0#64 none nodePtr z) ⊢
                RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                  rootPtr 0#64 none childPtr (f :: z) := Entails.rfl
            have hZipHolePar : zipHoleParent 0#64 (f :: z) = nodePtr := rfl
            have hZipHoleIdx : zipHoleParentIdx none (f :: z) = some idx := by
              simp [zipHoleParentIdx, hHoleIdx]
            have hBuildFrame :
                (allocOps.block nodePtr 136 ∗
                 ptsToU64 nodePtr .full (zipHoleParent 0#64 z) ∗
                 (match zipHoleParentIdx none z with
                  | none => ptsToUninit (nodePtr + 8#64) 2
                  | some i => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
                 ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 es.length) ∗
                 ptsToUninit (nodePtr + 34#64) 6 ∗
                 ptsTo (nodePtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) ∗
                 ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * es.length)) (2 * (BTREE_CAPACITY - es.length)) ∗
                 ptsTo (nodePtr + 40#64) .full (usizeListBytes cPtrs) ∗
                 ptsToUninit (nodePtr + BitVec.ofNat 64 (40 + 8 * cPtrs.length)) (8 * (BTREE_MAX_EDGES - cPtrs.length)) ∗
                 RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                   nodePtr 0 f.leftChildPtrs f.leftChildren ∗
                 RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                   nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren) ⊢
                RustBTreeZipFrameAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                  (zipHoleParent 0#64 z) (zipHoleParentIdx none z) childPtr f := by
              rw [hfEq, hEsSplit, hPtrsSplit, hData]
              refine pure_sepConj_intro_left ⟨?_, ?_, ?_, ?_, hptr64⟩ ?_
              · simp [f, List.length_take]; omega
              · simp [f, List.length_take]; omega
              · simp [f, List.length_drop]; omega
              · simp [f, List.length_drop]; omega
              · refine Entails.trans (Q := allocOps.block nodePtr 136 ∗
                    (((ptsToU64 nodePtr .full (zipHoleParent 0#64 z) ∗
                       (match zipHoleParentIdx none z with
                        | none => ptsToUninit (nodePtr + 8#64) 2
                        | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx)) ∗
                       ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 es.length) ∗
                       ptsToUninit (nodePtr + 34#64) 6) ∗
                      ptsTo (nodePtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) ∗
                      ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * es.length)) (2 * (BTREE_CAPACITY - es.length))) ∗
                     ptsTo (nodePtr + 40#64) .full (usizeListBytes cPtrs) ∗
                     ptsToUninit (nodePtr + BitVec.ofNat 64 (40 + 8 * cPtrs.length)) (8 * (BTREE_MAX_EDGES - cPtrs.length)) ∗
                     RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                       nodePtr 0 f.leftChildPtrs f.leftChildren ∗
                     RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                       nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren))
                  (by cases zipHoleParentIdx none z <;> dsimp only <;> sep_perm) ?_
                refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
                exact Entails.trans (by cases zipHoleParentIdx none z <;> dsimp only <;> sep_perm)
                  (pure_sepConj_intro_left ⟨hptrNe, hptrAl, by omega, heLen'⟩ Entails.rfl)
            have hPack :
                (□ emp ∗
                 ((((((((((((((((ptsTo (nodePtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) ∗
                  midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab) ∗
                  ptsToU64 mapPtr .full rootPtr) ∗
                  ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h)) ∗
                  ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size)) ∗
                  allocOps.pool b0) ∗
                  RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none nodePtr z) ∗
                  allocOps.block nodePtr 136) ∗
                  ptsToU64 nodePtr .full (zipHoleParent 0#64 z)) ∗
                  (match zipHoleParentIdx none z with
                   | none => ptsToUninit (nodePtr + 8#64) 2
                   | some i => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 i))) ∗
                  ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 es.length)) ∗
                  ptsToUninit (nodePtr + 34#64) 6) ∗
                  ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * es.length)) (2 * (BTREE_CAPACITY - es.length))) ∗
                  ptsToUninit (nodePtr + BitVec.ofNat 64 (40 + 8 * cPtrs.length)) (8 * (BTREE_MAX_EDGES - cPtrs.length))) ∗
                  RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) nodePtr 0 cPtrs cs) ∗
                  ptsTo (nodePtr + 40#64) .full (usizeListBytes (cPtrs.take idx))) ∗
                  ptsToU64 (nodePtr + (BitVec.ofNat 64 idx <<< 3) + 40#64) .full childPtr) ∗
                  ptsTo (nodePtr + 40#64 + BitVec.ofNat 64 (8 * (idx + 1))) .full (usizeListBytes (cPtrs.drop (idx + 1)))) ⊢
                (midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
                 ptsToU64 mapPtr .full rootPtr ∗
                 ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
                 ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
                 allocOps.pool b0 ∗
                 RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none childPtr (f :: z) ∗
                 RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                   childPtr (zipHoleParent 0#64 (f :: z)) (zipHoleParentIdx none (f :: z)) child) := by
              apply Entails.trans (sepConj_elim_right _ _)
              ipm enter as [[[[[[[[[[[[[[[[[hkeys, halloca], hm0], hm8], hm16], hpool], hzip], hblk], hpar], hpidx], hlenPtr], hpad], htail], hetail], hch], hep], hec], hes]
              ipm have hedges consuming [hep, hec, hes] by Entails.of_eq hEdgeRepack
              ipm have [hchL, [hchildNode, hchR]] consuming hch by Entails.of_eq hChSplit
              ipm have hframe consuming [hblk, hpar, hpidx, hlenPtr, hpad, hkeys, htail, hedges, hetail, hchL, hchR] by hBuildFrame
              ipm have hzip' consuming [hframe, hzip] by hStepZip
              ipm exit
              rw [hZipHolePar, hZipHoleIdx]
              sep_perm
            refine Entails.trans hPack ?_
            exact ih (f :: z) childPtr child (by simp; omega)
              (by simpa [f, BTreeZipPtrFrame.toPure, idx] using hPlug'.trans hPlug)
              (by simpa [f, BTreeZipPtrFrame.toPure, idx] using hLenZ')
              (by simpa [f, BTreeZipPtrFrame.toPure, idx] using hHeightZ')
              (by simpa using hChildLen) hChildH
              (by simpa [f, BTreeZipPtrFrame.toPure, idx] using hLeftLt')
              (by simpa [f, BTreeZipPtrFrame.toPure, idx] using hRightGt')

/-! ## 6. Phase 3: Non-Full Leaf Insert (`blk 15..18 -> 13`) -/

/-- Phase 3 (`blk 15..18 -> 13`): inserts `(key, ())` at `idx ≤ es.length` into a non-full leaf
    (`es.length < 11`), shifting `es.drop idx` right by 2 bytes via `memmove` if `idx < es.length`,
    writing `key` and `len + 1`, plugging the zipper, and incrementing `mapPtr.length`. -/
private theorem leaf_insert_nonfull_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr w21Val rootPtr x29Val leafPtr : BitVec 64) (h : Nat) (t : BTreeNode (BitVec 16) Unit)
    (key : BitVec 16) (b0 : B)
    (z : List (BTreeZipPtrFrame (BitVec 16) Unit)) (es : List (BitVec 16 × Unit)) (idx : Nat)
    (hkey : w21Val.truncate 16 = key)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hinv : BTreeInv StrictOrder.bv16 true h t)
    (hzLen : z.length = h)
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure))
    (hCurLen : if (z.map BTreeZipPtrFrame.toPure).isEmpty
               then BTreeLenWf true (.leaf es) else BTreeLenWf false (.leaf es))
    (hLt11 : es.length < BTREE_CAPACITY)
    (hIdxLe : idx ≤ es.length)
    (hAbsent : lookupList StrictOrder.bv16 t.toList key = none)
    (hInsEq : insertListSorted StrictOrder.bv16 t.toList key () =
      BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure) ++
        (es.take idx ++ (key, ()) :: es.drop idx) ++
        BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure))
    (hpost : btreeInsertU16Post allocOps mapPtr (.root h t) key b0 0#64 ⊢ post [.int .w64 0#64]) :
    (midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     allocOps.pool b0 ∗
     RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none leafPtr z ∗
     RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
       leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf es)) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 15
        [.int .w64 mapPtr, .int .w64 w21Val, .int .w64 rootPtr, .int .w64 x29Val,
         .int .w64 (BitVec.ofNat 64 h), .int .w64 leafPtr,
         .int .w64 (BitVec.ofNat 64 es.length), .int .w64 (leafPtr + 12#64),
         .int .w64 (BitVec.ofNat 64 idx)] := by
  have h11 : es.length < 11 := by simpa [BTREE_CAPACITY, BTREE_B] using hLt11
  let es' := es.take idx ++ (key, ()) :: es.drop idx
  have hEs'Len : es'.length = es.length + 1 := by
    simp [es', List.length_take, List.length_drop]; omega
  have hKs' : es'.map Prod.fst =
      (es.map Prod.fst).take idx ++ key :: (es.map Prod.fst).drop idx := by
    simp [es', List.map_take, List.map_drop]
  have hOpen := (rustBTreeNodeAt_leaf_eq allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
      leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es).trans
    (rustBTreeLeafAt_u16_eq allocOps.block leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es)
  have hData := btreeNodeDataAt_u16_eq leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es
  have hOpen' := (rustBTreeNodeAt_leaf_eq allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
      leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es').trans
    (rustBTreeLeafAt_u16_eq allocOps.block leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es')
  have hData' := btreeNodeDataAt_u16_eq leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es'
  ipm enter as [halloca, [hm0, [hm8, [hm16, [hpool, [hzip, hnode]]]]]]
  ipm have [hblk, hdata] consuming hnode by Entails.of_eq hOpen
  ipm have [pure hwf, [[hpar, [hpidx, [hlenPtr, hpad]]], [hkeys, htail]]] consuming hdata by
    Entails.of_eq hData
  ipm exit
  rcases hwf with ⟨hlNe, hlAl, hl64, _⟩
  have hUle11 : BitVec.ule 11#32 (BitVec.truncate 32 (BitVec.ofNat 64 es.length)) = false := by
    simp [BitVec.ule]; omega
  prog_steps_block
  rw [hUle11]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Split keys at `idx` and split trailing uninit into `2` bytes + remaining `2 * (10 - es.length)`
  have hKsSplit := ptsTo_u16ListBytes_split_at (leafPtr + 12#64) (es.map Prod.fst) idx
    (by simp; omega) (by simp; omega)
  have hTailSplit : ptsToUninit (leafPtr + BitVec.ofNat 64 (12 + 2 * es.length)) (2 * (BTREE_CAPACITY - es.length)) =
      (ptsToUninit (leafPtr + BitVec.ofNat 64 (12 + 2 * es.length)) 2 ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (12 + 2 * (es.length + 1))) (2 * (BTREE_CAPACITY - (es.length + 1)))) := by
    have h1 : 2 * (BTREE_CAPACITY - es.length) = 2 + 2 * (BTREE_CAPACITY - (es.length + 1)) := by
      simp [BTREE_CAPACITY, BTREE_B]; omega
    rw [h1, ptsToUninit_split (leafPtr + BitVec.ofNat 64 (12 + 2 * es.length)) 2
      (2 * (BTREE_CAPACITY - (es.length + 1))) (by simp [BTREE_CAPACITY, BTREE_B]; omega)]
    congr 2
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hAddrIdx : leafPtr + 12#64 + (BitVec.ofNat 64 idx <<< 1) =
      leafPtr + 12#64 + BitVec.ofNat 64 (2 * idx) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : idx * 2 ^ 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 * idx < 2 ^ 64)]
    omega
  have hLenAdd : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 es.length) + 1#32) =
      BitVec.ofNat 16 es'.length := by
    rw [hEs'Len]; apply BitVec.eq_of_toNat_eq; simp
  have hFinish :
      (midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       allocOps.pool b0 ∗
       RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none leafPtr z ∗
       allocOps.block leafPtr 40 ∗
       ptsToU64 leafPtr .full (zipHoleParent 0#64 z) ∗
       (match zipHoleParentIdx none z with
        | none => ptsToUninit (leafPtr + 8#64) 2
        | some i => ptsToU16 (leafPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
       ptsToU16 (leafPtr + 10#64) .full (BitVec.ofNat 16 es.length) ∗
       ptsToUninit (leafPtr + 34#64) 6 ∗
       ptsTo (leafPtr + 12#64) .full (u16ListBytes ((es.map Prod.fst).take idx)) ∗
       ptsToUninit (leafPtr + 12#64 + BitVec.ofNat 64 (2 * idx)) 2 ∗
       ptsTo (leafPtr + 12#64 + BitVec.ofNat 64 (2 * (idx + 1))) .full
         (u16ListBytes ((es.map Prod.fst).drop idx)) ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (12 + 2 * (es.length + 1)))
         (2 * (BTREE_CAPACITY - (es.length + 1)))) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 18
        [.int .w64 mapPtr, .int .w64 w21Val, .int .w64 leafPtr,
         .int .w64 (BitVec.ofNat 64 es.length), .int .w64 (leafPtr + 12#64),
         .int .w64 (BitVec.ofNat 64 idx)] := by
    rw [← hAddrIdx]
    prog_steps_block
    rw [hLenAdd, hkey]
    -- Repack keys' = take idx ++ [key] ++ drop idx
    have hKeysRepack :
        (ptsTo (leafPtr + 12#64) .full (u16ListBytes ((es.map Prod.fst).take idx)) ∗
         ptsToU16 (leafPtr + 12#64 + (BitVec.ofNat 64 idx <<< 1)) .full key ∗
         ptsTo (leafPtr + 12#64 + BitVec.ofNat 64 (2 * (idx + 1))) .full
           (u16ListBytes ((es.map Prod.fst).drop idx))) =
        ptsTo (leafPtr + 12#64) .full (u16ListBytes (es'.map Prod.fst)) := by
      have hsp := ptsTo_u16ListBytes_split (leafPtr + 12#64) (es'.map Prod.fst) idx
        (by rw [List.length_map, hEs'Len]; omega) (by rw [List.length_map, hEs'Len]; omega)
      have htake : (es'.map Prod.fst).take idx = (es.map Prod.fst).take idx := by
        rw [hKs', List.take_append_of_le_length (by simp [List.length_take]; omega), List.take_take]
        simp
      have hget : (es'.map Prod.fst)[idx]'(by rw [List.length_map, hEs'Len]; omega) = key := by
        have hlenT : ((es.map Prod.fst).take idx).length = idx := by simp [List.length_take]; omega
        simp only [hKs', List.getElem_append_right (by omega : ((es.map Prod.fst).take idx).length ≤ idx),
          hlenT, Nat.sub_self, List.getElem_cons_zero]
      have hdrop : (es'.map Prod.fst).drop (idx + 1) = (es.map Prod.fst).drop idx := by
        rw [hKs', List.drop_append]
        have hlenT : ((es.map Prod.fst).take idx).length = idx := by simp [List.length_take]; omega
        rw [hlenT, List.drop_eq_nil_of_le (by omega), List.nil_append]
        simp
      rw [htake, hget, hdrop, ← hAddrIdx] at hsp
      exact hsp.symm
    let t' := BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf es')
    have hCurLen' : if (z.map BTreeZipPtrFrame.toPure).isEmpty
        then BTreeLenWf true (.leaf es') else BTreeLenWf false (.leaf es') := by
      cases hz : z.map BTreeZipPtrFrame.toPure with
      | nil =>
          simp only [hz, List.isEmpty_nil, ↓reduceIte] at hCurLen ⊢
          rw [btreeLenWf_leaf_iff]
          exact ⟨trivial, by simp [BTREE_CAPACITY, BTREE_B, hEs'Len]; omega⟩
      | cons _ _ =>
          simp only [hz, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hCurLen ⊢
          rw [btreeLenWf_leaf_iff] at hCurLen ⊢
          exact ⟨by simp [BTREE_MIN_LEN, BTREE_B, hEs'Len] at hCurLen ⊢; omega,
                 by simp [BTREE_CAPACITY, BTREE_B, hEs'Len]; omega⟩
    have hLen' : BTreeLenWf true t' := BTreeZipper.lenWf_plug _ _ hLenZ hCurLen'
    have hHeight' : BTreeHeightWf h t' := by
      have h1 := BTreeZipper.heightWf_plug (z.map BTreeZipPtrFrame.toPure) 0 (.leaf es') hHeightZ
        (btreeHeightWf_leaf es')
      have heq : 0 + (z.map BTreeZipPtrFrame.toPure).length = h := by simp [hzLen]
      rwa [heq] at h1
    have hToList' : t'.toList = insertListSorted StrictOrder.bv16 t.toList key () := by
      have hfrm := BTreeZipper.frame_lengths_of_lenWf hLenZ
      rw [hInsEq]
      simpa [t', BTreeNode.toList_leaf, es'] using
        BTreeZipper.toList_plug (z.map BTreeZipPtrFrame.toPure) (.leaf es')
          (fun f hf => (hfrm f hf).1)
    have hPackLeaf' :
        (allocOps.block leafPtr 40 ∗
         ptsToU64 leafPtr .full (zipHoleParent 0#64 z) ∗
         (match zipHoleParentIdx none z with
          | none => ptsToUninit (leafPtr + 8#64) 2
          | some i => ptsToU16 (leafPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
         ptsToU16 (leafPtr + 10#64) .full (BitVec.ofNat 16 es'.length) ∗
         ptsToUninit (leafPtr + 34#64) 6 ∗
         ptsTo (leafPtr + 12#64) .full (u16ListBytes (es'.map Prod.fst)) ∗
         ptsToUninit (leafPtr + BitVec.ofNat 64 (12 + 2 * es'.length)) (2 * (BTREE_CAPACITY - es'.length))) ⊢
        RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
          leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf es') := by
      rw [hOpen', hData']
      exact Entails.trans (by cases zipHoleParentIdx none z <;> dsimp only <;> sep_perm)
        (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hlNe, hlAl, hl64, by omega⟩ Entails.rfl))
    have hPlugTree' :
        (RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none leafPtr z ∗
         RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
           leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf es')) ⊢
        RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
          rootPtr 0#64 none t' :=
      rustBTreeZipperAt_plug allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        rootPtr 0#64 none z leafPtr (.leaf es')
    refine Entails.trans (Q :=
        midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
        ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
        (ptsToU64 mapPtr .full rootPtr ∗
         ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
         RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none t' ∗
         allocOps.pool b0)) ?_ ?_
    · rw [← hEs'Len]
      ipm enter as [hlenCell0, [hkeyCell0, [halloca, [hm0, [hm8, [hm16, [hpool, [hzip, [hblk, [hpar, [hpidx, [hpad, [hkPre, [hkSuf, htail']]]]]]]]]]]]]]
      ipm have hlenCell consuming hlenCell0 by
        (Entails.rfl : _ ⊢ ptsToU16 (leafPtr + 10#64) .full (BitVec.ofNat 16 es'.length))
      ipm have hkeyCell consuming hkeyCell0 by
        (Entails.rfl : _ ⊢ ptsToU16 (leafPtr + 12#64 + (BitVec.ofNat 64 idx <<< 1)) .full key)
      ipm have hkeys' consuming [hkPre, hkeyCell, hkSuf] by Entails.of_eq hKeysRepack
      ipm have hleaf' consuming [hblk, hpar, hpidx, hlenCell, hpad, hkeys', htail'] by hPackLeaf'
      ipm have hroot' consuming [hzip, hleaf'] by hPlugTree'
      ipm exit
      sep_perm
    · exact ret_inc_len_wp allocOps cfg ab post mapPtr t.size _
        (Entails.trans (by sep_perm)
          (Entails.trans (btreeInsertU16Post_inserted allocOps mapPtr rootPtr h h t t' key b0 b0
            hmap hinv hAbsent hLen' hHeight' hToList' (BTreeAllocReach.refl b0)) hpost))
  -- Now step `blk 16`: branch on `idx < es.length` vs `idx = es.length`
  prog_steps_block
  apply Entails.trans (sepConj_elim_right _ _)
  by_cases hlt : idx < es.length
  · have hUle : BitVec.ule (BitVec.ofNat 64 es.length) (BitVec.ofNat 64 idx) = false := by
      simp [BitVec.ule]; omega
    rw [hUle]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hSrcAddr : leafPtr + 12#64 + BitVec.ofNat 64 (2 * idx) +
        BitVec.ofNat 64 (u16ListBytes ((es.map Prod.fst).drop idx)).length =
        leafPtr + BitVec.ofNat 64 (12 + 2 * es.length) := by
      rw [u16ListBytes_length, List.length_drop, List.length_map, BitVec.add_assoc, BitVec.add_assoc]
      congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    have hDstAddr : leafPtr + 12#64 + BitVec.ofNat 64 (2 * idx) + BitVec.ofNat 64 2 =
        leafPtr + 12#64 + BitVec.ofNat 64 (2 * (idx + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    have hBase64 : (leafPtr + 12#64 + BitVec.ofNat 64 (2 * idx)).toNat +
        ((u16ListBytes ((es.map Prod.fst).drop idx)).length + 2) ≤ 2 ^ 64 := by
      rw [u16ListBytes_length, List.length_drop, List.length_map]
      have h1 : (leafPtr + 12#64 + BitVec.ofNat 64 (2 * idx)).toNat = leafPtr.toNat + 12 + 2 * idx := by
        simp [BitVec.toNat_add]; omega
      omega
    have hSubLen : ((BitVec.ofNat 64 es.length - BitVec.ofNat 64 idx) <<< 1).toNat =
        (u16ListBytes ((es.map Prod.fst).drop idx)).length := by
      rw [u16ListBytes_length, List.length_drop, List.length_map]
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have hmod : (2 ^ 64 - idx % 2 ^ 64 + es.length % 2 ^ 64) % 2 ^ 64 = es.length - idx := by omega
      rw [hmod, Nat.shiftLeft_eq]; omega
    have hPureMove :
        (leafPtr + 12#64 + BitVec.ofNat 64 (2 * idx) + 2#64 =
          leafPtr + 12#64 + BitVec.ofNat 64 (2 * idx) + BitVec.ofNat 64 2) ∧
        (leafPtr + 12#64 + BitVec.ofNat 64 (2 * idx) = leafPtr + 12#64 + BitVec.ofNat 64 (2 * idx)) ∧
        (((BitVec.ofNat 64 es.length - BitVec.ofNat 64 idx) <<< 1).toNat =
          (u16ListBytes ((es.map Prod.fst).drop idx)).length) ∧
        (u16ListBytes ((es.map Prod.fst).drop idx)).length < 2 ^ 63 ∧
        (leafPtr + 12#64 + BitVec.ofNat 64 (2 * idx)).toNat +
          ((u16ListBytes ((es.map Prod.fst).drop idx)).length + 2) ≤ 2 ^ 64 :=
      ⟨rfl, rfl, hSubLen, by rw [u16ListBytes_length, List.length_drop, List.length_map]; omega, hBase64⟩
    ipm enter as [[[[[[[[[[[[halloca, hm0], hm8], hm16], hpool], hzip], hblk], hpar], hpidx], hlenPtr], hpad], hkeys], htail]
    ipm have [hkPre, hkSuf] consuming hkeys by Entails.of_eq hKsSplit
    ipm have [ht2, htail'] consuming htail by Entails.of_eq hTailSplit
    ipm exit
    prog_steps_block
    rw [hAddrIdx]
    rw [← hSrcAddr]
    refine Entails.trans (pure_sepConj_intro_left hPureMove Entails.rfl) ?_
    prog_ext_call! (ins16Ext_memmove allocOps (leafPtr + 12#64 + BitVec.ofNat 64 (2 * idx))
      (u16ListBytes ((es.map Prod.fst).drop idx)) 2) => _
    simp only [wpOps, wpTerm, List.map]
    ipm enter as [⟨stale, [pure hStaleLen, [hStale, hkShifted]]⟩,
      [pure _, [_, [[[[[[[[[[[halloca, hm0], hm8], hm16], hpool], hzip], hblk], hpar], hpidx], hlenPtr], hpad], hkPre], htail']]]
    ipm update hcell consuming hStale by stackFrame_ptsTo_to_uninit_len hStaleLen
    ipm exit
    rw [hDstAddr] at *
    refine Entails.trans ?_ hFinish
    apply Entails.trans (sepConj_elim_right _ _)
    cases zipHoleParentIdx none z <;> dsimp only <;> sep_perm
  · have hEq : idx = es.length := by omega
    subst hEq
    have hUle : BitVec.ule (BitVec.ofNat 64 es.length) (BitVec.ofNat 64 es.length) = true := by
      simp [BitVec.ule]
    rw [hUle]; simp only [↓reduceIte]
    have hTakeAll : (es.map Prod.fst).take es.length = es.map Prod.fst := List.take_of_length_le (by simp)
    have hDropNil : (es.map Prod.fst).drop es.length = [] := by simp
    have hAddrEnd : leafPtr + BitVec.ofNat 64 (12 + 2 * es.length) =
        leafPtr + 12#64 + BitVec.ofNat 64 (2 * es.length) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    have hEmpDrop : ptsTo (leafPtr + 12#64 + BitVec.ofNat 64 (2 * (es.length + 1))) .full
        (u16ListBytes ((es.map Prod.fst).drop es.length)) = emp := by
      rw [hDropNil]; exact ptsTo_nil _ _
    ipm enter as [[[[[[[[[[[[halloca, hm0], hm8], hm16], hpool], hzip], hblk], hpar], hpidx], hlenPtr], hpad], hkeys], htail]
    ipm have [ht2, htail'] consuming htail by Entails.of_eq hTailSplit
    ipm exit
    refine Entails.trans ?_ hFinish
    rw [hTakeAll, hEmpDrop, hAddrEnd]
    cases zipHoleParentIdx none z <;> dsimp only <;> sep_perm

/-! ## 7. Stack-Slot Invariant & Phase 4: Full Leaf Split (`blk 15 [full]..31`) -/

/-- Local stack-alloca layout once the original tree height `origH` is spilled to `[sp + 8]`. -/
private def ins16StackWithH (ab : AllocaId → BitVec 64) (origH : Nat) : SepProp :=
  ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗
  ptsToUninit (ab 0) 8 ∗
  ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 origH) ∗
  ptsToUninit (ab 0 + 16#64) 8 ∗
  ptsToUninit (ab 0 + 24#64) 4 ∗
  ptsToUninit (ab 0 + 28#64) 4 ∗
  ptsToUninit (ab 0 + 32#64) 4 ∗
  ptsToUninit (ab 0 + 36#64) 4 ∗
  ptsToUninit (ab 0 + 40#64) 8

private theorem ins16Alloca_eq (ab : AllocaId → BitVec 64) :
    midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab =
      (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ins16StackSlots (ab 0) ∗ emp) := by
  have hAllocas : btreeInsertU16_l2.allocas = [{ size := 48, align := 16 }] := rfl
  unfold midAllocaRes
  rw [hAllocas]
  change (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp) = _
  rw [ins16StackSlots_of_uninit]

private theorem ins16StackWithH_to_alloca (ab : AllocaId → BitVec 64) (origH : Nat) :
    ins16StackWithH ab origH ⊢
      |==> midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab := by
  have hUn : ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 origH) ⊢
      |==> ptsToUninit (ab 0 + 8#64) 8 :=
    AtomSep.ptsToU64_to_uninit (ab 0 + 8#64) (BitVec.ofNat 64 origH)
  rw [ins16Alloca_eq]
  unfold ins16StackWithH ins16StackSlots
  refine pure_sepConj_elim_left fun hnw => ?_
  refine Entails.trans (Q := |==> (ptsToUninit (ab 0 + 8#64) 8 ∗
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗
       ptsToUninit (ab 0 + 28#64) 4 ∗ ptsToUninit (ab 0 + 32#64) 4 ∗
       ptsToUninit (ab 0 + 36#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 8))) ?_ ?_
  · exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hUn) (bupd_frame_r _ _))
  · exact bupd_mono (pure_sepConj_intro_left hnw (by sep_perm))

private theorem u16_med_suf_to_uninit (nodePtr : BitVec 64) (splitIdx : Nat) (medKey : BitVec 16)
    (suf : List (BitVec 16)) (hSp : splitIdx ≤ 10) (hSufLen : suf.length = 10 - splitIdx) :
    (ptsToU16 (nodePtr + 12#64 + BitVec.ofNat 64 (2 * splitIdx)) .full medKey ∗
     ptsTo (nodePtr + 12#64 + BitVec.ofNat 64 (2 * (splitIdx + 1))) .full (u16ListBytes suf) ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * 11)) 0) ⊢
    |==> ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * splitIdx)) (2 * (BTREE_CAPACITY - splitIdx)) := by
  have hMed : ptsToU16 (nodePtr + 12#64 + BitVec.ofNat 64 (2 * splitIdx)) .full medKey ⊢
      |==> ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * splitIdx)) 2 := by
    have ha : nodePtr + 12#64 + BitVec.ofNat 64 (2 * splitIdx) =
        nodePtr + BitVec.ofNat 64 (12 + 2 * splitIdx) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    rw [ha]; exact stackFrame_ptsTo_to_uninit_len (by simp [Arm64.leBytes16])
  have hSuf : ptsTo (nodePtr + 12#64 + BitVec.ofNat 64 (2 * (splitIdx + 1))) .full (u16ListBytes suf) ⊢
      |==> ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * splitIdx) + BitVec.ofNat 64 2) (2 * (10 - splitIdx)) := by
    have ha : nodePtr + 12#64 + BitVec.ofNat 64 (2 * (splitIdx + 1)) =
        nodePtr + BitVec.ofNat 64 (12 + 2 * splitIdx) + BitVec.ofNat 64 2 := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    rw [ha]; exact stackFrame_ptsTo_to_uninit_len (by rw [u16ListBytes_length, hSufLen])
  have hJoin :
      (ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * splitIdx)) 2 ∗
       ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * splitIdx) + BitVec.ofNat 64 2) (2 * (10 - splitIdx))) =
      ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * splitIdx)) (2 * (BTREE_CAPACITY - splitIdx)) := by
    have hsum : 2 * (BTREE_CAPACITY - splitIdx) = 2 + 2 * (10 - splitIdx) := by
      simp [BTREE_CAPACITY, BTREE_B]; omega
    rw [hsum, ptsToUninit_split _ 2 (2 * (10 - splitIdx)) (by omega)]
  have hZero : ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * 11)) 0 = emp :=
    ptsToUninit_zero _
  rw [hZero]
  refine Entails.trans (by sep_perm : _ ⊢
      ptsToU16 (nodePtr + 12#64 + BitVec.ofNat 64 (2 * splitIdx)) .full medKey ∗
      ptsTo (nodePtr + 12#64 + BitVec.ofNat 64 (2 * (splitIdx + 1))) .full (u16ListBytes suf)) ?_
  refine Entails.trans (sepConj_mono hMed hSuf) ?_
  refine Entails.trans (bupd_sepConj _ _) ?_
  exact bupd_mono (Entails.of_eq hJoin)

private theorem bv64_add_not_small (n : Nat) (hn : n < 11) :
    BitVec.ofNat 64 11 + ~~~(BitVec.ofNat 64 n) = BitVec.ofNat 64 (10 - n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 11 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 10 - n < 2 ^ 64)]
  omega

/-- Phase 4 (`blk 15 [full]..31`): splits a full `11`-entry leaf using Rust 1.98.1 `split_point`,
    allocates a `40`-byte right sibling leaf, copies right-half keys via `memcpy`, inserts `key`
    into the selected half (with optional `memmove`), and transfers to `blk 54` (when `z = []`) or
    `blk 33` (when `z = f :: rest`). -/
private theorem leaf_split_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr w21Val rootPtr x29Val leafPtr : BitVec 64) (h : Nat) (t : BTreeNode (BitVec 16) Unit)
    (key : BitVec 16) (b0 : B)
    (z : List (BTreeZipPtrFrame (BitVec 16) Unit)) (es : List (BitVec 16 × Unit)) (idx : Nat)
    (hkey : w21Val.truncate 16 = key)
    (hLen11 : es.length = 11)
    (hIdxLe : idx ≤ 11)
    (hcan40 : allocOps.canAlloc b0 40)
    (hNextBudget : ∀ b1, allocOps.allocStep b0 40 b1 →
      BTreeCanAllocInternals allocOps.canAlloc allocOps.allocStep (z.length + 1) b1)
    (hRootSplit : ∀ (rightPtr : BitVec 64) (medKey : BitVec 16)
        (leftNode rightNode : BTreeNode (BitVec 16) Unit) (b1 : B),
      z = [] →
      allocOps.allocStep b0 40 b1 →
      BTreeCanAllocInternals allocOps.canAlloc allocOps.allocStep 1 b1 →
      leftNode.toList ++ (medKey, ()) :: rightNode.toList =
        es.take idx ++ (key, ()) :: es.drop idx →
      BTreeLenWf false leftNode → BTreeLenWf false rightNode →
      BTreeHeightWf 0 leftNode → BTreeHeightWf 0 rightNode →
      (ins16StackWithH ab h ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       allocOps.pool b1 ∗
       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none leftNode ∗
       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightPtr 0#64 none rightNode) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 55
        [.int .w64 mapPtr, .int .w64 rootPtr, .int .w64 rightPtr,
         .int .w64 0#64, .int .w64 (BitVec.zeroExtend 64 medKey)])
    (hAscend : ∀ (f : BTreeZipPtrFrame (BitVec 16) Unit) (rest : List (BTreeZipPtrFrame (BitVec 16) Unit))
        (rightPtr : BitVec 64) (medKey : BitVec 16)
        (leftNode rightNode : BTreeNode (BitVec 16) Unit) (b1 : B),
      z = f :: rest →
      allocOps.allocStep b0 40 b1 →
      BTreeCanAllocInternals allocOps.canAlloc allocOps.allocStep ((f :: rest).length + 1) b1 →
      leftNode.toList ++ (medKey, ()) :: rightNode.toList =
        es.take idx ++ (key, ()) :: es.drop idx →
      BTreeLenWf false leftNode → BTreeLenWf false rightNode →
      BTreeHeightWf 0 leftNode → BTreeHeightWf 0 rightNode →
      (ins16StackWithH ab h ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       allocOps.pool b1 ∗
       RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         rootPtr 0#64 none leafPtr (f :: rest) ∗
       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         leafPtr f.nodePtr (some f.holeIdx) leftNode ∗
       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         rightPtr 0#64 none rightNode) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 33
        [.int .w64 mapPtr, .int .w64 rootPtr, .int .w64 x29Val,
         .int .w64 f.nodePtr, .int .w64 leafPtr, .int .w64 rightPtr,
         .int .w64 0#64, .int .w64 (BitVec.zeroExtend 64 medKey)]) :
    (midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     allocOps.pool b0 ∗
     RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none leafPtr z ∗
     RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
       leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf es)) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 15
        [.int .w64 mapPtr, .int .w64 w21Val, .int .w64 rootPtr, .int .w64 x29Val,
         .int .w64 (BitVec.ofNat 64 h), .int .w64 leafPtr,
         .int .w64 (BitVec.ofNat 64 es.length), .int .w64 (leafPtr + 12#64),
         .int .w64 (BitVec.ofNat 64 idx)] := by
  have hUle11 : BitVec.ule 11#32 (BitVec.truncate 32 (BitVec.ofNat 64 es.length)) = true := by
    rw [hLen11]; decide
  prog_steps_block
  rw [hUle11]; simp only [↓reduceIte]
  ipm enter as [halloca, [hm0, [hm8, [hm16, [hpool, [hzip, hnode]]]]]]
  ipm have [pure hAbNw, [hslots, hemp]] consuming halloca by Entails.of_eq (ins16Alloca_eq ab)
  ipm have [hs0, [hs8, [hs16, [hs24, [hs28, [hs32, [hs36, hs40]]]]]]] consuming hslots by
    (Entails.rfl : ins16StackSlots (ab 0) ⊢ _)
  ipm exit
  prog_steps_block
  -- Unified post-dispatch proof starting at `blk 26` for `(goRight, splitIdx, newIdx) = rustSplitParams idx`
  let goRight := (rustSplitParams idx).1
  let splitIdx := (rustSplitParams idx).2.1
  let newIdx := (rustSplitParams idx).2.2
  have hParamsBounds :
      (4 ≤ splitIdx ∧ splitIdx ≤ 6) ∧
      (if goRight then newIdx ≤ 10 - splitIdx else newIdx ≤ splitIdx) := by
    dsimp only [goRight, splitIdx, newIdx, rustSplitParams]
    by_cases h1 : idx < 5
    · simp [h1]; omega
    · by_cases h2 : idx = 5
      · simp [h2]
      · by_cases h3 : idx = 6
        · simp [h3]
        · simp [h1, h2, h3]; omega
  rcases hParamsBounds with ⟨⟨hSpGe4, hSpLe6⟩, hNewLe⟩
  have hBlk26 :
      (ins16StackWithH ab h ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       allocOps.pool b0 ∗
       RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none leafPtr z ∗
       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf es)) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 26
        [.int .w64 mapPtr, .int .w64 w21Val, .int .w64 rootPtr, .int .w64 x29Val,
         .int .w64 leafPtr, .int .w64 (leafPtr + 12#64),
         .int .w64 (BitVec.ofNat 64 newIdx), .int .w64 (if goRight then 1#64 else 0#64),
         .int .w64 (BitVec.ofNat 64 splitIdx)] := by
    -- `blk 26`: `no_alloc_shim`, `alloc(40, 8) -> rightLeafPtr`, non-null check
    prog_steps_block
    prog_ext_call! (ins16Ext_noAllocShim allocOps) => _
    prog_steps_block
    prog_ext_call! (ins16Ext_alloc allocOps b0 40 hcan40) => rightLeafPtr
    dsimp only [CallSpec.a64, List.map, AbiVal.as64]
    ipm enter as [⟨b1, [pure hval, [hrBlk, [hru40, hpool1]]]⟩,
      [hempShim, [hstack, [hm0, [hm8, [hm16, [hzip, hnode]]]]]]]
    rcases hval with ⟨hvalid, hstep40⟩
    have ⟨hrNe, hrAl, _, hr64⟩ := allocOps.validAlloc_basic rightLeafPtr 40 hvalid
    have hOpen := (rustBTreeNodeAt_leaf_eq allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es).trans
      (rustBTreeLeafAt_u16_eq allocOps.block leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es)
    have hData := btreeNodeDataAt_u16_eq leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) es
    ipm have [hlBlk, hldata] consuming hnode by Entails.of_eq hOpen
    ipm have [pure hwfL, [[hlPar, [hlPidx, [hlLen, hlPad]]], [hlKeys, hlTail]]] consuming hldata by
      Entails.of_eq hData
    rcases hwfL with ⟨hlNe, hlAl, hl64, _⟩
    -- Split fresh 40B right leaf: parent(8), pidx(2), len(2), keys(2*rLen), tail(2*(11-rLen)), pad(6)
    let rLen := 10 - splitIdx
    have hrSplit40 : ptsToUninit rightLeafPtr 40 =
        (ptsToUninit rightLeafPtr 8 ∗ ptsToUninit (rightLeafPtr + 8#64) 2 ∗
         ptsToUninit (rightLeafPtr + 10#64) 2 ∗
         ptsToUninit (rightLeafPtr + 12#64) (2 * rLen) ∗
         ptsToUninit (rightLeafPtr + BitVec.ofNat 64 (12 + 2 * rLen)) (2 * (BTREE_CAPACITY - rLen)) ∗
         ptsToUninit (rightLeafPtr + 34#64) 6) := by
      have h1 := ptsToUninit_split rightLeafPtr 34 6 (by decide)
      have h2 := ptsToUninit_split rightLeafPtr (12 + 2 * rLen) (2 * (BTREE_CAPACITY - rLen))
        (by simp [rLen, BTREE_CAPACITY, BTREE_B]; omega)
      have h3 := ptsToUninit_split rightLeafPtr 12 (2 * rLen) (by simp [rLen]; omega)
      have h4 := ptsToUninit_split rightLeafPtr 10 2 (by decide)
      have h5 := ptsToUninit_split rightLeafPtr 8 2 (by decide)
      have hsum1 : 12 + 2 * rLen + 2 * (BTREE_CAPACITY - rLen) = 34 := by
        simp [rLen, BTREE_CAPACITY, BTREE_B]; omega
      rw [h1, ← hsum1, h2, h3, h4, h5]
      apply Entails.antisymm <;> sep_perm
    ipm have [hrParU, [hrPidxU, [hrLenU, [hrKeysU, [hrTailU, hrPadU]]]]] consuming hru40 by
      Entails.of_eq hrSplit40
    -- Split `hlKeys` into `take splitIdx`, `medKey = es[splitIdx].1`, `drop (splitIdx + 1)`
    have hSpLt : splitIdx < (es.map Prod.fst).length := by simp [hLen11]; omega
    have hKsSplit := ptsTo_u16ListBytes_split (leafPtr + 12#64) (es.map Prod.fst) splitIdx hSpLt
      (by simp [hLen11])
    let medKey := (es[splitIdx]'(by omega)).1
    have hGetMed : (es.map Prod.fst)[splitIdx]'hSpLt = medKey := by simp [medKey]
    rw [hGetMed] at hKsSplit
    have hMedAddr : leafPtr + 12#64 + (BitVec.ofNat 64 splitIdx <<< 1) =
        leafPtr + 12#64 + BitVec.ofNat 64 (2 * splitIdx) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : splitIdx < 2 ^ 64), Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : splitIdx * 2 ^ 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 2 * splitIdx < 2 ^ 64)]
      omega
    rw [← hMedAddr] at hKsSplit
    ipm have [hlKsPre, [hlMed, hlKsSuf]] consuming hlKeys by Entails.of_eq hKsSplit
    ipm exit
    -- Branch on `rightLeafPtr == 0`
    have hrNz : (rightLeafPtr == 0#64) = false := beq_eq_false_iff_ne.mpr hrNe
    prog_steps_block
    rw [hrNz]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- `blk 27`: write `right.parent = 0`, read `old.len = 11`, compute `rLen = 10 - splitIdx`, write `right.len`
    prog_steps_block
    have hLen11Z : (BitVec.ofNat 16 es.length).zeroExtend 64 = BitVec.ofNat 64 11 := by
      rw [hLen11]; decide
    rw [hLen11Z, bv64_add_not_small splitIdx (by omega)]
    have hrLt12 : BitVec.ule 12#64 (BitVec.ofNat 64 (10 - splitIdx)) = false := by
      simp [BitVec.ule]; omega
    rw [hrLt12]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- `blk 28` (actually `blk 28` is after `cmp x1, #0xc`, reads `medKey`, calls `memcpy`)
    prog_steps_block
    have hSufAddr : leafPtr + 12#64 + (BitVec.ofNat 64 splitIdx <<< 1) + 2#64 =
        leafPtr + 12#64 + BitVec.ofNat 64 (2 * (splitIdx + 1)) := by
      rw [hMedAddr, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have hCopyLen : (BitVec.ofNat 64 (10 - splitIdx) <<< 1).toNat = 2 * rLen := by
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, rLen]
      rw [Nat.mod_eq_of_lt (by omega : 10 - splitIdx < 2 ^ 64), Nat.shiftLeft_eq]
      omega
    have hSufBytesLen : (u16ListBytes ((es.map Prod.fst).drop (splitIdx + 1))).length = 2 * rLen := by
      rw [u16ListBytes_length, List.length_drop, List.length_map, hLen11]; simp [rLen]
    have hMemcpyPure :
        (rightLeafPtr + 12#64 = rightLeafPtr + 12#64) ∧
        (leafPtr + 12#64 + (BitVec.ofNat 64 splitIdx <<< 1) + 2#64 =
          leafPtr + 12#64 + (BitVec.ofNat 64 splitIdx <<< 1) + 2#64) ∧
        (u16ListBytes ((es.map Prod.fst).drop (splitIdx + 1))).length =
          (BitVec.ofNat 64 (10 - splitIdx) <<< 1).toNat ∧
        (rightLeafPtr + 12#64).toNat + (u16ListBytes ((es.map Prod.fst).drop (splitIdx + 1))).length ≤ 2 ^ 64 ∧
        (leafPtr + 12#64 + (BitVec.ofNat 64 splitIdx <<< 1) + 2#64).toNat +
          (u16ListBytes ((es.map Prod.fst).drop (splitIdx + 1))).length ≤ 2 ^ 64 := by
      refine ⟨rfl, rfl, by rw [hSufBytesLen, hCopyLen], ?_, ?_⟩
      · rw [hSufBytesLen]
        have h1 : (rightLeafPtr + 12#64).toNat = rightLeafPtr.toNat + 12 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, W.bits]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        simp [rLen] at *; omega
      · rw [hSufBytesLen, hSufAddr]
        have h1 : (leafPtr + 12#64 + BitVec.ofNat 64 (2 * (splitIdx + 1))).toNat =
            leafPtr.toNat + 12 + 2 * (splitIdx + 1) := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        simp [rLen] at *; omega
    rw [← hSufAddr, ← hSufBytesLen]
    refine Entails.trans (pure_sepConj_intro_left hMemcpyPure Entails.rfl) ?_
    prog_ext_call! (ins16Ext_memcpy allocOps (rightLeafPtr + 12#64)
      (leafPtr + 12#64 + (BitVec.ofNat 64 splitIdx <<< 1) + 2#64)
      (u16ListBytes ((es.map Prod.fst).drop (splitIdx + 1)))) => _
    -- Unified helper for inserting `key` at `newIdx` into `targetPtr` (having `targetEs` of length `< 11`)
    -- across `blk 29` (optional `memmove`) and `blk 30` (store `key`, store `len+1`, read `[leafPtr]`),
    -- handing off to `blk 54` (`parentPtr = 0`) or `blk 33` (`parentPtr ≠ 0`).
    have hInsertHalf :
        ∀ (targetPtr : BitVec 64) (targetEs : List (BitVec 16 × Unit)) (F : SepProp),
          targetEs.length < 11 → newIdx ≤ targetEs.length → targetPtr.toNat + 40 ≤ 2 ^ 64 →
          (let targetEs' := targetEs.take newIdx ++ (key, ()) :: targetEs.drop newIdx
           let postRes :=
             ptsToU16 (targetPtr + 10#64) .full (BitVec.ofNat 16 targetEs'.length) ∗
             ptsTo (targetPtr + 12#64) .full (u16ListBytes (targetEs'.map Prod.fst)) ∗
             ptsToUninit (targetPtr + BitVec.ofNat 64 (12 + 2 * targetEs'.length))
               (2 * (BTREE_CAPACITY - targetEs'.length)) ∗
             ptsToU64 leafPtr .full (zipHoleParent 0#64 z) ∗ F
           postRes ⊢
             if (zipHoleParent 0#64 z == 0#64) = true then
               (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 54
                 [.int .w64 mapPtr, .int .w64 rootPtr, .int .w64 rightLeafPtr,
                  .int .w64 (BitVec.zeroExtend 64 medKey)]
             else
               (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 31
                 [.int .w64 mapPtr, .int .w64 rootPtr, .int .w64 x29Val,
                  .int .w64 (zipHoleParent 0#64 z), .int .w64 leafPtr,
                  .int .w64 rightLeafPtr, .int .w64 (BitVec.zeroExtend 64 medKey)]) →
          (ptsToU16 (targetPtr + 10#64) .full (BitVec.ofNat 16 targetEs.length) ∗
           ptsTo (targetPtr + 12#64) .full (u16ListBytes (targetEs.map Prod.fst)) ∗
           ptsToUninit (targetPtr + BitVec.ofNat 64 (12 + 2 * targetEs.length))
             (2 * (BTREE_CAPACITY - targetEs.length)) ∗
           ptsToU64 leafPtr .full (zipHoleParent 0#64 z) ∗ F) ⊢
          (if (BitVec.ofNat 64 targetEs.length).ule (BitVec.ofNat 64 newIdx) = true then
             (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 30
               [.int .w64 mapPtr, .int .w64 w21Val, .int .w64 rootPtr, .int .w64 x29Val,
                .int .w64 leafPtr, .int .w64 rightLeafPtr,
                .int .w64 (BitVec.ofNat 64 targetEs.length), .int .w64 (BitVec.ofNat 64 newIdx),
                .int .w64 targetPtr, .int .w64 (targetPtr + 12#64),
                .int .w64 (BitVec.zeroExtend 64 medKey)]
           else
             (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 29
               [.int .w64 mapPtr, .int .w64 w21Val, .int .w64 rootPtr, .int .w64 x29Val,
                .int .w64 (BitVec.ofNat 64 targetEs.length - BitVec.ofNat 64 newIdx),
                .int .w64 leafPtr, .int .w64 rightLeafPtr,
                .int .w64 (BitVec.ofNat 64 targetEs.length), .int .w64 (BitVec.ofNat 64 newIdx),
                .int .w64 targetPtr, .int .w64 (targetPtr + 12#64),
                .int .w64 (BitVec.zeroExtend 64 medKey)]) := by
      intro targetPtr targetEs F htLen11 hNewLeT ht64 hCont
      let targetEs' := targetEs.take newIdx ++ (key, ()) :: targetEs.drop newIdx
      have ht'Len : targetEs'.length = targetEs.length + 1 := by
        simp [targetEs', List.length_take, List.length_drop]; omega
      have htKs' : targetEs'.map Prod.fst =
          (targetEs.map Prod.fst).take newIdx ++ key :: (targetEs.map Prod.fst).drop newIdx := by
        simp [targetEs', List.map_take, List.map_drop]
      have hKsSplitT := ptsTo_u16ListBytes_split_at (targetPtr + 12#64) (targetEs.map Prod.fst) newIdx
        (by simp; omega) (by simp; omega)
      have hTailSplitT : ptsToUninit (targetPtr + BitVec.ofNat 64 (12 + 2 * targetEs.length))
          (2 * (BTREE_CAPACITY - targetEs.length)) =
          (ptsToUninit (targetPtr + BitVec.ofNat 64 (12 + 2 * targetEs.length)) 2 ∗
           ptsToUninit (targetPtr + BitVec.ofNat 64 (12 + 2 * (targetEs.length + 1)))
             (2 * (BTREE_CAPACITY - (targetEs.length + 1)))) := by
        have h1 : 2 * (BTREE_CAPACITY - targetEs.length) = 2 + 2 * (BTREE_CAPACITY - (targetEs.length + 1)) := by
          simp [BTREE_CAPACITY, BTREE_B]; omega
        rw [h1, ptsToUninit_split (targetPtr + BitVec.ofNat 64 (12 + 2 * targetEs.length)) 2
          (2 * (BTREE_CAPACITY - (targetEs.length + 1))) (by simp [BTREE_CAPACITY, BTREE_B]; omega)]
        congr 2; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      have hAddrN : targetPtr + 12#64 + (BitVec.ofNat 64 newIdx <<< 1) =
          targetPtr + 12#64 + BitVec.ofNat 64 (2 * newIdx) := by
        congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : newIdx < 2 ^ 64), Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega : newIdx * 2 ^ 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * newIdx < 2 ^ 64)]
        omega
      have hLenAddT : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 targetEs.length) + 1#32) =
          BitVec.ofNat 16 targetEs'.length := by
        rw [ht'Len]; apply BitVec.eq_of_toNat_eq; simp
      have hBlk30 :
          (ptsToU16 (targetPtr + 10#64) .full (BitVec.ofNat 16 targetEs.length) ∗
           ptsTo (targetPtr + 12#64) .full (u16ListBytes ((targetEs.map Prod.fst).take newIdx)) ∗
           ptsToUninit (targetPtr + 12#64 + BitVec.ofNat 64 (2 * newIdx)) 2 ∗
           ptsTo (targetPtr + 12#64 + BitVec.ofNat 64 (2 * (newIdx + 1))) .full
             (u16ListBytes ((targetEs.map Prod.fst).drop newIdx)) ∗
           ptsToUninit (targetPtr + BitVec.ofNat 64 (12 + 2 * (targetEs.length + 1)))
             (2 * (BTREE_CAPACITY - (targetEs.length + 1))) ∗
           ptsToU64 leafPtr .full (zipHoleParent 0#64 z) ∗ F) ⊢
          (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 30
            [.int .w64 mapPtr, .int .w64 w21Val, .int .w64 rootPtr, .int .w64 x29Val,
             .int .w64 leafPtr, .int .w64 rightLeafPtr,
             .int .w64 (BitVec.ofNat 64 targetEs.length), .int .w64 (BitVec.ofNat 64 newIdx),
             .int .w64 targetPtr, .int .w64 (targetPtr + 12#64),
             .int .w64 (BitVec.zeroExtend 64 medKey)] := by
        rw [← hAddrN]
        prog_steps_block
        rw [hLenAddT, hkey]
        have hKeysRepackT :
            (ptsTo (targetPtr + 12#64) .full (u16ListBytes ((targetEs.map Prod.fst).take newIdx)) ∗
             ptsToU16 (targetPtr + 12#64 + (BitVec.ofNat 64 newIdx <<< 1)) .full key ∗
             ptsTo (targetPtr + 12#64 + BitVec.ofNat 64 (2 * (newIdx + 1))) .full
               (u16ListBytes ((targetEs.map Prod.fst).drop newIdx))) =
            ptsTo (targetPtr + 12#64) .full (u16ListBytes (targetEs'.map Prod.fst)) := by
          have hsp := ptsTo_u16ListBytes_split (targetPtr + 12#64) (targetEs'.map Prod.fst) newIdx
            (by rw [List.length_map, ht'Len]; omega) (by rw [List.length_map, ht'Len]; omega)
          have htake : (targetEs'.map Prod.fst).take newIdx = (targetEs.map Prod.fst).take newIdx := by
            rw [htKs', List.take_append_of_le_length (by simp [List.length_take]; omega), List.take_take]
            simp
          have hget : (targetEs'.map Prod.fst)[newIdx]'(by rw [List.length_map, ht'Len]; omega) = key := by
            have hlenT : ((targetEs.map Prod.fst).take newIdx).length = newIdx := by
              simp [List.length_take]; omega
            simp only [htKs', List.getElem_append_right (by omega : ((targetEs.map Prod.fst).take newIdx).length ≤ newIdx),
              hlenT, Nat.sub_self, List.getElem_cons_zero]
          have hdrop : (targetEs'.map Prod.fst).drop (newIdx + 1) = (targetEs.map Prod.fst).drop newIdx := by
            rw [htKs', List.drop_append]
            have hlenT : ((targetEs.map Prod.fst).take newIdx).length = newIdx := by
              simp [List.length_take]; omega
            rw [hlenT, List.drop_eq_nil_of_le (by omega), List.nil_append]; simp
          rw [htake, hget, hdrop, ← hAddrN] at hsp
          exact hsp.symm
        refine Entails.trans ?_ hCont
        rw [← ht'Len]
        ipm enter as [hLenC0, [hKeyC0, [hPre, [hSuf, [hTail', [hPar, hF]]]]]]
        ipm have hLenC consuming hLenC0 by
          (Entails.rfl : _ ⊢ ptsToU16 (targetPtr + 10#64) .full (BitVec.ofNat 16 targetEs'.length))
        ipm have hKeyC consuming hKeyC0 by
          (Entails.rfl : _ ⊢ ptsToU16 (targetPtr + 12#64 + (BitVec.ofNat 64 newIdx <<< 1)) .full key)
        ipm have hKs' consuming [hPre, hKeyC, hSuf] by Entails.of_eq hKeysRepackT
        ipm exit
        sep_perm
      by_cases hlt : newIdx < targetEs.length
      · have hUle : BitVec.ule (BitVec.ofNat 64 targetEs.length) (BitVec.ofNat 64 newIdx) = false := by
          simp [BitVec.ule]; omega
        rw [hUle]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hSrcAddrT : targetPtr + 12#64 + BitVec.ofNat 64 (2 * newIdx) +
            BitVec.ofNat 64 (u16ListBytes ((targetEs.map Prod.fst).drop newIdx)).length =
            targetPtr + BitVec.ofNat 64 (12 + 2 * targetEs.length) := by
          rw [u16ListBytes_length, List.length_drop, List.length_map, BitVec.add_assoc, BitVec.add_assoc]
          congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
        have hDstAddrT : targetPtr + 12#64 + BitVec.ofNat 64 (2 * newIdx) + BitVec.ofNat 64 2 =
            targetPtr + 12#64 + BitVec.ofNat 64 (2 * (newIdx + 1)) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
        have hBase64T : (targetPtr + 12#64 + BitVec.ofNat 64 (2 * newIdx)).toNat +
            ((u16ListBytes ((targetEs.map Prod.fst).drop newIdx)).length + 2) ≤ 2 ^ 64 := by
          rw [u16ListBytes_length, List.length_drop, List.length_map]
          have h1 : (targetPtr + 12#64 + BitVec.ofNat 64 (2 * newIdx)).toNat =
              targetPtr.toNat + 12 + 2 * newIdx := by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        have hSubLenT : ((BitVec.ofNat 64 targetEs.length - BitVec.ofNat 64 newIdx) <<< 1).toNat =
            (u16ListBytes ((targetEs.map Prod.fst).drop newIdx)).length := by
          rw [u16ListBytes_length, List.length_drop, List.length_map]
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_ofNat]
          have hmod : (2 ^ 64 - newIdx % 2 ^ 64 + targetEs.length % 2 ^ 64) % 2 ^ 64 =
              targetEs.length - newIdx := by omega
          rw [hmod, Nat.shiftLeft_eq]; omega
        have hPureMoveT :
            (targetPtr + 12#64 + BitVec.ofNat 64 (2 * newIdx) + 2#64 =
              targetPtr + 12#64 + BitVec.ofNat 64 (2 * newIdx) + BitVec.ofNat 64 2) ∧
            (targetPtr + 12#64 + BitVec.ofNat 64 (2 * newIdx) =
              targetPtr + 12#64 + BitVec.ofNat 64 (2 * newIdx)) ∧
            (((BitVec.ofNat 64 targetEs.length - BitVec.ofNat 64 newIdx) <<< 1).toNat =
              (u16ListBytes ((targetEs.map Prod.fst).drop newIdx)).length) ∧
            (u16ListBytes ((targetEs.map Prod.fst).drop newIdx)).length < 2 ^ 63 ∧
            (targetPtr + 12#64 + BitVec.ofNat 64 (2 * newIdx)).toNat +
              ((u16ListBytes ((targetEs.map Prod.fst).drop newIdx)).length + 2) ≤ 2 ^ 64 :=
          ⟨rfl, rfl, hSubLenT, by rw [u16ListBytes_length, List.length_drop, List.length_map]; omega, hBase64T⟩
        ipm enter as [hLenT, [hKsT, [hTailT, [hParT, hFT]]]]
        ipm have [hPre, hSuf] consuming hKsT by Entails.of_eq hKsSplitT
        ipm have [hT2, hTail'] consuming hTailT by Entails.of_eq hTailSplitT
        ipm exit
        prog_steps_block
        rw [hAddrN, ← hSrcAddrT]
        refine Entails.trans (pure_sepConj_intro_left hPureMoveT Entails.rfl) ?_
        prog_ext_call! (ins16Ext_memmove allocOps (targetPtr + 12#64 + BitVec.ofNat 64 (2 * newIdx))
          (u16ListBytes ((targetEs.map Prod.fst).drop newIdx)) 2) => _
        simp only [wpOps, wpTerm, List.map]
        ipm enter as [⟨stale, [pure hStaleLen, [hStale, hkShifted]]⟩,
          [pure _, [_, [[[[hLenT, hParT], hFT], hPre], hTail']]]]
        ipm update hcell consuming hStale by stackFrame_ptsTo_to_uninit_len hStaleLen
        ipm exit
        rw [hDstAddrT] at *
        exact Entails.trans (by sep_perm) hBlk30
      · have hEq : newIdx = targetEs.length := by omega
        have hUle : BitVec.ule (BitVec.ofNat 64 targetEs.length) (BitVec.ofNat 64 newIdx) = true := by
          rw [hEq]; simp [BitVec.ule]
        rw [hUle]; simp only [↓reduceIte]
        have hTakeAll : (targetEs.map Prod.fst).take newIdx = targetEs.map Prod.fst :=
          List.take_of_length_le (by simp; omega)
        have hDropNil : (targetEs.map Prod.fst).drop newIdx = [] :=
          List.drop_eq_nil_of_le (by simp; omega)
        have hAddrEnd : targetPtr + BitVec.ofNat 64 (12 + 2 * targetEs.length) =
            targetPtr + 12#64 + BitVec.ofNat 64 (2 * newIdx) := by
          rw [hEq, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
        have hEmpDrop : ptsTo (targetPtr + 12#64 + BitVec.ofNat 64 (2 * (newIdx + 1))) .full
            (u16ListBytes ((targetEs.map Prod.fst).drop newIdx)) = emp := by
          rw [hDropNil]; exact ptsTo_nil _ _
        ipm enter as [hLenT, [hKsT, [hTailT, [hParT, hFT]]]]
        ipm have [hT2, hTail'] consuming hTailT by Entails.of_eq hTailSplitT
        ipm exit
        refine Entails.trans ?_ hBlk30
        rw [hTakeAll, hEmpDrop, hAddrEnd]
        sep_perm
    -- Pure split-insert theorem for both branches
    have hPureSplit := rustLeafSplitInsert_spec es idx (key, ()) hLen11 hIdxLe
    -- Shared continuation from `blk 54 / blk 31` once `leftFin` & `rightFin` are packed
    have hExitSplit :
        ∀ (lFin rFin : List (BitVec 16 × Unit)),
          (BTreeNode.leaf lFin).toList ++ (medKey, ()) :: (BTreeNode.leaf rFin).toList =
            es.take idx ++ (key, ()) :: es.drop idx →
          BTreeLenWf false (.leaf lFin) → BTreeLenWf false (.leaf rFin) →
          (ins16StackWithH ab h ∗
           ptsToU64 mapPtr .full rootPtr ∗
           ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
           ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
           allocOps.pool b1 ∗
           RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none leafPtr z ∗
           RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
             leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf lFin) ∗
           RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
             rightLeafPtr 0#64 none (.leaf rFin)) ⊢
          (if (zipHoleParent 0#64 z == 0#64) = true then
             (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 54
               [.int .w64 mapPtr, .int .w64 rootPtr, .int .w64 rightLeafPtr,
                .int .w64 (BitVec.zeroExtend 64 medKey)]
           else
             (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 31
               [.int .w64 mapPtr, .int .w64 rootPtr, .int .w64 x29Val,
                .int .w64 (zipHoleParent 0#64 z), .int .w64 leafPtr,
                .int .w64 rightLeafPtr, .int .w64 (BitVec.zeroExtend 64 medKey)]) := by
      intro lFin rFin hToList hLLen hRLen
      cases hz : z with
      | nil =>
          simp only [zipHoleParent, zipHoleParentIdx, beq_self_eq_true, ↓reduceIte,
            RustBTreeZipperAt]
          ipm enter as [hstack, [hm0, [hm8, [hm16, [hpool, [pure hEqRoot, [hlNode, hrNode]]]]]]]
          ipm exit
          subst hEqRoot
          prog_steps_block
          apply Entails.trans (sepConj_elim_right _ _)
          exact Entails.trans (by sep_perm)
            (hRootSplit rightLeafPtr medKey (.leaf lFin) (.leaf rFin) b1 hz hstep40
              (by simpa [hz] using hNextBudget b1 hstep40) hToList hLLen hRLen
              (btreeHeightWf_leaf _) (btreeHeightWf_leaf _))
      | cons f rest =>
          simp only [zipHoleParent, zipHoleParentIdx]
          -- Extract `f.nodePtr ≠ 0#64` from the top zipper frame
          have hFrameNe0 :
              RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                rootPtr 0#64 none leafPtr (f :: rest) ⊢
              ⌜f.nodePtr ≠ 0#64⌝ ∗
                RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                  rootPtr 0#64 none leafPtr (f :: rest) := by
            simp only [RustBTreeZipperAt]
            have hFOpen := rustBTreeZipFrameAt_u16_eq allocOps.block
              (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leafPtr f
            have hFData := btreeNodeDataAt_u16_eq f.nodePtr
              (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) (f.leftEntries ++ f.rightEntries)
            ipm enter as [hfr, hzr]
            ipm have [pure hfP, [hfb, [hfd, hfrRest]]] consuming hfr by Entails.of_eq hFOpen
            ipm have [pure hdP, hfdRest] consuming hfd by Entails.of_eq hFData
            have hne : f.nodePtr ≠ 0#64 := hdP.1
            have hRepackF :
                (allocOps.block f.nodePtr 136 ∗
                 ((ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
                   (match zipHoleParentIdx none rest with
                    | none => ptsToUninit (f.nodePtr + 8#64) 2
                    | some i => ptsToU16 (f.nodePtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
                   ptsToU16 (f.nodePtr + 10#64) .full (BitVec.ofNat 16 (f.leftEntries ++ f.rightEntries).length) ∗
                   ptsToUninit (f.nodePtr + 34#64) 6) ∗
                  ptsTo (f.nodePtr + 12#64) .full (u16ListBytes ((f.leftEntries ++ f.rightEntries).map Prod.fst)) ∗
                  ptsToUninit (f.nodePtr + BitVec.ofNat 64 (12 + 2 * (f.leftEntries ++ f.rightEntries).length))
                    (2 * (BTREE_CAPACITY - (f.leftEntries ++ f.rightEntries).length))) ∗
                 ptsTo (f.nodePtr + 40#64) .full (usizeListBytes (f.leftChildPtrs ++ leafPtr :: f.rightChildPtrs)) ∗
                 ptsToUninit (f.nodePtr + BitVec.ofNat 64 (40 + 8 * (f.leftChildPtrs ++ leafPtr :: f.rightChildPtrs).length))
                   (8 * (BTREE_MAX_EDGES - (f.leftChildPtrs ++ leafPtr :: f.rightChildPtrs).length)) ∗
                 RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                   f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
                 RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                   f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren) ⊢
                RustBTreeZipFrameAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                  (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leafPtr f := by
              rw [hFOpen, hFData]
              exact pure_sepConj_intro_left hfP
                (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hdP Entails.rfl)))
            ipm have hfr' consuming [hfb, hfdRest, hfrRest] by hRepackF
            ipm exit
            exact pure_sepConj_intro_left hne (by sep_perm)
          ipm enter as [hstack, [hm0, [hm8, [hm16, [hpool, [hzip, [hlNode, hrNode]]]]]]]
          ipm have [pure hfNe0, hzip'] consuming hzip by hFrameNe0
          ipm exit
          have hfNz : (f.nodePtr == 0#64) = false := beq_eq_false_iff_ne.mpr hfNe0
          simp only [hfNz, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          apply Entails.trans (sepConj_elim_right _ _)
          have hMedNorm : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 medKey)) =
              BitVec.zeroExtend 64 medKey := by
            have := medKey.isLt; apply BitVec.eq_of_toNat_eq; simp
          rw [hMedNorm]
          exact Entails.trans (by sep_perm)
            (hAscend f rest rightLeafPtr medKey (.leaf lFin) (.leaf rFin) b1 hz hstep40
              (by simpa [hz] using hNextBudget b1 hstep40) hToList hLLen hRLen
              (btreeHeightWf_leaf _) (btreeHeightWf_leaf _))
    -- Helper to pack any leaf node back into `RustBTreeNodeAt`
    have hPackLeaf : ∀ (p par : BitVec 64) (pidx : Option Nat) (ls : List (BitVec 16 × Unit)),
        p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + 40 ≤ 2 ^ 64 → ls.length ≤ BTREE_CAPACITY →
        (allocOps.block p 40 ∗
         ptsToU64 p .full par ∗
         (match pidx with
          | none => ptsToUninit (p + 8#64) 2
          | some i => ptsToU16 (p + 8#64) .full (BitVec.ofNat 16 i)) ∗
         ptsToU16 (p + 10#64) .full (BitVec.ofNat 16 ls.length) ∗
         ptsToUninit (p + 34#64) 6 ∗
         ptsTo (p + 12#64) .full (u16ListBytes (ls.map Prod.fst)) ∗
         ptsToUninit (p + BitVec.ofNat 64 (12 + 2 * ls.length)) (2 * (BTREE_CAPACITY - ls.length))) ⊢
        RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) p par pidx (.leaf ls) := by
      intro p par pidx ls hne hal h64 hle
      rw [rustBTreeNodeAt_leaf_eq, rustBTreeLeafAt_u16_eq, btreeNodeDataAt_u16_eq]
      exact Entails.trans (by cases pidx <;> dsimp only <;> sep_perm)
        (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hne, hal, h64, hle⟩ Entails.rfl))
    -- Now dispatch `goRight = false` (insert into `leafPtr`) vs `goRight = true` (insert into `rightLeafPtr`)
    have hSpZext : (BitVec.truncate 16 (BitVec.ofNat 64 splitIdx)).zeroExtend 64 = BitVec.ofNat 64 splitIdx := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    have hrLenZext : (BitVec.truncate 16 (BitVec.ofNat 64 (10 - splitIdx))).zeroExtend 64 =
        BitVec.ofNat 64 rLen := by
      apply BitVec.eq_of_toNat_eq; simp [rLen]; omega
    have hSpTr : BitVec.truncate 16 (BitVec.ofNat 64 splitIdx) = BitVec.ofNat 16 splitIdx :=
      bv64_trunc16_ofNat splitIdx
    have hrLenTr : BitVec.truncate 16 (BitVec.ofNat 64 (10 - splitIdx)) = BitVec.ofNat 16 rLen :=
      bv64_trunc16_ofNat (10 - splitIdx)
    have hLMapTake : (es.take splitIdx).map Prod.fst = (es.map Prod.fst).take splitIdx := by
      simp [List.map_take]
    have hRMapDrop : (es.drop (splitIdx + 1)).map Prod.fst = (es.map Prod.fst).drop (splitIdx + 1) := by
      simp [List.map_drop]
    have hLLenRaw : (es.take splitIdx).length = splitIdx := by simp [List.length_take, hLen11]; omega
    have hRLenRaw : (es.drop (splitIdx + 1)).length = rLen := by simp [List.length_drop, hLen11, rLen]
    cases hgr : goRight
    · simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      rw [hSpZext, hSpTr, hrLenTr]
      have hNewLeL : newIdx ≤ (es.take splitIdx).length := by
        rw [hLLenRaw]; simpa [hgr] using hNewLe
      -- Eliminate old `hlMed` + `hlKsSuf` + `hlTail` into `ptsToUninit (leafPtr + 12 + 2*splitIdx) (2*(11-splitIdx))`
      -- (works under `if ... then wpBlockTerm 30 else wpBlockTerm 29` via `by_cases` or before `hInsertHalf`!)
      let lRaw := es.take splitIdx
      let rRaw := es.drop (splitIdx + 1)
      let lFin := lRaw.take newIdx ++ (key, ()) :: lRaw.drop newIdx
      have hPureL : (BTreeNode.leaf lFin).toList ++ (medKey, ()) :: (BTreeNode.leaf rRaw).toList =
            es.take idx ++ (key, ()) :: es.drop idx ∧
          BTreeLenWf false (.leaf lFin) ∧ BTreeLenWf false (.leaf rRaw) := by
        have h1 := hPureSplit
        dsimp only at h1
        have hEqMed : es[(rustSplitParams idx).2.1]'(by omega) = (medKey, ()) := by
          cases h : es[splitIdx]'(by omega) with
          | mk k u => cases u; simp [medKey, splitIdx, h]
        have hgr' : (rustSplitParams idx).1 = false := hgr
        simp only [hgr', Bool.false_eq_true, ↓reduceIte, hEqMed] at h1
        exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
      -- Convert left leaf's old suffix to uninit under the `if` goal
      let restL : SepProp :=
        ins16StackWithH ab h ∗
        ptsToU64 mapPtr .full rootPtr ∗
        ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
        ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
        allocOps.pool b1 ∗
        RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none leafPtr z ∗
        allocOps.block leafPtr 40 ∗
        (match zipHoleParentIdx none z with
         | none => ptsToUninit (leafPtr + 8#64) 2
         | some i => ptsToU16 (leafPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
        ptsToUninit (leafPtr + 34#64) 6 ∗
        RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
          rightLeafPtr 0#64 none (.leaf rRaw)
      have hPrepL :
          (ptsTo (leafPtr + 10#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 splitIdx)) ∗
           (ptsTo (rightLeafPtr + 12#64) .full (u16ListBytes ((es.map Prod.fst).drop (splitIdx + 1))) ∗
            ptsTo (leafPtr + 12#64 + (BitVec.ofNat 64 splitIdx <<< 1) + 2#64) .full
              (u16ListBytes ((es.map Prod.fst).drop (splitIdx + 1)))) ∗
           ⌜True ∧ True ∧
             (u16ListBytes ((es.map Prod.fst).drop (splitIdx + 1))).length =
               (BitVec.ofNat 64 (10 - splitIdx) <<< 1).toNat ∧
             (rightLeafPtr + 12#64).toNat + (u16ListBytes ((es.map Prod.fst).drop (splitIdx + 1))).length ≤ 2 ^ 64 ∧
             (leafPtr + 12#64 + (BitVec.ofNat 64 splitIdx <<< 1) + 2#64).toNat +
               (u16ListBytes ((es.map Prod.fst).drop (splitIdx + 1))).length ≤ 2 ^ 64⌝ ∗
           ptsTo (rightLeafPtr + 10#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 rLen)) ∗
           ptsTo rightLeafPtr .full (Arm64.leBytes64 0#64) ∗
           □ emp ∗
           ((((((((((((((((allocOps.block rightLeafPtr 40 ∗ allocOps.pool b1) ∗ emp) ∗ ins16StackWithH ab h) ∗
             ptsToU64 mapPtr .full rootPtr) ∗
             ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h)) ∗
             ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size)) ∗
             RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none leafPtr z) ∗
             allocOps.block leafPtr 40) ∗
             ptsToU64 leafPtr .full (zipHoleParent 0#64 z)) ∗
             (match zipHoleParentIdx none z with
              | none => ptsToUninit (leafPtr + 8#64) 2
              | some i => ptsToU16 (leafPtr + 8#64) .full (BitVec.ofNat 16 i))) ∗
             ptsToUninit (leafPtr + 34#64) 6) ∗
             ptsToUninit (leafPtr + BitVec.ofNat 64 (12 + 2 * es.length)) (2 * (BTREE_CAPACITY - es.length))) ∗
             ptsToUninit (rightLeafPtr + 8#64) 2) ∗
             ptsToUninit (rightLeafPtr + BitVec.ofNat 64 (12 + (u16ListBytes ((es.map Prod.fst).drop (splitIdx + 1))).length))
               (2 * (BTREE_CAPACITY - rLen))) ∗
             ptsToUninit (rightLeafPtr + 34#64) 6) ∗
             ptsTo (leafPtr + 12#64) .full (u16ListBytes ((es.map Prod.fst).take splitIdx))) ∗
           ptsToU16 (leafPtr + 12#64 + (BitVec.ofNat 64 splitIdx <<< 1)) .full medKey) ⊢
          |==> (ptsToU16 (leafPtr + 10#64) .full (BitVec.ofNat 16 lRaw.length) ∗
                ptsTo (leafPtr + 12#64) .full (u16ListBytes (lRaw.map Prod.fst)) ∗
                ptsToUninit (leafPtr + BitVec.ofNat 64 (12 + 2 * lRaw.length)) (2 * (BTREE_CAPACITY - lRaw.length)) ∗
                ptsToU64 leafPtr .full (zipHoleParent 0#64 z) ∗ restL) := by
        rw [hSufAddr, hMedAddr, hSufBytesLen, hLen11, show BTREE_CAPACITY - 11 = 0 by decide, Nat.mul_zero]
        have hToU := u16_med_suf_to_uninit leafPtr splitIdx medKey ((es.map Prod.fst).drop (splitIdx + 1))
          (by omega) (by simp [hLen11])
        have hPackR :
            (allocOps.block rightLeafPtr 40 ∗
             ptsTo rightLeafPtr .full (Arm64.leBytes64 0#64) ∗
             ptsToUninit (rightLeafPtr + 8#64) 2 ∗
             ptsTo (rightLeafPtr + 10#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 rLen)) ∗
             ptsToUninit (rightLeafPtr + 34#64) 6 ∗
             ptsTo (rightLeafPtr + 12#64) .full (u16ListBytes ((es.map Prod.fst).drop (splitIdx + 1))) ∗
             ptsToUninit (rightLeafPtr + BitVec.ofNat 64 (12 + 2 * rLen)) (2 * (BTREE_CAPACITY - rLen))) ⊢
            RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
              rightLeafPtr 0#64 none (.leaf rRaw) := by
          have h1 := hPackLeaf rightLeafPtr 0#64 none rRaw hrNe hrAl hr64
            (by rw [hRLenRaw]; simp [rLen, BTREE_CAPACITY, BTREE_B]; omega)
          rw [hRLenRaw, hRMapDrop] at h1
          dsimp only at h1
          unfold ptsToU64 ptsToU16 at h1
          exact Entails.trans (by sep_perm) h1
        ipm enter as [hlLen0, [[hrKs, hlSuf], [pure _, [hrLen0, [hrPar0, [_, [[[[[[[[[[[[[[[[[hrBlk, hpool1], _], hstack], hm0], hm8], hm16], hzip], hlBlk], hlPar], hlPidx], hlPad], hlTail0], hrPidx], hrTail], hrPad], hlPre], hlMed]]]]]]]
        ipm have hrNode consuming [hrBlk, hrPar0, hrPidx, hrLen0, hrPad, hrKs, hrTail] by hPackR
        ipm update hlTailNew consuming [hlMed, hlSuf, hlTail0] by hToU
        ipm exit
        rw [hLLenRaw, hLMapTake]
        apply Entails.trans (bupd_intro _)
        exact bupd_mono (by dsimp only [restL]; cases zipHoleParentIdx none z <;> dsimp only <;> sep_perm)
      have hStepL := hInsertHalf leafPtr lRaw restL (by rw [hLLenRaw]; omega) hNewLeL hl64 ?_
      · refine Entails.trans hPrepL ?_
        rw [← hLLenRaw]
        dsimp only [lRaw] at hStepL ⊢
        by_cases hCmp : (BitVec.ofNat 64 (es.take splitIdx).length).ule (BitVec.ofNat 64 newIdx) = true
        · simp only [hCmp, ↓reduceIte] at hStepL ⊢
          exact Entails.trans (bupd_mono hStepL) (ins16_elim_bupd allocOps cfg ab post 30 _)
        · simp only [hCmp, Bool.false_eq_true, ↓reduceIte] at hStepL ⊢
          exact Entails.trans (bupd_mono hStepL) (ins16_elim_bupd allocOps cfg ab post 29 _)
      · dsimp only [restL]
        have hPackL' := hPackLeaf leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) lFin
          hlNe hlAl hl64 (by simp [lFin, lRaw, List.length_take, List.length_drop, hLen11, BTREE_CAPACITY, BTREE_B]; omega)
        refine Entails.trans ?_ (hExitSplit lFin rRaw hPureL.1 hPureL.2.1 hPureL.2.2)
        ipm enter as [hlLen', [hlKs', [hlTail', [hlPar, [hstack, [hm0, [hm8, [hm16, [hpool1, [hzip, [hlBlk, [hlPidx, [hlPad, hrNode]]]]]]]]]]]]]
        ipm have hlNode' consuming [hlBlk, hlPar, hlPidx, hlLen', hlPad, hlKs', hlTail'] by hPackL'
        ipm exit
        sep_perm
    · simp only [↓reduceIte]
      prog_steps_block
      rw [hrLenZext, hSpTr, hrLenTr]
      have hNewLeR : newIdx ≤ (es.drop (splitIdx + 1)).length := by
        rw [hRLenRaw]; simpa [hgr] using hNewLe
      let lRaw := es.take splitIdx
      let rRaw := es.drop (splitIdx + 1)
      let rFin := rRaw.take newIdx ++ (key, ()) :: rRaw.drop newIdx
      have hPureR : (BTreeNode.leaf lRaw).toList ++ (medKey, ()) :: (BTreeNode.leaf rFin).toList =
            es.take idx ++ (key, ()) :: es.drop idx ∧
          BTreeLenWf false (.leaf lRaw) ∧ BTreeLenWf false (.leaf rFin) := by
        have h1 := hPureSplit
        dsimp only at h1
        have hEqMed : es[(rustSplitParams idx).2.1]'(by omega) = (medKey, ()) := by
          cases h : es[splitIdx]'(by omega) with
          | mk k u => cases u; simp [medKey, splitIdx, h]
        have hgr' : (rustSplitParams idx).1 = true := hgr
        simp only [hgr', ↓reduceIte, hEqMed] at h1
        exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
      let restR : SepProp :=
        ins16StackWithH ab h ∗
        ptsToU64 mapPtr .full rootPtr ∗
        ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
        ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
        allocOps.pool b1 ∗
        RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none leafPtr z ∗
        allocOps.block leafPtr 40 ∗
        (match zipHoleParentIdx none z with
         | none => ptsToUninit (leafPtr + 8#64) 2
         | some i => ptsToU16 (leafPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
        ptsToU16 (leafPtr + 10#64) .full (BitVec.ofNat 16 lRaw.length) ∗
        ptsToUninit (leafPtr + 34#64) 6 ∗
        ptsTo (leafPtr + 12#64) .full (u16ListBytes (lRaw.map Prod.fst)) ∗
        ptsToUninit (leafPtr + BitVec.ofNat 64 (12 + 2 * lRaw.length)) (2 * (BTREE_CAPACITY - lRaw.length)) ∗
        allocOps.block rightLeafPtr 40 ∗
        ptsToU64 rightLeafPtr .full 0#64 ∗
        ptsToUninit (rightLeafPtr + 8#64) 2 ∗
        ptsToUninit (rightLeafPtr + 34#64) 6
      have hPrepR :
          (ptsTo (leafPtr + 10#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 splitIdx)) ∗
           (ptsTo (rightLeafPtr + 12#64) .full (u16ListBytes ((es.map Prod.fst).drop (splitIdx + 1))) ∗
            ptsTo (leafPtr + 12#64 + (BitVec.ofNat 64 splitIdx <<< 1) + 2#64) .full
              (u16ListBytes ((es.map Prod.fst).drop (splitIdx + 1)))) ∗
           ⌜True ∧ True ∧
             (u16ListBytes ((es.map Prod.fst).drop (splitIdx + 1))).length =
               (BitVec.ofNat 64 (10 - splitIdx) <<< 1).toNat ∧
             (rightLeafPtr + 12#64).toNat + (u16ListBytes ((es.map Prod.fst).drop (splitIdx + 1))).length ≤ 2 ^ 64 ∧
             (leafPtr + 12#64 + (BitVec.ofNat 64 splitIdx <<< 1) + 2#64).toNat +
               (u16ListBytes ((es.map Prod.fst).drop (splitIdx + 1))).length ≤ 2 ^ 64⌝ ∗
           ptsTo (rightLeafPtr + 10#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 rLen)) ∗
           ptsTo rightLeafPtr .full (Arm64.leBytes64 0#64) ∗
           □ emp ∗
           ((((((((((((((((allocOps.block rightLeafPtr 40 ∗ allocOps.pool b1) ∗ emp) ∗ ins16StackWithH ab h) ∗
             ptsToU64 mapPtr .full rootPtr) ∗
             ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h)) ∗
             ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size)) ∗
             RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none leafPtr z) ∗
             allocOps.block leafPtr 40) ∗
             ptsToU64 leafPtr .full (zipHoleParent 0#64 z)) ∗
             (match zipHoleParentIdx none z with
              | none => ptsToUninit (leafPtr + 8#64) 2
              | some i => ptsToU16 (leafPtr + 8#64) .full (BitVec.ofNat 16 i))) ∗
             ptsToUninit (leafPtr + 34#64) 6) ∗
             ptsToUninit (leafPtr + BitVec.ofNat 64 (12 + 2 * es.length)) (2 * (BTREE_CAPACITY - es.length))) ∗
             ptsToUninit (rightLeafPtr + 8#64) 2) ∗
             ptsToUninit (rightLeafPtr + BitVec.ofNat 64 (12 + (u16ListBytes ((es.map Prod.fst).drop (splitIdx + 1))).length))
               (2 * (BTREE_CAPACITY - rLen))) ∗
             ptsToUninit (rightLeafPtr + 34#64) 6) ∗
             ptsTo (leafPtr + 12#64) .full (u16ListBytes ((es.map Prod.fst).take splitIdx))) ∗
           ptsToU16 (leafPtr + 12#64 + (BitVec.ofNat 64 splitIdx <<< 1)) .full medKey) ⊢
          |==> (ptsToU16 (rightLeafPtr + 10#64) .full (BitVec.ofNat 16 rRaw.length) ∗
                ptsTo (rightLeafPtr + 12#64) .full (u16ListBytes (rRaw.map Prod.fst)) ∗
                ptsToUninit (rightLeafPtr + BitVec.ofNat 64 (12 + 2 * rRaw.length)) (2 * (BTREE_CAPACITY - rRaw.length)) ∗
                ptsToU64 leafPtr .full (zipHoleParent 0#64 z) ∗ restR) := by
        rw [hSufAddr, hMedAddr, hSufBytesLen, hLen11, show BTREE_CAPACITY - 11 = 0 by decide, Nat.mul_zero]
        have hToU := u16_med_suf_to_uninit leafPtr splitIdx medKey ((es.map Prod.fst).drop (splitIdx + 1))
          (by omega) (by simp [hLen11])
        ipm enter as [hlLen0, [[hrKs, hlSuf], [pure _, [hrLen0, [hrPar0, [_, [[[[[[[[[[[[[[[[[hrBlk, hpool1], _], hstack], hm0], hm8], hm16], hzip], hlBlk], hlPar], hlPidx], hlPad], hlTail0], hrPidx], hrTail], hrPad], hlPre], hlMed]]]]]]]
        ipm update hlTailNew consuming [hlMed, hlSuf, hlTail0] by hToU
        ipm exit
        dsimp only [restR]
        rw [hLLenRaw, hRLenRaw, hLMapTake, hRMapDrop]
        apply Entails.trans (bupd_intro _)
        exact bupd_mono (by cases zipHoleParentIdx none z <;> dsimp only <;> sep_perm)
      have hStepR := hInsertHalf rightLeafPtr rRaw restR (by rw [hRLenRaw]; simp [rLen]; omega) hNewLeR hr64 ?_
      · refine Entails.trans hPrepR ?_
        rw [← hRLenRaw]
        dsimp only [rRaw] at hStepR ⊢
        by_cases hCmp : (BitVec.ofNat 64 (es.drop (splitIdx + 1)).length).ule (BitVec.ofNat 64 newIdx) = true
        · simp only [hCmp, ↓reduceIte] at hStepR ⊢
          exact Entails.trans (bupd_mono hStepR) (ins16_elim_bupd allocOps cfg ab post 30 _)
        · simp only [hCmp, Bool.false_eq_true, ↓reduceIte] at hStepR ⊢
          exact Entails.trans (bupd_mono hStepR) (ins16_elim_bupd allocOps cfg ab post 29 _)
      · dsimp only [restR]
        have hPackL := hPackLeaf leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) lRaw
          hlNe hlAl hl64 (by rw [hLLenRaw]; simp [BTREE_CAPACITY, BTREE_B]; omega)
        have hPackR' := hPackLeaf rightLeafPtr 0#64 none rFin
          hrNe hrAl hr64 (by simp [rFin, rRaw, List.length_take, List.length_drop, hLen11, BTREE_CAPACITY, BTREE_B]; omega)
        refine Entails.trans ?_ (hExitSplit lRaw rFin hPureR.1 hPureR.2.1 hPureR.2.2)
        ipm enter as [hrLen', [hrKs', [hrTail', [hlPar, [hstack, [hm0, [hm8, [hm16, [hpool1, [hzip, [hlBlk, [hlPidx, [hlLen, [hlPad, [hlKs, [hlTail, [hrBlk, [hrPar, [hrPidx, hrPad]]]]]]]]]]]]]]]]]]]
        ipm have hlNode consuming [hlBlk, hlPar, hlPidx, hlLen, hlPad, hlKs, hlTail] by hPackL
        ipm have hrNode' consuming [hrBlk, hrPar, hrPidx, hrLen', hrPad, hrKs', hrTail'] by hPackR'
        ipm exit
        sep_perm
  -- 4-way dispatch in `blk 19..25` converging to `hBlk26`
  have hPackStackH :
      (ptsTo (ab 0 + 8#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (BitVec.ofNat 64 h))) ∗
       □ emp ∗
       ((((((((((((ptsToU64 mapPtr .full rootPtr ∗ ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h)) ∗
           ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size)) ∗
           allocOps.pool b0) ∗
           RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none leafPtr z) ∗
           RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) leafPtr
             (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf es)) ∗
           emp) ∗
           ptsToUninit (ab 0) 8) ∗
           ptsToUninit (ab 0 + 16#64) 8) ∗
           ptsToUninit (ab 0 + 24#64) 4) ∗
           ptsToUninit (ab 0 + 28#64) 4) ∗
           ptsToUninit (ab 0 + 32#64) 4) ∗
           ptsToUninit (ab 0 + 36#64) 4) ∗
           ptsToUninit (ab 0 + 40#64) 8) ⊢
      (ins16StackWithH ab h ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       allocOps.pool b0 ∗
       RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none leafPtr z ∗
       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf es)) := by
    unfold ins16StackWithH
    refine Entails.trans (sepConj_mono_right _ (sepConj_elim_right _ _)) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.rfl : _ ⊢ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 h))) ?_
    refine Entails.trans (by sep_perm)
      (sepConj_mono_left _ (pure_sepConj_intro_left hAbNw Entails.rfl))
  refine Entails.trans hPackStackH ?_
  by_cases h1 : idx < 5
  · have hu : BitVec.ule 5#64 (BitVec.ofNat 64 idx) = false := by simp [BitVec.ule]; omega
    rw [hu]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hgr : goRight = false := by simp [goRight, rustSplitParams, h1]
    have hsp : splitIdx = 4 := by simp [splitIdx, rustSplitParams, h1]
    have hni : newIdx = idx := by simp [newIdx, rustSplitParams, h1]
    rw [hgr, hsp, hni] at hBlk26
    exact hBlk26
  · have hu : BitVec.ule 5#64 (BitVec.ofNat 64 idx) = true := by simp [BitVec.ule]; omega
    rw [hu]; simp only [↓reduceIte]
    prog_steps_block
    by_cases h2 : idx = 5
    · subst h2
      simp only [beq_self_eq_true, ↓reduceIte]
      prog_steps_block
      have hgr : goRight = false := rfl
      have hsp : splitIdx = 5 := rfl
      have hni : newIdx = 5 := rfl
      rw [hgr, hsp, hni] at hBlk26
      exact hBlk26
    · have hne5 : (BitVec.ofNat 64 idx == 5#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq; simp at this; omega
      rw [hne5]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      by_cases h3 : idx = 6
      · subst h3
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hgr : goRight = true := rfl
        have hsp : splitIdx = 5 := rfl
        have hni : newIdx = 0 := rfl
        rw [hgr, hsp, hni] at hBlk26
        exact hBlk26
      · have hne6 : (BitVec.ofNat 64 idx != 6#64) = true := by
          rw [bne_iff_ne]; intro heq
          have := congrArg BitVec.toNat heq; simp at this; omega
        rw [hne6]; simp only [↓reduceIte]
        prog_steps_block
        have hsub7 : BitVec.ofNat 64 idx - 7#64 = BitVec.ofNat 64 (idx - 7) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
        rw [hsub7]
        have hgr : goRight = true := by simp [goRight, rustSplitParams, h1, h2, h3]
        have hsp : splitIdx = 6 := by simp [splitIdx, rustSplitParams, h1, h2, h3]
        have hni : newIdx = idx - 7 := by simp [newIdx, rustSplitParams, h1, h2, h3]
        rw [hgr, hsp, hni] at hBlk26
        exact hBlk26

/-! ## 8. Phase 7: Root Split (`blk 55..58 -> 13`) -/

/-- Helper closing an opened child node header with new `(par', some pIdx')`. -/
private theorem close_u16_hdr {block : BitVec 64 → Nat → SepProp}
    (ptr par' : BitVec 64) (pIdx' : Nat) (node : BTreeNode (BitVec 16) Unit) :
    (ptsTo ptr .full (Arm64.leBytes64 par') ∗
     ptsTo (ptr + 8#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 pIdx')) ∗
     ∀ₛ (p : BitVec 64) (i : Nat),
       (ptsToU64 ptr .full p ∗ ptsToU16 (ptr + 8#64) .full (BitVec.ofNat 16 i)) -∗
         RustBTreeNodeAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) ptr p (some i) node) ⊢
    RustBTreeNodeAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) ptr par' (some pIdx') node := by
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepForall_elim _ par'))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepForall_elim _ pIdx'))) ?_
  exact Entails.trans (Q := ((ptsToU64 ptr .full par' ∗ ptsToU16 (ptr + 8#64) .full (BitVec.ofNat 16 pIdx')) -∗
      RustBTreeNodeAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) ptr par' (some pIdx') node) ∗
      (ptsToU64 ptr .full par' ∗ ptsToU16 (ptr + 8#64) .full (BitVec.ofNat 16 pIdx')))
    (by unfold ptsToU64 ptsToU16; sep_perm) (sepImp_elim Entails.rfl)

/-- Phase 7 (`blk 55..58 -> 13`): allocates a new `136`-byte root internal node containing the
    single promoted separator `medKey` and two children `[oldRootPtr, rightPtr]`, updates both
    children's `(parent, parent_idx)` headers, updates `mapPtr`'s `(rootPtr, height + 1)`, reclaims
    stack allocas, and jumps to `blk 13` (`ret_inc_len_wp`). -/
private theorem root_split_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr oldRootPtr rightPtr : BitVec 64) (h : Nat) (t : BTreeNode (BitVec 16) Unit)
    (key medKey : BitVec 16) (leftNode rightNode : BTreeNode (BitVec 16) Unit) (b0 bCur : B)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hinv : BTreeInv StrictOrder.bv16 true h t)
    (hsizeLt : t.size < 2 ^ 64 - 1)
    (hAbsent : lookupList StrictOrder.bv16 t.toList key = none)
    (hReach : BTreeAllocReach allocOps.allocStep b0 bCur)
    (hcan136 : allocOps.canAlloc bCur 136)
    (hToList : leftNode.toList ++ (medKey, ()) :: rightNode.toList =
      insertListSorted StrictOrder.bv16 t.toList key ())
    (hLLen : BTreeLenWf false leftNode) (hRLen : BTreeLenWf false rightNode)
    (hLH : BTreeHeightWf h leftNode) (hRH : BTreeHeightWf h rightNode)
    (hpost : btreeInsertU16Post allocOps mapPtr (.root h t) key b0 0#64 ⊢ post [.int .w64 0#64]) :
    (ins16StackWithH ab h ∗
     ptsToU64 mapPtr .full oldRootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     allocOps.pool bCur ∗
     RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) oldRootPtr 0#64 none leftNode ∗
     RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightPtr 0#64 none rightNode) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 55
        [.int .w64 mapPtr, .int .w64 oldRootPtr, .int .w64 rightPtr,
         .int .w64 (BitVec.ofNat 64 h), .int .w64 (BitVec.zeroExtend 64 medKey)] := by
  have hhLe : h ≤ t.size := btreeHeightWf_le_size hinv.2.1 hinv.1
  -- `blk 55`: `no_alloc_shim`, `alloc(136, 8) -> newRootPtr`
  prog_steps_block
  prog_ext_call! (ins16Ext_noAllocShim allocOps) => _
  prog_steps_block
  prog_ext_call! (ins16Ext_alloc allocOps bCur 136 hcan136) => newRootPtr
  dsimp only [CallSpec.a64, List.map, AbiVal.as64]
  ipm enter as [⟨bNext, [pure hval, [hnBlk, [hnu136, hpoolNext]]]⟩,
    [hempShim, [hstack, [hm0, [hm8, [hm16, [hlNode, hrNode]]]]]]]
  rcases hval with ⟨hvalid, hstep136⟩
  have ⟨hnNe, hnAl, _, hn64⟩ := allocOps.validAlloc_basic newRootPtr 136 hvalid
  have hnNz : (newRootPtr == 0#64) = false := beq_eq_false_iff_ne.mpr hnNe
  ipm exit
  prog_steps_block
  rw [hnNz]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Split fresh 136B internal node and unpack `ins16StackWithH` for `blk 56`
  have hSplit136 : ptsToUninit newRootPtr 136 =
      (ptsToUninit newRootPtr 8 ∗ ptsToUninit (newRootPtr + 8#64) 2 ∗
       ptsToUninit (newRootPtr + 10#64) 2 ∗ ptsToUninit (newRootPtr + 12#64) 2 ∗
       ptsToUninit (newRootPtr + 14#64) 20 ∗ ptsToUninit (newRootPtr + 34#64) 6 ∗
       ptsToUninit (newRootPtr + 40#64) 8 ∗ ptsToUninit (newRootPtr + 48#64) 8 ∗
       ptsToUninit (newRootPtr + 56#64) 80) := by
    have h1 := ptsToUninit_136_split_u16Internal newRootPtr
    have hK := ptsToUninit_split (newRootPtr + 12#64) 2 20 (by decide)
    have hE1 := ptsToUninit_split (newRootPtr + 40#64) 8 88 (by decide)
    have hE2 := ptsToUninit_split (newRootPtr + 48#64) 8 80 (by decide)
    have hka : (newRootPtr + 12#64) + BitVec.ofNat 64 2 = newRootPtr + 14#64 := by
      rw [BitVec.add_assoc]; congr 1
    have hea1 : (newRootPtr + 40#64) + BitVec.ofNat 64 8 = newRootPtr + 48#64 := by
      rw [BitVec.add_assoc]; congr 1
    have hea2 : (newRootPtr + 48#64) + BitVec.ofNat 64 8 = newRootPtr + 56#64 := by
      rw [BitVec.add_assoc]; congr 1
    rw [hka] at hK; rw [hea1] at hE1; rw [hea2] at hE2
    rw [h1, hK, hE1, hE2]
    apply Entails.antisymm <;> sep_perm
  ipm enter as [_, [[[[[[[[[hnBlk, hnu136], hpoolNext], _], hstack], hm0], hm8], hm16], hlNode], hrNode]]
  ipm have [hnParU, [hnPidxU, [hnLenU, [hnK0U, [hnKTail, [hnPad, [hnE0U, [hnE1U, hnETail]]]]]]]]
    consuming hnu136 by Entails.of_eq hSplit136
  ipm have [pure hAbNw, [hs0, [hs8, [hs16, [hs24, [hs28, [hs32, [hs36, hs40]]]]]]]] consuming hstack by
    (Entails.rfl : ins16StackWithH ab h ⊢ _)
  ipm exit
  -- Step `blk 56` (does not touch `leftNode`/`rightNode`)
  prog_steps_block
  have hNoOvf : evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 h) 1#64 = false := by
    simp only [evalOvfPred, BitVec.toNat_ofNat, W.bits]
    rw [Nat.mod_eq_of_lt (by omega : h < 2 ^ 64)]
    simp; omega
  have hAdd1 : BitVec.ofNat 64 h + 1#64 = BitVec.ofNat 64 (h + 1) := by
    apply BitVec.eq_of_toNat_eq; simp
  simp only [hNoOvf, Bool.false_eq_true, ↓reduceIte]
  -- Now at `blk 57` (starts with `str`, so `ins16_elim_bupd ... 57` applies!):
  -- open `leftNode`/`rightNode` headers AND reclaim `ins16StackWithH ab h` -> `midAllocaRes`!
  have hOpenL := rustBTreeNodeAt_u16_open_hdr allocOps.block oldRootPtr 0#64 none leftNode
  have hOpenR := rustBTreeNodeAt_u16_open_hdr allocOps.block rightPtr 0#64 none rightNode
  have hReclaimStack :
      (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗
       ptsToUninit (ab 0 + 28#64) 4 ∗ ptsToUninit (ab 0 + 32#64) 4 ∗
       ptsToUninit (ab 0 + 36#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 8) ⊢
      |==> midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab :=
    Entails.trans (pure_sepConj_intro_left hAbNw Entails.rfl) (ins16StackWithH_to_alloca ab h)
  let rootRest : SepProp :=
    allocOps.block newRootPtr 136 ∗ allocOps.pool bNext ∗
    ptsToU64 mapPtr .full oldRootPtr ∗
    ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
    ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
    ptsTo newRootPtr .full (Arm64.leBytes64 0#64) ∗
    ptsToUninit (newRootPtr + 8#64) 2 ∗
    ptsTo (newRootPtr + 10#64) .full (Arm64.leBytes16 0#16) ∗
    ptsToUninit (newRootPtr + 12#64) 2 ∗
    ptsToUninit (newRootPtr + 14#64) 20 ∗
    ptsToUninit (newRootPtr + 34#64) 6 ∗
    ptsTo (newRootPtr + 40#64) .full (Arm64.leBytes64 oldRootPtr) ∗
    ptsToUninit (newRootPtr + 48#64) 8 ∗
    ptsToUninit (newRootPtr + 56#64) 80
  refine Entails.trans ?_ (ins16_elim_bupd allocOps cfg ab post 57 _)
  refine Entails.trans (Q :=
      (RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) oldRootPtr 0#64 none leftNode ∗
       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightPtr 0#64 none rightNode ∗
       (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 h) ∗
        ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗
        ptsToUninit (ab 0 + 28#64) 4 ∗ ptsToUninit (ab 0 + 32#64) 4 ∗
        ptsToUninit (ab 0 + 36#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 8)) ∗ rootRest)
    (by dsimp only [rootRest, Val.encodeLE]; sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono hOpenL (sepConj_mono hOpenR hReclaimStack))) ?_
  refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) (bupd_sepConj _ _))) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  dsimp only [rootRest]
  -- Step `blk 57 -> blk 58 -> blk 13`
  prog_steps_block
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  -- Close `oldRootPtr`, `rightPtr`, pack `newRoot`, and call `ret_inc_len_wp`!
  rw [hAdd1]
  let t' : BTreeNode (BitVec 16) Unit := .internal [(medKey, ())] [leftNode, rightNode]
  have hLen' : BTreeLenWf true t' := by
    rw [btreeLenWf_internal_iff]
    refine ⟨by simp, by simp [BTREE_CAPACITY, BTREE_B], rfl, ?_⟩
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> assumption
  have hHeight' : BTreeHeightWf (h + 1) t' := by
    rw [btreeHeightWf_internal_iff]
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> assumption
  have hToList' : t'.toList = insertListSorted StrictOrder.bv16 t.toList key () := by
    rw [BTreeNode.toList_internal, ← hToList]
    simp [interleaveEntries]
  have hCloseL := close_u16_hdr (block := allocOps.block) oldRootPtr newRootPtr 0 leftNode
  have hCloseR := close_u16_hdr (block := allocOps.block) rightPtr newRootPtr 1 rightNode
  have hPackRoot :
      (allocOps.block newRootPtr 136 ∗
       ptsTo newRootPtr .full (Arm64.leBytes64 0#64) ∗
       ptsToUninit (newRootPtr + 8#64) 2 ∗
       ptsTo (newRootPtr + 10#64) .full (Arm64.leBytes16 1#16) ∗
       ptsToUninit (newRootPtr + 34#64) 6 ∗
       ptsTo (newRootPtr + 12#64) .full (Arm64.leBytes16 medKey) ∗
       ptsToUninit (newRootPtr + 14#64) 20 ∗
       ptsTo (newRootPtr + 40#64) .full (Arm64.leBytes64 oldRootPtr) ∗
       ptsTo (newRootPtr + 48#64) .full (Arm64.leBytes64 rightPtr) ∗
       ptsToUninit (newRootPtr + 56#64) 80 ∗
       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         oldRootPtr newRootPtr (some 0) leftNode ∗
       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         rightPtr newRootPtr (some 1) rightNode) ⊢
      RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        newRootPtr 0#64 none t' := by
    rw [rustBTreeNodeAt_internal_eq]
    refine Entails.trans (Q := RustBTreeInternalAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        newRootPtr 0#64 none [(medKey, ())] [oldRootPtr, rightPtr] [leftNode, rightNode])
      ?_ (sepExists_intro (fun cPtrs => RustBTreeInternalAt allocOps.block btreeLayoutU16Set
        u16KeyRep (fun _ _ => emp) newRootPtr 0#64 none [(medKey, ())] cPtrs [leftNode, rightNode])
        [oldRootPtr, rightPtr])
    rw [rustBTreeInternalAt_u16_eq, btreeNodeDataAt_u16_eq]
    have hKBytes : u16ListBytes ([(medKey, ())].map Prod.fst) = Arm64.leBytes16 medKey := by
      simp [u16ListBytes]
    have hEJoin :
        (ptsTo (newRootPtr + 40#64) .full (Arm64.leBytes64 oldRootPtr) ∗
         ptsTo (newRootPtr + 48#64) .full (Arm64.leBytes64 rightPtr)) =
        ptsTo (newRootPtr + 40#64) .full (usizeListBytes [oldRootPtr, rightPtr]) := by
      have h1 : usizeListBytes [oldRootPtr, rightPtr] =
          Arm64.leBytes64 oldRootPtr ++ Arm64.leBytes64 rightPtr := by
        simp [usizeListBytes]
      have h2 : (newRootPtr + 40#64) + BitVec.ofNat 64 (Arm64.leBytes64 oldRootPtr).length =
          newRootPtr + 48#64 := by
        simp only [Arm64.leBytes64, List.length_cons, List.length_nil]
        rw [BitVec.add_assoc]; congr 1
      rw [h1, ptsTo_append (by simp [Arm64.leBytes64]), h2]
    have hChPack :
        (RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
           oldRootPtr newRootPtr (some 0) leftNode ∗
         RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
           rightPtr newRootPtr (some 1) rightNode) ⊢
        RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
          newRootPtr 0 [oldRootPtr, rightPtr] [leftNode, rightNode] := by
      rw [rustBTreeChildrenAt_cons, rustBTreeChildrenAt_cons, rustBTreeChildrenAt_nil]
      sep_perm
    rw [hKBytes, ← hEJoin]
    dsimp only [List.length_cons, List.length_nil, BTREE_CAPACITY, BTREE_MAX_EDGES, BTREE_B]
    refine pure_sepConj_intro_left ⟨rfl, rfl, hn64⟩ ?_
    refine Entails.trans (Q := allocOps.block newRootPtr 136 ∗
        (((ptsToU64 newRootPtr .full 0#64 ∗ ptsToUninit (newRootPtr + 8#64) 2 ∗
           ptsToU16 (newRootPtr + 10#64) .full (BitVec.ofNat 16 1) ∗ ptsToUninit (newRootPtr + 34#64) 6) ∗
          ptsTo (newRootPtr + 12#64) .full (Arm64.leBytes16 medKey) ∗
          ptsToUninit (newRootPtr + 14#64) 20) ∗
         (ptsTo (newRootPtr + 40#64) .full (Arm64.leBytes64 oldRootPtr) ∗
          ptsTo (newRootPtr + 48#64) .full (Arm64.leBytes64 rightPtr)) ∗
         ptsToUninit (newRootPtr + 56#64) 80 ∗
         (RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
            oldRootPtr newRootPtr (some 0) leftNode ∗
          RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
            rightPtr newRootPtr (some 1) rightNode)))
      (by unfold ptsToU64 ptsToU16; sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono
      (pure_sepConj_intro_left ⟨hnNe, hnAl, by omega, by decide⟩ Entails.rfl)
      (sepConj_mono_right _ (sepConj_mono_right _ hChPack)))
  -- Dispatch to `ret_inc_len_wp` (`blk 13`)
  refine Entails.trans ?_ (ret_inc_len_wp allocOps cfg ab post mapPtr t.size
    (allocOps.pool bNext ∗
     ptsToU64 mapPtr .full newRootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 (h + 1)) ∗
     RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
       newRootPtr 0#64 none t')
    (Entails.trans ?_ hpost))
  · dsimp only [Val.encodeLE]
    refine Entails.trans (Q :=
        midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
        ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
        allocOps.pool bNext ∗
        ptsToU64 mapPtr .full newRootPtr ∗
        ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 (h + 1)) ∗
        (allocOps.block newRootPtr 136 ∗
         ptsTo newRootPtr .full (Arm64.leBytes64 0#64) ∗
         ptsToUninit (newRootPtr + 8#64) 2 ∗
         ptsTo (newRootPtr + 10#64) .full (Arm64.leBytes16 1#16) ∗
         ptsToUninit (newRootPtr + 34#64) 6 ∗
         ptsTo (newRootPtr + 12#64) .full (Arm64.leBytes16 medKey) ∗
         ptsToUninit (newRootPtr + 14#64) 20 ∗
         ptsTo (newRootPtr + 40#64) .full (Arm64.leBytes64 oldRootPtr) ∗
         ptsTo (newRootPtr + 48#64) .full (Arm64.leBytes64 rightPtr) ∗
         ptsToUninit (newRootPtr + 56#64) 80 ∗
         (ptsTo oldRootPtr .full (Arm64.leBytes64 newRootPtr) ∗
          ptsTo (oldRootPtr + 8#64) .full (Arm64.leBytes16 0#16) ∗
          ∀ₛ (par' : BitVec 64) (pIdx' : Nat),
            (ptsToU64 oldRootPtr .full par' ∗ ptsToU16 (oldRootPtr + 8#64) .full (BitVec.ofNat 16 pIdx')) -∗
              RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                oldRootPtr par' (some pIdx') leftNode) ∗
         (ptsTo rightPtr .full (Arm64.leBytes64 newRootPtr) ∗
          ptsTo (rightPtr + 8#64) .full (Arm64.leBytes16 1#16) ∗
          ∀ₛ (par' : BitVec 64) (pIdx' : Nat),
            (ptsToU64 rightPtr .full par' ∗ ptsToU16 (rightPtr + 8#64) .full (BitVec.ofNat 16 pIdx')) -∗
              RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                rightPtr par' (some pIdx') rightNode)))
      (by unfold ptsToU64; sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono hCloseL hCloseR))))))))))) hPackRoot
  · refine Entails.trans (Q :=
        ptsToU64 mapPtr .full newRootPtr ∗
        ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 (h + 1)) ∗
        ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (t.size + 1)) ∗
        RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
          newRootPtr 0#64 none t' ∗
        allocOps.pool bNext)
      (by sep_perm) ?_
    exact btreeInsertU16Post_inserted allocOps mapPtr newRootPtr h (h + 1) t t' key b0 bNext
      hmap hinv hAbsent hLen' hHeight' hToList'
      (hReach.trans (BTreeAllocReach.single hstep136))

/-! ## 9. Phase 6: Non-Full Internal Insert (`blk 59..64 -> 13`) -/

/-- Opened child headers `(parentPtr, parentIdx)` for a list of child subtrees. -/
private def RustBTreeChildrenOpenedHdr (block : BitVec 64 → Nat → SepProp) :
    List (BitVec 64) → List (BTreeNode (BitVec 16) Unit) → SepProp
  | [], [] => emp
  | p :: ps, n :: ns =>
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 2 ∗
       ∀ₛ (par' : BitVec 64) (pIdx' : Nat),
         (ptsToU64 p .full par' ∗ ptsToU16 (p + 8#64) .full (BitVec.ofNat 16 pIdx')) -∗
           RustBTreeNodeAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) p par' (some pIdx') n) ∗
      RustBTreeChildrenOpenedHdr block ps ns
  | _, _ => ⌜False⌝

private theorem rustBTreeChildrenAnyHdr_open_all (block : BitVec 64 → Nat → SepProp)
    (ptrs : List (BitVec 64)) (nodes : List (BTreeNode (BitVec 16) Unit)) :
    RustBTreeChildrenAnyHdr block ptrs nodes ⊢ |==> RustBTreeChildrenOpenedHdr block ptrs nodes := by
  induction ptrs generalizing nodes with
  | nil =>
      cases nodes with
      | nil => exact bupd_intro _
      | cons _ _ => exact Entails.trans (by sep_perm : ⌜False⌝ ⊢ ⌜False⌝ ∗ emp) (pure_sepConj_elim_left False.elim)
  | cons p ps ih =>
      cases nodes with
      | nil => exact Entails.trans (by sep_perm : ⌜False⌝ ⊢ ⌜False⌝ ∗ emp) (pure_sepConj_elim_left False.elim)
      | cons n ns =>
          dsimp only [RustBTreeChildrenAnyHdr, RustBTreeChildrenOpenedHdr]
          ipm enter as [⟨par, ⟨pIdx, hHead⟩⟩, hTail]
          ipm update hOpen consuming hHead by rustBTreeNodeAt_u16_open_hdr block p par pIdx n
          ipm update hRest consuming hTail by ih ns
          ipm exit
          exact Entails.trans (by sep_perm) (bupd_intro _)

/-- Pure helper: inserting `(sepKey, ())` and `(leftNode, rightNode)` into a zipper frame `f`
    preserves the in-order entry list and length/height invariants. -/
private theorem internal_insert_nonfull_pure
    (f : BTreeZipPtrFrame (BitVec 16) Unit) (rest : List (BTreeZipPtrFrame (BitVec 16) Unit))
    (childH : Nat) (leftNode rightNode : BTreeNode (BitVec 16) Unit) (sepKey : BitVec 16)
    (hLenF : f.leftChildren.length = f.leftEntries.length ∧ f.rightChildren.length = f.rightEntries.length)
    (hZipLen : BTreeZipper.LenWf ((f :: rest).map BTreeZipPtrFrame.toPure))
    (hZipH : BTreeZipper.HeightWf childH ((f :: rest).map BTreeZipPtrFrame.toPure))
    (hParentLt : f.leftEntries.length + f.rightEntries.length < BTREE_CAPACITY)
    (hLLen : BTreeLenWf false leftNode) (hRLen : BTreeLenWf false rightNode)
    (hLH : BTreeHeightWf childH leftNode) (hRH : BTreeHeightWf childH rightNode) :
    let parent' : BTreeNode (BitVec 16) Unit :=
      .internal (f.leftEntries ++ (sepKey, ()) :: f.rightEntries)
        (f.leftChildren ++ leftNode :: rightNode :: f.rightChildren)
    let restPure : BTreeZipper (BitVec 16) Unit := rest.map BTreeZipPtrFrame.toPure
    BTreeLenWf true (BTreeZipper.plug restPure parent') ∧
    BTreeHeightWf (childH + (f :: rest).length) (BTreeZipper.plug restPure parent') ∧
    (BTreeZipper.plug restPure parent').toList =
      BTreeZipper.leftToList ((f :: rest).map BTreeZipPtrFrame.toPure) ++
        leftNode.toList ++ (sepKey, ()) :: rightNode.toList ++
        BTreeZipper.rightToList ((f :: rest).map BTreeZipPtrFrame.toPure) := by
  intro parent' restPure
  have hParentLen : BTreeLenWf rest.isEmpty parent' := by
    rw [btreeLenWf_internal_iff]
    have hfLen : f.toPure.LenWf rest.isEmpty := by
      cases rest with
      | nil => simpa [BTreeZipper.LenWf] using hZipLen
      | cons g rest' => exact hZipLen.1
    have hChildMem : ∀ c ∈ f.leftChildren ++ leftNode :: rightNode :: f.rightChildren, BTreeLenWf false c := by
      intro c hc
      simp only [List.mem_append, List.mem_cons] at hc
      rcases hc with hL | rfl | rfl | hR
      · exact hfLen.2.2.2.2.1 c hL
      · exact hLLen
      · exact hRLen
      · exact hfLen.2.2.2.2.2 c hR
    have hMin : if rest.isEmpty then 1 ≤ (f.leftEntries ++ (sepKey, ()) :: f.rightEntries).length
        else BTREE_MIN_LEN ≤ (f.leftEntries ++ (sepKey, ()) :: f.rightEntries).length := by
      have h0 := hfLen.1
      simp only [BTreeZipFrame.totalEntries, BTreeZipPtrFrame.toPure, List.length_append, List.length_cons] at h0 ⊢
      cases hE : rest.isEmpty <;> simp only [hE, ↓reduceIte, Bool.false_eq_true] at h0 ⊢ <;> omega
    refine ⟨hMin, by simp [List.length_append, List.length_cons]; omega,
      by simp [List.length_append, List.length_cons]; omega, hChildMem⟩
  have hRestLen : BTreeZipper.LenWf restPure := by
    cases rest with
    | nil => trivial
    | cons g rest' => exact hZipLen.2
  have hPlugLen : BTreeLenWf true (BTreeZipper.plug restPure parent') := by
    refine BTreeZipper.lenWf_plug restPure parent' hRestLen ?_
    cases rest <;> simpa [restPure] using hParentLen
  have hParentH : BTreeHeightWf (childH + 1) parent' := by
    rw [btreeHeightWf_internal_iff]
    intro c hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hL | rfl | rfl | hR
    · exact hZipH.1.1 c hL
    · exact hLH
    · exact hRH
    · exact hZipH.1.2 c hR
  have hPlugH : BTreeHeightWf (childH + (f :: rest).length) (BTreeZipper.plug restPure parent') := by
    have h1 := BTreeZipper.heightWf_plug restPure (childH + 1) parent' hZipH.2 hParentH
    have heq : childH + 1 + restPure.length = childH + (f :: rest).length := by
      simp [restPure]; omega
    rwa [heq] at h1
  have hRestLens : ∀ g ∈ restPure, g.leftChildren.length = g.leftEntries.length :=
    fun g hg => (BTreeZipper.frame_lengths_of_lenWf hRestLen g hg).1
  have hParToList : parent'.toList =
      f.toPure.leftToList ++ leftNode.toList ++ (sepKey, ()) :: rightNode.toList ++ f.toPure.rightToList := by
    dsimp only [parent', BTreeZipFrame.leftToList, BTreeZipFrame.rightToList, BTreeZipPtrFrame.toPure]
    rw [BTreeNode.toList_internal]
    have h1 : ∀ (les : List (BitVec 16 × Unit)) (lcs : List (List (BitVec 16 × Unit)))
        (rEs : List (BitVec 16 × Unit)) (lMid rMid : List (BitVec 16 × Unit))
        (rCs : List (List (BitVec 16 × Unit))),
        lcs.length = les.length →
        interleaveEntries (les ++ (sepKey, ()) :: rEs) (lcs ++ lMid :: rMid :: rCs) =
        interleaveEntries les (lcs ++ [[]]) ++ lMid ++ (sepKey, ()) :: (rMid ++ interleaveEntries rEs ([] :: rCs)) := by
      intro les
      induction les with
      | nil =>
          intro lcs rEs lMid rMid rCs hlen
          cases lcs with
          | nil =>
              cases rEs with
              | nil => cases rCs <;> simp [interleaveEntries]
              | cons e es => simp [interleaveEntries]
          | cons _ _ => simp at hlen
      | cons e es ih =>
          intro lcs rEs lMid rMid rCs hlen
          cases lcs with
          | nil => simp at hlen
          | cons c cs =>
              simp only [List.length_cons, Nat.succ.injEq] at hlen
              simp only [List.cons_append, interleaveEntries]
              rw [ih cs rEs lMid rMid rCs hlen]
              simp [List.append_assoc]
    have hMap : (f.leftChildren ++ leftNode :: rightNode :: f.rightChildren).map BTreeNode.toList =
        f.leftChildren.map BTreeNode.toList ++
          leftNode.toList :: rightNode.toList :: f.rightChildren.map BTreeNode.toList := by
      simp
    rw [hMap, h1 f.leftEntries (f.leftChildren.map BTreeNode.toList) f.rightEntries
      leftNode.toList rightNode.toList (f.rightChildren.map BTreeNode.toList)
      (by simp [hLenF.1])]
    simp [List.append_assoc]
  have hPlugToList : (BTreeZipper.plug restPure parent').toList =
      BTreeZipper.leftToList ((f :: rest).map BTreeZipPtrFrame.toPure) ++
        leftNode.toList ++ (sepKey, ()) :: rightNode.toList ++
        BTreeZipper.rightToList ((f :: rest).map BTreeZipPtrFrame.toPure) := by
    rw [BTreeZipper.toList_plug restPure parent' hRestLens, hParToList]
    simp only [List.map_cons, BTreeZipper.leftToList, BTreeZipper.rightToList, restPure, List.append_assoc]
  exact ⟨hPlugLen, hPlugH, hPlugToList⟩

/-- Block 63 (`0x4b8..0x4d8 -> 13`): child `(parent, parent_idx)` fixup loop after inserting into a
    non-full parent internal node (`parLen < 11`). Updates children at indices
    `startIdx .. parLen + 1` (loop counter `x8 = startIdx + 5`), reading each child pointer from
    `[parPtr + x8 * 8] = [parPtr + 40 + 8 * startIdx]` and closing its opened header into
    `RustBTreeChildrenAt`. -/
private theorem fixup_nonfull_children_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr parPtr : BitVec 64) (parLen : Nat) (R : SepProp)
    (hParLt : parLen < 11)
    (ptrs : List (BitVec 64)) (nodes : List (BTreeNode (BitVec 16) Unit)) (startIdx : Nat)
    (hNonEmpty : ptrs ≠ []) (hEqLen : ptrs.length = nodes.length)
    (hEnd : startIdx + ptrs.length = parLen + 2)
    (hDone :
      (ptsTo (parPtr + BitVec.ofNat 64 (40 + 8 * startIdx)) .full (usizeListBytes ptrs) ∗
       RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         parPtr startIdx ptrs nodes ∗ R) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 13 [.int .w64 mapPtr]) :
    (ptsTo (parPtr + BitVec.ofNat 64 (40 + 8 * startIdx)) .full (usizeListBytes ptrs) ∗
     RustBTreeChildrenOpenedHdr allocOps.block ptrs nodes ∗ R) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 63
        [.int .w64 mapPtr, .int .w64 (BitVec.ofNat 64 (startIdx + 5)),
         .int .w64 parPtr, .int .w64 (0#64 - BitVec.ofNat 64 parLen)] := by
  induction ptrs generalizing nodes startIdx R with
  | nil => exact absurd rfl hNonEmpty
  | cons p ps ih =>
      cases nodes with
      | nil => simp at hEqLen
      | cons n ns =>
          simp only [List.length_cons, Nat.succ.injEq] at hEqLen
          have hSplitEdge :
              ptsTo (parPtr + BitVec.ofNat 64 (40 + 8 * startIdx)) .full (usizeListBytes (p :: ps)) =
              (ptsTo (parPtr + (BitVec.ofNat 64 (startIdx + 5) <<< 3)) .full (Arm64.leBytes64 p) ∗
               ptsTo (parPtr + BitVec.ofNat 64 (40 + 8 * (startIdx + 1))) .full (usizeListBytes ps)) := by
            have h1 : usizeListBytes (p :: ps) = Arm64.leBytes64 p ++ usizeListBytes ps := by
              simp [usizeListBytes]
            have hAddr0 : parPtr + BitVec.ofNat 64 (40 + 8 * startIdx) =
                parPtr + (BitVec.ofNat 64 (startIdx + 5) <<< 3) := by
              congr 1; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
              rw [Nat.mod_eq_of_lt (by omega : startIdx + 5 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 40 + 8 * startIdx < 2 ^ 64)]
              have hshl : (startIdx + 5) <<< 3 = 8 * (startIdx + 5) := by
                rw [Nat.shiftLeft_eq]; omega
              rw [hshl]; omega
            have hAddr1 : (parPtr + BitVec.ofNat 64 (40 + 8 * startIdx)) +
                BitVec.ofNat 64 (Arm64.leBytes64 p).length =
                parPtr + BitVec.ofNat 64 (40 + 8 * (startIdx + 1)) := by
              simp only [Arm64.leBytes64, List.length_cons, List.length_nil]
              rw [BitVec.add_assoc]; congr 1
              apply BitVec.eq_of_toNat_eq; simp; omega
            rw [h1, ptsTo_append (by simp only [Arm64.leBytes64, List.length_cons, List.length_nil, usizeListBytes_length]; simp only [List.length_cons] at hEnd; omega), hAddr1, hAddr0]
          dsimp only [RustBTreeChildrenOpenedHdr]
          rw [hSplitEdge]
          prog_steps_block
          have hPidx16 : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 (startIdx + 5)) - 5#32) =
              BitVec.ofNat 16 startIdx := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : startIdx + 5 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : startIdx + 5 < 2 ^ 32)]
            have hsub : (2 ^ 32 - 5 + (startIdx + 5)) % 2 ^ 32 = startIdx := by omega
            rw [hsub]
          have hStepX8 : BitVec.ofNat 64 (startIdx + 5) + 1#64 = BitVec.ofNat 64 (startIdx + 1 + 5) := by
            apply BitVec.eq_of_toNat_eq; simp
          rw [hPidx16]
          have hCloseP := close_u16_hdr (block := allocOps.block) p parPtr startIdx n
          cases ps with
          | nil =>
              cases ns with
              | cons _ _ => simp at hEqLen
              | nil =>
                  have hCmpNe : ((0#64 - BitVec.ofNat 64 parLen) + (BitVec.ofNat 64 (startIdx + 5) + 1#64) != 7#64) = false := by
                    rw [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
                    simp only [List.length_cons, List.length_nil] at hEnd
                    rw [Nat.mod_eq_of_lt (by omega : parLen < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : startIdx + 5 < 2 ^ 64)]
                    omega
                  simp only [hCmpNe, Bool.false_eq_true, ↓reduceIte]
                  prog_steps_block
                  refine Entails.trans ?_ hDone
                  rw [hSplitEdge, rustBTreeChildrenAt_cons, rustBTreeChildrenAt_nil]
                  dsimp only [Val.encodeLE]
                  refine Entails.trans (Q :=
                      (ptsTo (parPtr + (BitVec.ofNat 64 (startIdx + 5) <<< 3)) .full (Arm64.leBytes64 p) ∗
                       ptsTo (parPtr + BitVec.ofNat 64 (40 + 8 * (startIdx + 1))) .full (usizeListBytes [])) ∗
                      ((ptsTo p .full (Arm64.leBytes64 parPtr) ∗
                        ptsTo (p + 8#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 startIdx)) ∗
                        ∀ₛ (par' : BitVec 64) (pIdx' : Nat),
                          (ptsToU64 p .full par' ∗ ptsToU16 (p + 8#64) .full (BitVec.ofNat 16 pIdx')) -∗
                            RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) p par' (some pIdx') n) ∗ emp) ∗ R)
                    (by sep_perm) ?_
                  exact sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ hCloseP))
          | cons p' ps' =>
              have hCmpNe : ((0#64 - BitVec.ofNat 64 parLen) + (BitVec.ofNat 64 (startIdx + 5) + 1#64) != 7#64) = true := by
                rw [bne_iff_ne]; intro heq
                have h := congrArg BitVec.toNat heq
                simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at h
                simp only [List.length_cons] at hEnd
                rw [Nat.mod_eq_of_lt (by omega : parLen < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : startIdx + 5 < 2 ^ 64)] at h
                omega
              rw [hCmpNe]; simp only [↓reduceIte, hStepX8]
              let R' : SepProp :=
                ptsTo (parPtr + (BitVec.ofNat 64 (startIdx + 5) <<< 3)) .full (Arm64.leBytes64 p) ∗
                RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) p parPtr (some startIdx) n ∗ R
              have hNext := ih R' ns (startIdx + 1) (by simp) hEqLen
                (by simp only [List.length_cons] at hEnd ⊢; omega)
                (by
                  refine Entails.trans ?_ hDone
                  rw [hSplitEdge, rustBTreeChildrenAt_cons]
                  dsimp only [R']; sep_perm)
              refine Entails.trans ?_ hNext
              dsimp only [R', Val.encodeLE]
              refine Entails.trans (Q :=
                  ptsTo (parPtr + BitVec.ofNat 64 (40 + 8 * (startIdx + 1))) .full (usizeListBytes (p' :: ps')) ∗
                  RustBTreeChildrenOpenedHdr allocOps.block (p' :: ps') ns ∗
                  ptsTo (parPtr + (BitVec.ofNat 64 (startIdx + 5) <<< 3)) .full (Arm64.leBytes64 p) ∗
                  (ptsTo p .full (Arm64.leBytes64 parPtr) ∗
                   ptsTo (p + 8#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 startIdx)) ∗
                   ∀ₛ (par' : BitVec 64) (pIdx' : Nat),
                     (ptsToU64 p .full par' ∗ ptsToU16 (p + 8#64) .full (BitVec.ofNat 16 pIdx')) -∗
                       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) p par' (some pIdx') n) ∗ R)
                (by sep_perm) ?_
              exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hCloseP)))

/-- Phase 6 (`blk 59..64 -> 13`): inserts promoted `(sepKey, rightPtr)` into a non-full parent
    internal node (`parentLen < 11`), shifts trailing keys and child pointers right via `memmove`,
    updates `(parent, parent_idx)` headers of `rightPtr :: f.rightChildPtrs` in `blk 63`, plugs
    `rest`, reclaims stack allocas, and jumps to `blk 13`. -/
private theorem internal_insert_nonfull_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr rootPtr leftPtr rightPtr : BitVec 64)
    (h childH : Nat) (t : BTreeNode (BitVec 16) Unit) (key sepKey : BitVec 16)
    (leftNode rightNode : BTreeNode (BitVec 16) Unit)
    (f : BTreeZipPtrFrame (BitVec 16) Unit) (rest : List (BTreeZipPtrFrame (BitVec 16) Unit))
    (b0 bCur : B)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hinv : BTreeInv StrictOrder.bv16 true h t)
    (hAbsent : lookupList StrictOrder.bv16 t.toList key = none)
    (hReach : BTreeAllocReach allocOps.allocStep b0 bCur)
    (hHeightEq : childH + (f :: rest).length = h)
    (hZipLen : BTreeZipper.LenWf ((f :: rest).map BTreeZipPtrFrame.toPure))
    (hZipH : BTreeZipper.HeightWf childH ((f :: rest).map BTreeZipPtrFrame.toPure))
    (hParentLt : f.leftEntries.length + f.rightEntries.length < BTREE_CAPACITY)
    (hLLen : BTreeLenWf false leftNode) (hRLen : BTreeLenWf false rightNode)
    (hLH : BTreeHeightWf childH leftNode) (hRH : BTreeHeightWf childH rightNode)
    (hToList :
      BTreeZipper.leftToList ((f :: rest).map BTreeZipPtrFrame.toPure) ++
        leftNode.toList ++ (sepKey, ()) :: rightNode.toList ++
        BTreeZipper.rightToList ((f :: rest).map BTreeZipPtrFrame.toPure) =
      insertListSorted StrictOrder.bv16 t.toList key ())
    (hpost : btreeInsertU16Post allocOps mapPtr (.root h t) key b0 0#64 ⊢ post [.int .w64 0#64]) :
    (ins16StackWithH ab h ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     allocOps.pool bCur ∗
     RustBTreeZipFrameAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
       (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leftPtr f ∗
     RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
       rootPtr 0#64 none f.nodePtr rest ∗
     RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
       leftPtr f.nodePtr (some f.holeIdx) leftNode ∗
     RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
       rightPtr 0#64 none rightNode) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 59
        [.int .w64 mapPtr, .int .w64 f.nodePtr, .int .w64 rightPtr,
         .int .w64 (BitVec.zeroExtend 64 sepKey),
         .int .w64 (BitVec.ofNat 64 (f.leftEntries.length + f.rightEntries.length)),
         .int .w64 (BitVec.ofNat 64 f.holeIdx)] := by
  let parPtr := f.nodePtr
  let idx := f.holeIdx
  let parLen := f.leftEntries.length + f.rightEntries.length
  let es := f.leftEntries ++ f.rightEntries
  let cps := f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs
  -- Open `RustBTreeZipFrameAt` and `BTreeNodeDataAt`
  ipm enter as [hstack, [hm0, [hm8, [hm16, [hpool, [hframe, [hzipRest, [hlNode, hrNode]]]]]]]]
  ipm have [pure hfMeta, [hpBlk, [hpData, [hpEdges, [hpETail, [hLCh, hRCh]]]]]] consuming hframe by
    Entails.of_eq (rustBTreeZipFrameAt_u16_eq allocOps.block (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leftPtr f)
  rcases hfMeta with ⟨hlpLen, hlcLen, hrpLen, hrcLen, hp136⟩
  ipm have [pure hpWf, [[hpPar, [hpPidx, [hpLen, hpPad]]], [hpKeys, hpKTail]]] consuming hpData by
    Entails.of_eq (btreeNodeDataAt_u16_eq parPtr (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) es)
  rcases hpWf with ⟨hpNe, hpAl, hp40, _⟩
  ipm exit
  have hPar136 : parPtr.toNat + 136 ≤ 2 ^ 64 := hp136
  have hEsLen : es.length = parLen := by simp [es, parLen]
  have hIdxEq : idx = f.leftEntries.length := by simp [idx, BTreeZipPtrFrame.holeIdx]
  have hCpsLen : cps.length = parLen + 1 := by simp [cps, parLen]; omega
  have hIdxLe : idx ≤ parLen := by omega
  have hParLt11 : parLen < 11 := by simpa [BTREE_CAPACITY, BTREE_B] using hParentLt
  -- Pure invariants for the plugged tree
  have hPure := internal_insert_nonfull_pure f rest childH leftNode rightNode sepKey
    ⟨hlcLen, hrcLen⟩ hZipLen hZipH hParentLt hLLen hRLen hLH hRH
  dsimp only at hPure
  rcases hPure with ⟨hPlugLen, hPlugH, hPlugToList⟩
  rw [hHeightEq] at hPlugH
  rw [hToList] at hPlugToList
  -- Step `blk 59` (`cmp idx, parLen`)
  prog_steps_block
  have hUleEq : (BitVec.truncate 32 (BitVec.ofNat 64 parLen)).ule
      (BitVec.truncate 32 (BitVec.ofNat 64 idx)) = decide (parLen ≤ idx) := by
    simp only [BitVec.ule, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : parLen < 2 ^ 64), Nat.mod_eq_of_lt (by omega : parLen < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]
  -- Unified continuation at `blk 61` after optional `memmove`s
  have hBlk61 :
      (ins16StackWithH ab h ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       allocOps.pool bCur ∗
       allocOps.block parPtr 136 ∗
       ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗
       (match zipHoleParentIdx none rest with
        | none => ptsToUninit (parPtr + 8#64) 2
        | some i => ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
       ptsToU16 (parPtr + 10#64) .full (BitVec.ofNat 16 parLen) ∗
       ptsToUninit (parPtr + 34#64) 6 ∗
       ptsTo (parPtr + 12#64) .full (u16ListBytes (f.leftEntries.map Prod.fst)) ∗
       ptsToUninit (parPtr + 12#64 + (BitVec.ofNat 64 idx <<< 1)) 2 ∗
       ptsTo (parPtr + 12#64 + (BitVec.ofNat 64 (idx + 1) <<< 1)) .full (u16ListBytes (f.rightEntries.map Prod.fst)) ∗
       ptsToUninit (parPtr + BitVec.ofNat 64 (12 + 2 * (parLen + 1))) (2 * (BTREE_CAPACITY - (parLen + 1))) ∗
       ptsTo (parPtr + 40#64) .full (usizeListBytes (f.leftChildPtrs ++ [leftPtr])) ∗
       ptsToUninit (parPtr + ((BitVec.ofNat 64 idx + 1#64) <<< 3) + 40#64) 8 ∗
       ptsTo (parPtr + BitVec.ofNat 64 (40 + 8 * (idx + 2))) .full (usizeListBytes f.rightChildPtrs) ∗
       ptsToUninit (parPtr + BitVec.ofNat 64 (40 + 8 * (parLen + 2))) (8 * (BTREE_MAX_EDGES - (parLen + 2))) ∗
       RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0 f.leftChildPtrs f.leftChildren ∗
       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) leftPtr parPtr (some idx) leftNode ∗
       RustBTreeChildrenAnyHdr allocOps.block (rightPtr :: f.rightChildPtrs) (rightNode :: f.rightChildren) ∗
       RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none parPtr rest) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 61
        [.int .w64 mapPtr,
         .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 parLen) + 1#32)),
         .int .w64 (BitVec.ofNat 64 idx + 1#64),
         .int .w64 parPtr, .int .w64 rightPtr,
         .int .w64 (parPtr + 12#64 + (BitVec.ofNat 64 idx <<< 1)),
         .int .w64 (BitVec.zeroExtend 64 sepKey),
         .int .w64 (BitVec.ofNat 64 parLen),
         .int .w64 (BitVec.ofNat 64 idx)] := by
    -- Open all `rightPtr :: f.rightChildPtrs` headers AND reclaim `ins16StackWithH` at `blk 61`
    refine Entails.trans ?_ (ins16_elim_bupd allocOps cfg ab post 61 _)
    have hOpenCh := rustBTreeChildrenAnyHdr_open_all allocOps.block (rightPtr :: f.rightChildPtrs) (rightNode :: f.rightChildren)
    refine Entails.trans (Q :=
        (ins16StackWithH ab h ∗
         RustBTreeChildrenAnyHdr allocOps.block (rightPtr :: f.rightChildPtrs) (rightNode :: f.rightChildren)) ∗ _)
      (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono (ins16StackWithH_to_alloca ab h) hOpenCh)) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_sepConj _ _)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    prog_steps_block
    have hNotHs : BitVec.ule (BitVec.ofNat 64 parLen + 2#64) (BitVec.ofNat 64 idx + 1#64) = false := by
      simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : parLen < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : parLen + 2 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)]
      simp; omega
    simp only [hNotHs, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    -- Join `rightPtr :: f.rightChildPtrs` edges at `parPtr + 40 + 8*(idx+1)` and call `fixup_nonfull_children_wp`!
    have hIdx6 : BitVec.ofNat 64 idx + 6#64 = BitVec.ofNat 64 ((idx + 1) + 5) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [hIdx6]
    have hLen16 : BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 parLen) + 1#32)) =
        BitVec.ofNat 16 (parLen + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : parLen < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : parLen < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : parLen + 1 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : parLen + 1 < 2 ^ 64)]
    have hREdgesJoin :
        (ptsTo (parPtr + ((BitVec.ofNat 64 idx + 1#64) <<< 3) + 40#64) .full (Arm64.leBytes64 rightPtr) ∗
         ptsTo (parPtr + BitVec.ofNat 64 (40 + 8 * (idx + 2))) .full (usizeListBytes f.rightChildPtrs)) =
        ptsTo (parPtr + BitVec.ofNat 64 (40 + 8 * (idx + 1))) .full (usizeListBytes (rightPtr :: f.rightChildPtrs)) := by
      have h1 : usizeListBytes (rightPtr :: f.rightChildPtrs) =
          Arm64.leBytes64 rightPtr ++ usizeListBytes f.rightChildPtrs := by simp [usizeListBytes]
      have hA0 : parPtr + ((BitVec.ofNat 64 idx + 1#64) <<< 3) + 40#64 =
          parPtr + BitVec.ofNat 64 (40 + 8 * (idx + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)]
        have hshl : (idx + 1) <<< 3 = 8 * (idx + 1) := by rw [Nat.shiftLeft_eq]; omega
        rw [hshl]; omega
      have hA1 : (parPtr + BitVec.ofNat 64 (40 + 8 * (idx + 1))) +
          BitVec.ofNat 64 (Arm64.leBytes64 rightPtr).length =
          parPtr + BitVec.ofNat 64 (40 + 8 * (idx + 2)) := by
        simp only [Arm64.leBytes64, List.length_cons, List.length_nil]
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [h1, ptsTo_append (by simp [Arm64.leBytes64, usizeListBytes_length]; omega), hA1, hA0]
    let parent' : BTreeNode (BitVec 16) Unit :=
      .internal (f.leftEntries ++ (sepKey, ()) :: f.rightEntries)
        (f.leftChildren ++ leftNode :: rightNode :: f.rightChildren)
    let cps' : List (BitVec 64) := f.leftChildPtrs ++ leftPtr :: rightPtr :: f.rightChildPtrs
    let fixR : SepProp :=
      midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
      ptsToU64 mapPtr .full rootPtr ∗
      ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
      ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
      allocOps.pool bCur ∗
      allocOps.block parPtr 136 ∗
      ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗
      (match zipHoleParentIdx none rest with
       | none => ptsToUninit (parPtr + 8#64) 2
       | some i => ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
      ptsTo (parPtr + 10#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 (parLen + 1))) ∗
      ptsToUninit (parPtr + 34#64) 6 ∗
      ptsTo (parPtr + 12#64) .full (u16ListBytes (f.leftEntries.map Prod.fst)) ∗
      ptsTo (parPtr + 12#64 + (BitVec.ofNat 64 idx <<< 1)) .full (Arm64.leBytes16 sepKey) ∗
      ptsTo (parPtr + 12#64 + (BitVec.ofNat 64 (idx + 1) <<< 1)) .full (u16ListBytes (f.rightEntries.map Prod.fst)) ∗
      ptsToUninit (parPtr + BitVec.ofNat 64 (12 + 2 * (parLen + 1))) (2 * (BTREE_CAPACITY - (parLen + 1))) ∗
      ptsTo (parPtr + 40#64) .full (usizeListBytes (f.leftChildPtrs ++ [leftPtr])) ∗
      ptsToUninit (parPtr + BitVec.ofNat 64 (40 + 8 * (parLen + 2))) (8 * (BTREE_MAX_EDGES - (parLen + 2))) ∗
      RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0 f.leftChildPtrs f.leftChildren ∗
      RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) leftPtr parPtr (some idx) leftNode ∗
      RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none parPtr rest
    refine Entails.trans ?_ (fixup_nonfull_children_wp allocOps cfg ab post mapPtr parPtr parLen fixR
      hParLt11 (rightPtr :: f.rightChildPtrs) (rightNode :: f.rightChildren) (idx + 1)
      (by simp) (by simp [hrpLen]) (by simp [parLen, hIdxEq]; omega) ?_)
    · dsimp only [fixR, Val.encodeLE]
      rw [hLen16, ← hREdgesJoin]
      cases zipHoleParentIdx none rest <;> dsimp only <;> sep_perm
    · -- After `blk 63` finishes, pack `parent'`, plug `rest`, and call `ret_inc_len_wp`!
      dsimp only [fixR]
      have hKeysJoin :
          (ptsTo (parPtr + 12#64) .full (u16ListBytes (f.leftEntries.map Prod.fst)) ∗
           ptsTo (parPtr + 12#64 + (BitVec.ofNat 64 idx <<< 1)) .full (Arm64.leBytes16 sepKey) ∗
           ptsTo (parPtr + 12#64 + (BitVec.ofNat 64 (idx + 1) <<< 1)) .full (u16ListBytes (f.rightEntries.map Prod.fst))) =
          ptsTo (parPtr + 12#64) .full (u16ListBytes ((f.leftEntries ++ (sepKey, ()) :: f.rightEntries).map Prod.fst)) := by
        have h1 : u16ListBytes ((f.leftEntries ++ (sepKey, ()) :: f.rightEntries).map Prod.fst) =
            u16ListBytes (f.leftEntries.map Prod.fst) ++
              (Arm64.leBytes16 sepKey ++ u16ListBytes (f.rightEntries.map Prod.fst)) := by
          simp [u16ListBytes]
        have hA0 : (parPtr + 12#64) + BitVec.ofNat 64 (u16ListBytes (f.leftEntries.map Prod.fst)).length =
            parPtr + 12#64 + (BitVec.ofNat 64 idx <<< 1) := by
          rw [u16ListBytes_length, List.length_map, ← hIdxEq]
          congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
          have hshl : idx <<< 1 = 2 * idx := by rw [Nat.shiftLeft_eq]; omega
          rw [hshl]
        have hA1 : (parPtr + 12#64 + (BitVec.ofNat 64 idx <<< 1)) +
            BitVec.ofNat 64 (Arm64.leBytes16 sepKey).length =
            parPtr + 12#64 + (BitVec.ofNat 64 (idx + 1) <<< 1) := by
          simp only [Arm64.leBytes16, List.length_cons, List.length_nil]
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)]
          have h1 : idx <<< 1 = 2 * idx := by rw [Nat.shiftLeft_eq]; omega
          have h2 : (idx + 1) <<< 1 = 2 * (idx + 1) := by rw [Nat.shiftLeft_eq]; omega
          rw [h1, h2]; omega
        rw [h1, ptsTo_append (by simp [Arm64.leBytes16, u16ListBytes_length]; omega), hA0,
          ptsTo_append (by simp [Arm64.leBytes16, u16ListBytes_length]; omega), hA1]
      have hEdgesJoin :
          (ptsTo (parPtr + 40#64) .full (usizeListBytes (f.leftChildPtrs ++ [leftPtr])) ∗
           ptsTo (parPtr + BitVec.ofNat 64 (40 + 8 * (idx + 1))) .full (usizeListBytes (rightPtr :: f.rightChildPtrs))) =
          ptsTo (parPtr + 40#64) .full (usizeListBytes cps') := by
        have h1 : usizeListBytes cps' =
            usizeListBytes (f.leftChildPtrs ++ [leftPtr]) ++ usizeListBytes (rightPtr :: f.rightChildPtrs) := by
          simp [cps', usizeListBytes_append, List.append_assoc]
        have hA : (parPtr + 40#64) + BitVec.ofNat 64 (usizeListBytes (f.leftChildPtrs ++ [leftPtr])).length =
            parPtr + BitVec.ofNat 64 (40 + 8 * (idx + 1)) := by
          rw [usizeListBytes_length, List.length_append, List.length_singleton, hlpLen, hlcLen, ← hIdxEq]
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
        rw [h1, ptsTo_append (by simp [usizeListBytes_length]; omega), hA]
      have hChJoin :
          (RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0 f.leftChildPtrs f.leftChildren ∗
           RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) leftPtr parPtr (some idx) leftNode ∗
           RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr (idx + 1)
             (rightPtr :: f.rightChildPtrs) (rightNode :: f.rightChildren)) ⊢
          RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0
            cps' (f.leftChildren ++ leftNode :: rightNode :: f.rightChildren) := by
        dsimp only [cps']
        have hApp := rustBTreeChildrenAt_append allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
          parPtr 0 f.leftChildPtrs (leftPtr :: rightPtr :: f.rightChildPtrs)
          f.leftChildren (leftNode :: rightNode :: f.rightChildren) hlpLen
        simp only [Nat.zero_add, hlpLen, hlcLen, ← hIdxEq, rustBTreeChildrenAt_cons] at hApp
        rw [hApp, rustBTreeChildrenAt_cons]; sep_perm
      have hPackPar :
          (allocOps.block parPtr 136 ∗
           ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗
           (match zipHoleParentIdx none rest with
            | none => ptsToUninit (parPtr + 8#64) 2
            | some i => ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
           ptsTo (parPtr + 10#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 (parLen + 1))) ∗
           ptsToUninit (parPtr + 34#64) 6 ∗
           ptsTo (parPtr + 12#64) .full (u16ListBytes ((f.leftEntries ++ (sepKey, ()) :: f.rightEntries).map Prod.fst)) ∗
           ptsToUninit (parPtr + BitVec.ofNat 64 (12 + 2 * (parLen + 1))) (2 * (BTREE_CAPACITY - (parLen + 1))) ∗
           ptsTo (parPtr + 40#64) .full (usizeListBytes cps') ∗
           ptsToUninit (parPtr + BitVec.ofNat 64 (40 + 8 * (parLen + 2))) (8 * (BTREE_MAX_EDGES - (parLen + 2))) ∗
           RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0
             cps' (f.leftChildren ++ leftNode :: rightNode :: f.rightChildren)) ⊢
          RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
            parPtr (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) parent' := by
        rw [rustBTreeNodeAt_internal_eq]
        refine Entails.trans ?_ (sepExists_intro _ cps')
        rw [rustBTreeInternalAt_u16_eq, btreeNodeDataAt_u16_eq]
        have hElen' : (f.leftEntries ++ (sepKey, ()) :: f.rightEntries).length = parLen + 1 := by
          simp [parLen]; omega
        have hClen' : cps'.length = parLen + 2 := by
          simp [cps', parLen, hlpLen, hlcLen, hrpLen, hrcLen]; omega
        have hCpsEq : cps'.length = (f.leftChildren ++ leftNode :: rightNode :: f.rightChildren).length := by
          simp [cps', hlpLen, hrpLen]
        have hChEq : (f.leftChildren ++ leftNode :: rightNode :: f.rightChildren).length =
            (f.leftEntries ++ (sepKey, ()) :: f.rightEntries).length + 1 := by
          simp [hlcLen, hrcLen]; omega
        refine pure_sepConj_intro_left ⟨hCpsEq, hChEq, hp136⟩ ?_
        rw [hElen', hClen']
        refine Entails.trans (Q := allocOps.block parPtr 136 ∗
            (((ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗
               (match zipHoleParentIdx none rest with
                | none => ptsToUninit (parPtr + 8#64) 2
                | some i => ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
               ptsToU16 (parPtr + 10#64) .full (BitVec.ofNat 16 (parLen + 1)) ∗
               ptsToUninit (parPtr + 34#64) 6) ∗
              ptsTo (parPtr + 12#64) .full (u16ListBytes ((f.leftEntries ++ (sepKey, ()) :: f.rightEntries).map Prod.fst)) ∗
              ptsToUninit (parPtr + BitVec.ofNat 64 (12 + 2 * (parLen + 1))) (2 * (BTREE_CAPACITY - (parLen + 1)))) ∗
             ptsTo (parPtr + 40#64) .full (usizeListBytes cps') ∗
             ptsToUninit (parPtr + BitVec.ofNat 64 (40 + 8 * (parLen + 2))) (8 * (BTREE_MAX_EDGES - (parLen + 2))) ∗
             RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0
               cps' (f.leftChildren ++ leftNode :: rightNode :: f.rightChildren)))
          (by unfold ptsToU16; cases zipHoleParentIdx none rest <;> dsimp only <;> sep_perm) ?_
        exact sepConj_mono_right _ (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨hpNe, hpAl, hp40, by simp [BTREE_CAPACITY, BTREE_B]; omega⟩ Entails.rfl))
      have hPlug := rustBTreeZipperAt_plug allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        rootPtr 0#64 none rest parPtr parent'
      refine Entails.trans ?_ (ret_inc_len_wp allocOps cfg ab post mapPtr t.size
        (ptsToU64 mapPtr .full rootPtr ∗
         ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
         RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
           rootPtr 0#64 none (BTreeZipper.plug (rest.map BTreeZipPtrFrame.toPure) parent') ∗
         allocOps.pool bCur)
        (Entails.trans (by sep_perm)
          (Entails.trans (btreeInsertU16Post_inserted allocOps mapPtr rootPtr h h t
            (BTreeZipper.plug (rest.map BTreeZipPtrFrame.toPure) parent') key b0 bCur
            hmap hinv hAbsent hPlugLen hPlugH hPlugToList hReach) hpost)))
      refine Entails.trans (Q :=
          midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
          ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
          ptsToU64 mapPtr .full rootPtr ∗
          ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
          (RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none parPtr rest ∗
           (allocOps.block parPtr 136 ∗
            ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗
            (match zipHoleParentIdx none rest with
             | none => ptsToUninit (parPtr + 8#64) 2
             | some i => ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
            ptsTo (parPtr + 10#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 (parLen + 1))) ∗
            ptsToUninit (parPtr + 34#64) 6 ∗
            (ptsTo (parPtr + 12#64) .full (u16ListBytes (f.leftEntries.map Prod.fst)) ∗
             ptsTo (parPtr + 12#64 + (BitVec.ofNat 64 idx <<< 1)) .full (Arm64.leBytes16 sepKey) ∗
             ptsTo (parPtr + 12#64 + (BitVec.ofNat 64 (idx + 1) <<< 1)) .full (u16ListBytes (f.rightEntries.map Prod.fst))) ∗
            ptsToUninit (parPtr + BitVec.ofNat 64 (12 + 2 * (parLen + 1))) (2 * (BTREE_CAPACITY - (parLen + 1))) ∗
            (ptsTo (parPtr + 40#64) .full (usizeListBytes (f.leftChildPtrs ++ [leftPtr])) ∗
             ptsTo (parPtr + BitVec.ofNat 64 (40 + 8 * (idx + 1))) .full (usizeListBytes (rightPtr :: f.rightChildPtrs))) ∗
            ptsToUninit (parPtr + BitVec.ofNat 64 (40 + 8 * (parLen + 2))) (8 * (BTREE_MAX_EDGES - (parLen + 2))) ∗
            (RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0 f.leftChildPtrs f.leftChildren ∗
             RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) leftPtr parPtr (some idx) leftNode ∗
             RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr (idx + 1)
               (rightPtr :: f.rightChildPtrs) (rightNode :: f.rightChildren)))) ∗
          allocOps.pool bCur)
        (by cases zipHoleParentIdx none rest <;> dsimp only <;> sep_perm) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ ?_))))
      refine Entails.trans (sepConj_mono_right _ ?_) hPlug
      rw [hKeysJoin, hEdgesJoin]
      exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ hChJoin))))))))) hPackPar
  -- Now branch on `idx == parLen` (`blk 61` directly) vs `idx < parLen` (`blk 60`: 2x `memmove`)!
  rw [hUleEq]
  have hAnyCh :
      (RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightPtr 0#64 none rightNode ∗
       RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         parPtr (idx + 1) f.rightChildPtrs f.rightChildren) ⊢
      RustBTreeChildrenAnyHdr allocOps.block (rightPtr :: f.rightChildPtrs) (rightNode :: f.rightChildren) := by
    dsimp only [RustBTreeChildrenAnyHdr]
    refine sepConj_mono ?_ (rustBTreeChildrenAt_to_anyHdr allocOps.block parPtr (idx + 1) f.rightChildPtrs f.rightChildren hrpLen)
    refine Entails.trans (sepExists_intro (fun pIdx? => RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightPtr 0#64 pIdx? rightNode) none) ?_
    exact sepExists_intro (fun par => ∃ₛ pIdx?, RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightPtr par pIdx? rightNode) 0#64
  have hKTailSplit :
      ptsToUninit (parPtr + BitVec.ofNat 64 (12 + 2 * parLen)) (2 * (BTREE_CAPACITY - parLen)) =
      (ptsToUninit (parPtr + BitVec.ofNat 64 (12 + 2 * parLen)) 2 ∗
       ptsToUninit (parPtr + BitVec.ofNat 64 (12 + 2 * (parLen + 1))) (2 * (BTREE_CAPACITY - (parLen + 1)))) := by
    have h1 := ptsToUninit_split (parPtr + BitVec.ofNat 64 (12 + 2 * parLen)) 2
      (2 * (BTREE_CAPACITY - (parLen + 1))) (by simp [BTREE_CAPACITY, BTREE_B]; omega)
    have hA : (parPtr + BitVec.ofNat 64 (12 + 2 * parLen)) + BitVec.ofNat 64 2 =
        parPtr + BitVec.ofNat 64 (12 + 2 * (parLen + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    have hN : 2 + 2 * (BTREE_CAPACITY - (parLen + 1)) = 2 * (BTREE_CAPACITY - parLen) := by
      simp [BTREE_CAPACITY, BTREE_B]; omega
    rw [hA, hN] at h1; exact h1
  have hETailSplit :
      ptsToUninit (parPtr + BitVec.ofNat 64 (40 + 8 * (parLen + 1))) (8 * (BTREE_MAX_EDGES - (parLen + 1))) =
      (ptsToUninit (parPtr + BitVec.ofNat 64 (40 + 8 * (parLen + 1))) 8 ∗
       ptsToUninit (parPtr + BitVec.ofNat 64 (40 + 8 * (parLen + 2))) (8 * (BTREE_MAX_EDGES - (parLen + 2)))) := by
    have h1 := ptsToUninit_split (parPtr + BitVec.ofNat 64 (40 + 8 * (parLen + 1))) 8
      (8 * (BTREE_MAX_EDGES - (parLen + 2))) (by simp [BTREE_MAX_EDGES, BTREE_B]; omega)
    have hA : (parPtr + BitVec.ofNat 64 (40 + 8 * (parLen + 1))) + BitVec.ofNat 64 8 =
        parPtr + BitVec.ofNat 64 (40 + 8 * (parLen + 2)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    have hN : 8 + 8 * (BTREE_MAX_EDGES - (parLen + 2)) = 8 * (BTREE_MAX_EDGES - (parLen + 1)) := by
      simp [BTREE_MAX_EDGES, BTREE_B]; omega
    rw [hA, hN] at h1; exact h1
  by_cases hAtEnd : parLen ≤ idx
  · simp only [hAtEnd, decide_true, ↓reduceIte]
    have hIdxEqLen : idx = parLen := by omega
    have hREsNil : f.rightEntries = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hRCsNil : f.rightChildPtrs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hEsLeft : es = f.leftEntries := by simp [es, hREsNil]
    have hCpsLeft : cps = f.leftChildPtrs ++ [leftPtr] := by simp [cps, hRCsNil]
    have hKSlotA : parPtr + BitVec.ofNat 64 (12 + 2 * parLen) =
        parPtr + 12#64 + (BitVec.ofNat 64 idx <<< 1) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
      have hshl : idx <<< 1 = 2 * idx := by rw [Nat.shiftLeft_eq]; omega
      rw [hshl]; omega
    have hESlotA : parPtr + BitVec.ofNat 64 (40 + 8 * (parLen + 1)) =
        parPtr + ((BitVec.ofNat 64 idx + 1#64) <<< 3) + 40#64 := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)]
      have hshl : (idx + 1) <<< 3 = 8 * (idx + 1) := by rw [Nat.shiftLeft_eq]; omega
      rw [hshl]; omega
    have hEmptyRKs : ptsTo (parPtr + 12#64 + (BitVec.ofNat 64 (idx + 1) <<< 1)) .full
        (u16ListBytes (f.rightEntries.map Prod.fst)) = emp := by
      rw [hREsNil]; simp [u16ListBytes, ptsTo_nil]
    have hEmptyREs : ptsTo (parPtr + BitVec.ofNat 64 (40 + 8 * (idx + 2))) .full
        (usizeListBytes f.rightChildPtrs) = emp := by
      rw [hRCsNil]; simp [usizeListBytes, ptsTo_nil]
    refine Entails.trans ?_ hBlk61
    have hCpsLen' : (f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs).length = parLen + 1 := hCpsLen
    have hCpsLeft' : f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs = f.leftChildPtrs ++ [leftPtr] := hCpsLeft
    rw [hEsLen, hCpsLen', hEsLeft, hCpsLeft', hKTailSplit, hETailSplit, hKSlotA, hESlotA,
      hEmptyRKs, hEmptyREs]
    dsimp only [parPtr, idx, parLen] at hAnyCh ⊢
    cases zipHoleParentIdx none rest <;> dsimp only
    · refine Entails.trans (Q :=
          (RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightPtr 0#64 none rightNode ∗
           RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
             f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren) ∗ _)
        (by sep_perm) (Entails.trans (sepConj_mono_left _ hAnyCh) (by sep_perm))
    · refine Entails.trans (Q :=
          (RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightPtr 0#64 none rightNode ∗
           RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
             f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren) ∗ _)
        (by sep_perm) (Entails.trans (sepConj_mono_left _ hAnyCh) (by sep_perm))
  · simp only [hAtEnd, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- `idx < parLen`: `blk 60` runs TWO `memmove`s: keys (+2 B) and edges (+8 B)
    have hKeysSplit :
        ptsTo (parPtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) =
        (ptsTo (parPtr + 12#64) .full (u16ListBytes (f.leftEntries.map Prod.fst)) ∗
         ptsTo (parPtr + 12#64 + (BitVec.ofNat 64 idx <<< 1)) .full (u16ListBytes (f.rightEntries.map Prod.fst))) := by
      have h1 : u16ListBytes (es.map Prod.fst) =
          u16ListBytes (f.leftEntries.map Prod.fst) ++ u16ListBytes (f.rightEntries.map Prod.fst) := by
        simp [es, u16ListBytes_append]
      have hA : (parPtr + 12#64) + BitVec.ofNat 64 (u16ListBytes (f.leftEntries.map Prod.fst)).length =
          parPtr + 12#64 + (BitVec.ofNat 64 idx <<< 1) := by
        rw [u16ListBytes_length, List.length_map, ← hIdxEq]
        congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
        have hshl : idx <<< 1 = 2 * idx := by rw [Nat.shiftLeft_eq]; omega
        rw [hshl]
      rw [h1, ptsTo_append (by rw [u16ListBytes_length]; simp; omega), hA]
    have hEdgesSplit :
        ptsTo (parPtr + 40#64) .full (usizeListBytes cps) =
        (ptsTo (parPtr + 40#64) .full (usizeListBytes (f.leftChildPtrs ++ [leftPtr])) ∗
         ptsTo (parPtr + 40#64 + ((BitVec.ofNat 64 idx + 1#64) <<< 3)) .full (usizeListBytes f.rightChildPtrs)) := by
      have h1 : usizeListBytes cps =
          usizeListBytes (f.leftChildPtrs ++ [leftPtr]) ++ usizeListBytes f.rightChildPtrs := by
        simp [cps, usizeListBytes_append, List.append_assoc]
      have hA : (parPtr + 40#64) + BitVec.ofNat 64 (usizeListBytes (f.leftChildPtrs ++ [leftPtr])).length =
          parPtr + 40#64 + ((BitVec.ofNat 64 idx + 1#64) <<< 3) := by
        rw [usizeListBytes_length, List.length_append, List.length_singleton, hlpLen, hlcLen, ← hIdxEq]
        congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)]
        have hshl : (idx + 1) <<< 3 = 8 * (idx + 1) := by rw [Nat.shiftLeft_eq]; omega
        rw [hshl]
      rw [h1, ptsTo_append (by rw [usizeListBytes_length]; simp; omega), hA]
    have hKShiftBase : (parPtr + 12#64 + (BitVec.ofNat 64 idx <<< 1)) +
        BitVec.ofNat 64 (u16ListBytes (f.rightEntries.map Prod.fst)).length =
        parPtr + BitVec.ofNat 64 (12 + 2 * parLen) := by
      rw [u16ListBytes_length, List.length_map, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
      have hshl : idx <<< 1 = 2 * idx := by rw [Nat.shiftLeft_eq]; omega
      rw [hshl]; omega
    have hEShiftBase : (parPtr + 40#64 + ((BitVec.ofNat 64 idx + 1#64) <<< 3)) +
        BitVec.ofNat 64 (usizeListBytes f.rightChildPtrs).length =
        parPtr + BitVec.ofNat 64 (40 + 8 * (parLen + 1)) := by
      rw [usizeListBytes_length, hrpLen, hrcLen, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)]
      have hshl : (idx + 1) <<< 3 = 8 * (idx + 1) := by rw [Nat.shiftLeft_eq]; omega
      rw [hshl]; omega
    have hCpsLen' : (f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs).length = parLen + 1 := hCpsLen
    have hEdgesSplit' :
        ptsTo (parPtr + 40#64) .full (usizeListBytes (f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs)) =
        (ptsTo (parPtr + 40#64) .full (usizeListBytes (f.leftChildPtrs ++ [leftPtr])) ∗
         ptsTo (parPtr + 40#64 + ((BitVec.ofNat 64 idx + 1#64) <<< 3)) .full (usizeListBytes f.rightChildPtrs)) := hEdgesSplit
    rw [hEsLen, hCpsLen', hKeysSplit, hEdgesSplit', hKTailSplit, hETailSplit, ← hKShiftBase, ← hEShiftBase]
    -- `blk 60` call 1: `memmove` keys (+2 B)
    prog_steps_block
    prog_ext_call! (ins16Ext_memmove allocOps (parPtr + 12#64 + (BitVec.ofNat 64 idx <<< 1))
      (u16ListBytes (f.rightEntries.map Prod.fst)) 2) => _
    · simp only [CallSpec.a64, List.map, AbiVal.as64, u16ListBytes_length, List.length_map]
      refine ⟨?_, rfl, ?_, ?_⟩
      · change parPtr + 12#64 + ((BitVec.ofNat 64 idx + 1#64) <<< 1) =
            parPtr + 12#64 + (BitVec.ofNat 64 idx <<< 1) + 2#64
        rw [BitVec.add_assoc (parPtr + 12#64)]; congr 1; apply BitVec.eq_of_toNat_eq
        have h1 : (BitVec.ofNat 64 idx + 1#64).toNat = idx + 1 := by simp; omega
        have h2 : (BitVec.ofNat 64 idx).toNat = idx := by simp; omega
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, h1, h2, Nat.shiftLeft_eq]
        simp; omega
      · simp only [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : parLen < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
        have hsub : (2 ^ 64 - idx + parLen) % 2 ^ 64 = f.rightEntries.length := by omega
        rw [hsub, Nat.shiftLeft_eq]; omega
      · have hSrc : (parPtr + 12#64 + (BitVec.ofNat 64 idx <<< 1)).toNat = parPtr.toNat + 12 + 2 * idx := by
          simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
          have hshl : idx <<< 1 = 2 * idx := by rw [Nat.shiftLeft_eq]; omega
          rw [hshl]; omega
        omega
    -- `blk 60` call 2: `memmove` edges (+8 B)
    prog_steps_block
    prog_ext_call! (ins16Ext_memmove allocOps (parPtr + 40#64 + ((BitVec.ofNat 64 idx + 1#64) <<< 3))
      (usizeListBytes f.rightChildPtrs) 8) => _
    · simp only [CallSpec.a64, List.map, AbiVal.as64, usizeListBytes_length, hrpLen, hrcLen]
      refine ⟨?_, rfl, ?_, ?_⟩
      · change parPtr + 40#64 + (BitVec.ofNat 64 idx <<< 3) + 16#64 =
            parPtr + 40#64 + ((BitVec.ofNat 64 idx + 1#64) <<< 3) + 8#64
        rw [BitVec.add_assoc (parPtr + 40#64), BitVec.add_assoc (parPtr + 40#64)]; congr 1
        apply BitVec.eq_of_toNat_eq
        have h1 : (BitVec.ofNat 64 idx + 1#64).toNat = idx + 1 := by simp; omega
        have h2 : (BitVec.ofNat 64 idx).toNat = idx := by simp; omega
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, h1, h2, Nat.shiftLeft_eq]
        simp; omega
      · simp only [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : parLen < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
        have hsub : (2 ^ 64 - idx + parLen) % 2 ^ 64 = f.rightEntries.length := by omega
        rw [hsub, Nat.shiftLeft_eq]; omega
      · have hSrc : (parPtr + 40#64 + ((BitVec.ofNat 64 idx + 1#64) <<< 3)).toNat =
            parPtr.toNat + 40 + 8 * (idx + 1) := by
          simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)]
          have hshl : (idx + 1) <<< 3 = 8 * (idx + 1) := by rw [Nat.shiftLeft_eq]; omega
          rw [hshl]; omega
        omega
    -- Step end of `blk 60` -> `blk 61`
    prog_steps_block
    have hSepZext : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 sepKey)) =
        BitVec.zeroExtend 64 sepKey := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]
      have hlt : sepKey.toNat < 2 ^ 16 := sepKey.isLt
      omega
    rw [hSepZext]
    have hKDstA : (parPtr + 12#64 + (BitVec.ofNat 64 idx <<< 1)) + BitVec.ofNat 64 2 =
        parPtr + 12#64 + (BitVec.ofNat 64 (idx + 1) <<< 1) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    have hEDstA : (parPtr + 40#64 + ((BitVec.ofNat 64 idx + 1#64) <<< 3)) + BitVec.ofNat 64 8 =
        parPtr + BitVec.ofNat 64 (40 + 8 * (idx + 2)) := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    have hEUninitA : parPtr + 40#64 + ((BitVec.ofNat 64 idx + 1#64) <<< 3) =
        parPtr + ((BitVec.ofNat 64 idx + 1#64) <<< 3) + 40#64 := by
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm 40#64]
    rw [hKDstA, hEDstA, hEUninitA]
    refine Entails.trans ?_ (ins16_elim_bupd allocOps cfg ab post 61 _)
    refine Entails.trans ?_ (bupd_mono hBlk61)
    have hStaleE : (∃ₛ stale, ⌜stale.length = 8⌝ ∗
        ptsTo (parPtr + ((BitVec.ofNat 64 idx + 1#64) <<< 3) + 40#64) .full stale ∗
        ptsTo (parPtr + BitVec.ofNat 64 (40 + 8 * (idx + 2))) .full (usizeListBytes f.rightChildPtrs)) ⊢
      |==> (ptsToUninit (parPtr + ((BitVec.ofNat 64 idx + 1#64) <<< 3) + 40#64) 8 ∗
        ptsTo (parPtr + BitVec.ofNat 64 (40 + 8 * (idx + 2))) .full (usizeListBytes f.rightChildPtrs)) := by
      refine sepExists_elim fun stale => pure_sepConj_elim_left fun hlen => ?_
      exact Entails.trans (sepConj_mono_left _ (stackFrame_ptsTo_to_uninit_len hlen)) (bupd_frame_r _ _)
    have hStaleK : (∃ₛ stale, ⌜stale.length = 2⌝ ∗
        ptsTo (parPtr + 12#64 + (BitVec.ofNat 64 idx <<< 1)) .full stale ∗
        ptsTo (parPtr + 12#64 + (BitVec.ofNat 64 (idx + 1) <<< 1)) .full (u16ListBytes (f.rightEntries.map Prod.fst))) ⊢
      |==> (ptsToUninit (parPtr + 12#64 + (BitVec.ofNat 64 idx <<< 1)) 2 ∗
        ptsTo (parPtr + 12#64 + (BitVec.ofNat 64 (idx + 1) <<< 1)) .full (u16ListBytes (f.rightEntries.map Prod.fst))) := by
      refine sepExists_elim fun stale => pure_sepConj_elim_left fun hlen => ?_
      exact Entails.trans (sepConj_mono_left _ (stackFrame_ptsTo_to_uninit_len hlen)) (bupd_frame_r _ _)
    dsimp only [parPtr, idx, parLen] at hAnyCh hStaleE hStaleK ⊢
    cases zipHoleParentIdx none rest <;> dsimp only
    · refine Entails.trans (Q :=
          ((∃ₛ stale, ⌜stale.length = 8⌝ ∗
              ptsTo (f.nodePtr + ((BitVec.ofNat 64 f.holeIdx + 1#64) <<< 3) + 40#64) .full stale ∗
              ptsTo (f.nodePtr + BitVec.ofNat 64 (40 + 8 * (f.holeIdx + 2))) .full (usizeListBytes f.rightChildPtrs)) ∗
           (∃ₛ stale, ⌜stale.length = 2⌝ ∗
              ptsTo (f.nodePtr + 12#64 + (BitVec.ofNat 64 f.holeIdx <<< 1)) .full stale ∗
              ptsTo (f.nodePtr + 12#64 + (BitVec.ofNat 64 (f.holeIdx + 1) <<< 1)) .full (u16ListBytes (f.rightEntries.map Prod.fst))) ∗
           (RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightPtr 0#64 none rightNode ∗
            RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
              f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren)) ∗ _)
        (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono hStaleE (sepConj_mono hStaleK hAnyCh))) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) (bupd_sepConj _ _))) ?_
      exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
    · refine Entails.trans (Q :=
          ((∃ₛ stale, ⌜stale.length = 8⌝ ∗
              ptsTo (f.nodePtr + ((BitVec.ofNat 64 f.holeIdx + 1#64) <<< 3) + 40#64) .full stale ∗
              ptsTo (f.nodePtr + BitVec.ofNat 64 (40 + 8 * (f.holeIdx + 2))) .full (usizeListBytes f.rightChildPtrs)) ∗
           (∃ₛ stale, ⌜stale.length = 2⌝ ∗
              ptsTo (f.nodePtr + 12#64 + (BitVec.ofNat 64 f.holeIdx <<< 1)) .full stale ∗
              ptsTo (f.nodePtr + 12#64 + (BitVec.ofNat 64 (f.holeIdx + 1) <<< 1)) .full (u16ListBytes (f.rightEntries.map Prod.fst))) ∗
           (RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightPtr 0#64 none rightNode ∗
            RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
              f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren)) ∗ _)
        (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono hStaleE (sepConj_mono hStaleK hAnyCh))) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) (bupd_sepConj _ _))) ?_
      exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))

/-! ## 10. Phase 5: Upward Ascend Loop (`blk 33`, `blk 32`, `blk 34..53`) -/

/-- Convert a full internal node's moved right-half edges `[splitIdx + 1 .. 12)` back to
    `ptsToUninit` after `memcpy` copies them to the new right sibling internal node. -/
private theorem usize_drop_to_uninit (p : BitVec 64) (splitIdx : Nat) (suf : List (BitVec 64))
    (hSufLen : suf.length = 11 - splitIdx) :
    (ptsTo (p + BitVec.ofNat 64 (40 + 8 * (splitIdx + 1))) .full (usizeListBytes suf) ∗
     ptsToUninit (p + BitVec.ofNat 64 136) 0) ⊢
      |==> ptsToUninit (p + BitVec.ofNat 64 (40 + 8 * (splitIdx + 1)))
        (8 * (BTREE_MAX_EDGES - (splitIdx + 1))) := by
  have hLen : (usizeListBytes suf).length = 8 * (BTREE_MAX_EDGES - (splitIdx + 1)) := by
    rw [usizeListBytes_length, hSufLen]; simp [BTREE_MAX_EDGES, BTREE_B]
  refine Entails.trans (by rw [ptsToUninit_zero]; sep_perm :
      _ ⊢ ptsTo (p + BitVec.ofNat 64 (40 + 8 * (splitIdx + 1))) .full (usizeListBytes suf)) ?_
  exact stackFrame_ptsTo_to_uninit_len hLen

/-- Reclaim temporary ascend-loop spill slots (`ab 0 + 16, 28, 32, 36, 40`) back into
    `ins16StackWithH ab h`. -/
private theorem ins16Stack_from_ascend_spills (ab : AllocaId → BitVec 64) (h : Nat)
    (v16 v40 : BitVec 64) (v28 v32 v36 : BitVec 32)
    (hAbNw : (ab 0).toNat + 48 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 8 ∗
     ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 v16) ∗
     ptsToUninit (ab 0 + 24#64) 4 ∗
     ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 v28) ∗
     ptsTo (ab 0 + 32#64) .full (Arm64.leBytes32 v32) ∗
     ptsTo (ab 0 + 36#64) .full (Arm64.leBytes32 v36) ∗
     ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 v40)) ⊢
      |==> ins16StackWithH ab h := by
  unfold ins16StackWithH
  have h16 : ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 v16) ⊢ |==> ptsToUninit (ab 0 + 16#64) 8 :=
    stackFrame_ptsTo_to_uninit_len (by simp [Arm64.leBytes64])
  have h28 : ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 v28) ⊢ |==> ptsToUninit (ab 0 + 28#64) 4 :=
    stackFrame_ptsTo_to_uninit_len (by simp [Arm64.leBytes32])
  have h32 : ptsTo (ab 0 + 32#64) .full (Arm64.leBytes32 v32) ⊢ |==> ptsToUninit (ab 0 + 32#64) 4 :=
    stackFrame_ptsTo_to_uninit_len (by simp [Arm64.leBytes32])
  have h36 : ptsTo (ab 0 + 36#64) .full (Arm64.leBytes32 v36) ⊢ |==> ptsToUninit (ab 0 + 36#64) 4 :=
    stackFrame_ptsTo_to_uninit_len (by simp [Arm64.leBytes32])
  have h40 : ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 v40) ⊢ |==> ptsToUninit (ab 0 + 40#64) 8 :=
    stackFrame_ptsTo_to_uninit_len (by simp [Arm64.leBytes64])
  ipm enter as [s0, [s8, [s16, [s24, [s28, [s32, [s36, s40]]]]]]]
  ipm update u16 consuming s16 by h16
  ipm update u28 consuming s28 by h28
  ipm update u32 consuming s32 by h32
  ipm update u36 consuming s36 by h36
  ipm update u40 consuming s40 by h40
  ipm exit
  refine Entails.trans ?_ (bupd_intro _)
  exact pure_sepConj_intro_left hAbNw (by sep_perm)

/-- Pure helper: splitting a full parent frame `f` (`11` entries) and inserting `(sepKey, rightNode)`
    yields two valid non-root internal nodes `(leftInt, rightInt)` with promoted separator `newMed`,
    preserving the exact in-order entry list and height invariant. -/
private theorem ascend_split_pure
    (f : BTreeZipPtrFrame (BitVec 16) Unit) (rest : List (BTreeZipPtrFrame (BitVec 16) Unit))
    (childH : Nat) (leftNode rightNode : BTreeNode (BitVec 16) Unit) (sepKey : BitVec 16)
    (hLenF : f.leftChildren.length = f.leftEntries.length ∧ f.rightChildren.length = f.rightEntries.length)
    (hFull : f.leftEntries.length + f.rightEntries.length = 11)
    (hZipH : BTreeZipper.HeightWf childH ((f :: rest).map BTreeZipPtrFrame.toPure))
    (hZipLen : BTreeZipper.LenWf ((f :: rest).map BTreeZipPtrFrame.toPure))
    (hLLen : BTreeLenWf false leftNode) (hRLen : BTreeLenWf false rightNode)
    (hLH : BTreeHeightWf childH leftNode) (hRH : BTreeHeightWf childH rightNode) :
    let es := f.leftEntries ++ f.rightEntries
    let cs := f.leftChildren ++ leftNode :: f.rightChildren
    let idx := f.holeIdx
    let goRight := (rustSplitParams idx).1
    let splitIdx := (rustSplitParams idx).2.1
    let newIdx := (rustSplitParams idx).2.2
    let lRawE := es.take splitIdx
    let rRawE := es.drop (splitIdx + 1)
    let lRawC := cs.take (splitIdx + 1)
    let rRawC := cs.drop (splitIdx + 1)
    let newMed := es[splitIdx]'(by simp only [es, List.length_append, hFull]; exact rustSplitParams_splitIdx_lt idx)
    let leftInt : BTreeNode (BitVec 16) Unit :=
      if goRight then .internal lRawE lRawC
      else .internal (lRawE.take newIdx ++ (sepKey, ()) :: lRawE.drop newIdx)
        (lRawC.take (newIdx + 1) ++ rightNode :: lRawC.drop (newIdx + 1))
    let rightInt : BTreeNode (BitVec 16) Unit :=
      if goRight then
        .internal (rRawE.take newIdx ++ (sepKey, ()) :: rRawE.drop newIdx)
          (rRawC.take (newIdx + 1) ++ rightNode :: rRawC.drop (newIdx + 1))
      else .internal rRawE rRawC
    leftInt.toList ++ newMed :: rightInt.toList =
      f.toPure.leftToList ++ leftNode.toList ++ (sepKey, ()) :: rightNode.toList ++ f.toPure.rightToList ∧
    BTreeLenWf false leftInt ∧ BTreeLenWf false rightInt ∧
    BTreeHeightWf (childH + 1) leftInt ∧ BTreeHeightWf (childH + 1) rightInt := by
  intro es cs idx goRight splitIdx newIdx lRawE rRawE lRawC rRawC newMed leftInt rightInt
  have hEsLen : es.length = 11 := by simp [es, hFull]
  have hCsLen : cs.length = 12 := by simp [cs, hLenF.1, hLenF.2]; omega
  have hIdxLe : idx ≤ 11 := by simp [idx, BTreeZipPtrFrame.holeIdx]; omega
  have hfLen : f.toPure.LenWf rest.isEmpty := by
    cases rest with
    | nil => simpa [BTreeZipper.LenWf] using hZipLen
    | cons g rest' => exact hZipLen.1
  have hChildLen : ∀ c ∈ cs, BTreeLenWf false c := by
    intro c hc; simp only [cs, List.mem_append, List.mem_cons] at hc
    rcases hc with hL | rfl | hR
    · exact hfLen.2.2.2.2.1 c hL
    · exact hLLen
    · exact hfLen.2.2.2.2.2 c hR
  have hChildH : ∀ c ∈ cs, BTreeHeightWf childH c := by
    intro c hc; simp only [cs, List.mem_append, List.mem_cons] at hc
    rcases hc with hL | rfl | hR
    · exact hZipH.1.1 c hL
    · exact hLH
    · exact hZipH.1.2 c hR
  have hSpec := rustInternalSplitInsert_spec childH es cs idx (sepKey, ()) rightNode
    hEsLen hCsLen hIdxLe hChildLen hRLen hChildH hRH
  dsimp only at hSpec
  have hOverE : es.take idx ++ (sepKey, ()) :: es.drop idx =
      f.leftEntries ++ (sepKey, ()) :: f.rightEntries := by
    have hidx : idx = f.leftEntries.length := rfl
    simp [es, hidx]
  have hOverC : cs.take (idx + 1) ++ rightNode :: cs.drop (idx + 1) =
      f.leftChildren ++ leftNode :: rightNode :: f.rightChildren := by
    have hidx : idx = f.leftChildren.length := by rw [hLenF.1]; rfl
    have htake : cs.take (idx + 1) = f.leftChildren ++ [leftNode] := by
      simp only [cs, List.take_append, hidx, Nat.add_sub_cancel_left]
      rw [List.take_of_length_le (by omega)]; rfl
    have hdrop : cs.drop (idx + 1) = f.rightChildren := by
      simp only [cs, List.drop_append, hidx, Nat.add_sub_cancel_left]
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
    rw [htake, hdrop, List.append_assoc]; rfl
  have hOverToList :
      (BTreeNode.internal (es.take idx ++ (sepKey, ()) :: es.drop idx)
        (cs.take (idx + 1) ++ rightNode :: cs.drop (idx + 1))).toList =
      f.toPure.leftToList ++ leftNode.toList ++ (sepKey, ()) :: rightNode.toList ++ f.toPure.rightToList := by
    rw [hOverE, hOverC]
    dsimp only [BTreeZipFrame.leftToList, BTreeZipFrame.rightToList, BTreeZipPtrFrame.toPure]
    rw [BTreeNode.toList_internal]
    have h1 : ∀ (les : List (BitVec 16 × Unit)) (lcs : List (List (BitVec 16 × Unit)))
        (rEs : List (BitVec 16 × Unit)) (lMid rMid : List (BitVec 16 × Unit))
        (rCs : List (List (BitVec 16 × Unit))),
        lcs.length = les.length →
        interleaveEntries (les ++ (sepKey, ()) :: rEs) (lcs ++ lMid :: rMid :: rCs) =
        interleaveEntries les (lcs ++ [[]]) ++ lMid ++ (sepKey, ()) :: (rMid ++ interleaveEntries rEs ([] :: rCs)) := by
      intro les; induction les with
      | nil =>
          intro lcs rEs lMid rMid rCs hlen
          cases lcs with
          | nil => cases rEs with | nil => cases rCs <;> simp [interleaveEntries] | cons _ _ => simp [interleaveEntries]
          | cons _ _ => simp at hlen
      | cons e es' ih =>
          intro lcs rEs lMid rMid rCs hlen
          cases lcs with
          | nil => simp at hlen
          | cons c cs' =>
              simp only [List.length_cons, Nat.succ.injEq] at hlen
              simp only [List.cons_append, interleaveEntries]
              rw [ih cs' rEs lMid rMid rCs hlen]; simp [List.append_assoc]
    have hMap : (f.leftChildren ++ leftNode :: rightNode :: f.rightChildren).map BTreeNode.toList =
        f.leftChildren.map BTreeNode.toList ++
          leftNode.toList :: rightNode.toList :: f.rightChildren.map BTreeNode.toList := by simp
    rw [hMap, h1 f.leftEntries (f.leftChildren.map BTreeNode.toList) f.rightEntries
      leftNode.toList rightNode.toList (f.rightChildren.map BTreeNode.toList) (by simp [hLenF.1])]
    simp [List.append_assoc]
  rw [← hOverToList]
  rcases hSpec with ⟨h1, h2, h3, h4, h5⟩
  dsimp only [leftInt, rightInt, lRawE, rRawE, lRawC, rRawC, newMed, goRight, splitIdx, newIdx]
  by_cases hG : (rustSplitParams idx).1 = true
  · simp only [hG] at h1 h2 h3 h4 h5 ⊢
    exact ⟨h1, h2, h3, h4, h5⟩
  · simp only [hG] at h1 h2 h3 h4 h5 ⊢
    exact ⟨h1, h2, h3, h4, h5⟩

/-- Block 46..47 (`0x31c..0x33c -> 48`): updates `(parent, parent_idx)` headers of the
    `rLen + 1` right-half children moved into `rightIntPtr` during a full internal node split. -/
private theorem fixup_split_right_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr rootPtr x29Val parPtr rightIntPtr : BitVec 64) (rLen newIdx : Nat) (R : SepProp)
    (hrLen : rLen ≤ 6)
    (ptrs : List (BitVec 64)) (nodes : List (BTreeNode (BitVec 16) Unit)) (startIdx : Nat)
    (hNonEmpty : ptrs ≠ []) (hEqLen : ptrs.length = nodes.length)
    (hEnd : startIdx + ptrs.length = rLen + 1)
    (hDone :
      (ptsTo (rightIntPtr + BitVec.ofNat 64 (40 + 8 * startIdx)) .full (usizeListBytes ptrs) ∗
       RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         rightIntPtr startIdx ptrs nodes ∗ R) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 48
        [.int .w64 mapPtr, .int .w64 rootPtr, .int .w64 x29Val, .int .w64 parPtr,
         .int .w64 rightIntPtr, .int .w64 (BitVec.ofNat 64 newIdx)]) :
    (ptsTo (rightIntPtr + BitVec.ofNat 64 (40 + 8 * startIdx)) .full (usizeListBytes ptrs) ∗
     RustBTreeChildrenOpenedHdr allocOps.block ptrs nodes ∗ R) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 46
        [.int .w64 mapPtr, .int .w64 (BitVec.ofNat 64 rLen), .int .w64 rootPtr,
         .int .w64 x29Val, .int .w64 (BitVec.ofNat 64 startIdx), .int .w64 parPtr,
         .int .w64 rightIntPtr, .int .w64 (rightIntPtr + 40#64),
         .int .w64 (BitVec.ofNat 64 newIdx)] := by
  induction ptrs generalizing nodes startIdx R with
  | nil => exact absurd rfl hNonEmpty
  | cons p ps ih =>
      cases nodes with
      | nil => simp at hEqLen
      | cons n ns =>
          simp only [List.length_cons, Nat.succ.injEq] at hEqLen
          have hSplitEdge :
              ptsTo (rightIntPtr + BitVec.ofNat 64 (40 + 8 * startIdx)) .full (usizeListBytes (p :: ps)) =
              (ptsTo (rightIntPtr + 40#64 + (BitVec.ofNat 64 startIdx <<< 3)) .full (Arm64.leBytes64 p) ∗
               ptsTo (rightIntPtr + BitVec.ofNat 64 (40 + 8 * (startIdx + 1))) .full (usizeListBytes ps)) := by
            have h1 : usizeListBytes (p :: ps) = Arm64.leBytes64 p ++ usizeListBytes ps := by
              simp [usizeListBytes]
            have hAddr0 : rightIntPtr + BitVec.ofNat 64 (40 + 8 * startIdx) =
                rightIntPtr + 40#64 + (BitVec.ofNat 64 startIdx <<< 3) := by
              rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
              simp; omega
            have hAddr1 : (rightIntPtr + BitVec.ofNat 64 (40 + 8 * startIdx)) +
                BitVec.ofNat 64 (Arm64.leBytes64 p).length =
                rightIntPtr + BitVec.ofNat 64 (40 + 8 * (startIdx + 1)) := by
              simp only [Arm64.leBytes64, List.length_cons, List.length_nil]
              rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
            rw [h1, ptsTo_append (by simp only [Arm64.leBytes64, List.length_cons, List.length_nil, usizeListBytes_length]; simp only [List.length_cons] at hEnd; omega), hAddr1, hAddr0]
          dsimp only [RustBTreeChildrenOpenedHdr]
          rw [hSplitEdge]
          prog_steps_block
          have hPidx16 : BitVec.truncate 16 (BitVec.ofNat 64 startIdx) = BitVec.ofNat 16 startIdx := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
          rw [hPidx16]
          have hCloseP := close_u16_hdr (block := allocOps.block) p rightIntPtr startIdx n
          cases ps with
          | nil =>
              cases ns with
              | cons _ _ => simp at hEqLen
              | nil =>
                  have hGe : (BitVec.ofNat 64 rLen).ule (BitVec.ofNat 64 startIdx) = true := by
                    simp only [BitVec.ule, BitVec.toNat_ofNat]
                    simp only [List.length_cons, List.length_nil] at hEnd; simp; omega
                  rw [hGe]; simp only [↓reduceIte]
                  refine Entails.trans ?_ hDone
                  rw [hSplitEdge, rustBTreeChildrenAt_cons, rustBTreeChildrenAt_nil]
                  dsimp only [Val.encodeLE]
                  refine Entails.trans (Q :=
                      (ptsTo (rightIntPtr + 40#64 + (BitVec.ofNat 64 startIdx <<< 3)) .full (Arm64.leBytes64 p) ∗
                       ptsTo (rightIntPtr + BitVec.ofNat 64 (40 + 8 * (startIdx + 1))) .full (usizeListBytes [])) ∗
                      ((ptsTo p .full (Arm64.leBytes64 rightIntPtr) ∗
                        ptsTo (p + 8#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 startIdx)) ∗
                        ∀ₛ (par' : BitVec 64) (pIdx' : Nat),
                          (ptsToU64 p .full par' ∗ ptsToU16 (p + 8#64) .full (BitVec.ofNat 16 pIdx')) -∗
                            RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) p par' (some pIdx') n) ∗ emp) ∗ R)
                    (by sep_perm) ?_
                  exact sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ hCloseP))
          | cons p' ps' =>
              have hNotGe : (BitVec.ofNat 64 rLen).ule (BitVec.ofNat 64 startIdx) = false := by
                simp only [BitVec.ule, BitVec.toNat_ofNat]
                simp only [List.length_cons] at hEnd; simp; omega
              rw [hNotGe]; simp only [Bool.false_eq_true, ↓reduceIte]
              prog_steps_block
              have hAdd1 : BitVec.ofNat 64 startIdx + 1#64 = BitVec.ofNat 64 (startIdx + 1) := by
                apply BitVec.eq_of_toNat_eq; simp
              have hLeNext : (BitVec.ofNat 64 (startIdx + 1)).ule (BitVec.ofNat 64 rLen) = true := by
                simp only [BitVec.ule, BitVec.toNat_ofNat]
                simp only [List.length_cons] at hEnd; simp; omega
              rw [hAdd1, hLeNext]; simp only [↓reduceIte]
              let R' : SepProp :=
                ptsTo (rightIntPtr + 40#64 + (BitVec.ofNat 64 startIdx <<< 3)) .full (Arm64.leBytes64 p) ∗
                RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) p rightIntPtr (some startIdx) n ∗ R
              have hNext := ih R' ns (startIdx + 1) (by simp) hEqLen
                (by simp only [List.length_cons] at hEnd ⊢; omega)
                (by
                  refine Entails.trans ?_ hDone
                  rw [hSplitEdge, rustBTreeChildrenAt_cons]
                  dsimp only [R']; sep_perm)
              refine Entails.trans ?_ hNext
              dsimp only [R', Val.encodeLE]
              refine Entails.trans (Q :=
                  ptsTo (rightIntPtr + BitVec.ofNat 64 (40 + 8 * (startIdx + 1))) .full (usizeListBytes (p' :: ps')) ∗
                  RustBTreeChildrenOpenedHdr allocOps.block (p' :: ps') ns ∗
                  ptsTo (rightIntPtr + 40#64 + (BitVec.ofNat 64 startIdx <<< 3)) .full (Arm64.leBytes64 p) ∗
                  (ptsTo p .full (Arm64.leBytes64 rightIntPtr) ∗
                   ptsTo (p + 8#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 startIdx)) ∗
                   ∀ₛ (par' : BitVec 64) (pIdx' : Nat),
                     (ptsToU64 p .full par' ∗ ptsToU16 (p + 8#64) .full (BitVec.ofNat 16 pIdx')) -∗
                       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) p par' (some pIdx') n) ∗ R)
                (by sep_perm) ?_
              exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hCloseP)))

/-- Decidable check that a `V4Block`'s `ops` reach a `|==>`-absorbing op (`.load`, `.store`,
    `.storeAtm`, or `.call`) along `.pure` steps. -/
private def opsHasMem : List Op → Bool
  | [] => false
  | .pure _ _ :: rest => opsHasMem rest
  | .load _ _ :: _ | .store _ _ _ :: _ | .call _ _ _ :: _ => true
  | _ => false

private theorem wpOps_elim_bupd_of_hasMem {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (ops : List Op) (env : List Val) (k : List Val → SepProp)
    (hOk : opsHasMem ops = true) :
    (|==> wpOps (progArch arm64V4Arch .erased ins16Prog (ins16Ext allocOps plCanon) cfg (fun o _ => onExit o))
        .erased (ins16Ext allocOps plCanon) cfg ab (fun o _ => onExit o) ops env k) ⊢
      wpOps (progArch arm64V4Arch .erased ins16Prog (ins16Ext allocOps plCanon) cfg (fun o _ => onExit o))
        .erased (ins16Ext allocOps plCanon) cfg ab (fun o _ => onExit o) ops env k := by
  induction ops generalizing env with
  | nil => simp [opsHasMem] at hOk
  | cons op rest ih =>
      cases op with
      | pure pop argVars =>
          have hR : opsHasMem rest = true := hOk
          have hElim : AtomSep.IPM.ElimBupd
              (wpOps (progArch arm64V4Arch .erased ins16Prog (ins16Ext allocOps plCanon) cfg (fun o _ => onExit o))
                .erased (ins16Ext allocOps plCanon) cfg ab (fun o _ => onExit o) rest
                (evalCorePureOp ((progArch arm64V4Arch .erased ins16Prog (ins16Ext allocOps plCanon) cfg (fun o _ => onExit o)).symAddr (ins16Ext allocOps plCanon))
                  ab ((progArch arm64V4Arch .erased ins16Prog (ins16Ext allocOps plCanon) cfg (fun o _ => onExit o)).tlsBase cfg)
                  pop (envGetList env argVars) :: env) k) :=
            ⟨ih _ hR⟩
          exact @AtomSep.IPM.ElimBupd.elim_bupd _ arm64V4Arch.logic _
            (@instElimBupdWpOpsPure _ (progArch arm64V4Arch .erased ins16Prog (ins16Ext allocOps plCanon) cfg (fun o _ => onExit o))
              (ins16Ext allocOps plCanon) cfg ab (fun o _ => onExit o) pop argVars rest env k hElim)
      | load w addrVar =>
          exact @AtomSep.IPM.ElimBupd.elim_bupd _ arm64V4Arch.logic _
            (instElimBupdArm64ProgWpOpsLoad ins16Prog (ins16Ext allocOps plCanon) cfg ab (fun o _ => onExit o) w addrVar rest env k)
      | store w addrVar valVar =>
          exact @AtomSep.IPM.ElimBupd.elim_bupd _ arm64V4Arch.logic _
            (instElimBupdArm64WpOpsStore ins16Prog (ins16Ext allocOps plCanon) cfg ab (fun o _ => onExit o) w addrVar valVar rest env k)
      | call sym cc argVars =>
          exact @AtomSep.IPM.ElimBupd.elim_bupd _ arm64V4Arch.logic _
            (instElimBupdArm64WpOpsProgCall ins16Prog (ins16Ext allocOps plCanon) cfg ab (fun o _ => onExit o) sym cc argVars rest env k)
      | _ => simp [opsHasMem] at hOk

/-- Eliminate `|==>` before any block of `btreeInsertU16_l2` whose `ops` reach a `.load`/`.store`/`.call`. -/
private theorem ins16_elim_bupd_mem {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) (blkId : BlockId) (args : List Val)
    (hOk : (match btreeInsertU16_l2.blocks[blkId]? with | some b => opsHasMem b.ops | none => false) = true := by decide) :
    (|==> (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk blkId args) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk blkId args := by
  dsimp only [MidBlockCtx.wpBlk, ins16Ctx]
  have hEq := wpBlockTerm_eq_step
    (progArch arm64V4Arch .erased ins16Prog (ins16Ext allocOps plCanon) cfg (fun o _ => onExit o))
    .erased (ins16Ext allocOps plCanon) cfg btreeInsertU16_l2 ab
    (fun rets => |==> (midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗ post rets))
    (fun rets => |==> (midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗ post rets))
    (fun o _ => onExit o) blkId args
  refine Entails.trans (bupd_mono (Entails.of_eq hEq)) (Entails.trans ?_ (Entails.of_eq hEq.symm))
  dsimp only [wpBlockStep]
  cases hB : btreeInsertU16_l2.blocks[blkId]? with
  | none => simp [hB] at hOk
  | some blk =>
      simp only [hB] at hOk
      dsimp only
      change (|==> (emp ∗ _)) ⊢ (emp ∗ _)
      rw [emp_sepConj]
      exact wpOps_elim_bupd_of_hasMem allocOps cfg ab blk.ops args.reverse _ hOk

/-- Block 52..53 (`0x3bc..0x3dc -> 32`): child `(parent, parent_idx)` fixup loop after inserting
    `(sepKey, rightChildPtr)` into `targetPtr` (`parPtr` or `rightIntPtr`) during a full internal
    node split. -/
private theorem fixup_split_shifted_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr rootPtr x29Val parPtr rightIntPtr targetPtr : BitVec 64) (oldLen : Nat) (R : SepProp)
    (hOldLt : oldLen < 11)
    (ptrs : List (BitVec 64)) (nodes : List (BTreeNode (BitVec 16) Unit)) (startIdx : Nat)
    (hNonEmpty : ptrs ≠ []) (hEqLen : ptrs.length = nodes.length)
    (hEnd : startIdx + ptrs.length = oldLen + 2)
    (hDone :
      (ptsTo (targetPtr + BitVec.ofNat 64 (40 + 8 * startIdx)) .full (usizeListBytes ptrs) ∗
       RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         targetPtr startIdx ptrs nodes ∗ R) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 32
        [.int .w64 mapPtr, .int .w64 rootPtr, .int .w64 x29Val, .int .w64 parPtr, .int .w64 rightIntPtr]) :
    (ptsTo (targetPtr + BitVec.ofNat 64 (40 + 8 * startIdx)) .full (usizeListBytes ptrs) ∗
     RustBTreeChildrenOpenedHdr allocOps.block ptrs nodes ∗ R) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 52
        [.int .w64 mapPtr, .int .w64 rootPtr, .int .w64 x29Val,
         .int .w64 (BitVec.ofNat 64 (startIdx + 5)), .int .w64 parPtr,
         .int .w64 (0#64 - BitVec.ofNat 64 oldLen), .int .w64 rightIntPtr, .int .w64 targetPtr] := by
  induction ptrs generalizing nodes startIdx R with
  | nil => exact absurd rfl hNonEmpty
  | cons p ps ih =>
      cases nodes with
      | nil => simp at hEqLen
      | cons n ns =>
          simp only [List.length_cons, Nat.succ.injEq] at hEqLen
          have hSplitEdge :
              ptsTo (targetPtr + BitVec.ofNat 64 (40 + 8 * startIdx)) .full (usizeListBytes (p :: ps)) =
              (ptsTo (targetPtr + (BitVec.ofNat 64 (startIdx + 5) <<< 3)) .full (Arm64.leBytes64 p) ∗
               ptsTo (targetPtr + BitVec.ofNat 64 (40 + 8 * (startIdx + 1))) .full (usizeListBytes ps)) := by
            have h1 : usizeListBytes (p :: ps) = Arm64.leBytes64 p ++ usizeListBytes ps := by
              simp [usizeListBytes]
            have hAddr0 : targetPtr + BitVec.ofNat 64 (40 + 8 * startIdx) =
                targetPtr + (BitVec.ofNat 64 (startIdx + 5) <<< 3) := by
              congr 1; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
              simp; omega
            have hAddr1 : (targetPtr + BitVec.ofNat 64 (40 + 8 * startIdx)) +
                BitVec.ofNat 64 (Arm64.leBytes64 p).length =
                targetPtr + BitVec.ofNat 64 (40 + 8 * (startIdx + 1)) := by
              simp only [Arm64.leBytes64, List.length_cons, List.length_nil]
              rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
            rw [h1, ptsTo_append (by simp only [Arm64.leBytes64, List.length_cons, List.length_nil, usizeListBytes_length]; simp only [List.length_cons] at hEnd; omega), hAddr1, hAddr0]
          dsimp only [RustBTreeChildrenOpenedHdr]
          rw [hSplitEdge]
          prog_steps_block
          have hPidx16 : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 (startIdx + 5)) - 5#32) =
              BitVec.ofNat 16 startIdx := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : startIdx + 5 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : startIdx + 5 < 2 ^ 32)]
            have hsub : (2 ^ 32 - 5 + (startIdx + 5)) % 2 ^ 32 = startIdx := by omega
            rw [hsub]
          have hStepX8 : BitVec.ofNat 64 (startIdx + 5) + 1#64 = BitVec.ofNat 64 (startIdx + 1 + 5) := by
            apply BitVec.eq_of_toNat_eq; simp
          rw [hPidx16]
          have hCloseP := close_u16_hdr (block := allocOps.block) p targetPtr startIdx n
          cases ps with
          | nil =>
              cases ns with
              | cons _ _ => simp at hEqLen
              | nil =>
                  have hCmpNe : ((0#64 - BitVec.ofNat 64 oldLen) + (BitVec.ofNat 64 (startIdx + 5) + 1#64) != 7#64) = false := by
                    rw [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
                    simp only [List.length_cons, List.length_nil] at hEnd
                    rw [Nat.mod_eq_of_lt (by omega : oldLen < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : startIdx + 5 < 2 ^ 64)]
                    omega
                  rw [hCmpNe]; simp only [Bool.false_eq_true, ↓reduceIte]
                  prog_steps_block
                  refine Entails.trans ?_ hDone
                  rw [hSplitEdge, rustBTreeChildrenAt_cons, rustBTreeChildrenAt_nil]
                  dsimp only [Val.encodeLE]
                  refine Entails.trans (Q :=
                      (ptsTo (targetPtr + (BitVec.ofNat 64 (startIdx + 5) <<< 3)) .full (Arm64.leBytes64 p) ∗
                       ptsTo (targetPtr + BitVec.ofNat 64 (40 + 8 * (startIdx + 1))) .full (usizeListBytes [])) ∗
                      ((ptsTo p .full (Arm64.leBytes64 targetPtr) ∗
                        ptsTo (p + 8#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 startIdx)) ∗
                        ∀ₛ (par' : BitVec 64) (pIdx' : Nat),
                          (ptsToU64 p .full par' ∗ ptsToU16 (p + 8#64) .full (BitVec.ofNat 16 pIdx')) -∗
                            RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) p par' (some pIdx') n) ∗ emp) ∗ R)
                    (by sep_perm) ?_
                  exact sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ hCloseP))
          | cons p' ps' =>
              have hCmpNe : ((0#64 - BitVec.ofNat 64 oldLen) + (BitVec.ofNat 64 (startIdx + 5) + 1#64) != 7#64) = true := by
                rw [bne_iff_ne]; intro heq
                have h := congrArg BitVec.toNat heq
                simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at h
                simp only [List.length_cons] at hEnd
                rw [Nat.mod_eq_of_lt (by omega : oldLen < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : startIdx + 5 < 2 ^ 64)] at h
                omega
              rw [hCmpNe]; simp only [↓reduceIte, hStepX8]
              let R' : SepProp :=
                ptsTo (targetPtr + (BitVec.ofNat 64 (startIdx + 5) <<< 3)) .full (Arm64.leBytes64 p) ∗
                RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) p targetPtr (some startIdx) n ∗ R
              have hNext := ih R' ns (startIdx + 1) (by simp) hEqLen
                (by simp only [List.length_cons] at hEnd ⊢; omega)
                (by
                  refine Entails.trans ?_ hDone
                  rw [hSplitEdge, rustBTreeChildrenAt_cons]
                  dsimp only [R']; sep_perm)
              refine Entails.trans ?_ hNext
              dsimp only [R', Val.encodeLE]
              refine Entails.trans (Q :=
                  ptsTo (targetPtr + BitVec.ofNat 64 (40 + 8 * (startIdx + 1))) .full (usizeListBytes (p' :: ps')) ∗
                  RustBTreeChildrenOpenedHdr allocOps.block (p' :: ps') ns ∗
                  ptsTo (targetPtr + (BitVec.ofNat 64 (startIdx + 5) <<< 3)) .full (Arm64.leBytes64 p) ∗
                  (ptsTo p .full (Arm64.leBytes64 targetPtr) ∗
                   ptsTo (p + 8#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 startIdx)) ∗
                   ∀ₛ (par' : BitVec 64) (pIdx' : Nat),
                     (ptsToU64 p .full par' ∗ ptsToU16 (p + 8#64) .full (BitVec.ofNat 16 pIdx')) -∗
                       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) p par' (some pIdx') n) ∗ R)
                (by sep_perm) ?_
              exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hCloseP)))

/-- Unified helper for `blk 48..53 -> blk 32`: selects `targetPtr = if goRight then rightIntPtr else parPtr`,
    inserts `(sepKey, rightChildPtr)` at `newIdx` (with optional `blk 49` 2x `memmove`), updates
    shifted children's `(parent, parent_idx)` headers via `fixup_split_shifted_wp` (`blk 52`), and
    hands off to `blk 32`. -/
private theorem internal_split_insert_half_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr rootPtr parPtr rightIntPtr rightChildPtr : BitVec 64)
    (goRight : Bool) (sepKey : BitVec 16) (newIdx : Nat)
    (targetEs : List (BitVec 16 × Unit)) (targetCps : List (BitVec 64))
    (targetCs : List (BTreeNode (BitVec 16) Unit)) (rightChildNode : BTreeNode (BitVec 16) Unit)
    (R : SepProp)
    (htLenLt : targetEs.length < 11) (hNewLe : newIdx ≤ targetEs.length)
    (hCpsLen : targetCps.length = targetEs.length + 1) (hCsLen : targetCs.length = targetEs.length + 1)
    (ht136 : (if goRight then rightIntPtr else parPtr).toNat + 136 ≤ 2 ^ 64)
    (hDone :
      let targetPtr := if goRight then rightIntPtr else parPtr
      let es' := targetEs.take newIdx ++ (sepKey, ()) :: targetEs.drop newIdx
      let cps' := targetCps.take (newIdx + 1) ++ rightChildPtr :: targetCps.drop (newIdx + 1)
      let cs' := targetCs.take (newIdx + 1) ++ rightChildNode :: targetCs.drop (newIdx + 1)
      (ptsTo (ab 0 + 32#64) .full (Arm64.leBytes32 (if goRight then 1#32 else 0#32)) ∗
       ptsTo (ab 0 + 36#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 sepKey)) ∗
       ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 rightChildPtr) ∗
       ptsToU16 (targetPtr + 10#64) .full (BitVec.ofNat 16 es'.length) ∗
       ptsTo (targetPtr + 12#64) .full (u16ListBytes (es'.map Prod.fst)) ∗
       ptsToUninit (targetPtr + BitVec.ofNat 64 (12 + 2 * es'.length)) (2 * (BTREE_CAPACITY - es'.length)) ∗
       ptsTo (targetPtr + 40#64) .full (usizeListBytes cps') ∗
       ptsToUninit (targetPtr + BitVec.ofNat 64 (40 + 8 * cps'.length)) (8 * (BTREE_MAX_EDGES - cps'.length)) ∗
       RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) targetPtr 0 cps' cs' ∗ R) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 32
        [.int .w64 mapPtr, .int .w64 rootPtr, .int .w64 (ab 0 + 48#64), .int .w64 parPtr, .int .w64 rightIntPtr]) :
    let targetPtr := if goRight then rightIntPtr else parPtr
    (ptsTo (ab 0 + 32#64) .full (Arm64.leBytes32 (if goRight then 1#32 else 0#32)) ∗
     ptsTo (ab 0 + 36#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 sepKey)) ∗
     ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 rightChildPtr) ∗
     ptsToU16 (targetPtr + 10#64) .full (BitVec.ofNat 16 targetEs.length) ∗
     ptsTo (targetPtr + 12#64) .full (u16ListBytes (targetEs.map Prod.fst)) ∗
     ptsToUninit (targetPtr + BitVec.ofNat 64 (12 + 2 * targetEs.length)) (2 * (BTREE_CAPACITY - targetEs.length)) ∗
     ptsTo (targetPtr + 40#64) .full (usizeListBytes targetCps) ∗
     ptsToUninit (targetPtr + BitVec.ofNat 64 (40 + 8 * targetCps.length)) (8 * (BTREE_MAX_EDGES - targetCps.length)) ∗
     RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) targetPtr 0 targetCps targetCs ∗
     RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightChildPtr 0#64 none rightChildNode ∗ R) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 48
        [.int .w64 mapPtr, .int .w64 rootPtr, .int .w64 (ab 0 + 48#64), .int .w64 parPtr,
         .int .w64 rightIntPtr, .int .w64 (BitVec.ofNat 64 newIdx)] := by
  intro targetPtr
  let oldLen := targetEs.length
  let esL := targetEs.take newIdx
  let esR := targetEs.drop newIdx
  let cpsL := targetCps.take (newIdx + 1)
  let cpsR := targetCps.drop (newIdx + 1)
  let csL := targetCs.take (newIdx + 1)
  let csR := targetCs.drop (newIdx + 1)
  let es' := esL ++ (sepKey, ()) :: esR
  let cps' := cpsL ++ rightChildPtr :: cpsR
  let cs' := csL ++ rightChildNode :: csR
  have hEs'Len : es'.length = oldLen + 1 := by simp [es', esL, esR, oldLen]; omega
  have hCps'Len : cps'.length = oldLen + 2 := by simp [cps', cpsL, cpsR, hCpsLen, oldLen]; omega
  have h32 : ab 0 + 48#64 + 0xfffffffffffffff0#64 = ab 0 + 32#64 := by rw [BitVec.add_assoc]; rfl
  have h36 : ab 0 + 48#64 + 0xfffffffffffffff4#64 = ab 0 + 36#64 := by rw [BitVec.add_assoc]; rfl
  have h40 : ab 0 + 48#64 + 0xfffffffffffffff8#64 = ab 0 + 40#64 := by rw [BitVec.add_assoc]; rfl
  -- Proof body parameterized by concrete `(targetPtr, goBit)` so it elaborates only once
  have hBody : ∀ (tgt : BitVec 64) (goBit : BitVec 32),
      (if (goBit != 0#32) = true then rightIntPtr else parPtr) = tgt →
      tgt.toNat + 136 ≤ 2 ^ 64 →
      ((ptsTo (ab 0 + 32#64) .full (Arm64.leBytes32 goBit) ∗
        ptsTo (ab 0 + 36#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 sepKey)) ∗
        ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 rightChildPtr) ∗
        ptsToU16 (tgt + 10#64) .full (BitVec.ofNat 16 es'.length) ∗
        ptsTo (tgt + 12#64) .full (u16ListBytes (es'.map Prod.fst)) ∗
        ptsToUninit (tgt + BitVec.ofNat 64 (12 + 2 * es'.length)) (2 * (BTREE_CAPACITY - es'.length)) ∗
        ptsTo (tgt + 40#64) .full (usizeListBytes cps') ∗
        ptsToUninit (tgt + BitVec.ofNat 64 (40 + 8 * cps'.length)) (8 * (BTREE_MAX_EDGES - cps'.length)) ∗
        RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) tgt 0 cps' cs' ∗ R) ⊢
       (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 32
         [.int .w64 mapPtr, .int .w64 rootPtr, .int .w64 (ab 0 + 48#64), .int .w64 parPtr, .int .w64 rightIntPtr]) →
      (ptsTo (ab 0 + 32#64) .full (Arm64.leBytes32 goBit) ∗
       ptsTo (ab 0 + 36#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 sepKey)) ∗
       ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 rightChildPtr) ∗
       ptsToU16 (tgt + 10#64) .full (BitVec.ofNat 16 oldLen) ∗
       ptsTo (tgt + 12#64) .full (u16ListBytes (targetEs.map Prod.fst)) ∗
       ptsToUninit (tgt + BitVec.ofNat 64 (12 + 2 * oldLen)) (2 * (BTREE_CAPACITY - oldLen)) ∗
       ptsTo (tgt + 40#64) .full (usizeListBytes targetCps) ∗
       ptsToUninit (tgt + BitVec.ofNat 64 (40 + 8 * targetCps.length)) (8 * (BTREE_MAX_EDGES - targetCps.length)) ∗
       RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) tgt 0 targetCps targetCs ∗
       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightChildPtr 0#64 none rightChildNode ∗ R) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 48
        [.int .w64 mapPtr, .int .w64 rootPtr, .int .w64 (ab 0 + 48#64), .int .w64 parPtr,
         .int .w64 rightIntPtr, .int .w64 (BitVec.ofNat 64 newIdx)] := by
    intro tgt goBit hSel htgt136 hDoneT
    rw [← h32, ← h36, ← h40]
    prog_steps_block
    rw [hSel]
    have hZext : BitVec.zeroExtend 64 (BitVec.ofNat 16 oldLen) = BitVec.ofNat 64 oldLen := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]; omega
    rw [hZext]
    have hChSplit :
        RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) tgt 0 targetCps targetCs =
        (RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) tgt 0 cpsL csL ∗
         RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) tgt (newIdx + 1) cpsR csR) := by
      have hApp := rustBTreeChildrenAt_append allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        tgt 0 cpsL cpsR csL csR (by simp [cpsL, csL, hCpsLen, hCsLen])
      have hTakeDropP : cpsL ++ cpsR = targetCps := List.take_append_drop _ _
      have hTakeDropN : csL ++ csR = targetCs := List.take_append_drop _ _
      have hCpsLLen : cpsL.length = newIdx + 1 := by simp [cpsL, hCpsLen]; omega
      rw [hTakeDropP, hTakeDropN, Nat.zero_add, hCpsLLen] at hApp; exact hApp
    have hAnyCh :
        (RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightChildPtr 0#64 none rightChildNode ∗
         RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) tgt (newIdx + 1) cpsR csR) ⊢
        RustBTreeChildrenAnyHdr allocOps.block (rightChildPtr :: cpsR) (rightChildNode :: csR) := by
      dsimp only [RustBTreeChildrenAnyHdr]
      refine sepConj_mono ?_ (rustBTreeChildrenAt_to_anyHdr allocOps.block tgt (newIdx + 1) cpsR csR
        (by simp [cpsR, csR, hCpsLen, hCsLen]))
      refine Entails.trans (sepExists_intro (fun pIdx? => RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightChildPtr 0#64 pIdx? rightChildNode) none) ?_
      exact sepExists_intro (fun par => ∃ₛ pIdx?, RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightChildPtr par pIdx? rightChildNode) 0#64
    have hBlk50 :
        (ptsTo (ab 0 + 48#64 + 0xfffffffffffffff0#64) .full (Arm64.leBytes32 goBit) ∗
         ptsTo (ab 0 + 48#64 + 0xfffffffffffffff4#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 sepKey)) ∗
         ptsTo (ab 0 + 48#64 + 0xfffffffffffffff8#64) .full (Arm64.leBytes64 rightChildPtr) ∗
         ptsToU16 (tgt + 10#64) .full (BitVec.ofNat 16 oldLen) ∗
         ptsTo (tgt + 12#64) .full (u16ListBytes (esL.map Prod.fst)) ∗
         ptsToUninit (tgt + 12#64 + (BitVec.ofNat 64 newIdx <<< 1)) 2 ∗
         ptsTo (tgt + 12#64 + (BitVec.ofNat 64 (newIdx + 1) <<< 1)) .full (u16ListBytes (esR.map Prod.fst)) ∗
         ptsToUninit (tgt + BitVec.ofNat 64 (12 + 2 * (oldLen + 1))) (2 * (BTREE_CAPACITY - (oldLen + 1))) ∗
         ptsTo (tgt + 40#64) .full (usizeListBytes cpsL) ∗
         ptsToUninit (tgt + ((BitVec.ofNat 64 newIdx + 1#64) <<< 3) + 40#64) 8 ∗
         ptsTo (tgt + BitVec.ofNat 64 (40 + 8 * (newIdx + 2))) .full (usizeListBytes cpsR) ∗
         ptsToUninit (tgt + BitVec.ofNat 64 (40 + 8 * (oldLen + 2))) (8 * (BTREE_MAX_EDGES - (oldLen + 2))) ∗
         RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) tgt 0 cpsL csL ∗
         RustBTreeChildrenAnyHdr allocOps.block (rightChildPtr :: cpsR) (rightChildNode :: csR) ∗ R) ⊢
        (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 50
          [.int .w64 mapPtr, .int .w64 (tgt + 12#64 + (BitVec.ofNat 64 newIdx <<< 1)),
           .int .w64 rootPtr, .int .w64 (ab 0 + 48#64), .int .w64 parPtr, .int .w64 rightIntPtr,
           .int .w64 (BitVec.ofNat 64 newIdx + 1#64), .int .w64 tgt,
           .int .w64 (BitVec.ofNat 64 newIdx), .int .w64 (BitVec.ofNat 64 oldLen)] := by
      refine Entails.trans ?_ (ins16_elim_bupd_mem allocOps cfg ab post 50 _)
      have hOpenCh := rustBTreeChildrenAnyHdr_open_all allocOps.block (rightChildPtr :: cpsR) (rightChildNode :: csR)
      refine Entails.trans (Q := RustBTreeChildrenAnyHdr allocOps.block (rightChildPtr :: cpsR) (rightChildNode :: csR) ∗ _)
        (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ hOpenCh) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      prog_steps_block
      have hNotGe : (BitVec.ofNat 64 oldLen + 2#64).ule (BitVec.ofNat 64 newIdx + 1#64) = false := by
        simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega
      rw [hNotGe]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hIdx6 : BitVec.ofNat 64 newIdx + 6#64 = BitVec.ofNat 64 ((newIdx + 1) + 5) := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hIdx6]
      have hLen16 : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 oldLen) + 1#32) =
          BitVec.ofNat 16 (oldLen + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : oldLen < 2 ^ 64), Nat.mod_eq_of_lt (by omega : oldLen < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : oldLen + 1 < 2 ^ 32)]
      have hREdgesJoin :
          (ptsTo (tgt + ((BitVec.ofNat 64 newIdx + 1#64) <<< 3) + 40#64) .full (Arm64.leBytes64 rightChildPtr) ∗
           ptsTo (tgt + BitVec.ofNat 64 (40 + 8 * (newIdx + 2))) .full (usizeListBytes cpsR)) =
          ptsTo (tgt + BitVec.ofNat 64 (40 + 8 * (newIdx + 1))) .full (usizeListBytes (rightChildPtr :: cpsR)) := by
        have h1 : usizeListBytes (rightChildPtr :: cpsR) = Arm64.leBytes64 rightChildPtr ++ usizeListBytes cpsR := by
          simp [usizeListBytes]
        have hA0 : tgt + ((BitVec.ofNat 64 newIdx + 1#64) <<< 3) + 40#64 =
            tgt + BitVec.ofNat 64 (40 + 8 * (newIdx + 1)) := by
          rw [BitVec.add_assoc]; exact congrArg (tgt + ·) (by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega)
        have hA1 : (tgt + BitVec.ofNat 64 (40 + 8 * (newIdx + 1))) +
            BitVec.ofNat 64 (Arm64.leBytes64 rightChildPtr).length =
            tgt + BitVec.ofNat 64 (40 + 8 * (newIdx + 2)) := by
          simp only [Arm64.leBytes64, List.length_cons, List.length_nil]
          rw [BitVec.add_assoc]; exact congrArg (tgt + ·) (by apply BitVec.eq_of_toNat_eq; simp; omega)
        rw [h1, ptsTo_append (by simp [Arm64.leBytes64, usizeListBytes_length, cpsR, hCpsLen]; omega), hA1, hA0]
      let fixR : SepProp :=
        ptsTo (ab 0 + 32#64) .full (Arm64.leBytes32 goBit) ∗
        ptsTo (ab 0 + 36#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 sepKey)) ∗
        ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 rightChildPtr) ∗
        ptsTo (tgt + 10#64) .full (Arm64.leBytes16 (BitVec.ofNat 16 (oldLen + 1))) ∗
        ptsTo (tgt + 12#64) .full (u16ListBytes (esL.map Prod.fst)) ∗
        ptsTo (tgt + 12#64 + (BitVec.ofNat 64 newIdx <<< 1)) .full (Arm64.leBytes16 sepKey) ∗
        ptsTo (tgt + 12#64 + (BitVec.ofNat 64 (newIdx + 1) <<< 1)) .full (u16ListBytes (esR.map Prod.fst)) ∗
        ptsToUninit (tgt + BitVec.ofNat 64 (12 + 2 * (oldLen + 1))) (2 * (BTREE_CAPACITY - (oldLen + 1))) ∗
        ptsTo (tgt + 40#64) .full (usizeListBytes cpsL) ∗
        ptsToUninit (tgt + BitVec.ofNat 64 (40 + 8 * (oldLen + 2))) (8 * (BTREE_MAX_EDGES - (oldLen + 2))) ∗
        RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) tgt 0 cpsL csL ∗ R
      refine Entails.trans ?_ (fixup_split_shifted_wp allocOps cfg ab post mapPtr rootPtr (ab 0 + 48#64)
        parPtr rightIntPtr tgt oldLen fixR htLenLt (rightChildPtr :: cpsR) (rightChildNode :: csR) (newIdx + 1)
        (by simp) (by simp [cpsR, csR, hCpsLen, hCsLen]) (by simp [cpsR, hCpsLen, oldLen]; omega) ?_)
      · dsimp only [fixR, Val.encodeLE]
        rw [hLen16, h32, h36, h40, ← hREdgesJoin]
        sep_perm
      · dsimp only [fixR]
        have hKeysJoin :
            (ptsTo (tgt + 12#64) .full (u16ListBytes (esL.map Prod.fst)) ∗
             ptsTo (tgt + 12#64 + (BitVec.ofNat 64 newIdx <<< 1)) .full (Arm64.leBytes16 sepKey) ∗
             ptsTo (tgt + 12#64 + (BitVec.ofNat 64 (newIdx + 1) <<< 1)) .full (u16ListBytes (esR.map Prod.fst))) =
            ptsTo (tgt + 12#64) .full (u16ListBytes (es'.map Prod.fst)) := by
          have h1 : u16ListBytes (es'.map Prod.fst) =
              u16ListBytes (esL.map Prod.fst) ++ (Arm64.leBytes16 sepKey ++ u16ListBytes (esR.map Prod.fst)) := by
            simp [es', u16ListBytes]
          have hA0 : (tgt + 12#64) + BitVec.ofNat 64 (u16ListBytes (esL.map Prod.fst)).length =
              tgt + 12#64 + (BitVec.ofNat 64 newIdx <<< 1) := by
            rw [u16ListBytes_length, List.length_map, show esL.length = newIdx by simp [esL]; omega]
            exact congrArg ((tgt + 12#64) + ·) (by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega)
          have hA1 : (tgt + 12#64 + (BitVec.ofNat 64 newIdx <<< 1)) +
              BitVec.ofNat 64 (Arm64.leBytes16 sepKey).length =
              tgt + 12#64 + (BitVec.ofNat 64 (newIdx + 1) <<< 1) := by
            simp only [Arm64.leBytes16, List.length_cons, List.length_nil]
            rw [BitVec.add_assoc]; exact congrArg ((tgt + 12#64) + ·) (by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega)
          rw [h1, ptsTo_append (by simp [Arm64.leBytes16, u16ListBytes_length, esL, esR]; omega), hA0,
            ptsTo_append (by simp [Arm64.leBytes16, u16ListBytes_length, esR]; omega), hA1]
        have hEdgesJoin :
            (ptsTo (tgt + 40#64) .full (usizeListBytes cpsL) ∗
             ptsTo (tgt + BitVec.ofNat 64 (40 + 8 * (newIdx + 1))) .full (usizeListBytes (rightChildPtr :: cpsR))) =
            ptsTo (tgt + 40#64) .full (usizeListBytes cps') := by
          have h1 : usizeListBytes cps' = usizeListBytes cpsL ++ usizeListBytes (rightChildPtr :: cpsR) := by
            simp [cps', usizeListBytes_append]
          have hA : (tgt + 40#64) + BitVec.ofNat 64 (usizeListBytes cpsL).length =
              tgt + BitVec.ofNat 64 (40 + 8 * (newIdx + 1)) := by
            rw [usizeListBytes_length, show cpsL.length = newIdx + 1 by simp [cpsL, hCpsLen]; omega]
            rw [BitVec.add_assoc]; exact congrArg (tgt + ·) (by apply BitVec.eq_of_toNat_eq; simp)
          rw [h1, ptsTo_append (by simp [usizeListBytes_length, cpsL, cpsR, hCpsLen]; omega), hA]
        have hChJoin :
            (RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) tgt 0 cpsL csL ∗
             RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) tgt (newIdx + 1)
               (rightChildPtr :: cpsR) (rightChildNode :: csR)) =
            RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) tgt 0 cps' cs' := by
          have hApp := rustBTreeChildrenAt_append allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
            tgt 0 cpsL (rightChildPtr :: cpsR) csL (rightChildNode :: csR)
            (by simp [cpsL, csL, hCpsLen, hCsLen])
          rw [Nat.zero_add, show cpsL.length = newIdx + 1 by simp [cpsL, hCpsLen]; omega] at hApp
          exact hApp.symm
        refine Entails.trans ?_ hDoneT
        rw [hEs'Len, hCps'Len, ← hKeysJoin, ← hEdgesJoin, ← hChJoin]
        unfold ptsToU16; sep_perm
    -- Branch on `oldLen ≤ newIdx` (`blk 50`) vs `newIdx < oldLen` (`blk 49`: 2x `memmove`)
    have hKTailSplit :
        ptsToUninit (tgt + BitVec.ofNat 64 (12 + 2 * oldLen)) (2 * (BTREE_CAPACITY - oldLen)) =
        (ptsToUninit (tgt + BitVec.ofNat 64 (12 + 2 * oldLen)) 2 ∗
         ptsToUninit (tgt + BitVec.ofNat 64 (12 + 2 * (oldLen + 1))) (2 * (BTREE_CAPACITY - (oldLen + 1)))) := by
      have h1 := ptsToUninit_split (tgt + BitVec.ofNat 64 (12 + 2 * oldLen)) 2
        (2 * (BTREE_CAPACITY - (oldLen + 1))) (by simp [BTREE_CAPACITY, BTREE_B]; omega)
      have hA : (tgt + BitVec.ofNat 64 (12 + 2 * oldLen)) + BitVec.ofNat 64 2 =
          tgt + BitVec.ofNat 64 (12 + 2 * (oldLen + 1)) := by
        rw [BitVec.add_assoc]; exact congrArg (tgt + ·) (by apply BitVec.eq_of_toNat_eq; simp; omega)
      have hN : 2 + 2 * (BTREE_CAPACITY - (oldLen + 1)) = 2 * (BTREE_CAPACITY - oldLen) := by
        simp [BTREE_CAPACITY, BTREE_B]; omega
      rw [hA, hN] at h1; exact h1
    have hETailSplit :
        ptsToUninit (tgt + BitVec.ofNat 64 (40 + 8 * (oldLen + 1))) (8 * (BTREE_MAX_EDGES - (oldLen + 1))) =
        (ptsToUninit (tgt + BitVec.ofNat 64 (40 + 8 * (oldLen + 1))) 8 ∗
         ptsToUninit (tgt + BitVec.ofNat 64 (40 + 8 * (oldLen + 2))) (8 * (BTREE_MAX_EDGES - (oldLen + 2)))) := by
      have h1 := ptsToUninit_split (tgt + BitVec.ofNat 64 (40 + 8 * (oldLen + 1))) 8
        (8 * (BTREE_MAX_EDGES - (oldLen + 2))) (by simp [BTREE_MAX_EDGES, BTREE_B]; omega)
      have hA : (tgt + BitVec.ofNat 64 (40 + 8 * (oldLen + 1))) + BitVec.ofNat 64 8 =
          tgt + BitVec.ofNat 64 (40 + 8 * (oldLen + 2)) := by
        rw [BitVec.add_assoc]; exact congrArg (tgt + ·) (by apply BitVec.eq_of_toNat_eq; simp; omega)
      have hN : 8 + 8 * (BTREE_MAX_EDGES - (oldLen + 2)) = 8 * (BTREE_MAX_EDGES - (oldLen + 1)) := by
        simp [BTREE_MAX_EDGES, BTREE_B]; omega
      rw [hA, hN] at h1; exact h1
    have hUleEq : (BitVec.ofNat 64 oldLen).ule (BitVec.ofNat 64 newIdx) = decide (oldLen ≤ newIdx) := by
      simp only [BitVec.ule, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : oldLen < 2 ^ 64), Nat.mod_eq_of_lt (by omega : newIdx < 2 ^ 64)]
    rw [hUleEq]
    by_cases hAtEnd : oldLen ≤ newIdx
    · simp only [hAtEnd, decide_true, ↓reduceIte]
      have hNewEq : newIdx = oldLen := by omega
      have hEsRNil : esR = [] := List.drop_eq_nil_of_le (by omega)
      have hCpsRNil : cpsR = [] := List.drop_eq_nil_of_le (by omega)
      have hEsLEq : esL = targetEs := List.take_of_length_le (by omega)
      have hCpsLEq : cpsL = targetCps := List.take_of_length_le (by omega)
      have hKSlotA : tgt + BitVec.ofNat 64 (12 + 2 * oldLen) =
          tgt + 12#64 + (BitVec.ofNat 64 newIdx <<< 1) := by
        rw [BitVec.add_assoc]; exact congrArg (tgt + ·) (by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega)
      have hESlotA : tgt + BitVec.ofNat 64 (40 + 8 * (oldLen + 1)) =
          tgt + ((BitVec.ofNat 64 newIdx + 1#64) <<< 3) + 40#64 := by
        rw [BitVec.add_assoc]; exact congrArg (tgt + ·) (by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega)
      have hEmptyRKs : ptsTo (tgt + 12#64 + (BitVec.ofNat 64 (newIdx + 1) <<< 1)) .full
          (u16ListBytes (esR.map Prod.fst)) = emp := by rw [hEsRNil]; simp [u16ListBytes, ptsTo_nil]
      have hEmptyREs : ptsTo (tgt + BitVec.ofNat 64 (40 + 8 * (newIdx + 2))) .full
          (usizeListBytes cpsR) = emp := by rw [hCpsRNil]; simp [usizeListBytes, ptsTo_nil]
      refine Entails.trans ?_ hBlk50
      rw [hCpsLen, hChSplit, hKTailSplit, hETailSplit, hKSlotA, hESlotA, hEmptyRKs, hEmptyREs, hEsLEq, hCpsLEq]
      refine Entails.trans (Q :=
          (RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightChildPtr 0#64 none rightChildNode ∗
           RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) tgt (newIdx + 1) cpsR csR) ∗ _)
        (by sep_perm) (Entails.trans (sepConj_mono_left _ hAnyCh) (by sep_perm))
    · simp only [hAtEnd, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hKeysSplit :
          ptsTo (tgt + 12#64) .full (u16ListBytes (targetEs.map Prod.fst)) =
          (ptsTo (tgt + 12#64) .full (u16ListBytes (esL.map Prod.fst)) ∗
           ptsTo (tgt + 12#64 + (BitVec.ofNat 64 newIdx <<< 1)) .full (u16ListBytes (esR.map Prod.fst))) := by
        have h1 := ptsTo_u16ListBytes_split_at (tgt + 12#64) (targetEs.map Prod.fst) newIdx
          (by simp; omega) (by simp; omega)
        have hA : (tgt + 12#64) + BitVec.ofNat 64 (2 * newIdx) =
            tgt + 12#64 + (BitVec.ofNat 64 newIdx <<< 1) := by
          exact congrArg ((tgt + 12#64) + ·) (by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega)
        rw [hA, ← List.map_take, ← List.map_drop] at h1; exact h1
      have hEdgesSplit :
          ptsTo (tgt + 40#64) .full (usizeListBytes targetCps) =
          (ptsTo (tgt + 40#64) .full (usizeListBytes cpsL) ∗
           ptsTo (tgt + 40#64 + ((BitVec.ofNat 64 newIdx + 1#64) <<< 3)) .full (usizeListBytes cpsR)) := by
        have h1 := ptsTo_usizeListBytes_split_at (tgt + 40#64) targetCps (newIdx + 1)
          (by omega) (by simp [hCpsLen]; omega)
        have hA : (tgt + 40#64) + BitVec.ofNat 64 (8 * (newIdx + 1)) =
            tgt + 40#64 + ((BitVec.ofNat 64 newIdx + 1#64) <<< 3) := by
          exact congrArg ((tgt + 40#64) + ·) (by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega)
        rw [hA] at h1; exact h1
      have hKShiftBase : (tgt + 12#64 + (BitVec.ofNat 64 newIdx <<< 1)) +
          BitVec.ofNat 64 (u16ListBytes (esR.map Prod.fst)).length =
          tgt + BitVec.ofNat 64 (12 + 2 * oldLen) := by
        rw [u16ListBytes_length, List.length_map, show esR.length = oldLen - newIdx by simp [esR, oldLen]]
        rw [BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (tgt + ·) (by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega)
      have hEShiftBase : (tgt + 40#64 + ((BitVec.ofNat 64 newIdx + 1#64) <<< 3)) +
          BitVec.ofNat 64 (usizeListBytes cpsR).length =
          tgt + BitVec.ofNat 64 (40 + 8 * (oldLen + 1)) := by
        rw [usizeListBytes_length, show cpsR.length = oldLen - newIdx by simp [cpsR, hCpsLen, oldLen]]
        rw [BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (tgt + ·) (by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega)
      rw [hCpsLen, hChSplit, hKeysSplit, hEdgesSplit, hKTailSplit, hETailSplit, ← hKShiftBase, ← hEShiftBase]
      clear hChSplit hKeysSplit hEdgesSplit hKTailSplit hETailSplit hKShiftBase hEShiftBase
      clear hSel hZext hUleEq hEs'Len hCps'Len h32 h36 h40 hDone hDoneT
      -- `blk 49` call 1: `memmove` keys (+2 B)
      prog_steps_block
      prog_ext_call! (ins16Ext_memmove allocOps (tgt + 12#64 + (BitVec.ofNat 64 newIdx <<< 1))
        (u16ListBytes (esR.map Prod.fst)) 2) => _
      · simp only [CallSpec.a64, List.map, AbiVal.as64, u16ListBytes_length, List.length_map, esR, List.length_drop]
        refine ⟨?_, trivial, ?_, by omega, ?_⟩
        · rw [BitVec.add_assoc (tgt + 12#64)]; apply congrArg ((tgt + 12#64) + ·)
          apply BitVec.eq_of_toNat_eq
          have h1 : (BitVec.ofNat 64 newIdx + 1#64).toNat = newIdx + 1 := by simp; omega
          have h2 : (BitVec.ofNat 64 newIdx).toNat = newIdx := by simp; omega
          simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, h1, h2, Nat.shiftLeft_eq]; simp; omega
        · simp only [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega
        · have hSrc : (tgt + 12#64 + (BitVec.ofNat 64 newIdx <<< 1)).toNat = tgt.toNat + 12 + 2 * newIdx := by
            simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega
          omega
      -- `blk 49` call 2: `memmove` edges (+8 B)
      prog_steps_block
      prog_ext_call! (ins16Ext_memmove allocOps (tgt + 40#64 + ((BitVec.ofNat 64 newIdx + 1#64) <<< 3))
        (usizeListBytes cpsR) 8) => _
      · simp only [CallSpec.a64, List.map, AbiVal.as64, usizeListBytes_length, cpsR, List.length_drop, hCpsLen]
        refine ⟨?_, trivial, ?_, by omega, ?_⟩
        · rw [BitVec.add_assoc (tgt + 40#64), BitVec.add_assoc (tgt + 40#64)]
          apply congrArg ((tgt + 40#64) + ·)
          apply BitVec.eq_of_toNat_eq
          have h1 : (BitVec.ofNat 64 newIdx + 1#64).toNat = newIdx + 1 := by simp; omega
          have h2 : (BitVec.ofNat 64 newIdx).toNat = newIdx := by simp; omega
          simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, h1, h2, Nat.shiftLeft_eq]; simp; omega
        · simp only [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega
        · have hSrc : (tgt + 40#64 + ((BitVec.ofNat 64 newIdx + 1#64) <<< 3)).toNat =
              tgt.toNat + 40 + 8 * (newIdx + 1) := by
            simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega
          omega
      simp only [wpOps, wpTerm, List.map]
      have hKDstA : (tgt + 12#64 + (BitVec.ofNat 64 newIdx <<< 1)) + BitVec.ofNat 64 2 =
          tgt + 12#64 + (BitVec.ofNat 64 (newIdx + 1) <<< 1) := by
        rw [BitVec.add_assoc]; exact congrArg ((tgt + 12#64) + ·) (by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega)
      have hEDstA : (tgt + 40#64 + ((BitVec.ofNat 64 newIdx + 1#64) <<< 3)) + BitVec.ofNat 64 8 =
          tgt + BitVec.ofNat 64 (40 + 8 * (newIdx + 2)) := by
        rw [BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (tgt + ·) (by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega)
      have hEUninitA : tgt + 40#64 + ((BitVec.ofNat 64 newIdx + 1#64) <<< 3) =
          tgt + ((BitVec.ofNat 64 newIdx + 1#64) <<< 3) + 40#64 := by
        rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm 40#64]
      rw [hKDstA, hEDstA, hEUninitA]
      refine Entails.trans ?_ (ins16_elim_bupd_mem allocOps cfg ab post 50 _)
      refine Entails.trans ?_ (bupd_mono hBlk50)
      have hStaleE : (∃ₛ stale, ⌜stale.length = 8⌝ ∗
          ptsTo (tgt + ((BitVec.ofNat 64 newIdx + 1#64) <<< 3) + 40#64) .full stale ∗
          ptsTo (tgt + BitVec.ofNat 64 (40 + 8 * (newIdx + 2))) .full (usizeListBytes cpsR)) ⊢
        |==> (ptsToUninit (tgt + ((BitVec.ofNat 64 newIdx + 1#64) <<< 3) + 40#64) 8 ∗
          ptsTo (tgt + BitVec.ofNat 64 (40 + 8 * (newIdx + 2))) .full (usizeListBytes cpsR)) := by
        refine sepExists_elim fun stale => pure_sepConj_elim_left fun hlen => ?_
        exact Entails.trans (sepConj_mono_left _ (stackFrame_ptsTo_to_uninit_len hlen)) (bupd_frame_r _ _)
      have hStaleK : (∃ₛ stale, ⌜stale.length = 2⌝ ∗
          ptsTo (tgt + 12#64 + (BitVec.ofNat 64 newIdx <<< 1)) .full stale ∗
          ptsTo (tgt + 12#64 + (BitVec.ofNat 64 (newIdx + 1) <<< 1)) .full (u16ListBytes (esR.map Prod.fst))) ⊢
        |==> (ptsToUninit (tgt + 12#64 + (BitVec.ofNat 64 newIdx <<< 1)) 2 ∗
          ptsTo (tgt + 12#64 + (BitVec.ofNat 64 (newIdx + 1) <<< 1)) .full (u16ListBytes (esR.map Prod.fst))) := by
        refine sepExists_elim fun stale => pure_sepConj_elim_left fun hlen => ?_
        exact Entails.trans (sepConj_mono_left _ (stackFrame_ptsTo_to_uninit_len hlen)) (bupd_frame_r _ _)
      refine Entails.trans (Q :=
          ((∃ₛ stale, ⌜stale.length = 8⌝ ∗
              ptsTo (tgt + ((BitVec.ofNat 64 newIdx + 1#64) <<< 3) + 40#64) .full stale ∗
              ptsTo (tgt + BitVec.ofNat 64 (40 + 8 * (newIdx + 2))) .full (usizeListBytes cpsR)) ∗
           (∃ₛ stale, ⌜stale.length = 2⌝ ∗
              ptsTo (tgt + 12#64 + (BitVec.ofNat 64 newIdx <<< 1)) .full stale ∗
              ptsTo (tgt + 12#64 + (BitVec.ofNat 64 (newIdx + 1) <<< 1)) .full (u16ListBytes (esR.map Prod.fst))) ∗
           (RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightChildPtr 0#64 none rightChildNode ∗
            RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) tgt (newIdx + 1) cpsR csR)) ∗ _)
        (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono hStaleE (sepConj_mono hStaleK hAnyCh))) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) (bupd_sepConj _ _))) ?_
      exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
  cases goRight
  · exact hBody parPtr 0#32 rfl ht136 hDone
  · exact hBody rightIntPtr 1#32 rfl ht136 hDone

/-! ## 10. Phase 9: Ascend Loop (`blk 33`, `blk 34..45`, `blk 32`) -/

/-- Extract `f.nodePtr ≠ 0#64` from a non-empty `RustBTreeZipperAt` without consuming it. -/
private theorem rustBTreeZipperAt_cons_head_ne_zero (block : BitVec 64 → Nat → SepProp)
    (rootPtr holePtr : BitVec 64)
    (f : BTreeZipPtrFrame (BitVec 16) Unit) (rest : List (BTreeZipPtrFrame (BitVec 16) Unit)) :
    RustBTreeZipperAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none holePtr (f :: rest) ⊢
      ⌜f.nodePtr ≠ 0#64⌝ ∗
        RustBTreeZipperAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none holePtr (f :: rest) := by
  simp only [RustBTreeZipperAt]
  have hFOpen := rustBTreeZipFrameAt_u16_eq block
    (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) holePtr f
  have hFData := btreeNodeDataAt_u16_eq f.nodePtr
    (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) (f.leftEntries ++ f.rightEntries)
  ipm enter as [hfr, hzr]
  ipm have [pure hfP, [hfb, [hfd, hfrRest]]] consuming hfr by Entails.of_eq hFOpen
  ipm have [pure hdP, hfdRest] consuming hfd by Entails.of_eq hFData
  have hne : f.nodePtr ≠ 0#64 := hdP.1
  have hRepackF :
      (block f.nodePtr 136 ∗
       ((ptsToU64 f.nodePtr .full (zipHoleParent 0#64 rest) ∗
         (match zipHoleParentIdx none rest with
          | none => ptsToUninit (f.nodePtr + 8#64) 2
          | some i => ptsToU16 (f.nodePtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
         ptsToU16 (f.nodePtr + 10#64) .full (BitVec.ofNat 16 (f.leftEntries ++ f.rightEntries).length) ∗
         ptsToUninit (f.nodePtr + 34#64) 6) ∗
        ptsTo (f.nodePtr + 12#64) .full (u16ListBytes ((f.leftEntries ++ f.rightEntries).map Prod.fst)) ∗
        ptsToUninit (f.nodePtr + BitVec.ofNat 64 (12 + 2 * (f.leftEntries ++ f.rightEntries).length))
          (2 * (BTREE_CAPACITY - (f.leftEntries ++ f.rightEntries).length))) ∗
       ptsTo (f.nodePtr + 40#64) .full (usizeListBytes (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs)) ∗
       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (40 + 8 * (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length))
         (8 * (BTREE_MAX_EDGES - (f.leftChildPtrs ++ holePtr :: f.rightChildPtrs).length)) ∗
       RustBTreeChildrenAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         f.nodePtr 0 f.leftChildPtrs f.leftChildren ∗
       RustBTreeChildrenAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         f.nodePtr (f.holeIdx + 1) f.rightChildPtrs f.rightChildren) ⊢
      RustBTreeZipFrameAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) holePtr f := by
    rw [hFOpen, hFData]
    exact pure_sepConj_intro_left hfP
      (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hdP Entails.rfl)))
  ipm have hfr' consuming [hfb, hfdRest, hfrRest] by hRepackF
  ipm exit
  exact pure_sepConj_intro_left hne (by sep_perm)

/-- Single iteration of the ascend loop (`blk 33 -> 59 | 34..45 -> 46 -> 48 -> 32 -> 55 | 33`):
    either inserts `(sepKey, rightNode)` into a non-full parent `f` (`blk 59`), or splits full
    parent `f`, fixes up moved/shifted children, reclaims stack spills, and hands off either to
    `root_split_wp` (`rest = []`) or `hNext` (`rest = f' :: rest'`). -/
private theorem ascend_step_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr rootPtr leftPtr rightPtr : BitVec 64)
    (h childH : Nat) (t : BTreeNode (BitVec 16) Unit) (key sepKey : BitVec 16)
    (leftNode rightNode : BTreeNode (BitVec 16) Unit)
    (f : BTreeZipPtrFrame (BitVec 16) Unit) (rest : List (BTreeZipPtrFrame (BitVec 16) Unit))
    (b0 bCur : B)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hinv : BTreeInv StrictOrder.bv16 true h t)
    (hsizeLt : t.size < 2 ^ 64 - 1)
    (hAbsent : lookupList StrictOrder.bv16 t.toList key = none)
    (hReach : BTreeAllocReach allocOps.allocStep b0 bCur)
    (hCanInt : BTreeCanAllocInternals allocOps.canAlloc allocOps.allocStep ((f :: rest).length + 1) bCur)
    (hHeightEq : childH + (f :: rest).length = h)
    (hZipLen : BTreeZipper.LenWf ((f :: rest).map BTreeZipPtrFrame.toPure))
    (hZipH : BTreeZipper.HeightWf childH ((f :: rest).map BTreeZipPtrFrame.toPure))
    (hLLen : BTreeLenWf false leftNode) (hRLen : BTreeLenWf false rightNode)
    (hLH : BTreeHeightWf childH leftNode) (hRH : BTreeHeightWf childH rightNode)
    (hToList :
      BTreeZipper.leftToList ((f :: rest).map BTreeZipPtrFrame.toPure) ++
        leftNode.toList ++ (sepKey, ()) :: rightNode.toList ++
        BTreeZipper.rightToList ((f :: rest).map BTreeZipPtrFrame.toPure) =
      insertListSorted StrictOrder.bv16 t.toList key ())
    (hpost : btreeInsertU16Post allocOps mapPtr (.root h t) key b0 0#64 ⊢ post [.int .w64 0#64])
    (hNext : ∀ (f' : BTreeZipPtrFrame (BitVec 16) Unit) (rest' : List (BTreeZipPtrFrame (BitVec 16) Unit))
        (rightIntPtr : BitVec 64) (newMedKey : BitVec 16)
        (leftInt rightInt : BTreeNode (BitVec 16) Unit) (bNext : B),
      rest = f' :: rest' →
      BTreeAllocReach allocOps.allocStep b0 bNext →
      BTreeCanAllocInternals allocOps.canAlloc allocOps.allocStep ((f' :: rest').length + 1) bNext →
      (childH + 1) + (f' :: rest').length = h →
      BTreeZipper.LenWf ((f' :: rest').map BTreeZipPtrFrame.toPure) →
      BTreeZipper.HeightWf (childH + 1) ((f' :: rest').map BTreeZipPtrFrame.toPure) →
      BTreeLenWf false leftInt → BTreeLenWf false rightInt →
      BTreeHeightWf (childH + 1) leftInt → BTreeHeightWf (childH + 1) rightInt →
      BTreeZipper.leftToList ((f' :: rest').map BTreeZipPtrFrame.toPure) ++
        leftInt.toList ++ (newMedKey, ()) :: rightInt.toList ++
        BTreeZipper.rightToList ((f' :: rest').map BTreeZipPtrFrame.toPure) =
        insertListSorted StrictOrder.bv16 t.toList key () →
      (ins16StackWithH ab h ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       allocOps.pool bNext ∗
       RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         rootPtr 0#64 none f.nodePtr (f' :: rest') ∗
       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         f.nodePtr f'.nodePtr (some f'.holeIdx) leftInt ∗
       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         rightIntPtr 0#64 none rightInt) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 33
        [.int .w64 mapPtr, .int .w64 rootPtr, .int .w64 (ab 0 + 48#64),
         .int .w64 f'.nodePtr, .int .w64 f.nodePtr, .int .w64 rightIntPtr,
         .int .w64 (BitVec.ofNat 64 (childH + 1)), .int .w64 (BitVec.zeroExtend 64 newMedKey)]) :
    (ins16StackWithH ab h ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     allocOps.pool bCur ∗
     RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
       rootPtr 0#64 none leftPtr (f :: rest) ∗
     RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
       leftPtr f.nodePtr (some f.holeIdx) leftNode ∗
     RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
       rightPtr 0#64 none rightNode) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 33
        [.int .w64 mapPtr, .int .w64 rootPtr, .int .w64 (ab 0 + 48#64),
         .int .w64 f.nodePtr, .int .w64 leftPtr, .int .w64 rightPtr,
         .int .w64 (BitVec.ofNat 64 childH), .int .w64 (BitVec.zeroExtend 64 sepKey)] := by
  let parPtr := f.nodePtr
  let idx := f.holeIdx
  let parLen := f.leftEntries.length + f.rightEntries.length
  let es := f.leftEntries ++ f.rightEntries
  let cps := f.leftChildPtrs ++ leftPtr :: f.rightChildPtrs
  let cs := f.leftChildren ++ leftNode :: f.rightChildren
  have hFOpen := rustBTreeZipFrameAt_u16_eq allocOps.block
    (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leftPtr f
  have hFData := btreeNodeDataAt_u16_eq parPtr
    (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) es
  simp only [RustBTreeZipperAt]
  ipm enter as [hstack, [hm0, [hm8, [hm16, [hpool, [[hframe, hzipRest], [hlNode, hrNode]]]]]]]
  ipm have [pure hfMeta, [hpBlk, [hpData, [hpEdges, [hpETail, [hLCh, hRCh]]]]]] consuming hframe by
    Entails.of_eq hFOpen
  rcases hfMeta with ⟨hlpLen, hlcLen, hrpLen, hrcLen, hp136⟩
  ipm have [pure hpWf, [[hpPar, [hpPidx, [hpLen, hpPad]]], [hpKeys, hpKTail]]] consuming hpData by
    Entails.of_eq hFData
  rcases hpWf with ⟨hpNe, hpAl, hp40, hEsLeCap⟩
  ipm have [hlPar, [hlPidx, hlWand]] consuming hlNode by
    rustBTreeNodeAt_u16_focus_hdr allocOps.block leftPtr parPtr (some idx) leftNode
  ipm exit
  have hEsLen : es.length = parLen := by simp [es, parLen]
  have hIdxEq : idx = f.leftEntries.length := rfl
  have hParLe11 : parLen ≤ 11 := by simpa [es, parLen, BTREE_CAPACITY, BTREE_B] using hEsLeCap
  have hIdxLe : idx ≤ parLen := by omega
  -- Step `blk 33`: reads `parLen = [parPtr + 10]` and `idx = [leftPtr + 8]`, branches on `parLen < 11`
  dsimp only
  rw [hEsLen]
  prog_steps_block
  -- Close `leftNode` header back into `RustBTreeNodeAt`
  have hCloseL :
      (ptsToU64 leftPtr .full parPtr ∗ ptsToU16 (leftPtr + 8#64) .full (BitVec.ofNat 16 idx) ∗
       ((ptsToU64 leftPtr .full parPtr ∗ ptsToU16 (leftPtr + 8#64) .full (BitVec.ofNat 16 idx)) -∗
         RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) leftPtr parPtr (some idx) leftNode)) ⊢
      RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) leftPtr parPtr (some idx) leftNode := by
    exact Entails.trans (by sep_perm : _ ⊢
      ((ptsToU64 leftPtr .full parPtr ∗ ptsToU16 (leftPtr + 8#64) .full (BitVec.ofNat 16 idx)) -∗
        RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) leftPtr parPtr (some idx) leftNode) ∗
      (ptsToU64 leftPtr .full parPtr ∗ ptsToU16 (leftPtr + 8#64) .full (BitVec.ofNat 16 idx)))
      (sepImp_elim Entails.rfl)
  have hParZext64 : BitVec.zeroExtend 64 (BitVec.ofNat 16 parLen) = BitVec.ofNat 64 parLen :=
    bv16_zext64_ofNat parLen (by omega)
  have hIdxZext64 : BitVec.zeroExtend 64 (BitVec.ofNat 16 idx) = BitVec.ofNat 64 idx :=
    bv16_zext64_ofNat idx (by omega)
  have hParZext32 : BitVec.zeroExtend 32 (BitVec.ofNat 16 parLen) = BitVec.ofNat 32 parLen :=
    bv16_zext32_ofNat parLen (by omega)
  have hIdxZext32 : BitVec.zeroExtend 32 (BitVec.ofNat 16 idx) = BitVec.ofNat 32 idx :=
    bv16_zext32_ofNat idx (by omega)
  by_cases hParLt : parLen < 11
  · -- Non-full parent (`parLen < 11`): branch to `blk 59` (`internal_insert_nonfull_wp`)
    have hUlt : BitVec.ult (BitVec.zeroExtend 32 (BitVec.ofNat 16 parLen)) 11#32 = true := by
      rw [hParZext32]; simp [BitVec.ult]; omega
    rw [hUlt]; simp only [↓reduceIte, hParZext64, hIdxZext64]
    have hRepackF :
        (allocOps.block parPtr 136 ∗
         ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗
         (match zipHoleParentIdx none rest with
          | none => ptsToUninit (parPtr + 8#64) 2
          | some i => ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
         ptsToU16 (parPtr + 10#64) .full (BitVec.ofNat 16 parLen) ∗
         ptsToUninit (parPtr + 34#64) 6 ∗
         ptsTo (parPtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) ∗
         ptsToUninit (parPtr + BitVec.ofNat 64 (12 + 2 * parLen)) (2 * (BTREE_CAPACITY - parLen)) ∗
         ptsTo (parPtr + 40#64) .full (usizeListBytes cps) ∗
         ptsToUninit (parPtr + BitVec.ofNat 64 (40 + 8 * cps.length)) (8 * (BTREE_MAX_EDGES - cps.length)) ∗
         RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0 f.leftChildPtrs f.leftChildren ∗
         RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr (idx + 1) f.rightChildPtrs f.rightChildren) ⊢
        RustBTreeZipFrameAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
          (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leftPtr f := by
      rw [hFOpen, hFData, hEsLen]
      refine pure_sepConj_intro_left ⟨hlpLen, hlcLen, hrpLen, hrcLen, hp136⟩ ?_
      refine Entails.trans (by cases zipHoleParentIdx none rest <;> dsimp only <;> sep_perm : _ ⊢
          allocOps.block parPtr 136 ∗
          (((ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗
             (match zipHoleParentIdx none rest with
              | none => ptsToUninit (parPtr + 8#64) 2
              | some i => ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
             ptsToU16 (parPtr + 10#64) .full (BitVec.ofNat 16 parLen) ∗
             ptsToUninit (parPtr + 34#64) 6) ∗
            ptsTo (parPtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) ∗
            ptsToUninit (parPtr + BitVec.ofNat 64 (12 + 2 * parLen)) (2 * (BTREE_CAPACITY - parLen))) ∗
           ptsTo (parPtr + 40#64) .full (usizeListBytes cps) ∗
           ptsToUninit (parPtr + BitVec.ofNat 64 (40 + 8 * cps.length)) (8 * (BTREE_MAX_EDGES - cps.length)) ∗
           RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0 f.leftChildPtrs f.leftChildren ∗
           RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr (idx + 1) f.rightChildPtrs f.rightChildren)) ?_
      exact sepConj_mono_right _ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨hpNe, hpAl, hp40, by rw [← hEsLen]; exact hEsLeCap⟩ Entails.rfl))
    refine Entails.trans ?_ (internal_insert_nonfull_wp allocOps cfg ab post mapPtr rootPtr leftPtr rightPtr
      h childH t key sepKey leftNode rightNode f rest b0 bCur hmap hinv hAbsent hReach hHeightEq
      hZipLen hZipH (by simpa [BTREE_CAPACITY, BTREE_B, parLen] using hParLt)
      hLLen hRLen hLH hRH hToList hpost)
    refine Entails.trans (Q :=
        (ptsToU64 leftPtr .full parPtr ∗ ptsToU16 (leftPtr + 8#64) .full (BitVec.ofNat 16 idx) ∗
         ((ptsToU64 leftPtr .full parPtr ∗ ptsToU16 (leftPtr + 8#64) .full (BitVec.ofNat 16 idx)) -∗
           RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) leftPtr parPtr (some idx) leftNode)) ∗
        (allocOps.block parPtr 136 ∗
         ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗
         (match zipHoleParentIdx none rest with
          | none => ptsToUninit (parPtr + 8#64) 2
          | some i => ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
         ptsToU16 (parPtr + 10#64) .full (BitVec.ofNat 16 parLen) ∗
         ptsToUninit (parPtr + 34#64) 6 ∗
         ptsTo (parPtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) ∗
         ptsToUninit (parPtr + BitVec.ofNat 64 (12 + 2 * parLen)) (2 * (BTREE_CAPACITY - parLen)) ∗
         ptsTo (parPtr + 40#64) .full (usizeListBytes cps) ∗
         ptsToUninit (parPtr + BitVec.ofNat 64 (40 + 8 * cps.length)) (8 * (BTREE_MAX_EDGES - cps.length)) ∗
         RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0 f.leftChildPtrs f.leftChildren ∗
         RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr (idx + 1) f.rightChildPtrs f.rightChildren) ∗ _)
      (by cases zipHoleParentIdx none rest <;> dsimp only <;> sep_perm) ?_
    exact Entails.trans (sepConj_mono hCloseL (sepConj_mono_left _ hRepackF)) (by sep_perm)
  · -- Full parent (`parLen = 11`): falls through to `blk 34..41`
    have hPar11 : parLen = 11 := by omega
    have hUlt : BitVec.ult (BitVec.zeroExtend 32 (BitVec.ofNat 16 parLen)) 11#32 = false := by
      rw [hParZext32, hPar11]; decide
    rw [hUlt]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hParZext64, hIdxZext64, hPar11]
    -- Close `leftNode` header and unpack `ins16StackWithH`
    have h28 : ab 0 + 48#64 + 0xffffffffffffffec#64 = ab 0 + 28#64 := by rw [BitVec.add_assoc]; rfl
    have h32 : ab 0 + 48#64 + 0xfffffffffffffff0#64 = ab 0 + 32#64 := by rw [BitVec.add_assoc]; rfl
    have h36 : ab 0 + 48#64 + 0xfffffffffffffff4#64 = ab 0 + 36#64 := by rw [BitVec.add_assoc]; rfl
    have h40 : ab 0 + 48#64 + 0xfffffffffffffff8#64 = ab 0 + 40#64 := by rw [BitVec.add_assoc]; rfl
    have hUnpack :
        (ins16StackWithH ab h ∗
         (ptsToU64 leftPtr .full parPtr ∗ ptsToU16 (leftPtr + 8#64) .full (BitVec.ofNat 16 idx) ∗
          ((ptsToU64 leftPtr .full parPtr ∗ ptsToU16 (leftPtr + 8#64) .full (BitVec.ofNat 16 idx)) -∗
            RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) leftPtr parPtr (some idx) leftNode))) ⊢
        ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗
          (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 h) ∗
           ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗
           ptsToUninit (ab 0 + 48#64 + 0xffffffffffffffec#64) 4 ∗
           ptsToUninit (ab 0 + 48#64 + 0xfffffffffffffff0#64) 4 ∗
           ptsToUninit (ab 0 + 48#64 + 0xfffffffffffffff4#64) 4 ∗
           ptsToUninit (ab 0 + 48#64 + 0xfffffffffffffff8#64) 8 ∗
           RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) leftPtr parPtr (some idx) leftNode) := by
      unfold ins16StackWithH
      rw [h28, h32, h36, h40]
      refine Entails.trans (sepConj_mono_right _ hCloseL) ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ _) ?_
      exact pure_sepConj_elim_left fun hnw => pure_sepConj_intro_left hnw (by sep_perm)
    refine Entails.trans (Q :=
        (ins16StackWithH ab h ∗
         (ptsToU64 leftPtr .full parPtr ∗ ptsToU16 (leftPtr + 8#64) .full (BitVec.ofNat 16 idx) ∗
          ((ptsToU64 leftPtr .full parPtr ∗ ptsToU16 (leftPtr + 8#64) .full (BitVec.ofNat 16 idx)) -∗
            RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) leftPtr parPtr (some idx) leftNode))) ∗ _)
      (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ hUnpack) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hAbNw => ?_
    -- Combine `f.leftChildren ++ leftNode :: f.rightChildren` into a single `RustBTreeChildrenAt`
    have hAllCh :
        (RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0 f.leftChildPtrs f.leftChildren ∗
         RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) leftPtr parPtr (some idx) leftNode ∗
         RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr (idx + 1) f.rightChildPtrs f.rightChildren) =
        RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0 cps cs := by
      have hApp := rustBTreeChildrenAt_append allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
        parPtr 0 f.leftChildPtrs (leftPtr :: f.rightChildPtrs) f.leftChildren (leftNode :: f.rightChildren) hlpLen
      rw [Nat.zero_add, hlpLen, hlcLen, ← hIdxEq, rustBTreeChildrenAt_cons] at hApp
      rw [← hApp]
    have hCpsLen12 : cps.length = 12 := by simp [cps, hlpLen, hlcLen, hrpLen, hrcLen]; omega
    have hCsLen12 : cs.length = 12 := by simp [cs, hlcLen, hrcLen]; omega
    -- Split parameters `(goRight, splitIdx, newIdx) = rustSplitParams idx`
    let goRight := (rustSplitParams idx).1
    let splitIdx := (rustSplitParams idx).2.1
    let newIdx := (rustSplitParams idx).2.2
    have hParamsBounds :
        (4 ≤ splitIdx ∧ splitIdx ≤ 6) ∧
        (if goRight then newIdx ≤ 10 - splitIdx else newIdx ≤ splitIdx) := by
      dsimp only [goRight, splitIdx, newIdx, rustSplitParams]
      by_cases h1 : idx < 5
      · simp [h1]; omega
      · by_cases h2 : idx = 5
        · simp [h2]
        · by_cases h3 : idx = 6
          · simp [h3]
          · simp [h1, h2, h3]; omega
    rcases hParamsBounds with ⟨⟨hSpGe4, hSpLe6⟩, hNewLe⟩
    let rLen := 10 - splitIdx
    let lRawE := es.take splitIdx
    let rRawE := es.drop (splitIdx + 1)
    let lRawCps := cps.take (splitIdx + 1)
    let rRawCps := cps.drop (splitIdx + 1)
    let lRawCs := cs.take (splitIdx + 1)
    let rRawCs := cs.drop (splitIdx + 1)
    let newMed : BitVec 16 × Unit := es[splitIdx]'(by rw [hEsLen, hPar11]; omega)
    let newMedKey : BitVec 16 := newMed.1
    -- Unified `blk 42` continuation (alloc right internal node, memcpy keys & edges, fixup, insert, `blk 32`)
    have hBlk42 :
        (ptsToUninit (ab 0) 8 ∗
         ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 h) ∗
         ptsToUninit (ab 0 + 16#64) 8 ∗
         ptsToUninit (ab 0 + 24#64) 4 ∗
         ptsToUninit (ab 0 + 28#64) 4 ∗
         ptsTo (ab 0 + 32#64) .full (Arm64.leBytes32 (if goRight then 1#32 else 0#32)) ∗
         ptsTo (ab 0 + 36#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 sepKey)) ∗
         ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 rightPtr) ∗
         ptsToU64 mapPtr .full rootPtr ∗
         ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
         ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
         allocOps.pool bCur ∗
         RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
           rootPtr 0#64 none parPtr rest ∗
         allocOps.block parPtr 136 ∗
         ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗
         (match zipHoleParentIdx none rest with
          | none => ptsToUninit (parPtr + 8#64) 2
          | some i => ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
         ptsToU16 (parPtr + 10#64) .full 11#16 ∗
         ptsToUninit (parPtr + 34#64) 6 ∗
         ptsTo (parPtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) ∗
         ptsToUninit (parPtr + BitVec.ofNat 64 (12 + 2 * 11)) 0 ∗
         ptsTo (parPtr + 40#64) .full (usizeListBytes cps) ∗
         ptsToUninit (parPtr + BitVec.ofNat 64 136) 0 ∗
         RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0 cps cs ∗
         RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightPtr 0#64 none rightNode) ⊢
        (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 42
          [.int .w64 mapPtr, .int .w64 rootPtr, .int .w64 (ab 0 + 48#64), .int .w64 parPtr,
           .int .w64 (BitVec.ofNat 64 childH), .int .w64 11#64,
           .int .w64 (BitVec.ofNat 64 newIdx), .int .w64 (BitVec.ofNat 64 splitIdx)] := by
      have hCan136 : allocOps.canAlloc bCur 136 := hCanInt.1
      -- `blk 42`: `no_alloc_shim`, `alloc(136, 8) -> rightIntPtr`
      prog_steps_block
      prog_ext_call! (ins16Ext_noAllocShim allocOps) => _
      prog_steps_block
      prog_ext_call! (ins16Ext_alloc allocOps bCur 136 hCan136) => rightIntPtr
      dsimp only [CallSpec.a64, List.map, AbiVal.as64]
      ipm enter as [⟨bNext, [pure hval, [hrBlk, [hru136, hpoolNext]]]⟩,
        [_, [hs0, [hs8, [hs16, [hs24, [hs28, [hs32, [hs36, [hs40,
         [hm0, [hm8, [hm16, [hzipRest, [hpBlk, [hpPar, [hpPidx, [hpLen, [hpPad,
          [hpKeys, [hpKTail, [hpEdges, [hpETail, [hpCh, hrNode]]]]]]]]]]]]]]]]]]]]]]]]
      rcases hval with ⟨hvalid, hStep136⟩
      have ⟨hrNe, hrAl, _, hr136⟩ := allocOps.validAlloc_basic rightIntPtr 136 hvalid
      have hCanRest : BTreeCanAllocInternals allocOps.canAlloc allocOps.allocStep (rest.length + 1) bNext :=
        hCanInt.2 bNext hStep136
      have hReachNext : BTreeAllocReach allocOps.allocStep b0 bNext :=
        hReach.trans (BTreeAllocReach.single hStep136)
      -- Split fresh 136B `rightIntPtr`
      have hrSplit136 : ptsToUninit rightIntPtr 136 =
          (ptsToUninit rightIntPtr 8 ∗ ptsToUninit (rightIntPtr + 8#64) 2 ∗
           ptsToUninit (rightIntPtr + 10#64) 2 ∗
           ptsToUninit (rightIntPtr + 12#64) (2 * rLen) ∗
           ptsToUninit (rightIntPtr + BitVec.ofNat 64 (12 + 2 * rLen)) (2 * (BTREE_CAPACITY - rLen)) ∗
           ptsToUninit (rightIntPtr + 34#64) 6 ∗
           ptsToUninit (rightIntPtr + 40#64) (8 * (rLen + 1)) ∗
           ptsToUninit (rightIntPtr + BitVec.ofNat 64 (40 + 8 * (rLen + 1))) (8 * (BTREE_MAX_EDGES - (rLen + 1)))) := by
        have h1 := ptsToUninit_136_split_u16Internal rightIntPtr
        have hK := ptsToUninit_split (rightIntPtr + 12#64) (2 * rLen) (2 * (BTREE_CAPACITY - rLen))
          (by simp [rLen, BTREE_CAPACITY, BTREE_B]; omega)
        have hE := ptsToUninit_split (rightIntPtr + 40#64) (8 * (rLen + 1)) (8 * (BTREE_MAX_EDGES - (rLen + 1)))
          (by simp [rLen, BTREE_MAX_EDGES, BTREE_B]; omega)
        have hAK : (rightIntPtr + 12#64) + BitVec.ofNat 64 (2 * rLen) =
            rightIntPtr + BitVec.ofNat 64 (12 + 2 * rLen) := by
          rw [BitVec.add_assoc]; apply congrArg (rightIntPtr + ·); apply BitVec.eq_of_toNat_eq; simp
        have hAE : (rightIntPtr + 40#64) + BitVec.ofNat 64 (8 * (rLen + 1)) =
            rightIntPtr + BitVec.ofNat 64 (40 + 8 * (rLen + 1)) := by
          rw [BitVec.add_assoc]; apply congrArg (rightIntPtr + ·); apply BitVec.eq_of_toNat_eq; simp
        have hKN : 2 * rLen + 2 * (BTREE_CAPACITY - rLen) = 22 := by simp [rLen, BTREE_CAPACITY, BTREE_B]; omega
        have hEN : 8 * (rLen + 1) + 8 * (BTREE_MAX_EDGES - (rLen + 1)) = 96 := by
          simp [rLen, BTREE_MAX_EDGES, BTREE_B]; omega
        rw [hKN, hAK] at hK; rw [hEN, hAE] at hE; rw [h1, hK, hE]
        apply Entails.antisymm <;> sep_perm
      ipm have [hrParU, [hrPidxU, [hrLenU, [hrKeysU, [hrKTailU, [hrPadU, [hrEdgesU, hrETailU]]]]]]] consuming hru136 by
        Entails.of_eq hrSplit136
      -- Split `hpKeys` at `splitIdx` -> `(lRawE, newMedKey, rRawE)`
      have hSpLt : splitIdx < (es.map Prod.fst).length := by simp [hEsLen, hPar11]; omega
      have hKsSplit := ptsTo_u16ListBytes_split (parPtr + 12#64) (es.map Prod.fst) splitIdx hSpLt
        (by simp [hEsLen, hPar11])
      have hGetMed : (es.map Prod.fst)[splitIdx]'hSpLt = newMedKey := by simp [newMedKey, newMed]
      have hMedAddr : parPtr + 12#64 + BitVec.ofNat 64 (2 * splitIdx) =
          parPtr + (BitVec.ofNat 64 splitIdx <<< 1) + 12#64 := by
        rw [BitVec.add_assoc, BitVec.add_assoc]; apply congrArg (parPtr + ·)
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega
      have hSufKAddr : parPtr + 12#64 + BitVec.ofNat 64 (2 * (splitIdx + 1)) =
          parPtr + (BitVec.ofNat 64 splitIdx <<< 1) + 14#64 := by
        rw [BitVec.add_assoc, BitVec.add_assoc]; apply congrArg (parPtr + ·)
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega
      rw [hGetMed, hMedAddr, hSufKAddr, ← List.map_take, ← List.map_drop] at hKsSplit
      ipm have [hpKsPre, [hpMed, hpKsSuf]] consuming hpKeys by Entails.of_eq hKsSplit
      -- Split `hpEdges` and `hpCh` at `splitIdx + 1` -> `(lRawCps, rRawCps)` and `(lRawCs, rRawCs)`
      have hEdSplit := ptsTo_usizeListBytes_split_at (parPtr + 40#64) cps (splitIdx + 1)
        (by omega) (by omega)
      have hSufEAddr : (parPtr + 40#64) + BitVec.ofNat 64 (8 * (splitIdx + 1)) =
          parPtr + (BitVec.ofNat 64 splitIdx <<< 3) + 48#64 := by
        rw [BitVec.add_assoc, BitVec.add_assoc]; apply congrArg (parPtr + ·)
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega
      rw [hSufEAddr] at hEdSplit
      ipm have [hpEdPre, hpEdSuf] consuming hpEdges by Entails.of_eq hEdSplit
      have hChSplit :
          RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0 cps cs =
          (RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0 lRawCps lRawCs ∗
           RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr (splitIdx + 1) rRawCps rRawCs) := by
        have hApp := rustBTreeChildrenAt_append allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
          parPtr 0 lRawCps rRawCps lRawCs rRawCs (by simp [lRawCps, lRawCs, hCpsLen12, hCsLen12])
        rw [List.take_append_drop, List.take_append_drop, Nat.zero_add,
          show lRawCps.length = splitIdx + 1 by simp [lRawCps, hCpsLen12]; omega] at hApp
        exact hApp
      ipm have [hpChPre, hpChSuf] consuming hpCh by Entails.of_eq hChSplit
      ipm exit
      -- Clear cyclic split equalities BEFORE `prog_ext_call!`
      clear hrSplit136 hKsSplit hEdSplit hChSplit hAllCh hFOpen hFData hUnpack hCloseL
      -- Step `blk 42` past `cbz rightIntPtr` and `cmp rLen, 12`
      have hrNz : (rightIntPtr == 0#64) = false := beq_eq_false_iff_ne.mpr hrNe
      rw [← h28]
      prog_steps_block
      rw [hrNz]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hRLenBv : (11#64 : BitVec 64) + ~~~(BitVec.ofNat 64 splitIdx) = BitVec.ofNat 64 rLen :=
        bv64_add_not_small splitIdx (by omega)
      have hRLenLt12 : BitVec.ule 12#64 (BitVec.ofNat 64 rLen) = false := by
        simp [BitVec.ule, rLen]; omega
      rw [hRLenBv, hRLenLt12]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- Step `blk 43..44` up to `memcpy` keys (`rRawE`)
      prog_steps_block
      have hRKeysBytesLen : (u16ListBytes ((es.drop (splitIdx + 1)).map Prod.fst)).length = 2 * rLen := by
        rw [u16ListBytes_length, List.length_map]; simp [hEsLen, hPar11, rLen]
      have hU12 : ptsToUninit (rightIntPtr + 12#64) (2 * rLen) =
          ptsToUninit (rightIntPtr + 12#64) (u16ListBytes ((es.drop (splitIdx + 1)).map Prod.fst)).length := by
        rw [hRKeysBytesLen]
      let kArgs : List AbiVal := List.map AbiVal.gpr
        [rightIntPtr + 12#64, parPtr + (BitVec.ofNat 64 splitIdx <<< 1) + 14#64, BitVec.ofNat 64 rLen <<< 1]
      have hMemcpyKPure :
          CallSpec.a64 kArgs 0 = rightIntPtr + 12#64 ∧
          CallSpec.a64 kArgs 1 = parPtr + (BitVec.ofNat 64 splitIdx <<< 1) + 14#64 ∧
          (u16ListBytes ((es.drop (splitIdx + 1)).map Prod.fst)).length = (CallSpec.a64 kArgs 2).toNat ∧
          (rightIntPtr + 12#64).toNat + (u16ListBytes ((es.drop (splitIdx + 1)).map Prod.fst)).length ≤ 2 ^ 64 ∧
          (parPtr + (BitVec.ofNat 64 splitIdx <<< 1) + 14#64).toNat +
            (u16ListBytes ((es.drop (splitIdx + 1)).map Prod.fst)).length ≤ 2 ^ 64 := by
        simp only [kArgs, CallSpec.a64, List.map, AbiVal.as64, hRKeysBytesLen]
        refine ⟨trivial, trivial, ?_, ?_, ?_⟩
        · simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp [rLen]; omega
        · have hA : (rightIntPtr + 12#64).toNat = rightIntPtr.toNat + 12 := by
            simp [BitVec.toNat_add, W.bits]; omega
          omega
        · have hA : (parPtr + (BitVec.ofNat 64 splitIdx <<< 1) + 14#64).toNat =
              parPtr.toNat + 2 * splitIdx + 14 := by
            simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
            simp; omega
          omega
      rw [hU12]; clear hU12 hRKeysBytesLen hrNz hRLenBv hRLenLt12 hGetMed hParZext64 hIdxZext64 hParZext32 hIdxZext32 hUlt
      refine Entails.trans (pure_sepConj_intro_left hMemcpyKPure Entails.rfl) ?_
      dsimp only [kArgs]
      prog_ext_call! (ins16Ext_memcpy allocOps (rightIntPtr + 12#64)
        (parPtr + (BitVec.ofNat 64 splitIdx <<< 1) + 14#64) (u16ListBytes ((es.drop (splitIdx + 1)).map Prod.fst))) => _
      -- Step `blk 44` (`11 == 11`, stores `par.len = splitIdx`) -> `blk 45` (`childH + 1` to `[ab 0 + 16]`, `memcpy` edges)
      prog_steps_block
      prog_steps_block
      have hREdgesBytesLen : (usizeListBytes (cps.drop (splitIdx + 1))).length = 8 * (rLen + 1) := by
        rw [usizeListBytes_length]; simp [hCpsLen12, rLen]; omega
      have hU40 : ptsToUninit (rightIntPtr + 40#64) (8 * (rLen + 1)) =
          ptsToUninit (rightIntPtr + 40#64) (usizeListBytes (cps.drop (splitIdx + 1))).length := by
        rw [hREdgesBytesLen]
      let eArgs : List AbiVal := List.map AbiVal.gpr
        [rightIntPtr + 40#64, parPtr + (BitVec.ofNat 64 splitIdx <<< 3) + 48#64, (11#64 - BitVec.ofNat 64 splitIdx) <<< 3]
      have hMemcpyEPure :
          CallSpec.a64 eArgs 0 = rightIntPtr + 40#64 ∧
          CallSpec.a64 eArgs 1 = parPtr + (BitVec.ofNat 64 splitIdx <<< 3) + 48#64 ∧
          (usizeListBytes (cps.drop (splitIdx + 1))).length = (CallSpec.a64 eArgs 2).toNat ∧
          (rightIntPtr + 40#64).toNat + (usizeListBytes (cps.drop (splitIdx + 1))).length ≤ 2 ^ 64 ∧
          (parPtr + (BitVec.ofNat 64 splitIdx <<< 3) + 48#64).toNat +
            (usizeListBytes (cps.drop (splitIdx + 1))).length ≤ 2 ^ 64 := by
        simp only [eArgs, CallSpec.a64, List.map, AbiVal.as64, hREdgesBytesLen]
        refine ⟨trivial, trivial, ?_, ?_, ?_⟩
        · simp only [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
          simp [rLen]; omega
        · have hA : (rightIntPtr + 40#64).toNat = rightIntPtr.toNat + 40 := by
            simp [BitVec.toNat_add, W.bits]; omega
          omega
        · have hPar136 : parPtr.toNat + 136 ≤ 2 ^ 64 := hp136
          have hA : (parPtr + (BitVec.ofNat 64 splitIdx <<< 3) + 48#64).toNat =
              parPtr.toNat + 8 * splitIdx + 48 := by
            simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
            simp; omega
          omega
      rw [hU40]; clear hU40 hREdgesBytesLen hMemcpyKPure
      refine Entails.trans (pure_sepConj_intro_left hMemcpyEPure Entails.rfl) ?_
      dsimp only [eArgs]
      prog_ext_call! (ins16Ext_memcpy allocOps (rightIntPtr + 40#64)
        (parPtr + (BitVec.ofNat 64 splitIdx <<< 3) + 48#64) (usizeListBytes (cps.drop (splitIdx + 1)))) => _
      clear hMemcpyEPure
      -- Pure post-split facts from `ascend_split_pure`
      have hPureAsc := ascend_split_pure f rest childH leftNode rightNode sepKey
        ⟨hlcLen, hrcLen⟩ hPar11 hZipH hZipLen hLLen hRLen hLH hRH
      dsimp only at hPureAsc
      -- Step end of `blk 45` -> `blk 46`
      prog_steps_block
      -- Reclaim `parPtr`'s moved keys & edges and open `rRawCs` headers before `blk 46`
      have hReclaimParK :
          (ptsToU16 (parPtr + (BitVec.ofNat 64 splitIdx <<< 1) + 12#64) .full newMedKey ∗
           ptsTo (parPtr + (BitVec.ofNat 64 splitIdx <<< 1) + 14#64) .full (u16ListBytes (rRawE.map Prod.fst)) ∗
           ptsToUninit (parPtr + BitVec.ofNat 64 (12 + 2 * 11)) 0) ⊢
          |==> ptsToUninit (parPtr + BitVec.ofNat 64 (12 + 2 * splitIdx)) (2 * (BTREE_CAPACITY - splitIdx)) := by
        rw [← hMedAddr, ← hSufKAddr]
        exact u16_med_suf_to_uninit parPtr splitIdx newMedKey (rRawE.map Prod.fst)
          (by omega) (by simp [rRawE, hEsLen, hPar11])
      have hReclaimParE :
          (ptsTo (parPtr + (BitVec.ofNat 64 splitIdx <<< 3) + 48#64) .full (usizeListBytes rRawCps) ∗
           ptsToUninit (parPtr + BitVec.ofNat 64 136) 0) ⊢
          |==> ptsToUninit (parPtr + BitVec.ofNat 64 (40 + 8 * (splitIdx + 1))) (8 * (BTREE_MAX_EDGES - (splitIdx + 1))) := by
        rw [← hSufEAddr, BitVec.add_assoc,
          show (40#64 : BitVec 64) + BitVec.ofNat 64 (8 * (splitIdx + 1)) =
            BitVec.ofNat 64 (40 + 8 * (splitIdx + 1)) by apply BitVec.eq_of_toNat_eq; simp]
        exact usize_drop_to_uninit parPtr splitIdx rRawCps (by simp [rRawCps, hCpsLen12])
      have hOpenRightCh :
          RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr (splitIdx + 1) rRawCps rRawCs ⊢
          |==> RustBTreeChildrenOpenedHdr allocOps.block rRawCps rRawCs :=
        Entails.trans
          (rustBTreeChildrenAt_to_anyHdr allocOps.block parPtr (splitIdx + 1) rRawCps rRawCs
            (by simp [rRawCps, rRawCs, hCpsLen12, hCsLen12]))
          (rustBTreeChildrenAnyHdr_open_all allocOps.block rRawCps rRawCs)
      -- Shared `blk 32` continuation once `leftInt` (`parPtr`) and `rightInt` (`rightIntPtr`) are packed
      have hBlk32 :
          ∀ (leftInt rightInt : BTreeNode (BitVec 16) Unit),
            leftInt.toList ++ (newMedKey, ()) :: rightInt.toList =
              f.toPure.leftToList ++ leftNode.toList ++ (sepKey, ()) :: rightNode.toList ++ f.toPure.rightToList →
            BTreeLenWf false leftInt → BTreeLenWf false rightInt →
            BTreeHeightWf (childH + 1) leftInt → BTreeHeightWf (childH + 1) rightInt →
            (ptsToUninit (ab 0) 8 ∗
             ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 h) ∗
             ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 childH + 1#64)) ∗
             ptsToUninit (ab 0 + 24#64) 4 ∗
             ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 newMedKey)) ∗
             ptsTo (ab 0 + 32#64) .full (Arm64.leBytes32 (if goRight then 1#32 else 0#32)) ∗
             ptsTo (ab 0 + 36#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 sepKey)) ∗
             ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 rightPtr) ∗
             ptsToU64 mapPtr .full rootPtr ∗
             ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
             ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
             allocOps.pool bNext ∗
             RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
               rootPtr 0#64 none parPtr rest ∗
             RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
               parPtr (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leftInt ∗
             RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
               rightIntPtr 0#64 none rightInt) ⊢
            (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 32
              [.int .w64 mapPtr, .int .w64 rootPtr, .int .w64 (ab 0 + 48#64),
               .int .w64 parPtr, .int .w64 rightIntPtr] := by
        intro leftInt rightInt hSplitToList hLIntLen hRIntLen hLIntH hRIntH
        -- Focus `leftInt` header so `blk 32` can load `[parPtr] = zipHoleParent 0#64 rest`
        ipm enter as [s0, [s8, [s16, [s24, [s28, [s32, [s36, [s40,
          [m0, [m8, [m16, [poolN, [zipR, [lIntN, rIntN]]]]]]]]]]]]]]
        ipm have [lPar, [lPidx, lWand]] consuming lIntN by
          rustBTreeNodeAt_u16_focus_hdr allocOps.block parPtr (zipHoleParent 0#64 rest)
            (zipHoleParentIdx none rest) leftInt
        ipm exit
        rw [← h28]
        prog_steps_block
        rw [h28]
        have hCloseLInt :
            (ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗
             (match zipHoleParentIdx none rest with
              | none => ptsToUninit (parPtr + 8#64) 2
              | some i => ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
             ((ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗
               (match zipHoleParentIdx none rest with
                | none => ptsToUninit (parPtr + 8#64) 2
                | some i => ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 i))) -∗
              RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                parPtr (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leftInt)) ⊢
            RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
              parPtr (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest) leftInt := by
          cases zipHoleParentIdx none rest with
          | none =>
              dsimp only
              exact Entails.trans (by sep_perm : _ ⊢
                ((ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗ ptsToUninit (parPtr + 8#64) 2) -∗ _) ∗
                (ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗ ptsToUninit (parPtr + 8#64) 2))
                (sepImp_elim Entails.rfl)
          | some i =>
              dsimp only
              exact Entails.trans (by sep_perm : _ ⊢
                ((ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗ ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 i)) -∗ _) ∗
                (ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗ ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 i)))
                (sepImp_elim Entails.rfl)
        have hSpillReclaim := ins16Stack_from_ascend_spills ab h (BitVec.ofNat 64 childH + 1#64) rightPtr
          (BitVec.zeroExtend 32 newMedKey) (if goRight then 1#32 else 0#32)
          (BitVec.zeroExtend 32 sepKey) hAbNw
        have hChildH1 : BitVec.ofNat 64 childH + 1#64 = BitVec.ofNat 64 (childH + 1) := by
          apply BitVec.eq_of_toNat_eq; simp
        have hNewMedZext : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 newMedKey) = BitVec.zeroExtend 64 newMedKey := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]
        rw [hChildH1] at hSpillReclaim
        rw [hChildH1, hNewMedZext]
        cases hRest : rest with
        | nil =>
            simp only [hRest, zipHoleParent, zipHoleParentIdx, beq_self_eq_true, ↓reduceIte,
              RustBTreeZipperAt] at hCloseLInt ⊢
            have hChildH1Eq : childH + 1 = h := by simp [hRest] at hHeightEq; omega
            have hToListRoot : leftInt.toList ++ (newMedKey, ()) :: rightInt.toList =
                insertListSorted StrictOrder.bv16 t.toList key () := by
              rw [hSplitToList]
              simpa [hRest, BTreeZipper.leftToList, BTreeZipper.rightToList] using hToList
            refine Entails.trans (Q := ⌜parPtr = rootPtr⌝ ∗ _)
              (by sep_perm) ?_
            refine pure_sepConj_elim_left fun hEqRoot => ?_
            rw [hEqRoot] at hCloseLInt ⊢
            rw [hChildH1Eq] at hLIntH hRIntH ⊢
            refine Entails.trans ?_ (ins16_elim_bupd_mem allocOps cfg ab post 55 _)
            refine Entails.trans (Q :=
                (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 h) ∗
                 ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 h)) ∗
                 ptsToUninit (ab 0 + 24#64) 4 ∗
                 ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 newMedKey)) ∗
                 ptsTo (ab 0 + 32#64) .full (Arm64.leBytes32 (if goRight then 1#32 else 0#32)) ∗
                 ptsTo (ab 0 + 36#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 sepKey)) ∗
                 ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 rightPtr)) ∗
                (ptsToU64 rootPtr .full 0#64 ∗ ptsToUninit (rootPtr + 8#64) 2 ∗
                 ((ptsToU64 rootPtr .full 0#64 ∗ ptsToUninit (rootPtr + 8#64) 2) -∗
                  RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none leftInt)) ∗ _)
              (by rw [← hChildH1Eq]; sep_perm) ?_
            have hSpill' := hSpillReclaim
            rw [hChildH1Eq] at hSpill'
            refine Entails.trans (sepConj_mono hSpill' (sepConj_mono_left _ hCloseLInt)) ?_
            refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
            rw [hChildH1Eq]
            refine Entails.trans (Q := (□ emp ∗ ⌜rootPtr = rootPtr⌝) ∗
                (ins16StackWithH ab h ∗ ptsToU64 mapPtr .full rootPtr ∗
                 ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
                 ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
                 allocOps.pool bNext ∗
                 RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none leftInt ∗
                 RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightIntPtr 0#64 none rightInt))
              (by sep_perm) (Entails.trans (sepConj_elim_right _ _) ?_)
            exact root_split_wp allocOps cfg ab post mapPtr rootPtr rightIntPtr h t key newMedKey
              leftInt rightInt b0 bNext hmap hinv hsizeLt hAbsent hReachNext
              (by simpa [hRest] using hCanRest.1) hToListRoot hLIntLen hRIntLen hLIntH hRIntH hpost
        | cons f' rest' =>
            simp only [hRest, zipHoleParent, zipHoleParentIdx] at hCloseLInt ⊢
            have hToListNext :
                BTreeZipper.leftToList ((f' :: rest').map BTreeZipPtrFrame.toPure) ++
                  leftInt.toList ++ (newMedKey, ()) :: rightInt.toList ++
                  BTreeZipper.rightToList ((f' :: rest').map BTreeZipPtrFrame.toPure) =
                insertListSorted StrictOrder.bv16 t.toList key () := by
              have h1 := congrArg
                (fun xs => BTreeZipper.leftToList ((f' :: rest').map BTreeZipPtrFrame.toPure) ++
                  xs ++ BTreeZipper.rightToList ((f' :: rest').map BTreeZipPtrFrame.toPure))
                hSplitToList
              simp only [List.append_assoc] at h1 ⊢
              rw [h1, ← hToList, hRest]
              simp [BTreeZipper.leftToList, BTreeZipper.rightToList, List.append_assoc]
            refine Entails.trans (Q :=
                RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                  rootPtr 0#64 none parPtr (f' :: rest') ∗ _)
              (by sep_perm) ?_
            refine Entails.trans (sepConj_mono_left _
              (rustBTreeZipperAt_cons_head_ne_zero allocOps.block rootPtr parPtr f' rest')) ?_
            refine Entails.trans (by sep_perm : _ ⊢ ⌜f'.nodePtr ≠ 0#64⌝ ∗ _) ?_
            refine pure_sepConj_elim_left fun hf'Ne0 => ?_
            have hf'Nz : (f'.nodePtr == 0#64) = false := beq_eq_false_iff_ne.mpr hf'Ne0
            simp only [hf'Nz, Bool.false_eq_true, ↓reduceIte]
            refine Entails.trans ?_ (ins16_elim_bupd_mem allocOps cfg ab post 33 _)
            refine Entails.trans (Q :=
                (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 h) ∗
                 ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 (childH + 1))) ∗
                 ptsToUninit (ab 0 + 24#64) 4 ∗
                 ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 newMedKey)) ∗
                 ptsTo (ab 0 + 32#64) .full (Arm64.leBytes32 (if goRight then 1#32 else 0#32)) ∗
                 ptsTo (ab 0 + 36#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 sepKey)) ∗
                 ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 rightPtr)) ∗
                (ptsToU64 parPtr .full f'.nodePtr ∗ ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 f'.holeIdx) ∗
                 ((ptsToU64 parPtr .full f'.nodePtr ∗ ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 f'.holeIdx)) -∗
                  RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
                    parPtr f'.nodePtr (some f'.holeIdx) leftInt)) ∗ _)
              (by sep_perm) ?_
            refine Entails.trans (sepConj_mono hSpillReclaim (sepConj_mono_left _ hCloseLInt)) ?_
            refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
            have hZipLen' : BTreeZipper.LenWf ((f' :: rest').map BTreeZipPtrFrame.toPure) := by
              rw [hRest] at hZipLen; exact hZipLen.2
            have hZipH' : BTreeZipper.HeightWf (childH + 1) ((f' :: rest').map BTreeZipPtrFrame.toPure) := by
              rw [hRest] at hZipH; exact hZipH.2
            exact Entails.trans (by sep_perm)
              (hNext f' rest' rightIntPtr newMedKey leftInt rightInt bNext hRest hReachNext
                (by simpa [hRest] using hCanRest) (by simp only [hRest, List.length_cons] at hHeightEq ⊢; omega)
                hZipLen' hZipH' hLIntLen hRIntLen hLIntH hRIntH hToListNext)
      -- Helper to pack an internal node (`parPtr` or `rightIntPtr`) into `RustBTreeNodeAt`
      have hPackInt : ∀ (p par : BitVec 64) (pIdx? : Option Nat)
          (ies : List (BitVec 16 × Unit)) (icps : List (BitVec 64)) (ics : List (BTreeNode (BitVec 16) Unit)),
          p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + 136 ≤ 2 ^ 64 →
          ies.length ≤ BTREE_CAPACITY → icps.length = ics.length → ics.length = ies.length + 1 →
          (allocOps.block p 136 ∗
           ptsToU64 p .full par ∗
           (match pIdx? with
            | none => ptsToUninit (p + 8#64) 2
            | some i => ptsToU16 (p + 8#64) .full (BitVec.ofNat 16 i)) ∗
           ptsToU16 (p + 10#64) .full (BitVec.ofNat 16 ies.length) ∗
           ptsToUninit (p + 34#64) 6 ∗
           ptsTo (p + 12#64) .full (u16ListBytes (ies.map Prod.fst)) ∗
           ptsToUninit (p + BitVec.ofNat 64 (12 + 2 * ies.length)) (2 * (BTREE_CAPACITY - ies.length)) ∗
           ptsTo (p + 40#64) .full (usizeListBytes icps) ∗
           ptsToUninit (p + BitVec.ofNat 64 (40 + 8 * icps.length)) (8 * (BTREE_MAX_EDGES - icps.length)) ∗
           RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) p 0 icps ics) ⊢
          RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) p par pIdx? (.internal ies ics) := by
        intro p par pIdx? ies icps ics hne hal h136 hle hcpLen hcsLen
        rw [rustBTreeNodeAt_internal_eq]
        refine Entails.trans ?_ (sepExists_intro (fun ps =>
            RustBTreeInternalAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) p par pIdx? ies ps ics) icps)
        rw [rustBTreeInternalAt_u16_eq, btreeNodeDataAt_u16_eq]
        refine pure_sepConj_intro_left ⟨hcpLen, hcsLen, h136⟩ ?_
        refine Entails.trans (by cases pIdx? <;> dsimp only <;> sep_perm : _ ⊢
            allocOps.block p 136 ∗
            (((ptsToU64 p .full par ∗
               (match pIdx? with
                | none => ptsToUninit (p + 8#64) 2
                | some i => ptsToU16 (p + 8#64) .full (BitVec.ofNat 16 i)) ∗
               ptsToU16 (p + 10#64) .full (BitVec.ofNat 16 ies.length) ∗
               ptsToUninit (p + 34#64) 6) ∗
              ptsTo (p + 12#64) .full (u16ListBytes (ies.map Prod.fst)) ∗
              ptsToUninit (p + BitVec.ofNat 64 (12 + 2 * ies.length)) (2 * (BTREE_CAPACITY - ies.length))) ∗
             ptsTo (p + 40#64) .full (usizeListBytes icps) ∗
             ptsToUninit (p + BitVec.ofNat 64 (40 + 8 * icps.length)) (8 * (BTREE_MAX_EDGES - icps.length)) ∗
             RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) p 0 icps ics)) ?_
        exact sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hne, hal, by omega, hle⟩ Entails.rfl))
      -- Now wire `blk 46` (`fixup_split_right_wp`) -> `blk 48` (`internal_split_insert_half_wp`) -> `hBlk32`!
      have hFixStart : rightIntPtr + BitVec.ofNat 64 (40 + 8 * 0) = rightIntPtr + 40#64 := by
        rw [Nat.mul_zero, Nat.add_zero]
      have hRLen16 : BitVec.truncate 16 (BitVec.ofNat 64 rLen) = BitVec.ofNat 16 rLen :=
        bv64_trunc16_ofNat rLen
      have hSp16 : BitVec.truncate 16 (BitVec.ofNat 64 splitIdx) = BitVec.ofNat 16 splitIdx :=
        bv64_trunc16_ofNat splitIdx
      have hLRawELen : lRawE.length = splitIdx := by simp [lRawE, hEsLen, hPar11]; omega
      have hRRawELen : rRawE.length = rLen := by simp [rRawE, hEsLen, hPar11, rLen]
      have hLRawCpsLen : lRawCps.length = splitIdx + 1 := by simp [lRawCps, hCpsLen12]; omega
      have hRRawCpsLen : rRawCps.length = rLen + 1 := by simp [rRawCps, hCpsLen12, rLen]; omega
      have hLRawCsLen : lRawCs.length = splitIdx + 1 := by simp [lRawCs, hCsLen12]; omega
      have hRRawCsLen : rRawCs.length = rLen + 1 := by simp [rRawCs, hCsLen12, rLen]; omega
      let fix46R : SepProp :=
        ptsToUninit (ab 0) 8 ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 h) ∗
        ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 childH + 1#64)) ∗
        ptsToUninit (ab 0 + 24#64) 4 ∗
        ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 newMedKey)) ∗
        ptsTo (ab 0 + 32#64) .full (Arm64.leBytes32 (if goRight then 1#32 else 0#32)) ∗
        ptsTo (ab 0 + 36#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 sepKey)) ∗
        ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 rightPtr) ∗
        ptsToU64 mapPtr .full rootPtr ∗
        ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
        ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
        allocOps.pool bNext ∗
        RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
          rootPtr 0#64 none parPtr rest ∗
        allocOps.block parPtr 136 ∗
        ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗
        (match zipHoleParentIdx none rest with
         | none => ptsToUninit (parPtr + 8#64) 2
         | some i => ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
        ptsToU16 (parPtr + 10#64) .full (BitVec.ofNat 16 splitIdx) ∗
        ptsToUninit (parPtr + 34#64) 6 ∗
        ptsTo (parPtr + 12#64) .full (u16ListBytes (lRawE.map Prod.fst)) ∗
        ptsToUninit (parPtr + BitVec.ofNat 64 (12 + 2 * splitIdx)) (2 * (BTREE_CAPACITY - splitIdx)) ∗
        ptsTo (parPtr + 40#64) .full (usizeListBytes lRawCps) ∗
        ptsToUninit (parPtr + BitVec.ofNat 64 (40 + 8 * (splitIdx + 1))) (8 * (BTREE_MAX_EDGES - (splitIdx + 1))) ∗
        RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0 lRawCps lRawCs ∗
        allocOps.block rightIntPtr 136 ∗
        ptsToU64 rightIntPtr .full 0#64 ∗
        ptsToUninit (rightIntPtr + 8#64) 2 ∗
        ptsToU16 (rightIntPtr + 10#64) .full (BitVec.ofNat 16 rLen) ∗
        ptsToUninit (rightIntPtr + 34#64) 6 ∗
        ptsTo (rightIntPtr + 12#64) .full (u16ListBytes (rRawE.map Prod.fst)) ∗
        ptsToUninit (rightIntPtr + BitVec.ofNat 64 (12 + 2 * rLen)) (2 * (BTREE_CAPACITY - rLen)) ∗
        ptsToUninit (rightIntPtr + BitVec.ofNat 64 (40 + 8 * (rLen + 1))) (8 * (BTREE_MAX_EDGES - (rLen + 1))) ∗
        RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightPtr 0#64 none rightNode
      refine Entails.trans ?_ (ins16_elim_bupd_mem allocOps cfg ab post 46 _)
      refine Entails.trans ?_ (bupd_mono (fixup_split_right_wp allocOps cfg ab post mapPtr rootPtr (ab 0 + 48#64)
        parPtr rightIntPtr rLen newIdx fix46R (by omega) rRawCps rRawCs 0
        (by intro hnil; have := congrArg List.length hnil; simp [hRRawCpsLen] at this)
        (by omega) (by omega) ?_))
      · -- Apply the 3 `|==>` reclaims and match `fixup_split_right_wp`'s precondition
        dsimp only [fix46R, Val.encodeLE]
        rw [h28, hFixStart, hRLen16, hSp16]
        refine Entails.trans (Q :=
            (ptsToU16 (parPtr + (BitVec.ofNat 64 splitIdx <<< 1) + 12#64) .full newMedKey ∗
             ptsTo (parPtr + (BitVec.ofNat 64 splitIdx <<< 1) + 14#64) .full (u16ListBytes (rRawE.map Prod.fst)) ∗
             ptsToUninit (parPtr + BitVec.ofNat 64 (12 + 2 * 11)) 0) ∗
            (ptsTo (parPtr + (BitVec.ofNat 64 splitIdx <<< 3) + 48#64) .full (usizeListBytes rRawCps) ∗
             ptsToUninit (parPtr + BitVec.ofNat 64 136) 0) ∗
            RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr (splitIdx + 1) rRawCps rRawCs ∗
            (ptsTo (rightIntPtr + 40#64) .full (usizeListBytes rRawCps) ∗
             ptsToUninit (ab 0) 8 ∗
             ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 h) ∗
             ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 childH + 1#64)) ∗
             ptsToUninit (ab 0 + 24#64) 4 ∗
             ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 newMedKey)) ∗
             ptsTo (ab 0 + 32#64) .full (Arm64.leBytes32 (if goRight then 1#32 else 0#32)) ∗
             ptsTo (ab 0 + 36#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 sepKey)) ∗
             ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 rightPtr) ∗
             ptsToU64 mapPtr .full rootPtr ∗
             ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
             ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
             allocOps.pool bNext ∗
             RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none parPtr rest ∗
             allocOps.block parPtr 136 ∗
             ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗
             (match zipHoleParentIdx none rest with
              | none => ptsToUninit (parPtr + 8#64) 2
              | some i => ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
             ptsToU16 (parPtr + 10#64) .full (BitVec.ofNat 16 splitIdx) ∗
             ptsToUninit (parPtr + 34#64) 6 ∗
             ptsTo (parPtr + 12#64) .full (u16ListBytes (lRawE.map Prod.fst)) ∗
             ptsTo (parPtr + 40#64) .full (usizeListBytes lRawCps) ∗
             RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0 lRawCps lRawCs ∗
             allocOps.block rightIntPtr 136 ∗
             ptsToU64 rightIntPtr .full 0#64 ∗
             ptsToUninit (rightIntPtr + 8#64) 2 ∗
             ptsToU16 (rightIntPtr + 10#64) .full (BitVec.ofNat 16 rLen) ∗
             ptsToUninit (rightIntPtr + 34#64) 6 ∗
             ptsTo (rightIntPtr + 12#64) .full (u16ListBytes (rRawE.map Prod.fst)) ∗
             ptsToUninit (rightIntPtr + BitVec.ofNat 64 (12 + 2 * rLen)) (2 * (BTREE_CAPACITY - rLen)) ∗
             ptsToUninit (rightIntPtr + BitVec.ofNat 64 (40 + 8 * (rLen + 1))) (8 * (BTREE_MAX_EDGES - (rLen + 1))) ∗
             RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightPtr 0#64 none rightNode))
          (by unfold ptsToU64 ptsToU16; cases zipHoleParentIdx none rest <;> dsimp only <;> sep_perm) ?_
        refine Entails.trans (sepConj_mono hReclaimParK (sepConj_mono hReclaimParE (sepConj_mono_left _ hOpenRightCh))) ?_
        refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) (bupd_sepConj _ _))) ?_
        refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
        unfold ptsToU64 ptsToU16; cases zipHoleParentIdx none rest <;> dsimp only <;> sep_perm
      · -- At `blk 48`: dispatch `goRight = false` (insert into `parPtr`) vs `goRight = true` (insert into `rightIntPtr`)
        dsimp only [fix46R]
        rw [hFixStart]
        by_cases hGo : goRight = true
        · -- `goRight = true`: insert into `rightIntPtr`, `parPtr` stays `lRaw`
          have hNewLeR : newIdx ≤ rRawE.length := by rw [hRRawELen]; simpa [hGo, rLen] using hNewLe
          let rEs' := rRawE.take newIdx ++ (sepKey, ()) :: rRawE.drop newIdx
          let rCps' := rRawCps.take (newIdx + 1) ++ rightPtr :: rRawCps.drop (newIdx + 1)
          let rCs' := rRawCs.take (newIdx + 1) ++ rightNode :: rRawCs.drop (newIdx + 1)
          let remR : SepProp :=
            ptsToUninit (ab 0) 8 ∗
            ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 h) ∗
            ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 childH + 1#64)) ∗
            ptsToUninit (ab 0 + 24#64) 4 ∗
            ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 newMedKey)) ∗
            ptsToU64 mapPtr .full rootPtr ∗
            ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
            ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
            allocOps.pool bNext ∗
            RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
              rootPtr 0#64 none parPtr rest ∗
            allocOps.block parPtr 136 ∗
            ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗
            (match zipHoleParentIdx none rest with
             | none => ptsToUninit (parPtr + 8#64) 2
             | some i => ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
            ptsToU16 (parPtr + 10#64) .full (BitVec.ofNat 16 splitIdx) ∗
            ptsToUninit (parPtr + 34#64) 6 ∗
            ptsTo (parPtr + 12#64) .full (u16ListBytes (lRawE.map Prod.fst)) ∗
            ptsToUninit (parPtr + BitVec.ofNat 64 (12 + 2 * splitIdx)) (2 * (BTREE_CAPACITY - splitIdx)) ∗
            ptsTo (parPtr + 40#64) .full (usizeListBytes lRawCps) ∗
            ptsToUninit (parPtr + BitVec.ofNat 64 (40 + 8 * (splitIdx + 1))) (8 * (BTREE_MAX_EDGES - (splitIdx + 1))) ∗
            RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0 lRawCps lRawCs ∗
            allocOps.block rightIntPtr 136 ∗
            ptsToU64 rightIntPtr .full 0#64 ∗
            ptsToUninit (rightIntPtr + 8#64) 2 ∗
            ptsToUninit (rightIntPtr + 34#64) 6
          refine Entails.trans ?_ (internal_split_insert_half_wp allocOps cfg ab post mapPtr rootPtr
            parPtr rightIntPtr rightPtr true sepKey newIdx rRawE rRawCps rRawCs rightNode remR
            (by rw [hRRawELen]; omega) hNewLeR (by omega) (by omega) hr136 ?_)
          · dsimp only [remR]
            simp only [hGo, ↓reduceIte, hRRawELen, hRRawCpsLen]
            cases zipHoleParentIdx none rest <;> dsimp only <;> sep_perm
          · dsimp only [remR]
            have hPureR :
                (BTreeNode.internal lRawE lRawCs).toList ++ (newMedKey, ()) :: (BTreeNode.internal rEs' rCs').toList =
                  f.toPure.leftToList ++ leftNode.toList ++ (sepKey, ()) :: rightNode.toList ++ f.toPure.rightToList ∧
                BTreeLenWf false (.internal lRawE lRawCs) ∧ BTreeLenWf false (.internal rEs' rCs') ∧
                BTreeHeightWf (childH + 1) (.internal lRawE lRawCs) ∧ BTreeHeightWf (childH + 1) (.internal rEs' rCs') := by
              have hG' : (rustSplitParams f.holeIdx).1 = true := hGo
              have hP := hPureAsc
              simp only [hG', ↓reduceIte] at hP
              exact hP
            have hPackL := hPackInt parPtr (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest)
              lRawE lRawCps lRawCs hpNe hpAl hp136 (by rw [hLRawELen]; simp [BTREE_CAPACITY, BTREE_B]; omega)
              (by omega) (by omega)
            have hPackR := hPackInt rightIntPtr 0#64 none rEs' rCps' rCs' hrNe hrAl hr136
              (by simp [rEs', hRRawELen, rLen, BTREE_CAPACITY, BTREE_B]; omega)
              (by simp [rCps', rCs', hRRawCpsLen, hRRawCsLen])
              (by simp [rCs', rEs', hRRawCsLen, hRRawELen]; omega)
            refine Entails.trans ?_ (hBlk32 (.internal lRawE lRawCs) (.internal rEs' rCs')
              hPureR.1 hPureR.2.1 hPureR.2.2.1 hPureR.2.2.2.1 hPureR.2.2.2.2)
            simp only [hGo, ↓reduceIte]
            rw [hLRawELen, hLRawCpsLen] at hPackL
            refine Entails.trans (Q :=
                (allocOps.block parPtr 136 ∗
                 ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗
                 (match zipHoleParentIdx none rest with
                  | none => ptsToUninit (parPtr + 8#64) 2
                  | some i => ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
                 ptsToU16 (parPtr + 10#64) .full (BitVec.ofNat 16 splitIdx) ∗
                 ptsToUninit (parPtr + 34#64) 6 ∗
                 ptsTo (parPtr + 12#64) .full (u16ListBytes (lRawE.map Prod.fst)) ∗
                 ptsToUninit (parPtr + BitVec.ofNat 64 (12 + 2 * splitIdx)) (2 * (BTREE_CAPACITY - splitIdx)) ∗
                 ptsTo (parPtr + 40#64) .full (usizeListBytes lRawCps) ∗
                 ptsToUninit (parPtr + BitVec.ofNat 64 (40 + 8 * (splitIdx + 1))) (8 * (BTREE_MAX_EDGES - (splitIdx + 1))) ∗
                 RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0 lRawCps lRawCs) ∗
                (allocOps.block rightIntPtr 136 ∗
                 ptsToU64 rightIntPtr .full 0#64 ∗
                 ptsToUninit (rightIntPtr + 8#64) 2 ∗
                 ptsToU16 (rightIntPtr + 10#64) .full (BitVec.ofNat 16 rEs'.length) ∗
                 ptsToUninit (rightIntPtr + 34#64) 6 ∗
                 ptsTo (rightIntPtr + 12#64) .full (u16ListBytes (rEs'.map Prod.fst)) ∗
                 ptsToUninit (rightIntPtr + BitVec.ofNat 64 (12 + 2 * rEs'.length)) (2 * (BTREE_CAPACITY - rEs'.length)) ∗
                 ptsTo (rightIntPtr + 40#64) .full (usizeListBytes rCps') ∗
                 ptsToUninit (rightIntPtr + BitVec.ofNat 64 (40 + 8 * rCps'.length)) (8 * (BTREE_MAX_EDGES - rCps'.length)) ∗
                 RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightIntPtr 0 rCps' rCs') ∗
                (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 h) ∗
                 ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 childH + 1#64)) ∗
                 ptsToUninit (ab 0 + 24#64) 4 ∗
                 ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 newMedKey)) ∗
                 ptsTo (ab 0 + 32#64) .full (Arm64.leBytes32 1#32) ∗
                 ptsTo (ab 0 + 36#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 sepKey)) ∗
                 ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 rightPtr) ∗
                 ptsToU64 mapPtr .full rootPtr ∗ ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
                 ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗ allocOps.pool bNext ∗
                 RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none parPtr rest))
              (by cases zipHoleParentIdx none rest <;> dsimp only [rEs', rCps', rCs'] <;> sep_perm) ?_
            exact Entails.trans (sepConj_mono hPackL (sepConj_mono_left _ hPackR)) (by sep_perm)
        · -- `goRight = false`: insert into `parPtr`, `rightIntPtr` stays `rRaw`
          have hGoF : goRight = false := Bool.eq_false_iff.mpr hGo
          have hNewLeL : newIdx ≤ lRawE.length := by rw [hLRawELen]; simpa [hGoF] using hNewLe
          let lEs' := lRawE.take newIdx ++ (sepKey, ()) :: lRawE.drop newIdx
          let lCps' := lRawCps.take (newIdx + 1) ++ rightPtr :: lRawCps.drop (newIdx + 1)
          let lCs' := lRawCs.take (newIdx + 1) ++ rightNode :: lRawCs.drop (newIdx + 1)
          let remL : SepProp :=
            ptsToUninit (ab 0) 8 ∗
            ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 h) ∗
            ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 childH + 1#64)) ∗
            ptsToUninit (ab 0 + 24#64) 4 ∗
            ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 newMedKey)) ∗
            ptsToU64 mapPtr .full rootPtr ∗
            ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
            ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
            allocOps.pool bNext ∗
            RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
              rootPtr 0#64 none parPtr rest ∗
            allocOps.block parPtr 136 ∗
            ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗
            (match zipHoleParentIdx none rest with
             | none => ptsToUninit (parPtr + 8#64) 2
             | some i => ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
            ptsToUninit (parPtr + 34#64) 6 ∗
            allocOps.block rightIntPtr 136 ∗
            ptsToU64 rightIntPtr .full 0#64 ∗
            ptsToUninit (rightIntPtr + 8#64) 2 ∗
            ptsToU16 (rightIntPtr + 10#64) .full (BitVec.ofNat 16 rLen) ∗
            ptsToUninit (rightIntPtr + 34#64) 6 ∗
            ptsTo (rightIntPtr + 12#64) .full (u16ListBytes (rRawE.map Prod.fst)) ∗
            ptsToUninit (rightIntPtr + BitVec.ofNat 64 (12 + 2 * rLen)) (2 * (BTREE_CAPACITY - rLen)) ∗
            ptsTo (rightIntPtr + 40#64) .full (usizeListBytes rRawCps) ∗
            ptsToUninit (rightIntPtr + BitVec.ofNat 64 (40 + 8 * (rLen + 1))) (8 * (BTREE_MAX_EDGES - (rLen + 1))) ∗
            RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightIntPtr 0 rRawCps rRawCs
          refine Entails.trans ?_ (internal_split_insert_half_wp allocOps cfg ab post mapPtr rootPtr
            parPtr rightIntPtr rightPtr false sepKey newIdx lRawE lRawCps lRawCs rightNode remL
            (by rw [hLRawELen]; omega) hNewLeL (by omega) (by omega) hp136 ?_)
          · dsimp only [remL]
            simp only [hGoF, Bool.false_eq_true, ↓reduceIte, hLRawELen, hLRawCpsLen]
            cases zipHoleParentIdx none rest <;> dsimp only <;> sep_perm
          · dsimp only [remL]
            have hPureL :
                (BTreeNode.internal lEs' lCs').toList ++ (newMedKey, ()) :: (BTreeNode.internal rRawE rRawCs).toList =
                  f.toPure.leftToList ++ leftNode.toList ++ (sepKey, ()) :: rightNode.toList ++ f.toPure.rightToList ∧
                BTreeLenWf false (.internal lEs' lCs') ∧ BTreeLenWf false (.internal rRawE rRawCs) ∧
                BTreeHeightWf (childH + 1) (.internal lEs' lCs') ∧ BTreeHeightWf (childH + 1) (.internal rRawE rRawCs) := by
              have hG' : (rustSplitParams f.holeIdx).1 = false := hGoF
              have hP := hPureAsc
              simp only [hG', Bool.false_eq_true, ↓reduceIte] at hP
              exact hP
            have hPackL := hPackInt parPtr (zipHoleParent 0#64 rest) (zipHoleParentIdx none rest)
              lEs' lCps' lCs' hpNe hpAl hp136
              (by simp [lEs', hLRawELen, BTREE_CAPACITY, BTREE_B]; omega)
              (by simp [lCps', lCs', hLRawCpsLen, hLRawCsLen])
              (by simp [lCs', lEs', hLRawCsLen, hLRawELen]; omega)
            have hPackR := hPackInt rightIntPtr 0#64 none rRawE rRawCps rRawCs hrNe hrAl hr136
              (by rw [hRRawELen]; simp [rLen, BTREE_CAPACITY, BTREE_B]; omega)
              (by omega) (by omega)
            refine Entails.trans ?_ (hBlk32 (.internal lEs' lCs') (.internal rRawE rRawCs)
              hPureL.1 hPureL.2.1 hPureL.2.2.1 hPureL.2.2.2.1 hPureL.2.2.2.2)
            simp only [hGoF, Bool.false_eq_true, ↓reduceIte]
            rw [hRRawELen, hRRawCpsLen] at hPackR
            refine Entails.trans (Q :=
                (allocOps.block parPtr 136 ∗
                 ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗
                 (match zipHoleParentIdx none rest with
                  | none => ptsToUninit (parPtr + 8#64) 2
                  | some i => ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
                 ptsToU16 (parPtr + 10#64) .full (BitVec.ofNat 16 lEs'.length) ∗
                 ptsToUninit (parPtr + 34#64) 6 ∗
                 ptsTo (parPtr + 12#64) .full (u16ListBytes (lEs'.map Prod.fst)) ∗
                 ptsToUninit (parPtr + BitVec.ofNat 64 (12 + 2 * lEs'.length)) (2 * (BTREE_CAPACITY - lEs'.length)) ∗
                 ptsTo (parPtr + 40#64) .full (usizeListBytes lCps') ∗
                 ptsToUninit (parPtr + BitVec.ofNat 64 (40 + 8 * lCps'.length)) (8 * (BTREE_MAX_EDGES - lCps'.length)) ∗
                 RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0 lCps' lCs') ∗
                (allocOps.block rightIntPtr 136 ∗
                 ptsToU64 rightIntPtr .full 0#64 ∗
                 ptsToUninit (rightIntPtr + 8#64) 2 ∗
                 ptsToU16 (rightIntPtr + 10#64) .full (BitVec.ofNat 16 rLen) ∗
                 ptsToUninit (rightIntPtr + 34#64) 6 ∗
                 ptsTo (rightIntPtr + 12#64) .full (u16ListBytes (rRawE.map Prod.fst)) ∗
                 ptsToUninit (rightIntPtr + BitVec.ofNat 64 (12 + 2 * rLen)) (2 * (BTREE_CAPACITY - rLen)) ∗
                 ptsTo (rightIntPtr + 40#64) .full (usizeListBytes rRawCps) ∗
                 ptsToUninit (rightIntPtr + BitVec.ofNat 64 (40 + 8 * (rLen + 1))) (8 * (BTREE_MAX_EDGES - (rLen + 1))) ∗
                 RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightIntPtr 0 rRawCps rRawCs) ∗
                (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 h) ∗
                 ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 childH + 1#64)) ∗
                 ptsToUninit (ab 0 + 24#64) 4 ∗
                 ptsTo (ab 0 + 28#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 newMedKey)) ∗
                 ptsTo (ab 0 + 32#64) .full (Arm64.leBytes32 0#32) ∗
                 ptsTo (ab 0 + 36#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 sepKey)) ∗
                 ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 rightPtr) ∗
                 ptsToU64 mapPtr .full rootPtr ∗ ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
                 ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗ allocOps.pool bNext ∗
                 RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none parPtr rest))
              (by cases zipHoleParentIdx none rest <;> dsimp only [lEs', lCps', lCs'] <;> sep_perm) ?_
            exact Entails.trans (sepConj_mono hPackL (sepConj_mono_left _ hPackR)) (by sep_perm)
    -- Helper to close all 4 dispatch branches into `hBlk42`
    have hPack42 :
        (ptsTo (ab 0 + 48#64 + 0xfffffffffffffff0#64) .full (Arm64.leBytes32 (if goRight then 1#32 else 0#32)) ∗
         ptsTo (ab 0 + 48#64 + 0xfffffffffffffff4#64) .full (Arm64.leBytes32 (BitVec.zeroExtend 32 sepKey)) ∗
         ptsTo (ab 0 + 48#64 + 0xfffffffffffffff8#64) .full (Arm64.leBytes64 rightPtr) ∗
         ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 h) ∗
         ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗
         ptsToUninit (ab 0 + 48#64 + 0xffffffffffffffec#64) 4 ∗
         RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) leftPtr parPtr (some idx) leftNode ∗
         ptsToU64 mapPtr .full rootPtr ∗ ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
         ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗ allocOps.pool bCur ∗
         RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none parPtr rest ∗
         RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rightPtr 0#64 none rightNode ∗
         allocOps.block parPtr 136 ∗
         ptsTo (parPtr + 40#64) .full (usizeListBytes cps) ∗
         ptsToUninit (parPtr + BitVec.ofNat 64 (40 + 8 * cps.length)) (8 * (BTREE_MAX_EDGES - cps.length)) ∗
         RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr 0 f.leftChildPtrs f.leftChildren ∗
         RustBTreeChildrenAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) parPtr (idx + 1) f.rightChildPtrs f.rightChildren ∗
         ptsToU64 parPtr .full (zipHoleParent 0#64 rest) ∗
         (match zipHoleParentIdx none rest with
          | none => ptsToUninit (parPtr + 8#64) 2
          | some i => ptsToU16 (parPtr + 8#64) .full (BitVec.ofNat 16 i)) ∗
         ptsToU16 (parPtr + 10#64) .full 11#16 ∗
         ptsToUninit (parPtr + 34#64) 6 ∗
         ptsTo (parPtr + 12#64) .full (u16ListBytes (es.map Prod.fst)) ∗
         ptsToUninit (parPtr + BitVec.ofNat 64 (12 + 2 * 11)) (2 * (BTREE_CAPACITY - 11))) ⊢
        (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 42
          [.int .w64 mapPtr, .int .w64 rootPtr, .int .w64 (ab 0 + 48#64), .int .w64 parPtr,
           .int .w64 (BitVec.ofNat 64 childH), .int .w64 11#64,
           .int .w64 (BitVec.ofNat 64 newIdx), .int .w64 (BitVec.ofNat 64 splitIdx)] := by
      ipm enter as [s32, [s36, [s40, [s0, [s8, [s16, [s24, [s28, [hlN, [m0, [m8, [m16, [pool,
        [zR, [hrN, [pBlk, [pEd, [pET, [pLC, [pRC, [pPar, [pPidx, [pLen, [pPad, [pKs, pKT]]]]]]]]]]]]]]]]]]]]]]]]]
      ipm have pCh consuming [pLC, hlN, pRC] by Entails.of_eq hAllCh
      ipm exit
      rw [h28, h32, h36, h40, hCpsLen12, show BTREE_CAPACITY - 11 = 0 by decide,
        show BTREE_MAX_EDGES - 12 = 0 by decide, show 40 + 8 * 12 = 136 by decide, Nat.mul_zero]
      exact Entails.trans (by cases zipHoleParentIdx none rest <;> dsimp only <;> sep_perm) hBlk42
    -- 4-way dispatch (`blk 34..41`) converging to `hPack42`
    prog_steps_block
    have hSepTr32 : BitVec.truncate 32 (BitVec.zeroExtend 64 sepKey) = BitVec.zeroExtend 32 sepKey := by
      have := sepKey.isLt; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
    rw [hSepTr32]
    have hIdxTr32 : BitVec.truncate 32 (BitVec.ofNat 64 idx) = BitVec.ofNat 32 idx := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
    rw [hIdxTr32]
    by_cases h1 : idx < 5
    · have hu : BitVec.ule 5#32 (BitVec.ofNat 32 idx) = false := by simp [BitVec.ule]; omega
      rw [hu]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hgr : goRight = false := by simp [goRight, rustSplitParams, h1]
      have hsp : splitIdx = 4 := by simp [splitIdx, rustSplitParams, h1]
      have hni : newIdx = idx := by simp [newIdx, rustSplitParams, h1]
      rw [hgr, hsp, hni] at hPack42
      exact Entails.trans (by cases zipHoleParentIdx none rest <;> dsimp only <;> sep_perm) hPack42
    · have hu : BitVec.ule 5#32 (BitVec.ofNat 32 idx) = true := by simp [BitVec.ule]; omega
      rw [hu]; simp only [↓reduceIte]
      prog_steps_block
      by_cases h2 : idx = 5
      · have heq5 : (BitVec.ofNat 32 idx == 5#32) = true := by rw [h2]; decide
        rw [heq5]; simp only [↓reduceIte]
        prog_steps_block
        have hgr : goRight = false := by simp [goRight, rustSplitParams, h2]
        have hsp : splitIdx = 5 := by simp [splitIdx, rustSplitParams, h2]
        have hni : newIdx = 5 := by simp [newIdx, rustSplitParams, h2]
        rw [hgr, hsp, hni] at hPack42
        rw [show BitVec.ofNat 64 idx = 5#64 from by rw [h2]]
        exact Entails.trans (by cases zipHoleParentIdx none rest <;> dsimp only <;> sep_perm) hPack42
      · have hne5 : (BitVec.ofNat 32 idx == 5#32) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          have := congrArg BitVec.toNat heq; simp at this; omega
        rw [hne5]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        rw [hIdxTr32]
        by_cases h3 : idx = 6
        · have heq6 : (BitVec.ofNat 32 idx != 6#32) = false := by rw [h3]; decide
          rw [heq6]; simp only [Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          prog_steps_block
          have hgr : goRight = true := by simp [goRight, rustSplitParams, h3]
          have hsp : splitIdx = 5 := by simp [splitIdx, rustSplitParams, h3]
          have hni : newIdx = 0 := by simp [newIdx, rustSplitParams, h3]
          rw [hgr, hsp, hni] at hPack42
          exact Entails.trans (by cases zipHoleParentIdx none rest <;> dsimp only <;> sep_perm) hPack42
        · have hne6 : (BitVec.ofNat 32 idx != 6#32) = true := by
            rw [bne_iff_ne]; intro heq
            have := congrArg BitVec.toNat heq; simp at this; omega
          rw [hne6]; simp only [↓reduceIte]
          prog_steps_block
          prog_steps_block
          have hsub7 : BitVec.ofNat 64 idx - 7#64 = BitVec.ofNat 64 (idx - 7) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
          rw [hsub7]
          have hgr : goRight = true := by simp [goRight, rustSplitParams, h1, h2, h3]
          have hsp : splitIdx = 6 := by simp [splitIdx, rustSplitParams, h1, h2, h3]
          have hni : newIdx = idx - 7 := by simp [newIdx, rustSplitParams, h1, h2, h3]
          rw [hgr, hsp, hni] at hPack42
          exact Entails.trans (by cases zipHoleParentIdx none rest <;> dsimp only <;> sep_perm) hPack42

/-- Ascend loop (`blk 33`) by induction on the remaining ancestor frames `rest`. -/
private theorem ascend_loop_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr rootPtr : BitVec 64) (h : Nat) (t : BTreeNode (BitVec 16) Unit)
    (key : BitVec 16) (b0 : B)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hinv : BTreeInv StrictOrder.bv16 true h t)
    (hsizeLt : t.size < 2 ^ 64 - 1)
    (hAbsent : lookupList StrictOrder.bv16 t.toList key = none)
    (hpost : btreeInsertU16Post allocOps mapPtr (.root h t) key b0 0#64 ⊢ post [.int .w64 0#64]) :
    ∀ (rest : List (BTreeZipPtrFrame (BitVec 16) Unit))
      (f : BTreeZipPtrFrame (BitVec 16) Unit)
      (leftPtr rightPtr : BitVec 64) (childH : Nat) (sepKey : BitVec 16)
      (leftNode rightNode : BTreeNode (BitVec 16) Unit) (bCur : B),
      BTreeAllocReach allocOps.allocStep b0 bCur →
      BTreeCanAllocInternals allocOps.canAlloc allocOps.allocStep ((f :: rest).length + 1) bCur →
      childH + (f :: rest).length = h →
      BTreeZipper.LenWf ((f :: rest).map BTreeZipPtrFrame.toPure) →
      BTreeZipper.HeightWf childH ((f :: rest).map BTreeZipPtrFrame.toPure) →
      BTreeLenWf false leftNode → BTreeLenWf false rightNode →
      BTreeHeightWf childH leftNode → BTreeHeightWf childH rightNode →
      BTreeZipper.leftToList ((f :: rest).map BTreeZipPtrFrame.toPure) ++
        leftNode.toList ++ (sepKey, ()) :: rightNode.toList ++
        BTreeZipper.rightToList ((f :: rest).map BTreeZipPtrFrame.toPure) =
        insertListSorted StrictOrder.bv16 t.toList key () →
      (ins16StackWithH ab h ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       allocOps.pool bCur ∗
       RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         rootPtr 0#64 none leftPtr (f :: rest) ∗
       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         leftPtr f.nodePtr (some f.holeIdx) leftNode ∗
       RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
         rightPtr 0#64 none rightNode) ⊢
        (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 33
          [.int .w64 mapPtr, .int .w64 rootPtr, .int .w64 (ab 0 + 48#64),
           .int .w64 f.nodePtr, .int .w64 leftPtr, .int .w64 rightPtr,
           .int .w64 (BitVec.ofNat 64 childH), .int .w64 (BitVec.zeroExtend 64 sepKey)] := by
  intro rest
  induction rest with
  | nil =>
      intro f leftPtr rightPtr childH sepKey leftNode rightNode bCur
        hReach hCanInt hHeightEq hZipLen hZipH hLLen hRLen hLH hRH hToList
      exact ascend_step_wp allocOps cfg ab post mapPtr rootPtr leftPtr rightPtr
        h childH t key sepKey leftNode rightNode f [] b0 bCur
        hmap hinv hsizeLt hAbsent hReach hCanInt hHeightEq hZipLen hZipH hLLen hRLen hLH hRH hToList hpost
        (fun _ _ _ _ _ _ _ hEq => by cases hEq)
  | cons f0 rest0 ih =>
      intro f leftPtr rightPtr childH sepKey leftNode rightNode bCur
        hReach hCanInt hHeightEq hZipLen hZipH hLLen hRLen hLH hRH hToList
      exact ascend_step_wp allocOps cfg ab post mapPtr rootPtr leftPtr rightPtr
        h childH t key sepKey leftNode rightNode f (f0 :: rest0) b0 bCur
        hmap hinv hsizeLt hAbsent hReach hCanInt hHeightEq hZipLen hZipH hLLen hRLen hLH hRH hToList hpost
        (fun f' rest' rightIntPtr newMedKey leftInt rightInt bNext hEq => by
          cases hEq
          exact ih f0 f.nodePtr rightIntPtr (childH + 1) newMedKey leftInt rightInt bNext)

/-! ## 11. Entry Point (`blk 0..1`), Core Transport, & Public Exports -/

/-- Entry block (`blk 0..1`): dispatches empty root (`blk 11`) vs non-empty root (`blk 1 -> 2`),
    wiring descent, leaf insert/split, ascend loop, and root split end-to-end. -/
private theorem entry_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr x1Val : BitVec 64) (root : BTreeRoot (BitVec 16) Unit)
    (key : BitVec 16) (b0 : B)
    (hkey : x1Val.truncate 16 = key)
    (hsizeLt : root.size < 2 ^ 64 - 1)
    (hbud : BTreeInsertU16Budget allocOps.canAlloc allocOps.allocStep b0 root)
    (hpost0 : btreeInsertU16Post allocOps mapPtr root key b0 0#64 ⊢ post [.int .w64 0#64])
    (hpost1 : btreeInsertU16Post allocOps mapPtr root key b0 1#64 ⊢ post [.int .w64 1#64]) :
    (midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
     RustBTreeSetU16At allocOps.block mapPtr root ∗
     allocOps.pool b0) ⊢
      (ins16Ctx onExit allocOps plCanon cfg ab post).wpBlk 0
        [.int .w64 mapPtr, .int .w64 x1Val] := by
  unfold RustBTreeSetU16At RustBTreeSetAt RustBTreeAt
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64 ∧ BTreeRootInv StrictOrder.bv16 root⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hmapNe, hmapAl, hmap24, hrootInv⟩ => ?_
  have hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64 :=
    ⟨hmapNe, hmapAl, hmap24⟩
  cases root with
  | empty =>
      dsimp only at hbud ⊢
      prog_steps_block
      exact Entails.trans (by sep_perm)
        (empty_root_wp allocOps cfg ab post mapPtr x1Val key b0 hkey hmap hbud hpost0)
  | root h t =>
      dsimp only [BTreeRootInv, BTreeRoot.size, BTreeRoot.toList, BTreeInsertU16Budget] at hrootInv hsizeLt hbud ⊢
      have htSizeLt : t.size < 2 ^ 64 - 1 := by
        rw [← btreeNode_toList_length_eq_size hrootInv.1]; exact hsizeLt
      ipm enter as [halloca, [pure _, [⟨rootPtr, [hm0, [hm8, [hm16, hrootN]]]⟩, hpool]]]
      ipm have [pure hrootNe0, hrootN'] consuming hrootN by
        rustBTreeNodeAt_ptr_ne_zero allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp) rootPtr 0#64 none t
      ipm exit
      have hrootNz : (rootPtr == 0#64) = false := beq_eq_false_iff_ne.mpr hrootNe0
      prog_steps_block
      rw [hrootNz]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hw21Key : ((x1Val.truncate 32).zeroExtend 64).truncate 16 = key := by
        rw [← hkey]; apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]
      refine Entails.trans (Q :=
          midAllocaRes arm64V4Arch.logic btreeInsertU16_l2.allocas ab ∗
          ptsToU64 mapPtr .full rootPtr ∗
          ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
          ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
          allocOps.pool b0 ∗
          RustBTreeZipperAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ (_ : Unit) => emp)
            rootPtr 0#64 none rootPtr ([] : List (BTreeZipPtrFrame (BitVec 16) Unit)) ∗
          RustBTreeNodeAt allocOps.block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
            rootPtr (zipHoleParent 0#64 ([] : List (BTreeZipPtrFrame (BitVec 16) Unit)))
            (zipHoleParentIdx none ([] : List (BTreeZipPtrFrame (BitVec 16) Unit))) t)
        (by
          simp only [RustBTreeZipperAt, zipHoleParent, zipHoleParentIdx]
          refine Entails.trans (sepConj_elim_right _ _) ?_
          exact Entails.trans (pure_sepConj_intro_left trivial Entails.rfl) (by sep_perm)) ?_
      refine descent_loop_wp allocOps cfg ab post mapPtr ((x1Val.truncate 32).zeroExtend 64) rootPtr (ab 0 + 48#64)
        h t key b0 hw21Key hmap hrootInv htSizeLt hpost1 ?_ h [] rootPtr t
        (by simp) rfl trivial trivial hrootInv.1 hrootInv.2.1 (by simp [BTreeZipper.leftToList]) (by simp [BTreeZipper.rightToList])
      intro z leafPtr es idx hzLen hPlug hLenZ hHeightZ hCurLen hIdxLe hAbsent hInsEq
      by_cases hLt11 : es.length < 11
      · exact leaf_insert_nonfull_wp allocOps cfg ab post mapPtr ((x1Val.truncate 32).zeroExtend 64) rootPtr (ab 0 + 48#64)
          leafPtr h t key b0 z es idx hw21Key hmap hrootInv hzLen hLenZ hHeightZ hCurLen
          (by simpa [BTREE_CAPACITY, BTREE_B] using hLt11) hIdxLe hAbsent hInsEq hpost0
      · have hEsLe11 : es.length ≤ 11 := by
          cases z with
          | nil =>
              simp only [List.map_nil, List.isEmpty_nil, ↓reduceIte] at hCurLen
              rw [btreeLenWf_leaf_iff] at hCurLen
              simpa [BTREE_CAPACITY, BTREE_B] using hCurLen.2
          | cons _ _ =>
              simp only [List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hCurLen
              rw [btreeLenWf_leaf_iff] at hCurLen
              simpa [BTREE_CAPACITY, BTREE_B] using hCurLen.2
        have hLen11 : es.length = 11 := by omega
        refine leaf_split_wp allocOps cfg ab post mapPtr ((x1Val.truncate 32).zeroExtend 64) rootPtr (ab 0 + 48#64)
          leafPtr h t key b0 z es idx hw21Key hLen11 (by omega) hbud.1
          (fun b1 hstep => by rw [hzLen]; exact hbud.2 b1 hstep) ?_ ?_
        · -- `z = []` -> `root_split_wp` (`blk 55`)
          intro rightPtr medKey leftNode rightNode b1 hzNil hstep40 hCan1 hToListLeaf hLLen hRLen hLH hRH
          have hh0 : h = 0 := by rw [← hzLen, hzNil]; rfl
          subst hh0
          have hToListRoot : leftNode.toList ++ (medKey, ()) :: rightNode.toList =
              insertListSorted StrictOrder.bv16 t.toList key () := by
            rw [hToListLeaf]
            simpa [hzNil, BTreeZipper.leftToList, BTreeZipper.rightToList] using hInsEq.symm
          exact root_split_wp allocOps cfg ab post mapPtr rootPtr rightPtr 0 t key medKey
            leftNode rightNode b0 b1 hmap hrootInv htSizeLt hAbsent (BTreeAllocReach.single hstep40)
            hCan1.1 hToListRoot hLLen hRLen hLH hRH hpost0
        · -- `z = f :: rest` -> `ascend_loop_wp` (`blk 33`)
          intro f rest rightPtr medKey leftNode rightNode b1 hzCons hstep40 hCanInt hToListLeaf hLLen hRLen hLH hRH
          have hHeightEq : 0 + (f :: rest).length = h := by simp [← hzCons, hzLen]
          have hZipLen' : BTreeZipper.LenWf ((f :: rest).map BTreeZipPtrFrame.toPure) := by
            rw [← hzCons]; exact hLenZ
          have hZipH' : BTreeZipper.HeightWf 0 ((f :: rest).map BTreeZipPtrFrame.toPure) := by
            rw [← hzCons]; exact hHeightZ
          have hToListAsc :
              BTreeZipper.leftToList ((f :: rest).map BTreeZipPtrFrame.toPure) ++
                leftNode.toList ++ (medKey, ()) :: rightNode.toList ++
                BTreeZipper.rightToList ((f :: rest).map BTreeZipPtrFrame.toPure) =
              insertListSorted StrictOrder.bv16 t.toList key () := by
            have h1 := congrArg
              (fun xs => BTreeZipper.leftToList ((f :: rest).map BTreeZipPtrFrame.toPure) ++
                xs ++ BTreeZipper.rightToList ((f :: rest).map BTreeZipPtrFrame.toPure))
              hToListLeaf
            simp only [List.append_assoc] at h1 ⊢
            rw [h1, ← hzCons]
            simpa [List.append_assoc] using hInsEq.symm
          exact ascend_loop_wp allocOps cfg ab post mapPtr rootPtr h t key b0
            hmap hrootInv htSizeLt hAbsent hpost0 rest f leafPtr rightPtr 0 medKey leftNode rightNode b1
            (BTreeAllocReach.single hstep40) hCanInt hHeightEq hZipLen' hZipH' hLLen hRLen hLH hRH hToListAsc

/-- Core V5-to-`AbiCallOk` transport for any concrete `CodeAtom` matching `btreeInsertU16CanonAtom`. -/
private theorem btreeInsertU16_core_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (targets : BTreeInsertTargets) (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded btreeInsertU16CanonAtom
      (pullPlacementBTree pl btreeInsertU16CanonAtom atom targets.symMap))
    (hven : ctx ⊢ AtomLiveVeneersLoaded btreeInsertU16CanonAtom btreeInsertU16_hints
      (pullPlacementBTree pl btreeInsertU16CanonAtom atom targets.symMap))
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (mapPtr : BitVec 64) (root : BTreeRoot (BitVec 16) Unit) (key : BitVec 16) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeInsertU16Spec allocOps mapPtr root key b0) := by
  let plCanon := pullPlacementBTree pl btreeInsertU16CanonAtom atom targets.symMap
  have hNoAllocAddr : plCanon.symAddr btreeSymNoAllocShim = pl.symAddr allocOps.noAllocSym := by
    rw [pullPlacementBTree_symAddr_live pl btreeInsertU16CanonAtom atom targets.symMap btreeSymNoAllocShim]
    simpa [BTreeInsertTargets.symMap, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hno_alloc_tgt
  have hAllocAddr : plCanon.symAddr btreeSymAlloc = pl.symAddr allocOps.allocSym := by
    rw [pullPlacementBTree_symAddr_live pl btreeInsertU16CanonAtom atom targets.symMap btreeSymAlloc]
    have hne : (btreeSymAlloc == btreeSymNoAllocShim) = false := by decide
    simpa [BTreeInsertTargets.symMap, hne, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using halloc_tgt
  have hMemmoveAddr : plCanon.symAddr btreeSymMemmove = pl.symAddr memOps.memmoveSym := by
    rw [pullPlacementBTree_symAddr_live pl btreeInsertU16CanonAtom atom targets.symMap btreeSymMemmove]
    have h1 : (btreeSymMemmove == btreeSymNoAllocShim) = false := by decide
    have h2 : (btreeSymMemmove == btreeSymAlloc) = false := by decide
    simpa [BTreeInsertTargets.symMap, h1, h2, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hmemmove_tgt
  have hMemcpyAddr : plCanon.symAddr btreeSymMemcpy = pl.symAddr memOps.memcpySym := by
    rw [pullPlacementBTree_symAddr_live pl btreeInsertU16CanonAtom atom targets.symMap btreeSymMemcpy]
    have h1 : (btreeSymMemcpy == btreeSymNoAllocShim) = false := by decide
    have h2 : (btreeSymMemcpy == btreeSymAlloc) = false := by decide
    have h3 : (btreeSymMemcpy == btreeSymMemmove) = false := by decide
    simpa [BTreeInsertTargets.symMap, h1, h2, h3, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hmemcpy_tgt
  have hExt := ins16ExtSound allocOps memOps halloc_ctx hmem_ctx
    hNoAllocAddr hAllocAddr hMemmoveAddr hMemcpyAddr
  have hLinked := ins16ProgLinked allocOps hExt hcode hven rfl rfl rfl rfl
  let spec := btreeInsertU16Spec allocOps mapPtr root key b0
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1] =>
        ⌜x0 = mapPtr ∧ x1.truncate 16 = key ∧
          root.size < 2 ^ 64 - 1 ∧
          BTreeInsertU16Budget allocOps.canAlloc allocOps.allocStep b0 root⌝ ∗
        RustBTreeSetU16At allocOps.block mapPtr root ∗
        allocOps.pool b0
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rets =>
    match rets with
    | [r0] => btreeInsertU16Post allocOps mapPtr root key b0 r0
    | _ => ⌜False⌝
  have hRes := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := ins16SelfSym) (ccId := 0)
    (nArgs := 2) (nRets := 1) (abiSpec := spec) hLinked
    (by simp [ins16Ext, ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam,
      ProofLib.Arm64.V4.Arm64EnvCtx.withCall, ProofLib.Arm64.V4.Arm64EnvCtx.empty]; decide)
    (by simp [ins16StackOf, ins16SelfSym, spec, btreeInsertU16Spec])
    preFn postFn
    (fun rb => by
      dsimp only [spec, btreeInsertU16Spec, preFn, aapcs64GprVals]
      exact Entails.rfl)
    (fun _ rb' => by
      dsimp only [postFn, spec, btreeInsertU16Spec, aapcs64GprVals]
      exact Entails.rfl)
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1], _ =>
        dsimp only [preFn, List.map]
        refine Entails.trans (sepConj_elim_right ctx _) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hsizeLt, hbud⟩ => ?_
        rcases hx0 with rfl
        prog_inline
        intro ab _
        exact Entails.trans (by sep_perm)
          (entry_wp allocOps { tlsBase := 0#64 } ab
            (fun rets => matchGprList 1 rets (postFn [x0, x1]))
            x0 x1 root key b0 hx1 hsizeLt hbud
            (by dsimp only [matchGprList, postFn]; exact Entails.rfl)
            (by dsimp only [matchGprList, postFn]; exact Entails.rfl)))
  have hSymAddr : (ins16Ext allocOps plCanon).symAddr ins16SelfSym = pl.atomAddr atom.id := by
    simp only [ins16Ext, ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam,
      ProofLib.Arm64.V4.Arm64EnvCtx.withCall, ProofLib.Arm64.V4.Arm64EnvCtx.empty,
      ins16SymAddr, ins16SelfSym, plCanon]
    exact pullPlacementBTree_atomAddr_self pl btreeInsertU16CanonAtom atom targets.symMap
  rw [hSymAddr] at hRes
  exact hRes

public section

/-- `AbiCallOk` verification of any concrete `CodeAtom` matching `btreeInsertU16CanonAtom`
    (`BTreeMap<u16, SetValZST>::insert`), polymorphic over `allocOps` and `memOps` and accepting
    general `AtomVeneersLoaded atom pl`. -/
theorem btree_insert_u16_atom_ok
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (targets : BTreeInsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeInsertU16Atom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (mapPtr : BitVec 64) (root : BTreeRoot (BitVec 16) Unit) (key : BitVec 16) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeInsertU16Spec allocOps mapPtr root key b0) :=
  btreeInsertU16_core_ok allocOps memOps targets atom
    (Entails.trans hcode (codeAtomLoaded_of_isBTreeInsertU16Atom hmatch))
    (Entails.trans hven (Entails.trans (atomVeneersLoaded_of_isBTreeInsertU16Atom hmatch)
      atomLiveVeneersLoaded_of_atomVeneersLoaded))
    halloc_ctx hmem_ctx hno_alloc_tgt halloc_tgt hmemmove_tgt hmemcpy_tgt mapPtr root key b0

/-- Veneer-free convenience variant of `btree_insert_u16_atom_ok` for placements with no veneers
    on `atom`. -/
theorem btree_insert_u16_atom_ok_no_veneers
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (targets : BTreeInsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeInsertU16Atom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (mapPtr : BitVec 64) (root : BTreeRoot (BitVec 16) Unit) (key : BitVec 16) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeInsertU16Spec allocOps mapPtr root key b0) :=
  btreeInsertU16_core_ok allocOps memOps targets atom
    (Entails.trans hcode (codeAtomLoaded_of_isBTreeInsertU16Atom hmatch))
    (atomLiveVeneersLoaded_of_isBTreeInsertU16_no_veneers ctx hven)
    halloc_ctx hmem_ctx hno_alloc_tgt halloc_tgt hmemmove_tgt hmemcpy_tgt mapPtr root key b0

/-- V2 `FnSpecAt` counterpart of `btree_insert_u16_atom_ok` against `btreeInsertU16CallSpec`. -/
theorem btree_insert_u16_fnSpecAt
    {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (targets : BTreeInsertTargets) (atom : CodeAtom)
    (hmatch : isBTreeInsertU16Atom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (halloc_ctx : ctx ⊢ allocOps.Ctx)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr allocOps.allocSym)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (mapPtr : BitVec 64) (root : BTreeRoot (BitVec 16) Unit) (key : BitVec 16) (b0 : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeInsertU16CallSpec allocOps mapPtr root key b0) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (btree_insert_u16_atom_ok allocOps memOps targets atom hmatch hcode hven
      halloc_ctx hmem_ctx hno_alloc_tgt halloc_tgt hmemmove_tgt hmemcpy_tgt mapPtr root key b0)

end

end VerifiedLibraries.RustStd.Collections
