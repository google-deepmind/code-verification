/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertAtoms
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeInsertUsizeLeaf
public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32InsertDecomp

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.Focus

/-!
# Shared V5 `MidProg` Setup & Helpers for `BTreeMap<String, V>::insert` (`24x32`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.BTreeMap

open _root_.Arm64 _root_.Arm64.Obj _root_.Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Collections.BTreeInsertUsizeAux
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32InsertDecomp

/-! ## 1. V5 `MidProg` & `Arm64EnvCtx` Setup -/

theorem ins24_cc_eq : btreeMap24x32Insert_cc = aapcs64Sret 3 := by decide
theorem ins24_cc0_eq :
    btreeMap24x32Insert_ccTable.lookup 0 = some (aapcs64Sret 3) := by decide
theorem ins24_cc1_eq :
    btreeMap24x32Insert_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide
theorem ins24_cc2_eq :
    btreeMap24x32Insert_ccTable.lookup 2 = some (aapcs64CallConv 3 0 0 0 false) := by decide
theorem ins24_cc3_eq :
    btreeMap24x32Insert_ccTable.lookup 3 = some (aapcs64CallConv 0 0 0 0 false) := by decide
theorem ins24_cc4_eq :
    btreeMap24x32Insert_ccTable.lookup 4 = some (aapcs64CallConv 2 1 0 0 false) := by decide
theorem ins24_frameSize_eq : btreeMap24x32Insert_hints.frameSize = 352 := rfl

@[expose] def ins24StackOf (allocStack deallocStack memcmpStack : Nat) : SymId → Nat
  | 0 => memcmpStack
  | 1 => deallocStack
  | 2 => 0
  | 3 => allocStack
  | 4 => 0
  | 5 => 0
  | 6 => 352 + Nat.max allocStack (Nat.max deallocStack memcmpStack)
  | _ => 0

@[expose] def ins24Prog : MidProg :=
  MidProg.add MidProg.empty 6
    { fn := btreeMap24x32Insert_l2
      cc := 0
      abPred := FrameChunksAbLayout btreeMap24x32Insert_hints.frameSize
        btreeMap24x32Insert_hints.chunks }

@[expose] def ins24Ext {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (plCanon : LinkPlacement) : Arm64EnvCtx :=
  { symAddr := fun s =>
      match s with
      | 0 => plCanon.symAddr btreeSymMemcmp
      | 1 => plCanon.symAddr btreeSymDealloc
      | 2 => plCanon.symAddr btreeSymNoAllocShim
      | 3 => plCanon.symAddr btreeSymAlloc
      | 4 => plCanon.symAddr btreeSymMemmove
      | 5 => plCanon.symAddr btreeSymMemcpy
      | 6 => plCanon.atomAddr btreeMap24x32InsertCanonAtom.id
      | _ => 0#64
    callConvs := btreeMap24x32Insert_ccTable
    calls := fun sym ccId spec =>
      (sym = 0 ∧ ccId = 1 ∧ ∃ (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
        spec = V4CallSpec.ofCallSpecExact 1 3 1
          (btreeMemcmpCallSpec dq1 dq2 bs1 bs2 memcmpOps.memcmpStackNeed)) ∨
      (sym = 1 ∧ ccId = 2 ∧ ∃ (b : B) (ptr : BitVec 64) (sz : Nat), 1 ≤ sz ∧
        spec = V4CallSpec.ofCallSpecExact 2 3 0
          (btreeStrDeallocCallSpec strDeallocOps.pool strDeallocOps.block strDeallocOps.deallocStep
            b ptr sz strDeallocOps.deallocStackNeed)) ∨
      (sym = 2 ∧ ccId = 3 ∧
        spec = V4CallSpec.ofCallSpecExact 3 0 0 btreeNoAllocShimCallSpec) ∨
      (sym = 3 ∧ ccId = 4 ∧ ∃ (b : B) (req : Nat), allocOps.canAlloc b req ∧
        spec = V4CallSpec.ofCallSpecExact 4 2 1
          (btreeAllocCallSpec allocOps.pool allocOps.block allocOps.validAlloc allocOps.allocStep
            b req allocOps.allocStackNeed)) ∨
      (sym = 4 ∧ ccId = 2 ∧ ∃ (base : BitVec 64) (srcBs : List (BitVec 8)) (shift : Nat),
        spec = V4CallSpec.ofCallSpecExact 2 3 0
          (btreeMemmoveShiftRightCallSpec base srcBs shift)) ∨
      (sym = 5 ∧ ccId = 2 ∧ ∃ (srcBs : List (BitVec 8)),
        spec = V4CallSpec.ofCallSpecExact 2 3 0 (btreeMemcpyUninitCallSpec srcBs))
    callsInd := fun _ _ _ => False }

theorem ins24Ext_memcmp {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl) (plCanon : LinkPlacement)
    (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    (ins24Ext allocOps strDeallocOps memcmpOps plCanon).calls 0 1
      (V4CallSpec.ofCallSpecExact 1 3 1
        (btreeMemcmpCallSpec dq1 dq2 bs1 bs2 memcmpOps.memcmpStackNeed)) :=
  Or.inl ⟨rfl, rfl, dq1, dq2, bs1, bs2, rfl⟩

theorem ins24Ext_strDealloc {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl) (plCanon : LinkPlacement)
    (b : B) (ptr : BitVec 64) (sz : Nat) (hsz : 1 ≤ sz) :
    (ins24Ext allocOps strDeallocOps memcmpOps plCanon).calls 1 2
      (V4CallSpec.ofCallSpecExact 2 3 0
        (btreeStrDeallocCallSpec strDeallocOps.pool strDeallocOps.block strDeallocOps.deallocStep
          b ptr sz strDeallocOps.deallocStackNeed)) :=
  Or.inr (Or.inl ⟨rfl, rfl, b, ptr, sz, hsz, rfl⟩)

theorem ins24Ext_noAllocShim {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl) (plCanon : LinkPlacement) :
    (ins24Ext allocOps strDeallocOps memcmpOps plCanon).calls 2 3
      (V4CallSpec.ofCallSpecExact 3 0 0 btreeNoAllocShimCallSpec) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

theorem ins24Ext_alloc {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl) (plCanon : LinkPlacement)
    (b : B) (req : Nat) (hcan : allocOps.canAlloc b req) :
    (ins24Ext allocOps strDeallocOps memcmpOps plCanon).calls 3 4
      (V4CallSpec.ofCallSpecExact 4 2 1
        (btreeAllocCallSpec allocOps.pool allocOps.block allocOps.validAlloc allocOps.allocStep
          b req allocOps.allocStackNeed)) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, b, req, hcan, rfl⟩)))

theorem ins24Ext_memmove {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl) (plCanon : LinkPlacement)
    (base : BitVec 64) (srcBs : List (BitVec 8)) (shift : Nat) :
    (ins24Ext allocOps strDeallocOps memcmpOps plCanon).calls 4 2
      (V4CallSpec.ofCallSpecExact 2 3 0 (btreeMemmoveShiftRightCallSpec base srcBs shift)) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, base, srcBs, shift, rfl⟩))))

theorem ins24Ext_memcpy {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl) (plCanon : LinkPlacement)
    (srcBs : List (BitVec 8)) :
    (ins24Ext allocOps strDeallocOps memcmpOps plCanon).calls 5 2
      (V4CallSpec.ofCallSpecExact 2 3 0 (btreeMemcpyUninitCallSpec srcBs)) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, srcBs, rfl⟩))))

abbrev ins24Ctx {B : Type} (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp) :
    MidBlockCtx arm64V4Arch .erased where
  prog := ins24Prog
  ext := ins24Ext allocOps strDeallocOps memcmpOps plCanon
  cfg := cfg
  onExit := fun o _ => onExit o
  fn := btreeMap24x32Insert_l2
  ab := ab
  post := post

theorem ins24ExtSound {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (memOps : BTreeMemOps onExit pl)
    (hallocCtx : ctx ⊢ allocOps.Ctx)
    (hdeallocCtx : ctx ⊢ strDeallocOps.Ctx)
    (hmemcmpCtx : ctx ⊢ memcmpOps.Ctx)
    (hmemCtx : ctx ⊢ memOps.Ctx)
    (hMemcmpAddr : plCanon.symAddr btreeSymMemcmp = pl.resolveTarget memcmpOps.memcmpSym 0)
    (hDeallocAddr : plCanon.symAddr btreeSymDealloc = pl.resolveTarget strDeallocOps.deallocSym 0)
    (hNoAllocAddr : plCanon.symAddr btreeSymNoAllocShim = pl.symAddr allocOps.noAllocSym)
    (hAllocAddr : plCanon.symAddr btreeSymAlloc = pl.symAddr allocOps.allocSym)
    (hMemmoveAddr : plCanon.symAddr btreeSymMemmove = pl.symAddr memOps.memmoveSym)
    (hMemcpyAddr : plCanon.symAddr btreeSymMemcpy = pl.symAddr memOps.memcpySym) :
    Arm64ExtSound onExit ctx (ins24Ext allocOps strDeallocOps memcmpOps plCanon)
      (ins24StackOf allocOps.allocStackNeed strDeallocOps.deallocStackNeed memcmpOps.memcmpStackNeed)
      .sysv := by
  intro sym ccId calleeCc sig spec hCall hLookup hSig
  rcases hCall with ⟨rfl, rfl, dq1, dq2, bs1, bs2, rfl⟩ |
    ⟨rfl, rfl, b, ptr, sz, hsz, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, b, req, hcan, rfl⟩ |
    ⟨rfl, rfl, base, srcBs, shift, rfl⟩ |
    ⟨rfl, rfl, srcBs, rfl⟩
  · have hcc : calleeCc = aapcs64CallConv 3 1 0 0 false := by
      simp only [ins24Ext, ins24_cc1_eq, Option.some.injEq] at hLookup; exact hLookup.symm
    subst hcc
    have hsig : sig = CallSig.c 3 1 memcmpOps.memcmpStackNeed := by
      change callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) memcmpOps.memcmpStackNeed .sysv =
        some sig at hSig
      cases hSig; rfl
    subst hsig
    simp only [ins24Ext, hMemcmpAddr]
    exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
      (Entails.trans hmemcmpCtx (memcmpOps.memcmp_callSpec_fnSpecAt dq1 dq2 bs1 bs2))
  · have hcc : calleeCc = aapcs64CallConv 3 0 0 0 false := by
      simp only [ins24Ext, ins24_cc2_eq, Option.some.injEq] at hLookup; exact hLookup.symm
    subst hcc
    have hsig : sig = CallSig.c 3 0 strDeallocOps.deallocStackNeed := by
      change callConvToCallSig? (aapcs64CallConv 3 0 0 0 false) strDeallocOps.deallocStackNeed .sysv =
        some sig at hSig
      cases hSig; rfl
    subst hsig
    simp only [ins24Ext, hDeallocAddr]
    exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
      (Entails.trans hdeallocCtx (strDeallocOps.rust_dealloc_fnSpecAt b ptr sz hsz))
  · have hcc : calleeCc = aapcs64CallConv 0 0 0 0 false := by
      simp only [ins24Ext, ins24_cc3_eq, Option.some.injEq] at hLookup; exact hLookup.symm
    subst hcc
    have hsig : sig = CallSig.c 0 0 0 := by
      change callConvToCallSig? (aapcs64CallConv 0 0 0 0 false) 0 .sysv = some sig at hSig
      cases hSig; rfl
    subst hsig
    simp only [ins24Ext, hNoAllocAddr]
    exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
      (Entails.trans hallocCtx allocOps.no_alloc_shim_fnSpecAt)
  · have hcc : calleeCc = aapcs64CallConv 2 1 0 0 false := by
      simp only [ins24Ext, ins24_cc4_eq, Option.some.injEq] at hLookup; exact hLookup.symm
    subst hcc
    have hsig : sig = CallSig.c 2 1 allocOps.allocStackNeed := by
      change callConvToCallSig? (aapcs64CallConv 2 1 0 0 false) allocOps.allocStackNeed .sysv =
        some sig at hSig
      cases hSig; rfl
    subst hsig
    simp only [ins24Ext, hAllocAddr]
    exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
      (Entails.trans hallocCtx (allocOps.rust_alloc_fnSpecAt b req hcan))
  · have hcc : calleeCc = aapcs64CallConv 3 0 0 0 false := by
      simp only [ins24Ext, ins24_cc2_eq, Option.some.injEq] at hLookup; exact hLookup.symm
    subst hcc
    have hsig : sig = CallSig.c 3 0 0 := by
      change callConvToCallSig? (aapcs64CallConv 3 0 0 0 false) 0 .sysv = some sig at hSig
      cases hSig; rfl
    subst hsig
    simp only [ins24Ext, hMemmoveAddr]
    exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
      (Entails.trans hmemCtx (BTreeMemOps.memmove_shift_right_fnSpecAt memOps base srcBs shift))
  · have hcc : calleeCc = aapcs64CallConv 3 0 0 0 false := by
      simp only [ins24Ext, ins24_cc2_eq, Option.some.injEq] at hLookup; exact hLookup.symm
    subst hcc
    have hsig : sig = CallSig.c 3 0 0 := by
      change callConvToCallSig? (aapcs64CallConv 3 0 0 0 false) 0 .sysv = some sig at hSig
      cases hSig; rfl
    subst hsig
    simp only [ins24Ext, hMemcpyAddr]
    exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
      (Entails.trans hmemCtx (BTreeMemOps.memcpy_uninit_fnSpecAt memOps srcBs))

theorem ins24ProgLinked {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (hExt : Arm64ExtSound onExit ctx (ins24Ext allocOps strDeallocOps memcmpOps plCanon)
      (ins24StackOf allocOps.allocStackNeed strDeallocOps.deallocStackNeed memcmpOps.memcmpStackNeed)
      .sysv)
    (hCode : ctx ⊢ CodeAtomLoaded btreeMap24x32InsertCanonAtom plCanon)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded btreeMap24x32InsertCanonAtom btreeMap24x32Insert_hints plCanon)
    (hMemcmpNw : plCanon.isUndefWeakTarget (.sym btreeSymMemcmp false) = false)
    (hDeallocNw : plCanon.isUndefWeakTarget (.sym btreeSymDealloc false) = false)
    (hNoAllocNw : plCanon.isUndefWeakTarget (.sym btreeSymNoAllocShim false) = false)
    (hAllocNw : plCanon.isUndefWeakTarget (.sym btreeSymAlloc false) = false)
    (hMemmoveNw : plCanon.isUndefWeakTarget (.sym btreeSymMemmove false) = false)
    (hMemcpyNw : plCanon.isUndefWeakTarget (.sym btreeSymMemcpy false) = false) :
    Arm64ProgLinked onExit ctx ins24Prog (ins24Ext allocOps strDeallocOps memcmpOps plCanon)
      (ins24StackOf allocOps.allocStackNeed strDeallocOps.deallocStackNeed memcmpOps.memcmpStackNeed)
      .sysv := by
  refine (arm64ProgLinked_empty hExt).add (sym := 6) (cc := btreeMap24x32Insert_cc)
    (mf := MidFn.mk btreeMap24x32Insert_l2 0
      (FrameChunksAbLayout btreeMap24x32Insert_hints.frameSize btreeMap24x32Insert_hints.chunks))
    (by simp only [ins24Ext, ins24_cc0_eq, ins24_cc_eq]) ?_
  intro envCtx hSym _ hCC hCalls
  have hLower := btreeMap24x32Insert_lowerSoundWith_liveVeneers onExit plCanon ctx envCtx
    (Nat.max allocOps.allocStackNeed
      (Nat.max strDeallocOps.deallocStackNeed memcmpOps.memcmpStackNeed))
    (fun d => ins24StackOf allocOps.allocStackNeed strDeallocOps.deallocStackNeed
      memcmpOps.memcmpStackNeed d.sym)
    hCode hVen
    (by intro d hd
        simp only [btreeMap24x32Insert_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        · exact Nat.zero_le _
        · exact Nat.le_max_left _ _
        · exact Nat.zero_le _
        · exact Nat.zero_le _)
    (by intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [btreeMap24x32Insert_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨hMemcmpNw, ?_⟩
          simpa [ins24Ext, LinkPlacement.resolveTarget_sym_zero, btreeSymMemcmp] using
            hCalls 0 1 calleeCc sig spec hcc hsig hcall
        · refine ⟨hDeallocNw, ?_⟩
          simpa [ins24Ext, LinkPlacement.resolveTarget_sym_zero, btreeSymDealloc] using
            hCalls 1 2 calleeCc sig spec hcc hsig hcall
        · refine ⟨hNoAllocNw, ?_⟩
          simpa [ins24Ext, LinkPlacement.resolveTarget_sym_zero, btreeSymNoAllocShim] using
            hCalls 2 3 calleeCc sig spec hcc hsig hcall
        · refine ⟨hAllocNw, ?_⟩
          simpa [ins24Ext, LinkPlacement.resolveTarget_sym_zero, btreeSymAlloc] using
            hCalls 3 4 calleeCc sig spec hcc hsig hcall
        · refine ⟨hMemmoveNw, ?_⟩
          simpa [ins24Ext, LinkPlacement.resolveTarget_sym_zero, btreeSymMemmove] using
            hCalls 4 2 calleeCc sig spec hcc hsig hcall
        · refine ⟨hMemcpyNw, ?_⟩
          simpa [ins24Ext, LinkPlacement.resolveTarget_sym_zero, btreeSymMemcpy] using
            hCalls 5 2 calleeCc sig spec hcc hsig hcall)
  simpa only [ins24StackOf, ins24_frameSize_eq, ins24Ext] using hLower

/-! ## 2. External Call Wrappers & `bupd` Elimination Helpers -/

theorem ins24_wpBlk_bupd {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val)
    (hAbs : blockAbsorbsBupd btreeMap24x32Insert_l2 16 blkId false = true) :
    (|==> (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk blkId args) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk blkId args :=
  wpBlockTerm_bupd_of_absorbs (A := arm64V4Arch) (fun h => by cases h) hAbs

theorem ins24_wpBlk_bupd_left {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val) (P Q F : SepProp)
    (hAbs : blockAbsorbsBupd btreeMap24x32Insert_l2 16 blkId false = true)
    (hUpd : P ⊢ |==> Q)
    (hCont : (Q ∗ F) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk blkId args) :
    (P ∗ F) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk blkId args :=
  Entails.trans (sepConj_mono hUpd (bupd_intro F)) <|
  Entails.trans (bupd_sepConj Q F) <|
  Entails.trans (bupd_mono hCont)
    (ins24_wpBlk_bupd allocOps strDeallocOps memcmpOps plCanon cfg ab post blkId args hAbs)

theorem ins24_call_memcmp {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8))
    (argVars : List VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    (F : SepProp)
    (hArgs : envGetList env argVars =
      [.int .w64 p1, .int .w64 p2, .int .w64 (BitVec.ofNat 64 bs1.length)])
    (hEqLen : bs1.length = bs2.length) (hLt : bs1.length < 2 ^ 63)
    (hp1 : p1.toNat + bs1.length ≤ 2 ^ 64) (hp2 : p2.toNat + bs1.length ≤ 2 ^ 64)
    (hCont : ∀ ret0 : BitVec 64,
      let w0 := ret0.truncate 32
      (w0 = 0#32 ↔ bs1 = bs2) →
      (w0.toInt < 0 ↔ lexBytesCmp bs1 bs2 = .lt) →
      (0 < w0.toInt ↔ lexBytesCmp bs1 bs2 = .gt) →
      (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2 ∗ F) ⊢
        wpOps (progArch arm64V4Arch .erased ins24Prog
            (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
          .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg ab (fun o _ => onExit o)
          rest (.int .w64 ret0 :: env) k) :
    (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2 ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased ins24Prog
          (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
        .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg ab (fun o _ => onExit o)
        (.call 0 1 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := ins24Prog)
    (ext := ins24Ext allocOps strDeallocOps memcmpOps plCanon)
    (F := F) (by decide)
    (ins24Ext_memcmp allocOps strDeallocOps memcmpOps plCanon dq1 dq2 bs1 bs2) ?_ ?_
  · rw [hArgs]
    change (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2 ∗ F) ⊢ _
    dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, matchGprList,
      btreeMemcmpCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD,
      List.map, AbiVal.as64, Val.as64]
    refine Entails.trans (by sep_perm : _ ⊢ (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ∗ F) ?_
    refine sepConj_mono_left _ ?_
    exact pure_sepConj_intro_left
      ⟨by simp [Nat.mod_eq_of_lt (by omega : bs1.length < 2 ^ 64)], hEqLen, hLt, hp1, by omega⟩
      Entails.rfl
  · intro rets
    rw [hArgs]
    cases rets with
    | nil =>
      change (⌜False⌝ ∗ F) ⊢ _
      exact pure_sepConj_elim_left False.elim
    | cons r rs =>
      cases r with
      | int w ret0 =>
        cases w with
        | w64 =>
          cases rs with
          | cons _ _ =>
            change (⌜False⌝ ∗ F) ⊢ _
            exact pure_sepConj_elim_left False.elim
          | nil =>
            change ((⌜(ret0.truncate 32 = 0#32 ↔ bs1 = bs2) ∧
              ((ret0.truncate 32).toInt < 0 ↔ lexBytesCmp bs1 bs2 = .lt) ∧
              (0 < (ret0.truncate 32).toInt ↔ lexBytesCmp bs1 bs2 = .gt)⌝ ∗
              ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ∗ F) ⊢ _
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜(ret0.truncate 32 = 0#32 ↔ bs1 = bs2) ∧
                ((ret0.truncate 32).toInt < 0 ↔ lexBytesCmp bs1 bs2 = .lt) ∧
                (0 < (ret0.truncate 32).toInt ↔ lexBytesCmp bs1 bs2 = .gt)⌝ ∗
              (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2 ∗ F)) ?_
            exact pure_sepConj_elim_left fun ⟨h0, hlt, hgt⟩ => hCont ret0 h0 hlt hgt
        | w8 | w16 | w32 =>
          change (⌜False⌝ ∗ F) ⊢ _
          exact pure_sepConj_elim_left False.elim
      | v128 _ | bool _ =>
        change (⌜False⌝ ∗ F) ⊢ _
        exact pure_sepConj_elim_left False.elim

theorem ins24_call_strDealloc {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (b : B) (ptr : BitVec 64) (sz : Nat) (hsz : 1 ≤ sz)
    (argVars : List VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    (F : SepProp)
    (hArgs : envGetList env argVars =
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 sz), .int .w64 1#64])
    (hCont : ∀ b' : B, strDeallocOps.deallocStep b sz b' →
      (strDeallocOps.pool b' ∗ F) ⊢
        wpOps (progArch arm64V4Arch .erased ins24Prog
            (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
          .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg ab (fun o _ => onExit o)
          rest env k) :
    (ptsToUninit ptr sz ∗ strDeallocOps.block ptr sz ∗ strDeallocOps.pool b ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased ins24Prog
          (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
        .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg ab (fun o _ => onExit o)
        (.call 1 2 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := ins24Prog)
    (ext := ins24Ext allocOps strDeallocOps memcmpOps plCanon)
    (F := F) (by decide)
    (ins24Ext_strDealloc allocOps strDeallocOps memcmpOps plCanon b ptr sz hsz) ?_ ?_
  · rw [hArgs]
    change (ptsToUninit ptr sz ∗ strDeallocOps.block ptr sz ∗ strDeallocOps.pool b ∗ F) ⊢ _
    dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, matchGprList,
      btreeStrDeallocCallSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD,
      List.map, AbiVal.as64, Val.as64]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit ptr sz ∗ strDeallocOps.block ptr sz ∗ strDeallocOps.pool b) ∗ F) ?_
    refine sepConj_mono_left _ ?_
    exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, hsz⟩ Entails.rfl
  · intro rets
    rw [hArgs]
    cases rets with
    | cons _ _ =>
      change (⌜False⌝ ∗ F) ⊢ _
      exact pure_sepConj_elim_left False.elim
    | nil =>
      change ((∃ₛ b' : B, ⌜strDeallocOps.deallocStep b sz b'⌝ ∗ strDeallocOps.pool b') ∗ F) ⊢ _
      simp only [List.reverse_nil, List.nil_append]
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun b' => ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜strDeallocOps.deallocStep b sz b'⌝ ∗ (strDeallocOps.pool b' ∗ F)) ?_
      exact pure_sepConj_elim_left fun hstep => hCont b' hstep

theorem ins24_call_no_alloc_shim {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (argVars : List VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    (F : SepProp)
    (hArgs : envGetList env argVars = [])
    (hCont : F ⊢
      wpOps (progArch arm64V4Arch .erased ins24Prog
          (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
        .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg ab (fun o _ => onExit o)
        rest env k) :
    F ⊢
      wpOps (progArch arm64V4Arch .erased ins24Prog
          (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
        .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg ab (fun o _ => onExit o)
        (.call 2 3 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := ins24Prog)
    (ext := ins24Ext allocOps strDeallocOps memcmpOps plCanon)
    (F := F) (by decide)
    (ins24Ext_noAllocShim allocOps strDeallocOps memcmpOps plCanon) ?_ ?_
  · rw [hArgs]
    change F ⊢ (emp ∗ F)
    sep_perm
  · intro rets
    rw [hArgs]
    cases rets with
    | cons _ _ =>
      change (⌜False⌝ ∗ F) ⊢ _
      exact pure_sepConj_elim_left False.elim
    | nil =>
      change (emp ∗ F) ⊢ _
      simp only [List.reverse_nil, List.nil_append]
      exact Entails.trans (by sep_perm) hCont

theorem ins24_call_alloc {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (b : B) (req : Nat) (hcan : allocOps.canAlloc b req)
    (argVars : List VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    (F : SepProp)
    (hArgs : envGetList env argVars = [.int .w64 (BitVec.ofNat 64 req), .int .w64 8#64])
    (hCont : ∀ (ptr : BitVec 64) (b' : B),
      allocOps.validAlloc ptr req → allocOps.allocStep b req b' →
      (allocOps.block ptr req ∗ ptsToUninit ptr req ∗ allocOps.pool b' ∗ F) ⊢
        wpOps (progArch arm64V4Arch .erased ins24Prog
            (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
          .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg ab (fun o _ => onExit o)
          rest (.int .w64 ptr :: env) k) :
    (allocOps.pool b ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased ins24Prog
          (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
        .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg ab (fun o _ => onExit o)
        (.call 3 4 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := ins24Prog)
    (ext := ins24Ext allocOps strDeallocOps memcmpOps plCanon)
    (F := F) (by decide)
    (ins24Ext_alloc allocOps strDeallocOps memcmpOps plCanon b req hcan) ?_ ?_
  · rw [hArgs]
    change (allocOps.pool b ∗ F) ⊢
      ((⌜BitVec.ofNat 64 req = BitVec.ofNat 64 req ∧ (8#64 : BitVec 64) = 8#64⌝ ∗ allocOps.pool b) ∗ F)
    refine sepConj_mono_left _ ?_
    exact pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl
  · intro rets
    rw [hArgs]
    cases rets with
    | nil =>
      change (⌜False⌝ ∗ F) ⊢ _
      exact pure_sepConj_elim_left False.elim
    | cons r rs =>
      cases r with
      | int w ptr =>
        cases w with
        | w64 =>
          cases rs with
          | cons _ _ =>
            change (⌜False⌝ ∗ F) ⊢ _
            exact pure_sepConj_elim_left False.elim
          | nil =>
            change ((∃ₛ b' : B, ⌜allocOps.validAlloc ptr req ∧ allocOps.allocStep b req b'⌝ ∗
              allocOps.block ptr req ∗ ptsToUninit ptr req ∗ allocOps.pool b') ∗ F) ⊢ _
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
            rw [sepExists_sepConj_left]
            refine sepExists_elim fun b' => ?_
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜allocOps.validAlloc ptr req ∧ allocOps.allocStep b req b'⌝ ∗
              (allocOps.block ptr req ∗ ptsToUninit ptr req ∗ allocOps.pool b' ∗ F)) ?_
            exact pure_sepConj_elim_left fun ⟨hvalid, hstep⟩ => hCont ptr b' hvalid hstep
        | w8 | w16 | w32 =>
          change (⌜False⌝ ∗ F) ⊢ _
          exact pure_sepConj_elim_left False.elim
      | v128 _ | bool _ =>
        change (⌜False⌝ ∗ F) ⊢ _
        exact pure_sepConj_elim_left False.elim

theorem ins24_call_memmove {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (base : BitVec 64) (srcBs : List (BitVec 8)) (shift : Nat)
    (argVars : List VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    (F : SepProp)
    (hArgs : envGetList env argVars =
      [.int .w64 (base + BitVec.ofNat 64 shift), .int .w64 base,
       .int .w64 (BitVec.ofNat 64 srcBs.length)])
    (hLenLt : srcBs.length < 2 ^ 63)
    (hBound : base.toNat + (srcBs.length + shift) ≤ 2 ^ 64)
    (hCont : ∀ stale : List (BitVec 8), stale.length = shift →
      (ptsTo base .full stale ∗ ptsTo (base + BitVec.ofNat 64 shift) .full srcBs ∗ F) ⊢
        wpOps (progArch arm64V4Arch .erased ins24Prog
            (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
          .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg ab (fun o _ => onExit o)
          rest env k) :
    (ptsTo base .full srcBs ∗ ptsToUninit (base + BitVec.ofNat 64 srcBs.length) shift ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased ins24Prog
          (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
        .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg ab (fun o _ => onExit o)
        (.call 4 2 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := ins24Prog)
    (ext := ins24Ext allocOps strDeallocOps memcmpOps plCanon)
    (F := F) (by decide)
    (ins24Ext_memmove allocOps strDeallocOps memcmpOps plCanon base srcBs shift) ?_ ?_
  · rw [hArgs]
    change (ptsTo base .full srcBs ∗ ptsToUninit (base + BitVec.ofNat 64 srcBs.length) shift ∗ F) ⊢ _
    dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, matchGprList,
      btreeMemmoveShiftRightCallSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD,
      List.map, AbiVal.as64, Val.as64]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo base .full srcBs ∗ ptsToUninit (base + BitVec.ofNat 64 srcBs.length) shift) ∗ F) ?_
    refine sepConj_mono_left _ ?_
    exact pure_sepConj_intro_left
      ⟨rfl, rfl, by simp [Nat.mod_eq_of_lt (by omega : srcBs.length < 2 ^ 64)], hLenLt, hBound⟩
      Entails.rfl
  · intro rets
    rw [hArgs]
    cases rets with
    | cons _ _ =>
      change (⌜False⌝ ∗ F) ⊢ _
      exact pure_sepConj_elim_left False.elim
    | nil =>
      change ((∃ₛ stale : List (BitVec 8),
        ⌜stale.length = shift⌝ ∗ ptsTo base .full stale ∗
        ptsTo (base + BitVec.ofNat 64 shift) .full srcBs) ∗ F) ⊢ _
      simp only [List.reverse_nil, List.nil_append]
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun stale => ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜stale.length = shift⌝ ∗
        (ptsTo base .full stale ∗ ptsTo (base + BitVec.ofNat 64 shift) .full srcBs ∗ F)) ?_
      exact pure_sepConj_elim_left fun hLen => hCont stale hLen

theorem ins24_call_memcpy {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (dst src : BitVec 64) (srcBs : List (BitVec 8))
    (argVars : List VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    (F : SepProp)
    (hArgs : envGetList env argVars =
      [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 srcBs.length)])
    (hLenLt : srcBs.length < 2 ^ 64)
    (hDstBnd : dst.toNat + srcBs.length ≤ 2 ^ 64) (hSrcBnd : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hCont :
      (ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ F) ⊢
        wpOps (progArch arm64V4Arch .erased ins24Prog
            (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
          .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg ab (fun o _ => onExit o)
          rest env k) :
    (ptsToUninit dst srcBs.length ∗ ptsTo src .full srcBs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased ins24Prog
          (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
        .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg ab (fun o _ => onExit o)
        (.call 5 2 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := ins24Prog)
    (ext := ins24Ext allocOps strDeallocOps memcmpOps plCanon)
    (F := F) (by decide)
    (ins24Ext_memcpy allocOps strDeallocOps memcmpOps plCanon srcBs) ?_ ?_
  · rw [hArgs]
    change (ptsToUninit dst srcBs.length ∗ ptsTo src .full srcBs ∗ F) ⊢ _
    dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, matchGprList,
      btreeMemcpyUninitCallSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD,
      List.map, AbiVal.as64, Val.as64]
    have hToNat : (BitVec.ofNat 64 srcBs.length).toNat = srcBs.length := by
      simp [Nat.mod_eq_of_lt hLenLt]
    rw [hToNat]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit dst srcBs.length ∗ ptsTo src .full srcBs) ∗ F) ?_
    refine sepConj_mono_left _ ?_
    exact pure_sepConj_intro_left ⟨rfl, hDstBnd, hSrcBnd⟩ Entails.rfl
  · intro rets
    rw [hArgs]
    cases rets with
    | cons _ _ =>
      change (⌜False⌝ ∗ F) ⊢ _
      exact pure_sepConj_elim_left False.elim
    | nil =>
      change ((ptsTo dst .full srcBs ∗ ptsTo src .full srcBs) ∗ F) ⊢ _
      simp only [List.reverse_nil, List.nil_append]
      exact Entails.trans (by sep_perm) hCont

/-! ## 3. Stack-Frame (`256` B Local Alloca) Helpers -/

@[expose] def ins24Slot8 (p : BitVec 64) : Option (BitVec 64) → SepProp
  | none => ptsToUninit p 8
  | some v => ptsToU64 p .full v

@[expose] def ins24Slot16 (p : BitVec 64) : Option (BitVec 128) → SepProp
  | none => ptsToUninit p 16
  | some v => ptsToU128 p .full v

theorem ins24Slot8_to_uninit (p : BitVec 64) : ∀ o : Option (BitVec 64),
    ins24Slot8 p o ⊢ |==> ptsToUninit p 8
  | none => bupd_intro _
  | some v => ptsToU64_to_uninit p v

theorem ins24Slot16_to_uninit (p : BitVec 64) : ∀ o : Option (BitVec 128),
    ins24Slot16 p o ⊢ |==> ptsToUninit p 16
  | none => bupd_intro _
  | some v => ptsToU128_to_uninit p v

@[expose] def ins24Slot48 (p : BitVec 64) (o0 o1 o2 : Option (BitVec 128)) : SepProp :=
  ins24Slot16 p o0 ∗ ins24Slot16 (p + 16#64) o1 ∗ ins24Slot16 (p + 32#64) o2

theorem ins24Slot48_to_uninit (p : BitVec 64) (o0 o1 o2 : Option (BitVec 128)) :
    ins24Slot48 p o0 o1 o2 ⊢ |==> ptsToUninit p 48 := by
  unfold ins24Slot48
  refine Entails.trans (sepConj_mono (ins24Slot16_to_uninit p o0)
    (sepConj_mono (ins24Slot16_to_uninit (p + 16#64) o1) (ins24Slot16_to_uninit (p + 32#64) o2))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) ?_
  refine bupd_mono (Entails.of_eq ?_)
  have h1 := ptsToUninit_split p 32 16 (by decide)
  have h2 := ptsToUninit_split p 16 16 (by decide)
  rw [h1, h2]; apply Entails.antisymm <;> sep_perm

/-- The 48-byte `0..48` header region of the 256-byte local stack frame (`6 × u64`). -/
@[expose] def ins24FrameHdr (ab0 : BitVec 64)
    (s0 s1 s2 s3 s4 s5 : Option (BitVec 64)) : SepProp :=
  ins24Slot8 ab0 s0 ∗
  ins24Slot8 (ab0 + 8#64) s1 ∗
  ins24Slot8 (ab0 + 16#64) s2 ∗
  ins24Slot8 (ab0 + 24#64) s3 ∗
  ins24Slot8 (ab0 + 32#64) s4 ∗
  ins24Slot8 (ab0 + 40#64) s5

/-- Full 256-byte local stack frame split into header slots (`0..48`), four 48-byte vector staging
    slots (`48..240`), and the trailing unused 16 bytes (`240..256`). -/
@[expose] def ins24Frame (ab0 : BitVec 64)
    (s0 s1 s2 s3 s4 s5 : Option (BitVec 64))
    (a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2 : Option (BitVec 128)) : SepProp :=
  ins24FrameHdr ab0 s0 s1 s2 s3 s4 s5 ∗
  ins24Slot48 (ab0 + 48#64) a0 a1 a2 ∗
  ins24Slot48 (ab0 + 96#64) b0 b1 b2 ∗
  ins24Slot48 (ab0 + 144#64) c0 c1 c2 ∗
  ins24Slot48 (ab0 + 192#64) d0 d1 d2 ∗
  ptsToUninit (ab0 + 240#64) 16

/-- Any 256-byte `ptsToUninit ab0 256` equals `ins24Frame` with all `none` slots. -/
theorem ptsToUninit_256_eq_ins24Frame (ab0 : BitVec 64) :
    ptsToUninit ab0 256 =
      ins24Frame ab0 none none none none none none
        none none none none none none none none none none none none := by
  have h240 := ptsToUninit_split ab0 240 16 (by decide)
  have h192 := ptsToUninit_split ab0 192 48 (by decide)
  have h144 := ptsToUninit_split ab0 144 48 (by decide)
  have h96 := ptsToUninit_split ab0 96 48 (by decide)
  have h48 := ptsToUninit_split ab0 48 48 (by decide)
  have h40 := ptsToUninit_split ab0 40 8 (by decide)
  have h32 := ptsToUninit_split ab0 32 8 (by decide)
  have h24 := ptsToUninit_split ab0 24 8 (by decide)
  have h16 := ptsToUninit_split ab0 16 8 (by decide)
  have h8 := ptsToUninit_split ab0 8 8 (by decide)
  have hs48 (p : BitVec 64) : ptsToUninit p 48 = ins24Slot48 p none none none := by
    have a := ptsToUninit_split p 32 16 (by decide)
    have b := ptsToUninit_split p 16 16 (by decide)
    rw [a, b]; dsimp only [ins24Slot48, ins24Slot16]; apply Entails.antisymm <;> sep_perm
  rw [h240, h192, h144, h96, h48, h40, h32, h24, h16, h8,
    hs48 (ab0 + 48#64), hs48 (ab0 + 96#64), hs48 (ab0 + 144#64), hs48 (ab0 + 192#64)]
  dsimp only [ins24Frame, ins24FrameHdr, ins24Slot8]
  apply Entails.antisymm <;> sep_perm

theorem ins24FrameHdr_to_uninit (ab0 : BitVec 64)
    (s0 s1 s2 s3 s4 s5 : Option (BitVec 64)) :
    ins24FrameHdr ab0 s0 s1 s2 s3 s4 s5 ⊢ |==> ptsToUninit ab0 48 := by
  unfold ins24FrameHdr
  refine Entails.trans (sepConj_mono (ins24Slot8_to_uninit ab0 s0)
    (sepConj_mono (ins24Slot8_to_uninit (ab0 + 8#64) s1)
      (sepConj_mono (ins24Slot8_to_uninit (ab0 + 16#64) s2)
        (sepConj_mono (ins24Slot8_to_uninit (ab0 + 24#64) s3)
          (sepConj_mono (ins24Slot8_to_uninit (ab0 + 32#64) s4)
            (ins24Slot8_to_uninit (ab0 + 40#64) s5)))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (bupd_sepConj _ _)))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) ?_
  refine bupd_mono (Entails.of_eq ?_)
  have h40 := ptsToUninit_split ab0 40 8 (by decide)
  have h32 := ptsToUninit_split ab0 32 8 (by decide)
  have h24 := ptsToUninit_split ab0 24 8 (by decide)
  have h16 := ptsToUninit_split ab0 16 8 (by decide)
  have h8 := ptsToUninit_split ab0 8 8 (by decide)
  rw [h40, h32, h24, h16, h8]; apply Entails.antisymm <;> sep_perm

theorem midAllocaRes_ins24_eq (ab : AllocaId → BitVec 64) :
    midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab =
      (⌜(ab 0).toNat + 256 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 256) := by
  have h1 : btreeMap24x32Insert_l2.allocas = [{ size := 256, align := 16 }] := rfl
  rw [h1]
  simp only [midAllocaRes, midAllocaResAux]
  change (⌜(ab 0).toNat + 256 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 256 ∗ emp)) = _
  rw [sepConj_emp]

theorem ins24Frame_to_allocaRes (ab : AllocaId → BitVec 64)
    (hAb : (ab 0).toNat + 256 ≤ 2 ^ 64)
    (s0 s1 s2 s3 s4 s5 : Option (BitVec 64))
    (a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2 : Option (BitVec 128)) :
    ins24Frame (ab 0) s0 s1 s2 s3 s4 s5 a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2 ⊢
      |==> midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab := by
  rw [midAllocaRes_ins24_eq]
  refine Entails.trans ?_ (bupd_mono (pure_sepConj_intro_left hAb Entails.rfl))
  unfold ins24Frame
  refine Entails.trans (sepConj_mono (ins24FrameHdr_to_uninit (ab 0) s0 s1 s2 s3 s4 s5)
    (sepConj_mono (ins24Slot48_to_uninit (ab 0 + 48#64) a0 a1 a2)
      (sepConj_mono (ins24Slot48_to_uninit (ab 0 + 96#64) b0 b1 b2)
        (sepConj_mono (ins24Slot48_to_uninit (ab 0 + 144#64) c0 c1 c2)
          (sepConj_mono (ins24Slot48_to_uninit (ab 0 + 192#64) d0 d1 d2)
            (bupd_intro _)))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (bupd_sepConj _ _)))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) ?_
  refine bupd_mono (Entails.of_eq ?_)
  have h240 := ptsToUninit_split (ab 0) 240 16 (by decide)
  have h192 := ptsToUninit_split (ab 0) 192 48 (by decide)
  have h144 := ptsToUninit_split (ab 0) 144 48 (by decide)
  have h96 := ptsToUninit_split (ab 0) 96 48 (by decide)
  have h48 := ptsToUninit_split (ab 0) 48 48 (by decide)
  rw [h240, h192, h144, h96, h48]; apply Entails.antisymm <;> sep_perm

/-! ## 4. `24x32` Node Layout, Byte, & Comparison Helpers -/

theorem ptsToUninit_632_split_leaf (p : BitVec 64) :
    ptsToUninit p 632 =
      (ptsToUninit p 352 ∗
       ptsToUninit (p + 0x160#64) 8 ∗
       ptsToUninit (p + 0x168#64) 264 ∗
       ptsToUninit (p + 0x270#64) 2 ∗
       ptsToUninit (p + 0x272#64) 2 ∗
       ptsToUninit (p + 0x274#64) 4) := by
  have h1 := ptsToUninit_split p 0x274 4 (by decide)
  have h2 := ptsToUninit_split p 0x272 2 (by decide)
  have h3 := ptsToUninit_split p 0x270 2 (by decide)
  have h4 := ptsToUninit_split p 0x168 264 (by decide)
  have h5 := ptsToUninit_split p 0x160 8 (by decide)
  rw [h1, h2, h3, h4, h5]
  apply Entails.antisymm <;> sep_perm

theorem ptsToUninit_728_split_internal (p : BitVec 64) :
    ptsToUninit p 728 =
      (ptsToUninit p 352 ∗
       ptsToUninit (p + 0x160#64) 8 ∗
       ptsToUninit (p + 0x168#64) 264 ∗
       ptsToUninit (p + 0x270#64) 2 ∗
       ptsToUninit (p + 0x272#64) 2 ∗
       ptsToUninit (p + 0x274#64) 4 ∗
       ptsToUninit (p + 0x278#64) 96) := by
  have h0 := ptsToUninit_split p 632 96 (by decide)
  rw [h0, ptsToUninit_632_split_leaf p]
  apply Entails.antisymm <;> sep_perm

theorem ptsTo_24_split_u64_u64_u64 {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 24) :
    ptsTo p .full bs =
      (ptsToU64 p .full (AsmCore.word64OfBytesLE bs 0) ∗
       ptsToU64 (p + 8#64) .full (AsmCore.word64OfBytesLE bs 8) ∗
       ptsToU64 (p + 16#64) .full (AsmCore.word64OfBytesLE bs 16)) := by
  have hlen1 : (bs.take 8).length = 8 := by simp [h]
  have hlen2 : ((bs.drop 8).take 8).length = 8 := by simp [h]
  have hlen3 : ((bs.drop 8).drop 8).length = 8 := by simp [h]
  have hsp1 := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 8) (bs2 := bs.drop 8)
    (by simp [h])
  have hsp2 := ptsTo_append (addr := p + 8#64) (dq := .full)
    (bs1 := (bs.drop 8).take 8) (bs2 := (bs.drop 8).drop 8) (by simp [h])
  have heq1 : AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs 0) = bs.take 8 := by
    have := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
    simpa using this
  have heq2 : AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs 8) = (bs.drop 8).take 8 :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 8) (by omega)
  have heq3 : AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs 16) = (bs.drop 8).drop 8 := by
    have := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 16) (by omega)
    have hd : (bs.drop 16).take 8 = (bs.drop 8).drop 8 := by
      rw [List.drop_drop]; simp [List.take_of_length_le (by simp [h] : (bs.drop 16).length ≤ 8)]
    rw [← hd]; exact this
  conv => lhs; rw [← List.take_append_drop 8 bs]
  rw [hsp1, hlen1]
  conv => lhs; rw [← List.take_append_drop 8 (bs.drop 8)]
  rw [hsp2, hlen2]
  have ha : (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 := by bv_omega
  rw [ha]
  change (ptsTo p .full (bs.take 8) ∗ ptsTo (p + 8#64) .full ((bs.drop 8).take 8) ∗
    ptsTo (p + 16#64) .full ((bs.drop 8).drop 8)) = _
  rw [← heq1, ← heq2, ← heq3]
  rfl

theorem ptsTo_24_split_u64_v128 {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 24) :
    ptsTo p .full bs =
      (ptsToU64 p .full (AsmCore.word64OfBytesLE bs 0) ∗
       ptsToU128 (p + 8#64) .full (AsmCore.word128OfBytesLE bs 8)) := by
  have hlen1 : (bs.take 8).length = 8 := by simp [h]
  have hsp := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 8) (bs2 := bs.drop 8)
    (by simp [h])
  have heq1 : AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs 0) = bs.take 8 := by
    have := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
    simpa using this
  have heq2 : AsmCore.leBytes128 (AsmCore.word128OfBytesLE bs 8) = bs.drop 8 := by
    have := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 8) (by omega)
    have hd : (bs.drop 8).take 16 = bs.drop 8 :=
      List.take_of_length_le (by simp [h])
    rw [← hd]; exact this
  conv => lhs; rw [← List.take_append_drop 8 bs]
  rw [hsp, hlen1]
  change (ptsTo p .full (bs.take 8) ∗ ptsTo (p + 8#64) .full (bs.drop 8)) = _
  rw [← heq1, ← heq2]; rfl

theorem ptsTo_24_join_u64_v128 (p : BitVec 64) (w0 : BitVec 64) (hi : BitVec 128) :
    (ptsToU64 p .full w0 ∗ ptsToU128 (p + 8#64) .full hi) =
      ptsTo p .full (AsmCore.leBytes64 w0 ++ AsmCore.leBytes128 hi) := by
  have hl0 : (AsmCore.leBytes64 w0).length = 8 := by simp [AsmCore.leBytes64]
  have hl1 : (AsmCore.leBytes128 hi).length = 16 := by simp [AsmCore.leBytes128]
  have hsp := ptsTo_append (addr := p) (dq := .full)
    (bs1 := AsmCore.leBytes64 w0) (bs2 := AsmCore.leBytes128 hi) (by omega)
  rw [hsp, hl0]; rfl

theorem ptsTo_24_join_u64_u64_u64 (p : BitVec 64) (w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) =
      ptsTo p .full (AsmCore.leBytes64 w0 ++ AsmCore.leBytes64 w1 ++ AsmCore.leBytes64 w2) := by
  have hl0 : (AsmCore.leBytes64 w0).length = 8 := by simp [AsmCore.leBytes64]
  have hl1 : (AsmCore.leBytes64 w1).length = 8 := by simp [AsmCore.leBytes64]
  have hl2 : (AsmCore.leBytes64 w2).length = 8 := by simp [AsmCore.leBytes64]
  have hl01 : (AsmCore.leBytes64 w0 ++ AsmCore.leBytes64 w1).length = 16 := by simp [hl0, hl1]
  have h1 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := AsmCore.leBytes64 w0 ++ AsmCore.leBytes64 w1) (bs2 := AsmCore.leBytes64 w2) (by omega)
  have h2 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := AsmCore.leBytes64 w0) (bs2 := AsmCore.leBytes64 w1) (by omega)
  rw [h1, hl01, h2, hl0]
  apply Entails.antisymm <;> sep_perm

theorem rawKeyNoNiche_add_one_ne_zero {bs : List (BitVec 8)} (h : rawKeyNoNiche bs) :
    AsmCore.word64OfBytesLE bs 0 + 1#64 ≠ 0#64 := by
  unfold rawKeyNoNiche at h
  intro h0
  apply h.2
  bv_omega

theorem cap_add_one_ne_zero {cap : BitVec 64} (hlt : cap.toNat < 2 ^ 63) :
    cap + 1#64 ≠ 0#64 := by
  intro h0; bv_omega

/-- Exact AArch64 `blk 4` `memcmp` + length-tiebreak comparison code lemma:
    `w0` is the signed `i32` return of `memcmp(k, curK, min(k.len, curK.len))`,
    `lenDiff = kLen - curKLen` (both `< 2^63`). -/
theorem btree_str_cmp_code_eq (k curK : List (BitVec 8)) (ret0 : BitVec 64)
    (hkLt : k.length < 2 ^ 63) (hcLt : curK.length < 2 ^ 63)
    (h0 : ret0.truncate 32 = 0#32 ↔
      k.take (min k.length curK.length) = curK.take (min k.length curK.length))
    (hLt : (ret0.truncate 32).toInt < 0 ↔
      lexBytesCmp (k.take (min k.length curK.length)) (curK.take (min k.length curK.length)) = .lt)
    (hGt : 0 < (ret0.truncate 32).toInt ↔
      lexBytesCmp (k.take (min k.length curK.length)) (curK.take (min k.length curK.length)) = .gt) :
    let w0 := ret0.truncate 32
    let sx : BitVec 64 := w0.signExtend 64
    let lenDiff : BitVec 64 := BitVec.ofNat 64 k.length - BitVec.ofNat 64 curK.length
    let x8 : BitVec 64 := if w0 == 0#32 then lenDiff else sx
    let w8 : BitVec 32 := if (0#64 : BitVec 64).slt x8 then 1#32 else 0#32
    let res : BitVec 32 := (if x8.slt 0#64 then ~~~(0#32 : BitVec 32) else w8) &&& 0xff#32
    (lexBytesCmp k curK = .gt → res = 1#32) ∧
    (lexBytesCmp k curK = .eq → res = 0#32) ∧
    (lexBytesCmp k curK = .lt → res = 0xff#32) := by
  intro w0 sx lenDiff x8 w8 res
  have hSxToInt : sx.toInt = w0.toInt := by
    exact BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)
  have hDiffToInt : lenDiff.toInt = (k.length : Int) - (curK.length : Int) := by
    have hk64 : (BitVec.ofNat 64 k.length).toNat = k.length :=
      Nat.mod_eq_of_lt (by omega)
    have hc64 : (BitVec.ofNat 64 curK.length).toNat = curK.length :=
      Nat.mod_eq_of_lt (by omega)
    dsimp only [lenDiff]
    rw [BitVec.toInt_eq_toNat_cond]
    split
    · rename_i hcond
      rw [BitVec.toNat_sub, hk64, hc64] at hcond ⊢
      by_cases hle : curK.length ≤ k.length
      · have : (2 ^ 64 - curK.length + k.length) % 2 ^ 64 = k.length - curK.length := by omega
        omega
      · have : (2 ^ 64 - curK.length + k.length) % 2 ^ 64 = 2 ^ 64 - curK.length + k.length := by omega
        omega
    · rename_i hcond
      rw [BitVec.toNat_sub, hk64, hc64] at hcond ⊢
      by_cases hle : curK.length ≤ k.length
      · have : (2 ^ 64 - curK.length + k.length) % 2 ^ 64 = k.length - curK.length := by omega
        omega
      · have : (2 ^ 64 - curK.length + k.length) % 2 ^ 64 = 2 ^ 64 - curK.length + k.length := by omega
        omega
  have hSlt0 : x8.slt 0#64 = decide (x8.toInt < 0) := by
    simp [BitVec.slt]
  have hSgt0 : (0#64 : BitVec 64).slt x8 = decide (0 < x8.toInt) := by
    simp [BitVec.slt]
  have hPrefix := lexBytesCmp_eq_prefix_then_len k curK
  have hSign :
      (lexBytesCmp k curK = .gt → 0 < x8.toInt) ∧
      (lexBytesCmp k curK = .eq → x8.toInt = 0) ∧
      (lexBytesCmp k curK = .lt → x8.toInt < 0) := by
    cases hpc : lexBytesCmp (k.take (min k.length curK.length)) (curK.take (min k.length curK.length)) with
    | eq =>
      have hw0 : w0 = 0#32 := h0.mpr ((lexBytesCmp_eq_iff _ _).mp hpc)
      have hx8 : x8 = lenDiff := by simp [x8, hw0]
      rw [hpc] at hPrefix
      dsimp only at hPrefix
      rw [hx8, hDiffToInt]
      refine ⟨fun hgt => ?_, fun heq => ?_, fun hlt => ?_⟩
      · rw [hPrefix] at hgt
        simp only [compare, compareOfLessAndEq] at hgt
        split at hgt
        · cases hgt
        · split at hgt
          · cases hgt
          · omega
      · rw [hPrefix] at heq
        simp only [compare, compareOfLessAndEq] at heq
        split at heq
        · cases heq
        · split at heq
          · omega
          · cases heq
      · rw [hPrefix] at hlt
        simp only [compare, compareOfLessAndEq] at hlt
        split at hlt
        · omega
        · split at hlt <;> cases hlt
    | lt =>
      have hw0lt : w0.toInt < 0 := hLt.mpr hpc
      have hw0ne : w0 ≠ 0#32 := by
        intro heq; rw [heq] at hw0lt; simp at hw0lt
      have hx8 : x8 = sx := by simp [x8, hw0ne]
      rw [hpc] at hPrefix
      dsimp only at hPrefix
      rw [hx8, hSxToInt]
      refine ⟨?_, ?_, fun _ => hw0lt⟩
      · intro h; rw [hPrefix] at h; cases h
      · intro h; rw [hPrefix] at h; cases h
    | gt =>
      have hw0gt : 0 < w0.toInt := hGt.mpr hpc
      have hw0ne : w0 ≠ 0#32 := by
        intro heq; rw [heq] at hw0gt; simp at hw0gt
      have hx8 : x8 = sx := by simp [x8, hw0ne]
      rw [hpc] at hPrefix
      dsimp only at hPrefix
      rw [hx8, hSxToInt]
      refine ⟨fun _ => hw0gt, ?_, ?_⟩
      · intro h; rw [hPrefix] at h; cases h
      · intro h; rw [hPrefix] at h; cases h
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hpos := hSign.1 h
    have h1 : x8.slt 0#64 = false := by rw [hSlt0]; simp [show ¬(x8.toInt < 0) by omega]
    have h2 : (0#64 : BitVec 64).slt x8 = true := by rw [hSgt0]; simp [hpos]
    simp [res, w8, h1, h2]
  · have hzero := hSign.2.1 h
    have h1 : x8.slt 0#64 = false := by rw [hSlt0]; simp [hzero]
    have h2 : (0#64 : BitVec 64).slt x8 = false := by rw [hSgt0]; simp [hzero]
    simp [res, w8, h1, h2]
  · have hneg := hSign.2.2 h
    have h1 : x8.slt 0#64 = true := by rw [hSlt0]; simp [hneg]
    simp [res, h1]

/-! ## 5. Generic `AllLen` Shift-Right, Append, & Split Separation Helpers -/

theorem ptsToUninit_32_split_1_31 (p : BitVec 64) :
    ptsToUninit p 32 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 31) := by
  have h := ptsToUninit_split p 1 31 (by decide)
  simpa using h

theorem ptsTo_allLen_prepare_shiftRight {stride cap len idx : Nat}
    {base : BitVec 64} {xs : List (List (BitVec 8))}
    (hxs : AllLen stride xs) (hlen : xs.length = len)
    (hidx : idx < len) (hcap : len < cap) (h64 : stride * cap ≤ 2 ^ 64) :
    (ptsTo base .full xs.flatten ∗
     ptsToUninit (base + BitVec.ofNat 64 (stride * len)) (stride * (cap - len))) =
    (ptsTo base .full (xs.take idx).flatten ∗
     ptsTo (base + BitVec.ofNat 64 (stride * idx)) .full (xs.drop idx).flatten ∗
     ptsToUninit (base + BitVec.ofNat 64 (stride * len)) stride ∗
     ptsToUninit (base + BitVec.ofNat 64 (stride * (len + 1))) (stride * (cap - (len + 1)))) := by
  have hsp := ptsTo_allLen_split_at (base := base) hxs (i := idx) (by omega)
    (by have : stride * xs.length ≤ stride * cap := Nat.mul_le_mul_left stride (by omega); omega)
  have hmul : stride + stride * (cap - (len + 1)) = stride * (cap - len) := by
    calc stride + stride * (cap - (len + 1))
      _ = stride * 1 + stride * (cap - (len + 1)) := by rw [Nat.mul_one]
      _ = stride * (1 + (cap - (len + 1))) := (Nat.mul_add ..).symm
      _ = stride * (cap - len) := by congr 1; omega
  have hu := ptsToUninit_split (base + BitVec.ofNat 64 (stride * len))
    stride (stride * (cap - (len + 1))) (by
      have : stride * (cap - len) ≤ stride * cap := Nat.mul_le_mul_left stride (by omega)
      omega)
  have haddr : (base + BitVec.ofNat 64 (stride * len)) + BitVec.ofNat 64 stride =
      base + BitVec.ofNat 64 (stride * (len + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show stride * len + stride = stride * (len + 1) by
      rw [Nat.mul_add, Nat.mul_one]]
  rw [hsp, ← hmul, hu, haddr]
  apply Entails.antisymm <;> sep_perm

theorem ptsTo_allLen_prepare_append {stride cap len : Nat}
    {base : BitVec 64} {xs : List (List (BitVec 8))}
    (hcap : len < cap) (h64 : stride * cap ≤ 2 ^ 64) :
    (ptsTo base .full xs.flatten ∗
     ptsToUninit (base + BitVec.ofNat 64 (stride * len)) (stride * (cap - len))) =
    (ptsTo base .full xs.flatten ∗
     ptsToUninit (base + BitVec.ofNat 64 (stride * len)) stride ∗
     ptsToUninit (base + BitVec.ofNat 64 (stride * (len + 1))) (stride * (cap - (len + 1)))) := by
  have hmul : stride + stride * (cap - (len + 1)) = stride * (cap - len) := by
    calc stride + stride * (cap - (len + 1))
      _ = stride * 1 + stride * (cap - (len + 1)) := by rw [Nat.mul_one]
      _ = stride * (1 + (cap - (len + 1))) := (Nat.mul_add ..).symm
      _ = stride * (cap - len) := by congr 1; omega
  have hu := ptsToUninit_split (base + BitVec.ofNat 64 (stride * len))
    stride (stride * (cap - (len + 1))) (by
      have : stride * (cap - len) ≤ stride * cap := Nat.mul_le_mul_left stride (by omega)
      omega)
  have haddr : (base + BitVec.ofNat 64 (stride * len)) + BitVec.ofNat 64 stride =
      base + BitVec.ofNat 64 (stride * (len + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show stride * len + stride = stride * (len + 1) by
      rw [Nat.mul_add, Nat.mul_one]]
  rw [← hmul, hu, haddr]

theorem ptsTo_allLen_finish_insert {stride idx : Nat}
    {base : BitVec 64} {xs : List (List (BitVec 8))} {x : List (BitVec 8)}
    (hxs : AllLen stride xs) (hx : x.length = stride) (hidx : idx ≤ xs.length)
    (h64 : stride * (xs.length + 1) ≤ 2 ^ 64) :
    (ptsTo base .full (xs.take idx).flatten ∗
     ptsTo (base + BitVec.ofNat 64 (stride * idx)) .full x ∗
     ptsTo (base + BitVec.ofNat 64 (stride * (idx + 1))) .full (xs.drop idx).flatten) =
    ptsTo base .full (listInsertAt xs idx x).flatten := by
  have hDrop : AllLen stride (xs.drop idx) := allLen_drop hxs idx
  have h1 := ptsTo_allLen_append (base := base) (stride := stride)
    (xs := xs.take idx) (ys := x :: xs.drop idx)
    (allLen_take hxs idx) (by intro y hy; simp only [List.mem_cons] at hy; rcases hy with rfl | hy; exact hx; exact hDrop y hy)
    (by
      have hlen : (xs.take idx).length + (x :: xs.drop idx).length = xs.length + 1 := by
        simp [Nat.min_eq_left hidx]; omega
      rw [hlen]; exact h64)
  have h2 := ptsTo_allLen_append (base := base + BitVec.ofNat 64 (stride * idx)) (stride := stride)
    (xs := [x]) (ys := xs.drop idx)
    (by intro y hy; simp at hy; rw [hy]; exact hx) hDrop
    (by
      have hle : stride * ([x].length + (xs.drop idx).length) ≤ stride * (xs.length + 1) :=
        Nat.mul_le_mul_left stride (by simp; omega)
      omega)
  have htakeLen : (xs.take idx).length = idx := by simp [Nat.min_eq_left hidx]
  have haddr : (base + BitVec.ofNat 64 (stride * idx)) + BitVec.ofNat 64 (stride * [x].length) =
      base + BitVec.ofNat 64 (stride * (idx + 1)) := by
    simp only [List.length_singleton, Nat.mul_one]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
  unfold listInsertAt
  rw [h1, htakeLen, show x :: xs.drop idx = [x] ++ xs.drop idx from rfl, h2, haddr]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]

theorem ptsTo_allLen_finish_append {stride : Nat}
    {base : BitVec 64} {xs : List (List (BitVec 8))} {x : List (BitVec 8)}
    (hxs : AllLen stride xs) (hx : x.length = stride)
    (h64 : stride * (xs.length + 1) ≤ 2 ^ 64) :
    (ptsTo base .full xs.flatten ∗
     ptsTo (base + BitVec.ofNat 64 (stride * xs.length)) .full x) =
    ptsTo base .full (listInsertAt xs xs.length x).flatten := by
  have h := ptsTo_allLen_finish_insert (base := base) hxs hx (Nat.le_refl _) h64
  rw [List.take_length, List.drop_length] at h
  simp only [List.flatten_nil] at h
  have hemp : ptsTo (base + BitVec.ofNat 64 (stride * (xs.length + 1))) .full [] = emp :=
    ptsTo_nil _ _
  rw [hemp, sepConj_emp] at h
  exact h

theorem ptsTo_allLen_split_at_median {stride splitIdx : Nat}
    {base : BitVec 64} {xs : List (List (BitVec 8))}
    (hxs : AllLen stride xs) (hsplit : splitIdx < xs.length)
    (h64 : stride * xs.length ≤ 2 ^ 64) :
    ptsTo base .full xs.flatten =
    (ptsTo base .full (xs.take splitIdx).flatten ∗
     ptsTo (base + BitVec.ofNat 64 (stride * splitIdx)) .full (xs[splitIdx]'hsplit) ∗
     ptsTo (base + BitVec.ofNat 64 (stride * (splitIdx + 1))) .full (xs.drop (splitIdx + 1)).flatten) :=
  ptsTo_allLen_split_slot hxs hsplit h64

/-! ## 6. Shared `bupd` & Return Blocks (`blk 18`, `blk 17`, `blk 29`) -/

@[expose] def ins24OpsPureThenLoad : List Op → Bool
  | .pure _ _ :: rest => ins24OpsPureThenLoad rest
  | .load _ _ :: _ => true
  | _ => false

theorem ins24_wpBlk_bupd_load {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val)
    (hOk : (match btreeMap24x32Insert_l2.blocks[blkId]? with
            | some blk => ins24OpsPureThenLoad blk.ops
            | none => false) = true) :
    (|==> (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk blkId args) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk blkId args := by
  dsimp only [MidBlockCtx.wpBlk]
  have hStep := wpBlockTerm_eq_step
    (A := progArch arm64V4Arch .erased ins24Prog
      (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
    .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg
    btreeMap24x32Insert_l2 ab post post (fun o _ => onExit o) blkId args
  cases hBlk : btreeMap24x32Insert_l2.blocks[blkId]? with
  | none => simp [hBlk] at hOk
  | some blk =>
    simp only [hBlk] at hOk
    change arm64V4Arch.logic.Entails
      (arm64V4Arch.logic.bupd (wpBlockTerm
        (progArch arm64V4Arch .erased ins24Prog
          (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
        .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg
        btreeMap24x32Insert_l2 ab post post (fun o _ => onExit o) blkId args))
      (wpBlockTerm
        (progArch arm64V4Arch .erased ins24Prog
          (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
        .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg
        btreeMap24x32Insert_l2 ab post post (fun o _ => onExit o) blkId args)
    rw [hStep]
    unfold wpBlockStep; rw [hBlk]; dsimp only
    have hEmit : (progArch arm64V4Arch .erased ins24Prog
        (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o)).emitLeak
        .erased (LeakEvent.blockEntry blkId) = emp :=
      arm64V4Arch.emitLeak_erased (LeakEvent.blockEntry blkId)
    rw [hEmit]
    change (|==> (emp ∗ _)) ⊢ (emp ∗ _)
    rw [AtomSep.emp_sepConj]
    have hLoop : ∀ (ops : List Op) (env : List Val),
        ins24OpsPureThenLoad ops = true →
        arm64V4Arch.logic.Entails
          (arm64V4Arch.logic.bupd (wpOps
            (progArch arm64V4Arch .erased ins24Prog
              (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
            .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg ab (fun o _ => onExit o)
            ops env fun env' =>
              wpTerm (progArch arm64V4Arch .erased ins24Prog
                  (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
                .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) blkId
                (wpBlockTerm (progArch arm64V4Arch .erased ins24Prog
                    (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
                  .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg
                  btreeMap24x32Insert_l2 ab post post (fun o _ => onExit o))
                post post blk.term env'))
          (wpOps
            (progArch arm64V4Arch .erased ins24Prog
              (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
            .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg ab (fun o _ => onExit o)
            ops env fun env' =>
              wpTerm (progArch arm64V4Arch .erased ins24Prog
                  (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
                .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) blkId
                (wpBlockTerm (progArch arm64V4Arch .erased ins24Prog
                    (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
                  .erased (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg
                  btreeMap24x32Insert_l2 ab post post (fun o _ => onExit o))
                post post blk.term env') := by
      intro ops
      induction ops with
      | nil => intro _ h; simp [ins24OpsPureThenLoad] at h
      | cons op rest ih =>
        intro env h
        cases op with
        | pure pop argVars =>
          simp only [ins24OpsPureThenLoad] at h
          exact (@instElimBupdWpOpsPure SepProp
            (progArch arm64V4Arch .erased ins24Prog
              (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
            (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg ab (fun o _ => onExit o)
            pop argVars rest env _ ⟨ih _ h⟩).elim_bupd
        | load w a =>
          exact (instElimBupdWpOpsLoad
            (progArch arm64V4Arch .erased ins24Prog
              (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg (fun o _ => onExit o))
            (ins24Ext allocOps strDeallocOps memcmpOps plCanon) cfg ab (fun o _ => onExit o)
            w a rest env _).elim_bupd
        | _ => simp [ins24OpsPureThenLoad] at h
    exact hLoop blk.ops args.reverse hOk

theorem ins24_wpBlk_bupd_load_left {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val) (P Q F : SepProp)
    (hOk : (match btreeMap24x32Insert_l2.blocks[blkId]? with
            | some blk => ins24OpsPureThenLoad blk.ops
            | none => false) = true)
    (hUpd : P ⊢ |==> Q)
    (hCont : (Q ∗ F) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk blkId args) :
    (P ∗ F) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk blkId args :=
  Entails.trans (sepConj_mono hUpd (bupd_intro F)) <|
  Entails.trans (bupd_sepConj Q F) <|
  Entails.trans (bupd_mono hCont)
    (ins24_wpBlk_bupd_load allocOps strDeallocOps memcmpOps plCanon cfg ab post blkId args hOk)

/-- `blk 18`: bare return `ret []`. -/
theorem ret_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (R : SepProp) (hpost : R ⊢ post []) :
    R ⊢ (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 18 [] := by
  prog_steps
  exact hpost

/-- `blk 17`: write `Option::None` discriminant `0xff#8` at `sretPtr`, increment `map.len` by `1`,
    and return via `blk 18`. -/
theorem ret_none_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (sretPtr mapPtr : BitVec 64) (oldLen : Nat) (R : SepProp)
    (hpost : (ptsTo sretPtr .full [0xff#8] ∗ ptsToUninit (sretPtr + 1#64) 31 ∗
      ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (oldLen + 1)) ∗ R) ⊢ post []) :
    (ptsToUninit sretPtr 32 ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 oldLen) ∗ R) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 17
        [.int .w64 sretPtr, .int .w64 mapPtr] := by
  rw [ptsToUninit_32_split_1_31 sretPtr]
  prog_steps
  have hlenAdd : BitVec.ofNat 64 oldLen + 1#64 = BitVec.ofNat 64 (oldLen + 1) := by
    rw [← BitVec.ofNat_add]
  rw [hlenAdd]
  refine Entails.trans ?_ hpost
  change (ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (oldLen + 1)) ∗
    ptsTo sretPtr .full [0xff#8] ∗ ptsToUninit (sretPtr + 1#64) 31 ∗ R) ⊢ _
  sep_perm

/-- `blk 29`: reload `sretPtr` from `[ab 0 + 40]` and `mapPtr` from `[ab 0 + 24]`, then jump to
    `blk 17`. -/
theorem ret_none_reload_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (sretPtr mapPtr : BitVec 64) (oldLen : Nat) (R : SepProp)
    (hpost : (ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
      ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
      ptsTo sretPtr .full [0xff#8] ∗ ptsToUninit (sretPtr + 1#64) 31 ∗
      ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (oldLen + 1)) ∗ R) ⊢ post []) :
    (ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
     ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
     ptsToUninit sretPtr 32 ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 oldLen) ∗ R) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 29 [] := by
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit sretPtr 32 ∗
    ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 oldLen) ∗
    (ptsToU64 (ab 0 + 40#64) .full sretPtr ∗ ptsToU64 (ab 0 + 24#64) .full mapPtr ∗ R)) ?_
  exact ret_none_wp allocOps strDeallocOps memcmpOps cfg ab post sretPtr mapPtr oldLen _
    (Entails.trans (by sep_perm) hpost)

end VerifiedLibraries.RustStd.BTreeMap
