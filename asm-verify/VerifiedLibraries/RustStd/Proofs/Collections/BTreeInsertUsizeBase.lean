/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetAtoms
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeInsertUsizeLeaf
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeInsertUsizeDefs
public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Generated.Collections.BTreeInsertUsizeDecomp

import ProofLib.Arm64.IPM

/-!
# Shared V5 `MidProg` Setup & Helpers for `BTreeMap<usize, SetValZST>::insert`
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Collections.BTreeInsertUsizeAux
open VerifiedLibraries.RustStd.Generated.Collections.BTreeInsertUsizeDecomp

/-! ## 2. Private V5 `MidProg` & `Arm64EnvCtx` Setup -/

theorem ins64_cc_eq : btreeInsertUsize_cc = aapcs64CallConv 2 1 0 0 false := by decide
theorem ins64_cc0_eq :
    btreeInsertUsize_ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := by decide
theorem ins64_cc1_eq :
    btreeInsertUsize_ccTable.lookup 1 = some (aapcs64CallConv 0 0 0 0 false) := by decide
theorem ins64_cc2_eq :
    btreeInsertUsize_ccTable.lookup 2 = some (aapcs64CallConv 2 1 0 0 false) := by decide
theorem ins64_cc3_eq :
    btreeInsertUsize_ccTable.lookup 3 = some (aapcs64CallConv 3 0 0 0 false) := by decide
theorem ins64_frameSize_eq : btreeInsertUsize_hints.frameSize = 144 := rfl

@[expose] def ins64StackOf (allocStack : Nat) : SymId → Nat
  | 0 => 0
  | 1 => allocStack
  | 2 => 0
  | 3 => 0
  | 4 => 144 + allocStack
  | _ => 0

@[expose] def ins64Prog : MidProg :=
  MidProg.add MidProg.empty 4
    { fn := btreeInsertUsize_l2
      cc := 0
      abPred := FrameChunksAbLayout btreeInsertUsize_hints.frameSize btreeInsertUsize_hints.chunks }

@[expose] def ins64Ext {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement) : Arm64EnvCtx :=
  { symAddr := fun s =>
      match s with
      | 0 => plCanon.symAddr btreeSymNoAllocShim
      | 1 => plCanon.symAddr btreeSymAlloc
      | 2 => plCanon.symAddr btreeSymMemmove
      | 3 => plCanon.symAddr btreeSymMemcpy
      | 4 => plCanon.atomAddr btreeInsertUsizeCanonAtom.id
      | _ => 0#64
    callConvs := btreeInsertUsize_ccTable
    calls := fun sym ccId spec =>
      (sym = 0 ∧ ccId = 1 ∧ spec = V4CallSpec.ofCallSpecExact 1 0 0 btreeNoAllocShimCallSpec) ∨
      (sym = 1 ∧ ccId = 2 ∧ ∃ (b : B) (req : Nat), allocOps.canAlloc b req ∧
        spec = V4CallSpec.ofCallSpecExact 2 2 1
          (btreeAllocCallSpec allocOps.pool allocOps.block allocOps.validAlloc allocOps.allocStep
            b req allocOps.allocStackNeed)) ∨
      (sym = 2 ∧ ccId = 3 ∧ ∃ (base : BitVec 64) (srcBs : List (BitVec 8)) (shift : Nat),
        spec = V4CallSpec.ofCallSpecExact 3 3 0 (btreeMemmoveShiftRightCallSpec base srcBs shift)) ∨
      (sym = 3 ∧ ccId = 3 ∧ ∃ (srcBs : List (BitVec 8)),
        spec = V4CallSpec.ofCallSpecExact 3 3 0 (btreeMemcpyUninitCallSpec srcBs))
    callsInd := fun _ _ _ => False }

theorem ins64Ext_noAllocShim {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement) :
    (ins64Ext allocOps plCanon).calls 0 1
      (V4CallSpec.ofCallSpecExact 1 0 0 btreeNoAllocShimCallSpec) :=
  Or.inl ⟨rfl, rfl, rfl⟩

theorem ins64Ext_alloc {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (b : B) (req : Nat) (hcan : allocOps.canAlloc b req) :
    (ins64Ext allocOps plCanon).calls 1 2
      (V4CallSpec.ofCallSpecExact 2 2 1
        (btreeAllocCallSpec allocOps.pool allocOps.block allocOps.validAlloc allocOps.allocStep
          b req allocOps.allocStackNeed)) :=
  Or.inr (Or.inl ⟨rfl, rfl, b, req, hcan, rfl⟩)

theorem ins64Ext_memmove {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (base : BitVec 64) (srcBs : List (BitVec 8)) (shift : Nat) :
    (ins64Ext allocOps plCanon).calls 2 3
      (V4CallSpec.ofCallSpecExact 3 3 0 (btreeMemmoveShiftRightCallSpec base srcBs shift)) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, base, srcBs, shift, rfl⟩))

theorem ins64Ext_memcpy {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (srcBs : List (BitVec 8)) :
    (ins64Ext allocOps plCanon).calls 3 3
      (V4CallSpec.ofCallSpecExact 3 3 0 (btreeMemcpyUninitCallSpec srcBs)) :=
  Or.inr (Or.inr (Or.inr ⟨rfl, rfl, srcBs, rfl⟩))

abbrev ins64Ctx {B : Type} (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp) :
    MidBlockCtx arm64V4Arch .erased where
  prog := ins64Prog
  ext := ins64Ext allocOps plCanon
  cfg := cfg
  onExit := fun o _ => onExit o
  fn := btreeInsertUsize_l2
  ab := ab
  post := post

theorem ins64ExtSound {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (hallocCtx : ctx ⊢ allocOps.Ctx) (hmemCtx : ctx ⊢ memOps.Ctx)
    (hNoAllocAddr : plCanon.symAddr btreeSymNoAllocShim = pl.symAddr allocOps.noAllocSym)
    (hAllocAddr : plCanon.symAddr btreeSymAlloc = pl.symAddr allocOps.allocSym)
    (hMemmoveAddr : plCanon.symAddr btreeSymMemmove = pl.symAddr memOps.memmoveSym)
    (hMemcpyAddr : plCanon.symAddr btreeSymMemcpy = pl.symAddr memOps.memcpySym) :
    Arm64ExtSound onExit ctx (ins64Ext allocOps plCanon)
      (ins64StackOf allocOps.allocStackNeed) .sysv := by
  intro sym ccId calleeCc sig spec hCall hLookup hSig
  rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, b, req, hcan, rfl⟩ |
    ⟨rfl, rfl, base, srcBs, shift, rfl⟩ | ⟨rfl, rfl, srcBs, rfl⟩
  · have hcc : calleeCc = aapcs64CallConv 0 0 0 0 false := by
      simp only [ins64Ext, ins64_cc1_eq, Option.some.injEq] at hLookup; exact hLookup.symm
    subst hcc
    have hsig : sig = CallSig.c 0 0 0 := by
      change callConvToCallSig? (aapcs64CallConv 0 0 0 0 false) 0 .sysv = some sig at hSig
      cases hSig; rfl
    subst hsig
    simp only [ins64Ext, hNoAllocAddr]
    exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
      (Entails.trans hallocCtx allocOps.no_alloc_shim_fnSpecAt)
  · have hcc : calleeCc = aapcs64CallConv 2 1 0 0 false := by
      simp only [ins64Ext, ins64_cc2_eq, Option.some.injEq] at hLookup; exact hLookup.symm
    subst hcc
    have hsig : sig = CallSig.c 2 1 allocOps.allocStackNeed := by
      change callConvToCallSig? (aapcs64CallConv 2 1 0 0 false) allocOps.allocStackNeed .sysv = some sig at hSig
      cases hSig; rfl
    subst hsig
    simp only [ins64Ext, hAllocAddr]
    exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
      (Entails.trans hallocCtx (allocOps.rust_alloc_fnSpecAt b req hcan))
  · have hcc : calleeCc = aapcs64CallConv 3 0 0 0 false := by
      simp only [ins64Ext, ins64_cc3_eq, Option.some.injEq] at hLookup; exact hLookup.symm
    subst hcc
    have hsig : sig = CallSig.c 3 0 0 := by
      change callConvToCallSig? (aapcs64CallConv 3 0 0 0 false) 0 .sysv = some sig at hSig
      cases hSig; rfl
    subst hsig
    simp only [ins64Ext, hMemmoveAddr]
    exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
      (Entails.trans hmemCtx (BTreeInsertUsizeAux.BTreeMemOps.memmove_shift_right_fnSpecAt memOps base srcBs shift))
  · have hcc : calleeCc = aapcs64CallConv 3 0 0 0 false := by
      simp only [ins64Ext, ins64_cc3_eq, Option.some.injEq] at hLookup; exact hLookup.symm
    subst hcc
    have hsig : sig = CallSig.c 3 0 0 := by
      change callConvToCallSig? (aapcs64CallConv 3 0 0 0 false) 0 .sysv = some sig at hSig
      cases hSig; rfl
    subst hsig
    simp only [ins64Ext, hMemcpyAddr]
    exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
      (Entails.trans hmemCtx (BTreeInsertUsizeAux.BTreeMemOps.memcpy_uninit_fnSpecAt memOps srcBs))

theorem ins64ProgLinked {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl)
    (hExt : Arm64ExtSound onExit ctx (ins64Ext allocOps plCanon)
      (ins64StackOf allocOps.allocStackNeed) .sysv)
    (hCode : ctx ⊢ CodeAtomLoaded btreeInsertUsizeCanonAtom plCanon)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded btreeInsertUsizeCanonAtom btreeInsertUsize_hints plCanon)
    (hNoAllocNw : plCanon.isUndefWeakTarget (.sym btreeSymNoAllocShim false) = false)
    (hAllocNw : plCanon.isUndefWeakTarget (.sym btreeSymAlloc false) = false)
    (hMemmoveNw : plCanon.isUndefWeakTarget (.sym btreeSymMemmove false) = false)
    (hMemcpyNw : plCanon.isUndefWeakTarget (.sym btreeSymMemcpy false) = false) :
    Arm64ProgLinked onExit ctx ins64Prog (ins64Ext allocOps plCanon)
      (ins64StackOf allocOps.allocStackNeed) .sysv := by
  refine (arm64ProgLinked_empty hExt).add (sym := 4) (cc := btreeInsertUsize_cc)
    (mf := MidFn.mk btreeInsertUsize_l2 0
      (FrameChunksAbLayout btreeInsertUsize_hints.frameSize btreeInsertUsize_hints.chunks))
    (by simp only [ins64Ext, ins64_cc0_eq, ins64_cc_eq]) ?_
  intro envCtx hSym _ hCC hCalls
  have hLower := btreeInsertUsize_lowerSoundWith_liveVeneers onExit plCanon ctx envCtx
    allocOps.allocStackNeed (fun d => ins64StackOf allocOps.allocStackNeed d.sym)
    hCode hVen
    (by intro d hd
        simp only [btreeInsertUsize_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> simp [ins64StackOf])
    (by intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [btreeInsertUsize_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · refine ⟨hNoAllocNw, ?_⟩
          simpa [ins64Ext, LinkPlacement.resolveTarget_sym_zero, btreeSymNoAllocShim] using
            hCalls 0 1 calleeCc sig spec hcc hsig hcall
        · refine ⟨hAllocNw, ?_⟩
          simpa [ins64Ext, LinkPlacement.resolveTarget_sym_zero, btreeSymAlloc] using
            hCalls 1 2 calleeCc sig spec hcc hsig hcall
        · refine ⟨hMemmoveNw, ?_⟩
          simpa [ins64Ext, LinkPlacement.resolveTarget_sym_zero, btreeSymMemmove] using
            hCalls 2 3 calleeCc sig spec hcc hsig hcall
        · refine ⟨hMemcpyNw, ?_⟩
          simpa [ins64Ext, LinkPlacement.resolveTarget_sym_zero, btreeSymMemcpy] using
            hCalls 3 3 calleeCc sig spec hcc hsig hcall)
  simpa only [ins64StackOf, ins64_frameSize_eq, ins64Ext] using hLower

/-! ### Stack-Slot & Bitvector Helpers -/

abbrev ins64StackSlots (ab0 : BitVec 64) : SepProp :=
  ptsToUninit ab0 8 ∗
  ptsToUninit (ab0 + 8#64) 8 ∗
  ptsToUninit (ab0 + 16#64) 8 ∗
  ptsToUninit (ab0 + 24#64) 8 ∗
  ptsToUninit (ab0 + 32#64) 8 ∗
  ptsToUninit (ab0 + 40#64) 8

theorem ins64StackSlots_of_uninit (ab0 : BitVec 64) :
    ptsToUninit ab0 48 = ins64StackSlots ab0 := by
  have h1 := ptsToUninit_split ab0 40 8 (by decide)
  have h2 := ptsToUninit_split ab0 32 8 (by decide)
  have h3 := ptsToUninit_split ab0 24 8 (by decide)
  have h4 := ptsToUninit_split ab0 16 8 (by decide)
  have h5 := ptsToUninit_split ab0 8 8 (by decide)
  rw [h1, h2, h3, h4, h5]
  dsimp only [ins64StackSlots]
  apply Entails.antisymm <;> sep_perm

theorem ins64_wpBlk_bupd {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val)
    (hAbs : blockAbsorbsBupd btreeInsertUsize_l2 16 blkId false = true) :
    (|==> (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk blkId args) ⊢
      (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk blkId args :=
  wpBlockTerm_bupd_of_absorbs (A := arm64V4Arch) (fun h => by cases h) hAbs

theorem ins64_wpBlk_bupd_left {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val) (P Q F : SepProp)
    (hAbs : blockAbsorbsBupd btreeInsertUsize_l2 16 blkId false = true)
    (hUpd : P ⊢ |==> Q)
    (hCont : (Q ∗ F) ⊢ (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk blkId args) :
    (P ∗ F) ⊢ (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk blkId args :=
  Entails.trans (sepConj_mono hUpd (bupd_intro F)) <|
  Entails.trans (bupd_sepConj Q F) <|
  Entails.trans (bupd_mono hCont) (ins64_wpBlk_bupd allocOps plCanon cfg ab post blkId args hAbs)

theorem ins64_wpOps_store_bupd {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (w : MemW) (addrVar valVar : VarId)
    (rest : List Op) (env : List Val) (k : List Val → SepProp) :
    (|==> wpOps (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o))
        .erased (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o)
        (.store w addrVar valVar :: rest) env k) ⊢
      wpOps (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o))
        .erased (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o)
        (.store w addrVar valVar :: rest) env k :=
  (instElimBupdWpOpsStore
    (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o))
    (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o) w addrVar valVar rest env k).elim_bupd

theorem ins64_call_memmove {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (base : BitVec 64) (srcBs : List (BitVec 8)) (shift : Nat)
    (argVars : List VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    (F : SepProp)
    (hArgs : envGetList env argVars =
      [.int .w64 (base + BitVec.ofNat 64 shift), .int .w64 base, .int .w64 (BitVec.ofNat 64 srcBs.length)])
    (hLenLt : srcBs.length < 2 ^ 63)
    (hBound : base.toNat + (srcBs.length + shift) ≤ 2 ^ 64)
    (hCont : ∀ stale : List (BitVec 8), stale.length = shift →
      (ptsTo base .full stale ∗ ptsTo (base + BitVec.ofNat 64 shift) .full srcBs ∗ F) ⊢
        wpOps (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o))
          .erased (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o) rest env k) :
    (ptsTo base .full srcBs ∗ ptsToUninit (base + BitVec.ofNat 64 srcBs.length) shift ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o))
        .erased (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o)
        (.call 2 3 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := ins64Prog) (ext := ins64Ext allocOps plCanon)
    (F := F) (by decide) (ins64Ext_memmove allocOps plCanon base srcBs shift) ?_ ?_
  · rw [hArgs]
    change (ptsTo base .full srcBs ∗ ptsToUninit (base + BitVec.ofNat 64 srcBs.length) shift ∗ F) ⊢ _
    dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, matchGprList,
      btreeMemmoveShiftRightCallSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD,
      List.map, AbiVal.as64, Val.as64]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo base .full srcBs ∗ ptsToUninit (base + BitVec.ofNat 64 srcBs.length) shift) ∗ F) ?_
    refine sepConj_mono_left _ ?_
    refine pure_sepConj_intro_left
      ⟨rfl, rfl, by simp [Nat.mod_eq_of_lt (by omega : srcBs.length < 2 ^ 64)], hLenLt, hBound⟩ ?_
    exact Entails.rfl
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

theorem ins64_call_memcpy {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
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
        wpOps (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o))
          .erased (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o) rest env k) :
    (ptsToUninit dst srcBs.length ∗ ptsTo src .full srcBs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o))
        .erased (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o)
        (.call 3 3 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := ins64Prog) (ext := ins64Ext allocOps plCanon)
    (F := F) (by decide) (ins64Ext_memcpy allocOps plCanon srcBs) ?_ ?_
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

theorem ins64_call_no_alloc_shim {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (argVars : List VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    (F : SepProp)
    (hArgs : envGetList env argVars = [])
    (hCont : F ⊢
      wpOps (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o))
        .erased (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o) rest env k) :
    F ⊢
      wpOps (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o))
        .erased (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o)
        (.call 0 1 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := ins64Prog) (ext := ins64Ext allocOps plCanon)
    (F := F) (by decide) (ins64Ext_noAllocShim allocOps plCanon) ?_ ?_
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

theorem ins64_call_alloc {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (b : B) (req : Nat) (hcan : allocOps.canAlloc b req)
    (argVars : List VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    (F : SepProp)
    (hArgs : envGetList env argVars = [.int .w64 (BitVec.ofNat 64 req), .int .w64 8#64])
    (hCont : ∀ (ptr : BitVec 64) (b' : B),
      allocOps.validAlloc ptr req → allocOps.allocStep b req b' →
      (allocOps.block ptr req ∗ ptsToUninit ptr req ∗ allocOps.pool b' ∗ F) ⊢
        wpOps (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o))
          .erased (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o) rest (.int .w64 ptr :: env) k) :
    (allocOps.pool b ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o))
        .erased (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o)
        (.call 1 2 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := ins64Prog) (ext := ins64Ext allocOps plCanon)
    (F := F) (by decide) (ins64Ext_alloc allocOps plCanon b req hcan) ?_ ?_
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

theorem ptsTo_encodeLE_w64 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsTo addr dq (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 addr dq v := rfl

theorem ptsTo_encodeLE_w16 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 16) :
    ptsTo addr dq (Val.encodeLE .w16 (.int .w16 v)) = ptsToU16 addr dq v := rfl

theorem ptsTo_leBytes64_eq (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsTo addr dq (Arm64.leBytes64 v) = ptsToU64 addr dq v := rfl

theorem ptsTo_leBytes16_eq (addr : BitVec 64) (dq : Dfrac) (v : BitVec 16) :
    ptsTo addr dq (Arm64.leBytes16 v) = ptsToU16 addr dq v := rfl

theorem bv16_zext64_ofNat (n : Nat) (hn : n < 2 ^ 16) :
    (BitVec.ofNat 16 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

theorem bv16_zext32_ofNat (n : Nat) (hn : n < 2 ^ 16) :
    (BitVec.ofNat 16 n).zeroExtend 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]

theorem bv64_trunc16_ofNat (n : Nat) :
    (BitVec.ofNat 64 n).truncate 16 = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem bv64_trunc32_ofNat (n : Nat) :
    (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem scan_cmp_code_eq (key cur : BitVec 64) :
    let code : BitVec 32 :=
      (if BitVec.ule cur key then (if BitVec.ule key cur then 0#32 else 1#32) else 4294967295#32) &&&
        255#32
    (StrictOrder.bv64.cmp key cur = .gt → code = 1#32) ∧
    (StrictOrder.bv64.cmp key cur = .eq → code = 0#32) ∧
    (StrictOrder.bv64.cmp key cur = .lt → code = 255#32) := by
  intro code
  have hule_ck : BitVec.ule cur key = decide (cur.toNat ≤ key.toNat) := rfl
  have hule_kc : BitVec.ule key cur = decide (key.toNat ≤ cur.toNat) := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro hgt
    rw [StrictOrder.bv64_cmp] at hgt
    have hlt : cur.toNat < key.toNat := by
      simp only [compare, compareOfLessAndEq] at hgt
      split at hgt
      · cases hgt
      · split at hgt
        · cases hgt
        · omega
    simp [code, hule_ck, hule_kc, Nat.le_of_lt hlt, Nat.not_le.mpr hlt]
  · intro heq
    rw [StrictOrder.bv64_cmp] at heq
    have hEq : key.toNat = cur.toNat := by
      simp only [compare, compareOfLessAndEq] at heq
      split at heq
      · cases heq
      · split at heq
        · assumption
        · cases heq
    simp [code, hule_ck, hule_kc, hEq]
  · intro hlt
    rw [StrictOrder.bv64_cmp] at hlt
    have hLt : key.toNat < cur.toNat := by
      simp only [compare, compareOfLessAndEq] at hlt
      split at hlt
      · assumption
      · split at hlt <;> cases hlt
    simp [code, hule_ck, Nat.not_le.mpr hLt]

/-! ## 3. Return, Empty-Insert, Search, Descent, & Non-Full Leaf Insert -/

theorem ret_found_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (R : SepProp) (hpost : R ⊢ post [.int .w64 1#64]) :
    R ⊢ (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 10 [] := by
  prog_steps
  exact hpost

theorem ret_inserted_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr : BitVec 64) (oldLen : Nat) (R : SepProp)
    (hpost : (ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (oldLen + 1)) ∗ R) ⊢
      post [.int .w64 0#64]) :
    (ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 oldLen) ∗ R) ⊢
      (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk 13 [.int .w64 mapPtr] := by
  prog_steps
  have hlenAdd : BitVec.ofNat 64 oldLen + 1#64 = BitVec.ofNat 64 (oldLen + 1) := by
    rw [← BitVec.ofNat_add]
  rw [hlenAdd]
  exact hpost

theorem btreeInsertUsizePost_found {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (mapPtr rootPtr : BitVec 64) (h : Nat) (t : BTreeNode (BitVec 64) Unit)
    (key : BitVec 64) (b0 : B)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hinv : BTreeInv StrictOrder.bv64 true h t)
    (hfound : lookupList StrictOrder.bv64 t.toList key = some ()) :
    (ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rootPtr 0#64 none t ∗
     allocOps.pool b0) ⊢
      btreeInsertUsizePost allocOps mapPtr (.root h t) key b0 1#64 := by
  unfold btreeInsertUsizePost
  refine Entails.trans ?_ (sepExists_intro _ (.root h t))
  refine Entails.trans ?_ (sepExists_intro _ b0)
  have hIns : insertListSorted StrictOrder.bv64 t.toList key () = t.toList :=
    insertListSorted_unit_of_some hinv.2.2 hfound
  refine pure_sepConj_intro_left ?_ ?_
  · simp [BTreeRoot.toList, BTreeRoot.size, BTreeRootInv, hfound, hinv, hIns]
    exact .refl b0
  · refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rootPtr 0#64 none t) ∗ allocOps.pool b0) ?_
    refine sepConj_mono_left _ ?_
    unfold RustBTreeSetUsizeAt RustBTreeSetAt RustBTreeAt
    refine pure_sepConj_intro_left ⟨hmap.1, hmap.2.1, hmap.2.2, hinv⟩ ?_
    refine Entails.trans ?_ (sepExists_intro _ rootPtr)
    sep_perm

theorem btreeInsertUsizePost_inserted {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (mapPtr rootPtr' : BitVec 64) (h h' : Nat) (t t' : BTreeNode (BitVec 64) Unit)
    (key : BitVec 64) (b0 b' : B)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hinv : BTreeInv StrictOrder.bv64 true h t)
    (habsent : lookupList StrictOrder.bv64 t.toList key = none)
    (hlen' : BTreeLenWf true t') (hh' : BTreeHeightWf h' t')
    (htoList' : t'.toList = insertListSorted StrictOrder.bv64 t.toList key ())
    (hreach : BTreeAllocReachUsize allocOps.allocStep b0 b') :
    (ptsToU64 mapPtr .full rootPtr' ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h') ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (t.size + 1)) ∗
     RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       rootPtr' 0#64 none t' ∗
     allocOps.pool b') ⊢
      btreeInsertUsizePost allocOps mapPtr (.root h t) key b0 0#64 := by
  have hsort' : BTreeSorted StrictOrder.bv64 t' := by
    unfold BTreeSorted; rw [htoList']
    exact insertListSorted_sorted StrictOrder.bv64 hinv.2.2 key ()
  have hinv' : BTreeInv StrictOrder.bv64 true h' t' := ⟨hlen', hh', hsort'⟩
  have hlenIns : (insertListSorted StrictOrder.bv64 t.toList key ()).length = t.toList.length + 1 := by
    have h3 := insertListSorted_length StrictOrder.bv64 hinv.2.2 key ()
    rw [habsent] at h3
    simpa using h3
  have hsize' : t'.size = t.size + 1 := by
    have h1 := btreeNode_toList_length_eq_size hlen'
    have h2 := btreeNode_toList_length_eq_size hinv.1
    rw [htoList', hlenIns] at h1
    omega
  unfold btreeInsertUsizePost
  refine Entails.trans ?_ (sepExists_intro _ (.root h' t'))
  refine Entails.trans ?_ (sepExists_intro _ b')
  refine pure_sepConj_intro_left ?_ ?_
  · simp [BTreeRoot.toList, BTreeRoot.size, BTreeRootInv, habsent, hinv', htoList', hlenIns, hreach]
  · refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 mapPtr .full rootPtr' ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h') ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 (t.size + 1)) ∗
       RustBTreeNodeAt allocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rootPtr' 0#64 none t') ∗ allocOps.pool b') ?_
    refine sepConj_mono_left _ ?_
    unfold RustBTreeSetUsizeAt RustBTreeSetAt RustBTreeAt
    refine pure_sepConj_intro_left ⟨hmap.1, hmap.2.1, hmap.2.2, hinv'⟩ ?_
    refine Entails.trans ?_ (sepExists_intro _ rootPtr')
    rw [hsize']
    sep_perm


/-! ### Section 4: Stack-Slot Reclamation, Child-Fixup Loops (`b46`, `b52`, `b63`), & New Root (`b55`–`b58`) -/

abbrev ins64SlotOrUninit (addr : BitVec 64) : Option (BitVec 64) → SepProp
  | none => ptsToUninit addr 8
  | some v => ptsToU64 addr .full v

theorem ins64SlotOrUninit_to_uninit (addr : BitVec 64) :
    ∀ s : Option (BitVec 64), ins64SlotOrUninit addr s ⊢ |==> ptsToUninit addr 8
  | none => bupd_intro _
  | some v => AtomSep.ptsToU64_to_uninit addr v

theorem ins64StackSlots_open (ab : AllocaId → BitVec 64) :
    midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab ⊢
      ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ins64StackSlots (ab 0) := by
  have halloc : btreeInsertUsize_l2.allocas.map (·.size) = [48] := by decide
  cases hA : btreeInsertUsize_l2.allocas with
  | nil => simp [hA] at halloc
  | cons d ds =>
    cases ds with
    | cons _ _ => simp [hA] at halloc
    | nil =>
      simp only [hA, List.map_cons, List.map_nil, List.cons.injEq, and_true] at halloc
      rw [midAllocaRes_singleton, halloc]
      change (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 48 ∗ emp)) ⊢ _
      rw [ins64StackSlots_of_uninit]
      sep_perm

theorem ins64StackSlots_reclaim (ab : AllocaId → BitVec 64)
    (hab : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (s0 s1 s2 s3 s4 s5 : Option (BitVec 64)) :
    (ins64SlotOrUninit (ab 0) s0 ∗
     ins64SlotOrUninit (ab 0 + 8#64) s1 ∗
     ins64SlotOrUninit (ab 0 + 16#64) s2 ∗
     ins64SlotOrUninit (ab 0 + 24#64) s3 ∗
     ins64SlotOrUninit (ab 0 + 32#64) s4 ∗
     ins64SlotOrUninit (ab 0 + 40#64) s5) ⊢
      |==> midAllocaRes arm64V4Arch.logic btreeInsertUsize_l2.allocas ab := by
  have halloc : btreeInsertUsize_l2.allocas.map (·.size) = [48] := by decide
  cases hA : btreeInsertUsize_l2.allocas with
  | nil => simp [hA] at halloc
  | cons d ds =>
    cases ds with
    | cons _ _ => simp [hA] at halloc
    | nil =>
      simp only [hA, List.map_cons, List.map_nil, List.cons.injEq, and_true] at halloc
      rw [midAllocaRes_singleton, halloc]
      change _ ⊢ |==> (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 48 ∗ emp))
      rw [ins64StackSlots_of_uninit]
      refine Entails.trans
        (sepConj_mono (ins64SlotOrUninit_to_uninit _ s0)
          (sepConj_mono (ins64SlotOrUninit_to_uninit _ s1)
            (sepConj_mono (ins64SlotOrUninit_to_uninit _ s2)
              (sepConj_mono (ins64SlotOrUninit_to_uninit _ s3)
                (sepConj_mono (ins64SlotOrUninit_to_uninit _ s4)
                  (ins64SlotOrUninit_to_uninit _ s5)))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (bupd_sepConj _ _))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (bupd_sepConj _ _)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
      refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
      refine pure_sepConj_intro_left hab ?_
      dsimp only [ins64StackSlots]
      sep_perm


/-! ### Section 5: Ascend Loop (`b59`–`b64`, `b34`–`b53`, `b32`–`b33`) & Full Leaf Split (`b19`–`b31`) -/

theorem interleaveEntries_frame_insert {K V : Type}
    (f : BTreeZipFrame K V) (leftNode rightNode : BTreeNode K V) (sep : K × V)
    (hl : f.leftChildren.length = f.leftEntries.length)
    (hr : f.rightChildren.length = f.rightEntries.length) :
    (BTreeNode.internal (f.leftEntries ++ sep :: f.rightEntries)
      (f.leftChildren ++ leftNode :: rightNode :: f.rightChildren)).toList =
      f.leftToList ++ (leftNode.toList ++ sep :: rightNode.toList) ++ f.rightToList := by
  let f' : BTreeZipFrame K V :=
    { leftEntries := f.leftEntries
      rightEntries := sep :: f.rightEntries
      leftChildren := f.leftChildren
      rightChildren := rightNode :: f.rightChildren }
  have h1 := f'.toList_plug leftNode hl
  have hhead : ∀ (re : List (K × V)) (r0 : List (K × V)) (rcs : List (List (K × V))),
      rcs.length = re.length →
      interleaveEntries re (r0 :: rcs) = r0 ++ interleaveEntries re ([] :: rcs)
    | [], r0, [], _ => by simp [interleaveEntries]
    | [], _, _ :: _, h => by simp at h
    | _ :: _, r0, _, _ => by simp [interleaveEntries]
  have hr' : f'.rightToList = sep :: (rightNode.toList ++ f.rightToList) := by
    simp only [f', BTreeZipFrame.rightToList, List.map_cons, interleaveEntries, List.nil_append]
    rw [hhead _ _ _ (by simp [hr])]
  have hl' : f'.leftToList = f.leftToList := rfl
  have hp' : f'.plug leftNode =
      BTreeNode.internal (f.leftEntries ++ sep :: f.rightEntries)
        (f.leftChildren ++ leftNode :: rightNode :: f.rightChildren) := rfl
  rw [hp', hl', hr'] at h1
  simpa [List.append_assoc] using h1

theorem rustBTreeChildrenAt_usize_append (block : BitVec 64 → Nat → SepProp)
    (par : BitVec 64) :
    ∀ (startIdx : Nat) (ps1 ps2 : List (BitVec 64)) (cs1 cs2 : List (BTreeNode (BitVec 64) Unit)),
      ps1.length = cs1.length →
      RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) par startIdx
          (ps1 ++ ps2) (cs1 ++ cs2) =
        (RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) par startIdx ps1 cs1 ∗
         RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) par
           (startIdx + ps1.length) ps2 cs2)
  | startIdx, [], ps2, [], cs2, _ => by
      simp [rustBTreeChildrenAt_nil]
  | _, _ :: _, _, [], _, h => by simp at h
  | _, [], _, _ :: _, _, h => by simp at h
  | startIdx, p :: ps1, ps2, c :: cs1, cs2, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, rustBTreeChildrenAt_cons, List.length_cons]
      rw [rustBTreeChildrenAt_usize_append block par (startIdx + 1) ps1 ps2 cs1 cs2 h]
      have hadd : startIdx + 1 + ps1.length = startIdx + (ps1.length + 1) := by omega
      rw [hadd]
      apply Entails.antisymm <;> sep_perm


@[expose] def ins64OpsPureThenLoad : List Op → Bool
  | .pure _ _ :: rest => ins64OpsPureThenLoad rest
  | .load _ _ :: _ => true
  | _ => false

theorem ins64_wpBlk_bupd_load {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val)
    (hOk : (match btreeInsertUsize_l2.blocks[blkId]? with
            | some blk => ins64OpsPureThenLoad blk.ops
            | none => false) = true) :
    (|==> (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk blkId args) ⊢
      (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk blkId args := by
  dsimp only [MidBlockCtx.wpBlk]
  have hStep := wpBlockTerm_eq_step
    (A := progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o))
    .erased (ins64Ext allocOps plCanon) cfg btreeInsertUsize_l2 ab post post (fun o _ => onExit o) blkId args
  cases hBlk : btreeInsertUsize_l2.blocks[blkId]? with
  | none => simp [hBlk] at hOk
  | some blk =>
    simp only [hBlk] at hOk
    change arm64V4Arch.logic.Entails
      (arm64V4Arch.logic.bupd (wpBlockTerm (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o)) .erased (ins64Ext allocOps plCanon) cfg btreeInsertUsize_l2 ab post post (fun o _ => onExit o) blkId args))
      (wpBlockTerm (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o)) .erased (ins64Ext allocOps plCanon) cfg btreeInsertUsize_l2 ab post post (fun o _ => onExit o) blkId args)
    rw [hStep]
    unfold wpBlockStep; rw [hBlk]; dsimp only
    have hEmit : (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o)).emitLeak
        .erased (LeakEvent.blockEntry blkId) = emp := arm64V4Arch.emitLeak_erased (LeakEvent.blockEntry blkId)
    rw [hEmit]
    change (|==> (emp ∗ _)) ⊢ (emp ∗ _)
    rw [AtomSep.emp_sepConj]
    have hLoop : ∀ (ops : List Op) (env : List Val),
        ins64OpsPureThenLoad ops = true →
        arm64V4Arch.logic.Entails
          (arm64V4Arch.logic.bupd (wpOps (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o)) .erased (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o) ops env fun env' =>
            wpTerm (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o)) .erased (ins64Ext allocOps plCanon) blkId
              (wpBlockTerm (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o)) .erased (ins64Ext allocOps plCanon) cfg btreeInsertUsize_l2 ab post post (fun o _ => onExit o))
              post post blk.term env'))
          (wpOps (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o)) .erased (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o) ops env fun env' =>
            wpTerm (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o)) .erased (ins64Ext allocOps plCanon) blkId
              (wpBlockTerm (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o)) .erased (ins64Ext allocOps plCanon) cfg btreeInsertUsize_l2 ab post post (fun o _ => onExit o))
              post post blk.term env') := by
      intro ops
      induction ops with
      | nil => intro _ h; simp [ins64OpsPureThenLoad] at h
      | cons op rest ih =>
        intro env h
        cases op with
        | pure pop argVars =>
          simp only [ins64OpsPureThenLoad] at h
          exact (@instElimBupdWpOpsPure SepProp
            (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o))
            (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o)
            pop argVars rest env _ ⟨ih _ h⟩).elim_bupd
        | load w a =>
          exact (instElimBupdWpOpsLoad
            (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o))
            (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o)
            w a rest env _).elim_bupd
        | _ => simp [ins64OpsPureThenLoad] at h
    exact hLoop blk.ops args.reverse hOk

theorem ins64_wpBlk_bupd_load_left {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val) (P Q F : SepProp)
    (hOk : (match btreeInsertUsize_l2.blocks[blkId]? with
            | some blk => ins64OpsPureThenLoad blk.ops
            | none => false) = true)
    (hUpd : P ⊢ |==> Q)
    (hCont : (Q ∗ F) ⊢ (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk blkId args) :
    (P ∗ F) ⊢ (ins64Ctx onExit allocOps plCanon cfg ab post).wpBlk blkId args :=
  Entails.trans (sepConj_mono hUpd (bupd_intro F)) <|
  Entails.trans (bupd_sepConj Q F) <|
  Entails.trans (bupd_mono hCont)
    (ins64_wpBlk_bupd_load allocOps plCanon cfg ab post blkId args hOk)


/-! ### Section 5c: Full Leaf Split (`b19`–`b31`) -/

@[expose] def ins64OpsPureThenStore : List Op → Bool
  | .pure _ _ :: rest => ins64OpsPureThenStore rest
  | .store _ _ _ :: _ => true
  | _ => false

theorem ins64_wpOps_bupd_pure_store_left {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (ops : List Op) (env : List Val) (k : List Val → SepProp) (P Q F : SepProp)
    (hOk : ins64OpsPureThenStore ops = true)
    (hUpd : P ⊢ |==> Q)
    (hCont : (Q ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o))
        .erased (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o) ops env k) :
    (P ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o))
        .erased (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o) ops env k := by
  refine Entails.trans (sepConj_mono hUpd (bupd_intro F)) ?_
  refine Entails.trans (bupd_sepConj Q F) ?_
  refine Entails.trans (bupd_mono hCont) ?_
  have hLoop : ∀ (ops : List Op) (env : List Val),
      ins64OpsPureThenStore ops = true →
      (|==> wpOps (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o))
          .erased (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o) ops env k) ⊢
        wpOps (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o))
          .erased (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o) ops env k := by
    intro ops
    induction ops with
    | nil => intro _ h; simp [ins64OpsPureThenStore] at h
    | cons op rest ih =>
      intro env h
      cases op with
      | pure pop argVars =>
        simp only [ins64OpsPureThenStore] at h
        exact (@instElimBupdWpOpsPure SepProp
          (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o))
          (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o)
          pop argVars rest env _ ⟨ih _ h⟩).elim_bupd
      | store w a v =>
        exact (instElimBupdWpOpsStore
          (progArch arm64V4Arch .erased ins64Prog (ins64Ext allocOps plCanon) cfg (fun o _ => onExit o))
          (ins64Ext allocOps plCanon) cfg ab (fun o _ => onExit o)
          w a v rest env _).elim_bupd
      | _ => simp [ins64OpsPureThenStore] at h
  exact hLoop ops env hOk


end VerifiedLibraries.RustStd.Collections
