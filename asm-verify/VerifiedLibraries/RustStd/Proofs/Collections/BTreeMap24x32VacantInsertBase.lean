/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeInsertUsizeLeaf
public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32VacantInsertDecomp

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.Focus
import ProofLib.Core.Pure.Bytes

/-!
# Shared V5 `MidProg` Setup & Spatial Helpers for `VacantEntry<K, V>::insert_entry` (`24x32`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.BTreeMap

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Collections.BTreeInsertUsizeAux
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32VacantInsertDecomp

/-! ## 1. V5 `MidProg` & `Arm64EnvCtx` Setup -/

theorem vac24_cc0_eq :
    btreeMap24x32VacantInsert_ccTable.lookup 0 = some (aapcs64Sret 2) := by decide
theorem vac24_cc1_eq :
    btreeMap24x32VacantInsert_ccTable.lookup 1 = some (aapcs64CallConv 0 0 0 0 false) := by decide
theorem vac24_cc2_eq :
    btreeMap24x32VacantInsert_ccTable.lookup 2 = some (aapcs64CallConv 2 1 0 0 false) := by decide
theorem vac24_cc3_eq :
    btreeMap24x32VacantInsert_ccTable.lookup 3 = some (aapcs64CallConv 3 0 0 0 false) := by decide
theorem vac24_frameSize_eq : btreeMap24x32VacantInsert_hints.frameSize = 368 := rfl

@[expose] def vac24StackOf (allocStack : Nat) : SymId → Nat
  | 0 => 0
  | 1 => allocStack
  | 2 => 0
  | 3 => 0
  | 4 => 368 + allocStack
  | _ => 0

@[expose] def vac24Prog : MidProg :=
  MidProg.add MidProg.empty 4
    { fn := btreeMap24x32VacantInsert_l2
      cc := 0
      abPred := FrameChunksAbLayout btreeMap24x32VacantInsert_hints.frameSize
        btreeMap24x32VacantInsert_hints.chunks }

@[expose] def vac24Ext {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement) : Arm64EnvCtx :=
  { symAddr := fun s =>
      match s with
      | 0 => plCanon.symAddr btreeSymNoAllocShim
      | 1 => plCanon.symAddr btreeSymAlloc
      | 2 => plCanon.symAddr btreeSymMemmove
      | 3 => plCanon.symAddr btreeSymMemcpy
      | 4 => plCanon.atomAddr btreeMap24x32VacantInsertCanonAtom.id
      | _ => 0#64
    callConvs := btreeMap24x32VacantInsert_ccTable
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

theorem vac24Ext_noAllocShim {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement) :
    (vac24Ext allocOps plCanon).calls 0 1
      (V4CallSpec.ofCallSpecExact 1 0 0 btreeNoAllocShimCallSpec) :=
  Or.inl ⟨rfl, rfl, rfl⟩

theorem vac24Ext_alloc {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (b : B) (req : Nat) (hcan : allocOps.canAlloc b req) :
    (vac24Ext allocOps plCanon).calls 1 2
      (V4CallSpec.ofCallSpecExact 2 2 1
        (btreeAllocCallSpec allocOps.pool allocOps.block allocOps.validAlloc allocOps.allocStep
          b req allocOps.allocStackNeed)) :=
  Or.inr (Or.inl ⟨rfl, rfl, b, req, hcan, rfl⟩)

theorem vac24Ext_memmove {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (base : BitVec 64) (srcBs : List (BitVec 8)) (shift : Nat) :
    (vac24Ext allocOps plCanon).calls 2 3
      (V4CallSpec.ofCallSpecExact 3 3 0 (btreeMemmoveShiftRightCallSpec base srcBs shift)) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, base, srcBs, shift, rfl⟩))

theorem vac24Ext_memcpy {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (srcBs : List (BitVec 8)) :
    (vac24Ext allocOps plCanon).calls 3 3
      (V4CallSpec.ofCallSpecExact 3 3 0 (btreeMemcpyUninitCallSpec srcBs)) :=
  Or.inr (Or.inr (Or.inr ⟨rfl, rfl, srcBs, rfl⟩))

abbrev vac24Ctx {B : Type} (onExit : ProcessOutcome → Prop) {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp) :
    MidBlockCtx arm64V4Arch .erased where
  prog := vac24Prog
  ext := vac24Ext allocOps plCanon
  cfg := cfg
  onExit := fun o _ => onExit o
  fn := btreeMap24x32VacantInsert_l2
  ab := ab
  post := post

theorem vac24ExtSound {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl) (memOps : BTreeMemOps onExit pl)
    (hallocCtx : ctx ⊢ allocOps.Ctx) (hmemCtx : ctx ⊢ memOps.Ctx)
    (hNoAllocAddr : plCanon.symAddr btreeSymNoAllocShim = pl.symAddr allocOps.noAllocSym)
    (hAllocAddr : plCanon.symAddr btreeSymAlloc = pl.symAddr allocOps.allocSym)
    (hMemmoveAddr : plCanon.symAddr btreeSymMemmove = pl.symAddr memOps.memmoveSym)
    (hMemcpyAddr : plCanon.symAddr btreeSymMemcpy = pl.symAddr memOps.memcpySym) :
    Arm64ExtSound onExit ctx (vac24Ext allocOps plCanon)
      (vac24StackOf allocOps.allocStackNeed) .sysv := by
  intro sym ccId calleeCc sig spec hCall hLookup hSig
  rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, b, req, hcan, rfl⟩ |
    ⟨rfl, rfl, base, srcBs, shift, rfl⟩ | ⟨rfl, rfl, srcBs, rfl⟩
  · have hcc : calleeCc = aapcs64CallConv 0 0 0 0 false := by
      simp only [vac24Ext, vac24_cc1_eq, Option.some.injEq] at hLookup; exact hLookup.symm
    subst hcc
    have hsig : sig = CallSig.c 0 0 0 := by
      change callConvToCallSig? (aapcs64CallConv 0 0 0 0 false) 0 .sysv = some sig at hSig
      cases hSig; rfl
    subst hsig
    simp only [vac24Ext, hNoAllocAddr]
    exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
      (Entails.trans hallocCtx allocOps.no_alloc_shim_fnSpecAt)
  · have hcc : calleeCc = aapcs64CallConv 2 1 0 0 false := by
      simp only [vac24Ext, vac24_cc2_eq, Option.some.injEq] at hLookup; exact hLookup.symm
    subst hcc
    have hsig : sig = CallSig.c 2 1 allocOps.allocStackNeed := by
      change callConvToCallSig? (aapcs64CallConv 2 1 0 0 false) allocOps.allocStackNeed .sysv = some sig at hSig
      cases hSig; rfl
    subst hsig
    simp only [vac24Ext, hAllocAddr]
    exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
      (Entails.trans hallocCtx (allocOps.rust_alloc_fnSpecAt b req hcan))
  · have hcc : calleeCc = aapcs64CallConv 3 0 0 0 false := by
      simp only [vac24Ext, vac24_cc3_eq, Option.some.injEq] at hLookup; exact hLookup.symm
    subst hcc
    have hsig : sig = CallSig.c 3 0 0 := by
      change callConvToCallSig? (aapcs64CallConv 3 0 0 0 false) 0 .sysv = some sig at hSig
      cases hSig; rfl
    subst hsig
    simp only [vac24Ext, hMemmoveAddr]
    exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
      (Entails.trans hmemCtx (BTreeInsertUsizeAux.BTreeMemOps.memmove_shift_right_fnSpecAt memOps base srcBs shift))
  · have hcc : calleeCc = aapcs64CallConv 3 0 0 0 false := by
      simp only [vac24Ext, vac24_cc3_eq, Option.some.injEq] at hLookup; exact hLookup.symm
    subst hcc
    have hsig : sig = CallSig.c 3 0 0 := by
      change callConvToCallSig? (aapcs64CallConv 3 0 0 0 false) 0 .sysv = some sig at hSig
      cases hSig; rfl
    subst hsig
    simp only [vac24Ext, hMemcpyAddr]
    exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _)
      (Entails.trans hmemCtx (BTreeInsertUsizeAux.BTreeMemOps.memcpy_uninit_fnSpecAt memOps srcBs))

theorem vac24ProgLinked {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (allocOps : BTreeAllocOps B onExit pl)
    (hExt : Arm64ExtSound onExit ctx (vac24Ext allocOps plCanon)
      (vac24StackOf allocOps.allocStackNeed) .sysv)
    (hCode : ctx ⊢ CodeAtomLoaded btreeMap24x32VacantInsertCanonAtom plCanon)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded btreeMap24x32VacantInsertCanonAtom
      btreeMap24x32VacantInsert_hints plCanon)
    (hNoAllocNw : plCanon.isUndefWeakTarget (.sym btreeSymNoAllocShim false) = false)
    (hAllocNw : plCanon.isUndefWeakTarget (.sym btreeSymAlloc false) = false)
    (hMemmoveNw : plCanon.isUndefWeakTarget (.sym btreeSymMemmove false) = false)
    (hMemcpyNw : plCanon.isUndefWeakTarget (.sym btreeSymMemcpy false) = false) :
    Arm64ProgLinked onExit ctx vac24Prog (vac24Ext allocOps plCanon)
      (vac24StackOf allocOps.allocStackNeed) .sysv := by
  refine (arm64ProgLinked_empty hExt).add (sym := 4) (cc := aapcs64Sret 2)
    (mf := MidFn.mk btreeMap24x32VacantInsert_l2 0
      (FrameChunksAbLayout btreeMap24x32VacantInsert_hints.frameSize
        btreeMap24x32VacantInsert_hints.chunks))
    (by simp only [vac24Ext, vac24_cc0_eq]) ?_
  intro envCtx hSym _ hCC hCalls
  have hLower := btreeMap24x32VacantInsert_lowerSoundWith_liveVeneers onExit plCanon ctx envCtx
    allocOps.allocStackNeed (fun d => vac24StackOf allocOps.allocStackNeed d.sym)
    hCode hVen
    (by intro d hd
        simp only [btreeMap24x32VacantInsert_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> simp [vac24StackOf])
    (by intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [btreeMap24x32VacantInsert_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · refine ⟨hNoAllocNw, ?_⟩
          simpa [vac24Ext, LinkPlacement.resolveTarget_sym_zero, btreeSymNoAllocShim] using
            hCalls 0 1 calleeCc sig spec hcc hsig hcall
        · refine ⟨hAllocNw, ?_⟩
          simpa [vac24Ext, LinkPlacement.resolveTarget_sym_zero, btreeSymAlloc] using
            hCalls 1 2 calleeCc sig spec hcc hsig hcall
        · refine ⟨hMemmoveNw, ?_⟩
          simpa [vac24Ext, LinkPlacement.resolveTarget_sym_zero, btreeSymMemmove] using
            hCalls 2 3 calleeCc sig spec hcc hsig hcall
        · refine ⟨hMemcpyNw, ?_⟩
          simpa [vac24Ext, LinkPlacement.resolveTarget_sym_zero, btreeSymMemcpy] using
            hCalls 3 3 calleeCc sig spec hcc hsig hcall)
  have hccEq : btreeMap24x32VacantInsert_cc = aapcs64Sret 2 := by decide
  simpa only [vac24StackOf, vac24_frameSize_eq, vac24Ext, hccEq] using hLower

/-! ## 2. Bupd & External-Call Wrappers -/

theorem vac24_wpBlk_bupd {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val)
    (hAbs : blockAbsorbsBupd btreeMap24x32VacantInsert_l2 16 blkId false = true) :
    (|==> (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk blkId args) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk blkId args :=
  wpBlockTerm_bupd_of_absorbs (A := arm64V4Arch) (fun h => by cases h) hAbs

theorem vac24_wpBlk_bupd_left {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val) (P Q F : SepProp)
    (hAbs : blockAbsorbsBupd btreeMap24x32VacantInsert_l2 16 blkId false = true)
    (hUpd : P ⊢ |==> Q)
    (hCont : (Q ∗ F) ⊢ (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk blkId args) :
    (P ∗ F) ⊢ (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk blkId args :=
  Entails.trans (sepConj_mono hUpd (bupd_intro F)) <|
  Entails.trans (bupd_sepConj Q F) <|
  Entails.trans (bupd_mono hCont) (vac24_wpBlk_bupd allocOps plCanon cfg ab post blkId args hAbs)

theorem vac24_wpOps_store_bupd {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (w : MemW) (addrVar valVar : VarId)
    (rest : List Op) (env : List Val) (k : List Val → SepProp) :
    (|==> wpOps (progArch arm64V4Arch .erased vac24Prog (vac24Ext allocOps plCanon) cfg (fun o _ => onExit o))
        .erased (vac24Ext allocOps plCanon) cfg ab (fun o _ => onExit o)
        (.store w addrVar valVar :: rest) env k) ⊢
      wpOps (progArch arm64V4Arch .erased vac24Prog (vac24Ext allocOps plCanon) cfg (fun o _ => onExit o))
        .erased (vac24Ext allocOps plCanon) cfg ab (fun o _ => onExit o)
        (.store w addrVar valVar :: rest) env k :=
  (instElimBupdWpOpsStore
    (progArch arm64V4Arch .erased vac24Prog (vac24Ext allocOps plCanon) cfg (fun o _ => onExit o))
    (vac24Ext allocOps plCanon) cfg ab (fun o _ => onExit o) w addrVar valVar rest env k).elim_bupd

theorem vac24_wpOps_load_bupd {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (w : MemW) (addrVar : VarId)
    (rest : List Op) (env : List Val) (k : List Val → SepProp) :
    (|==> wpOps (progArch arm64V4Arch .erased vac24Prog (vac24Ext allocOps plCanon) cfg (fun o _ => onExit o))
        .erased (vac24Ext allocOps plCanon) cfg ab (fun o _ => onExit o)
        (.load w addrVar :: rest) env k) ⊢
      wpOps (progArch arm64V4Arch .erased vac24Prog (vac24Ext allocOps plCanon) cfg (fun o _ => onExit o))
        .erased (vac24Ext allocOps plCanon) cfg ab (fun o _ => onExit o)
        (.load w addrVar :: rest) env k :=
  (instElimBupdWpOpsLoad
    (progArch arm64V4Arch .erased vac24Prog (vac24Ext allocOps plCanon) cfg (fun o _ => onExit o))
    (vac24Ext allocOps plCanon) cfg ab (fun o _ => onExit o) w addrVar rest env k).elim_bupd

theorem vac24_call_no_alloc_shim {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (argVars : List VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    (F : SepProp)
    (hArgs : envGetList env argVars = [])
    (hCont : F ⊢
      wpOps (progArch arm64V4Arch .erased vac24Prog (vac24Ext allocOps plCanon) cfg (fun o _ => onExit o))
        .erased (vac24Ext allocOps plCanon) cfg ab (fun o _ => onExit o) rest env k) :
    F ⊢
      wpOps (progArch arm64V4Arch .erased vac24Prog (vac24Ext allocOps plCanon) cfg (fun o _ => onExit o))
        .erased (vac24Ext allocOps plCanon) cfg ab (fun o _ => onExit o)
        (.call 0 1 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := vac24Prog) (ext := vac24Ext allocOps plCanon)
    (F := F) (by decide) (vac24Ext_noAllocShim allocOps plCanon) ?_ ?_
  · rw [hArgs]; change F ⊢ (emp ∗ F); sep_perm
  · intro rets; rw [hArgs]
    cases rets with
    | cons _ _ => change (⌜False⌝ ∗ F) ⊢ _; exact pure_sepConj_elim_left False.elim
    | nil =>
      change (emp ∗ F) ⊢ _
      simp only [List.reverse_nil, List.nil_append]
      exact Entails.trans (by sep_perm) hCont

theorem vac24_call_alloc {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (plCanon : LinkPlacement)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (b : B) (req : Nat) (hcan : allocOps.canAlloc b req)
    (argVars : List VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp)
    (F : SepProp)
    (hArgs : envGetList env argVars = [.int .w64 (BitVec.ofNat 64 req), .int .w64 8#64])
    (hCont : ∀ (ptr : BitVec 64) (b' : B),
      allocOps.validAlloc ptr req → allocOps.allocStep b req b' →
      (allocOps.block ptr req ∗ ptsToUninit ptr req ∗ allocOps.pool b' ∗ F) ⊢
        wpOps (progArch arm64V4Arch .erased vac24Prog (vac24Ext allocOps plCanon) cfg (fun o _ => onExit o))
          .erased (vac24Ext allocOps plCanon) cfg ab (fun o _ => onExit o) rest (.int .w64 ptr :: env) k) :
    (allocOps.pool b ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased vac24Prog (vac24Ext allocOps plCanon) cfg (fun o _ => onExit o))
        .erased (vac24Ext allocOps plCanon) cfg ab (fun o _ => onExit o)
        (.call 1 2 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := vac24Prog) (ext := vac24Ext allocOps plCanon)
    (F := F) (by decide) (vac24Ext_alloc allocOps plCanon b req hcan) ?_ ?_
  · rw [hArgs]
    change (allocOps.pool b ∗ F) ⊢
      ((⌜BitVec.ofNat 64 req = BitVec.ofNat 64 req ∧ (8#64 : BitVec 64) = 8#64⌝ ∗ allocOps.pool b) ∗ F)
    refine sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl)
  · intro rets; rw [hArgs]
    cases rets with
    | nil => change (⌜False⌝ ∗ F) ⊢ _; exact pure_sepConj_elim_left False.elim
    | cons r rs =>
      cases r with
      | int w ptr =>
        cases w with
        | w64 =>
          cases rs with
          | cons _ _ => change (⌜False⌝ ∗ F) ⊢ _; exact pure_sepConj_elim_left False.elim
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
        | w8 | w16 | w32 => change (⌜False⌝ ∗ F) ⊢ _; exact pure_sepConj_elim_left False.elim
      | v128 _ | bool _ => change (⌜False⌝ ∗ F) ⊢ _; exact pure_sepConj_elim_left False.elim

theorem vac24_call_memmove {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
        wpOps (progArch arm64V4Arch .erased vac24Prog (vac24Ext allocOps plCanon) cfg (fun o _ => onExit o))
          .erased (vac24Ext allocOps plCanon) cfg ab (fun o _ => onExit o) rest env k) :
    (ptsTo base .full srcBs ∗ ptsToUninit (base + BitVec.ofNat 64 srcBs.length) shift ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased vac24Prog (vac24Ext allocOps plCanon) cfg (fun o _ => onExit o))
        .erased (vac24Ext allocOps plCanon) cfg ab (fun o _ => onExit o)
        (.call 2 3 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := vac24Prog) (ext := vac24Ext allocOps plCanon)
    (F := F) (by decide) (vac24Ext_memmove allocOps plCanon base srcBs shift) ?_ ?_
  · rw [hArgs]
    change (ptsTo base .full srcBs ∗ ptsToUninit (base + BitVec.ofNat 64 srcBs.length) shift ∗ F) ⊢ _
    dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, matchGprList,
      btreeMemmoveShiftRightCallSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD,
      List.map, AbiVal.as64, Val.as64]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo base .full srcBs ∗ ptsToUninit (base + BitVec.ofNat 64 srcBs.length) shift) ∗ F) ?_
    refine sepConj_mono_left _ ?_
    exact pure_sepConj_intro_left
      ⟨rfl, rfl, by simp [Nat.mod_eq_of_lt (by omega : srcBs.length < 2 ^ 64)], hLenLt, hBound⟩ Entails.rfl
  · intro rets; rw [hArgs]
    cases rets with
    | cons _ _ => change (⌜False⌝ ∗ F) ⊢ _; exact pure_sepConj_elim_left False.elim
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

theorem vac24_call_memcpy {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
        wpOps (progArch arm64V4Arch .erased vac24Prog (vac24Ext allocOps plCanon) cfg (fun o _ => onExit o))
          .erased (vac24Ext allocOps plCanon) cfg ab (fun o _ => onExit o) rest env k) :
    (ptsToUninit dst srcBs.length ∗ ptsTo src .full srcBs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased vac24Prog (vac24Ext allocOps plCanon) cfg (fun o _ => onExit o))
        .erased (vac24Ext allocOps plCanon) cfg ab (fun o _ => onExit o)
        (.call 3 3 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (P := vac24Prog) (ext := vac24Ext allocOps plCanon)
    (F := F) (by decide) (vac24Ext_memcpy allocOps plCanon srcBs) ?_ ?_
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
    refine sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hDstBnd, hSrcBnd⟩ Entails.rfl)
  · intro rets; rw [hArgs]
    cases rets with
    | cons _ _ => change (⌜False⌝ ∗ F) ⊢ _; exact pure_sepConj_elim_left False.elim
    | nil =>
      change ((ptsTo dst .full srcBs ∗ ptsTo src .full srcBs) ∗ F) ⊢ _
      simp only [List.reverse_nil, List.nil_append]
      exact Entails.trans (by sep_perm) hCont

/-! ## 3. Alloca `272` B Stack-Frame Partition & Reclaim -/

/-- Any `n`-byte stack slot (initialized or uninitialized) that can be reclaimed to `ptsToUninit p n`. -/
@[expose] def vac24AnyBytes (p : BitVec 64) (n : Nat) : SepProp :=
  ∃ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ ptsTo p .full bs

theorem vac24AnyBytes_to_uninit (p : BitVec 64) (n : Nat) :
    vac24AnyBytes p n ⊢ |==> ptsToUninit p n := by
  unfold vac24AnyBytes
  refine sepExists_elim fun bs => pure_sepConj_elim_left fun hlen => ?_
  have h := ptsTo_uninit_of_full p bs
  rwa [hlen] at h

theorem ptsToU64_to_uninit_bupd (p : BitVec 64) (v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 :=
  ptsToU64_to_uninit p v

theorem ptsToU128_to_uninit_bupd (p : BitVec 64) (v : BitVec 128) :
    ptsToU128 p .full v ⊢ |==> ptsToUninit p 16 :=
  ptsToU128_to_uninit p v

/-- Any `16`-byte stack slot (either `ptsToUninit p 16` or `ptsToU128 p .full v`). -/
@[expose] def vac24Slot16 (p : BitVec 64) : SepProp :=
  ptsToUninit p 16

/-- 48-byte scratch region `[p .. p + 48)` split into three `16`-byte `ptsToUninit` chunks. -/
abbrev vac24Uninit48 (p : BitVec 64) : SepProp :=
  ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16

theorem vac24Uninit48_eq (p : BitVec 64) :
    ptsToUninit p 48 = vac24Uninit48 p := by
  have h1 := ptsToUninit_split p 16 32 (by decide)
  have h2 := ptsToUninit_split (p + 16#64) 16 16 (by decide)
  rw [h1, h2]
  have h32 : (p + 16#64) + 16#64 = p + 32#64 := by bv_omega
  rw [h32]

/-- The `64`-byte lower alloca slots `[ab0 + 0x00 .. ab0 + 0x40)` as eight `8`-byte chunks. -/
abbrev vac24LowSlots (ab0 : BitVec 64) : SepProp :=
  ptsToUninit ab0 8 ∗
  ptsToUninit (ab0 + 0x8#64) 8 ∗
  ptsToUninit (ab0 + 0x10#64) 8 ∗
  ptsToUninit (ab0 + 0x18#64) 8 ∗
  ptsToUninit (ab0 + 0x20#64) 8 ∗
  ptsToUninit (ab0 + 0x28#64) 8 ∗
  ptsToUninit (ab0 + 0x30#64) 8 ∗
  ptsToUninit (ab0 + 0x38#64) 8

theorem vac24LowSlots_eq (ab0 : BitVec 64) :
    ptsToUninit ab0 64 = vac24LowSlots ab0 := by
  have h1 := ptsToUninit_split ab0 56 8 (by decide)
  have h2 := ptsToUninit_split ab0 48 8 (by decide)
  have h3 := ptsToUninit_split ab0 40 8 (by decide)
  have h4 := ptsToUninit_split ab0 32 8 (by decide)
  have h5 := ptsToUninit_split ab0 24 8 (by decide)
  have h6 := ptsToUninit_split ab0 16 8 (by decide)
  have h7 := ptsToUninit_split ab0 8 8 (by decide)
  rw [h1, h2, h3, h4, h5, h6, h7]
  dsimp only [vac24LowSlots]
  apply Entails.antisymm <;> sep_perm

/-- Full partition of the `272`-byte alloca `[ab0 .. ab0 + 272)` into:
    - `0x00..0x40` (`64` B): eight `8`-byte scalar slots (`vac24LowSlots`),
    - `0x40..0x70` (`48` B): `sepKey[8..24]` + `sepVal[0..32]` (`vac24Uninit48 (ab0 + 0x40)`),
    - `0x70..0xa0` (`48` B): scratch val32 / med temp (`vac24Uninit48 (ab0 + 0x70)`),
    - `0xa0..0xd0` (`48` B): `[x29 - 0x70 .. x29 - 0x40)` (`vac24Uninit48 (ab0 + 0xa0)`),
    - `0xd0..0x100` (`48` B): `[x29 - 0x40 .. x29 - 0x10)` (`vac24Uninit48 (ab0 + 0xd0)`),
    - `0x100..0x110` (`16` B): unused alignment tail. -/
abbrev vac24AllocaParts (ab0 : BitVec 64) : SepProp :=
  vac24LowSlots ab0 ∗
  vac24Uninit48 (ab0 + 0x40#64) ∗
  vac24Uninit48 (ab0 + 0x70#64) ∗
  vac24Uninit48 (ab0 + 0xa0#64) ∗
  vac24Uninit48 (ab0 + 0xd0#64) ∗
  ptsToUninit (ab0 + 0x100#64) 16

theorem vac24Alloca_split (ab0 : BitVec 64) :
    ptsToUninit ab0 272 = vac24AllocaParts ab0 := by
  have h1 := ptsToUninit_split ab0 256 16 (by decide)
  have h2 := ptsToUninit_split ab0 208 48 (by decide)
  have h3 := ptsToUninit_split ab0 160 48 (by decide)
  have h4 := ptsToUninit_split ab0 112 48 (by decide)
  have h5 := ptsToUninit_split ab0 64 48 (by decide)
  rw [h1, h2, h3, h4, h5, vac24LowSlots_eq,
      vac24Uninit48_eq (ab0 + 0x40#64), vac24Uninit48_eq (ab0 + 0x70#64),
      vac24Uninit48_eq (ab0 + 0xa0#64), vac24Uninit48_eq (ab0 + 0xd0#64)]
  dsimp only [vac24AllocaParts]
  apply Entails.antisymm <;> sep_perm

theorem midAllocaRes_vac24_eq (ab : AllocaId → BitVec 64) :
    midAllocaRes arm64V4Arch.logic btreeMap24x32VacantInsert_l2.allocas ab =
      (⌜(ab 0).toNat + 272 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 272) := by
  have hall : btreeMap24x32VacantInsert_l2.allocas = [{ size := 272, align := 16 }] := by decide
  rw [hall]
  simp only [midAllocaRes, midAllocaResAux]
  change (⌜(ab 0).toNat + 272 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 272 ∗ emp)) = _
  rw [sepConj_emp]

theorem bupd_vac24Uninit48_of_v128 (p : BitVec 64) (q0 q1 q2 : BitVec 128) :
    (ptsToU128 p .full q0 ∗ ptsToU128 (p + 16#64) .full q1 ∗ ptsToU128 (p + 32#64) .full q2) ⊢
      |==> vac24Uninit48 p := by
  refine Entails.trans (sepConj_mono (ptsToU128_to_uninit p q0)
    (Entails.trans (sepConj_mono (ptsToU128_to_uninit (p + 16#64) q1)
      (ptsToU128_to_uninit (p + 32#64) q2)) (bupd_sepConj _ _))) (bupd_sepConj _ _)

/-! ## 4. 24B/32B Byte/SIMD & Bitvector Arithmetic Helpers -/

theorem ptsTo_encodeLE_w128 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 128) :
    ptsTo addr dq (Val.encodeLE .w128 (.v128 v)) = ptsToU128 addr dq v := rfl

theorem ptsTo_encodeLE_w64_v (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsTo addr dq (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 addr dq v := rfl

theorem ptsTo_encodeLE_w16_v (addr : BitVec 64) (dq : Dfrac) (v : BitVec 16) :
    ptsTo addr dq (Val.encodeLE .w16 (.int .w16 v)) = ptsToU16 addr dq v := rfl

theorem vac24_ptsTo_leBytes128 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 128) :
    ptsTo addr dq (AsmCore.leBytes128 v) = ptsToU128 addr dq v := rfl

theorem vac24_ptsTo_leBytes64 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsTo addr dq (AsmCore.leBytes64 v) = ptsToU64 addr dq v := rfl

theorem vac24_ptsTo_leBytes16 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 16) :
    ptsTo addr dq (AsmCore.leBytes16 v) = ptsToU16 addr dq v := rfl

theorem leBytes64_append_leBytes128_of_len24 {bs : List (BitVec 8)} (h : bs.length = 24) :
    AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs 0) ++
      AsmCore.leBytes128 (AsmCore.word128OfBytesLE bs 8) = bs := by
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (l := bs.drop 8) (by simp [h]),
      List.take_append_drop]

/-- Split a `24`-byte `ptsTo` cell into an `8`-byte `ptsToU64` at `p` and a `16`-byte
    `ptsToU128` at `p + 8` (matching `rustc`'s promoted-key split loads/stores). -/
theorem ptsTo_24_split_u64_v128 {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 24) :
    ptsTo p .full bs =
      (ptsToU64 p .full (AsmCore.word64OfBytesLE bs 0) ∗
       ptsToU128 (p + 8#64) .full (AsmCore.word128OfBytesLE bs 8)) := by
  conv => lhs; rw [← leBytes64_append_leBytes128_of_len24 h]
  rw [ptsTo_append (by simp [AsmCore.leBytes64, AsmCore.leBytes128])]
  simp [AsmCore.leBytes64, ptsToU64, ptsToU128]

theorem ptsTo_24_join_u64_v128 (p : BitVec 64) (lo : BitVec 64) (hi : BitVec 128) :
    (ptsToU64 p .full lo ∗ ptsToU128 (p + 8#64) .full hi) =
      ptsTo p .full (AsmCore.leBytes64 lo ++ AsmCore.leBytes128 hi) := by
  rw [ptsTo_append (by simp [AsmCore.leBytes64, AsmCore.leBytes128])]
  simp [AsmCore.leBytes64, ptsToU64, ptsToU128]

theorem ptsToUninit_24_split_u64_v128 (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16) :=
  ptsToUninit_split p 8 16 (by decide)

/-- `cmn x, #1` (`x + 1 == 0`) is false whenever `x ≠ 0xffffffffffffffff#64` (`rawKeyNoNiche`). -/
theorem rawKeyNoNiche_add_one_ne_zero {bs : List (BitVec 8)} (h : rawKeyNoNiche bs) :
    AsmCore.word64OfBytesLE bs 0 + 1#64 ≠ 0#64 := by
  intro heq
  apply h.2
  have : AsmCore.word64OfBytesLE bs 0 = 0#64 - 1#64 := by
    calc AsmCore.word64OfBytesLE bs 0
        = (AsmCore.word64OfBytesLE bs 0 + 1#64) - 1#64 := by bv_omega
      _ = 0#64 - 1#64 := by rw [heq]
  simpa using this

theorem vac24_bv16_zext64 (n : Nat) (hn : n < 2 ^ 16) :
    (BitVec.ofNat 16 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

theorem vac24_bv16_zext32 (n : Nat) (hn : n < 2 ^ 16) :
    (BitVec.ofNat 16 n).zeroExtend 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]

theorem vac24_bv64_trunc16 (n : Nat) :
    (BitVec.ofNat 64 n).truncate 16 = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq; simp

theorem vac24_bv64_trunc32 (n : Nat) :
    (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp

theorem vac24_mul24_shl3 (n : Nat) (hn : n < 2 ^ 58) :
    (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 3 = BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 24 * n < 2 ^ 64)]
  omega

theorem vac24_shl5_mul32 (n : Nat) (hn : n < 2 ^ 58) :
    BitVec.ofNat 64 n <<< 5 = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n * 32 < 2 ^ 64)]
  omega

theorem vac24_shl3_mul8 (n : Nat) (hn : n < 2 ^ 60) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n * 8 < 2 ^ 64)]
  omega

theorem vac24_mul24_ofNat (n : Nat) (hn : n < 2 ^ 58) :
    BitVec.ofNat 64 n * 24#64 = BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mul_comm]

theorem vac24_umaddl24 (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).zeroExtend 64 * (24#32 : BitVec 32).zeroExtend 64 =
      BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt hn, Nat.mul_comm]

theorem vac24_smaddl24 (n : Nat) (hn : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).signExtend 64 * (24#32 : BitVec 32).signExtend 64 =
      BitVec.ofNat 64 (24 * n) := by
  have hs1 : (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    have hmsb : (BitVec.ofNat 32 n).msb = false := by
      rw [BitVec.msb_eq_decide]
      simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]; omega
    rw [BitVec.toNat_signExtend]
    simp [hmsb, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  have hs2 : (24#32 : BitVec 32).signExtend 64 = 24#64 := by decide
  rw [hs1, hs2]
  exact vac24_mul24_ofNat n (by omega)

/-! ## 5. Fresh `632` B Leaf & `728` B Internal Node Uninit Partitions -/

/-- Partition a freshly allocated `632`-byte (`0x278`) leaf buffer into its exact `btreeLayout24x32`
    fields: `vals[0..11]` (`352` B), `parent` (`8` B), `keys[0..11]` (`264` B), `parent_idx` (`2` B),
    `len` (`2` B), and trailing leaf padding (`4` B). -/
theorem ptsToUninit_632_split_leaf (p : BitVec 64) :
    ptsToUninit p 632 =
      (ptsToUninit p 352 ∗
       ptsToUninit (p + 0x160#64) 8 ∗
       ptsToUninit (p + 0x168#64) 264 ∗
       ptsToUninit (p + 0x270#64) 2 ∗
       ptsToUninit (p + 0x272#64) 2 ∗
       ptsToUninit (p + 0x274#64) 4) := by
  have h1 := ptsToUninit_split p 628 4 (by decide)
  have h2 := ptsToUninit_split p 626 2 (by decide)
  have h3 := ptsToUninit_split p 624 2 (by decide)
  have h4 := ptsToUninit_split p 360 264 (by decide)
  have h5 := ptsToUninit_split p 352 8 (by decide)
  rw [h1, h2, h3, h4, h5]
  apply Entails.antisymm <;> sep_perm

/-- Partition a freshly allocated `728`-byte (`0x2d8`) internal-node buffer into its `632`-byte
    leaf prefix plus the `96`-byte `edges[0..12]` array at `+0x278`. -/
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

/-! ## 6. Ramified Value-Slot Focus on a Leaf `BTreeNodeBodyKV` -/

/-- Focus out value slot `idx` from a `24x32` leaf body, exposing `relocRep 32 valHeap (nodePtr + idx*32) v`
    together with a ramified wand that accepts any replacement `v' : V` and reconstructs
    `BTreeNodeBodyKV` for `.leaf (es.set idx (k, v'))`. -/
theorem btreeNodeBodyKV_leaf_focus_val {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (nodePtr : BitVec 64) (es : List (K × V))
    (idx : Nat) (k : K) (v : V)
    (hidx : idx < es.length) (hget : es[idx]'hidx = (k, v)) :
    BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap nodePtr (.leaf es) ⊢
      relocRep 32 valHeap (nodePtr + BitVec.ofNat 64 (idx * 32)) v ∗
      (∀ₛ (v' : V),
        relocRep 32 valHeap (nodePtr + BitVec.ofNat 64 (idx * 32)) v' -∗
        BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap nodePtr (.leaf (es.set idx (k, v')))) := by
  rw [btreeNodeBodyKV_leaf_raw]
  refine sepExists_elim fun valsBs => sepExists_elim fun keysBs =>
    pure_sepConj_elim_left fun ⟨hne, hal, hwrap, hlenLe, hkLen, hkAll, hvLen, hvAll⟩ => ?_
  have h264v : 32 * valsBs.length ≤ 2 ^ 64 := by
    simp [BTREE_CAPACITY, BTREE_B] at hlenLe; omega
  have hidxV : idx < valsBs.length := by omega
  have hidxM : idx < (es.map Prod.snd).length := by simp [hidx]
  have hValSplit := ptsTo_allLen_split_slot (base := nodePtr) (stride := 32) hvAll hidxV h264v
  have hHeapSplit := HeapElemsOwn_split_slot valHeap (bss := valsBs) (xs := es.map Prod.snd)
    (by simp [hvLen]) hidxM
  have hGetSnd : (es.map Prod.snd)[idx]'hidxM = v := by simp [hget]
  have hValLen : (valsBs[idx]'hidxV).length = 32 := hvAll _ (List.getElem_mem hidxV)
  have hAddrComm : nodePtr + BitVec.ofNat 64 (32 * idx) = nodePtr + BitVec.ofNat 64 (idx * 32) := by
    rw [Nat.mul_comm]
  rw [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn]
  simp only [btreeLayout24x32, BitVec.add_zero] at hValSplit ⊢
  rw [hValSplit, hHeapSplit, hGetSnd, hAddrComm]
  -- Pull out `relocRep 32 valHeap (nodePtr + idx*32) v` and build the wand for any `v'`.
  have hFocus : (ptsTo (nodePtr + BitVec.ofNat 64 (idx * 32)) .full (valsBs[idx]'hidxV) ∗
                 valHeap (valsBs[idx]'hidxV) v) ⊢
      relocRep 32 valHeap (nodePtr + BitVec.ofNat 64 (idx * 32)) v := by
    unfold relocRep
    refine Entails.trans ?_ (sepExists_intro _ (valsBs[idx]'hidxV))
    exact pure_sepConj_intro_left hValLen Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (nodePtr + BitVec.ofNat 64 (idx * 32)) .full (valsBs[idx]'hidxV) ∗
     valHeap (valsBs[idx]'hidxV) v) ∗
    (block nodePtr 632 ∗
     ptsTo (nodePtr + BitVec.ofNat 64 360) .full keysBs.flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
     ptsTo nodePtr .full (valsBs.take idx).flatten ∗
     ptsTo (nodePtr + BitVec.ofNat 64 (32 * (idx + 1))) .full (valsBs.drop (idx + 1)).flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
     ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
     ptsToUninit (nodePtr + 0x274#64) 4 ∗
     HeapElemsOwn keyHeap keysBs (es.map Prod.fst) ∗
     HeapElemsOwn valHeap (valsBs.take idx) ((es.map Prod.snd).take idx) ∗
     HeapElemsOwn valHeap (valsBs.drop (idx + 1)) ((es.map Prod.snd).drop (idx + 1)))) ?_
  refine sepConj_mono hFocus ?_
  refine sepForall_intro fun v' => sepImp_intro ?_
  unfold relocRep
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun valBs' => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜valBs'.length = 32⌝ ∗
    (ptsTo (nodePtr + BitVec.ofNat 64 (idx * 32)) .full valBs' ∗
     valHeap valBs' v' ∗
     block nodePtr 632 ∗
     ptsTo (nodePtr + BitVec.ofNat 64 360) .full keysBs.flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
     ptsTo nodePtr .full (valsBs.take idx).flatten ∗
     ptsTo (nodePtr + BitVec.ofNat 64 (32 * (idx + 1))) .full (valsBs.drop (idx + 1)).flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
     ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
     ptsToUninit (nodePtr + 0x274#64) 4 ∗
     HeapElemsOwn keyHeap keysBs (es.map Prod.fst) ∗
     HeapElemsOwn valHeap (valsBs.take idx) ((es.map Prod.snd).take idx) ∗
     HeapElemsOwn valHeap (valsBs.drop (idx + 1)) ((es.map Prod.snd).drop (idx + 1)))) ?_
  refine pure_sepConj_elim_left fun hv'Len => ?_
  rw [btreeNodeBodyKV_leaf_raw]
  refine Entails.trans ?_ (sepExists_intro _ (valsBs.set idx valBs'))
  refine Entails.trans ?_ (sepExists_intro _ keysBs)
  have hvAll' : AllLen 32 (valsBs.set idx valBs') := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    by_cases hje : j = idx
    · subst hje; simp [hv'Len]
    · rw [List.getElem_set_ne (by omega)]; exact hvAll _ (List.getElem_mem _)
  have hMapFst : (es.set idx (k, v')).map Prod.fst = es.map Prod.fst := by
    apply List.ext_getElem (by simp)
    intro j hj _
    by_cases hje : j = idx
    · subst hje; simp [hget]
    · simp only [List.getElem_map]; rw [List.getElem_set_ne (by omega)]
  have hMapSnd : (es.set idx (k, v')).map Prod.snd = (es.map Prod.snd).set idx v' := by
    apply List.ext_getElem (by simp)
    intro j hj _
    by_cases hje : j = idx
    · subst hje; simp
    · simp only [List.getElem_map]; rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      simp
  have hRejoinVal := ptsTo_allLen_rejoin_slot (base := nodePtr) (stride := 32) hvAll hidxV hv'Len h264v
  rw [hAddrComm] at hRejoinVal
  have hRejoinHeap :
      HeapElemsOwn valHeap (valsBs.set idx valBs') ((es.set idx (k, v')).map Prod.snd) =
      (HeapElemsOwn valHeap (valsBs.take idx) ((es.map Prod.snd).take idx) ∗
       valHeap valBs' v' ∗
       HeapElemsOwn valHeap (valsBs.drop (idx + 1)) ((es.map Prod.snd).drop (idx + 1))) := by
    rw [hMapSnd]
    have hsplit' := HeapElemsOwn_split_slot valHeap (bss := valsBs.set idx valBs')
      (xs := (es.map Prod.snd).set idx v') (by simp [hvLen]) (by simp; exact hidx)
    rw [hsplit']
    have ht1 : (valsBs.set idx valBs').take idx = valsBs.take idx := by
      apply List.ext_getElem (by simp)
      intro j hj _
      simp only [List.length_take, List.length_set, Nat.lt_min] at hj
      simp only [List.getElem_take]
      exact List.getElem_set_ne (by omega) _
    have ht2 : ((es.map Prod.snd).set idx v').take idx = (es.map Prod.snd).take idx := by
      apply List.ext_getElem (by simp)
      intro j hj _
      simp only [List.length_take, List.length_set, Nat.lt_min] at hj
      simp only [List.getElem_take]
      exact List.getElem_set_ne (by omega) _
    have hd1 : (valsBs.set idx valBs').drop (idx + 1) = valsBs.drop (idx + 1) := by
      apply List.ext_getElem (by simp)
      intro j hj _
      simp only [List.getElem_drop]
      exact List.getElem_set_ne (by omega) _
    have hd2 : ((es.map Prod.snd).set idx v').drop (idx + 1) = (es.map Prod.snd).drop (idx + 1) := by
      apply List.ext_getElem (by simp)
      intro j hj _
      simp only [List.getElem_drop]
      exact List.getElem_set_ne (by omega) _
    simp only [ht1, ht2, hd1, hd2, List.getElem_set_self]
  refine pure_sepConj_intro_left
    ⟨hne, hal, hwrap, by simpa using hlenLe, by simpa using hkLen, hkAll,
     by simpa using hvLen, hvAll'⟩ ?_
  simp only [BTreeNodeLayout.lenPtr, BTreeNodeLayout.leafPadOwn, BTreeNodeLayout.padSegsOwn,
    BitVec.add_zero, List.length_set, hMapFst, sepConj_emp]
  rw [← hRejoinVal, hRejoinHeap]
  sep_perm

/-! ## 7. Shared Epilogue Lemmas (`b56` and `b55`) -/

/-- Shared epilogue `b56` (`+062c..+065c`):
    increments `map.length` (`[mapPtr + 0x10]`), writes the `32`-byte `OccupiedEntry`
    `(outNodePtr, outHeight, outIdx, mapPtr)` to `sretPtr`, reclaims `abRes` to
    `ptsToUninit (ab 0) 272` via `bupd` right before storing, and returns `[]`. -/
theorem vac24_epilogue_b56_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp)
    (sretPtr mapPtr outNodePtr : BitVec 64) (outHeight outIdx oldSize : Nat)
    (abRes F : SepProp)
    (hAbReclaim : abRes ⊢ |==> ptsToUninit (ab 0) 272)
    (hDone :
      (ptsToUninit (ab 0) 272 ∗
       ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 (oldSize + 1)) ∗
       RustBTreeOccupiedEntryAt sretPtr outNodePtr outHeight outIdx mapPtr ∗ F) ⊢
        post []) :
    (abRes ∗
     ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldSize) ∗
     ptsToUninit sretPtr 32 ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 56
        [.int .w64 outNodePtr, .int .w64 sretPtr, .int .w64 mapPtr,
         .int .w64 (BitVec.ofNat 64 outIdx), .int .w64 (BitVec.ofNat 64 outHeight)] := by
  have hsretSplit : ptsToUninit sretPtr 32 =
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
       ptsToUninit (sretPtr + 0x10#64) 8 ∗ ptsToUninit (sretPtr + 0x18#64) 8) := by
    have h1 := ptsToUninit_split sretPtr 24 8 (by decide)
    have h2 := ptsToUninit_split sretPtr 16 8 (by decide)
    have h3 := ptsToUninit_split sretPtr 8 8 (by decide)
    rw [h1, h2, h3]
    apply Entails.antisymm <;> sep_perm
  rw [hsretSplit]
  prog_enter
  prog_steps 3
  refine Entails.trans (by sep_perm : _ ⊢ abRes ∗ _) ?_
  refine Entails.trans (sepConj_mono hAbReclaim (bupd_intro _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_)
    (vac24_wpOps_store_bupd allocOps plCanon cfg ab _ _ _ _ _ _))
  prog_steps_block
  have hadd : BitVec.ofNat 64 oldSize + 1#64 = BitVec.ofNat 64 (oldSize + 1) := by
    rw [← BitVec.ofNat_add]
  simp only [ptsTo_encodeLE_w64_v, vac24_ptsTo_leBytes64, hadd]
  refine Entails.trans ?_ hDone
  unfold RustBTreeOccupiedEntryAt
  sep_perm

/-- Shared epilogue `b55` (`+061c..+0628` → `b56`):
    reloads `(outHeight, outNodePtr, outIdx, sretPtr, entryPtr)` from `[ab0 + 0x00 .. ab0 + 0x28)`,
    loads `mapPtr = [entryPtr + 0x18]`, reclaims the `272`-byte alloca, and enters `b56`. -/
theorem vac24_epilogue_b55_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp)
    (entryPtr sretPtr mapPtr outNodePtr : BitVec 64) (outHeight outIdx oldSize : Nat) (F : SepProp)
    (hDone :
      (ptsToUninit (ab 0) 272 ∗
       ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
       ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 (oldSize + 1)) ∗
       RustBTreeOccupiedEntryAt sretPtr outNodePtr outHeight outIdx mapPtr ∗ F) ⊢
        post []) :
    (ptsToU64 (ab 0) .full (BitVec.ofNat 64 outHeight) ∗
     ptsToU64 (ab 0 + 0x8#64) .full outNodePtr ∗
     ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 outIdx) ∗
     ptsToU64 (ab 0 + 0x18#64) .full sretPtr ∗
     ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
     ptsToUninit (ab 0 + 0x28#64) 232 ∗
     ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
     ptsToU64 (mapPtr + 0x10#64) .full (BitVec.ofNat 64 oldSize) ∗
     ptsToUninit sretPtr 32 ∗ F) ⊢
      (vac24Ctx onExit allocOps plCanon cfg ab post).wpBlk 55 [] := by
  prog_steps_block
  have hReclaim :
      (ptsToU64 (ab 0) .full (BitVec.ofNat 64 outHeight) ∗
       ptsToU64 (ab 0 + 0x8#64) .full outNodePtr ∗
       ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 outIdx) ∗
       ptsToU64 (ab 0 + 0x18#64) .full sretPtr ∗
       ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
       ptsToUninit (ab 0 + 0x28#64) 232) ⊢
      |==> ptsToUninit (ab 0) 272 := by
    have hu45 : (ptsToU64 (ab 0 + 0x18#64) .full sretPtr ∗
                 ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
                 ptsToUninit (ab 0 + 0x28#64) 232) ⊢
        |==> (ptsToUninit (ab 0 + 0x18#64) 8 ∗ ptsToUninit (ab 0 + 0x20#64) 8 ∗
              ptsToUninit (ab 0 + 0x28#64) 232) := by
      refine Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _)
        (Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) (bupd_intro _)) (bupd_sepConj _ _)))
        (bupd_sepConj _ _)
    have hu3 : (ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 outIdx) ∗
                (ptsToU64 (ab 0 + 0x18#64) .full sretPtr ∗
                 ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
                 ptsToUninit (ab 0 + 0x28#64) 232)) ⊢
        |==> (ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 8 ∗
              ptsToUninit (ab 0 + 0x20#64) 8 ∗ ptsToUninit (ab 0 + 0x28#64) 232) :=
      Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) hu45) (bupd_sepConj _ _)
    have hu2 : (ptsToU64 (ab 0 + 0x8#64) .full outNodePtr ∗
                (ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 outIdx) ∗
                 ptsToU64 (ab 0 + 0x18#64) .full sretPtr ∗
                 ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
                 ptsToUninit (ab 0 + 0x28#64) 232)) ⊢
        |==> (ptsToUninit (ab 0 + 0x8#64) 8 ∗ ptsToUninit (ab 0 + 0x10#64) 8 ∗
              ptsToUninit (ab 0 + 0x18#64) 8 ∗ ptsToUninit (ab 0 + 0x20#64) 8 ∗
              ptsToUninit (ab 0 + 0x28#64) 232) :=
      Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) hu3) (bupd_sepConj _ _)
    have hu1 : (ptsToU64 (ab 0) .full (BitVec.ofNat 64 outHeight) ∗
                (ptsToU64 (ab 0 + 0x8#64) .full outNodePtr ∗
                 ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 outIdx) ∗
                 ptsToU64 (ab 0 + 0x18#64) .full sretPtr ∗
                 ptsToU64 (ab 0 + 0x20#64) .full entryPtr ∗
                 ptsToUninit (ab 0 + 0x28#64) 232)) ⊢
        |==> (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 0x8#64) 8 ∗
              ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 8 ∗
              ptsToUninit (ab 0 + 0x20#64) 8 ∗ ptsToUninit (ab 0 + 0x28#64) 232) :=
      Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) hu2) (bupd_sepConj _ _)
    refine Entails.trans hu1 (bupd_mono (Entails.of_eq ?_))
    have h1 := ptsToUninit_split (ab 0) 40 232 (by decide)
    have h2 := ptsToUninit_split (ab 0) 32 8 (by decide)
    have h3 := ptsToUninit_split (ab 0) 24 8 (by decide)
    have h4 := ptsToUninit_split (ab 0) 16 8 (by decide)
    have h5 := ptsToUninit_split (ab 0) 8 8 (by decide)
    rw [h1, h2, h3, h4, h5]
    apply Entails.antisymm <;> sep_perm
  refine Entails.trans (by sep_perm)
    (vac24_epilogue_b56_wp (plCanon := plCanon) allocOps cfg ab post sretPtr mapPtr outNodePtr
      outHeight outIdx oldSize _ (ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗ F) hReclaim ?_)
  exact Entails.trans (by sep_perm) hDone

end VerifiedLibraries.RustStd.BTreeMap

end
