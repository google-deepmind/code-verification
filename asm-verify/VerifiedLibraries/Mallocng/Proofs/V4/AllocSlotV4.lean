/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Generated.MallocngAtoms
public import VerifiedLibraries.Mallocng.Generated.V4.AllocSlotV4
public import VerifiedLibraries.Mallocng.Proofs.Inv
public import VerifiedLibraries.Mallocng.Proofs.CcTable
public import ProofLib.Arm64.V5

import VerifiedLibraries.Mallocng.Proofs.V5Helpers
import ProofLib.Arm64.Sep.Tactics

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable

open AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5

@[expose] def asSymAllocMeta : SymId := 0
@[expose] def asSymMmap : SymId := 1
@[expose] def asSymSelf : SymId := 2
@[expose] def asSymEntry : SymId := 3

/-- Single-step `MidProg` for `alloc_slot`: maps `asSymEntry` to `allocSlotFn` while leaving
    `asSymAllocMeta`, `asSymMmap`, and `asSymSelf` external (`none`) so single-step `hrec`
    and full `48 - sc` induction share the same `MidProg`. -/
@[expose] def allocSlotStepProg : MidProg :=
  MidProg.add MidProg.empty asSymEntry
    { fn := allocSlotFn, cc := ccId2_1, abPred := FrameChunksAbLayout 96 (List.replicate 12 .saved) }

@[expose] def asSymMallocContext : SymId := 10
@[expose] def asSymSizeClasses : SymId := 11
@[expose] def asSymDebruijn4681 : SymId := 12
@[expose] def asSymSmallCntTab : SymId := 13
@[expose] def asSymMedCntTab : SymId := 14
@[expose] def asSymLibc : SymId := 15

@[expose] def asCallees : List Arm64AtomCalleeDesc := [
  { sym := asSymAllocMeta, target := .sym "__malloc_alloc_meta" false, addend := 0, ccId := ccId0_1, stackNeed := 0 },
  { sym := asSymMmap, target := .sym "__mmap" false, addend := 0, ccId := ccId6_1, stackNeed := 0 },
  { sym := asSymSelf, target := .atom alloc_slotAtom.id 0, addend := 0, ccId := ccId2_1, stackNeed := 0 }
]

@[expose] def asDataRefs : List Arm64DataRefDesc := [
  { sym := asSymMallocContext, target := .atom malloc_contextAtomId 0, addend := 0, symAddend := 0 },
  { sym := asSymSizeClasses, target := .atom malloc_size_classesAtomId 0, addend := 0, symAddend := 0 },
  { sym := asSymDebruijn4681, target := .atom debruijn32_4681AtomId 0, addend := 0, symAddend := 0 },
  { sym := asSymSmallCntTab, target := .atom small_cnt_tabAtomId 0, addend := 0, symAddend := 0 },
  { sym := asSymMedCntTab, target := .atom med_cnt_tabAtomId 0, addend := 0, symAddend := 0 },
  { sym := asSymLibc, target := .sym "__libc" false, addend := 48, symAddend := 48 }
]

abbrev asFnBlocks0 : List V4Block := allocSlot_l1_s0
abbrev asFnBlocks1 : List V4Block := allocSlot_l1_s1
abbrev asFnBlocks2 : List V4Block := allocSlot_l1_s2
abbrev asFnBlocks3 : List V4Block := allocSlot_l1_s3
abbrev asFnBlocks4 : List V4Block := allocSlot_l1_s4
abbrev asFnBlocks5 : List V4Block := allocSlot_l1_s5

private theorem allocSlot_veneers_loaded {pl : LinkPlacement} (hpl : MallocngPlacement pl) :
    emp ⊢ ABI.V2.AtomVeneersLoaded alloc_slotAtom pl := by
  refine ABI.V2.atomVeneersLoaded_of_relocs fun r hr hk => ?_
  have hmem : r.offset = 0x294 ∨ r.offset = 0x454 := by
    have hall : alloc_slotAtom.relocs.all (fun s =>
        !(s.kind == .call26 || s.kind == .jump26) ||
        s.offset == 0x294 || s.offset == 0x454) = true := by
      decide +kernel
    have hsat := List.all_eq_true.mp hall r hr
    rcases hk with h1 | h2
    · rw [h1] at hsat; simpa using hsat
    · rw [h2] at hsat; simpa using hsat
  rcases hmem with h1 | h2
  · rw [h1]; exact hpl.ven_as_am
  · rw [h2]; exact hpl.ven_as_mmap

private theorem allocSlot_noTls : fnUsesTlsBase allocSlotFn = false := by
  decide +kernel

private theorem allocSlot_noSvc : fnUsesSyscall allocSlotFn = false := by
  decide +kernel

private theorem allocSlot_llscBlocksOk :
    checkArm64AtomLlscBlocks alloc_slotAtom mallocngCallConvs allocSlotHints allocSlotFn = true := by
  decide +kernel

private theorem allocSlot_staticMonOk :
    V5Helpers.fnStaticMonOk allocSlotFn
      (fun b => (V5Helpers.inferEntryMonList allocSlotFn)[b]?.join) = true := by
  decide +kernel

/-- Whole-atom placement-generic ProofLib V4 `NoTpidrWith` Cert 1 lowering soundness theorem
    for `alloc_slot`, parameterized by symbolic callee stack bounds `(maxCalleeStack, calleeStack)`. -/
theorem allocSlotV4_lower
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hpl : MallocngPlacement pl)
    (hCode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hLe : ∀ d ∈ asCallees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      desc ∈ asCallees →
      mallocngCallConvs.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ ABI.V2.FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hSymCtx : envCtx.symAddr asSymMallocContext = pl.atomAddr malloc_contextAtomId)
    (hSymSc : envCtx.symAddr asSymSizeClasses = pl.atomAddr malloc_size_classesAtomId)
    (hSymDeb : envCtx.symAddr asSymDebruijn4681 = pl.atomAddr debruijn32_4681AtomId)
    (hSymSm : envCtx.symAddr asSymSmallCntTab = pl.atomAddr small_cnt_tabAtomId)
    (hSymMed : envCtx.symAddr asSymMedCntTab = pl.atomAddr med_cnt_tabAtomId)
    (hSymLibc : envCtx.symAddr asSymLibc = pl.symAddr "__libc") :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr alloc_slotAtom.id) ctx envCtx cc2_1
      (96 + maxCalleeStack) .sysv
      (FrameChunksAbLayout 96 (List.replicate 12 .saved)) allocSlotFn := by
  have hVen : ctx ⊢ ABI.V2.AtomVeneersLoaded alloc_slotAtom pl :=
    Entails.trans (by sep_frame : ctx ⊢ emp) (allocSlot_veneers_loaded hpl)
  refine V5Helpers.arm64AbiLowerSoundTermNoTpidrWith_of_mon
    (fun b => (V5Helpers.inferEntryMonList allocSlotFn)[b]?.join) allocSlot_staticMonOk ?_
  refine arm64AtomBridge_abiLowerSoundTermMonNoTpidrWith_noTls onExit alloc_slotAtom pl ctx
    mallocngCallConvs cc2_1 allocSlotHints allocSlotFn envCtx maxCalleeStack calleeStack
    rfl (by intro l hl; exact hl) hCode hVen allocSlot_cert1 allocSlot_noTls allocSlot_noSvc
    hLe hCalls ?_ (hMonOk := allocSlot_llscBlocksOk)
  intro desc hd
  change desc ∈ asDataRefs at hd
  simp only [asDataRefs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [hSymCtx, LinkPlacement.resolveTarget]
  · simp [hSymSc, LinkPlacement.resolveTarget]
  · simp [hSymDeb, LinkPlacement.resolveTarget]
  · simp [hSymSm, LinkPlacement.resolveTarget]
  · simp [hSymMed, LinkPlacement.resolveTarget]
  · simp [hSymLibc, LinkPlacement.resolveTarget]

/-- Bundles the 6 static data-symbol address equations for `allocSlotFn`'s `Arm64EnvCtx`. -/
structure AllocSlotEnvSymOk (envCtx : Arm64EnvCtx) (pl : LinkPlacement) : Prop where
  symCtx : envCtx.symAddr asSymMallocContext = pl.atomAddr malloc_contextAtomId
  symSc : envCtx.symAddr asSymSizeClasses = pl.atomAddr malloc_size_classesAtomId
  symDeb : envCtx.symAddr asSymDebruijn4681 = pl.atomAddr debruijn32_4681AtomId
  symSm : envCtx.symAddr asSymSmallCntTab = pl.atomAddr small_cnt_tabAtomId
  symMed : envCtx.symAddr asSymMedCntTab = pl.atomAddr med_cnt_tabAtomId
  symLibc : envCtx.symAddr asSymLibc = pl.symAddr "__libc"

theorem AllocSlotEnvSymOk.midSymCtx {Φ : CallHandler SepProp} {envCtx : Arm64EnvCtx} {pl : LinkPlacement}
    (h : AllocSlotEnvSymOk envCtx pl) :
    (midArch arm64V4Arch Φ).symAddr envCtx 10 = pl.atomAddr malloc_contextAtomId := h.symCtx
theorem AllocSlotEnvSymOk.midSymSc {Φ : CallHandler SepProp} {envCtx : Arm64EnvCtx} {pl : LinkPlacement}
    (h : AllocSlotEnvSymOk envCtx pl) :
    (midArch arm64V4Arch Φ).symAddr envCtx 11 = pl.atomAddr malloc_size_classesAtomId := h.symSc
theorem AllocSlotEnvSymOk.midSymDeb {Φ : CallHandler SepProp} {envCtx : Arm64EnvCtx} {pl : LinkPlacement}
    (h : AllocSlotEnvSymOk envCtx pl) :
    (midArch arm64V4Arch Φ).symAddr envCtx 12 = pl.atomAddr debruijn32_4681AtomId := h.symDeb
theorem AllocSlotEnvSymOk.midSymSm {Φ : CallHandler SepProp} {envCtx : Arm64EnvCtx} {pl : LinkPlacement}
    (h : AllocSlotEnvSymOk envCtx pl) :
    (midArch arm64V4Arch Φ).symAddr envCtx 13 = pl.atomAddr small_cnt_tabAtomId := h.symSm
theorem AllocSlotEnvSymOk.midSymMed {Φ : CallHandler SepProp} {envCtx : Arm64EnvCtx} {pl : LinkPlacement}
    (h : AllocSlotEnvSymOk envCtx pl) :
    (midArch arm64V4Arch Φ).symAddr envCtx 14 = pl.atomAddr med_cnt_tabAtomId := h.symMed
theorem AllocSlotEnvSymOk.midSymLibc {Φ : CallHandler SepProp} {envCtx : Arm64EnvCtx} {pl : LinkPlacement}
    (h : AllocSlotEnvSymOk envCtx pl) :
    (midArch arm64V4Arch Φ).symAddr envCtx 15 = pl.symAddr "__libc" := h.symLibc

theorem bv64_pageOf_eq (a : BitVec 64) :
    a &&& 0xfffffffffffff000#64 = Arm64.Obj.pageOf a := by
  unfold Arm64.Obj.pageOf; rfl

theorem bv64_lo12Of_eq (a : BitVec 64) :
    a &&& 0x0000000000000fff#64 = Arm64.Obj.lo12Of a := by
  unfold Arm64.Obj.lo12Of; rfl

theorem bv64_pageOf_add_lo12 (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a := by
  rw [bv64_pageOf_eq, bv64_lo12Of_eq]
  exact AtomSep.Pure.pageOf_add_lo12Of a

theorem bv64_pageOf_add_lo12' (a : BitVec 64) :
    Arm64.Obj.pageOf a + (a &&& 0x0000000000000fff#64) = a := by
  rw [bv64_lo12Of_eq]
  exact AtomSep.Pure.pageOf_add_lo12Of a

/-- Evaluates a contiguous prefix of `.pure` ops (retained for downstream `open ... hiding evalPureOps`
    compatibility). -/
@[expose] def evalPureOps (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) : List Op → List Val → List Val × List Op
  | .pure pop args :: rest, env =>
      evalPureOps symAddr ab tls rest (evalCorePureOp symAddr ab tls pop (envGetList env args) :: env)
  | ops, env => (env, ops)

@[simp] theorem val_asInt_self (w : W) (v : BitVec w.bits) : (Val.int w v).asInt w = v := by
  simp [Val.asInt]

@[simp] theorem val_as64_int (v : BitVec 64) : (Val.int .w64 v).as64 = v := rfl

@[simp] theorem val_asBool_bool (b : Bool) : (Val.bool b).asBool = b := rfl

@[simp] theorem bv_trunc32_zext64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_toNat_eq
  have hlt := x.isLt
  rw [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide : 2 ^ 32 < 2 ^ 64)), Nat.mod_eq_of_lt hlt]

@[simp] theorem bv_setWidth32_setWidth64 (x : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 x) = x :=
  bv_trunc32_zext64 x

@[simp] theorem bv64_add_ofInt0 (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := by
  change x + 0#64 = x; bv_omega

@[simp] theorem bv64_shl_3 : (3#64 : BitVec 64).toNat % 64 = 3 := rfl
@[simp] theorem bv64_shl_1 : (1#64 : BitVec 64).toNat % 64 = 1 := rfl
@[simp] theorem bv64_shl_4 : (4#64 : BitVec 64).toNat % 64 = 4 := rfl
@[simp] theorem bv64_lshr_6 : (6#64 : BitVec 64).toNat % 64 = 6 := rfl

theorem ptsTo_encodeLE_w8 (a : BitVec 64) (dq : Dfrac) (v : BitVec 8) :
    ptsTo a dq (Val.encodeLE .w8 (.int .w8 v)) = ptsToU8 a dq v := rfl
theorem ptsTo_encodeLE_w16 (a : BitVec 64) (dq : Dfrac) (v : BitVec 16) :
    ptsTo a dq (Val.encodeLE .w16 (.int .w16 v)) = ptsToU16 a dq v := rfl
theorem ptsTo_encodeLE_w32 (a : BitVec 64) (dq : Dfrac) (v : BitVec 32) :
    ptsTo a dq (Val.encodeLE .w32 (.int .w32 v)) = ptsToU32 a dq v := rfl
theorem ptsTo_encodeLE_w64 (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsTo a dq (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 a dq v := rfl

section MidArchHelpers

variable {Φ : CallHandler SepProp}
  {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : Arm64.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
  {rest : List Op} {env : List Val} {k : List Val → SepProp}

/-- Step an `.assert` op in `midArch arm64V4Arch Φ`. -/
theorem as_wpMidOps_assert {condVar : VarId} {P : SepProp}
    (hCond : (envGet env condVar).asBool = true)
    (hCont : P ⊢ wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.assert condVar :: rest) env k := by
  have heq := wpOp_assert_true_eq (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit condVar env
    (fun env' => wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env' k) hCond
  change P ⊢ wpOp (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.assert condVar) env
    (fun env' => wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env' k)
  exact heq.symm ▸ hCont

/-- Step a `.load .w8` from a persistent read-only `ctx ⊢ ptsToU8 addr .discarded v`, preserving `ctx`. -/
theorem as_load_u8_ro {ctx F : SepProp} [SepPersistent ctx] {addrVar : VarId}
    {addr : BitVec 64} {v : BitVec 8}
    (hro : ctx ⊢ ptsToU8 addr .discarded v)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : (ctx ∗ F) ⊢ wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (.int .w8 v :: env) k) :
    (ctx ∗ F) ⊢ wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  refine Entails.trans (Q := ptsToU8 addr .discarded v ∗ (ctx ∗ F)) ?_ ?_
  · refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left _ hro))) ?_
    sep_perm
  · prog_load
    exact Entails.trans (sepConj_elim_right _ _) hCont

/-- Step a `.load .w16` from a persistent read-only `ctx ⊢ ptsToU16 addr .discarded v`, preserving `ctx`. -/
theorem as_load_u16_ro {ctx F : SepProp} [SepPersistent ctx] {addrVar : VarId}
    {addr : BitVec 64} {v : BitVec 16}
    (hro : ctx ⊢ ptsToU16 addr .discarded v)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : (ctx ∗ F) ⊢ wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (.int .w16 v :: env) k) :
    (ctx ∗ F) ⊢ wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.load .w16 addrVar :: rest) env k := by
  refine Entails.trans (Q := ptsToU16 addr .discarded v ∗ (ctx ∗ F)) ?_ ?_
  · refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left _ hro))) ?_
    sep_perm
  · prog_load
    exact Entails.trans (sepConj_elim_right _ _) hCont

/-- Step a `.load .w64` from a persistent read-only `ctx ⊢ ptsToU64 addr .discarded v`, preserving `ctx`. -/
theorem as_load_u64_ro {ctx F : SepProp} [SepPersistent ctx] {addrVar : VarId}
    {addr : BitVec 64} {v : BitVec 64}
    (hro : ctx ⊢ ptsToU64 addr .discarded v)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : (ctx ∗ F) ⊢ wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k) :
    (ctx ∗ F) ⊢ wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  refine Entails.trans (Q := ptsToU64 addr .discarded v ∗ (ctx ∗ F)) ?_ ?_
  · refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left _ hro))) ?_
    sep_perm
  · prog_load
    exact Entails.trans (sepConj_elim_right _ _) hCont

/-- Step a `.load .w8` from `ptsToUninit addr 1`, materializing a single arbitrary byte `v : BitVec 8`. -/
theorem as_load_uninit_w8 {F : SepProp} {addrVar : VarId} {addr : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : ∀ v : BitVec 8, (ptsToU8 addr .full v ∗ F) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (.int .w8 v :: env) k) :
    (ptsToUninit addr 1 ∗ F) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  have h := @wpOps_load_uninit_erased SepProp (midArch arm64V4Arch Φ) envCtx cfg ab onExit
    .w8 addrVar rest env k addr F hAddr
  refine h fun bs hbs => ?_
  rcases bs with _ | ⟨b0, _ | _⟩ <;> simp only [MemW.bytes, List.length_nil, List.length_cons] at hbs
  · omega
  · have hdec : Val.decodeLE .w8 [b0] = .int .w8 b0 := by simp [Val.decodeLE]
    rw [hdec]
    exact hCont b0
  · omega

/-- Step a `.load .w16` from `ptsToUninit addr 2`, materializing an arbitrary `v : BitVec 16`. -/
theorem as_load_uninit_w16 {F : SepProp} {addrVar : VarId} {addr : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : ∀ v : BitVec 16, (ptsToU16 addr .full v ∗ F) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (.int .w16 v :: env) k) :
    (ptsToUninit addr 2 ∗ F) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.load .w16 addrVar :: rest) env k := by
  have h := @wpOps_load_uninit_erased SepProp (midArch arm64V4Arch Φ) envCtx cfg ab onExit
    .w16 addrVar rest env k addr F hAddr
  refine h fun bs hbs => ?_
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp only [MemW.bytes, List.length_nil, List.length_cons] at hbs
  · omega
  · omega
  · let v := AsmCore.word16OfBytesLE [b0, b1] 0
    have hle : AsmCore.leBytes16 v = [b0, b1] := by
      simpa [v] using AtomSep.Pure.leBytes16_word16OfBytesLE (xs := [b0, b1]) (off := 0) (Nat.le_refl 2)
    have hpts : ptsTo addr .full [b0, b1] = ptsToU16 addr .full v := by
      unfold ptsToU16; exact congrArg (ptsTo addr .full) hle.symm
    change (ptsTo addr .full [b0, b1] ∗ F) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (.int .w16 v :: env) k
    rw [hpts]
    exact hCont v
  · omega

/-- Step a `.load .w64` from `ptsToUninit addr 8`, materializing an arbitrary `v : BitVec 64`. -/
theorem as_load_uninit_w64 {F : SepProp} {addrVar : VarId} {addr : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : ∀ v : BitVec 64, (ptsToU64 addr .full v ∗ F) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k) :
    (ptsToUninit addr 8 ∗ F) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  have h := @wpOps_load_uninit_erased SepProp (midArch arm64V4Arch Φ) envCtx cfg ab onExit
    .w64 addrVar rest env k addr F hAddr
  refine h fun bs hbs => ?_
  let v := AsmCore.word64OfBytesLE bs 0
  have hle : AsmCore.leBytes64 v = bs := by
    have h0 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by simp [MemW.bytes] at hbs; omega)
    simpa [v, List.take_of_length_le (show bs.length ≤ 8 by simp [MemW.bytes] at hbs; omega)] using h0
  have hpts : ptsTo addr .full bs = ptsToU64 addr .full v := by
    unfold ptsToU64; exact congrArg (ptsTo addr .full) hle.symm
  change (ptsTo addr .full bs ∗ F) ⊢
    wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k
  rw [hpts]
  exact hCont v

/-- Eliminate a leading `|==>` before a `.store` op in `midArch arm64V4Arch Φ`. -/
theorem as_wpMidOps_bupd_store {w : MemW} {addrVar valVar : VarId} {P : SepProp}
    (h : P ⊢ wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) :
    (|==> P) ⊢ wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  Entails.trans (bupd_mono h)
    (instElimBupdWpOpsStore (midArch arm64V4Arch Φ) envCtx cfg ab onExit w addrVar valVar rest env k).elim_bupd

end MidArchHelpers

end VerifiedLibraries.Mallocng
