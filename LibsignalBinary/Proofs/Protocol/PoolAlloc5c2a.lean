/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c2 -- proof-setup: allow-public-import
import GeneratedLean.RuntimeAtoms

/-!
# Pooled `RawVec<{Chain, MessageKey, Vec<u8>}>::grow_one` Contracts (`Protocol.PoolAlloc5c2a`)

Part of [LibsignalBinary](../../../README.md).

Proves `.gib2` pooled `grow_one` contracts on `DeserHeap0` for `growOneChainSym`,
`growOneMessageKeySym`, and `growOneVecU8Sym`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5c2a

open Arm64 (BitfieldOp USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails GName AbiSpec AbiCallOk
  bupd_mono ptsTo ptsToU64 ptsToUninit sepExists_intro)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngBlock mkMallocngIfaceGib2)
open LibsignalBinary.Generated.Runtime (
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Defs (growOneVecU8Sym)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.AllocGrow (growOneChainAtom growOneChainSym
  growOneMessageKeySym rawVecGrowOneCap)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c2 (reaches_pure_4th sp64_sret_props
  ptsToU64_pair_eq bv_max_if proto_finish_grow_pool_fresh_atom_ok
  std_finish_grow_pool_fresh_atom_ok proto_finish_grow_pool_realloc_atom_ok
  std_finish_grow_pool_realloc_atom_ok)

private theorem cap0_reg :
    (if decide (4#64 < if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
      else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1) = true then
      if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
      else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
    else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) = 4#64 := rfl

private theorem grow_one_cap_reg {oldCap : Nat} (hdbl : 2 * oldCap < 2 ^ 64) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        BitVec.ofNat 64 oldCap <<< 1
      else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     if decide (4#64 < dbl) = true then dbl
     else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) =
      BitVec.ofNat 64 (rawVecGrowOneCap oldCap) := by
  have hdbl_eq : BitVec.ofNat 64 oldCap <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
  have hm4 : BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) = BitVec.ofNat 64 4 := rfl
  dsimp only; rw [hubfm]
  simp only [↓reduceIte, decide_eq_true_eq, hdbl_eq, hm4]
  exact bv_max_if hdbl (by decide)

@[expose] def growOneElemPoolFreshSpec (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64)
    (elemSize gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 112 + 4880
  pre := fun rb =>
    let newReq := elemSize * 4
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 8 ≤ newReq ∧ newReq ≤ 2 ^ 30 ∧
      poolAllocPhys newReq ≤ remPhys ∧ poolAllocSlots6400 newReq ≤ remSlots6400⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    let newReq := elemSize * 4
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ MallocngBlock γ newPtr newReq ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newReq) (remSlots6400 - poolAllocSlots6400 newReq)

@[simp] theorem growOneElemPoolFreshSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (es gid0 ma0 m0 paFloor saFloor rp rs : Nat) :
    (growOneElemPoolFreshSpec γ pl selfPtr oldPtr es gid0 ma0 m0 paFloor saFloor rp rs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem growOneElemPoolFreshSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (es gid0 ma0 m0 paFloor saFloor rp rs : Nat) :
    (growOneElemPoolFreshSpec γ pl selfPtr oldPtr es gid0 ma0 m0 paFloor saFloor rp rs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def growOneElemPoolGrowSpec (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (elemSize oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 112 + 4960
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧ 8 ≤ elemSize ∧ newReq ≤ 2 ^ 30 ∧
      poolAllocPhys newReq ≤ remPhys ∧ poolAllocSlots6400 newReq ≤ remSlots6400⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    MallocngBlock γ oldPtr oldReq ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      MallocngBlock γ newPtr newReq ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newReq) (remSlots6400 - poolAllocSlots6400 newReq)

@[simp] theorem growOneElemPoolGrowSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (es oc gid0 ma0 m0 paFloor saFloor rp rs : Nat) :
    (growOneElemPoolGrowSpec γ pl selfPtr oldPtr bs es oc gid0 ma0 m0 paFloor saFloor rp rs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem growOneElemPoolGrowSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (es oc gid0 ma0 m0 paFloor saFloor rp rs : Nat) :
    (growOneElemPoolGrowSpec γ pl selfPtr oldPtr bs es oc gid0 ma0 m0 paFloor saFloor rp rs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem grow_one_104_pool_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.atomAddr growOneChainAtom.id) ctx
      (growOneElemPoolFreshSpec γ pl selfPtr oldPtr 104 gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded growOneChainAtom pl :=
    Entails.trans halloc_ctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hven_fg := hpl.no_veneers growOneChainAtom.id 0x38
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [growOneElemPoolFreshSpec]
  refine reaches_pure_4th fun ⟨hx0, _, _, _, hpa, hsa⟩ => ?_
  subst hx0
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64; sym_steps
  rw [cap0_reg]
  obtain ⟨_, _, hsret_bnd⟩ := sp64_sret_props hsp hsp_bound
  have hm_416 : (BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat * (4#64 : BitVec 64).toNat = 416 := rfl
  have ha8 : (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 1#64 ∨
      BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64) ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 416 := ⟨Or.inr rfl, by decide⟩
  have hfg := proto_finish_grow_pool_fresh_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ ((rb.sp - 64#64) + 8#64) gid0 ma0 m0 paFloor saFloor 416
    remPhys remSlots6400 hpl halloc_ctx hrt hm
  sym_call hfg
  sym_open_inv as ⟨newPtr, hnew_nz, hnew_al, hnew_va, hnew_bnd⟩
  sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ newPtr)); sep_frame

theorem grow_one_chain_pool_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.symAddr growOneChainSym) ctx
      (growOneElemPoolFreshSpec γ pl selfPtr oldPtr 104 gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) := by
  rw [growOneChainSym, hpl.sym_27]
  exact grow_one_104_pool_fresh_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    selfPtr oldPtr gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hpl halloc_ctx hrt hm

theorem grow_one_message_key_pool_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.symAddr growOneMessageKeySym) ctx
      (growOneElemPoolFreshSpec γ pl selfPtr oldPtr 104 gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) := by
  rw [growOneMessageKeySym, hpl.sym_28]
  exact grow_one_104_pool_fresh_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    selfPtr oldPtr gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hpl halloc_ctx hrt hm

theorem grow_one_104_pool_grow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.atomAddr growOneChainAtom.id) ctx
      (growOneElemPoolGrowSpec γ pl selfPtr oldPtr bs 104 oldCap gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded growOneChainAtom pl :=
    Entails.trans halloc_ctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hven_fg := hpl.no_veneers growOneChainAtom.id 0x38
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [growOneElemPoolGrowSpec]
  refine reaches_pure_4th fun ⟨hx0, _, hold1, hold_nz, hbs_le, _, hnew1g, hpa, hsa⟩ => ?_
  subst hx0
  let newCap := rawVecGrowOneCap oldCap
  have hge2 : 2 * oldCap ≤ newCap := Nat.le_max_left _ _
  have hge4 : 4 ≤ newCap := Nat.le_max_right _ _
  have hcap_le : newCap ≤ 104 * newCap := by omega
  have hold_tn : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnew_tn : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hold_ne0 : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro hz; have h0 := congrArg BitVec.toNat hz; rw [hold_tn] at h0; change oldCap = 0 at h0; omega
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 oldCap) oldPtr)]
  sym_stack_alloc 64; sym_steps
  rw [grow_one_cap_reg (by omega : 2 * oldCap < 2 ^ 64)]
  obtain ⟨_, _, hsret_bnd⟩ := sp64_sret_props hsp hsp_bound
  have hm_old : (BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat *
      (BitVec.ofNat 64 oldCap).toNat = 104 * oldCap := by change 104 * _ = _; rw [hold_tn]
  have hm_new : (BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat *
      (BitVec.ofNat 64 newCap).toNat = 104 * newCap := by change 104 * _ = _; rw [hnew_tn]
  have ha8 : (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 1#64 ∨
      BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64) ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 104 * newCap :=
    ⟨Or.inr rfl, by change 8 ≤ 104 * newCap; omega⟩
  have hfg := proto_finish_grow_pool_realloc_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ ((rb.sp - 64#64) + 8#64) oldPtr bs gid0 ma0 m0 paFloor saFloor
    (104 * oldCap) (104 * newCap) remPhys remSlots6400 hpl halloc_ctx hrt hm
  sym_call hfg
  sym_open_inv as ⟨newPtr, hnew_nz, hnew_al, hnew_va, hnew_bnd⟩
  sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ newPtr)); sep_frame

theorem grow_one_chain_pool_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.symAddr growOneChainSym) ctx
      (growOneElemPoolGrowSpec γ pl selfPtr oldPtr bs 104 oldCap gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) := by
  rw [growOneChainSym, hpl.sym_27]
  exact grow_one_104_pool_grow_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    selfPtr oldPtr bs oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hpl halloc_ctx hrt hm

theorem grow_one_message_key_pool_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.symAddr growOneMessageKeySym) ctx
      (growOneElemPoolGrowSpec γ pl selfPtr oldPtr bs 104 oldCap gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) := by
  rw [growOneMessageKeySym, hpl.sym_28]
  exact grow_one_104_pool_grow_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    selfPtr oldPtr bs oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hpl halloc_ctx hrt hm

theorem grow_one_vec_u8_pool_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.symAddr growOneVecU8Sym) ctx
      (growOneElemPoolFreshSpec γ pl selfPtr oldPtr 24 gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) := by
  rw [hplR.sym_grow_one_vec_u8]
  have hcode : ctx ⊢ CodeAtomLoaded
      rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hplR.ven_grow_one_std_fg
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [growOneElemPoolFreshSpec]
  refine reaches_pure_4th fun ⟨hx0, _, _, _, hpa, hsa⟩ => ?_
  subst hx0
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64; sym_steps; norm_regs
  obtain ⟨_, _, hsret_bnd⟩ := sp64_sret_props hsp hsp_bound
  have hm_96 : (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat *
      (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)).toNat = 96 := rfl
  have ha8 : (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 1#64 ∨
      BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64) ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 96 := ⟨Or.inr rfl, by decide⟩
  have hfg0 := std_finish_grow_pool_fresh_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ ((rb.sp - 64#64) + 8#64) gid0 ma0 m0 paFloor saFloor 96
    remPhys remSlots6400 hplR hrt hm
  rw [← hplR.alias_finish_grow_std] at hfg0
  sym_call hfg0
  sym_open_inv as ⟨newPtr, hnew_nz, hnew_al, hnew_va, hnew_bnd⟩
  sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ newPtr)); sep_frame

theorem grow_one_vec_u8_pool_realloc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.symAddr growOneVecU8Sym) ctx
      (growOneElemPoolGrowSpec γ pl selfPtr oldPtr bs 24 oldCap gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) := by
  rw [hplR.sym_grow_one_vec_u8]
  have hcode : ctx ⊢ CodeAtomLoaded
      rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hplR.ven_grow_one_std_fg
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [growOneElemPoolGrowSpec]
  refine reaches_pure_4th fun ⟨hx0, _, hold1, hold_nz, hbs_le, _, hnew1g, hpa, hsa⟩ => ?_
  subst hx0
  let newCap := rawVecGrowOneCap oldCap
  have hge2 : 2 * oldCap ≤ newCap := Nat.le_max_left _ _
  have hge4 : 4 ≤ newCap := Nat.le_max_right _ _
  have hcap_le : newCap ≤ 24 * newCap := by omega
  have hold_tn : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnew_tn : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hold_ne0 : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro hz; have h0 := congrArg BitVec.toNat hz; rw [hold_tn] at h0; change oldCap = 0 at h0; omega
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 oldCap) oldPtr)]
  sym_stack_alloc 64; sym_steps
  rw [grow_one_cap_reg (by omega : 2 * oldCap < 2 ^ 64)]
  obtain ⟨_, _, hsret_bnd⟩ := sp64_sret_props hsp hsp_bound
  have hm_old : (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat *
      (BitVec.ofNat 64 oldCap).toNat = 24 * oldCap := by change 24 * _ = _; rw [hold_tn]
  have hm_new : (BitVec.zeroExtend 64 (BitVec.truncate 32 24#64)).toNat *
      (BitVec.ofNat 64 newCap).toNat = 24 * newCap := by change 24 * _ = _; rw [hnew_tn]
  have ha8 : (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 1#64 ∨
      BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64) ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 24 * newCap :=
    ⟨Or.inr rfl, by change 8 ≤ 24 * newCap; omega⟩
  have hfg0 := std_finish_grow_pool_realloc_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ ((rb.sp - 64#64) + 8#64) oldPtr bs gid0 ma0 m0 paFloor saFloor
    (24 * oldCap) (24 * newCap) remPhys remSlots6400 hplR hrt hm
  rw [← hplR.alias_finish_grow_std] at hfg0
  sym_call hfg0
  sym_open_inv as ⟨newPtr, hnew_nz, hnew_al, hnew_va, hnew_bnd⟩
  sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ newPtr)); sep_frame

end LibsignalBinary.Proofs.Protocol.PoolAlloc5c2a
