/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1

/-!
# `libsignal_cli_handshake` `u8` `RawVecInner` Growth Contracts (`Cli.HandshakeRawVec`)

Instantiates `LinkExtProtocol2a1.handshake_{fg,dr}_*` (`42i`/`30i`) for `handshakeFinishGrowAtom`
and `handshakeDoReserveAtom` (`alloc` fresh, `realloc` growth, and unified `RustVecU8CapOwn`)
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeRawVec

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd.Pure (
  rawVecGrowCap rawVecGrowCap_ge_double rawVecGrowCap_ge_eight
)
open LibsignalBinary.Proofs.Runtime.Defs (finishGrowU8FreshSpec finishGrowU8ReallocSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeFinishGrowAtom handshakeDoReserveAtom
  hrm_ctx_finish_grow hrm_ctx_do_reserve
  max_malloc_req_lt_pow63 reaches_pure_4th reaches_exists_4th reaches_pure_in_4th
  reaches_of_abiCallOk_frame
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1 (
  handshake_fg_fresh_ok handshake_fg_realloc_ok handshake_dr_fresh_ok handshake_dr_grow_ok
)

/-! ## 1. Explicit-Capacity `Vec<u8>` Ownership & Reserve Budget Models -/

@[expose] def RustVecU8CapOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
    ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp
     else ptsTo bufPtr dq bs ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
        else emp))

theorem rustVecU8Own_eq_exists_cap (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr dq bs = ∃ₛ cap, RustVecU8CapOwn block hdrPtr dq cap bs := rfl

theorem rustVecU8CapOwn_to_own {block : BitVec 64 → Nat → SepProp}
    {hdrPtr : BitVec 64} {dq : Dfrac} {cap : Nat} {bs : List (BitVec 8)} :
    RustVecU8CapOwn block hdrPtr dq cap bs ⊢ RustVecU8Own block hdrPtr dq bs :=
  sepExists_intro (fun c => RustVecU8CapOwn block hdrPtr dq c bs) cap

theorem pack_rustVecU8CapOwn {block : BitVec 64 → Nat → SepProp}
    {ptr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hp : ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (if cap = 0 then emp
       else ptsTo bufPtr .full bs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
         block bufPtr cap)) ⊢
      RustVecU8CapOwn block ptr .full cap bs := by
  dsimp only [RustVecU8CapOwn]
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left hp ?_
  simp only [↓reduceIte]; sep_frame

@[expose] def handshakeRawVecSubStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed)

@[expose] def handshakeGrowPhysAfter (oldCap newCap physAvail : Nat) : Nat :=
  if oldCap = 0 then physAvail - mallocPhysCost newCap
  else physAvail - reallocPhysCost newCap + freePhysRefund oldCap

@[expose] def handshakeGrowSlotsAfter (oldCap newCap slotsAvail : Nat) : Nat :=
  if oldCap = 0 then slotsAvail - mallocSlotsCost newCap else slotsAvail - reallocSlotsCost newCap

@[expose] def HandshakeGrowBudgetOk (oldCap newCap physAvail slotsAvail : Nat) : Prop :=
  1 ≤ newCap ∧ newCap ≤ MAX_MALLOC_REQ ∧
    (if oldCap = 0 then mallocPhysCost newCap ≤ physAvail ∧ mallocSlotsCost newCap ≤ slotsAvail
     else reallocPhysCost newCap ≤ physAvail ∧ reallocSlotsCost newCap ≤ slotsAvail)

@[expose] def handshakeReserveCapAfter (cap len additional : Nat) : Nat :=
  if len + additional ≤ cap then cap else rawVecGrowCap cap (len + additional)

@[expose] def handshakeReservePhysAfter (cap len additional physAvail : Nat) : Nat :=
  if len + additional ≤ cap then physAvail
  else handshakeGrowPhysAfter cap (rawVecGrowCap cap (len + additional)) physAvail

@[expose] def handshakeReserveSlotsAfter (cap len additional slotsAvail : Nat) : Nat :=
  if len + additional ≤ cap then slotsAvail
  else handshakeGrowSlotsAfter cap (rawVecGrowCap cap (len + additional)) slotsAvail

@[expose] def HandshakeReserveBudgetOk (cap len additional physAvail slotsAvail : Nat) : Prop :=
  if len + additional ≤ cap then True
  else HandshakeGrowBudgetOk cap (rawVecGrowCap cap (len + additional)) physAvail slotsAvail

theorem handshake_vec_reserve_noop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (cap additional physAvail slotsAvail : Nat)
    (bs : List (BitVec 8)) (hfit : bs.length + additional ≤ cap) :
    bs.length + additional ≤ handshakeReserveCapAfter cap bs.length additional ∧
    ((RustVecU8CapOwn m.Block selfPtr .full cap bs ∗ m.Heap physAvail slotsAvail) ⊢
      (RustVecU8CapOwn m.Block selfPtr .full
          (handshakeReserveCapAfter cap bs.length additional) bs ∗
        m.Heap (handshakeReservePhysAfter cap bs.length additional physAvail)
          (handshakeReserveSlotsAfter cap bs.length additional slotsAvail))) := by
  simp only [handshakeReserveCapAfter, handshakeReservePhysAfter, handshakeReserveSlotsAfter,
    hfit, ↓reduceIte]
  exact ⟨trivial, Entails.rfl⟩

/-! ## 2. `<RawVecInner>::finish_grow` (`handshakeFinishGrowAtom`, `42i`) -/

theorem handshake_finish_grow_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) :
    AbiCallOk onExit (pl.atomAddr handshakeFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr physAvail slotsAvail m.mallocStackNeed) :=
  handshake_fg_fresh_ok m outPtr physAvail slotsAvail m.mallocStackNeed hpl.no_veneers
    (hrm_ctx_finish_grow hctx)
    (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
    (hrt.rust_alloc_ok m physAvail slotsAvail hrt_ctx hm)

theorem handshake_finish_grow_realloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) :
    AbiCallOk onExit (pl.atomAddr handshakeFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) :=
  handshake_fg_realloc_ok m outPtr oldPtr bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)
    hpl.no_veneers (hrm_ctx_finish_grow hctx)
    (fun oldReq => hrt.rust_realloc_ok m oldPtr bs oldReq physAvail slotsAvail hrt_ctx hm)

/-! ## 3. `<RawVecInner>::do_reserve_and_handle` (`handshakeDoReserveAtom`, `30i`) -/

@[expose] def handshakeDoReserveFreshSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + allocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ newCap ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost newCap ≤ physAvail ∧ mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗ block newPtr newCap ∗
      heap (physAvail - mallocPhysCost newCap) (slotsAvail - mallocSlotsCost newCap)

#derive_abi_frames handshakeDoReserveFreshSpec

@[expose] def handshakeDoReserveGrowSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + reallocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ oldCap ∧ newCap ≤ MAX_MALLOC_REQ ∧
      reallocPhysCost newCap ≤ physAvail ∧ reallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
    ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    block oldPtr oldCap ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      block newPtr newCap ∗
      heap (physAvail - reallocPhysCost newCap + freePhysRefund oldCap)
        (slotsAvail - reallocSlotsCost newCap)

#derive_abi_frames handshakeDoReserveGrowSpec

theorem handshake_do_reserve_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) :
    AbiCallOk onExit (pl.atomAddr handshakeDoReserveAtom.id) ctx
      (handshakeDoReserveFreshSpec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail m.mallocStackNeed) :=
  handshake_dr_fresh_ok m selfPtr oldPtr physAvail slotsAvail m.mallocStackNeed hpl.no_veneers
    (hrm_ctx_do_reserve hctx)
    (fun outPtr => handshake_finish_grow_fresh_ok m outPtr physAvail slotsAvail hpl hctx hrt_ctx hm hrt)

theorem handshake_do_reserve_grow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) :
    AbiCallOk onExit (pl.atomAddr handshakeDoReserveAtom.id) ctx
      (handshakeDoReserveGrowSpec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) :=
  handshake_dr_grow_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)
    hpl.no_veneers (hrm_ctx_do_reserve hctx)
    (fun outPtr => handshake_finish_grow_realloc_ok m outPtr oldPtr bs physAvail slotsAvail hpl hctx hrt_ctx hm hrt)

@[expose] def handshakeDoReserveSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail subStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + subStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧ HandshakeGrowBudgetOk oldCap newCap physAvail slotsAvail⌝ ∗
    RustVecU8CapOwn block selfPtr .full oldCap bs ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    RustVecU8CapOwn block selfPtr .full newCap bs ∗
    heap (handshakeGrowPhysAfter oldCap newCap physAvail)
      (handshakeGrowSlotsAfter oldCap newCap slotsAvail)

#derive_abi_frames handshakeDoReserveSpec

theorem handshake_do_reserve_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl) :
    AbiCallOk onExit (pl.atomAddr handshakeDoReserveAtom.id) ctx
      (handshakeDoReserveSpec m.Heap m.Block selfPtr oldCap bs physAvail slotsAvail
        (handshakeRawVecSubStackNeed m)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [handshakeDoReserveSpec, HandshakeGrowBudgetOk]
  refine reaches_pure_4th fun ⟨hx0, _, hnewMax, hcost⟩ => ?_
  conv in RustVecU8CapOwn _ _ _ oldCap bs => dsimp only [RustVecU8CapOwn]
  refine reaches_exists_4th fun bufPtr =>
    reaches_pure_in_4th fun ⟨hself24, hbsCap, hcap63, hbufNe, hbufBnd⟩ => ?_
  let newCap := rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
  have hnc8 : 8 ≤ newCap := rawVecGrowCap_ge_eight oldCap _
  have hnc63 : newCap < 2 ^ 63 := Nat.lt_of_le_of_lt hnewMax max_malloc_req_lt_pow63
  have hnc_ne0 : newCap ≠ 0 := by omega
  have hold_le_nc : oldCap ≤ newCap := by
    have := rawVecGrowCap_ge_double oldCap (rb.x1.toNat + rb.x2.toNat); dsimp [newCap]; omega
  by_cases hc0 : oldCap = 0
  · subst hc0
    have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs_nil; simp only [↓reduceIte, List.length_nil, sepConj_emp] at hcost ⊢
    refine reaches_of_abiCallOk_frame (F := ptsToU64 (selfPtr + 16#64) .full 0#64)
      (handshake_do_reserve_fresh_ok m selfPtr bufPtr physAvail slotsAvail hpl hctx hrt_ctx hm hrt)
      hsp rfl rfl (CalleeSavedPreserved.refl rb)
      (Nat.add_le_add_left (Nat.le_max_left _ _) 96) ?_ ?_
    · dsimp only [handshakeDoReserveFreshSpec]
      refine Entails.trans ?_ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨hx0, by omega, hnewMax, hcost.1, hcost.2⟩ Entails.rfl))
      sep_perm
    · intro rb' _
      dsimp only [handshakeDoReserveFreshSpec, handshakeGrowPhysAfter, handshakeGrowSlotsAfter]
      simp only [↓reduceIte]; rw [sepExists_sepConj_left]
      refine sepExists_elim fun newPtr => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hnewNe, _, _, hnewBnd⟩ => ?_
      have hpack := pack_rustVecU8CapOwn (block := m.Block) (ptr := selfPtr) (bufPtr := newPtr)
        (cap := newCap) (bs := []) ⟨hself24, by simp, hnc63, hnewNe, hnewBnd⟩
      simp only [hnc_ne0, ↓reduceIte, List.length_nil, Nat.sub_zero, BitVec.add_zero,
        AtomSep.ptsTo_nil newPtr .full, emp_sepConj] at hpack
      sep_rw [hpack]; sep_frame
  · simp only [hc0, ↓reduceIte] at hcost ⊢
    refine reaches_of_abiCallOk_frame
      (F := ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 bs.length))
      (handshake_do_reserve_grow_ok m selfPtr bufPtr oldCap bs physAvail slotsAvail
        hpl hctx hrt_ctx hm hrt)
      hsp rfl rfl (CalleeSavedPreserved.refl rb)
      (Nat.add_le_add_left (Nat.le_max_right _ _) 96) ?_ ?_
    · dsimp only [handshakeDoReserveGrowSpec]
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨hx0, by omega, by omega, hbufNe, hbsCap, hnewMax, hcost.1, hcost.2⟩ Entails.rfl))
      sep_perm
    · intro rb' _
      dsimp only [handshakeDoReserveGrowSpec, handshakeGrowPhysAfter, handshakeGrowSlotsAfter]
      simp only [hc0, ↓reduceIte]; rw [sepExists_sepConj_left]
      refine sepExists_elim fun newPtr => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hnewNe, _, _, hnewBnd⟩ => ?_
      have hpack := pack_rustVecU8CapOwn (block := m.Block) (ptr := selfPtr) (bufPtr := newPtr)
        (cap := newCap) (bs := bs) ⟨hself24, Nat.le_trans hbsCap hold_le_nc, hnc63, hnewNe, hnewBnd⟩
      simp only [hnc_ne0, ↓reduceIte] at hpack; sep_rw [hpack]; sep_frame

end LibsignalBinary.Proofs.Cli.HandshakeRawVec
